"""Solver backend for 7-input (and 6-input) monotone 'NOT saves nothing' proofs.

Provides:
1. Embedded C++17 FreeAIG gate-elimination + 64-pair BitVec-128 live-set search
   certificate builder (auto-compiled via g++ to a content-hashed temp binary).
2. Fast minterm+maxterm parallel CaDiCaL monotone circuit witness synthesizer.
"""
import concurrent.futures
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time

CPP_SOURCE = r"""
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <map>
#include <memory>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;
using u64 = uint64_t;
using u128 = unsigned __int128;

static constexpr u64 ALL64 = ~0ULL;
static constexpr u128 GOAL128 = ((u128)ALL64 << 64);
static constexpr u128 NGOAL128 = (u128)ALL64;

static inline u64 sep(u128 x) {
    return (u64)((x >> 64) ^ x);
}

struct VecHash {
    size_t operator()(const vector<u128>& v) const noexcept {
        u64 h = v.size() * 0x9e3779b97f4a7c15ULL;
        for (u128 x : v) {
            u64 lo = (u64)x, hi = (u64)(x >> 64);
            h ^= lo + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            h ^= hi + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return (size_t)h;
    }
};

struct Key {
    int k, extra;
    vector<u128> ws;
    bool operator==(const Key& o) const {
        return k == o.k && extra == o.extra && ws == o.ws;
    }
};

struct KeyHash {
    size_t operator()(const Key& a) const noexcept {
        size_t h = VecHash()(a.ws);
        h ^= (size_t)(a.k * 31 + a.extra) + 0x9e3779b9 + (h << 6) + (h >> 2);
        return h;
    }
};

// Exact mirror of Lean's `search` / `optimized` / `dispatch` over 64-pair BitVec 128 words.
// Computes the EXACT unmemoized Lean evaluation tree size (using memoized subtree sizes)
// so we know beforehand how fast Lean's kernel will verify `search k inputs = false`.
struct LiveSearch {
    unordered_map<Key, pair<bool, u64>, KeyHash> memo;
    u64 budget;
    bool aborted = false;

    pair<bool, u64> opt(int k, int extra, const vector<u128>& ws) {
        if (aborted) return {true, budget + 1};
        Key key{k, extra, ws};
        auto it = memo.find(key);
        if (it != memo.end()) return it->second;
        bool hit = (ws.size() == 1 && (ws[0] == GOAL128 || ws[0] == NGOAL128));
        u64 sz = 1;
        bool res = hit;
        if (k > 0 && !hit) {
            int n = (int)ws.size();
            for (int i = 0; i < n && !res && !aborted; ++i) {
                for (int j = i + 1; j < n && !res && !aborted; ++j) {
                    u128 a = ws[i], b = ws[j];
                    u64 base = 0;
                    vector<u128> r;
                    r.reserve(n - 2);
                    for (int t = 0; t < n; ++t) {
                        if (t != i && t != j) {
                            r.push_back(ws[t]);
                            base |= sep(ws[t]);
                        }
                    }
                    u64 sa = sep(a), sb = sep(b);
                    u128 ops[4] = { a & b, a | b, a & (~b), b & (~a) };
                    for (int op = 0; op < 4 && !res && !aborted; ++op) {
                        u128 w = ops[op];
                        u64 v = sep(w) | base;
                        auto try_kid = [&](int e2, vector<u128> ws2) {
                            sort(ws2.begin(), ws2.end());
                            auto [got, tsz] = opt(k - 1, e2, ws2);
                            if (sz > budget - min(sz, budget) || sz + tsz > budget) {
                                sz = budget + 1;
                                aborted = true;
                                return;
                            }
                            sz += tsz;
                            if (got) res = true;
                        };
                        if (v == ALL64) {
                            vector<u128> ws2 = r;
                            ws2.push_back(w);
                            try_kid(extra, move(ws2));
                        }
                        if (!res && !aborted && extra > 0 && (v | sa) == ALL64) {
                            vector<u128> ws2 = r;
                            ws2.push_back(w);
                            ws2.push_back(a);
                            try_kid(extra - 1, move(ws2));
                        }
                        if (!res && !aborted && extra > 0 && (v | sb) == ALL64) {
                            vector<u128> ws2 = r;
                            ws2.push_back(w);
                            ws2.push_back(b);
                            try_kid(extra - 1, move(ws2));
                        }
                        if (!res && !aborted && extra >= 2 && (v | sa | sb) == ALL64) {
                            vector<u128> ws2 = r;
                            ws2.push_back(w);
                            ws2.push_back(a);
                            ws2.push_back(b);
                            try_kid(extra - 2, move(ws2));
                        }
                    }
                }
            }
        }
        memo[key] = {res, sz};
        return {res, sz};
    }

    pair<bool, u64> run(int k, const vector<u128>& inputs) {
        memo.clear();
        aborted = false;
        u64 total = 0;
        bool found = false;
        int m = (int)inputs.size();
        for (int mask = 1; mask < (1 << m) && !found && !aborted; ++mask) {
            int L = __builtin_popcount(mask);
            if (L > k + 1) continue;
            vector<u128> ws;
            u64 c = 0;
            for (int i = 0; i < m; ++i) {
                if ((mask >> i) & 1) {
                    ws.push_back(inputs[i]);
                    c |= sep(inputs[i]);
                }
            }
            if (c != ALL64) continue;
            sort(ws.begin(), ws.end());
            auto [got, sz] = opt(k, k + 1 - L, ws);
            if (aborted || total + sz > budget) {
                aborted = true;
                break;
            }
            total += sz;
            if (got) found = true;
        }
        if (aborted) return {true, budget + 1};
        return {found, total};
    }
};

// Cofactor matching Lean's `FreeAIG.cofactorAt` (Fin.insertNth)
static u128 cofactor_at(u128 T, int n, int pin, int val) {
    int N2 = 1 << (n - 1);
    u128 g = 0;
    int low_mask = (1 << pin) - 1;
    for (int x = 0; x < N2; ++x) {
        int lo = x & low_mask;
        int hi = x >> pin;
        int full = lo | (val << pin) | (hi << (pin + 1));
        if ((T >> full) & 1) g |= ((u128)1 << x);
    }
    return g;
}

// Returns witness x in 0..(2^(n-1)-1) where cofactor 0 and cofactor 1 differ, or -1 if independent
static int dep_witness(u128 g0, u128 g1, int n_minus_1) {
    u128 diff = g0 ^ g1;
    if (diff == 0) return -1;
    int N2 = 1 << n_minus_1;
    for (int x = 0; x < N2; ++x) {
        if ((diff >> x) & 1) return x;
    }
    return -1;
}

static bool fn_is_const(u128 T, int n) {
    if (T == 0) return true;
    int N = 1 << n;
    u128 full = (N == 128) ? ~(u128)0 : (((u128)1 << N) - 1);
    return (T & full) == full;
}

static int active_count(u128 T, int n) {
    int cnt = 0;
    int N = 1 << n;
    for (int i = 0; i < n; ++i) {
        for (int x = 0; x < N; ++x) {
            if (((T >> x) & 1) != ((T >> (x ^ (1 << i))) & 1)) {
                cnt++;
                break;
            }
        }
    }
    return cnt;
}

static vector<pair<int,int>> boundary_pairs(u128 g, int n, int maxd) {
    int N = 1 << n;
    vector<int> minterms, maxterms, tr, fa;
    for (int x = 0; x < N; ++x) {
        if ((g >> x) & 1) {
            tr.push_back(x);
            bool mn = true;
            for (int i = 0; i < n; ++i)
                if (((x >> i) & 1) && ((g >> (x ^ (1 << i))) & 1)) { mn = false; break; }
            if (mn) minterms.push_back(x);
        } else {
            fa.push_back(x);
            bool mx = true;
            for (int i = 0; i < n; ++i)
                if (!((x >> i) & 1) && !((g >> (x ^ (1 << i))) & 1)) { mx = false; break; }
            if (mx) maxterms.push_back(x);
        }
    }
    vector<pair<int,int>> P;
    set<pair<int,int>> seen;
    for (int t : minterms) {
        for (int f : maxterms) {
            if (__builtin_popcount(t ^ f) <= maxd) {
                P.push_back({t, f});
                seen.insert({t, f});
            }
        }
    }
    // Always include all Hamming-distance-1 boundary pairs
    for (int t : tr) {
        for (int f : fa) {
            if (__builtin_popcount(t ^ f) == 1 && !seen.count({t, f})) {
                P.push_back({t, f});
                seen.insert({t, f});
            }
        }
    }
    // If still very few pairs, also include distance <= maxd over all tr x fa
    if (P.size() < 64 && maxd >= 2 && N <= 32) {
        for (int t : tr) {
            for (int f : fa) {
                if (__builtin_popcount(t ^ f) <= maxd && !seen.count({t, f})) {
                    P.push_back({t, f});
                    seen.insert({t, f});
                }
            }
        }
    }
    sort(P.begin(), P.end(), [](auto a, auto b) {
        int da = __builtin_popcount(a.first ^ a.second);
        int db = __builtin_popcount(b.first ^ b.second);
        if (da != db) return da < db;
        return a < b;
    });
    return P;
}

// Pack EXACTLY 64 pairs (repeating cyclically if < 64) into n BitVec 128 words.
// Returns empty vector if words are not pairwise distinct (Lean requires inputs.Nodup!).
static vector<u128> pack64(const vector<pair<int,int>>& sel, int n) {
    if (sel.empty()) return {};
    vector<u128> words(n, 0);
    int m = (int)sel.size();
    for (int i = 0; i < n; ++i) {
        u64 lo = 0, hi = 0;
        for (int j = 0; j < 64; ++j) {
            auto [t, f] = sel[j % m];
            if ((t >> i) & 1) lo |= (1ULL << j);
            if ((f >> i) & 1) hi |= (1ULL << j);
        }
        words[i] = ((u128)hi << 64) | (u128)lo;
    }
    // Check Nodup
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (words[i] == words[j]) return {};
        }
    }
    return words;
}

struct LeafCert {
    bool ok = false;
    u64 tree = UINT64_MAX;
    vector<u128> words;
};

struct LeafKey {
    int n, need;
    u64 budget;
    u128 g;
    bool operator==(const LeafKey& o) const {
        return n == o.n && need == o.need && budget == o.budget && g == o.g;
    }
};
struct LeafKeyHash {
    size_t operator()(const LeafKey& a) const noexcept {
        u64 lo = (u64)a.g, hi = (u64)(a.g >> 64);
        u64 h = lo ^ (hi * 0x9e3779b97f4a7c15ULL);
        h ^= ((u64)a.n << 40) ^ ((u64)a.need << 32) ^ a.budget;
        return (size_t)h;
    }
};

static unordered_map<LeafKey, LeafCert, LeafKeyHash> g_leaf_cache;

static LeafCert cert_leaf(u128 g, int n, int need, u64 budget, int tries) {
    if (need <= 0) return {true, 0, {}};
    if (fn_is_const(g, n)) return {false, UINT64_MAX, {}};
    if (active_count(g, n) < n) return {false, UINT64_MAX, {}}; // let cofactor eliminate dummy vars first
    int max_cap = (n <= 3) ? 4 : (n == 4 ? 7 : (n == 5 ? 8 : 9));
    if (need > max_cap) return {false, UINT64_MAX, {}};

    LeafKey lk{n, need, budget, g};
    auto it = g_leaf_cache.find(lk);
    if (it != g_leaf_cache.end()) return it->second;

    int k = need - 1;
    LeafCert best;
    mt19937 rng(20261130 + n * 1009 + need * 37);

    vector<int> maxds = (n <= 4) ? vector<int>{1, 2, n} : vector<int>{1, 2, 3, n};
    for (int md : maxds) {
        auto P = boundary_pairs(g, n, md);
        if (P.empty()) continue;
        int nt = ((int)P.size() > 64) ? tries : 1;
        for (int t = 0; t < nt; ++t) {
            vector<pair<int,int>> sel;
            if ((int)P.size() <= 64) {
                sel = P;
            } else if (t == 0) {
                sel.assign(P.begin(), P.begin() + 64);
            } else {
                sel = P;
                shuffle(sel.begin(), sel.end(), rng);
                sel.resize(64);
                sort(sel.begin(), sel.end());
            }
            auto words = pack64(sel, n);
            if (words.empty()) continue;
            LiveSearch ls;
            ls.budget = min(budget, best.ok ? best.tree : budget);
            auto [found, tr] = ls.run(k, words);
            if (!found && tr <= budget && tr < best.tree) {
                best.ok = true;
                best.tree = tr;
                best.words = move(words);
                if (best.tree <= 500) {
                    g_leaf_cache[lk] = best;
                    return best;
                }
            }
        }
        if (best.ok && best.tree <= 1500) break;
    }
    g_leaf_cache[lk] = best;
    return best;
}

struct Node {
    string kind; // "leaf", "one", "two"
    int n = 0;
    int m = 0;   // lower bound proved at this node
    int pin = -1;
    int val = 0; // for "one"
    int dep = 0; // witness x for dep
    u64 total_tree = 0;
    vector<u128> words; // for "leaf"
    shared_ptr<Node> c0, c1;
};

struct PlanKey {
    int n, need, max_leaf;
    u64 budget;
    u128 T;
    bool operator==(const PlanKey& o) const {
        return n == o.n && need == o.need && max_leaf == o.max_leaf && budget == o.budget && T == o.T;
    }
};
struct PlanKeyHash {
    size_t operator()(const PlanKey& a) const noexcept {
        u64 lo = (u64)a.T, hi = (u64)(a.T >> 64);
        u64 h = lo ^ (hi * 0x9e3779b97f4a7c15ULL);
        h ^= ((u64)a.n << 48) ^ ((u64)a.need << 40) ^ ((u64)a.max_leaf << 32) ^ a.budget;
        return (size_t)h;
    }
};

static unordered_map<PlanKey, shared_ptr<Node>, PlanKeyHash> g_plan_cache;

static shared_ptr<Node> plan_lb(u128 T, int n, int need, int max_leaf, u64 budget, int tries) {
    if (need <= 0) return nullptr;
    if (fn_is_const(T, n)) return nullptr;
    if (n <= 1) return nullptr;

    PlanKey pk{n, need, max_leaf, budget, T};
    auto it = g_plan_cache.find(pk);
    if (it != g_plan_cache.end()) return it->second;

    // 1) If a dummy variable exists (independent of T), restrict it immediately via cofactorAt?
    // Actually FreeAIG.Has.cofactorAt preserves the SAME bound without losing any gates!
    // Wait: we can emit a "drop" node using Has.cofactorAt when dep == -1!
    for (int pin = 0; pin < n; ++pin) {
        u128 g0 = cofactor_at(T, n, pin, 0);
        u128 g1 = cofactor_at(T, n, pin, 1);
        if (g0 == g1) {
            auto sub = plan_lb(g0, n - 1, need, max_leaf, budget, tries);
            if (sub) {
                auto nd = make_shared<Node>();
                nd->kind = "drop";
                nd->n = n;
                nd->m = need;
                nd->pin = pin;
                nd->val = 0;
                nd->total_tree = sub->total_tree;
                nd->c0 = sub;
                g_plan_cache[pk] = nd;
                return nd;
            }
            g_plan_cache[pk] = nullptr;
            return nullptr;
        }
    }

    // 2) Try direct leaf if n <= max_leaf
    if (n <= max_leaf) {
        auto lc = cert_leaf(T, n, need, budget, tries);
        if (lc.ok) {
            auto nd = make_shared<Node>();
            nd->kind = "leaf";
            nd->n = n;
            nd->m = need;
            nd->total_tree = lc.tree;
            nd->words = move(lc.words);
            g_plan_cache[pk] = nd;
            return nd;
        }
    }

    if (n <= 3) {
        g_plan_cache[pk] = nullptr;
        return nullptr;
    }

    // 3) Try twoCofactorsLower (+2) first, then oneCofactorLower (+1)
    // Prefer pins with balanced non-constant cofactors
    shared_ptr<Node> best = nullptr;
    for (int pin = 0; pin < n; ++pin) {
        u128 g0 = cofactor_at(T, n, pin, 0);
        u128 g1 = cofactor_at(T, n, pin, 1);
        int dep = dep_witness(g0, g1, n - 1);
        if (dep < 0) continue;
        bool c0_const = fn_is_const(g0, n - 1);
        bool c1_const = fn_is_const(g1, n - 1);

        if (!c0_const && !c1_const && need >= 3) {
            auto sub0 = plan_lb(g0, n - 1, need - 2, max_leaf, budget, tries);
            if (sub0) {
                auto sub1 = plan_lb(g1, n - 1, need - 2, max_leaf, budget, tries);
                if (sub1) {
                    u64 tot = sub0->total_tree + sub1->total_tree;
                    if (!best || tot < best->total_tree) {
                        auto nd = make_shared<Node>();
                        nd->kind = "two";
                        nd->n = n;
                        nd->m = need;
                        nd->pin = pin;
                        nd->dep = dep;
                        nd->total_tree = tot;
                        nd->c0 = sub0;
                        nd->c1 = sub1;
                        best = nd;
                        if (tot <= 1500) break;
                    }
                }
            }
        }
    }
    if (best && best->total_tree <= 1500) {
        g_plan_cache[pk] = best;
        return best;
    }

    for (int pin = 0; pin < n; ++pin) {
        u128 g0 = cofactor_at(T, n, pin, 0);
        u128 g1 = cofactor_at(T, n, pin, 1);
        int dep = dep_witness(g0, g1, n - 1);
        if (dep < 0) continue;
        if (!fn_is_const(g0, n - 1) && need >= 2) {
            auto sub0 = plan_lb(g0, n - 1, need - 1, max_leaf, budget, tries);
            if (sub0 && (!best || sub0->total_tree < best->total_tree)) {
                auto nd = make_shared<Node>();
                nd->kind = "one";
                nd->n = n;
                nd->m = need;
                nd->pin = pin;
                nd->val = 0;
                nd->dep = dep;
                nd->total_tree = sub0->total_tree;
                nd->c0 = sub0;
                best = nd;
                if (best->total_tree <= 1500) break;
            }
        }
        if (!fn_is_const(g1, n - 1) && need >= 2) {
            auto sub1 = plan_lb(g1, n - 1, need - 1, max_leaf, budget, tries);
            if (sub1 && (!best || sub1->total_tree < best->total_tree)) {
                auto nd = make_shared<Node>();
                nd->kind = "one";
                nd->n = n;
                nd->m = need;
                nd->pin = pin;
                nd->val = 1;
                nd->dep = dep;
                nd->total_tree = sub1->total_tree;
                nd->c0 = sub1;
                best = nd;
                if (best->total_tree <= 1500) break;
            }
        }
    }

    g_plan_cache[pk] = best;
    return best;
}

static string hex128(u128 w) {
    u64 hi = (u64)(w >> 64);
    u64 lo = (u64)w;
    char buf[40];
    snprintf(buf, sizeof(buf), "0x%016llx%016llx", (unsigned long long)hi, (unsigned long long)lo);
    return string(buf);
}

static void emit_json(const shared_ptr<Node>& nd, ostream& os) {
    os << "{\"kind\":\"" << nd->kind << "\",\"n\":" << nd->n << ",\"m\":" << nd->m
       << ",\"tree\":" << nd->total_tree;
    if (nd->kind == "leaf") {
        os << ",\"words\":[";
        for (size_t i = 0; i < nd->words.size(); ++i) {
            if (i) os << ",";
            os << "\"" << hex128(nd->words[i]) << "\"";
        }
        os << "]";
    } else if (nd->kind == "drop") {
        os << ",\"pin\":" << nd->pin << ",\"val\":" << nd->val << ",\"c0\":";
        emit_json(nd->c0, os);
    } else if (nd->kind == "one") {
        os << ",\"pin\":" << nd->pin << ",\"val\":" << nd->val << ",\"dep\":" << nd->dep << ",\"c0\":";
        emit_json(nd->c0, os);
    } else if (nd->kind == "two") {
        os << ",\"pin\":" << nd->pin << ",\"dep\":" << nd->dep << ",\"c0\":";
        emit_json(nd->c0, os);
        os << ",\"c1\":";
        emit_json(nd->c1, os);
    }
    os << "}";
}

static u128 parse_u128(const string& s) {
    u128 v = 0;
    if (s.size() > 2 && s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) {
        for (size_t i = 2; i < s.size(); ++i) {
            char c = s[i];
            int d = (c >= '0' && c <= '9') ? (c - '0') :
                    (c >= 'a' && c <= 'f') ? (c - 'a' + 10) : (c - 'A' + 10);
            v = (v << 4) | d;
        }
    } else {
        for (char c : s) v = v * 10 + (c - '0');
    }
    return v;
}

int main(int argc, char** argv) {
    // Usage: mono7_search <n> <T_decimal_or_hex> <target_lb> <max_leaf> <budget> <tries>
    if (argc < 7) {
        cerr << "usage: mono7_search n T target max_leaf budget tries\n";
        return 2;
    }
    int n = atoi(argv[1]);
    u128 T = parse_u128(argv[2]);
    int target = atoi(argv[3]);
    int max_leaf = atoi(argv[4]);
    u64 budget = strtoull(argv[5], nullptr, 10);
    int tries = atoi(argv[6]);

    // Progressive passes up to (max_leaf, budget) to always pick the smallest/fastest Lean proof!
    struct Pass { int ml; u64 bud; int tr; };
    vector<Pass> passes;
    if (max_leaf >= 3) passes.push_back({3, min(budget, (u64)500), min(tries, 5)});
    if (max_leaf >= 4) passes.push_back({4, min(budget, (u64)1500), min(tries, 10)});
    if (max_leaf >= 5) passes.push_back({5, min(budget, (u64)4000), min(tries, 15)});
    if (max_leaf >= 6) passes.push_back({6, min(budget, (u64)4000), min(tries, 15)});
    if (max_leaf >= 5 && budget > 4000) passes.push_back({5, budget, tries});
    if (max_leaf >= 6 && budget > 4000) passes.push_back({6, budget, tries});

    shared_ptr<Node> ans = nullptr;
    for (auto& p : passes) {
        ans = plan_lb(T, n, target, p.ml, p.bud, p.tr);
        if (ans) break;
    }

    if (!ans) {
        cout << "{\"ok\":false}\n";
        return 0;
    }
    cout << "{\"ok\":true,\"lb\":" << ans->m << ",\"total_tree\":" << ans->total_tree << ",\"proof\":";
    emit_json(ans, cout);
    cout << "}\n";
    return 0;
}
"""


def get_search_binary():
    """Compile and cache the embedded C++17 search binary."""
    h = hashlib.sha256(CPP_SOURCE.encode("utf-8")).hexdigest()[:12]
    cache_dir = os.environ.get("MONO7_CACHE_DIR", tempfile.gettempdir())
    os.makedirs(cache_dir, exist_ok=True)
    bin_path = os.path.join(cache_dir, f"mono7_search_{h}")
    if os.path.isfile(bin_path) and os.access(bin_path, os.X_OK):
        return bin_path
    src_path = os.path.join(cache_dir, f"mono7_search_{h}.cpp")
    tmp_bin = f"{bin_path}.{os.getpid()}.tmp"
    with open(src_path, "w", encoding="utf-8") as f:
        f.write(CPP_SOURCE)
    subprocess.run(
        ["g++", "-O3", "-std=c++17", src_path, "-o", tmp_bin],
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    os.replace(tmp_bin, bin_path)
    return bin_path


def prove_lower_bound(n, T, target, max_leaf=6, budget=3_000_000, tries=20, timeout=30, stop_event=None):
    """Run C++ FreeAIG gate-elimination + live-set search for lower bound `target <= binCount`."""
    bin_path = get_search_binary()
    p = subprocess.Popen(
        [bin_path, str(n), str(T), str(target), str(max_leaf), str(budget), str(tries)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    t0 = time.time()
    try:
        while p.poll() is None:
            if (stop_event is not None and stop_event.is_set()) or (time.time() - t0 >= timeout):
                p.kill()
                p.wait()
                return None
            time.sleep(0.05)
        out, _ = p.communicate(timeout=2)
    except Exception:
        p.kill()
        p.wait()
        return None
    if p.returncode != 0 or not out.strip():
        return None
    data = json.loads(out.strip())
    return data if data.get("ok") else None


def find_fast_lower_bound(n, T, lo=6, hi=12):
    """Quickly find the highest lower bound achievable with tiny Lean-fast leaves (<=2500 nodes)."""
    best = None
    for b in range(lo, hi + 1):
        res = prove_lower_bound(n, T, b, max_leaf=5, budget=2_500, tries=10, timeout=8)
        if res:
            best = res
        else:
            break
    return best


def find_cadical(preferred=None):
    """Locate a CaDiCaL binary on frodo, cn19, or an21."""
    cands = []
    if preferred:
        cands.append(preferred)
    if os.environ.get("CADICAL"):
        cands.append(os.environ["CADICAL"])
    cands.extend([
        "/scratch/atowell/pnp/tools/cadical2/build/cadical",
        "/scratch/atowell/pnp/tools/cadical/build/cadical",
        "/scratch/atowell/pnp/tools/cadical",
        shutil.which("cadical"),
    ])
    for c in cands:
        if c and os.path.isfile(c) and os.access(c, os.X_OK):
            return c
    return None


def minterms_maxterms(n, T):
    """Exact monotone boundary points: minterms (val=1) and maxterms (val=0)."""
    N = 1 << n
    rows, vals = [], []
    for x in range(N):
        if (T >> x) & 1:
            if all(not ((T >> (x ^ (1 << i))) & 1) for i in range(n) if (x >> i) & 1):
                rows.append(x)
                vals.append(1)
        else:
            if all(((T >> (x ^ (1 << i))) & 1) for i in range(n) if not ((x >> i) & 1)):
                rows.append(x)
                vals.append(0)
    return rows, vals


def is_monotone(n, T):
    N = 1 << n
    for x in range(N):
        if (T >> x) & 1:
            for i in range(n):
                if not ((x >> i) & 1):
                    if not ((T >> (x | (1 << i))) & 1):
                        return False
    return True


def _build_cnf_op_amo(n, T, S, sym=True):
    rows, vals = minterms_maxterms(n, T)
    R = len(rows)
    nv = 0

    def new():
        nonlocal nv
        nv += 1
        return nv

    cls = []
    val = [[new() for _ in range(R)] for _ in range(S)]
    op_or = [new() for _ in range(S)]

    def lit(t, w, pos=True):
        if w < n:
            return (((rows[t] >> w) & 1) == 1) == pos
        v = val[w - n][t]
        return v if pos else -v

    def add(guard, lits):
        out = list(guard)
        for l in lits:
            if l is True:
                return
            if l is False:
                continue
            out.append(l)
        cls.append(out)

    sel = []
    for k in range(S):
        g = n + k
        ch = {}
        for a in range(g):
            for b in range(a + 1, g):
                ch[(a, b)] = new()
        sel.append(ch)
        vs = list(ch.values())
        cls.append(vs)
        if len(vs) > 1:
            s_aux = [new() for _ in range(len(vs) - 1)]
            cls.append([-vs[0], s_aux[0]])
            for i in range(1, len(vs) - 1):
                cls.append([-vs[i], s_aux[i]])
                cls.append([-s_aux[i - 1], s_aux[i]])
                cls.append([-vs[i], -s_aux[i - 1]])
            cls.append([-vs[-1], -s_aux[-1]])
        o = op_or[k]
        for (a, b), s in ch.items():
            for t in range(R):
                x = val[k][t]
                add([-s, o], [-x, lit(t, a)])
                add([-s, o], [-x, lit(t, b)])
                add([-s, o], [x, lit(t, a, False), lit(t, b, False)])
                add([-s, -o], [x, lit(t, a, False)])
                add([-s, -o], [x, lit(t, b, False)])
                add([-s, -o], [-x, lit(t, a), lit(t, b)])

    for k in range(S - 1):
        w = n + k
        readers = [s for j in range(k + 1, S) for (a, b), s in sel[j].items() if w in (a, b)]
        cls.append(readers)

    if sym:
        for k in range(S - 1):
            g = n + k
            for ab, x in sel[k].items():
                for cd, y in sel[k + 1].items():
                    if g not in cd and cd < ab:
                        cls.append([-x, -y])

    for t in range(R):
        cls.append([val[S - 1][t] if vals[t] else -val[S - 1][t]])

    return nv, cls, {"kind": "op_amo", "sel": sel, "op_or": op_or}


def _build_cnf_direct(n, T, S, sym=False):
    rows, vals = minterms_maxterms(n, T)
    R = len(rows)
    nv = 0

    def new():
        nonlocal nv
        nv += 1
        return nv

    cls = []
    val = [[new() for _ in range(R)] for _ in range(S)]

    def lit(t, w, pos=True):
        if w < n:
            return (((rows[t] >> w) & 1) == 1) == pos
        v = val[w - n][t]
        return v if pos else -v

    def add(guard, lits):
        out = list(guard)
        for l in lits:
            if l is True:
                return
            if l is False:
                continue
            out.append(l)
        cls.append(out)

    sel = []
    for k in range(S):
        g = n + k
        ch = {}
        for a in range(g):
            for b in range(a + 1, g):
                ch[("and", a, b)] = new()
                ch[("or", a, b)] = new()
        sel.append(ch)
        cls.append(list(ch.values()))
        for (op, a, b), s in ch.items():
            for t in range(R):
                x = val[k][t]
                if op == "and":
                    add([-s], [-x, lit(t, a)])
                    add([-s], [-x, lit(t, b)])
                    add([-s], [x, lit(t, a, False), lit(t, b, False)])
                else:
                    add([-s], [x, lit(t, a, False)])
                    add([-s], [x, lit(t, b, False)])
                    add([-s], [-x, lit(t, a), lit(t, b)])

    for k in range(S - 1):
        w = n + k
        readers = [s for j in range(k + 1, S) for (_, a, b), s in sel[j].items() if w in (a, b)]
        cls.append(readers)

    if sym:
        pv = []
        for ch in sel:
            groups = {}
            for (_, a, b), v in ch.items():
                groups.setdefault((a, b), []).append(v)
            d = {}
            for ab, vs in groups.items():
                y = new()
                for v in vs:
                    cls.append([-v, y])
                cls.append([-y] + vs)
                d[ab] = y
            pv.append(d)
        for k in range(S - 1):
            g = n + k
            for ab, x in pv[k].items():
                for cd, y in pv[k + 1].items():
                    if g not in cd and cd < ab:
                        cls.append([-x, -y])

    for t in range(R):
        cls.append([val[S - 1][t] if vals[t] else -val[S - 1][t]])

    return nv, cls, {"kind": "direct", "sel": sel}


def verify_monotone_circuit(n, gates, out_wire, T):
    """Exact verification over all 2^n inputs."""
    N = 1 << n
    # Bit-parallel evaluation across all 2^n inputs using Python ints!
    mask = (1 << N) - 1
    wires = []
    for i in range(n):
        w = 0
        for x in range(N):
            if (x >> i) & 1:
                w |= 1 << x
        wires.append(w)
    for k, (op, a, b) in enumerate(gates):
        if a >= n + k or b >= n + k:
            return False
        if op == "and":
            wires.append(wires[a] & wires[b])
        elif op == "or":
            wires.append(wires[a] | wires[b])
        else:
            return False
    return (wires[out_wire] & mask) == (T & mask)


def _decode_model(pos_vars, meta, n):
    gates = []
    if meta["kind"] == "op_amo":
        for k, ch in enumerate(meta["sel"]):
            a, b = next(ab for ab, v in ch.items() if v in pos_vars)
            op = "or" if meta["op_or"][k] in pos_vars else "and"
            gates.append((op, a, b))
    else:
        for ch in meta["sel"]:
            op, a, b = next(key for key, v in ch.items() if v in pos_vars)
            gates.append((op, a, b))
    return gates, n + len(gates) - 1


def synthesize_monotone(n, T, S, threads=4, timeout=45.0, cadical_path=None, stop_event=None):
    """Synthesize a monotone circuit of size S for n-input monotone function T.

    Returns dict {"gates": [...], "output": int, "size": S} on SAT,
    "UNSAT" if proven UNSAT, or None on timeout.
    """
    assert is_monotone(n, T), "Target function is not monotone"
    cadical = find_cadical(cadical_path)
    if cadical is None:
        # Fallback to pysat Cadical153 if available
        from pysat.solvers import Cadical153
        nv, cls, meta = _build_cnf_op_amo(n, T, S, sym=True)
        with Cadical153(bootstrap_with=cls) as solver:
            if not solver.solve():
                return "UNSAT"
            pos = {l for l in solver.get_model() if l > 0}
        gates, out_w = _decode_model(pos, meta, n)
        assert verify_monotone_circuit(n, gates, out_w, T)
        return {"gates": gates, "output": out_w, "size": S}

    # Diverse CNF portfolio: default CaDiCaL (inprocessing ON!) first on both encodings,
    # then varied seeds + --sat variants.
    configs = [
        ("op_amo", True, []),
        ("direct", False, []),
        ("op_amo", True, ["--seed=1"]),
        ("direct", False, ["--seed=1"]),
        ("op_amo", False, ["--seed=2"]),
        ("direct", True, ["--seed=2"]),
        ("op_amo", True, ["--sat", "--seed=3"]),
        ("direct", False, ["--sat", "--seed=3"]),
    ][: max(1, min(threads, 8))]

    cnf_cache = {}
    tmp_files = []
    procs = []
    t0 = time.time()
    try:
        for kind, sym, flags in configs:
            key = (kind, sym)
            if key not in cnf_cache:
                if kind == "op_amo":
                    nv, cls, meta = _build_cnf_op_amo(n, T, S, sym=sym)
                else:
                    nv, cls, meta = _build_cnf_direct(n, T, S, sym=sym)
                f = tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False)
                f.write(f"p cnf {nv} {len(cls)}\n")
                for c in cls:
                    f.write(" ".join(map(str, c)) + " 0\n")
                f.close()
                tmp_files.append(f.name)
                cnf_cache[key] = (f.name, meta)
            cnf_path, meta = cnf_cache[key]
            out_f = tempfile.NamedTemporaryFile("w+", suffix=".out", delete=False)
            out_path = out_f.name
            out_f.close()
            tmp_files.append(out_path)
            p = subprocess.Popen(
                [cadical] + flags + [cnf_path],
                stdout=open(out_path, "w"),
                stderr=subprocess.DEVNULL,
            )
            procs.append((p, out_path, meta))

        while time.time() - t0 < timeout:
            if stop_event is not None and stop_event.is_set():
                return None
            alive = False
            for p, out_path, meta in procs:
                rc = p.poll()
                if rc is None:
                    alive = True
                elif rc == 10:  # SAT
                    pos = set()
                    with open(out_path, "r") as fh:
                        for line in fh:
                            if line.startswith("v "):
                                for tok in line.split()[1:]:
                                    iv = int(tok)
                                    if iv > 0:
                                        pos.add(iv)
                    gates, out_w = _decode_model(pos, meta, n)
                    assert verify_monotone_circuit(n, gates, out_w, T), "Decoded circuit failed verification!"
                    return {"gates": gates, "output": out_w, "size": S}
                elif rc == 20:  # UNSAT
                    return "UNSAT"
            if not alive:
                break
            time.sleep(0.05)
        return None
    finally:
        for p, _, _ in procs:
            if p.poll() is None:
                p.kill()
                try:
                    p.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    pass
        for fn in tmp_files:
            try:
                os.unlink(fn)
            except OSError:
                pass
