#include <bits/stdc++.h>
using namespace std;

int main() {
    vector<int> A, B;
    for (int m = 0; m < 32; m++) {
        int pc = __builtin_popcount(m);
        if (pc == 1 || pc == 2) A.push_back(m);
        else if (pc == 3) B.push_back(m);
    }
    uint16_t fullA = (1 << 15) - 1;
    int fullB = (1 << 10) - 1;
    int litA[10] = {}, litB[10] = {};
    for (int i = 0; i < 5; i++) {
        for (int a = 0; a < 15; a++)
            if (((A[a] >> i) & 1) == 0) litA[i] |= (1 << a); else litA[5 + i] |= (1 << a);
        for (int b = 0; b < 10; b++)
            if (((B[b] >> i) & 1) == 1) litB[i] |= (1 << b); else litB[5 + i] |= (1 << b);
    }
    int permA[120][15], permB[120][10], invP[120], perms[120][5];
    int p[5] = {0, 1, 2, 3, 4}, pidx = 0;
    do {
        for (int i = 0; i < 5; i++) perms[pidx][i] = p[i];
        for (int a = 0; a < 15; a++) {
            int x = A[a], y = 0;
            for (int i = 0; i < 5; i++) if ((x >> i) & 1) y |= (1 << p[i]);
            permA[pidx][a] = find(A.begin(), A.end(), y) - A.begin();
        }
        for (int b = 0; b < 10; b++) {
            int x = B[b], y = 0;
            for (int i = 0; i < 5; i++) if ((x >> i) & 1) y |= (1 << p[i]);
            permB[pidx][b] = find(B.begin(), B.end(), y) - B.begin();
        }
        pidx++;
    } while (next_permutation(p, p + 5));
    for (int i = 0; i < 120; i++)
        for (int j = 0; j < 120; j++) {
            bool ok = true;
            for (int k = 0; k < 5; k++) if (perms[j][perms[i][k]] != k) ok = false;
            if (ok) { invP[i] = j; break; }
        }
    auto applyB = [&](int pi, int b) {
        int out = 0;
        for (int i = 0; i < 10; i++) if ((b >> i) & 1) out |= (1 << permB[pi][i]);
        return out;
    };
    auto applyA = [&](int pi, uint16_t a) {
        uint16_t out = 0;
        for (int i = 0; i < 15; i++) if ((a >> i) & 1) out |= (1 << permA[pi][i]);
        return out;
    };
    vector<int> canonIdx(1024, -1), canonPerm(1024, 0), canonRep;
    for (int b = 1; b < 1024; b++) {
        int best = 1e9, bestPi = 0;
        for (int pi = 0; pi < 120; pi++) {
            int nb = applyB(pi, b);
            if (nb < best) { best = nb; bestPi = pi; }
        }
        int id = find(canonRep.begin(), canonRep.end(), best) - canonRep.begin();
        if (id == (int)canonRep.size()) canonRep.push_back(best);
        canonIdx[b] = id; canonPerm[b] = bestPi;
    }
    for (int id = 0; id < (int)canonRep.size(); id++) canonPerm[canonRep[id]] = 0;
    int nOrb = canonRep.size(), fullOrb = canonIdx[fullB];

    struct Split { int b1, b2, o1, p1inv, o2, p2inv; };
    vector<vector<Split>> orbSplits(nOrb);
    vector<vector<int>> orbStab(nOrb);
    for (int id = 0; id < nOrb; id++) {
        int b = canonRep[id];
        for (int pi = 0; pi < 120; pi++) if (applyB(pi, b) == b) orbStab[id].push_back(pi);
        set<int> seen;
        for (int b1 = (b - 1) & b; b1 > 0; b1 = (b1 - 1) & b) {
            int b2 = b ^ b1;
            if (b1 > b2) continue;
            int mn = min(b1, b2);
            for (int pi : orbStab[id]) {
                int c1 = applyB(pi, b1), c2 = applyB(pi, b2);
                mn = min(mn, min(c1, c2));
            }
            if (seen.insert(mn).second)
                orbSplits[id].push_back({b1, b2, canonIdx[b1], invP[canonPerm[b1]], canonIdx[b2], invP[canonPerm[b2]]});
        }
    }
    auto add_maximal = [](vector<uint16_t>& v, uint16_t m) {
        for (uint16_t x : v) if ((x & m) == m) return;
        size_t j = 0;
        for (size_t i = 0; i < v.size(); i++)
            if ((m & v[i]) != v[i]) v[j++] = v[i];
        v.resize(j);
        v.push_back(m);
    };
    auto compute_closure = [&](vector<vector<vector<uint16_t>>> U, int startS = 1) {
        for (int s = startS; s <= 13; s++) {
            for (int id = 0; id < nOrb; id++) {
                if (U[s][id].size() == 1 && U[s][id][0] == fullA) continue;
                vector<uint16_t> cur = U[s][id];
                if (s > 1) {
                    for (uint16_t a : U[s - 1][id]) add_maximal(cur, a);
                    if (!(cur.size() == 1 && cur[0] == fullA)) {
                        for (int s1 = 1; s1 <= s / 2; s1++)
                            for (uint16_t a1 : U[s1][id])
                                for (uint16_t a2 : U[s - s1][id])
                                    add_maximal(cur, a1 | a2);
                    }
                    if (!(cur.size() == 1 && cur[0] == fullA)) {
                        for (auto& sp : orbSplits[id]) {
                            for (int s1 = 1; s1 < s; s1++) {
                                const auto& v1 = U[s1][sp.o1];
                                const auto& v2 = U[s - s1][sp.o2];
                                if (v1.empty() || v2.empty()) continue;
                                vector<uint16_t> m1(v1.size()), m2(v2.size());
                                for (size_t i = 0; i < v1.size(); i++) m1[i] = applyA(sp.p1inv, v1[i]);
                                for (size_t i = 0; i < v2.size(); i++) m2[i] = applyA(sp.p2inv, v2[i]);
                                for (uint16_t a1 : m1)
                                    for (uint16_t a2 : m2)
                                        add_maximal(cur, a1 & a2);
                            }
                        }
                    }
                }
                vector<uint16_t> closed;
                for (uint16_t a : cur) {
                    if (a == fullA) { closed = {fullA}; break; }
                    for (int pi : orbStab[id]) add_maximal(closed, applyA(pi, a));
                }
                sort(closed.begin(), closed.end());
                U[s][id] = std::move(closed);
            }
        }
        return U;
    };
    auto is_valid = [&](const vector<vector<vector<uint16_t>>>& V) {
        for (uint16_t a : V[13][fullOrb]) if (a == fullA) return false;
        return true;
    };
    auto score = [&](const vector<vector<vector<uint16_t>>>& V) {
        long long steps = 0;
        for (int s = 2; s <= 13; s++)
            for (int id = 0; id < nOrb; id++) {
                if (V[s][id].size() == 1 && V[s][id][0] == fullA) continue;
                long long pairs = 0;
                for (int s1 = 1; s1 <= s / 2; s1++) pairs += V[s1][id].size() * V[s - s1][id].size();
                for (auto& sp : orbSplits[id])
                    for (int s1 = 1; s1 < s; s1++) pairs += V[s1][sp.o1].size() * V[s - s1][sp.o2].size();
                steps += pairs * (long long)V[s][id].size();
            }
        return steps;
    };

    vector<vector<vector<uint16_t>>> U(14, vector<vector<uint16_t>>(nOrb));
    ifstream in("cert576.txt");
    int s, id, cnt;
    while (in >> s >> id >> cnt) {
        U[s][id].resize(cnt);
        for (int i = 0; i < cnt; i++) in >> U[s][id][i];
    }
    U = compute_closure(U, 1);
    cout << "Start score=" << score(U) << endl;

    // Try replacing U[s][id] with U[s2][id] (for s2 > s) whenever score decreases!
    for (int pass = 0; pass < 3; pass++) {
        for (int s = 12; s >= 1; s--) {
            for (int id = 0; id < nOrb; id++) {
                if (U[s][id].size() <= 1) continue;
                long long bestSc = score(U);
                int bestS2 = -1;
                for (int s2 = s + 1; s2 <= 13; s2++) {
                    if (U[s2][id].size() >= U[s][id].size()) continue;
                    auto cand = U;
                    cand[s][id] = U[s2][id];
                    auto cl = compute_closure(cand, s);
                    if (is_valid(cl)) {
                        long long sc = score(cl);
                        if (sc < bestSc) { bestSc = sc; bestS2 = s2; }
                    }
                }
                if (bestS2 != -1) {
                    auto cand = U;
                    cand[s][id] = U[bestS2][id];
                    U = compute_closure(cand, s);
                }
            }
        }
        cout << "After promote pass " << pass << " score=" << score(U) << endl;
    }

    // Try adding single bits to masks in the heaviest (s, id) entries to collapse them!
    for (int round = 0; round < 30; round++) {
        vector<tuple<long long, int, int>> heavy;
        for (int s = 2; s <= 13; s++)
            for (int id = 0; id < nOrb; id++) {
                if (U[s][id].size() <= 1) continue;
                long long pairs = 0;
                for (auto& sp : orbSplits[id])
                    for (int s1 = 1; s1 < s; s1++) pairs += U[s1][sp.o1].size() * U[s - s1][sp.o2].size();
                heavy.push_back({-pairs * (long long)U[s][id].size(), s, id});
            }
        sort(heavy.begin(), heavy.end());
        bool improved = false;
        for (int idx = 0; idx < min((int)heavy.size(), 15); idx++) {
            auto [negSt, s, id] = heavy[idx];
            long long curSc = score(U);
            // Try adding 1 bit to each Stab-orbit rep of U[s][id]
            vector<uint16_t> reps;
            for (uint16_t a : U[s][id]) {
                uint16_t mn = a;
                for (int pi : orbStab[id]) mn = min(mn, applyA(pi, a));
                if (mn == a) reps.push_back(a);
            }
            for (uint16_t r : reps) {
                for (int bit = 0; bit < 15; bit++) {
                    if ((r >> bit) & 1) continue;
                    uint16_t m = r | (1 << bit);
                    auto cand = U;
                    for (int pi : orbStab[id]) add_maximal(cand[s][id], applyA(pi, m));
                    if (cand[s][id].size() >= U[s][id].size()) continue;
                    auto cl = compute_closure(cand, s);
                    if (is_valid(cl) && score(cl) < curSc) {
                        U = std::move(cl);
                        improved = true;
                        break;
                    }
                }
                if (improved) break;
            }
            if (improved) break;
        }
        if (!improved) break;
    }
    cout << "FINAL score=" << score(U) << endl;
    int nf = 0, ent = 0;
    long long pairs = 0;
    for (int s = 1; s <= 13; s++) {
        for (int id = 0; id < nOrb; id++) {
            if (U[s][id].size() == 1 && U[s][id][0] == fullA) continue;
            nf++; ent += U[s][id].size();
            if (s >= 2)
                for (auto& sp : orbSplits[id])
                    for (int s1 = 1; s1 < s; s1++) pairs += U[s1][sp.o1].size() * U[s - s1][sp.o2].size();
        }
    }
    cout << "FINAL nonFull=" << nf << " entries=" << ent << " OR_pairs=" << pairs << endl;
    ofstream out("cert576_v2.txt");
    for (int s = 1; s <= 13; s++)
        for (int id = 0; id < nOrb; id++) {
            out << s << " " << id << " " << U[s][id].size();
            for (uint16_t a : U[s][id]) out << " " << a;
            out << "\n";
        }
    return 0;
}
