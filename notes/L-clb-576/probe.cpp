#include <bits/stdc++.h>
using namespace std;

int main() {
    vector<int> A, B;
    for (int m = 0; m < 32; m++) {
        int pc = __builtin_popcount(m);
        if (pc == 1 || pc == 2) A.push_back(m);
        else if (pc == 3) B.push_back(m);
    }
    int nA = A.size(), nB = B.size(); // 15, 10
    // 10 literals: 0..4 positive (x_i: a_i=0, b_i=1), 5..9 negative (!x_i: a_i=1, b_i=0)
    int litA[10] = {}, litB[10] = {};
    for (int i = 0; i < 5; i++) {
        for (int a = 0; a < nA; a++) {
            if (((A[a] >> i) & 1) == 0) litA[i] |= (1 << a);
            else litA[5 + i] |= (1 << a);
        }
        for (int b = 0; b < nB; b++) {
            if (((B[b] >> i) & 1) == 1) litB[i] |= (1 << b);
            else litB[5 + i] |= (1 << b);
        }
    }
    // Check max formula size up to s=14 using DP on (maskA, maskB)?
    // Wait: first test how many orbits of B (10 bits) exist under S_5!
    int permA[120][15], permB[120][10];
    int p[5] = {0, 1, 2, 3, 4}, pidx = 0;
    do {
        for (int a = 0; a < nA; a++) {
            int x = A[a], y = 0;
            for (int i = 0; i < 5; i++) if ((x >> i) & 1) y |= (1 << p[i]);
            permA[pidx][a] = find(A.begin(), A.end(), y) - A.begin();
        }
        for (int b = 0; b < nB; b++) {
            int x = B[b], y = 0;
            for (int i = 0; i < 5; i++) if ((x >> i) & 1) y |= (1 << p[i]);
            permB[pidx][b] = find(B.begin(), B.end(), y) - B.begin();
        }
        pidx++;
    } while (next_permutation(p, p + 5));

    // Exact DP: for each s = 1..14, compute for each maskB (0..1023) the maximal masksA separable in <= s leaves!
    // Wait: downward-closed in maskA, so only keep MAXIMAL maskA for each (s, maskB)!!
    // Even simpler: compute max separable A-masks for each (s, maskB) keeping ONLY Pareto-maximal maskA!
    vector<vector<vector<uint16_t>>> F(15, vector<vector<uint16_t>>(1024));
    auto add_maximal = [](vector<uint16_t>& v, uint16_t m) {
        for (uint16_t x : v) if ((x & m) == m) return;
        size_t j = 0;
        for (size_t i = 0; i < v.size(); i++) {
            if ((m & v[i]) != v[i]) v[j++] = v[i];
        }
        v.resize(j);
        v.push_back(m);
    };
    // s = 1: literals
    for (int l = 0; l < 10; l++) {
        for (int b = 1; b < 1024; b++) {
            if ((b & litB[l]) == b) add_maximal(F[1][b], litA[l]);
        }
    }
    int fullA = (1 << nA) - 1, fullB = (1 << nB) - 1;
    for (int s = 2; s <= 14; s++) {
        // Carry over s-1
        for (int b = 1; b < 1024; b++) F[s][b] = F[s - 1][b];
        // AND: same b, union of A1 and A2
        #pragma omp parallel for schedule(dynamic)
        for (int b = 1; b < 1024; b++) {
            vector<uint16_t> cur = F[s][b];
            for (int s1 = 1; s1 <= s / 2; s1++) {
                int s2 = s - s1;
                const auto& v1 = F[s1][b];
                const auto& v2 = F[s2][b];
                for (uint16_t a1 : v1)
                    for (uint16_t a2 : v2)
                        add_maximal(cur, a1 | a2);
            }
            // OR: b = b1 | b2, intersection of A1 and A2
            // Only need b1 subset of b (proper)
            for (int b1 = (b - 1) & b; b1 > 0; b1 = (b1 - 1) & b) {
                int b2 = b ^ b1;
                if (b1 > b2) continue;
                for (int s1 = 1; s1 < s; s1++) {
                    int s2 = s - s1;
                    const auto& v1 = F[s1][b1];
                    const auto& v2 = F[s2][b2];
                    if (v1.empty() || v2.empty()) continue;
                    for (uint16_t a1 : v1)
                        for (uint16_t a2 : v2)
                            if (a1 & a2) add_maximal(cur, a1 & a2);
                }
            }
            F[s][b] = std::move(cur);
        }
        size_t tot = 0;
        for (int b = 1; b < 1024; b++) tot += F[s][b].size();
        bool solved = false;
        for (uint16_t a : F[s][fullB]) if (a == fullA) solved = true;
        int maxA = 0;
        for (uint16_t a : F[s][fullB]) maxA = max(maxA, __builtin_popcount(a));
        cout << "s=" << s << " total_pareto=" << tot << " F[s][fullB].size=" << F[s][fullB].size()
             << " max|A|=" << maxA << " solved=" << solved << endl;
        if (solved) break;
    }
    return 0;
}
