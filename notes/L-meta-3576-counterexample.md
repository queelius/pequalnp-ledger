# L-meta-3576 (block inequality) is false: counterexample

Gap released on 2026-11-25 as `statement_seems_false`. Argument by Codex (read-only run); every step and numerical bound re-checked by Claude (exact rationals: u=63/64, v=3871/4096, w=1911/2048; 4(v/u)^40 = 0.784, 8(w/u)^40 = 0.942, log2(N u^t) = 364.8 against log2(4k) = 24.2).

Exhaustive check (MaxSAT): the inequality HOLDS, with slack 0 attained, for all 784 feasible C4-free bipartite instances on n <= 10 vertices. It fails only for astronomically large n, so no explicit Lean witness is practical; a formal disproof would need the seed-averaging argument formalised.

---

The claim is false. The construction below specifies a finite bipartite, \(C_4\)-free graph and its family of independent sets. The graph is large, but every vertex, edge, and set is given by a deterministic rule. In this example, \(|E|\) alone exceeds \(\sum_j(n-|I_j|)\).

### The graph

Set \(t=160000\), \(m=4000\), and \(N=2^m\). Use the field
\[
F=\mathbb F_2[z]/(f),
\]
where \(f\) is the monic irreducible polynomial of degree \(3t\) whose lower-coefficient bit string represents the smallest integer. Represent each field element by its \(3t\) coefficient bits in increasing order of degree. In particular, the integers \(0,\ldots,2N-1\) label distinct field elements using their binary expansions.

For each seed \(s=(a_0,\ldots,a_4)\in F^5\), form a separate bipartite graph. Give its left side the labels \(0,\ldots,N-1\) and its right side the labels \(N,\ldots,2N-1\). For a label \(x\), set
\[
P_s(x)=\{i\in\{1,\ldots,t\}:
  \text{bits }3i-2,3i-1,3i\text{ of }\textstyle\sum_{h=0}^4 a_h x^h
  \text{ are all }1\}.
\]
Join opposite-side labels \(x,y\) exactly when \(P_s(x)\cap P_s(y)=\varnothing\). Delete every vertex belonging to a \(4\)-cycle in this seed graph, taking the induced graph on the remaining vertices.

Let \(G\) be the disjoint union of these induced graphs, with two additional isolated vertices. Its bipartition comes from the left and right sides of the seed graphs, and the deletion rule makes it \(C_4\)-free.

### The independent sets

Write each seed as the concatenation of its five coefficient strings, so its length is \(L=15t\) bits. Take the following family, where “left” and “right” refer to surviving vertices of the seed graphs.

- For each \(i\in\{1,\ldots,t\}\), take all surviving vertices \((s,x)\) with \(i\in P_s(x)\).
- For each seed bit position \(\ell\) and each \(b\in\{0,1\}\), take the left vertices whose seed has bit \(b\) at \(\ell\), together with the right vertices whose seed has bit \(1-b\) there.
- Take all left vertices together with the two isolates, and take all right vertices together with the two isolates.

There are \(k=t+2L+2=4{,}960{,}002\) sets. The first kind is independent by the edge rule, the second kind places opposite-side vertices together only across distinct seeds, and the last two sets are independent by the bipartition.

Every vertex belongs to at least one of the last two sets. Each left or right vertex is omitted by the set for the opposite side, and the two isolates are omitted by every set of the first two kinds. Those sets therefore have size at most \(n-2\). To check the same bound for the last two sets, use the seed for the constant polynomial whose coefficient string is all ones. Its seed graph has no edges, so all \(N\) vertices on each side survive.

Pairs on the same side, and pairs involving an isolate, occur together in one of the last two sets. An opposite-side pair from distinct seeds occurs together in a set for a seed bit where the seeds differ. For an opposite-side nonedge in one seed, the two vertices have a common element of \(P_s\), so they occur together in a set of the first kind. This verifies (a)–(d).

### Edge count

Averaging over the seeds gives a lower bound on the edge count of the specified disjoint union. At any \(r\le 5\) distinct labels, the polynomial values under a uniform seed are independent uniform elements of \(F\). Indeed, the evaluation map \(F^5\to F^r\) is linear and surjective by polynomial interpolation, so all its fibers have equal size. Thus the membership bits for the sets \(P_s(x)\) at those labels are independent, with probability \(p=1/8\) of membership at each coordinate.

At one coordinate, the probabilities that the required disjointness condition holds for an edge, for the four edges of a specified \(4\)-cycle, and for a specified \(4\)-cycle with one additional edge leading to a fifth vertex are, respectively,
\[
u=1-p^2=\frac{63}{64},\qquad
v=2(1-p)^2-(1-p)^4=\frac{3871}{4096},\qquad
w=v-p^2(1-p)^2=\frac{3822}{4096}.
\]
For the cycle, at least one of its two sides must have both membership bits zero. For the extra edge, the outcomes to subtract are those where its shared endpoint and its fifth vertex both have bit one, and the two cycle vertices opposite the shared endpoint both have bit zero. The probabilities across all \(t\) coordinates are \(u^t,v^t,w^t\).

Fix a candidate left-right edge. There are at most \(N^2\) possible \(4\)-cycles containing both endpoints and at most \(2N^3\) containing exactly one. If the edge is present and gets deleted, at least one of those cycles is present. The union bound gives
\[
\Pr(\text{edge survives})\ \ge\
u^t-N^2v^t-2N^3w^t
=u^t\left[1-\bigl(4(v/u)^{40}\bigr)^m
             -2\bigl(8(w/u)^{40}\bigr)^m\right].
\]
Here \(t=40m\). For the numerical bounds, \(v/u=3871/4032<25/26\), and the first five binomial terms of \((1+1/25)^{40}\) sum to more than \(9/2\). Also \(w/u=91/96\), and the first six binomial terms of \((1+3/55)^{40}\) sum to more than \(81/10\), with \(5/91>3/55\). Consequently
\[
4(v/u)^{40}<\frac89,\qquad
8(w/u)^{40}<\frac{80}{81}.
\]
The bracket is greater than \(1/2\), since Bernoulli’s inequality gives
\[
(8/9)^{4000}+2(80/81)^{4000}
\le \frac{1}{501}+\frac{2}{51}<\frac12.
\]
A second application of Bernoulli’s inequality gives
\[
2u^{40}\ge 2(27/32)^4
=\frac{531441}{524288}>1+\frac1{80}.
\]
Hence \(Nu^t=(2u^{40})^{4000}>2^{50}\), using \((1+1/80)^{80}\ge2\).

There are \(M=|F|^5\) seeds and \(N^2\) candidate edges per seed. Summing the survival bound over all candidate edges and all seeds gives
\[
|E|>\tfrac12 MN^2u^t>2^{49}MN.
\]
Meanwhile \(n\le 2MN+2\le 4MN\). Therefore
\[
\sum_{j=1}^k(n-|I_j|)\le kn
<2^{47}n\le 2^{49}MN<|E|.
\]
This violates the claimed inequality for every vertex cover \(T\).