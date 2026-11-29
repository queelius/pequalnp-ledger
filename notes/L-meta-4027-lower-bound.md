# L-meta-4027 (59-gate circuit with a z1|z2 tap): partial lower bound

Released 2026-11-25 with reason `other`. No witness found. Two pending reductions (PRs #10654, #11944) also lack the 59-gate witness; #10654 reports only a 60-gate control.

Argument below by Codex (read-only run). It shows 60 gates are needed unless at least 3 incidences are reached only through proof trees that repeat a variable; that remaining case is open.

---

I lean **no**, with low confidence for unrestricted circuits. I can prove that 59 gates are insufficient if every incidence has an expanded DNF term using its two variables exactly once. More generally, any 59-gate solution must have **at least three incidences for which every such term repeats a variable**. I have neither a circuit nor a lower bound that rules out that remaining case.

Write \(w\) for the required \(z_1\lor z_2\) wire. We can replace its gate by \((\mathrm{OR},1,2)\) without changing any wire’s function or the gate count. The bounds below apply after this replacement.

### Counting the incidences with no variable repetitions

For a wire \(v\), let \(S(v)\) be the set of input variables that reach \(v\) through only OR gates. Thus an input has a singleton set, an AND gate has the empty set, and an OR gate takes the union of its two sets. Select every AND gate \(a\land b\) that reaches the output through only OR gates and has both \(S(a)\) and \(S(b)\) nonempty. Let \(m\) be the number of selected AND gates and \(k\) the number of distinct incidences in their products \(S(a)\times S(b)\). These are exactly the incidences with a two-leaf proof tree. Such a tree has one AND gate, with OR paths below it and above it.

Every product is a star. Overlap between its two sets would make the output true on a singleton, and every pair across the sets must be an incidence. Since two points have at most one common line, the product cannot contain a \(K_{2,2}\). Each star covers at most four incidences, so \(m\ge\lceil k/4\rceil\).

For each center \(c\), let \(m_c\) count its selected stars and \(d_c\) count their distinct leaves. For a one-edge star, choose either endpoint as its center. Trace the OR networks that supply the leaf sets, bypassing any OR gate with only one nonempty \(S\)-set at its inputs. The resulting network for \(c\) has \(d_c\) input variables and at most \(m_c\) connected components, since each node reaches one of its \(m_c\) designated outputs. If it has \(b_c\) OR gates, it has at most \(2b_c\) wires into gates and at least \(d_c+b_c-m_c\) such wires by connectivity. Hence \(b_c\ge d_c-m_c\).

Each counted OR gate has at least two distinct variables in its \(S\)-set. Indeed, after the bypasses, a gate with a singleton set can also be replaced by that input. A counted gate cannot serve two distinct centers, since its two variables would then have two common neighbors. Thus the OR gates below the selected ANDs number at least \(\sum_c(d_c-m_c)\ge k-m\). The OR paths above the selected ANDs require at least \(m-1\) further OR gates, by the same connectivity count with one output. The two groups are disjoint because a gate in both would give an OR-only path from an input to the output. The total is at least
\[
(k-m)+m+(m-1)\ \ge\ k+\lceil k/4\rceil-1.
\]
The wire \(w\) is outside this count. It cannot lie on a counted lower path because \(z_1\) and \(z_2\) have no common retained line. It cannot lie on an upper path because it is true on singletons. For \(k=48\), the bound including \(w\) is therefore **60**.

### What happens if some incidences require repetition

If \(k<48\), choose an incidence outside the counted stars and set just its two variables to 1. The first AND gate \(h\) that fires on this input has a true OR-only path into each of its two inputs. It cannot have an OR-only path to the output, since that would put the chosen incidence in a counted star. Thus \(h\) is also outside the count.

There must be at least one more gate outside the count besides \(w\) and \(h\). If those were the only two, neither could feed a counted gate. For \(w\), any such connection would put it on one of the forbidden OR paths described above. For \(h\), feeding a counted upper OR gate would give it an OR-only path to the output. Feeding a counted lower OR gate or selected AND gate is also impossible, since those gates have nonempty \(S\)-sets at both original inputs, whereas \(S(h)=\varnothing\). The output is among the counted gates when \(k>0\), so \(h\) would have no path to it. On the chosen incidence some AND gate must fire in the output’s ancestor circuit, since there is no OR-only path from an input to the output. The first such AND would be a selected AND and would witness the incidence, a contradiction.

Consequently \(k=46\) or \(47\) also requires at least 60 gates, by adding the three uncounted gates to the displayed bound. This leaves \(k\le45\) as the unresolved case. The gap matters because repeated variables can genuinely reduce monotone circuit size for some quadratic functions, so a general reduction to star covers would require an additional argument specific to this graph. [Jukna, *Disproving the Single Level Conjecture*](https://web.vu.lt/mif/s.jukna/ftp/single1.pdf)