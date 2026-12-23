# Tuza's problem on intersecting set-pair systems in Lean 4

This repository contains a formal proof of a positive answer to a problem of Tuza (1985) in two cases: for
every `b ≥ 2` if `a` is large enough, and for `b = 2` and every `a`. For `b ≥ 3` and small `a` the problem
remains open. The repository also contains the extremal systems and the consequences for `τ`-critical
hypergraphs.

The informal proof is in a manuscript by XunDi Bai, *Tuza's conjecture on intersecting set-pair systems*
(December 2026), which is not yet published. This README describes the proof as it is carried out in Lean,
so the manuscript is not needed to follow it.

## The result

An *intersecting set-pair system* is a family of pairs `(A i, B i)` of finite sets such that `A i ∩ B j = ∅`
if and only if `i = j`. Its *ground set* is the union of all these sets. Let `n(a, b)` be the largest
possible size of the ground set if `|A i| = a` and `|B i| = b` for all `i`.

**Tuza's construction.** Take a set `X` with `m` elements, `b ≤ m ≤ a + b`. Let the `B i` be all `b`-subsets
of `X`, and let `A i` consist of `X ∖ B i` and of `a + b - m` new elements, different for different `i`. The
ground set has `m + C(m, b) (a + b - m)` elements. Let `M(a, b)` be the largest of these numbers. So
`n(a, b) ≥ M(a, b)`.

**Problem (Tuza, 1985).** Is `n(a, b) = M(a, b)` for all `a ≥ b + 2`?

| Case | Status |
|---|---|
| `b = 1` | yes, Tuza 1985; not treated here |
| `b = 2`, every `a ≥ 2` | yes, proved here |
| `b ≥ 3`, `a ≥ 500 (b + 1)! (b + 1)^(b + 1)` | yes, proved here |
| `b ≥ 3`, `b + 2 ≤ a < 500 (b + 1)! (b + 1)^(b + 1)` | open |

The bound for `a` is large. For `b = 3` it is `3072000`. We did not try to make it small.

The statements that a reader has to check are in [`Challenge.lean`](Challenge.lean). There are seventeen
theorems, all in the namespace `SetPair`. In the table "large `a`" means `b ≥ 2` and
`a ≥ 500 (b + 1)! (b + 1)^(b + 1)`.

| Theorem | Statement |
|---|---|
| `tuza_large` | `n(a, b) = M(a, b)` for large `a` |
| `tuza_two` | `n(a, 2) = M(a, 2)` for every `a ≥ 2` |
| `tuza_large_left`, `tuza_two_left` | in the same cases `M(a, b)` is also the largest size of the union of the sets `A i` alone |
| `ground_le_large`, `ground_le_two` | the upper bounds for systems with `\|A i\| ≤ a` and `\|B i\| = b`; the index set and the type of the elements are arbitrary and may be infinite |
| `ground_eq_large_iff` | for large `a` the ground set of such a system has `M(a, b)` elements if and only if the system is Tuza's construction with `m = ⌈b(a + b)/(b + 1)⌉` |
| `ground_eq_two_iff` | the same for `b = 2` and `a ≥ 7` |
| `tuzaSize_eq_M_iff` | for `a ≥ b ≥ 2` the maximum in the definition of `M(a, b)` is attained only at `m = ⌈b(a + b)/(b + 1)⌉` |
| `exists_isTuza`, `isTuza_system`, `isTuza_unique` | Tuza's construction exists, it is an intersecting set-pair system of the stated size, and it is determined by `a`, `b` and `m` up to isomorphism |

A *transversal* of a hypergraph is a set of vertices that meets every edge. The transversal number `τ` is
the size of a smallest transversal. A hypergraph is `τ`-*critical* if the deletion of any edge makes `τ`
smaller. Let `v_max(r, t)` be the largest number of vertices of a `τ`-critical hypergraph with `τ = t`, with
edges of size at most `r` and without isolated vertices.

| Theorem | Statement |
|---|---|
| `vmax_large` | `v_max(r, t) = M(r, t - 1)` for `t ≥ 3` and `r ≥ 500 t! t^t` |
| `vmax_three` | `v_max(r, 3) = M(r, 2)` for every `r ≥ 2` |
| `critical_eq_large_iff` | for `t ≥ 3` and `r ≥ 500 t! t^t` such a hypergraph has `M(r, t - 1)` vertices if and only if its edges are the sets `A i` of Tuza's construction with the best `m`, where `B i = X ∖ A i` |
| `critical_eq_three_iff` | the same for `t = 3` and `r ≥ 7` |
| `isTuza_critical` | the sets `A i` of Tuza's construction with `b < m` are the edges of an `r`-uniform `τ`-critical hypergraph with `τ = b + 1`, and all elements of the ground set are vertices of it |

The four statements on equality are equivalences. Together with `exists_isTuza` and `isTuza_unique` they say
that there is exactly one extremal system, up to isomorphism.

## Comparison with the problem in the literature

* Tuza (1985, Problem 8) states the problem for the largest size of the union of the sets `A i`, and also
  asks whether this is the same number as `n(a, b)` if `a > b`. `tuza_large_left` and `tuza_two_left` are
  the first form, `tuza_large` and `tuza_two` are the form with the whole ground set. In the cases that are
  proved here both numbers are `M(a, b)`.
* The condition `a ≥ b + 2` is Tuza's. For `b ≥ 3` it is needed: a more general construction in his paper
  gives larger ground sets for `a = b` and for `a = b + 1`. This does not contradict the theorems, because
  their bound for `a` is much larger. For `b = 2` the theorems also contain the cases `a = 2` and `a = 3`,
  which are not part of the problem.
* `n(a, b)` is not a definition in Lean. `groundSizes a b` is the set of all sizes that occur, and the
  statement is that `M(a, b)` is the greatest element of this set. The sizes are elements of `ℕ∞`, so
  infinite ground sets are not excluded by the definition but by the theorem. The systems in the definition
  live in `Type`. The upper bounds are also proved in all universes.

## Earlier results

| Result | Source |
|---|---|
| the number `n(a, b)`, the construction, `n(a, 1) = ⌊(a + 2)²/4⌋` for `a ≥ 2`, the connection with `τ`-critical hypergraphs, the problem | Tuza 1985 |
| `n(a, b) = (1 + o(1)) M(a, b)` as `a → ∞`, for `a ≥ b` | Iarovikova, Kupavskii, Liu, Lobatskii, Shubin, preprint of 2026 |
| the exact maximum for the larger class of skew systems, which is a different number | Fang, Wang, Feng 2025 and preprint of 2026 |
| `v_max(2, t) = 2t` | Erdős, Gallai 1961 |
| `v_max(r, t) = O(t^(r-1))` for fixed `r` | Gyárfás, Lehel, Tuza 1982 |

Bollobás's inequality `∑ 1/C(|A i| + |B i|, |B i|) ≤ 1` (1965) is the starting point of the proof. The parts
of it that are used are proved here from the beginning.

We searched arXiv, alphaXiv and the web in December 2026 and looked through titles of recent records on
Zenodo. We found no earlier proof of the exact value of `n(a, b)` for any `b ≥ 2` and all large `a`, and no
earlier formalisation. We did not search MathSciNet. Full references are in
[`formalization.yaml`](formalization.yaml).

## What is not formalised

* The problem for `b ≥ 3` and `b + 2 ≤ a < 500 (b + 1)! (b + 1)^(b + 1)`. It is open, and nothing is
  claimed.
* The uniqueness of the extremal system for `b = 2` and `a = 4, 5, 6`, and of the extremal hypergraph for
  `t = 3` and `r = 4, 5, 6`. The manuscript proves it with a computer enumeration of small graphs. This
  enumeration is not part of the repository, and no theorem here depends on it. For `a = 2` and `a = 3`
  there are other extremal systems.
* Tuza's result for `b = 1`, and his more general construction for `a = b` and `a = b + 1`.

## The proof

This is the proof as it is carried out in Lean. File names are relative to the folder `TuzaSetPair/`. Steps
1 and 2 are common to both cases. Steps 3 to 7 are the case of large `a`, steps 8 to 11 the case `b = 2`.
They are independent of each other. Steps 12 and 13 deal with equality and with hypergraphs.

### Reduction

1. **Finite systems** (`ground_le` in `General/Main.lean` and `Two/Main.lean`). Suppose that a ground set
   has more than `M(a, b)` elements. Choose `M(a, b) + 1` of them and for each an index `i` such that it is
   in `A i ∪ B i`. The finitely many chosen pairs form a system whose ground set is again too large. So it
   is enough to prove the bound for finite index sets.

2. **Private elements** (`ground_card_le`). Let `V` be the union of the sets `B i`, `n = |V|` and
   `T i = A i ∩ V`. The pairs `(T i, B i)` again form an intersecting set-pair system, because `B j ⊆ V`.
   The set `A i` has at most `a - |T i|` elements outside of `V`. So the ground set has at most
   `n + ∑ (a - |T i|)` elements, and one has to show

   `n + ∑ (a - |T i|) ≤ M(a, b)`.   (1)

   From now on `A i` stands for `T i`, so `A i ⊆ V`. Let `out i = V ∖ (A i ∪ B i)` and
   `m i = |A i| + b = n - |out i|`. The definition of `M(a, b)` with `m = m i` gives
   `a - |A i| ≤ (M(a, b) - m i) / C(m i, b)`.   (2)

   If all sets `out i` are empty, then (2) and Bollobás's inequality give (1). The problem is to control the
   sets `out i`.

### Every `b ≥ 2` and large `a`

3. **Closing pairs** (`General/Weights.lean`). The written proof uses a random order of `V`. In Lean the
   probabilities are replaced by weights. A *closing pair* is a pair `(Y, z)` with `Y ⊆ V` and `z ∈ V ∖ Y`
   such that `Y` contains no `B l` but `Y ∪ {z}` contains one. Its weight is `|Y|! (n - |Y| - 1)! / n!`.
   This is the probability that `Y` is the set of the elements before `z` in a random order. The pair is
   *good for `i`* if `B i ⊆ Y ∪ {z}` and `A i ∩ (Y ∪ {z}) = ∅`. Then `B i` is the only set of the system in
   `Y ∪ {z}`. A closing pair is *bad* if it is good for no `i`. The weights of all closing pairs have a sum
   of at most `1`, and the pairs that are good for `i` have the total weight `1/C(m i, b)`. With `Pbad`,
   the total weight of the bad pairs, this gives

   `∑ 1/C(m i, b) + Pbad ≤ 1`   (`sum_wt_add_Pbad_le`).   (3)

4. **Exchanging elements** (`step` and `walk` in `General/Walk.lean`).
   * *One step.* Let `(Y, z)` be good for `h` and `x ∈ A h`. Then one of the pairs `(Y ∪ {x}, z)`, `(Y, x)`
     and, for some `y ∈ Y ∖ B h`, `(Y ∖ {y} ∪ {x}, z)` is a bad closing pair, or there is `g` with
     `B g = B h ∖ {z} ∪ {x}` and `z ∈ A g` such that `(Y, x)` and all pairs `(Y ∖ {y} ∪ {x}, y)`,
     `y ∈ B h ∖ {z}`, are good for `g`.
   * *The walk.* Let `(Y, z)` be good for `i`, and let `f` be an index such that `z ∉ B f`, the set
     `D = B f ∩ A i` is not empty, and `B f ∩ out i` is not empty and is contained in `Y`. Then `D` is
     called an *active set* for `(Y, z)`. In one round let `h` be the index for which the current pair
     `(Y, z)` is good. Since `A h` meets `B f`, there is `x ∈ D ∩ A h` that is not in `Y`. By counting,
     `B h ∖ {z}` has an element `y` that is not in `B f`. Apply the step to `(Y, z)` with `x`, and then to
     `(Y ∖ {y} ∪ {x}, y)` with `z`. If no bad pair appears, then `(Y ∖ {y} ∪ {x}, z)` is good for an index
     whose set `B` is `B h ∖ {y} ∪ {x}`. The element `x` of `D` is now in `Y`, and the next round uses
     another one. If only one element of `D` is left, the step with this element must give a bad pair.
     Otherwise `B f` would be equal to `B h ∖ {z} ∪ {x}`, but an element of `B f ∩ out i` never enters the
     sets `B h`. So after fewer than `|D|` complete rounds a bad pair appears.

5. **The upper count** (`Sact_le` in `General/Upper.lean`). Consider the triples `(Y, z, D)` such that `D`
   is an active set with `d` elements for `(Y, z)` and `n ≤ (2a + 1)(|Y| + 1)`. For a given bad pair the
   walk is followed backwards. For a walk with `j` complete rounds there are at most `(b - 1) a`
   possibilities for the exchanged elements in every round and at most `C(a, d - 1 - j)` possibilities for
   the elements of `D` that were not used. For the last step there are at most `b`, `a + 1` or `b(a + 1)`
   possibilities for the three kinds of bad pairs. In the first kind `Y` becomes larger, and the weights
   differ by a factor of at most `2a`; here the condition on `|Y|` is used. The total weight of the triples
   is at most `mu a b d · Pbad`, where
   `mu a b d = (∑ j < d, ((b - 1)a)^j C(a, d - 1 - j)) · b(3b + 1)(a + 1)`.

6. **The lower count** (`lower` in `General/Lower.lean`). Fix `i`, a non-empty `D ⊆ A i`, a set `Q ⊆ B i`
   and `k = b - |D| - |Q| ≥ 1`. Let `F` be the family of the `k`-sets `K ⊆ out i` such that `D ∪ Q ∪ K` is
   one of the sets `B f`. The pairs that are good for `i` are given by the sets `Z ⊆ out i` and by
   `z ∈ B i`, with `Y = Z ∪ (B i ∖ {z})`. If `Z` contains a member of `F` and `z ∉ Q`, then `D` is
   active. The weight of these sets `Z` is bounded from below with the Cauchy–Schwarz inequality, applied
   to the number of members of `F` in `Z`.
   * *First moment.* For every `K` the sets `Z ⊇ K` that satisfy the condition on `|Y|` have at least half
     of the weight of all sets `Z ⊇ K` (`half_le_rank`). For `K = ∅` this is an estimate of a sum of
     binomial coefficients. In general it follows because the sets `Z` that satisfy the condition are larger
     than the others, and larger sets contain more sets of size `|K|`.
   * *Second moment.* For given `K ∈ F` at most `C(k, j) C(a + j, j)` members `K'` of `F` have
     `|K' ∖ K| = j` (`card_fam_le`). This follows from Bollobás's inequality for the sets `B f` that contain
     a fixed set.

   The result is that `k! |F| / C(m i, b)` is at most `2b 3^k (a + 2b)^k` times the weight of the pairs good
   for `i` for which `D` is active.

7. **The end of the proof** (`General/Sum.lean`, `General/Main.lean`, `General/Arith.lean`). Every element
   of `out i` is in some `B f`, and `B f` gives sets `D`, `Q` and `K` as in step 6. Summation over `D`, `Q`
   and `i` and the upper count give

   `∑ |out i| / C(m i, b) ≤ L · Pbad` with `L = 150 (b + 1)^(b + 1) (a + 2b)^b`   (`sum_wt_out_le`).   (4)

   The number of pairs is at most `C(a + b, b)`, so `n ≤ b C(a + b, b)`. By (2), (3) and (4),

   `n + ∑ (a - |A i|) + (M(a, b) - n - L) · Pbad ≤ M(a, b)`   (`main_ineq`).   (5)

   For large `a` the number `M(a, b) ≥ a^(b + 1) / (e (b + 1)!)` is larger than `L + b C(a + b, b)`
   (`final_ineq`). This is the only place where the bound for `a` is needed. So the factor of `Pbad` is
   positive, and (1) follows.

### The case `b = 2`

8. **The weighted inequality** (`Two/Orders.lean`, `Two/Weighted.lean`). The sets `B i` are the edges of a
   graph on `V`. For `u ∈ A i` let `K i u` be the set of the neighbours of `u` in `out i`, `k = |K i u|`,
   and let `j` be the number of neighbours of `u` in `B i`. With `m = m i` and
   `θ = m(m - 1) / ((m + k)(m + k - 1)(m + k - 2))` let

   `φ_j(m, k) = k/(m - 2) · (2/(m + k) - (2 - j) θ)`, plus `2θ` if `j = 0`.

   The inequality is

   `∑ κ i ≤ 1` with `κ i = (1 + ∑_{u ∈ A i} φ_j(m i, |K i u|)) / C(m i, 2)`   (`weighted`).   (6)

   For the proof take a random order of `V`, that is, a bijection to `{0, …, n - 1}`. Consider three kinds
   of events: `evE i`: both elements of `B i` come before all of `A i`; `evP i u`: `u` is the only element
   of `A i` that does not come after both elements of `B i`, it is not the last of these three, and at least
   two neighbours of `u` come before `u`; `evQ i u`: `u` has no neighbour in `B i`, `u` is again the only
   such element of `A i` and not the last of the three, and all of `K i u` comes after `B i`. These events
   are pairwise disjoint, for all `i` and `u` together (`ev_disjoint`). To see this, look at the first
   element that completes a set `B l`. In the events `evE i` and `evQ i u` it completes only the set `B i`.
   In the event `evP i u` it is `u`, and it completes at least two sets. Events of the same kind are
   compared directly. The probabilities are bounded from below. The only counting fact that is used is that
   every element of a set `S` is equally often the first one of `S`, also among the orders with a property
   that does not change when two elements of `S` are exchanged (`pr_isMin`).

9. **The case `a ≥ 13`** (`Two/Large.lean`). A system with at most one pair has a ground set with at most
   `a + 2 ≤ M(a, 2)` elements. In steps 9 to 11 there are at least two pairs. For `a ≥ 13`, (1) follows from
   (6) by adding the inequalities `a - |A i| ≤ (M(a, 2) - n) κ i`. If `out i = ∅`, this is (2). If
   `out i ≠ ∅`, a strict inequality is proved from `φ_j(m, k) ≥ ρ k`, `∑_u |K i u| ≥ |out i|` and the fact
   that `(c - x)(1 + ρ x)` is concave in `x = |out i|`, so that only the ends of the range of `x` have to
   be checked. There are three branches.
   * `a ≥ 31`: `ρ = 1/((m - 2)(2a + 2))`, and the inequality is proved by an estimate (`good_huge`).
   * `22 ≤ a ≤ 30`: the same `ρ`, and the two ends are evaluated (`mid_ends`).
   * `13 ≤ a ≤ 21`: a table of better numbers `ρ`, which is checked by evaluation (`medium_check`).

10. **The case `2 ≤ a ≤ 12`** (`Two/Small.lean`, `Two/CertData.lean`). Let `N` be the number of pairs. The
    proof uses that `|out i| + p i + 1 ≤ N`, where `p i` is the number of `u ∈ A i` with a neighbour in
    `B i`: a large set `out i` forces many pairs. For given `a`, `n` and a range `r1 ≤ N ≤ r2` a
    certificate consists of numbers `λ, μ ≥ 0` such that `a - |A i| ≤ λ κ i - μ` for all possible values of
    `m i` and `p i`. Then (6) gives `∑ (a - |A i|) ≤ λ - μ r1`, and `λ - μ r1 < M(a, 2) + 1 - n`. For
    `a ≥ 7` even `λ - μ r1 < M(a, 2) - n`, so that (1) is strict. Lean checks the certificates
    (`cert_check2`, `cert_check8` to `cert_check12`) and that they cover all possible pairs `(n, N)`
    (`cover_check`) with these exceptions:
    * `a ≥ 7` and `n = ⌈(2a + 4)/3⌉`. Here the inequalities of step 9 hold (`special_check`).
    * `(a, n, N) = (3, 6, 5)` and `(4, 9, 8)`, see step 11.

11. **Two exceptional cases** (`Two/Exceptions.lean`). If (1) is false, then the inequalities for the
    numbers `κ i` leave only systems in which `N = 1 + p i + |out i|` for some `i`. Then the graph has no
    edges except `B i`, one edge from `B i` to every `u ∈ A i` with a neighbour in `B i`, and one edge at
    every element of `out i`. This gives a contradiction by counting: if `B l = {u, v}` with `u ∈ A i` and
    `v ∈ out i`, then `p l ≤ |K i u|` (`Sys.pp_le_K`). For `(3, 6, 5)` all `p i` are `2` and all `|K i u|`
    are `1`. For `(4, 9, 8)` at most three indices have `p i = 2` and all others have `p i = 3`; the four
    elements of `out i`, for an `i` with `p i = 3`, give four indices with `p l = 2`.

### Equality and hypergraphs

12. **The extremal systems** (`unique_finite` and `unique_structure` in `General/Main.lean` and
    `Two/Unique.lean`). Suppose that the ground set has `M(a, b)` elements. For large `a`, (5) gives
    `Pbad = 0`, and then (4) shows that all sets `out i` are empty. For `b = 2` and `a ≥ 7` the same follows
    because the inequalities of steps 9 and 10 are strict if some `out i` is not empty (`Sys.main_strict`).
    So `|T i| = n - b` for all `i`. The number of pairs is at most `C(n, b)`, and the ground set has at
    most `n + C(n, b)(a + b - n) ≤ M(a, b)` elements. So equality holds everywhere. The maximum is attained
    only at `n = ⌈b(a + b)/(b + 1)⌉`, all `b`-subsets of `V` occur, and the sets `A i ∖ V` are disjoint
    and have `a + b - n` elements. This is Tuza's construction with `X = V`. The converse is `isTuza_system`
    with `tuzaSize_eq_M_iff`.

13. **Critical hypergraphs** (`Two/Critical.lean`, `General/Critical.lean`). Let `H` be `τ`-critical with
    `τ = b + 1`. For every edge `e` there is a set `B e` of `b` vertices that is disjoint from `e` and meets
    all other edges. The pairs `(e, B e)` form an intersecting set-pair system, and all vertices of `H` are
    in its ground set. This connection is due to Tuza. It gives the upper bounds and, with step 12, the
    extremal hypergraphs. Conversely, let `b < m`. A set of at most `b` vertices does not meet all sets
    `A i` of Tuza's construction, and `B i` meets all of them except `A i`. So they are the edges of a
    `τ`-critical hypergraph with `τ = b + 1`.

`Statements.lean` translates these results to the definitions of `Challenge.lean`. It also contains the
proofs of `exists_isTuza`, `isTuza_system`, `isTuza_unique` and `isTuza_critical`, and of the statements on
the union of the sets `A i`. The last ones follow because for `b < m` every element of `X` is in some `A i`.

### Finite checks inside the proof

The case of large `a` uses no finite check. In the case `b = 2` the following lemmas are proved by
evaluation in the kernel (`decide +kernel`), with rational and natural numbers only.

| Lemma | File | Used for |
|---|---|---|
| `mid_ends` | `Two/Large.lean` | step 9, `22 ≤ a ≤ 30` |
| `medium_check` | `Two/Large.lean` | step 9, `13 ≤ a ≤ 21` |
| `cert_check2` (for `a = 2, …, 7`), `cert_check8`, …, `cert_check12` | `Two/Small.lean` | step 10, the certificates are correct |
| `cover_check` | `Two/Small.lean` | step 10, the certificates cover all cases |
| `special_check` | `Two/Small.lean` | step 10, `n = ⌈(2a + 4)/3⌉`, `7 ≤ a ≤ 12` |
| `num3_1`, `num3_2`, `num4_2`, `num4_3` | `Two/Exceptions.lean` | step 11, values of `φ_j(m, k)` |

The values `M(3, 2) = 10` and `M(4, 2) = 16` in step 11 and some small binomial coefficients are evaluated
in the same way. `native_decide` is not used. The tables in `Two/CertData.lean` were found by a program
outside Lean. Nothing depends on how they were found: Lean checks the inequalities that the proof needs, and
a wrong table would make the check fail. These checks are part of the formal proof. They are different from
the computer enumeration of small graphs in the manuscript, which is used there for the uniqueness for
`a = 4, 5, 6` and for the extremal systems for `a = 2, 3`, and which is not part of this repository.

### Differences from the written proof

* The written proof of the case of large `a` uses random orders. The Lean proof uses sums of weights over
  closing pairs, as described in step 3.
* The written proof first passes to a hypergraph with the edges `B i`. The Lean proof works with set-pair
  systems.
* The first moment estimate of step 6 is applied to every set `K` separately.
* In step 9 the ranges `13 ≤ a ≤ 21` and `22 ≤ a ≤ 30` are treated with different numbers `ρ`.

`Check.lean` contains small tests of the definitions: the values
`M(a, 2) = 6, 10, 16, 25, 36, 51, 70, 92, 120, 153, 190` for `a = 2, …, 12`, the statements `n(2, 2) = 6`,
`n(4, 2) = 16` and `v_max(3, 3) = 10`, and the upper bound for `b = 2` with all definitions written out.

## Files

| File | Content |
|---|---|
| `Challenge.lean` | definitions and statements, for the reader |
| `Solution.lean` | re-exports the proved theorems |
| `TuzaSetPair/Statements.lean` | the same definitions, and the theorems derived from the two folders below |
| `TuzaSetPair/General/` | every `b ≥ 2` and large `a` |
| `TuzaSetPair/Two/` | the case `b = 2` |
| `TuzaSetPair/Check.lean` | tests of the definitions |
| `comparator.json` | the list of the compared theorems |
| `formalization.yaml` | sources, authorship, use of AI, review |
| `scripts/` | local checks, from the Palomar template |

## Build and check

The project uses Lean `v4.37.1` and Mathlib `v4.37.1`.

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh   # Linux, needs bubblewrap
```

The build takes a few minutes. Most of the time is needed for `TuzaSetPair/Two/Small.lean`. The proofs
contain no `sorry` and no `native_decide`, and use only the axioms `propext`, `Classical.choice` and
`Quot.sound`. `Challenge.lean` contains one intended `sorry` for each statement.

## Authorship and use of AI

XunDi Bai set the aim, directed the work and decides what is published. The proof was found, and the
manuscript, the Lean files, the certificates and this text were written, by Claude (Anthropic), in the
versions Claude Opus 5.5 and Claude Opus 5.6. The informal proof and the statements were reviewed by AI in
separate sessions. No human has checked the informal proof line by line, and there has been no peer review.

## Licence

Apache License 2.0, see [`LICENSE`](LICENSE).
