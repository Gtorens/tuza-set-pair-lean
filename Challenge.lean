module

public import Mathlib

/-!
# Tuza's problem on intersecting set-pair systems

An *intersecting set-pair system* is a family of pairs `(A i, B i)` of finite sets such that
`A i ∩ B j = ∅` if and only if `i = j`. Its *ground set* is the union of all these sets. Let `n(a, b)`
be the largest possible size of the ground set if `|A i| = a` and `|B i| = b` for all `i`.

**Construction** (Tuza, 1985). Take a set `X` with `m` elements, `b ≤ m ≤ a + b`, let the `B i` be all
`b`-subsets of `X`, and let `A i` consist of `X ∖ B i` and of `a + b - m` new elements. The ground set has
`m + C(m, b) (a + b - m)` elements. So `n(a, b) ≥ M(a, b)`, the maximum of these numbers over `m`.

**Problem** (Tuza, 1985, Problem 8). Is this construction optimal for all `a ≥ b + 2`, that is, is
`n(a, b) = M(a, b)`? Tuza states the problem for the largest size of the union of the sets `A i` alone, and
also asks whether this is the same number as `n(a, b)`.

This file contains the statements of a positive answer in two cases:

* `b ≥ 2` and `a ≥ 500 (b + 1)! (b + 1)^(b + 1)` (`SetPair.tuza_large`, `SetPair.tuza_large_left`),
* `b = 2` and every `a ≥ 2` (`SetPair.tuza_two`, `SetPair.tuza_two_left`).

For `b ≥ 3` and `a` between `b + 2` and the bound in the first case the problem remains open. The case
`b = 1` was settled by Tuza and is not treated here.

The other statements are:

* `SetPair.ground_le_large`, `SetPair.ground_le_two`: the upper bounds, for `|A i| ≤ a` and in all
  universes;
* `SetPair.tuzaSize_eq_M_iff`, `SetPair.exists_isTuza`, `SetPair.isTuza_system`,
  `SetPair.isTuza_unique`: the best `m`, and facts about Tuza's construction: it exists, it has the
  stated size, and it is determined by `a`, `b` and `m` up to isomorphism;
* `SetPair.ground_eq_large_iff`, `SetPair.ground_eq_two_iff`: the systems with `M(a, b)` elements are
  exactly the systems of Tuza's form with the best `m`. For `b = 2` this is stated for `a ≥ 7`. (For
  `a = 2` and `a = 3` it is false. The cases `a = 4, 5, 6` are not part of this project.)
* `SetPair.vmax_large`, `SetPair.vmax_three`, `SetPair.critical_eq_large_iff`,
  `SetPair.critical_eq_three_iff`, `SetPair.isTuza_critical`: the consequences for the maximum number
  of vertices of a `τ`-critical hypergraph with `τ = t` and with edges of size at most `r`. The
  connection between the two problems is due to Tuza.
-/

@[expose] public section

namespace SetPair

open Finset
open scoped Nat

/-! ## Set-pair systems -/

/-- The pairs `(A i, B i)`, `i ∈ ι`, of finite sets form an intersecting set-pair system:
`A i ∩ B j = ∅` if and only if `i = j`. -/
def IsISP {ι α : Type*} (A B : ι → Finset α) : Prop := ∀ i j, Disjoint (A i) (B j) ↔ i = j

/-- The ground set of a system: the union of all the sets `A i` and `B i`. -/
def ground {ι α : Type*} (A B : ι → Finset α) : Set α := {x | ∃ i, x ∈ A i ∨ x ∈ B i}

/-- The possible sizes of the ground set of an intersecting set-pair system with `|A i| = a` and
`|B i| = b` for all `i`. Tuza's number `n(a, b)` is the largest element of this set. The index set `ι`
is not assumed to be finite, so the sizes are elements of `ℕ∞`. -/
def groundSizes (a b : ℕ) : Set ℕ∞ :=
  {k | ∃ (ι α : Type) (A B : ι → Finset α), IsISP A B ∧ (∀ i, #(A i) = a) ∧ (∀ i, #(B i) = b) ∧
    (ground A B).encard = k}

/-- The possible sizes of the union of the sets `A i` alone, for the same systems as in `groundSizes`. This
is the number in the original formulation of Tuza's problem. -/
def leftSizes (a b : ℕ) : Set ℕ∞ :=
  {k | ∃ (ι α : Type) (A B : ι → Finset α), IsISP A B ∧ (∀ i, #(A i) = a) ∧ (∀ i, #(B i) = b) ∧
    {x | ∃ i, x ∈ A i}.encard = k}

/-- The number `m + C(m, b) (a + b - m)`. For `b ≤ m ≤ a + b` it is the size of the ground set of Tuza's
construction on a set with `m` elements, see `isTuza_system`. -/
def tuzaSize (a b m : ℕ) : ℕ := m + m.choose b * (a + b - m)

/-- The number `M(a, b)`, the maximum of `tuzaSize a b m` over `b ≤ m ≤ a + b`. -/
def M (a b : ℕ) : ℕ := (Finset.Icc b (a + b)).sup (tuzaSize a b)

/-- The number `m* = ⌈b(a + b) / (b + 1)⌉`, written as a quotient of natural numbers with rounding down. -/
def mStar (a b : ℕ) : ℕ := (b * (a + b) + b) / (b + 1)

/-- The system `(A i, B i)` is Tuza's construction on the set `X` with `m` elements, for the sizes `a`
and `b`: the sets `B i` are all the `b`-subsets of `X`, each of them for exactly one `i`, and `A i`
consists of `X ∖ B i` and of `a + b - m` new elements, which are neither in `X` nor in another `A j`. -/
structure IsTuza {ι α : Type*} [DecidableEq α] (a b m : ℕ) (A B : ι → Finset α) (X : Finset α) :
    Prop where
  /-- `X` has `m` elements. -/
  card_X : #X = m
  /-- `i ↦ B i` is a bijection from the index set to the set of the `b`-subsets of `X`. -/
  bij : Set.BijOn B Set.univ {P | P ⊆ X ∧ #P = b}
  /-- The part of `A i` inside of `X` is `X ∖ B i`. -/
  inter : ∀ i, A i ∩ X = X \ B i
  /-- `A i` has `a + b - m` elements outside of `X`. -/
  card_new : ∀ i, #(A i \ X) = a + b - m
  /-- The parts of the sets `A i` outside of `X` are pairwise disjoint. -/
  disjoint_new : ∀ i j, i ≠ j → Disjoint (A i \ X) (A j \ X)

/-! ## Tuza's construction -/

/-- **The maximum in the definition of `M(a, b)`.** For `a ≥ b ≥ 2` it is attained only at
`m* = ⌈b(a + b) / (b + 1)⌉`. -/
theorem tuzaSize_eq_M_iff {a b m : ℕ} (hb : 2 ≤ b) (hab : b ≤ a) (h1 : b ≤ m) (h2 : m ≤ a + b) :
    tuzaSize a b m = M a b ↔ m = mStar a b := by
  sorry

/-- **Tuza's construction exists** (Tuza 1985). Only the case `b ≤ m ≤ a + b` is of interest; the
difference `a + b - m` in the definition is that of natural numbers, and for `m < b` the index set is
empty. -/
theorem exists_isTuza (a b m : ℕ) :
    ∃ (ι α : Type) (_ : DecidableEq α) (A B : ι → Finset α) (X : Finset α), IsTuza a b m A B X := by
  sorry

/-- **The size of Tuza's construction** (Tuza 1985). A system of Tuza's form with `1 ≤ b ≤ m ≤ a + b` is an
intersecting set-pair system with `|A i| = a` and `|B i| = b`, and its ground set has
`m + C(m, b) (a + b - m)` elements. -/
theorem isTuza_system {ι α : Type*} [DecidableEq α] {a b m : ℕ} (hb : 1 ≤ b) (h1 : b ≤ m)
    (h2 : m ≤ a + b) {A B : ι → Finset α} {X : Finset α} (h : IsTuza a b m A B X) :
    IsISP A B ∧ (∀ i, #(A i) = a) ∧ (∀ i, #(B i) = b) ∧
      (ground A B).encard = tuzaSize a b m := by
  sorry

/-- **Tuza's construction is unique up to isomorphism.** Two systems of Tuza's form with the same `a`,
`b` and `m` are isomorphic: there are a bijection `e` of the index sets and a bijection `g` of the
ground sets such that `x ∈ A i` if and only if `g x ∈ A' (e i)`, and `x ∈ B i` if and only if
`g x ∈ B' (e i)`. -/
theorem isTuza_unique {ι α ι' α' : Type*} [DecidableEq α] [DecidableEq α'] {a b m : ℕ} (hb : 1 ≤ b)
    (h1 : b ≤ m) {A B : ι → Finset α} {X : Finset α} {A' B' : ι' → Finset α'} {X' : Finset α'}
    (h : IsTuza a b m A B X) (h' : IsTuza a b m A' B' X') :
    ∃ (e : ι ≃ ι') (g : ground A B ≃ ground A' B'), ∀ i (x : ground A B),
      ((x : α) ∈ A i ↔ (g x : α') ∈ A' (e i)) ∧ ((x : α) ∈ B i ↔ (g x : α') ∈ B' (e i)) := by
  sorry

/-! ## Every `b ≥ 2` and large `a` -/

/-- **The upper bound for large `a`.** Let `b ≥ 2` and `a ≥ 500 (b + 1)! (b + 1)^(b + 1)`. The ground set of
an intersecting set-pair system with `|A i| ≤ a` and `|B i| = b` has at most `M(a, b)` elements. The
index set and the type `α` may be infinite. -/
theorem ground_le_large {ι α : Type*} {a b : ℕ} (hb : 2 ≤ b)
    (ha : 500 * (b + 1)! * (b + 1) ^ (b + 1) ≤ a) {A B : ι → Finset α} (h : IsISP A B)
    (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = b) : (ground A B).encard ≤ M a b := by
  sorry

/-- **Tuza's problem for large `a`.** Let `b ≥ 2` and `a ≥ 500 (b + 1)! (b + 1)^(b + 1)`. Then
`n(a, b) = M(a, b)`: the largest size of the ground set of an intersecting set-pair system with
`|A i| = a` and `|B i| = b` is `max_{b ≤ m ≤ a + b} (m + C(m, b) (a + b - m))`. -/
theorem tuza_large {a b : ℕ} (hb : 2 ≤ b) (ha : 500 * (b + 1)! * (b + 1) ^ (b + 1) ≤ a) :
    IsGreatest (groundSizes a b) (M a b) := by
  sorry

/-- **Tuza's problem in its original form, for large `a`.** Let `b ≥ 2` and
`a ≥ 500 (b + 1)! (b + 1)^(b + 1)`. The largest size of the union of the sets `A i` of an intersecting
set-pair system with `|A i| = a` and `|B i| = b` is also `M(a, b)`. -/
theorem tuza_large_left {a b : ℕ} (hb : 2 ≤ b) (ha : 500 * (b + 1)! * (b + 1) ^ (b + 1) ≤ a) :
    IsGreatest (leftSizes a b) (M a b) := by
  sorry

/-- **The extremal systems for large `a`.** Let `b ≥ 2` and `a ≥ 500 (b + 1)! (b + 1)^(b + 1)`. The ground
set of an intersecting set-pair system with `|A i| ≤ a` and `|B i| = b` has `M(a, b)` elements if and only
if the system is Tuza's construction on a set with `m* = ⌈b(a + b) / (b + 1)⌉` elements. -/
theorem ground_eq_large_iff {ι α : Type*} [DecidableEq α] {a b : ℕ} (hb : 2 ≤ b)
    (ha : 500 * (b + 1)! * (b + 1) ^ (b + 1) ≤ a) {A B : ι → Finset α} (h : IsISP A B)
    (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = b) :
    (ground A B).encard = M a b ↔ ∃ X, IsTuza a b (mStar a b) A B X := by
  sorry

/-! ## The case `b = 2` -/

/-- **The upper bound for `b = 2`.** Let `a ≥ 2`. The ground set of an intersecting set-pair system with
`|A i| ≤ a` and `|B i| = 2` has at most `M(a, 2)` elements. The index set and the type `α` may be
infinite. -/
theorem ground_le_two {ι α : Type*} {a : ℕ} (ha : 2 ≤ a) {A B : ι → Finset α} (h : IsISP A B)
    (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = 2) : (ground A B).encard ≤ M a 2 := by
  sorry

/-- **Tuza's problem for `b = 2`.** For every `a ≥ 2` we have `n(a, 2) = M(a, 2)`: the largest size of the
ground set of an intersecting set-pair system with `|A i| = a` and `|B i| = 2` is
`max_{2 ≤ m ≤ a + 2} (m + C(m, 2) (a + 2 - m))`. -/
theorem tuza_two {a : ℕ} (ha : 2 ≤ a) : IsGreatest (groundSizes a 2) (M a 2) := by
  sorry

/-- **Tuza's problem in its original form, for `b = 2`.** For every `a ≥ 2` the largest size of the union
of the sets `A i` of an intersecting set-pair system with `|A i| = a` and `|B i| = 2` is also `M(a, 2)`. -/
theorem tuza_two_left {a : ℕ} (ha : 2 ≤ a) : IsGreatest (leftSizes a 2) (M a 2) := by
  sorry

/-- **The extremal systems for `b = 2` and `a ≥ 7`.** The ground set of an intersecting set-pair system
with `|A i| ≤ a` and `|B i| = 2` has `M(a, 2)` elements if and only if the system is Tuza's construction
on a set with `m* = ⌈(2a + 4) / 3⌉` elements. -/
theorem ground_eq_two_iff {ι α : Type*} [DecidableEq α] {a : ℕ} (ha : 7 ≤ a) {A B : ι → Finset α}
    (h : IsISP A B) (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = 2) :
    (ground A B).encard = M a 2 ↔ ∃ X, IsTuza a 2 (mStar a 2) A B X := by
  sorry

/-! ## Critical hypergraphs -/

/-- `S` is a transversal of the hypergraph `H`: it has a common element with every edge. -/
def IsTransversal {V : Type*} (H : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ e ∈ H, ∃ x ∈ e, x ∈ S

/-- The hypergraph `H` is `τ`-critical and its transversal number is `τ(H) = t`. -/
structure IsCritical {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (t : ℕ) : Prop where
  /-- Some transversal of `H` has `t` elements. -/
  exists_eq : ∃ S, IsTransversal H S ∧ #S = t
  /-- No transversal of `H` has fewer than `t` elements. -/
  le_card : ∀ S, IsTransversal H S → t ≤ #S
  /-- After the deletion of any edge `e` there is a transversal with fewer than `t` elements. -/
  erase : ∀ e ∈ H, ∃ S, IsTransversal (H.erase e) S ∧ #S < t

/-- The possible numbers of vertices of a `τ`-critical hypergraph `H` with `τ(H) = t` all of whose edges
have at most `r` elements. The vertices of `H` are the elements of its edges, so there are no isolated
vertices, and `H.biUnion id` is the set of all vertices. The number `v_max(r, t)` is the largest element
of this set. -/
def criticalSizes (r t : ℕ) : Set ℕ :=
  {n | ∃ (V : Type) (_ : DecidableEq V) (H : Finset (Finset V)), IsCritical H t ∧
    (∀ e ∈ H, #e ≤ r) ∧ #(H.biUnion id) = n}

/-- **The critical hypergraphs of Tuza's construction.** Let `1 ≤ b < m ≤ r + b`, and let the edges `e` of
the hypergraph `H` together with the sets `X ∖ e` be Tuza's construction on `X` with `m` elements. Then `H` is `τ`-critical
with `τ(H) = b + 1`, all its edges have `r` elements, and it has `m + C(m, b) (r + b - m)` vertices. -/
theorem isTuza_critical {V : Type*} [DecidableEq V] {r b m : ℕ} (hb : 1 ≤ b) (h1 : b < m)
    (h2 : m ≤ r + b) {H : Finset (Finset V)} {X : Finset V}
    (h : IsTuza r b m (fun e : H => (e : Finset V)) (fun e : H => X \ (e : Finset V)) X) :
    IsCritical H (b + 1) ∧ (∀ e ∈ H, #e = r) ∧ #(H.biUnion id) = tuzaSize r b m := by
  sorry

/-- **The maximum number of vertices for large `r`.** Let `t ≥ 3` and `r ≥ 500 t! t^t`. Then
`v_max(r, t) = M(r, t - 1)`: this is the largest number of vertices of a `τ`-critical hypergraph with
`τ = t` all of whose edges have at most `r` elements. -/
theorem vmax_large {r t : ℕ} (ht : 3 ≤ t) (hr : 500 * t ! * t ^ t ≤ r) :
    IsGreatest (criticalSizes r t) (M r (t - 1)) := by
  sorry

/-- **The extremal hypergraphs for large `r`.** Let `t ≥ 3` and `r ≥ 500 t! t^t`, and let `H` be a
`τ`-critical hypergraph with `τ(H) = t` all of whose edges have at most `r` elements. Then `H` has
`M(r, t - 1)` vertices if and only if there is a set `X` with `m* = ⌈(t - 1)(r + t - 1) / t⌉` elements
such that the edges `e` together with the sets `X ∖ e` are Tuza's construction on `X`. -/
theorem critical_eq_large_iff {V : Type*} [DecidableEq V] {r t : ℕ} (ht : 3 ≤ t)
    (hr : 500 * t ! * t ^ t ≤ r) {H : Finset (Finset V)} (hc : IsCritical H t)
    (hH : ∀ e ∈ H, #e ≤ r) :
    #(H.biUnion id) = M r (t - 1) ↔
      ∃ X, IsTuza r (t - 1) (mStar r (t - 1)) (fun e : H => (e : Finset V))
        (fun e : H => X \ (e : Finset V)) X := by
  sorry

/-- **The maximum number of vertices for `t = 3`.** For every `r ≥ 2` we have `v_max(r, 3) = M(r, 2)`: this
is the largest number of vertices of a `τ`-critical hypergraph with `τ = 3` all of whose edges have at
most `r` elements. -/
theorem vmax_three {r : ℕ} (hr : 2 ≤ r) : IsGreatest (criticalSizes r 3) (M r 2) := by
  sorry

/-- **The extremal hypergraphs for `t = 3` and `r ≥ 7`.** Let `H` be a `τ`-critical hypergraph with
`τ(H) = 3` all of whose edges have at most `r` elements. Then `H` has `M(r, 2)` vertices if and only if
there is a set `X` with `m* = ⌈(2r + 4) / 3⌉` elements such that the edges `e` together with the sets
`X ∖ e` are Tuza's construction on `X`. -/
theorem critical_eq_three_iff {V : Type*} [DecidableEq V] {r : ℕ} (hr : 7 ≤ r)
    {H : Finset (Finset V)} (hc : IsCritical H 3) (hH : ∀ e ∈ H, #e ≤ r) :
    #(H.biUnion id) = M r 2 ↔
      ∃ X, IsTuza r 2 (mStar r 2) (fun e : H => (e : Finset V))
        (fun e : H => X \ (e : Finset V)) X := by
  sorry

end SetPair
