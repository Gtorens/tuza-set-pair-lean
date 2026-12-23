module

public import TuzaSetPair.General.Critical

/-!
# The statements of `Challenge.lean` and their proofs

This module contains the definitions of `Challenge.lean` once more and derives its theorems from the
modules `TuzaSetPair.General.*` (every `b ≥ 2` and large `a`) and `TuzaSetPair.Two.*` (`b = 2`).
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

section aux

variable {ι α : Type*} {A B : ι → Finset α} {a b m : ℕ} {X : Finset α}

lemma ground_eq (A B : ι → Finset α) : ground A B = ⋃ i, (↑(A i) ∪ ↑(B i) : Set α) := by
  ext x; simp [ground]

lemma M_eq_gen (a b : ℕ) : M a b = TuzaGen.M a b := rfl

lemma M_eq_two (a : ℕ) : M a 2 = Tuza.M a := TuzaGen.M_two a

lemma mStar_two (a : ℕ) : mStar a 2 = (2 * a + 6) / 3 := by
  unfold mStar; congr 1

lemma IsTuza.isISP [DecidableEq α] (h : IsTuza a b m A B X) : IsISP A B := by
  have hB : ∀ i, B i ⊆ X ∧ #(B i) = b := fun i => h.bij.mapsTo (Set.mem_univ i)
  intro i j
  constructor
  · intro hd
    refine h.bij.injOn (Set.mem_univ _) (Set.mem_univ _) ?_
    refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [(hB i).2, (hB j).2])).symm
    by_contra hxi
    have : x ∈ A i ∩ X := by rw [h.inter i]; exact Finset.mem_sdiff.2 ⟨(hB j).1 hx, hxi⟩
    exact Finset.disjoint_left.1 hd (Finset.mem_inter.1 this).1 hx
  · rintro rfl
    refine Finset.disjoint_left.2 fun x hx hxB => ?_
    have : x ∈ X \ B i := by rw [← h.inter i]; exact Finset.mem_inter.2 ⟨hx, (hB i).1 hxB⟩
    exact (Finset.mem_sdiff.1 this).2 hxB

/-- A system of Tuza's form is an injective image of the model `genA`, `genB`. -/
lemma IsTuza.model [DecidableEq α] (h : IsTuza a b m A B X) :
    ∃ (e : TuzaGen.Blocks m b ≃ ι) (g : Fin m ⊕ (TuzaGen.Blocks m b × Fin (a + b - m)) ↪ α),
      ∀ P, A (e P) = (TuzaGen.genA m b (a + b - m) P).map g ∧
        B (e P) = (TuzaGen.genB m b (a + b - m) P).map g := by
  classical
  have hI : IsISP A B := h.isISP
  have hB : ∀ i, B i ⊆ X ∧ #(B i) = b := fun i => h.bij.mapsTo (Set.mem_univ i)
  let x : Fin m ≃ X := (Finset.equivFinOfCardEq h.card_X).symm
  let x' : Fin m ↪ α := ⟨fun k => (x k : α), Subtype.val_injective.comp x.injective⟩
  have hx' : ∀ k, x' k ∈ X := fun k => (x k).2
  have hx's : ∀ v ∈ X, ∃ k, x' k = v := fun v hv => ⟨x.symm ⟨v, hv⟩, by
    change ((x (x.symm ⟨v, hv⟩) : X) : α) = v
    rw [Equiv.apply_symm_apply]⟩
  have hsub : ∀ P : TuzaGen.Blocks m b, P.1.map x' ⊆ X := fun P v hv => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hv; exact hx' k
  have hc : ∀ P : TuzaGen.Blocks m b, ∃ i, B i = P.1.map x' := fun P => by
    obtain ⟨i, -, hi⟩ := h.bij.surjOn (show P.1.map x' ∈ {P | P ⊆ X ∧ #P = b} from
      ⟨hsub P, by rw [Finset.card_map, P.2]⟩)
    exact ⟨i, hi⟩
  choose c hc using hc
  have hcb : Function.Bijective c := by
    constructor
    · intro P Q hPQ
      exact Subtype.ext (Finset.map_injective x' (by rw [← hc P, ← hc Q, hPQ]))
    · intro i
      have hm : (univ.filter fun k => x' k ∈ B i).map x' = B i := by
        ext y
        rw [Finset.mem_map]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact (Finset.mem_filter.1 hk).2
        · intro hy
          obtain ⟨k, rfl⟩ := hx's y ((hB i).1 hy)
          exact ⟨k, Finset.mem_filter.2 ⟨mem_univ _, hy⟩, rfl⟩
      refine ⟨⟨univ.filter fun k => x' k ∈ B i, ?_⟩, ?_⟩
      · rw [← Finset.card_map x', hm, (hB i).2]
      · exact h.bij.injOn (Set.mem_univ _) (Set.mem_univ _) (by rw [hc, hm])
  let e : TuzaGen.Blocks m b ≃ ι := Equiv.ofBijective c hcb
  let y : ∀ i, Fin (a + b - m) ≃ ↥(A i \ X) := fun i =>
    (Finset.equivFinOfCardEq (h.card_new i)).symm
  let g0 : Fin m ⊕ (TuzaGen.Blocks m b × Fin (a + b - m)) → α :=
    Sum.elim x' fun q => (y (e q.1) q.2 : α)
  have hy : ∀ i k, (y i k : α) ∈ A i ∧ (y i k : α) ∉ X := fun i k => Finset.mem_sdiff.1 (y i k).2
  have hg0 : Function.Injective g0 := by
    rintro (k | ⟨P, k⟩) (l | ⟨Q, l⟩) hkl
    · exact congrArg Sum.inl (x'.injective hkl)
    · exact absurd (show x' k = y (e Q) l from hkl) fun h => (hy (e Q) l).2 (h ▸ hx' k)
    · exact absurd (show (y (e P) k : α) = x' l from hkl) fun h => (hy (e P) k).2 (h ▸ hx' l)
    · have hkl : (y (e P) k : α) = y (e Q) l := hkl
      have hPQ : P = Q := by
        by_contra hne
        have hd := h.disjoint_new (e P) (e Q) fun he => hne (e.injective he)
        exact Finset.disjoint_left.1 hd (y (e P) k).2 (hkl ▸ (y (e Q) l).2)
      subst hPQ
      rw [(y (e P)).injective (Subtype.ext hkl)]
  refine ⟨e, ⟨g0, hg0⟩, fun P => ⟨?_, ?_⟩⟩
  · ext v
    rw [Finset.mem_map]
    constructor
    · intro hv
      by_cases hvX : v ∈ X
      · obtain ⟨k, rfl⟩ := hx's v hvX
        refine ⟨Sum.inl k, TuzaGen.mem_genA_inl.2 fun hk => ?_, rfl⟩
        refine Finset.disjoint_left.1 ((hI _ _).2 rfl) hv ?_
        change x' k ∈ B (c P)
        rw [hc P]; exact Finset.mem_map_of_mem _ hk
      · refine ⟨Sum.inr (P, (y (e P)).symm ⟨v, Finset.mem_sdiff.2 ⟨hv, hvX⟩⟩),
          TuzaGen.mem_genA_inr.2 rfl, ?_⟩
        change ((y (e P) ((y (e P)).symm ⟨v, _⟩) : ↥(A (e P) \ X)) : α) = v
        rw [Equiv.apply_symm_apply]
    · rintro ⟨k | ⟨Q, k⟩, hk, rfl⟩
      · have hk' := TuzaGen.mem_genA_inl.1 hk
        have : x' k ∈ X \ B (e P) := by
          refine Finset.mem_sdiff.2 ⟨hx' k, fun hkB => hk' ?_⟩
          change x' k ∈ B (c P) at hkB
          rw [hc P] at hkB
          simpa using hkB
        rw [← h.inter (e P)] at this
        exact (Finset.mem_inter.1 this).1
      · obtain rfl : Q = P := TuzaGen.mem_genA_inr.1 hk
        exact (hy (e Q) k).1
  · change B (c P) = _
    rw [hc P]
    ext v
    rw [Finset.mem_map, Finset.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨Sum.inl k, TuzaGen.mem_genB_inl.2 hk, rfl⟩
    · rintro ⟨k | q, hk, rfl⟩
      · exact ⟨k, TuzaGen.mem_genB_inl.1 hk, rfl⟩
      · simp [TuzaGen.genB] at hk

lemma ground_of_model {w : ℕ} (hb : 1 ≤ b) (hm : b ≤ m) (e : TuzaGen.Blocks m b ≃ ι)
    (g : Fin m ⊕ (TuzaGen.Blocks m b × Fin w) ↪ α)
    (h : ∀ P, A (e P) = (TuzaGen.genA m b w P).map g ∧ B (e P) = (TuzaGen.genB m b w P).map g) :
    ground A B = Set.range g := by
  ext x
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨P, rfl⟩ := e.surjective i
    rw [(h P).1, (h P).2] at hi
    rcases hi with hi | hi <;> obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hi <;> exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    have hy : y ∈ ⋃ P, (↑(TuzaGen.genA m b w P) ∪ ↑(TuzaGen.genB m b w P) : Set _) := by
      rw [TuzaGen.gen_ground hb hm]; exact Set.mem_univ y
    obtain ⟨P, hP⟩ := Set.mem_iUnion.1 hy
    refine ⟨e P, ?_⟩
    rw [(h P).1, (h P).2]
    exact hP.imp (fun h => Finset.mem_map_of_mem _ h) (fun h => Finset.mem_map_of_mem _ h)

/-- For `b < m` every element of Tuza's construction is in some `A i`. -/
lemma IsTuza.left_eq [DecidableEq α] (h : IsTuza a b m A B X) (hm : b < m) :
    {x | ∃ i, x ∈ A i} = ground A B := by
  ext x
  refine ⟨fun ⟨i, hi⟩ => ⟨i, Or.inl hi⟩, ?_⟩
  rintro ⟨i, hi | hi⟩
  · exact ⟨i, hi⟩
  · have hx : x ∈ X := (h.bij.mapsTo (Set.mem_univ i)).1 hi
    obtain ⟨P, hP, hPb⟩ := Finset.exists_subset_card_eq (s := X.erase x) (n := b)
      (by rw [Finset.card_erase_of_mem hx, h.card_X]; omega)
    obtain ⟨j, -, hj⟩ := h.bij.surjOn (show P ∈ {P | P ⊆ X ∧ #P = b} from
      ⟨hP.trans (Finset.erase_subset _ _), hPb⟩)
    refine ⟨j, (Finset.mem_inter.1 (?_ : x ∈ A j ∩ X)).1⟩
    rw [h.inter j, hj]
    exact Finset.mem_sdiff.2 ⟨hx, fun h => Finset.notMem_erase x X (hP h)⟩

end aux

/-! ## Tuza's construction -/

/-- **The maximum in the definition of `M(a, b)`.** For `a ≥ b ≥ 2` it is attained only at
`m* = ⌈b(a + b) / (b + 1)⌉`. -/
theorem tuzaSize_eq_M_iff {a b m : ℕ} (hb : 2 ≤ b) (hab : b ≤ a) (h1 : b ≤ m) (h2 : m ≤ a + b) :
    tuzaSize a b m = M a b ↔ m = mStar a b :=
  TuzaGen.f_eq_M_iff hb hab h1 h2

/-- **Tuza's construction exists** (Tuza 1985). Only the case `b ≤ m ≤ a + b` is of interest; the
difference `a + b - m` in the definition is that of natural numbers, and for `m < b` the index set is
empty. -/
theorem exists_isTuza (a b m : ℕ) :
    ∃ (ι α : Type) (_ : DecidableEq α) (A B : ι → Finset α) (X : Finset α), IsTuza a b m A B X := by
  refine ⟨TuzaGen.Blocks m b, Fin m ⊕ (TuzaGen.Blocks m b × Fin (a + b - m)), inferInstance,
    TuzaGen.genA m b (a + b - m), TuzaGen.genB m b (a + b - m), univ.disjSum ∅, ?_⟩
  constructor
  · simp
  · refine ⟨fun P _ => ⟨?_, TuzaGen.card_genB _ _ _ _⟩, fun P _ Q _ hPQ => ?_, ?_⟩
    · exact Finset.disjSum_mono (subset_univ _) subset_rfl
    · refine Subtype.ext (Finset.ext fun x => ?_)
      have hPQ : TuzaGen.genB m b (a + b - m) P = TuzaGen.genB m b (a + b - m) Q := hPQ
      rw [← TuzaGen.mem_genB_inl (w := a + b - m), hPQ, TuzaGen.mem_genB_inl]
    · rintro S ⟨hS, hSb⟩
      have hS' : S = S.toLeft.disjSum ∅ := by
        ext (x | q)
        · simp
        · simpa using fun h => by simpa using hS h
      refine ⟨⟨S.toLeft, ?_⟩, Set.mem_univ _, hS'.symm⟩
      have h1 := congrArg Finset.card hS'
      rw [Finset.card_disjSum, Finset.card_empty, Nat.add_zero, hSb] at h1
      exact h1.symm
  · intro P
    ext (x | q) <;> simp [TuzaGen.genA, TuzaGen.genB]
  · intro P
    have : TuzaGen.genA m b (a + b - m) P \ univ.disjSum ∅ =
        (univ : Finset (Fin (a + b - m))).map ⟨fun k => Sum.inr (P, k), fun k l h => by simpa using h⟩ := by
      ext (x | q)
      · simp
      · simp only [Finset.mem_sdiff, TuzaGen.mem_genA_inr, Finset.mem_map]
        obtain ⟨Q, k⟩ := q
        constructor
        · rintro ⟨h1, -⟩; exact ⟨k, mem_univ _, by rw [← h1]; rfl⟩
        · rintro ⟨l, -, hl⟩
          have hl : (Sum.inr (P, l) : Fin m ⊕ (TuzaGen.Blocks m b × Fin (a + b - m))) = Sum.inr (Q, k) := hl
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hl
          exact ⟨hl.1.symm, by simp⟩
    rw [this]; simp
  · intro P Q hPQ
    refine Finset.disjoint_left.2 ?_
    rintro (x | q) h1 h2
    · simp at h1
    · exact hPQ ((TuzaGen.mem_genA_inr.1 (Finset.mem_sdiff.1 h1).1).symm.trans
        (TuzaGen.mem_genA_inr.1 (Finset.mem_sdiff.1 h2).1))

/-- **The size of Tuza's construction** (Tuza 1985). A system of Tuza's form with `1 ≤ b ≤ m ≤ a + b` is an
intersecting set-pair system with `|A i| = a` and `|B i| = b`, and its ground set has
`m + C(m, b) (a + b - m)` elements. -/
theorem isTuza_system {ι α : Type*} [DecidableEq α] {a b m : ℕ} (hb : 1 ≤ b) (h1 : b ≤ m)
    (h2 : m ≤ a + b) {A B : ι → Finset α} {X : Finset α} (h : IsTuza a b m A B X) :
    IsISP A B ∧ (∀ i, #(A i) = a) ∧ (∀ i, #(B i) = b) ∧
      (ground A B).encard = tuzaSize a b m := by
  obtain ⟨e, g, hg⟩ := h.model
  refine ⟨h.isISP, fun i => ?_, fun i => (h.bij.mapsTo (Set.mem_univ i)).2, ?_⟩
  · obtain ⟨P, rfl⟩ := e.surjective i
    rw [(hg P).1, Finset.card_map, TuzaGen.card_genA]; omega
  · rw [ground_of_model hb h1 e g hg, ← Set.image_univ, g.injective.encard_image, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, TuzaGen.gen_card]
    rfl

/-- **Tuza's construction is unique up to isomorphism.** Two systems of Tuza's form with the same `a`,
`b` and `m` are isomorphic: there are a bijection `e` of the index sets and a bijection `g` of the
ground sets such that `x ∈ A i` if and only if `g x ∈ A' (e i)`, and `x ∈ B i` if and only if
`g x ∈ B' (e i)`. -/
theorem isTuza_unique {ι α ι' α' : Type*} [DecidableEq α] [DecidableEq α'] {a b m : ℕ} (hb : 1 ≤ b)
    (h1 : b ≤ m) {A B : ι → Finset α} {X : Finset α} {A' B' : ι' → Finset α'} {X' : Finset α'}
    (h : IsTuza a b m A B X) (h' : IsTuza a b m A' B' X') :
    ∃ (e : ι ≃ ι') (g : ground A B ≃ ground A' B'), ∀ i (x : ground A B),
      ((x : α) ∈ A i ↔ (g x : α') ∈ A' (e i)) ∧ ((x : α) ∈ B i ↔ (g x : α') ∈ B' (e i)) := by
  obtain ⟨e, g, hg⟩ := h.model
  obtain ⟨e', g', hg'⟩ := h'.model
  have hr := ground_of_model hb h1 e g hg
  have hr' := ground_of_model hb h1 e' g' hg'
  let G : ground A B ≃ ground A' B' := (Equiv.subtypeEquivRight fun x => by rw [hr]).trans
    ((Equiv.ofInjective g g.injective).symm.trans
      ((Equiv.ofInjective g' g'.injective).trans (Equiv.subtypeEquivRight fun x => by rw [hr'])))
  refine ⟨e.symm.trans e', G, fun i x => ?_⟩
  obtain ⟨P, rfl⟩ := e.surjective i
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, rfl⟩ : x ∈ Set.range g := hr ▸ hx
  have hG : (G ⟨g y, hx⟩ : α') = g' y := by
    have : (Equiv.ofInjective g g.injective).symm ⟨g y, y, rfl⟩ = y :=
      Equiv.ofInjective_symm_apply g.injective y
    change (g' ((Equiv.ofInjective g g.injective).symm ⟨g y, _⟩) : α') = g' y
    rw [this]
  rw [hG, Equiv.trans_apply, Equiv.symm_apply_apply, (hg P).1, (hg P).2, (hg' P).1, (hg' P).2]
  simp only [Finset.mem_map' g, Finset.mem_map' g', and_self]

/-! ## Every `b ≥ 2` and large `a` -/

/-- **The upper bound for large `a`.** Let `b ≥ 2` and `a ≥ 500 (b + 1)! (b + 1)^(b + 1)`. The ground set of
an intersecting set-pair system with `|A i| ≤ a` and `|B i| = b` has at most `M(a, b)` elements. The
index set and the type `α` may be infinite. -/
theorem ground_le_large {ι α : Type*} {a b : ℕ} (hb : 2 ≤ b)
    (ha : 500 * (b + 1)! * (b + 1) ^ (b + 1) ≤ a) {A B : ι → Finset α} (h : IsISP A B)
    (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = b) : (ground A B).encard ≤ M a b := by
  rw [ground_eq]; exact TuzaGen.ground_le hb ha h hA hB

/-- **Tuza's problem for large `a`.** Let `b ≥ 2` and `a ≥ 500 (b + 1)! (b + 1)^(b + 1)`. Then
`n(a, b) = M(a, b)`: the largest size of the ground set of an intersecting set-pair system with
`|A i| = a` and `|B i| = b` is `max_{b ≤ m ≤ a + b} (m + C(m, b) (a + b - m))`. -/
theorem tuza_large {a b : ℕ} (hb : 2 ≤ b) (ha : 500 * (b + 1)! * (b + 1) ^ (b + 1) ≤ a) :
    IsGreatest (groundSizes a b) (M a b) := by
  have := TuzaGen.tuza_general hb ha
  simp only [groundSizes, ground_eq]
  exact this

/-- If `n(a, b) = M(a, b)`, then this is also the largest size of the union of the sets `A i`. -/
lemma left_of_ground {a b : ℕ} (hb : 2 ≤ b) (hab : b ≤ a) (h : IsGreatest (groundSizes a b) (M a b)) :
    IsGreatest (leftSizes a b) (M a b) := by
  have hm : b + 1 ≤ mStar a b ∧ mStar a b < a + b := TuzaGen.ms_mem hb hab
  constructor
  · obtain ⟨ι, α, _, A, B, X, hX⟩ := exists_isTuza a b (mStar a b)
    obtain ⟨h1, h2, h3, h4⟩ := isTuza_system (by omega) (by omega) hm.2.le hX
    refine ⟨ι, α, A, B, h1, h2, h3, ?_⟩
    rw [hX.left_eq hm.1, h4, (tuzaSize_eq_M_iff hb hab (by omega) hm.2.le).2 rfl]
  · rintro k ⟨ι, α, A, B, h1, h2, h3, rfl⟩
    have hs : {x | ∃ i, x ∈ A i} ⊆ ground A B := fun x ⟨i, hi⟩ => ⟨i, Or.inl hi⟩
    exact (Set.encard_le_encard hs).trans (h.2 ⟨ι, α, A, B, h1, h2, h3, rfl⟩)

/-- **Tuza's problem in its original form, for large `a`.** Let `b ≥ 2` and
`a ≥ 500 (b + 1)! (b + 1)^(b + 1)`. The largest size of the union of the sets `A i` of an intersecting
set-pair system with `|A i| = a` and `|B i| = b` is also `M(a, b)`. -/
theorem tuza_large_left {a b : ℕ} (hb : 2 ≤ b) (ha : 500 * (b + 1)! * (b + 1) ^ (b + 1) ≤ a) :
    IsGreatest (leftSizes a b) (M a b) := by
  refine left_of_ground hb ?_ (tuza_large hb ha)
  have h1 : 1 ≤ 500 * (b + 1)! := Nat.mul_pos (by norm_num) (Nat.factorial_pos _)
  have h2 : b + 1 ≤ (b + 1) ^ (b + 1) := Nat.le_self_pow (by omega) _
  have h3 := Nat.mul_le_mul h1 h2
  omega

lemma isTuza_of_structure {ι α : Type*} [DecidableEq α] {a b m : ℕ} {A B : ι → Finset α}
    (h : ∃ X : Finset α, #X = m ∧ Set.BijOn B Set.univ (↑(X.powersetCard b) : Set (Finset α)) ∧
      (∀ i, A i ∩ X = X \ B i) ∧ (∀ i, #(A i \ X) = a + b - m) ∧
      ∀ i j, i ≠ j → Disjoint (A i \ X) (A j \ X)) : ∃ X, IsTuza a b m A B X := by
  obtain ⟨X, h1, h2, h3, h4, h5⟩ := h
  have e : (↑(X.powersetCard b) : Set (Finset α)) = {P | P ⊆ X ∧ #P = b} := by
    ext P; simp [Finset.mem_powersetCard]
  exact ⟨X, h1, e ▸ h2, h3, h4, h5⟩

lemma card_of_isTuza {ι α : Type*} [DecidableEq α] {a b : ℕ} (hb : 2 ≤ b) (hab : b ≤ a)
    {A B : ι → Finset α} (h : ∃ X, IsTuza a b (mStar a b) A B X) : (ground A B).encard = M a b := by
  obtain ⟨X, hX⟩ := h
  have hm : b + 1 ≤ mStar a b ∧ mStar a b < a + b := TuzaGen.ms_mem hb hab
  rw [(isTuza_system (by omega) (by omega) hm.2.le hX).2.2.2,
    (tuzaSize_eq_M_iff hb hab (by omega) hm.2.le).2 rfl]

/-- **The extremal systems for large `a`.** Let `b ≥ 2` and `a ≥ 500 (b + 1)! (b + 1)^(b + 1)`. The ground
set of an intersecting set-pair system with `|A i| ≤ a` and `|B i| = b` has `M(a, b)` elements if and only
if the system is Tuza's construction on a set with `m* = ⌈b(a + b) / (b + 1)⌉` elements. -/
theorem ground_eq_large_iff {ι α : Type*} [DecidableEq α] {a b : ℕ} (hb : 2 ≤ b)
    (ha : 500 * (b + 1)! * (b + 1) ^ (b + 1) ≤ a) {A B : ι → Finset α} (h : IsISP A B)
    (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = b) :
    (ground A B).encard = M a b ↔ ∃ X, IsTuza a b (mStar a b) A B X := by
  refine ⟨fun hG => ?_, card_of_isTuza hb (TuzaGen.le_of_large hb ha)⟩
  rw [ground_eq] at hG
  exact isTuza_of_structure (TuzaGen.unique_structure hb ha h hA hB hG)

/-! ## The case `b = 2` -/

/-- **The upper bound for `b = 2`.** Let `a ≥ 2`. The ground set of an intersecting set-pair system with
`|A i| ≤ a` and `|B i| = 2` has at most `M(a, 2)` elements. The index set and the type `α` may be
infinite. -/
theorem ground_le_two {ι α : Type*} {a : ℕ} (ha : 2 ≤ a) {A B : ι → Finset α} (h : IsISP A B)
    (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = 2) : (ground A B).encard ≤ M a 2 := by
  rw [ground_eq, M_eq_two]; exact Tuza.ground_le ha h hA hB

/-- **Tuza's problem for `b = 2`.** For every `a ≥ 2` we have `n(a, 2) = M(a, 2)`: the largest size of the
ground set of an intersecting set-pair system with `|A i| = a` and `|B i| = 2` is
`max_{2 ≤ m ≤ a + 2} (m + C(m, 2) (a + 2 - m))`. -/
theorem tuza_two {a : ℕ} (ha : 2 ≤ a) : IsGreatest (groundSizes a 2) (M a 2) := by
  have := Tuza.tuza_b2 ha
  rw [M_eq_two]
  simp only [groundSizes, ground_eq]
  exact this

/-- **Tuza's problem in its original form, for `b = 2`.** For every `a ≥ 2` the largest size of the union
of the sets `A i` of an intersecting set-pair system with `|A i| = a` and `|B i| = 2` is also `M(a, 2)`. -/
theorem tuza_two_left {a : ℕ} (ha : 2 ≤ a) : IsGreatest (leftSizes a 2) (M a 2) := by
  exact left_of_ground le_rfl ha (tuza_two ha)

/-- **The extremal systems for `b = 2` and `a ≥ 7`.** The ground set of an intersecting set-pair system
with `|A i| ≤ a` and `|B i| = 2` has `M(a, 2)` elements if and only if the system is Tuza's construction
on a set with `m* = ⌈(2a + 4) / 3⌉` elements. -/
theorem ground_eq_two_iff {ι α : Type*} [DecidableEq α] {a : ℕ} (ha : 7 ≤ a) {A B : ι → Finset α}
    (h : IsISP A B) (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = 2) :
    (ground A B).encard = M a 2 ↔ ∃ X, IsTuza a 2 (mStar a 2) A B X := by
  refine ⟨fun hG => ?_, card_of_isTuza le_rfl (by omega)⟩
  rw [ground_eq, M_eq_two] at hG
  rw [mStar_two]
  exact isTuza_of_structure (Tuza.unique_structure ha h hA hB hG)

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

section aux

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)}

lemma isTransversal_iff {S : Finset V} : IsTransversal H S ↔ Tuza.IsTrans H S := by
  simp only [IsTransversal, Tuza.IsTrans, Finset.Nonempty, Finset.mem_inter]

lemma isCritical_iff {t : ℕ} (ht : 1 ≤ t) : IsCritical H t ↔ Tuza.Critical H ∧ Tuza.tau H = t := by
  constructor
  · rintro ⟨⟨S, hS, hSt⟩, h2, h3⟩
    have hτ : Tuza.tau H = t := by
      refine le_antisymm (hSt ▸ Tuza.tau_le (isTransversal_iff.1 hS)) ?_
      obtain ⟨S', h, h'⟩ := Tuza.exists_tau ⟨S, isTransversal_iff.1 hS⟩
      exact h' ▸ h2 S' (isTransversal_iff.2 h)
    refine ⟨fun e he => ?_, hτ⟩
    obtain ⟨S', h, h'⟩ := h3 e he
    exact hτ ▸ (Tuza.tau_le (isTransversal_iff.1 h)).trans_lt h'
  · rintro ⟨hc, rfl⟩
    obtain ⟨S, hS⟩ := Tuza.exists_trans_of_pos ht
    refine ⟨?_, fun S hS => Tuza.tau_le (isTransversal_iff.1 hS), fun e he => ?_⟩
    · obtain ⟨S', h, h'⟩ := Tuza.exists_tau ⟨S, hS⟩
      exact ⟨S', isTransversal_iff.2 h, h'⟩
    · obtain ⟨S', h, h'⟩ := Tuza.exists_tau (H := H.erase e)
        ⟨S, fun f hf => hS f (Finset.mem_of_mem_erase hf)⟩
      exact ⟨S', isTransversal_iff.2 h, h' ▸ hc e he⟩

end aux

/-- **The critical hypergraphs of Tuza's construction.** Let `1 ≤ b < m ≤ r + b`, and let the edges `e` of
the hypergraph `H` together with the sets `X ∖ e` be Tuza's construction on `X` with `m` elements. Then `H` is `τ`-critical
with `τ(H) = b + 1`, all its edges have `r` elements, and it has `m + C(m, b) (r + b - m)` vertices. -/
theorem isTuza_critical {V : Type*} [DecidableEq V] {r b m : ℕ} (hb : 1 ≤ b) (h1 : b < m)
    (h2 : m ≤ r + b) {H : Finset (Finset V)} {X : Finset V}
    (h : IsTuza r b m (fun e : H => (e : Finset V)) (fun e : H => X \ (e : Finset V)) X) :
    IsCritical H (b + 1) ∧ (∀ e ∈ H, #e = r) ∧ #(H.biUnion id) = tuzaSize r b m := by
  obtain ⟨hI, hA, hB, hG⟩ := isTuza_system hb h1.le h2 h
  obtain ⟨e, g, hg⟩ := h.model
  have hH : ∀ f, f ∈ H ↔ ∃ P, f = (TuzaGen.genA m b (r + b - m) P).map g := by
    intro f
    constructor
    · intro hf; exact ⟨e.symm ⟨f, hf⟩, by rw [← (hg _).1, Equiv.apply_symm_apply]⟩
    · rintro ⟨P, rfl⟩; rw [← (hg P).1]; exact (e P).2
  have hmeet : ∀ f (hf : f ∈ H), IsTransversal (H.erase f) (X \ f) := by
    intro f hf f' hf'
    obtain ⟨hne, hf'⟩ := Finset.mem_erase.1 hf'
    by_contra hc
    push Not at hc
    refine hne (congrArg Subtype.val ((hI ⟨f', hf'⟩ ⟨f, hf⟩).1 (Finset.disjoint_left.2 hc)))
  obtain ⟨P, -⟩ := TuzaGen.exists_block_mem hb h1.le ⟨0, by omega⟩
  have hP := (e P).2
  set f : Finset V := (e P : Finset V) with hf
  have hcard : ∀ f ∈ H, #(X \ f) = b := fun f hf => hB ⟨f, hf⟩
  refine ⟨⟨?_, fun S hS => ?_, fun f hf => ⟨X \ f, hmeet f hf, by rw [hcard f hf]; omega⟩⟩,
    fun f hf => hA ⟨f, hf⟩, ?_⟩
  · have hr : 0 < #f := by have := hA ⟨f, hP⟩; simp only at this; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hr
    refine ⟨insert x (X \ f), fun f' hf' => ?_, ?_⟩
    · by_cases hff : f' = f
      · exact ⟨x, hff ▸ hx, Finset.mem_insert_self _ _⟩
      · obtain ⟨y, hy, hy'⟩ := hmeet f hP f' (Finset.mem_erase.2 ⟨hff, hf'⟩)
        exact ⟨y, hy, Finset.mem_insert_of_mem hy'⟩
    · rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_sdiff.1 h).2 hx), hcard f hP]
  · have hS' : Tuza.IsTrans (TuzaGen.genH m b (r + b - m)) (S.preimage g g.injective.injOn) := by
      intro E hE
      obtain ⟨Q, -, rfl⟩ := Finset.mem_image.1 hE
      obtain ⟨x, hx, hxS⟩ := hS _ ((hH _).2 ⟨Q, rfl⟩)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      exact ⟨y, Finset.mem_inter.2 ⟨hy, Finset.mem_preimage.2 hxS⟩⟩
    refine (TuzaGen.genH_trans h1 hS').trans ?_
    rw [← Finset.card_map g]
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact Finset.mem_preimage.1 hy
  · have : (↑(H.biUnion id) : Set V) = ground (fun e : H => (e : Finset V)) (fun e : H => X \ e) := by
      rw [ground_of_model hb h1.le e g hg]
      ext x
      simp only [Finset.coe_biUnion, Set.mem_iUnion, id, Finset.mem_coe, Set.mem_range]
      constructor
      · rintro ⟨f, hf, hx⟩
        obtain ⟨Q, rfl⟩ := (hH f).1 hf
        obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
        exact ⟨y, rfl⟩
      · rintro ⟨y, rfl⟩
        have hy : y ∈ Tuza.verts (TuzaGen.genH m b (r + b - m)) := by
          rw [TuzaGen.genH_verts h1]; exact mem_univ y
        obtain ⟨E, hE, hyE⟩ := Finset.mem_biUnion.1 hy
        obtain ⟨Q, -, rfl⟩ := Finset.mem_image.1 hE
        exact ⟨_, (hH _).2 ⟨Q, rfl⟩, Finset.mem_map_of_mem _ hyE⟩
    rw [← this, Set.encard_coe_eq_coe_finsetCard] at hG
    exact_mod_cast hG

/-- The case of equality for hypergraphs follows from that for set-pair systems. -/
lemma critical_eq_iff_aux {V : Type*} [DecidableEq V] {r b : ℕ} (hb : 2 ≤ b) (hbr : b ≤ r)
    {H : Finset (Finset V)} (hc : IsCritical H (b + 1))
    (hle : ∀ B : H → Finset V, IsISP (fun e : H => (e : Finset V)) B → (∀ e, #(B e) = b) →
      (ground (fun e : H => (e : Finset V)) B).encard ≤ M r b)
    (heq : ∀ B : H → Finset V, IsISP (fun e : H => (e : Finset V)) B → (∀ e, #(B e) = b) →
      (ground (fun e : H => (e : Finset V)) B).encard = M r b →
      ∃ X, IsTuza r b (mStar r b) (fun e : H => (e : Finset V)) B X) :
    #(H.biUnion id) = M r b ↔
      ∃ X, IsTuza r b (mStar r b) (fun e : H => (e : Finset V)) (fun e : H => X \ (e : Finset V)) X := by
  constructor
  · intro hM
    obtain ⟨hc, hτ⟩ := (isCritical_iff (by omega)).1 hc
    obtain ⟨B, h, hB⟩ := TuzaGen.exists_isp hc hτ
    have h1 := Set.encard_le_encard (Tuza.verts_subset_ground B)
    rw [Set.encard_coe_eq_coe_finsetCard, ← ground_eq (fun e : H => (e : Finset V)) B] at h1
    change ((#(H.biUnion id) : ℕ) : ℕ∞) ≤ _ at h1
    rw [hM] at h1
    obtain ⟨X, hX⟩ := heq B h hB (le_antisymm (hle B h hB) h1)
    refine ⟨X, ?_⟩
    have : B = fun e : H => X \ (e : Finset V) := by
      funext e
      have h2 : (e : Finset V) ∩ X = X \ B e := hX.inter e
      have h3 : B e ⊆ X := (hX.bij.mapsTo (Set.mem_univ e)).1
      ext x
      have h4 := Finset.ext_iff.1 h2 x
      simp only [Finset.mem_inter, Finset.mem_sdiff] at h4 ⊢
      constructor
      · intro hx; exact ⟨h3 hx, fun hxe => (h4.1 ⟨hxe, h3 hx⟩).2 hx⟩
      · rintro ⟨hx, hxe⟩; by_contra hxB; exact hxe (h4.2 ⟨hx, hxB⟩).1
    rw [← this]; exact hX
  · rintro ⟨X, hX⟩
    have hm : b + 1 ≤ mStar r b ∧ mStar r b < r + b := TuzaGen.ms_mem hb hbr
    rw [(isTuza_critical (by omega) hm.1 hm.2.le hX).2.2,
      (tuzaSize_eq_M_iff hb hbr (by omega) hm.2.le).2 rfl]

/-- **The maximum number of vertices for large `r`.** Let `t ≥ 3` and `r ≥ 500 t! t^t`. Then
`v_max(r, t) = M(r, t - 1)`: this is the largest number of vertices of a `τ`-critical hypergraph with
`τ = t` all of whose edges have at most `r` elements. -/
theorem vmax_large {r t : ℕ} (ht : 3 ≤ t) (hr : 500 * t ! * t ^ t ≤ r) :
    IsGreatest (criticalSizes r t) (M r (t - 1)) := by
  have := TuzaGen.vmax_general ht hr
  rw [M_eq_gen]
  convert this using 1
  ext n
  refine exists_congr fun V => exists_congr fun _ => exists_congr fun H => ?_
  rw [isCritical_iff (by omega), and_assoc]; rfl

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
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hb : 2 ≤ b := by omega
  exact critical_eq_iff_aux hb (TuzaGen.le_of_large hb hr) hc
    (fun B h hB => ground_le_large hb hr h (fun e => hH e.1 e.2) hB)
    (fun B h hB => (ground_eq_large_iff hb hr h (fun e => hH e.1 e.2) hB).1)

/-- **The maximum number of vertices for `t = 3`.** For every `r ≥ 2` we have `v_max(r, 3) = M(r, 2)`: this
is the largest number of vertices of a `τ`-critical hypergraph with `τ = 3` all of whose edges have at
most `r` elements. -/
theorem vmax_three {r : ℕ} (hr : 2 ≤ r) : IsGreatest (criticalSizes r 3) (M r 2) := by
  have := Tuza.vmax_three hr
  rw [M_eq_two]
  convert this using 1
  ext n
  refine exists_congr fun V => exists_congr fun _ => exists_congr fun H => ?_
  rw [isCritical_iff (by omega), and_assoc]; rfl

/-- **The extremal hypergraphs for `t = 3` and `r ≥ 7`.** Let `H` be a `τ`-critical hypergraph with
`τ(H) = 3` all of whose edges have at most `r` elements. Then `H` has `M(r, 2)` vertices if and only if
there is a set `X` with `m* = ⌈(2r + 4) / 3⌉` elements such that the edges `e` together with the sets
`X ∖ e` are Tuza's construction on `X`. -/
theorem critical_eq_three_iff {V : Type*} [DecidableEq V] {r : ℕ} (hr : 7 ≤ r)
    {H : Finset (Finset V)} (hc : IsCritical H 3) (hH : ∀ e ∈ H, #e ≤ r) :
    #(H.biUnion id) = M r 2 ↔
      ∃ X, IsTuza r 2 (mStar r 2) (fun e : H => (e : Finset V))
        (fun e : H => X \ (e : Finset V)) X :=
  critical_eq_iff_aux le_rfl (by omega) hc
    (fun B h hB => ground_le_two (by omega) h (fun e => hH e.1 e.2) hB)
    (fun B h hB => (ground_eq_two_iff hr h (fun e => hH e.1 e.2) hB).1)

end SetPair
