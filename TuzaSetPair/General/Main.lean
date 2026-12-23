module

public import TuzaSetPair.General.Sum

/-!
# Tuza's set-pair problem: `n(a,b) = M a b` for `b ≥ 2` and `a ≥ 500 (b+1)! (b+1)^(b+1)`

`ground_le` is the upper bound, `exists_ground_eq` is Tuza's construction (for `2 ≤ b ≤ a`), and
`tuza_general` puts them together. `unique_structure` and `unique_iso` say that Tuza's construction with
`m = ⌈b(a+b)/(b+1)⌉ = ms a b` is the only extremal system.
-/

@[expose] public section

namespace TuzaGen

open Finset Tuza
open scoped Nat

/-! ### The upper bound -/

section upper

variable {ι α : Type*} {A B : ι → Finset α} {a b : ℕ}

lemma le_of_large (hb : 2 ≤ b) (ha : 500 * (b + 1)! * (b + 1) ^ (b + 1) ≤ a) : b ≤ a := by
  have := sq_le_of_large hb ha
  nlinarith

/-- The number of vertices of the sets `B i`. -/
lemma card_vset_le [Fintype ι] [DecidableEq α] (h : IsISP A B) (hA : ∀ i, #(A i) ≤ a)
    (hB : ∀ i, #(B i) = b) : #(vset B) ≤ b * (a + b).choose b := by
  have h1 : #(vset B) ≤ ∑ i, #(B i) := Finset.card_biUnion_le
  rw [Finset.sum_congr rfl fun i _ => hB i, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm] at h1
  exact h1.trans (Nat.mul_le_mul_left b (card_le_choose h hA hB))

/-- (6b) The main inequality for a system with `A i ⊆ V`, with a gain for every bad pair. -/
theorem main_ineq [Fintype ι] [DecidableEq α] (h : IsISP A B) (hAV : ∀ i, A i ⊆ vset B)
    (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = b) (hb : 2 ≤ b)
    (ha : 500 * (b + 1)! * (b + 1) ^ (b + 1) ≤ a) :
    ∃ g : ℝ, 0 < g ∧ (#(vset B) : ℝ) + ((∑ i, (a - #(A i)) : ℕ) : ℝ) + g * Pbad A B ≤ M a b := by
  have hab := le_of_large hb ha
  have hfin := final_ineq hb ha
  set L : ℝ := 150 * ((b : ℝ) + 1) ^ (b + 1) * ((a : ℝ) + 2 * b) ^ b with hL
  have hL0 : 0 ≤ L := by positivity
  have hn : (#(vset B) : ℝ) ≤ b * ((a + b).choose b : ℝ) := by exact_mod_cast card_vset_le h hA hB
  set n : ℝ := (#(vset B) : ℝ) with hnd
  have hout := sum_wt_out_le h hAV hA hB hb hab
  rw [← hL] at hout
  have hwt := sum_wt_add_Pbad_le h hAV hB (by omega : 1 ≤ b)
  refine ⟨M a b - n - L, by linarith, ?_⟩
  have h1 : ∀ i, ((a - #(A i) : ℕ) : ℝ) ≤ wt A b i * (M a b - n) + wt A b i * #(out A B i) := by
    intro i
    have h2 := f_le_M (a := a) (b := b) (m := #(A i) + b) (by omega) (by have := hA i; omega)
    have e : a + b - (#(A i) + b) = a - #(A i) := by omega
    rw [f, e] at h2
    have h3 : ((#(A i) + b : ℕ) : ℝ) + ((#(A i) + b).choose b : ℕ) * ((a - #(A i) : ℕ) : ℝ) ≤ M a b := by
      exact_mod_cast h2
    have h4 : n = ((#(A i) + b : ℕ) : ℝ) + #(out A B i) := by
      rw [hnd, card_vset h hAV hB i, Nat.cast_add]
    have hC : (0 : ℝ) < ((#(A i) + b).choose b : ℕ) := by
      exact_mod_cast Nat.choose_pos (n := #(A i) + b) (k := b) (by omega)
    rw [← mul_add]
    unfold wt
    rw [one_div_mul_eq_div, le_div_iff₀ hC]
    linarith
  have h5 := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => h1 i
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h5
  have h6 : (∑ i, wt A b i) * (M a b - n) ≤ (1 - Pbad A B) * (M a b - n) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  rw [Nat.cast_sum]
  linarith

/-- The upper bound for a finite index type. -/
theorem ground_le_finite [Fintype ι] [DecidableEq α] (hb : 2 ≤ b)
    (ha : 500 * (b + 1)! * (b + 1) ^ (b + 1) ≤ a) (h : IsISP A B)
    (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = b) :
    #(univ.biUnion fun i => A i ∪ B i) ≤ M a b := by
  obtain ⟨g, hg, h1⟩ := main_ineq h.T (T_subset A B)
    (fun i => (Finset.card_le_card Finset.inter_subset_left).trans (hA i)) hB hb ha
  have h2 := mul_nonneg hg.le (Pbad_nonneg (T A B) B)
  have h3 : #(vset B) + ∑ i, (a - #(T A B i)) ≤ M a b := by
    have : ((#(vset B) + ∑ i, (a - #(T A B i)) : ℕ) : ℝ) ≤ M a b := by
      rw [Nat.cast_add]; linarith
    exact_mod_cast this
  exact (ground_card_le hA).trans h3

/-- **Upper bound.** The index type may be infinite, and `|A i| ≤ a` is enough. -/
theorem ground_le (hb : 2 ≤ b) (ha : 500 * (b + 1)! * (b + 1) ^ (b + 1) ≤ a) (h : IsISP A B)
    (hA : ∀ i, (A i).card ≤ a) (hB : ∀ i, (B i).card = b) :
    (⋃ i, (↑(A i) ∪ ↑(B i) : Set α)).encard ≤ M a b := by
  classical
  by_contra hc
  have h1 : ((M a b + 1 : ℕ) : ℕ∞) ≤ (⋃ i, (↑(A i) ∪ ↑(B i) : Set α)).encard := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt (not_le.1 hc)
  obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq h1
  have htf : t.Finite := Set.finite_of_encard_eq_coe ht
  have hch : ∀ x ∈ t, ∃ i, x ∈ A i ∪ B i := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hts hx)
    exact ⟨i, by simpa using hi⟩
  have hne : t.Nonempty := by
    rw [← Set.encard_pos, ht]; exact_mod_cast Nat.succ_pos _
  obtain ⟨x0, hx0⟩ := hne
  have : Nonempty ι := ⟨(hch x0 hx0).choose⟩
  choose! c hcc using hch
  let s : Finset ι := htf.toFinset.image c
  have h' : IsISP (fun i : s => A i) (fun i : s => B i) := by
    intro i j; rw [h i j, Subtype.ext_iff]
  have h2 := ground_le_finite hb ha h' (fun i => hA i) (fun i => hB i)
  have h3 : htf.toFinset ⊆ univ.biUnion fun i : s => A i ∪ B i := by
    intro x hx
    have hx' := htf.mem_toFinset.1 hx
    exact Finset.mem_biUnion.2 ⟨⟨c x, Finset.mem_image_of_mem c hx⟩, mem_univ _, hcc x hx'⟩
  have h4 := (Finset.card_le_card h3).trans h2
  rw [htf.encard_eq_coe_toFinset_card] at ht
  have h5 : #htf.toFinset = M a b + 1 := by exact_mod_cast ht
  omega

end upper

/-! ### Tuza's construction -/

section construction

/-- The `b`-subsets of an `m`-set. -/
abbrev Blocks (m b : ℕ) : Type := {P : Finset (Fin m) // #P = b}

/-- `X ∖ P` and `w` private elements. -/
def genA (m b w : ℕ) (P : Blocks m b) : Finset (Fin m ⊕ (Blocks m b × Fin w)) :=
  (univ \ P.1).disjSum ({P} ×ˢ univ)

/-- The set `P` itself. -/
def genB (m b w : ℕ) (P : Blocks m b) : Finset (Fin m ⊕ (Blocks m b × Fin w)) := P.1.disjSum ∅

variable {m b w : ℕ}

lemma mem_genA_inl {P : Blocks m b} {x : Fin m} :
    (Sum.inl x : Fin m ⊕ (Blocks m b × Fin w)) ∈ genA m b w P ↔ x ∉ P.1 := by
  simp [genA]

lemma mem_genA_inr {P : Blocks m b} {q : Blocks m b × Fin w} :
    (Sum.inr q : Fin m ⊕ (Blocks m b × Fin w)) ∈ genA m b w P ↔ q.1 = P := by
  rw [genA, Finset.inr_mem_disjSum, Finset.mem_product]
  simp

lemma mem_genB_inl {P : Blocks m b} {x : Fin m} :
    (Sum.inl x : Fin m ⊕ (Blocks m b × Fin w)) ∈ genB m b w P ↔ x ∈ P.1 := by
  simp [genB]

lemma card_genA (m b w : ℕ) (P : Blocks m b) : #(genA m b w P) = m - b + w := by
  rw [genA, Finset.card_disjSum, Finset.card_product, Finset.card_sdiff_of_subset (subset_univ _),
    P.2]
  simp

lemma card_genB (m b w : ℕ) (P : Blocks m b) : #(genB m b w P) = b := by
  rw [genB, Finset.card_disjSum, P.2]; simp

lemma gen_isISP (m b w : ℕ) : IsISP (genA m b w) (genB m b w) := by
  intro P Q
  constructor
  · intro h
    have hsub : Q.1 ⊆ P.1 := by
      intro x hx
      by_contra hxP
      exact Finset.disjoint_left.1 h (mem_genA_inl.2 hxP) (mem_genB_inl.2 hx)
    exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [P.2, Q.2])).symm
  · rintro rfl
    refine Finset.disjoint_left.2 ?_
    rintro (x | q) h1 h2
    · exact mem_genA_inl.1 h1 (mem_genB_inl.1 h2)
    · simp [genB] at h2

lemma exists_block_mem (hb : 1 ≤ b) (hm : b ≤ m) (x : Fin m) : ∃ P : Blocks m b, x ∈ P.1 := by
  obtain ⟨P, h1, -, h2⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ {x})
    (by rw [Finset.card_singleton]; exact hb : #{x} ≤ b)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hm)
  exact ⟨⟨P, h2⟩, h1 (Finset.mem_singleton_self x)⟩

lemma card_blocks (m b : ℕ) : Fintype.card (Blocks m b) = m.choose b := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

lemma gen_ground (hb : 1 ≤ b) (hm : b ≤ m) :
    (⋃ P, (↑(genA m b w P) ∪ ↑(genB m b w P) : Set (Fin m ⊕ (Blocks m b × Fin w)))) = Set.univ := by
  refine Set.eq_univ_of_forall ?_
  rintro (x | q)
  · obtain ⟨P, hP⟩ := exists_block_mem hb hm x
    exact Set.mem_iUnion.2 ⟨P, Or.inr (Finset.mem_coe.2 (mem_genB_inl.2 hP))⟩
  · exact Set.mem_iUnion.2 ⟨q.1, Or.inl (Finset.mem_coe.2 (mem_genA_inr.2 rfl))⟩

lemma gen_card (a b m : ℕ) : Fintype.card (Fin m ⊕ (Blocks m b × Fin (a + b - m))) = f a b m := by
  rw [Fintype.card_sum, Fintype.card_prod, card_blocks, Fintype.card_fin, Fintype.card_fin, f]

/-- **Tuza's construction**: for `2 ≤ b ≤ a` there is a system with `|A i| = a`, `|B i| = b` and `M a b`
ground elements. -/
theorem exists_ground_eq {a b : ℕ} (hb : 2 ≤ b) (hab : b ≤ a) :
    ∃ (ι α : Type) (_ : Fintype ι) (_ : DecidableEq α) (A B : ι → Finset α),
      IsISP A B ∧ (∀ i, (A i).card = a) ∧ (∀ i, (B i).card = b) ∧
        (⋃ i, (↑(A i) ∪ ↑(B i) : Set α)).encard = M a b := by
  have hm := ms_mem hb hab
  refine ⟨Blocks (ms a b) b, Fin (ms a b) ⊕ (Blocks (ms a b) b × Fin (a + b - ms a b)), inferInstance,
    inferInstance, genA _ _ _, genB _ _ _, gen_isISP _ _ _, fun P => ?_, card_genB _ _ _, ?_⟩
  · rw [card_genA]; omega
  · rw [gen_ground (by omega) (by omega), Set.encard_univ, ENat.card_eq_coe_fintype_card, gen_card,
      M_eq hb hab]

end construction

/-- **Tuza's problem for `b ≥ 2` and `a ≥ 500 (b+1)! (b+1)^(b+1)`.** The largest size of the ground set
of an intersecting set-pair system with `|A i| = a` and `|B i| = b` is
`M a b = max_{b ≤ m ≤ a+b} (m + C(m,b) (a + b - m))`. -/
theorem tuza_general {a b : ℕ} (hb : 2 ≤ b) (ha : 500 * (b + 1)! * (b + 1) ^ (b + 1) ≤ a) :
    IsGreatest {k : ℕ∞ | ∃ (ι α : Type) (A B : ι → Finset α), IsISP A B ∧ (∀ i, (A i).card = a) ∧
      (∀ i, (B i).card = b) ∧ (⋃ i, (↑(A i) ∪ ↑(B i) : Set α)).encard = k} (M a b) := by
  constructor
  · obtain ⟨ι, α, -, -, A, B, h⟩ := exists_ground_eq hb (le_of_large hb ha)
    exact ⟨ι, α, A, B, h⟩
  · rintro k ⟨ι, α, A, B, h, hA, hB, rfl⟩
    exact ground_le hb ha h (fun i => (hA i).le) hB

/-! ### Uniqueness -/

section unique

variable {ι α : Type*} {A B : ι → Finset α} {a b : ℕ}

/-- The structure of the extremal systems for a finite index type. -/
theorem unique_finite [Fintype ι] [DecidableEq α] (hb : 2 ≤ b)
    (ha : 500 * (b + 1)! * (b + 1) ^ (b + 1) ≤ a) (h : IsISP A B)
    (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = b)
    (hG : #(univ.biUnion fun i => A i ∪ B i) = M a b) :
    #(vset B) = ms a b ∧ univ.image B = (vset B).powersetCard b ∧
      (∀ i, A i ∩ vset B = vset B \ B i) ∧ (∀ i, #(A i \ vset B) = a + b - ms a b) ∧
      ∀ i j, i ≠ j → Disjoint (A i \ vset B) (A j \ vset B) := by
  have hab := le_of_large hb ha
  have hms := ms_mem hb hab
  have hTa : ∀ i, #(T A B i) ≤ a := fun i => (Finset.card_le_card Finset.inter_subset_left).trans (hA i)
  have h1 := ground_card_le (B := B) hA
  obtain ⟨g, hg, h2⟩ := main_ineq h.T (T_subset A B) hTa hB hb ha
  have hM0 : 0 < M a b := by
    have := f_le_M (a := a) (b := b) (m := ms a b) (by omega) (by omega)
    unfold f at this; omega
  -- there are no bad pairs
  have hP0 : Pbad (T A B) B = 0 := by
    have h3 : (M a b : ℝ) ≤ #(vset B) + ((∑ i, (a - #(T A B i)) : ℕ) : ℝ) := by
      exact_mod_cast hG ▸ h1
    have h4 := Pbad_nonneg (T A B) B
    have h5 : g * Pbad (T A B) B ≤ 0 := by linarith
    nlinarith
  rw [hP0, mul_zero, add_zero] at h2
  have h2 : #(vset B) + ∑ i, (a - #(T A B i)) ≤ M a b := by exact_mod_cast h2
  have hout : ∀ i, #(out (T A B) B i) = 0 := by
    intro i
    have h3 := sum_wt_out_le h.T (T_subset A B) hTa hB hb hab
    rw [hP0, mul_zero] at h3
    have h4 : ∀ i ∈ (univ : Finset ι), 0 ≤ wt (T A B) b i * (#(out (T A B) B i) : ℝ) := fun i _ =>
      mul_nonneg (wt_pos _ _ _).le (Nat.cast_nonneg _)
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg h4).1 (le_antisymm h3 (Finset.sum_nonneg h4)) i
      (mem_univ i)
    rcases mul_eq_zero.1 h5 with h6 | h6
    · exact absurd h6 (wt_pos _ _ _).ne'
    · exact_mod_cast h6
  have hT : ∀ i, #(T A B i) + b = #(vset B) := fun i => by
    have := card_vset h.T (T_subset A B) hB i; have := hout i; omega
  have hsum : ∑ i, (a - #(T A B i)) = Fintype.card ι * (a + b - #(vset B)) := by
    rw [Finset.sum_congr rfl fun i _ => (by have := hT i; omega :
      a - #(T A B i) = a + b - #(vset B)), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have himg : univ.image B ⊆ (vset B).powersetCard b := by
    intro P hP
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hP
    exact Finset.mem_powersetCard.2 ⟨subset_vset B i, hB i⟩
  have hcard : #(univ.image B) = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ h.inj, Finset.card_univ]
  have hNle := Finset.card_le_card himg
  rw [hcard, Finset.card_powersetCard] at hNle
  have : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    rw [Finset.univ_eq_empty, Finset.biUnion_empty, Finset.card_empty] at hG
    omega
  obtain ⟨i0⟩ := this
  have hnb : b ≤ #(vset B) := by have := hT i0; omega
  have hna : #(vset B) ≤ a + b := by have := hTa i0; have := hT i0; omega
  have hf := f_le_M (a := a) (b := b) (m := #(vset B)) hnb hna
  have hmul := Nat.mul_le_mul_right (a + b - #(vset B)) hNle
  have hfe : f a b #(vset B) = #(vset B) + (#(vset B)).choose b * (a + b - #(vset B)) := rfl
  have hn := (f_eq_M_iff hb hab hnb hna).1 (le_antisymm hf (by omega))
  have hNeq : Fintype.card ι = (#(vset B)).choose b :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < a + b - #(vset B)) (by omega)
  -- the private parts
  have hG2 : (univ.biUnion fun i => A i ∪ B i) ⊆ vset B ∪ univ.biUnion fun i => A i \ vset B := by
    intro x hx
    obtain ⟨i, -, hx⟩ := Finset.mem_biUnion.1 hx
    by_cases hV : x ∈ vset B
    · exact Finset.mem_union_left _ hV
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, mem_univ _, ?_⟩)
      rcases Finset.mem_union.1 hx with hx | hx
      · exact Finset.mem_sdiff.2 ⟨hx, hV⟩
      · exact absurd (subset_vset B i hx) hV
  have hG3 := (Finset.card_le_card hG2).trans (Finset.card_union_le _ _)
  have hW : ∀ i ∈ (univ : Finset ι), #(A i \ vset B) ≤ a - #(T A B i) := by
    intro i _
    have h2 := Finset.card_sdiff_add_card_inter (A i) (vset B)
    have h3 := hA i
    unfold T; omega
  have hWs := Finset.sum_le_sum hW
  have hWu : #(univ.biUnion fun i => A i \ vset B) ≤ ∑ i, #(A i \ vset B) := Finset.card_biUnion_le
  have hWe := (Finset.sum_eq_sum_iff_of_le hW).1 (by omega)
  refine ⟨hn, Finset.eq_of_subset_of_card_le himg ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · rw [hcard, Finset.card_powersetCard, hNeq]
  · have h3 := Finset.card_eq_zero.1 (hout i)
    ext x
    constructor
    · intro hx
      exact Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hx).2, h.notMem_B (Finset.mem_inter.1 hx).1⟩
    · intro hx
      obtain ⟨hxV, hxB⟩ := Finset.mem_sdiff.1 hx
      by_contra hxT
      have : x ∈ out (T A B) B i := mem_out.2 ⟨hxV, hxT, hxB⟩
      rw [h3] at this
      exact absurd this (Finset.notMem_empty x)
  · have := hWe i (mem_univ i); have := hT i; omega
  · exact disjoint_of_sum_card_le (W := fun i => A i \ vset B) (by omega) hij

/-- **Uniqueness.** If the ground set has `M a b` elements, then there is a set `X` with `ms a b`
elements such that `i ↦ B i` is a bijection from the index type to the `b`-subsets of `X`,
`A i ∩ X = X ∖ B i`, and the sets `A i ∖ X` are pairwise disjoint and have `a + b - |X|` elements. -/
theorem unique_structure [DecidableEq α] (hb : 2 ≤ b)
    (ha : 500 * (b + 1)! * (b + 1) ^ (b + 1) ≤ a) (h : IsISP A B) (hA : ∀ i, #(A i) ≤ a)
    (hB : ∀ i, #(B i) = b) (hG : (⋃ i, (↑(A i) ∪ ↑(B i) : Set α)).encard = M a b) :
    ∃ X : Finset α, #X = ms a b ∧
      Set.BijOn B Set.univ (↑(X.powersetCard b) : Set (Finset α)) ∧
      (∀ i, A i ∩ X = X \ B i) ∧ (∀ i, #(A i \ X) = a + b - ms a b) ∧
      ∀ i j, i ≠ j → Disjoint (A i \ X) (A j \ X) := by
  have : Finite ι := finite_index h (Set.finite_of_encard_eq_coe hG)
  have := Fintype.ofFinite ι
  have hG' : #(univ.biUnion fun i => A i ∪ B i) = M a b := by
    have e : (⋃ i, (↑(A i) ∪ ↑(B i) : Set α)) = ↑(univ.biUnion fun i => A i ∪ B i) := by
      ext x; simp
    rw [e, Set.encard_coe_eq_coe_finsetCard] at hG
    exact_mod_cast hG
  obtain ⟨h1, h2, h3, h4, h5⟩ := unique_finite hb ha h hA hB hG'
  refine ⟨vset B, h1, ⟨fun i _ => ?_, h.inj.injOn, fun P hP => ?_⟩, h3, h4, h5⟩
  · rw [← h2]; exact Finset.mem_coe.2 (Finset.mem_image_of_mem B (mem_univ i))
  · rw [← h2] at hP
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hP)
    exact ⟨i, Set.mem_univ i, hi⟩

/-- **Uniqueness up to isomorphism.** Every system with `M a b` ground elements is an injective image
of the system `genA`, `genB` with `m = ms a b`. -/
theorem unique_iso (hb : 2 ≤ b) (ha : 500 * (b + 1)! * (b + 1) ^ (b + 1) ≤ a) (h : IsISP A B)
    (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = b)
    (hG : (⋃ i, (↑(A i) ∪ ↑(B i) : Set α)).encard = M a b) :
    ∃ (e : Blocks (ms a b) b ≃ ι)
      (g : Fin (ms a b) ⊕ (Blocks (ms a b) b × Fin (a + b - ms a b)) ↪ α),
      ∀ P, A (e P) = (genA (ms a b) b (a + b - ms a b) P).map g ∧
        B (e P) = (genB (ms a b) b (a + b - ms a b) P).map g := by
  classical
  obtain ⟨X, hX, hbij, h1, h2, h3⟩ := unique_structure hb ha h hA hB hG
  let x : Fin (ms a b) ≃ X := (Finset.equivFinOfCardEq hX).symm
  let x' : Fin (ms a b) ↪ α := x.toEmbedding.trans (Function.Embedding.subtype _)
  have hx' : ∀ k, x' k ∈ X := fun k => (x k).2
  have hx's : ∀ y ∈ X, ∃ k, x' k = y := fun y hy => ⟨x.symm ⟨y, hy⟩, by simp [x']⟩
  have hP : ∀ P : Blocks (ms a b) b, ∃ i, B i = P.1.map x' := by
    intro P
    have hmem : P.1.map x' ∈ (↑(X.powersetCard b) : Set (Finset α)) := by
      refine Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨fun y hy => ?_, ?_⟩)
      · obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hy; exact hx' k
      · rw [Finset.card_map, P.2]
    obtain ⟨i, -, hi⟩ := hbij.surjOn hmem
    exact ⟨i, hi⟩
  choose c hc using hP
  have hcb : Function.Bijective c := by
    constructor
    · intro P Q hPQ
      have := hc P
      rw [hPQ, hc Q] at this
      exact Subtype.ext (Finset.map_injective x' this).symm
    · intro i
      have hi := Finset.mem_powersetCard.1 (Finset.mem_coe.1 (hbij.mapsTo (Set.mem_univ i)))
      have hm : (univ.filter fun k => x' k ∈ B i).map x' = B i := by
        ext y
        rw [Finset.mem_map]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact (Finset.mem_filter.1 hk).2
        · intro hy
          obtain ⟨k, rfl⟩ := hx's y (hi.1 hy)
          exact ⟨k, Finset.mem_filter.2 ⟨mem_univ _, hy⟩, rfl⟩
      refine ⟨⟨univ.filter fun k => x' k ∈ B i, ?_⟩, h.inj ?_⟩
      · rw [← Finset.card_map x', hm, hB i]
      · rw [hc, hm]
  let e : Blocks (ms a b) b ≃ ι := Equiv.ofBijective c hcb
  let y : ∀ i, Fin (a + b - ms a b) ≃ ↥(A i \ X) := fun i => (Finset.equivFinOfCardEq (h2 i)).symm
  let g0 : Fin (ms a b) ⊕ (Blocks (ms a b) b × Fin (a + b - ms a b)) → α :=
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
        have hd := h3 (e P) (e Q) fun he => hne (e.injective he)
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
        refine ⟨Sum.inl k, mem_genA_inl.2 fun hk => ?_, rfl⟩
        refine h.notMem_B hv ?_
        change x' k ∈ B (c P)
        rw [hc P]; exact Finset.mem_map_of_mem _ hk
      · refine ⟨Sum.inr (P, (y (e P)).symm ⟨v, Finset.mem_sdiff.2 ⟨hv, hvX⟩⟩),
          mem_genA_inr.2 rfl, ?_⟩
        change ((y (e P) ((y (e P)).symm ⟨v, _⟩) : ↥(A (e P) \ X)) : α) = v
        rw [Equiv.apply_symm_apply]
    · rintro ⟨k | ⟨Q, k⟩, hk, rfl⟩
      · have hk' := mem_genA_inl.1 hk
        have : x' k ∈ X \ B (e P) := by
          refine Finset.mem_sdiff.2 ⟨hx' k, fun hkB => hk' ?_⟩
          change x' k ∈ B (c P) at hkB
          rw [hc P] at hkB
          simpa using hkB
        rw [← h1 (e P)] at this
        exact (Finset.mem_inter.1 this).1
      · obtain rfl : Q = P := mem_genA_inr.1 hk
        exact (hy (e Q) k).1
  · change B (c P) = _
    rw [hc P]
    ext v
    rw [Finset.mem_map, Finset.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨Sum.inl k, mem_genB_inl.2 hk, rfl⟩
    · rintro ⟨k | q, hk, rfl⟩
      · exact ⟨k, mem_genB_inl.1 hk, rfl⟩
      · simp [genB] at hk

end unique

end TuzaGen
