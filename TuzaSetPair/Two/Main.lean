module

public import TuzaSetPair.Two.Exceptions

/-!
# Tuza's set-pair problem for `b = 2`: `n(a,2) = M a` for every `a ≥ 2`

`ground_le` is the upper bound, `exists_ground_eq` is Tuza's construction, and `tuza_b2` puts them
together.
-/

@[expose] public section

namespace Tuza

open Finset

/-! ### The upper bound -/

section upper

variable {ι α : Type*} {A B : ι → Finset α} {a : ℕ}

lemma lt_two_ground [Fintype ι] [DecidableEq α] (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = 2)
    (hN : ¬ 2 ≤ Fintype.card ι) : #(univ.biUnion fun i => A i ∪ B i) ≤ a + 2 := by
  refine Finset.card_biUnion_le.trans ?_
  have h1 : ∀ i ∈ (univ : Finset ι), #(A i ∪ B i) ≤ a + 2 := fun i _ =>
    (Finset.card_union_le _ _).trans (Nat.add_le_add (hA i) (hB i).le)
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [Finset.card_univ, smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (by omega : Fintype.card ι ≤ 1)).trans (one_mul _).le

/-- The upper bound for a finite index type. -/
theorem ground_le_finite [Fintype ι] [DecidableEq α] (ha : 2 ≤ a) (h : IsISP A B)
    (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = 2) :
    #(univ.biUnion fun i => A i ∪ B i) ≤ M a := by
  by_cases hN : 2 ≤ Fintype.card ι
  · exact (ground_card_le hA).trans ((sys_T h hB hA).main ha hN)
  · exact (lt_two_ground hA hB hN).trans (le_M_of_le le_rfl)

/-- **Upper bound.** The index type may be infinite, and `|A i| ≤ a` is enough. -/
theorem ground_le (ha : 2 ≤ a) (h : IsISP A B) (hA : ∀ i, (A i).card ≤ a)
    (hB : ∀ i, (B i).card = 2) : (⋃ i, (↑(A i) ∪ ↑(B i) : Set α)).encard ≤ M a := by
  classical
  by_contra hc
  have h1 : ((M a + 1 : ℕ) : ℕ∞) ≤ (⋃ i, (↑(A i) ∪ ↑(B i) : Set α)).encard := by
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
  have h2 := ground_le_finite ha h' (fun i => hA i) (fun i => hB i)
  have h3 : htf.toFinset ⊆ univ.biUnion fun i : s => A i ∪ B i := by
    intro x hx
    have hx' := htf.mem_toFinset.1 hx
    exact Finset.mem_biUnion.2 ⟨⟨c x, Finset.mem_image_of_mem c hx⟩, mem_univ _, hcc x hx'⟩
  have h4 := (Finset.card_le_card h3).trans h2
  rw [htf.encard_eq_coe_toFinset_card] at ht
  have h5 : #htf.toFinset = M a + 1 := by exact_mod_cast ht
  omega

end upper

/-! ### Tuza's construction -/

section construction

/-- The pairs of an `m`-set. -/
abbrev Pairs (m : ℕ) : Type := {P : Finset (Fin m) // #P = 2}

/-- `X ∖ P` and `w` private elements. -/
def tuzaA (m w : ℕ) (P : Pairs m) : Finset (Fin m ⊕ (Pairs m × Fin w)) :=
  (univ \ P.1).disjSum ({P} ×ˢ univ)

/-- The pair `P` itself. -/
def tuzaB (m w : ℕ) (P : Pairs m) : Finset (Fin m ⊕ (Pairs m × Fin w)) := P.1.disjSum ∅

lemma mem_tuzaA_inl {m w : ℕ} {P : Pairs m} {x : Fin m} :
    (Sum.inl x : Fin m ⊕ (Pairs m × Fin w)) ∈ tuzaA m w P ↔ x ∉ P.1 := by
  simp [tuzaA]

lemma mem_tuzaA_inr {m w : ℕ} {P : Pairs m} {q : Pairs m × Fin w} :
    (Sum.inr q : Fin m ⊕ (Pairs m × Fin w)) ∈ tuzaA m w P ↔ q.1 = P := by
  rw [tuzaA, Finset.inr_mem_disjSum, Finset.mem_product]
  simp

lemma mem_tuzaB_inl {m w : ℕ} {P : Pairs m} {x : Fin m} :
    (Sum.inl x : Fin m ⊕ (Pairs m × Fin w)) ∈ tuzaB m w P ↔ x ∈ P.1 := by
  simp [tuzaB]

lemma card_tuzaA (m w : ℕ) (P : Pairs m) : #(tuzaA m w P) = m - 2 + w := by
  rw [tuzaA, Finset.card_disjSum, Finset.card_product, Finset.card_sdiff_of_subset (subset_univ _),
    P.2]
  simp

lemma card_tuzaB (m w : ℕ) (P : Pairs m) : #(tuzaB m w P) = 2 := by
  rw [tuzaB, Finset.card_disjSum, P.2]; simp

lemma tuza_isISP (m w : ℕ) : IsISP (tuzaA m w) (tuzaB m w) := by
  intro P Q
  constructor
  · intro h
    have hsub : Q.1 ⊆ P.1 := by
      intro x hx
      by_contra hxP
      exact Finset.disjoint_left.1 h (mem_tuzaA_inl.2 hxP) (mem_tuzaB_inl.2 hx)
    exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [P.2, Q.2])).symm
  · rintro rfl
    refine Finset.disjoint_left.2 ?_
    rintro (x | q) h1 h2
    · exact mem_tuzaA_inl.1 h1 (mem_tuzaB_inl.1 h2)
    · simp [tuzaB] at h2

lemma exists_pair_mem {m : ℕ} (hm : 2 ≤ m) (x : Fin m) : ∃ P : Pairs m, x ∈ P.1 := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  obtain ⟨y, hy⟩ := exists_ne x
  exact ⟨⟨{x, y}, Finset.card_pair hy.symm⟩, by simp⟩

lemma card_pairs (m : ℕ) : Fintype.card (Pairs m) = m.choose 2 := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

lemma tuza_ground {m w : ℕ} (hm : 2 ≤ m) :
    (⋃ P, (↑(tuzaA m w P) ∪ ↑(tuzaB m w P) : Set (Fin m ⊕ (Pairs m × Fin w)))) = Set.univ := by
  refine Set.eq_univ_of_forall ?_
  rintro (x | q)
  · obtain ⟨P, hP⟩ := exists_pair_mem hm x
    exact Set.mem_iUnion.2 ⟨P, Or.inr (Finset.mem_coe.2 (mem_tuzaB_inl.2 hP))⟩
  · exact Set.mem_iUnion.2 ⟨q.1, Or.inl (Finset.mem_coe.2 (mem_tuzaA_inr.2 rfl))⟩

lemma tuza_card (a m : ℕ) : Fintype.card (Fin m ⊕ (Pairs m × Fin (a + 2 - m))) = f a m := by
  rw [Fintype.card_sum, Fintype.card_prod, card_pairs, Fintype.card_fin, Fintype.card_fin, f]

/-- **Tuza's construction**: a system with `|A i| = a`, `|B i| = 2` and `M a` ground elements. -/
theorem exists_ground_eq {a : ℕ} (ha : 2 ≤ a) :
    ∃ (ι α : Type) (_ : Fintype ι) (_ : DecidableEq α) (A B : ι → Finset α),
      IsISP A B ∧ (∀ i, (A i).card = a) ∧ (∀ i, (B i).card = 2) ∧
        (⋃ i, (↑(A i) ∪ ↑(B i) : Set α)).encard = M a := by
  have hm := ms_mem ha
  refine ⟨Pairs (ms a), Fin (ms a) ⊕ (Pairs (ms a) × Fin (a + 2 - ms a)), inferInstance,
    inferInstance, tuzaA _ _, tuzaB _ _, tuza_isISP _ _, fun P => ?_, card_tuzaB _ _, ?_⟩
  · rw [card_tuzaA]; omega
  · rw [tuza_ground (by omega), Set.encard_univ, ENat.card_eq_coe_fintype_card, tuza_card,
      M_eq_ms ha]

end construction

/-- **Tuza's problem for `b = 2`.** For every `a ≥ 2` the largest size of the ground set of an
intersecting set-pair system with `|A i| = a` and `|B i| = 2` is
`M a = max_{2 ≤ m ≤ a+2} (m + C(m,2) (a + 2 - m))`. -/
theorem tuza_b2 {a : ℕ} (ha : 2 ≤ a) :
    IsGreatest {k : ℕ∞ | ∃ (ι α : Type) (A B : ι → Finset α), IsISP A B ∧ (∀ i, (A i).card = a) ∧
      (∀ i, (B i).card = 2) ∧ (⋃ i, (↑(A i) ∪ ↑(B i) : Set α)).encard = k} (M a) := by
  constructor
  · obtain ⟨ι, α, -, -, A, B, h⟩ := exists_ground_eq ha
    exact ⟨ι, α, A, B, h⟩
  · rintro k ⟨ι, α, A, B, h, hA, hB, rfl⟩
    exact ground_le ha h (fun i => (hA i).le) hB

end Tuza
