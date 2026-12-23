module

public import TuzaSetPair.Two.Critical

/-!
# Uniqueness of the extremal system for `a ≥ 7`

If `a ≥ 7` and the ground set has `M a` elements, then the system is Tuza's construction with
`m = ⌈(2a+4)/3⌉ = (2a+6)/3`. `unique_structure` describes the sets, `unique_iso` gives an isomorphism
with the model `tuzaA`, `tuzaB`, and `unique_critical` is the consequence for `τ`-critical hypergraphs.
-/

@[expose] public section

namespace Tuza

open Finset

variable {ι α : Type*} {A B : ι → Finset α} {a : ℕ}

/-- If the union is as large as the sum of the sizes, then the sets are pairwise disjoint. -/
lemma disjoint_of_sum_card_le [Fintype ι] [DecidableEq α] {W : ι → Finset α}
    (h : ∑ i, #(W i) ≤ #(univ.biUnion W)) {i j : ι} (hij : i ≠ j) : Disjoint (W i) (W j) := by
  classical
  refine Finset.disjoint_left.2 fun x hxi hxj => ?_
  let W' : ι → Finset α := fun k => if k = i then (W k).erase x else W k
  have h1 : univ.biUnion W ⊆ univ.biUnion W' := by
    intro y hy
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hy
    by_cases hyx : y = x
    · subst hyx
      refine Finset.mem_biUnion.2 ⟨j, mem_univ _, ?_⟩
      simpa only [W', ite_eq_right hij.symm] using hxj
    · refine Finset.mem_biUnion.2 ⟨k, mem_univ _, ?_⟩
      by_cases hki : k = i
      · simpa only [W', ite_eq_left hki] using Finset.mem_erase.2 ⟨hyx, hk⟩
      · simpa only [W', ite_eq_right hki] using hk
  have h2 : ∑ k, #(W' k) < ∑ k, #(W k) := by
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i, mem_univ _, ?_⟩
    · by_cases hki : k = i
      · simp only [W', ite_eq_left hki]; exact Finset.card_le_card (Finset.erase_subset _ _)
      · simp only [W', ite_eq_right hki]; exact le_rfl
    · simp only [W', ite_true]; exact Finset.card_erase_lt_of_mem hxi
  have h3 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  omega

/-- The structure of the extremal systems for a finite index type. -/
theorem unique_finite [Fintype ι] [DecidableEq α] (ha : 7 ≤ a) (h : IsISP A B)
    (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = 2)
    (hG : #(univ.biUnion fun i => A i ∪ B i) = M a) :
    #(vset B) = (2 * a + 6) / 3 ∧ univ.image B = (vset B).powersetCard 2 ∧
      (∀ i, A i ∩ vset B = vset B \ B i) ∧ (∀ i, #(A i \ vset B) = a + 2 - (2 * a + 6) / 3) ∧
      ∀ i j, i ≠ j → Disjoint (A i \ vset B) (A j \ vset B) := by
  have hN : 2 ≤ Fintype.card ι := by
    by_contra hN
    have h1 := lt_two_ground hA hB hN
    have h2 : f a (a + 2) = a + 2 := by simp [f]
    have h3 := (f_eq_M_iff (a := a) (m := a + 2) (by omega) (by omega) le_rfl).1
      (le_antisymm (f_le_M (by omega) le_rfl) (by omega))
    omega
  have S := sys_T h hB hA
  have h1 := ground_card_le (B := B) hA
  have h2 := S.main (by omega) hN
  have hII : ∀ i, #(II (T A B) B i) = 0 := by
    intro i
    by_contra hi
    have := S.main_strict ha hN ⟨i, hi⟩
    omega
  have hT : ∀ i, #(T A B i) + 2 = #(vset B) := fun i => by
    have := S.card_V i; have := hII i; omega
  have hsum : ∑ i, (a - #(T A B i)) = Fintype.card ι * (a + 2 - #(vset B)) := by
    rw [Finset.sum_congr rfl fun i _ => (by have := hT i; omega :
      a - #(T A B i) = a + 2 - #(vset B)), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have himg : univ.image B ⊆ (vset B).powersetCard 2 := by
    intro P hP
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hP
    exact Finset.mem_powersetCard.2 ⟨subset_vset B i, hB i⟩
  have hcard : #(univ.image B) = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ h.inj, Finset.card_univ]
  have hNle := Finset.card_le_card himg
  rw [hcard, Finset.card_powersetCard] at hNle
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i0⟩ := this
  have hn3 : 3 ≤ #(vset B) := by have := S.A_pos hN i0; have := hT i0; omega
  have hna : #(vset B) ≤ a + 2 := by have := S.le i0; have := hT i0; omega
  have hf := f_le_M (a := a) (m := #(vset B)) (by omega) hna
  have hmul := Nat.mul_le_mul_right (a + 2 - #(vset B)) hNle
  have hfe : f a #(vset B) = #(vset B) + (#(vset B)).choose 2 * (a + 2 - #(vset B)) := rfl
  have hn := (f_eq_M_iff (a := a) (by omega) (by omega) hna).1 (le_antisymm hf (by omega))
  have hNeq : Fintype.card ι = (#(vset B)).choose 2 :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < a + 2 - #(vset B)) (by omega)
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
  · have h3 := Finset.card_eq_zero.1 (hII i)
    ext x
    constructor
    · intro hx
      exact Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hx).2, h.notMem_B (Finset.mem_inter.1 hx).1⟩
    · intro hx
      obtain ⟨hxV, hxB⟩ := Finset.mem_sdiff.1 hx
      by_contra hxT
      have : x ∈ II (T A B) B i := mem_II.2 ⟨hxV, hxT, hxB⟩
      rw [h3] at this
      exact absurd this (Finset.notMem_empty x)
  · have := hWe i (mem_univ i); have := hT i; omega
  · exact disjoint_of_sum_card_le (W := fun i => A i \ vset B) (by omega) hij

/-- If the ground set is finite, then the index type is finite. -/
lemma finite_index (h : IsISP A B) (hG : (⋃ i, (↑(A i) ∪ ↑(B i) : Set α)).Finite) : Finite ι := by
  classical
  have hsub : ∀ i, B i ∈ hG.toFinset.powerset := by
    intro i
    refine Finset.mem_powerset.2 fun x hx => hG.mem_toFinset.2 (Set.mem_iUnion.2 ⟨i, Or.inr hx⟩)
  exact Finite.of_injective (fun i => (⟨B i, hsub i⟩ : hG.toFinset.powerset))
    fun i j hij => h.inj (congrArg Subtype.val hij)

/-- **Uniqueness for `a ≥ 7`.** If the ground set has `M a` elements, then there is a set `X` with
`(2a+6)/3` elements such that `i ↦ B i` is a bijection from the index type to the pairs of `X`,
`A i ∩ X = X ∖ B i`, and the sets `A i ∖ X` are pairwise disjoint and have `a + 2 - |X|` elements. -/
theorem unique_structure [DecidableEq α] (ha : 7 ≤ a) (h : IsISP A B) (hA : ∀ i, #(A i) ≤ a)
    (hB : ∀ i, #(B i) = 2) (hG : (⋃ i, (↑(A i) ∪ ↑(B i) : Set α)).encard = M a) :
    ∃ X : Finset α, #X = (2 * a + 6) / 3 ∧
      Set.BijOn B Set.univ (↑(X.powersetCard 2) : Set (Finset α)) ∧
      (∀ i, A i ∩ X = X \ B i) ∧ (∀ i, #(A i \ X) = a + 2 - (2 * a + 6) / 3) ∧
      ∀ i j, i ≠ j → Disjoint (A i \ X) (A j \ X) := by
  have : Finite ι := finite_index h (Set.finite_of_encard_eq_coe hG)
  have := Fintype.ofFinite ι
  have hG' : #(univ.biUnion fun i => A i ∪ B i) = M a := by
    have e : (⋃ i, (↑(A i) ∪ ↑(B i) : Set α)) = ↑(univ.biUnion fun i => A i ∪ B i) := by
      ext x; simp
    rw [e, Set.encard_coe_eq_coe_finsetCard] at hG
    exact_mod_cast hG
  obtain ⟨h1, h2, h3, h4, h5⟩ := unique_finite ha h hA hB hG'
  refine ⟨vset B, h1, ⟨fun i _ => ?_, h.inj.injOn, fun P hP => ?_⟩, h3, h4, h5⟩
  · rw [← h2]; exact Finset.mem_coe.2 (Finset.mem_image_of_mem B (mem_univ i))
  · rw [← h2] at hP
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hP)
    exact ⟨i, Set.mem_univ i, hi⟩

/-- **Uniqueness up to isomorphism for `a ≥ 7`.** Every system with `M a` ground elements is an
injective image of Tuza's system `tuzaA`, `tuzaB` with `m = (2a+6)/3`. -/
theorem unique_iso (ha : 7 ≤ a) (h : IsISP A B) (hA : ∀ i, #(A i) ≤ a)
    (hB : ∀ i, #(B i) = 2) (hG : (⋃ i, (↑(A i) ∪ ↑(B i) : Set α)).encard = M a) :
    ∃ (e : Pairs (ms a) ≃ ι) (g : Fin (ms a) ⊕ (Pairs (ms a) × Fin (a + 2 - ms a)) ↪ α),
      ∀ P, A (e P) = (tuzaA (ms a) (a + 2 - ms a) P).map g ∧
        B (e P) = (tuzaB (ms a) (a + 2 - ms a) P).map g := by
  classical
  obtain ⟨X, hX, hbij, h1, h2, h3⟩ := unique_structure ha h hA hB hG
  let x : Fin (ms a) ≃ X := (Finset.equivFinOfCardEq hX).symm
  let x' : Fin (ms a) ↪ α := x.toEmbedding.trans (Function.Embedding.subtype _)
  have hx' : ∀ k, x' k ∈ X := fun k => (x k).2
  have hx's : ∀ y ∈ X, ∃ k, x' k = y := fun y hy => ⟨x.symm ⟨y, hy⟩, by simp [x']⟩
  have hP : ∀ P : Pairs (ms a), ∃ i, B i = P.1.map x' := by
    intro P
    have hmem : P.1.map x' ∈ (↑(X.powersetCard 2) : Set (Finset α)) := by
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
  let e : Pairs (ms a) ≃ ι := Equiv.ofBijective c hcb
  let y : ∀ i, Fin (a + 2 - ms a) ≃ ↥(A i \ X) := fun i => (Finset.equivFinOfCardEq (h2 i)).symm
  let g0 : Fin (ms a) ⊕ (Pairs (ms a) × Fin (a + 2 - ms a)) → α :=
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
        refine ⟨Sum.inl k, mem_tuzaA_inl.2 fun hk => ?_, rfl⟩
        refine h.notMem_B hv ?_
        change x' k ∈ B (c P)
        rw [hc P]; exact Finset.mem_map_of_mem _ hk
      · refine ⟨Sum.inr (P, (y (e P)).symm ⟨v, Finset.mem_sdiff.2 ⟨hv, hvX⟩⟩),
          mem_tuzaA_inr.2 rfl, ?_⟩
        change ((y (e P) ((y (e P)).symm ⟨v, _⟩) : ↥(A (e P) \ X)) : α) = v
        rw [Equiv.apply_symm_apply]
    · rintro ⟨k | ⟨Q, k⟩, hk, rfl⟩
      · have hk' := mem_tuzaA_inl.1 hk
        have : x' k ∈ X \ B (e P) := by
          refine Finset.mem_sdiff.2 ⟨hx' k, fun hkB => hk' ?_⟩
          change x' k ∈ B (c P) at hkB
          rw [hc P] at hkB
          simpa using hkB
        rw [← h1 (e P)] at this
        exact (Finset.mem_inter.1 this).1
      · obtain rfl : Q = P := mem_tuzaA_inr.1 hk
        exact (hy (e Q) k).1
  · change B (c P) = _
    rw [hc P]
    ext v
    rw [Finset.mem_map, Finset.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨Sum.inl k, mem_tuzaB_inl.2 hk, rfl⟩
    · rintro ⟨k | q, hk, rfl⟩
      · exact ⟨k, mem_tuzaB_inl.1 hk, rfl⟩
      · simp [tuzaB] at hk

/-- **Uniqueness for `τ`-critical hypergraphs, `r ≥ 7`.** A `τ`-critical hypergraph with `τ = 3`, edges
of size at most `r` and `M r` vertices is an injective image of the hypergraph `tuzaH`. -/
theorem unique_critical {V : Type*} [DecidableEq V] {r : ℕ} (hr : 7 ≤ r) {H : Finset (Finset V)}
    (hc : Critical H) (h3 : tau H = 3) (hH : ∀ e ∈ H, #e ≤ r) (hM : #(verts H) = M r) :
    ∃ g : Fin (ms r) ⊕ (Pairs (ms r) × Fin (r + 2 - ms r)) ↪ V,
      H = (tuzaH (ms r) (r + 2 - ms r)).image fun e => e.map g := by
  obtain ⟨B, h, hB⟩ := hc.exists_isp h3
  have h1 := Set.encard_le_encard (verts_subset_ground B)
  rw [Set.encard_coe_eq_coe_finsetCard, hM] at h1
  have h2 := ground_le (by omega : 2 ≤ r) h (fun e => hH e.1 e.2) hB
  obtain ⟨e, g, hg⟩ := unique_iso hr h (fun e => hH e.1 e.2) hB (le_antisymm h2 h1)
  refine ⟨g, ?_⟩
  ext E
  simp only [tuzaH, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
  constructor
  · intro hE
    refine ⟨e.symm ⟨E, hE⟩, ?_⟩
    rw [← (hg _).1, Equiv.apply_symm_apply]
  · rintro ⟨P, rfl⟩
    rw [← (hg P).1]; exact (e P).2

end Tuza
