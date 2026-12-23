module

public import TuzaSetPair.Two.Small

/-!
# The two exceptional cases `(a, n, N) = (3, 6, 5)` and `(4, 9, 8)`

If `N = 1 + pp i + |II i|`, then the count in `Sys.card_ge` is exact: the pairs are `B i`, one pair
between `B i` and every `u ∈ PP i`, and one pair at every `v ∈ II i`.
-/

@[expose] public section

namespace Tuza

open Finset

variable {ι α : Type*} [Fintype ι] [DecidableEq α] {A B : ι → Finset α} {a : ℕ}

/-- The structure of the pairs if the count is exact. -/
lemma Sys.exact (S : Sys A B a) {i : ι} (hex : Fintype.card ι = 1 + pp A B i + #(II A B i)) :
    (∀ u ∈ A i, ∀ w ∈ A i, ¬ Adj B u w) ∧
    (∀ u ∈ A i, ∀ x ∈ B i, ∀ x' ∈ B i, Adj B u x → Adj B u x' → x = x') ∧
    (∀ v ∈ II A B i, ∀ u ∈ A i, ∀ u' ∈ A i, Adj B u v → Adj B u' v → u = u') := by
  obtain ⟨c1, c2, h1, h2, X, hX, hall⟩ := S.count i
  have hU : X = univ := (Finset.card_eq_iff_eq_univ X).1 (hX.trans hex.symm)
  have hall : ∀ l, l = i ∨ (∃ u ∈ PP A B i, l = c1 u) ∨ ∃ v ∈ II A B i, l = c2 v :=
    fun l => hall l (hU ▸ mem_univ l)
  have hBA : ∀ x ∈ B i, x ∉ A i := fun x hx => S.isp.notMem_A hx
  have hIA : ∀ x ∈ II A B i, x ∉ A i := fun x hx => (mem_II.1 hx).2.1
  refine ⟨?_, ?_, ?_⟩
  · rintro u hu w hw ⟨l, hl⟩
    have hmem : ∀ x ∈ B l, x ∈ A i := by
      intro x hx
      rw [hl, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rcases hall l with rfl | ⟨u', hu', rfl⟩ | ⟨v, hv, rfl⟩
    · exact hBA u (by rw [hl]; simp) hu
    · obtain ⟨x, hx, hl'⟩ := h1 u' hu'
      exact hBA x hx (hmem x (by rw [hl']; simp))
    · obtain ⟨x, hx, hl'⟩ := h2 v hv
      exact hIA v hv (hmem v (by rw [hl']; simp))
  · have key : ∀ u ∈ A i, ∀ x ∈ B i, ∀ l, B l = {u, x} → l = c1 u := by
      intro u hu x hx l hl
      rcases hall l with rfl | ⟨u', hu', rfl⟩ | ⟨v, hv, rfl⟩
      · exact absurd hu (hBA u (by rw [hl]; simp))
      · obtain ⟨x', hx', hl'⟩ := h1 u' hu'
        rw [hl] at hl'
        rw [(pair_sep hl' hu (mem_PP.1 hu').1 (hBA x hx) (hBA x' hx')).1]
      · obtain ⟨u', hu', hl'⟩ := h2 v hv
        rw [hl] at hl'
        have := (pair_sep hl' hu hu' (hBA x hx) (hIA v hv)).2
        exact absurd (this ▸ hx) (mem_II.1 hv).2.2
    rintro u hu x hx x' hx' ⟨l, hl⟩ ⟨l', hl'⟩
    rw [key u hu x hx l hl] at hl
    rw [key u hu x' hx' l' hl', hl] at hl'
    exact (pair_sep hl' hu hu (hBA x hx) (hBA x' hx')).2
  · have key : ∀ v ∈ II A B i, ∀ u ∈ A i, ∀ l, B l = {u, v} → l = c2 v := by
      intro v hv u hu l hl
      rcases hall l with rfl | ⟨u', hu', rfl⟩ | ⟨v', hv', rfl⟩
      · exact absurd hu (hBA u (by rw [hl]; simp))
      · obtain ⟨x', hx', hl'⟩ := h1 u' hu'
        rw [hl] at hl'
        have := (pair_sep hl' hu (mem_PP.1 hu').1 (hIA v hv) (hBA x' hx')).2
        exact absurd (this ▸ hx') (mem_II.1 hv).2.2
      · obtain ⟨u', hu', hl'⟩ := h2 v' hv'
        rw [hl] at hl'
        rw [(pair_sep hl' hu hu' (hIA v hv) (hIA v' hv')).2]
    rintro v hv u hu u' hu' ⟨l, hl⟩ ⟨l', hl'⟩
    rw [key v hv u hu l hl] at hl
    rw [key v hv u' hu' l' hl', hl] at hl'
    exact (pair_sep hl' hu hu' (hIA v hv) (hIA v hv)).1

/-- If the count is exact for `i` and `B l = {u, v}` with `v ∈ K i u`, then `pp l ≤ k i u`. -/
lemma Sys.pp_le_K (S : Sys A B a) {i l : ι} (hex : Fintype.card ι = 1 + pp A B i + #(II A B i))
    {u v : α} (hu : u ∈ A i) (hv : v ∈ K A B i u) (hl : B l = {u, v}) :
    pp A B l ≤ #(K A B i u) := by
  classical
  obtain ⟨x1, x2, x3⟩ := S.exact hex
  obtain ⟨hvA, hvB, -⟩ := mem_K.1 hv
  have huAl : u ∉ A l := S.isp.notMem_A (by rw [hl]; simp)
  have hvAl : v ∉ A l := S.isp.notMem_A (by rw [hl]; simp)
  have hsub : PP A B l ⊆ ((B i).filter fun x => Adj B u x) ∪ (K A B i u).erase v := by
    intro w hw
    obtain ⟨hwA, x, hx, hadj⟩ := mem_PP.1 hw
    rw [hl, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · by_cases h1 : w ∈ B i
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, hadj.symm⟩)
      · refine Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, mem_K.2 ⟨?_, h1, hadj.symm⟩⟩)
        · rintro rfl; exact hvAl hwA
        · exact fun h => x1 _ hu _ h hadj.symm
    · exfalso
      obtain ⟨l', hl'⟩ := hadj
      have hne : l' ≠ i := by rintro rfl; exact hvB (by rw [hl']; simp)
      obtain ⟨t, ht, htA⟩ := S.isp.meet hne
      rw [hl', Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · have := x3 _ (K_subset_II i u hv) u hu _ htA ⟨l, hl⟩ ⟨l', hl'⟩
        exact huAl (this ▸ hwA)
      · exact hvA htA
  have h1 : #((B i).filter fun x => Adj B u x) ≤ 1 := by
    refine Finset.card_le_one.2 fun x hx x' hx' => ?_
    rw [Finset.mem_filter] at hx hx'
    exact x2 u hu x hx.1 x' hx'.1 hx.2 hx'.2
  have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_erase_of_mem hv] at h2
  have := Finset.card_pos.2 ⟨v, hv⟩
  unfold pp
  omega

/-- If the count is exact, then `∑ k i u = |II i|`. -/
lemma Sys.sum_K_eq (S : Sys A B a) {i : ι} (hex : Fintype.card ι = 1 + pp A B i + #(II A B i)) :
    ∑ u ∈ A i, #(K A B i u) = #(II A B i) := by
  obtain ⟨-, -, x3⟩ := S.exact hex
  refine le_antisymm ?_ (S.sum_K i)
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_card (Finset.biUnion_subset.2 fun u _ => K_subset_II i u)
  · intro u hu u' hu' hne
    refine Finset.disjoint_left.2 fun v hv hv' => hne ?_
    exact x3 v (K_subset_II i u hv) u hu u' hu' (mem_K.1 hv).2.2 (mem_K.1 hv').2.2

omit [Fintype ι] in
lemma pp_eq_sum (i : ι) : pp A B i = ∑ u ∈ A i, if jj B i u ≠ 0 then 1 else 0 :=
  Finset.card_filter _ _

/-! ### The case `a = 3`, `n = 6`, `N = 5` -/

lemma num3_1 : ∀ j ∈ List.range 3, 6 / 5 < 1 + phi j 3 3 := by decide +kernel

lemma num3_2 : ∀ j ∈ List.range 3, ∀ j' ∈ List.range 3, ∀ k ∈ List.range 4, ∀ k' ∈ List.range 4,
    2 ≤ k + k' → 6 / 5 < 1 + (phi j 4 k + phi j' 4 k') ∨
      (6 / 5 = 1 + (phi j 4 k + phi j' 4 k') ∧ j ≠ 0 ∧ j' ≠ 0 ∧ k = 1 ∧ k' = 1) := by
  decide +kernel

lemma Sys.local3 (S : Sys A B 3) (hn : #(vset B) = 6) (hN : Fintype.card ι = 5) (i : ι) :
    ((3 - #(A i) : ℕ) : ℚ) < 5 * kappa A B i ∨ (((3 - #(A i) : ℕ) : ℚ) = 5 * kappa A B i ∧
      #(A i) = 2 ∧ pp A B i = 2 ∧ ∀ u ∈ A i, #(K A B i u) = 1) := by
  have hV := S.card_V i
  have hle := S.le i
  have hpos := S.A_pos (by omega) i
  have hsum := S.sum_K i
  have hk := kappa_mul (A := A) (B := B) i
  obtain h | h | h : #(A i) = 1 ∨ #(A i) = 2 ∨ #(A i) = 3 := by omega
  · left
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 h
    have hKu := S.card_K_le (i := i) (u := u) (by simp [hu])
    have hj := S.jj_le i u
    rw [h, hu, Finset.sum_singleton] at hk
    rw [hu, Finset.sum_singleton] at hsum
    have e : #(K A B i u) = 3 := by omega
    have := num3_1 (jj B i u) (List.mem_range.2 (by omega))
    rw [e] at hk
    have e2 : ((1 + 2).choose 2 : ℕ) = 3 := by decide
    rw [e2] at hk
    rw [h]
    norm_num at hk ⊢
    linarith
  · obtain ⟨u, v, huv, hu⟩ := Finset.card_eq_two.1 h
    have hKu := S.card_K_le (i := i) (u := u) (by simp [hu])
    have hKv := S.card_K_le (i := i) (u := v) (by simp [hu])
    have hj := S.jj_le i u
    have hj' := S.jj_le i v
    have hp := pp_eq_sum (A := A) (B := B) i
    rw [hu, Finset.sum_pair huv] at hp hsum
    rw [h, hu, Finset.sum_pair huv] at hk
    have e2 : ((2 + 2).choose 2 : ℕ) = 6 := by decide
    rw [e2] at hk
    have := num3_2 (jj B i u) (List.mem_range.2 (by omega)) (jj B i v) (List.mem_range.2 (by omega))
      #(K A B i u) (List.mem_range.2 (by omega)) #(K A B i v) (List.mem_range.2 (by omega))
      (by omega)
    rcases this with this | ⟨h0, h1, h2, h3, h4⟩
    · left
      rw [h]
      norm_num at hk ⊢
      linarith
    · right
      rw [ite_eq_left h1, ite_eq_left h2] at hp
      refine ⟨?_, h, hp, ?_⟩
      · rw [h]
        norm_num at hk ⊢
        linarith
      · intro w hw
        rw [hu, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
  · left
    rw [h]
    have := S.kappa_pos i
    norm_num
    exact this

theorem Sys.case3 (S : Sys A B 3) (hn : #(vset B) = 6) (hN : Fintype.card ι = 5) :
    #(vset B) + ∑ i, (3 - #(A i)) ≤ M 3 := by
  have hM : M 3 = 10 := by decide +kernel
  by_contra hc
  have h5 : 5 ≤ ∑ i, (3 - #(A i)) := by omega
  have h5' : (5 : ℚ) ≤ ∑ i, ((3 - #(A i) : ℕ) : ℚ) := by exact_mod_cast h5
  have hloc := S.local3 hn hN
  have hnn : ∀ i ∈ (univ : Finset ι), 0 ≤ 5 * kappa A B i - ((3 - #(A i) : ℕ) : ℚ) := by
    intro i _
    rcases hloc i with h | h
    · linarith
    · linarith [h.1]
  have hs : ∑ i, (5 * kappa A B i - ((3 - #(A i) : ℕ) : ℚ)) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have := S.sum_kappa
    linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hs (Finset.sum_nonneg hnn))
  have hall : ∀ i, #(A i) = 2 ∧ pp A B i = 2 ∧ ∀ u ∈ A i, #(K A B i u) = 1 := by
    intro i
    rcases hloc i with h | h
    · have := hz i (mem_univ i); linarith
    · exact h.2
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i⟩ := this
  obtain ⟨h1, h2, h3⟩ := hall i
  have hV := S.card_V i
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (by omega : 0 < #(A i))
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [h3 u hu]; norm_num : 0 < #(K A B i u))
  obtain ⟨-, -, l, hl⟩ := mem_K.1 hv
  have := S.pp_le_K (by omega) hu hv hl
  have := (hall l).2.1
  have := h3 u hu
  omega

/-! ### The case `a = 4`, `n = 9`, `N = 8` -/

lemma num4_2 : ∀ j ∈ List.range 3, ∀ j' ∈ List.range 3, ∀ k ∈ List.range 5, ∀ k' ∈ List.range 5,
    5 ≤ k + k' → 85 < 70 * (1 + (phi j 4 k + phi j' 4 k')) := by
  decide +kernel

/-- The number of indices with `j ≠ 0`. -/
def np (j j' j'' : ℕ) : ℕ :=
  (if j ≠ 0 then 1 else 0) + ((if j' ≠ 0 then 1 else 0) + if j'' ≠ 0 then 1 else 0)

lemma num4_3 : ∀ j ∈ List.range 3, ∀ j' ∈ List.range 3, ∀ j'' ∈ List.range 3,
    ∀ k ∈ List.range 5, ∀ k' ∈ List.range 5, ∀ k'' ∈ List.range 5, 4 ≤ k + (k' + k'') →
    let s := 42 * (1 + (phi j 5 k + (phi j' 5 k' + phi j'' 5 k'')))
    56 < s ∨ (np j j' j'' = 2 ∧ 52 + 4 / 3 ≤ s) ∨ (np j j' j'' = 3 ∧ 52 ≤ s) := by
  decide +kernel

/-- The excess `420 κ i - 52 - 29 (w i - 1)`. -/
lemma Sys.local4 (S : Sys A B 4) (hn : #(vset B) = 9) (hN : Fintype.card ι = 8) (i : ι) :
    4 < 420 * kappa A B i - 52 - 29 * (((4 - #(A i) : ℕ) : ℚ) - 1) ∨
    (#(A i) = 3 ∧ pp A B i = 2 ∧
      4 / 3 ≤ 420 * kappa A B i - 52 - 29 * (((4 - #(A i) : ℕ) : ℚ) - 1)) ∨
    (#(A i) = 3 ∧ pp A B i = 3 ∧
      0 ≤ 420 * kappa A B i - 52 - 29 * (((4 - #(A i) : ℕ) : ℚ) - 1)) := by
  have hV := S.card_V i
  have hle := S.le i
  have hpos := S.A_pos (by omega) i
  have hsum := S.sum_K i
  have hII := S.card_II_le i
  have hk := kappa_mul (A := A) (B := B) i
  obtain h | h | h | h : #(A i) = 1 ∨ #(A i) = 2 ∨ #(A i) = 3 ∨ #(A i) = 4 := by omega
  · omega
  · left
    obtain ⟨u, v, huv, hu⟩ := Finset.card_eq_two.1 h
    have hKu := S.card_K_le (i := i) (u := u) (by simp [hu])
    have hKv := S.card_K_le (i := i) (u := v) (by simp [hu])
    have hj := S.jj_le i u
    have hj' := S.jj_le i v
    rw [hu, Finset.sum_pair huv] at hsum
    rw [h, hu, Finset.sum_pair huv] at hk
    have e2 : ((2 + 2).choose 2 : ℕ) = 6 := by decide
    rw [e2] at hk
    have := num4_2 (jj B i u) (List.mem_range.2 (by omega)) (jj B i v) (List.mem_range.2 (by omega))
      #(K A B i u) (List.mem_range.2 (by omega)) #(K A B i v) (List.mem_range.2 (by omega))
      (by omega)
    rw [h]
    norm_num at hk ⊢
    linarith
  · obtain ⟨u, v, w, huv, huw, hvw, hu⟩ := Finset.card_eq_three.1 h
    have hKu := S.card_K_le (i := i) (u := u) (by simp [hu])
    have hKv := S.card_K_le (i := i) (u := v) (by simp [hu])
    have hKw := S.card_K_le (i := i) (u := w) (by simp [hu])
    have hj := S.jj_le i u
    have hj' := S.jj_le i v
    have hj'' := S.jj_le i w
    have hnot : u ∉ ({v, w} : Finset α) := by simp [huv, huw]
    have hp := pp_eq_sum (A := A) (B := B) i
    rw [hu, Finset.sum_insert hnot, Finset.sum_pair hvw] at hp hsum
    rw [h, hu, Finset.sum_insert hnot, Finset.sum_pair hvw] at hk
    have e2 : ((3 + 2).choose 2 : ℕ) = 10 := by decide
    rw [e2] at hk
    have := num4_3 (jj B i u) (List.mem_range.2 (by omega)) (jj B i v) (List.mem_range.2 (by omega))
      (jj B i w) (List.mem_range.2 (by omega))
      #(K A B i u) (List.mem_range.2 (by omega)) #(K A B i v) (List.mem_range.2 (by omega))
      #(K A B i w) (List.mem_range.2 (by omega)) (by omega)
    dsimp only at this
    unfold np at this
    rw [← hp] at this
    norm_num at hk
    rw [h]
    rcases this with this | ⟨h1, this⟩ | ⟨h1, this⟩
    · left; norm_num; linarith
    · right; left; refine ⟨rfl, h1, ?_⟩; norm_num; linarith
    · right; right; refine ⟨rfl, h1, ?_⟩; norm_num; linarith
  · left
    have h1 := S.kappa_ge_one i
    have e2 : ((4 + 2).choose 2 : ℕ) = 15 := by decide
    rw [h, e2] at h1
    rw [h]
    norm_num at h1 ⊢
    linarith

theorem Sys.case4 (S : Sys A B 4) (hn : #(vset B) = 9) (hN : Fintype.card ι = 8) :
    #(vset B) + ∑ i, (4 - #(A i)) ≤ M 4 := by
  classical
  have hM : M 4 = 16 := by decide +kernel
  by_contra hc
  have h5 : 8 ≤ ∑ i, (4 - #(A i)) := by omega
  have h5' : (8 : ℚ) ≤ ∑ i, ((4 - #(A i) : ℕ) : ℚ) := by exact_mod_cast h5
  have hloc := S.local4 hn hN
  set g : ι → ℚ := fun i => 420 * kappa A B i - 52 - 29 * (((4 - #(A i) : ℕ) : ℚ) - 1) with hg
  have hnn : ∀ i ∈ (univ : Finset ι), 0 ≤ g i := by
    intro i _
    rcases hloc i with h | ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact le_trans (by norm_num) h.le
    · exact le_trans (by norm_num) h
    · exact h
  have hs : ∑ i, g i ≤ 4 := by
    simp only [hg]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ, hN]
    have := S.sum_kappa
    norm_num
    linarith
  have hall : ∀ i, #(A i) = 3 ∧ ((pp A B i = 2 ∧ 4 / 3 ≤ g i) ∨ pp A B i = 3) := by
    intro i
    rcases hloc i with h | ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩
    · have := Finset.single_le_sum hnn (mem_univ i)
      exact absurd (this.trans hs) (not_le.2 h)
    · exact ⟨h1, Or.inl ⟨h2, h⟩⟩
    · exact ⟨h1, Or.inr h2⟩
  -- at most three `i` have `pp i = 2`
  have hF : #(univ.filter fun i => pp A B i = 2) ≤ 3 := by
    have h1 : ∑ i ∈ univ.filter (fun i => pp A B i = 2), (4 / 3 : ℚ) ≤ 4 := by
      refine le_trans (Finset.sum_le_sum fun i hi => ?_)
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i hi _ => hnn i hi).trans hs)
      have hi := (Finset.mem_filter.1 hi).2
      rcases (hall i).2 with h | h
      · exact h.2
      · omega
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have : (#(univ.filter fun i => pp A B i = 2) : ℚ) ≤ 3 := by linarith
    exact_mod_cast this
  -- some `i` has `pp i = 3`
  obtain ⟨i, hi⟩ : ∃ i, pp A B i = 3 := by
    by_contra hno
    push Not at hno
    have : (univ.filter fun i => pp A B i = 2) = univ := by
      refine Finset.filter_true_of_mem fun i _ => ?_
      rcases (hall i).2 with h | h
      · exact h.1
      · exact absurd h (hno i)
    rw [this, Finset.card_univ, hN] at hF
    omega
  have hV := S.card_V i
  have hAi := (hall i).1
  have hex : Fintype.card ι = 1 + pp A B i + #(II A B i) := by omega
  -- the possible values of `k i u`
  have hkv : ∀ u ∈ A i, #(K A B i u) = 0 ∨ (2 ≤ #(K A B i u) ∧ #(K A B i u) ≤ 3) := by
    intro u hu
    rcases Nat.eq_zero_or_pos #(K A B i u) with h | h
    · exact Or.inl h
    · right
      obtain ⟨v, hv⟩ := Finset.card_pos.1 h
      obtain ⟨-, -, l, hl⟩ := mem_K.1 hv
      have h1 := S.pp_le_K hex hu hv hl
      have h2 := S.card_K_le_A hu hv hl
      have h3 := hall l
      omega
  have hk2 : ∀ u ∈ A i, #(K A B i u) ≤ 2 := by
    have hsum := S.sum_K_eq hex
    obtain ⟨u, v, w, huv, huw, hvw, hu⟩ := Finset.card_eq_three.1 hAi
    have hnot : u ∉ ({v, w} : Finset α) := by simp [huv, huw]
    have k1 := hkv u (by simp [hu])
    have k2 := hkv v (by simp [hu])
    have k3 := hkv w (by simp [hu])
    rw [hu, Finset.sum_insert hnot, Finset.sum_pair hvw] at hsum
    intro x hx
    rw [hu, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  -- the four elements of `II i` give four different `l` with `pp l = 2`
  have : Nonempty ι := ⟨i⟩
  have hc : ∀ v ∈ II A B i, ∃ l, ∃ u ∈ A i, B l = {u, v} := fun v hv => S.exists_nbr hv
  choose! c hc using hc
  have hle : #(II A B i) ≤ #(univ.filter fun i => pp A B i = 2) := by
    refine Finset.card_le_card_of_injOn c (fun v hv => ?_) ?_
    · obtain ⟨u, hu, hl⟩ := hc v hv
      obtain ⟨-, hvA, hvB⟩ := mem_II.1 hv
      have h1 := S.pp_le_K hex hu (mem_K.2 ⟨hvA, hvB, _, hl⟩) hl
      have h2 := hk2 u hu
      have h3 := hall (c v)
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _, ?_⟩)
      omega
    · intro v hv v' hv' he
      obtain ⟨u, hu, hl⟩ := hc v hv
      obtain ⟨u', hu', hl'⟩ := hc v' hv'
      rw [he, hl'] at hl
      exact (pair_sep hl hu' hu (mem_II.1 hv').2.1 (mem_II.1 hv).2.1).2.symm
  omega

/-- The inequality for all systems with at least two pairs. -/
theorem Sys.main (S : Sys A B a) (ha : 2 ≤ a) (hN : 2 ≤ Fintype.card ι) :
    #(vset B) + ∑ i, (a - #(A i)) ≤ M a := by
  rcases Nat.lt_or_ge a 13 with h | h
  · rcases Nat.lt_or_ge a 7 with h7 | h7
    · rcases S.small ha (by omega) hN with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | h1 | h1
      · exact S.case3 h1 h2
      · exact S.case4 h1 h2
      · omega
      · have : dd a = 1 := by simp [dd, h7]
        omega
    · exact S.small_seven h7 (by omega) hN
  · exact S.large h hN

/-- The strict inequality for `a ≥ 7` if some `II i` is not empty. -/
theorem Sys.main_strict (S : Sys A B a) (ha : 7 ≤ a) (hN : 2 ≤ Fintype.card ι)
    (h : ∃ i, #(II A B i) ≠ 0) : #(vset B) + ∑ i, (a - #(A i)) < M a := by
  rcases Nat.lt_or_ge a 13 with h1 | h1
  · exact S.small_strict ha (by omega) hN h
  · exact S.large_strict h1 hN h

end Tuza
