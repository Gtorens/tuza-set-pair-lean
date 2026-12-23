module

public import TuzaSetPair.Two.Weighted

/-!
# Counting in a finite system

`Sys A B a`: `(A i, B i)` is an intersecting set-pair system with `|B i| = 2`, `|A i| ≤ a` and
`A i ⊆ V = ⋃ B i`. For a given `i` the set `V` is the disjoint union of `A i`, `B i` and `II A B i`,
`pp A B i` is the number of `u ∈ A i` that have a neighbour in `B i`, and `K A B i u` is the set of
the neighbours of `u` in `II A B i`.
-/

@[expose] public section

namespace Tuza

open Finset

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- An intersecting set-pair system with `|B i| = 2`, `|A i| ≤ a`, `A i ⊆ ⋃ B j`. -/
structure Sys (A B : ι → Finset α) (a : ℕ) : Prop where
  isp : IsISP A B
  two : ∀ i, #(B i) = 2
  le : ∀ i, #(A i) ≤ a
  sub : ∀ i, A i ⊆ vset B

/-- The elements of `V` outside of `A i ∪ B i`. -/
def II (A B : ι → Finset α) (i : ι) : Finset α := vset B \ (A i ∪ B i)

/-- The elements of `A i` that have a neighbour in `B i`. -/
noncomputable def PP (A B : ι → Finset α) (i : ι) : Finset α := (A i).filter fun u => jj B i u ≠ 0

/-- The number of `u ∈ A i` that have a neighbour in `B i`. -/
noncomputable def pp (A B : ι → Finset α) (i : ι) : ℕ := #(PP A B i)

lemma exists_pair {s : Finset α} (h : #s = 2) {u : α} (hu : u ∈ s) : ∃ w, w ≠ u ∧ s = {u, w} := by
  obtain ⟨p, q, hne, hpq⟩ := Finset.card_eq_two.1 h
  rw [hpq, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact ⟨q, hne.symm, hpq⟩
  · exact ⟨p, hne, by rw [hpq, Finset.pair_comm]⟩

lemma pair_sep {S : Finset α} {u x u' x' : α} (h : ({u, x} : Finset α) = {u', x'})
    (hu : u ∈ S) (hu' : u' ∈ S) (hx : x ∉ S) (hx' : x' ∉ S) : u = u' ∧ x = x' := by
  have h1 : u ∈ ({u', x'} : Finset α) := h ▸ (by simp)
  have h2 : x ∈ ({u', x'} : Finset α) := h ▸ (by simp)
  rw [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  constructor
  · rcases h1 with h1 | rfl
    · exact h1
    · exact absurd hu hx'
  · rcases h2 with rfl | h2
    · exact absurd hu' hx
    · exact h2

section
variable {A B : ι → Finset α}

lemma mem_II {i : ι} {v : α} : v ∈ II A B i ↔ v ∈ vset B ∧ v ∉ A i ∧ v ∉ B i := by
  simp [II, not_or]

omit [Fintype ι] in
lemma jj_ne_zero {i : ι} {u : α} : jj B i u ≠ 0 ↔ ∃ x ∈ B i, Adj B u x := by
  classical
  unfold jj
  rw [← Nat.pos_iff_ne_zero, Finset.card_pos]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, Finset.mem_filter.2 ⟨hx, h⟩⟩

omit [Fintype ι] in
lemma mem_PP {i : ι} {u : α} : u ∈ PP A B i ↔ u ∈ A i ∧ ∃ x ∈ B i, Adj B u x := by
  unfold PP
  rw [Finset.mem_filter, jj_ne_zero]

omit [Fintype ι] in
lemma pp_le (i : ι) : pp A B i ≤ #(A i) := Finset.card_le_card (Finset.filter_subset _ _)

variable {a : ℕ}

lemma Sys.jj_le (S : Sys A B a) (i : ι) (u : α) : jj B i u ≤ 2 := by
  classical
  rw [← S.two i]; exact Finset.card_le_card (Finset.filter_subset _ _)

/-- `|V| = m i + |II i|`. -/
lemma Sys.card_V (S : Sys A B a) (i : ι) : #(vset B) = #(A i) + 2 + #(II A B i) := by
  have h1 : A i ∪ B i ⊆ vset B := Finset.union_subset (S.sub i) (subset_vset B i)
  have h2 := Finset.card_sdiff_add_card_eq_card h1
  rw [Finset.card_union_of_disjoint (S.isp.disj i), S.two i] at h2
  unfold II; omega

lemma card_vset_le (hB : ∀ i, #(B i) = 2) : #(vset B) ≤ 2 * Fintype.card ι := by
  refine Finset.card_biUnion_le.trans ?_
  rw [Finset.sum_congr rfl fun i _ => hB i, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm]

/-- An element of `II i` has a neighbour in `A i`. -/
lemma Sys.exists_nbr (S : Sys A B a) {i : ι} {v : α} (hv : v ∈ II A B i) :
    ∃ l, ∃ u ∈ A i, B l = {u, v} := by
  obtain ⟨hvV, hvA, hvB⟩ := mem_II.1 hv
  obtain ⟨l, hl⟩ := mem_vset.1 hvV
  have hli : l ≠ i := by rintro rfl; exact hvB hl
  obtain ⟨t, ht, htA⟩ := S.isp.meet hli
  obtain ⟨w, -, hw⟩ := exists_pair (S.two l) hl
  rw [hw, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact absurd htA hvA
  · exact ⟨l, t, htA, by rw [hw, Finset.pair_comm]⟩

/-- Fact (b): `∑ k i u ≥ |II i|`. -/
lemma Sys.sum_K (S : Sys A B a) (i : ι) : #(II A B i) ≤ ∑ u ∈ A i, #(K A B i u) := by
  refine le_trans (Finset.card_le_card fun v hv => ?_) Finset.card_biUnion_le
  obtain ⟨l, u, hu, hl⟩ := S.exists_nbr hv
  obtain ⟨-, hvA, hvB⟩ := mem_II.1 hv
  exact Finset.mem_biUnion.2 ⟨u, hu, mem_K.2 ⟨hvA, hvB, l, hl⟩⟩

lemma K_subset_II (i : ι) (u : α) : K A B i u ⊆ II A B i := by
  intro v hv
  obtain ⟨h1, h2, l, hl⟩ := mem_K.1 hv
  exact mem_II.2 ⟨mem_vset.2 ⟨l, by simp [hl]⟩, h1, h2⟩

/-- The pairs that are counted in fact (d). -/
lemma Sys.count (S : Sys A B a) (i : ι) : ∃ c1 c2 : α → ι,
    (∀ u ∈ PP A B i, ∃ x ∈ B i, B (c1 u) = {u, x}) ∧
    (∀ v ∈ II A B i, ∃ u ∈ A i, B (c2 v) = {u, v}) ∧
    ∃ X : Finset ι, #X = 1 + pp A B i + #(II A B i) ∧
      ∀ l ∈ X, l = i ∨ (∃ u ∈ PP A B i, l = c1 u) ∨ ∃ v ∈ II A B i, l = c2 v := by
  classical
  have : Nonempty ι := ⟨i⟩
  have h1 : ∀ u ∈ PP A B i, ∃ l, ∃ x ∈ B i, B l = {u, x} := by
    intro u hu
    obtain ⟨-, x, hx, l, hl⟩ := mem_PP.1 hu
    exact ⟨l, x, hx, hl⟩
  have h2 : ∀ v ∈ II A B i, ∃ l, ∃ u ∈ A i, B l = {u, v} := fun v hv => S.exists_nbr hv
  choose! c1 hc1 using h1
  choose! c2 hc2 using h2
  refine ⟨c1, c2, hc1, hc2, insert i ((PP A B i).image c1 ∪ (II A B i).image c2), ?_, ?_⟩
  · have hBA : ∀ x ∈ B i, x ∉ A i := fun x hx => S.isp.notMem_A hx
    have i1 : Set.InjOn c1 (PP A B i) := by
      intro u hu u' hu' he
      obtain ⟨x, hx, hl⟩ := hc1 u hu
      obtain ⟨x', hx', hl'⟩ := hc1 u' hu'
      rw [he, hl'] at hl
      exact (pair_sep hl (mem_PP.1 hu').1 (mem_PP.1 hu).1 (hBA _ hx') (hBA _ hx)).1.symm
    have i2 : Set.InjOn c2 (II A B i) := by
      intro v hv v' hv' he
      obtain ⟨x, hx, hl⟩ := hc2 v hv
      obtain ⟨x', hx', hl'⟩ := hc2 v' hv'
      rw [he, hl'] at hl
      exact (pair_sep hl hx' hx (mem_II.1 hv').2.1 (mem_II.1 hv).2.1).2.symm
    have d : Disjoint ((PP A B i).image c1) ((II A B i).image c2) := by
      refine Finset.disjoint_left.2 fun l h1 h2 => ?_
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨v, hv, he⟩ := Finset.mem_image.1 h2
      obtain ⟨x, hx, hl⟩ := hc1 u hu
      obtain ⟨x', hx', hl'⟩ := hc2 v hv
      rw [he, hl] at hl'
      have := (pair_sep hl' (mem_PP.1 hu).1 hx' (hBA _ hx) (mem_II.1 hv).2.1).2
      exact (mem_II.1 hv).2.2 (this ▸ hx)
    have n : i ∉ (PP A B i).image c1 ∪ (II A B i).image c2 := by
      intro hi
      rcases Finset.mem_union.1 hi with hi | hi
      · obtain ⟨u, hu, he⟩ := Finset.mem_image.1 hi
        obtain ⟨x, hx, hl⟩ := hc1 u hu
        rw [he] at hl
        exact hBA u (by rw [hl]; simp) (mem_PP.1 hu).1
      · obtain ⟨v, hv, he⟩ := Finset.mem_image.1 hi
        obtain ⟨x, hx, hl⟩ := hc2 v hv
        rw [he] at hl
        exact hBA x (by rw [hl]; simp) hx
    rw [Finset.card_insert_of_notMem n, Finset.card_union_of_disjoint d,
      Finset.card_image_of_injOn i1, Finset.card_image_of_injOn i2]
    unfold pp; ring
  · intro l hl
    rcases Finset.mem_insert.1 hl with hl | hl
    · exact Or.inl hl
    · rcases Finset.mem_union.1 hl with hl | hl
      · obtain ⟨u, hu, he⟩ := Finset.mem_image.1 hl
        exact Or.inr (Or.inl ⟨u, hu, he.symm⟩)
      · obtain ⟨u, hu, he⟩ := Finset.mem_image.1 hl
        exact Or.inr (Or.inr ⟨u, hu, he.symm⟩)

/-- Fact (d): `N ≥ 1 + p i + |II i|`. -/
lemma Sys.card_ge (S : Sys A B a) (i : ι) : 1 + pp A B i + #(II A B i) ≤ Fintype.card ι := by
  obtain ⟨c1, c2, -, -, X, hX, -⟩ := S.count i
  exact hX ▸ Finset.card_le_univ X

/-- Fact (e), in the form that is used in the exceptional cases. -/
lemma Sys.card_K_le_A (S : Sys A B a) {i l : ι} {u v : α} (hu : u ∈ A i) (hv : v ∈ K A B i u)
    (hl : B l = {u, v}) : #(K A B i u) ≤ #(A l) := by
  obtain ⟨hvA, hvB, -⟩ := mem_K.1 hv
  have huB := S.isp.notMem_B hu
  have hli : l ≠ i := by rintro rfl; exact hvB (by rw [hl]; simp)
  have huAl : u ∉ A l := S.isp.notMem_A (by rw [hl]; simp)
  obtain ⟨t, ht, htA⟩ := S.isp.meet hli.symm
  have htK : t ∉ (K A B i u).erase v := fun h => (mem_K.1 (Finset.mem_erase.1 h).2).2.1 ht
  have h1 : insert t ((K A B i u).erase v) ⊆ A l := by
    refine Finset.insert_subset htA fun w hw => ?_
    obtain ⟨hwv, hw⟩ := Finset.mem_erase.1 hw
    obtain ⟨-, -, l', hl'⟩ := mem_K.1 hw
    have hne : l' ≠ l := by
      rintro rfl
      have : w ∈ ({u, v} : Finset α) := by rw [← hl, hl']; simp
      rw [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact (mem_K.1 hw).1 hu
      · exact hwv rfl
    obtain ⟨r, hr, hrA⟩ := S.isp.meet hne
    rw [hl', Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact absurd hrA huAl
    · exact hrA
  have h2 := Finset.card_le_card h1
  rw [Finset.card_insert_of_notMem htK, Finset.card_erase_of_mem hv] at h2
  omega

/-- Fact (e): `k i u ≤ a`. -/
lemma Sys.card_K_le (S : Sys A B a) {i : ι} {u : α} (hu : u ∈ A i) : #(K A B i u) ≤ a := by
  rcases (K A B i u).eq_empty_or_nonempty with h | ⟨v, hv⟩
  · rw [h]; simp
  · obtain ⟨-, -, l, hl⟩ := mem_K.1 hv
    exact (S.card_K_le_A hu hv hl).trans (S.le l)

/-- If there are at least two pairs, then `A i` is not empty. -/
lemma Sys.A_pos (S : Sys A B a) (hN : 2 ≤ Fintype.card ι) (i : ι) : 1 ≤ #(A i) := by
  classical
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 hN
  obtain ⟨l, hl⟩ := exists_ne i
  obtain ⟨t, -, ht⟩ := S.isp.meet hl
  exact Finset.card_pos.2 ⟨t, ht⟩

end

/-! ### The numbers `φ` -/

/-- The simplest lower bound for `φ`. -/
lemma phi_ge {j m k : ℕ} (hj : j ≤ 2) (hm : 3 ≤ m) :
    (k : ℚ) / ((m - 2) * (m + k)) ≤ phi j m k := by
  have hm' : (3 : ℚ) ≤ m := by exact_mod_cast hm
  have a3 : (0 : ℚ) < m - 2 := by linarith
  have a2 : (0 : ℚ) ≤ m * (m - 1) := mul_nonneg (by linarith) (by linarith)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · unfold phi theta
    have : (0 : ℚ) ≤ m * (m - 1) / (m * (m - 1) * (m - 2)) :=
      div_nonneg a2 (mul_nonneg a2 a3.le)
    split_ifs
    · simp only [Nat.cast_zero, zero_div, zero_mul, zero_add, add_zero]; linarith
    · simp
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have b1 : (0 : ℚ) < m + k := by linarith
  have b2 : (0 : ℚ) < m + k - 1 := by linarith
  have b3 : (0 : ℚ) < m + k - 2 := by linarith
  have hx : (m * (m - 1) : ℚ) ≤ (m + k - 1) * (m + k - 2) := by nlinarith
  have hD : (0 : ℚ) < (m - 2) * (m + k) * (m + k - 1) * (m + k - 2) := by positivity
  have e0 : (k : ℚ) / ((m - 2) * (m + k)) =
      (k * ((m + k - 1) * (m + k - 2))) / ((m - 2) * (m + k) * (m + k - 1) * (m + k - 2)) := by
    field_simp
  rw [e0, div_le_iff₀ hD]
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hjc with rfl | rfl | rfl
  · have e1 : phi 0 m k * ((m - 2) * (m + k) * (m + k - 1) * (m + k - 2)) =
        k * (2 * ((m + k - 1) * (m + k - 2)) - 2 * (m * (m - 1))) + 2 * (m * (m - 1)) * (m - 2) := by
      unfold phi theta
      rw [ite_eq_left rfl]
      field_simp
      push_cast
      ring
    rw [e1]
    have key : (0 : ℚ) ≤ k * (k - 1) * (2 * m + k - 2) + m * (m - 1) * (2 * m - 4 - k) := by
      have h1 : (0 : ℚ) ≤ k * (k - 1) := mul_nonneg (by linarith) (by linarith)
      have h1' : (0 : ℚ) ≤ k * (k - 1) * (2 * m + k - 2) := mul_nonneg h1 (by linarith)
      rcases Nat.lt_or_ge k (2 * m - 3) with h3 | h3
      · have h4 : (k : ℚ) + 4 ≤ 2 * m := by
          have : k + 4 ≤ 2 * m := by omega
          exact_mod_cast this
        have h2 : (0 : ℚ) ≤ m * (m - 1) * (2 * m - 4 - k) := mul_nonneg a2 (by linarith)
        linarith
      · have h4 : (2 * m : ℚ) ≤ k + 3 := by
          have : 2 * m ≤ k + 3 := by omega
          exact_mod_cast this
        have h6 : ((2 * m - 3) * (2 * m - 4) : ℚ) ≤ k * (k - 1) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        have h5 : (m * (m - 1) : ℚ) ≤ k * (k - 1) := by nlinarith
        have h7 : (m * (m - 1) * (k + 4 - 2 * m) : ℚ) ≤ k * (k - 1) * (k + 4 - 2 * m) :=
          mul_le_mul_of_nonneg_right h5 (by linarith)
        have h8 : (k * (k - 1) * (k + 4 - 2 * m) : ℚ) ≤ k * (k - 1) * (2 * m + k - 2) :=
          mul_le_mul_of_nonneg_left (by linarith) h1
        linarith
    linarith
  · have e1 : phi 1 m k * ((m - 2) * (m + k) * (m + k - 1) * (m + k - 2)) =
        k * (2 * ((m + k - 1) * (m + k - 2)) - m * (m - 1)) := by
      unfold phi theta
      rw [ite_eq_right one_ne_zero]
      field_simp
      push_cast
      ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · have e1 : phi 2 m k * ((m - 2) * (m + k) * (m + k - 1) * (m + k - 2)) =
        k * (2 * ((m + k - 1) * (m + k - 2))) := by
      unfold phi theta
      rw [ite_eq_right two_ne_zero]
      field_simp
      push_cast
      ring
    rw [e1]
    have := mul_pos b2 b3
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

lemma phi_nonneg {j m k : ℕ} (hj : j ≤ 2) (hm : 3 ≤ m) : 0 ≤ phi j m k := by
  refine le_trans (div_nonneg (Nat.cast_nonneg _) ?_) (phi_ge (k := k) hj hm)
  have hm' : (3 : ℚ) ≤ m := by exact_mod_cast hm
  have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg _
  exact mul_nonneg (by linarith) (by linarith)

section
variable {A B : ι → Finset α} {a : ℕ}

lemma choose_pos' (m : ℕ) : (0 : ℚ) < ((m + 2).choose 2 : ℕ) := by
  exact_mod_cast Nat.choose_pos (by omega)

lemma kappa_mul (i : ι) : kappa A B i * ((#(A i) + 2).choose 2 : ℕ) =
    1 + ∑ u ∈ A i, phi (jj B i u) (#(A i) + 2) #(K A B i u) :=
  div_mul_cancel₀ _ (choose_pos' _).ne'

/-- A lower bound for `κ i` from linear lower bounds for `φ`. -/
lemma Sys.kappa_ge (S : Sys A B a) (i : ι) {σ t0 t1 : ℚ} (hσ : 0 ≤ σ)
    (h0 : ∀ k ≤ a, σ * k + t0 ≤ phi 0 (#(A i) + 2) k)
    (h1 : ∀ k ≤ a, σ * k + t1 ≤ phi 1 (#(A i) + 2) k)
    (h2 : ∀ k ≤ a, σ * k + t1 ≤ phi 2 (#(A i) + 2) k) :
    1 + σ * #(II A B i) + pp A B i * t1 + (#(A i) - pp A B i) * t0 ≤
      kappa A B i * ((#(A i) + 2).choose 2 : ℕ) := by
  rw [kappa_mul]
  have e1 : ∑ u ∈ A i, (σ * #(K A B i u) + if jj B i u ≠ 0 then t1 else t0) ≤
      ∑ u ∈ A i, phi (jj B i u) (#(A i) + 2) #(K A B i u) := by
    refine Finset.sum_le_sum fun u hu => ?_
    have hk := S.card_K_le hu
    have hj := S.jj_le i u
    obtain hj | hj | hj : jj B i u = 0 ∨ jj B i u = 1 ∨ jj B i u = 2 := by omega
    · rw [hj]; simpa using h0 _ hk
    · rw [hj]; simpa using h1 _ hk
    · rw [hj]; simpa using h2 _ hk
  have e2 : ∑ u ∈ A i, (if jj B i u ≠ 0 then t1 else t0) =
      pp A B i * t1 + (#(A i) - pp A B i) * t0 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have := Finset.card_filter_add_card_filter_not (s := A i) (fun u => jj B i u ≠ 0)
    have h3 : (#((A i).filter fun u => ¬ jj B i u ≠ 0) : ℚ) = #(A i) - pp A B i := by
      rw [eq_sub_iff_add_eq, add_comm]; unfold pp PP; exact_mod_cast this
    rw [h3]; rfl
  have e3 : (#(II A B i) : ℚ) ≤ ∑ u ∈ A i, (#(K A B i u) : ℚ) := by exact_mod_cast S.sum_K i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, e2] at e1
  have e4 := mul_le_mul_of_nonneg_left e3 hσ
  linarith

/-- Bollobás's bound: `κ i ≥ 1/C(m i,2)`. -/
lemma Sys.kappa_ge_one (S : Sys A B a) (i : ι) : 1 ≤ kappa A B i * ((#(A i) + 2).choose 2 : ℕ) := by
  rw [kappa_mul]
  have : 0 ≤ ∑ u ∈ A i, phi (jj B i u) (#(A i) + 2) #(K A B i u) := by
    refine Finset.sum_nonneg fun u hu => phi_nonneg (S.jj_le i u) ?_
    have := Finset.card_pos.2 ⟨u, hu⟩; omega
  linarith

lemma Sys.kappa_pos (S : Sys A B a) (i : ι) : 0 < kappa A B i := by
  by_contra h
  have h1 := S.kappa_ge_one i
  have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (choose_pos' #(A i)).le
  linarith

lemma Sys.sum_kappa (S : Sys A B a) : ∑ i, kappa A B i ≤ 1 := weighted S.isp S.two

/-- `N ≤ C(a+2,2)`. -/
lemma Sys.card_le (S : Sys A B a) : Fintype.card ι ≤ (a + 2).choose 2 := by
  have h1 : ∀ i, 1 / (((a + 2).choose 2 : ℕ) : ℚ) ≤ kappa A B i := by
    intro i
    rw [div_le_iff₀ (choose_pos' a)]
    refine (S.kappa_ge_one i).trans (mul_le_mul_of_nonneg_left ?_ (S.kappa_pos i).le)
    exact_mod_cast Nat.choose_le_choose 2 (Nat.add_le_add_right (S.le i) 2)
  have h2 := (Finset.sum_le_sum fun i _ => h1 i).trans S.sum_kappa
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_le_one (choose_pos' a)] at h2
  exact_mod_cast h2

/-- The system `(T i, B i)`. -/
lemma sys_T (h : IsISP A B) (hB : ∀ i, #(B i) = 2) (hA : ∀ i, #(A i) ≤ a) : Sys (T A B) B a where
  isp := h.T
  two := hB
  le i := (Finset.card_le_card Finset.inter_subset_left).trans (hA i)
  sub i := T_subset A B i

/-- The ground set has at most `n + ∑ (a - |T i|)` elements. -/
lemma ground_card_le (hA : ∀ i, #(A i) ≤ a) :
    #(univ.biUnion fun i => A i ∪ B i) ≤ #(vset B) + ∑ i, (a - #(T A B i)) := by
  have h1 : (univ.biUnion fun i => A i ∪ B i) ⊆ vset B ∪ univ.biUnion fun i => A i \ vset B := by
    intro x hx
    obtain ⟨i, -, hx⟩ := Finset.mem_biUnion.1 hx
    by_cases hV : x ∈ vset B
    · exact Finset.mem_union_left _ hV
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, mem_univ _, ?_⟩)
      rcases Finset.mem_union.1 hx with hx | hx
      · exact Finset.mem_sdiff.2 ⟨hx, hV⟩
      · exact absurd (subset_vset B i hx) hV
  refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
  refine Nat.add_le_add_left (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)) _
  have h2 := Finset.card_sdiff_add_card_inter (A i) (vset B)
  have h3 := hA i
  unfold T
  omega

end

end Tuza
