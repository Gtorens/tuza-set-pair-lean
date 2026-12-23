module

public import TuzaSetPair.Two.Basic
public import TuzaSetPair.Two.CertData

/-!
# The arithmetic for `a ≥ 13`

`Local`: if `α = |II i| ≥ 1`, then `a + 2 - m i < (M a - n) κ i`. For `a ≥ 22` the bound
`φ_j(m,k) ≥ k/((m-2)(m+k)) ≥ k/((m-2)(2a+2))` is good enough; for `13 ≤ a ≤ 21` the slopes are taken
from `TuzaSetPair.Two.CertData` and checked by evaluation in the kernel.
-/

@[expose] public section

namespace Tuza

open Finset

/-- `w ≤ (M - n) κ` follows from linear lower bounds `ρ k ≤ φ_j(m,k)`; this is the numerical condition. -/
def Good (a m α : ℕ) : Prop := ∃ ρ : ℚ, 0 ≤ ρ ∧ (∀ j ≤ 2, ∀ k ≤ a, ρ * k ≤ phi j m k) ∧
  ((m.choose 2 : ℕ) : ℚ) * ((a + 2 - m : ℕ) : ℚ) < ((M a : ℚ) - m - α) * (1 + ρ * α)

/-- A concave quadratic function is above `c` on an interval if it is above `c` at the ends. -/
lemma concave_ends {b c ρ x X : ℚ} (hρ : 0 ≤ ρ) (h1 : 1 ≤ x) (hX : x ≤ X)
    (q1 : c < (b - 1) * (1 + ρ * 1)) (qX : c < (b - X) * (1 + ρ * X)) :
    c < (b - x) * (1 + ρ * x) := by
  rcases eq_or_lt_of_le (h1.trans hX) with h | h
  · obtain rfl : x = 1 := le_antisymm (h ▸ hX) h1
    exact q1
  · by_contra hc
    push Not at hc
    have e : (X - 1) * ((b - x) * (1 + ρ * x)) = (X - x) * ((b - 1) * (1 + ρ * 1)) +
      (x - 1) * ((b - X) * (1 + ρ * X)) + ρ * ((x - 1) * (X - x)) * (X - 1) := by ring
    have h2 : 0 ≤ ρ * ((x - 1) * (X - x)) * (X - 1) :=
      mul_nonneg (mul_nonneg hρ (mul_nonneg (by linarith) (by linarith))) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ X - 1)
    have h4 := mul_le_mul_of_nonneg_left q1.le (by linarith : 0 ≤ X - x)
    have h5 := mul_le_mul_of_nonneg_left qX.le (by linarith : 0 ≤ x - 1)
    rcases eq_or_lt_of_le hX with h6 | h6
    · subst h6; exact absurd qX (not_lt.2 hc)
    · have h7 := mul_lt_mul_of_pos_left q1 (by linarith : 0 < X - x)
      linarith

/-- The largest possible `α`. -/
def amax (a m : ℕ) : ℕ := min ((m - 2) * a) ((a + 2).choose 2 - 1)

/-- The condition at the ends of the interval. -/
def endsOK (a m : ℕ) (ρ : ℚ) : Bool :=
  decide (((m.choose 2 : ℕ) : ℚ) * ((a + 2 - m : ℕ) : ℚ) < ((M a : ℚ) - m - 1) * (1 + ρ * 1)) &&
  decide (((m.choose 2 : ℕ) : ℚ) * ((a + 2 - m : ℕ) : ℚ) <
    ((M a : ℚ) - m - amax a m) * (1 + ρ * amax a m))

lemma good_of_ends {a m α : ℕ} {ρ : ℚ} (hρ : 0 ≤ ρ) (h : ∀ j ≤ 2, ∀ k ≤ a, ρ * k ≤ phi j m k)
    (he : endsOK a m ρ = true) (h1 : 1 ≤ α) (h2 : α ≤ (m - 2) * a) (h3 : α + 1 ≤ (a + 2).choose 2) :
    Good a m α := by
  rw [endsOK, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at he
  refine ⟨ρ, hρ, h, concave_ends (X := amax a m) hρ (by exact_mod_cast h1) ?_ he.1 he.2⟩
  exact_mod_cast le_min h2 (by omega)

/-! ### `a ≥ 22` -/

lemma slope_simple {a m : ℕ} (hm : 3 ≤ m) (hma : m ≤ a + 2) :
    ∀ j ≤ 2, ∀ k ≤ a, (1 / (((m : ℚ) - 2) * (2 * a + 2))) * k ≤ phi j m k := by
  intro j hj k hk
  refine le_trans ?_ (phi_ge hj hm)
  have hm' : (3 : ℚ) ≤ m := by exact_mod_cast hm
  have hk' : (k : ℚ) ≤ a := by exact_mod_cast hk
  have hma' : (m : ℚ) ≤ a + 2 := by exact_mod_cast hma
  have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg _
  rw [one_div_mul_eq_div]
  refine div_le_div_of_nonneg_left hk0 (mul_pos (by linarith) (by linarith)) ?_
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

lemma good_huge {a m α : ℕ} (ha : 31 ≤ a) (hm : 3 ≤ m) (hma : m ≤ a + 2) (h1 : 1 ≤ α)
    (h3 : α + 1 ≤ (a + 2).choose 2) : Good a m α := by
  have hm' : (3 : ℚ) ≤ m := by exact_mod_cast hm
  have hma' : (m : ℚ) ≤ a + 2 := by exact_mod_cast hma
  have ha' : (31 : ℚ) ≤ a := by exact_mod_cast ha
  have h1' : (1 : ℚ) ≤ α := by exact_mod_cast h1
  have hD : (0 : ℚ) < ((m : ℚ) - 2) * (2 * a + 2) := mul_pos (by linarith) (by linarith)
  refine ⟨1 / (((m : ℚ) - 2) * (2 * a + 2)), (one_div_pos.2 hD).le, slope_simple hm hma, ?_⟩
  have hM : (2 * a ^ 3 + 9 * a ^ 2 + 27 * a + 27 : ℚ) ≤ 27 * M a := by
    exact_mod_cast M_lower (by omega : 2 ≤ a)
  have h3' : (α : ℚ) + 1 ≤ (a + 2) * (a + 1) / 2 := by
    have : ((α + 1 : ℕ) : ℚ) ≤ ((a + 2).choose 2 : ℕ) := by exact_mod_cast h3
    rw [choose_two_cast] at this
    push_cast at this
    linarith
  have hf : ((m.choose 2 : ℕ) : ℚ) * ((a + 2 - m : ℕ) : ℚ) ≤ M a - m := by
    have := f_le_M (a := a) (m := m) (by omega) hma
    unfold f at this
    have : ((m + m.choose 2 * (a + 2 - m) : ℕ) : ℚ) ≤ M a := by exact_mod_cast this
    push_cast at this ⊢
    linarith
  have hD2 : ((m : ℚ) - 2) * (2 * a + 2) ≤ a * (2 * a + 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have key : ((m : ℚ) - 2) * (2 * a + 2) < M a - m - α := by
    have : (0 : ℚ) ≤ (a - 31) * a ^ 2 := mul_nonneg (by linarith) (by positivity)
    have : (0 : ℚ) ≤ (a - 31) * a := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h4 : 1 < (M a - m - α) * (1 / (((m : ℚ) - 2) * (2 * a + 2))) := by
    rw [mul_one_div, lt_div_iff₀ hD]; linarith
  have h5 := mul_lt_mul_of_pos_right h4 (by linarith : (0 : ℚ) < α)
  have e : ((M a : ℚ) - m - α) * (1 + 1 / (((m : ℚ) - 2) * (2 * a + 2)) * α) =
    (M a - m - α) + (M a - m - α) * (1 / (((m : ℚ) - 2) * (2 * a + 2))) * α := by ring
  rw [e]
  linarith

lemma mid_ends : ∀ a ∈ List.range 31, 22 ≤ a → ∀ m ∈ List.range (a + 3), 3 ≤ m →
    endsOK a m (1 / (((m : ℚ) - 2) * (2 * a + 2))) = true := by
  decide +kernel

lemma good_mid {a m α : ℕ} (ha : 22 ≤ a) (hm : 3 ≤ m) (hma : m ≤ a + 2) (h1 : 1 ≤ α)
    (h2 : α ≤ (m - 2) * a) (h3 : α + 1 ≤ (a + 2).choose 2) : Good a m α := by
  rcases Nat.lt_or_ge a 31 with h | h
  · have hm' : (3 : ℚ) ≤ m := by exact_mod_cast hm
    have hD : (0 : ℚ) < ((m : ℚ) - 2) * (2 * a + 2) := mul_pos (by linarith) (by positivity)
    exact good_of_ends (one_div_pos.2 hD).le (slope_simple hm hma)
      (mid_ends a (List.mem_range.2 h) ha m (List.mem_range.2 (by omega)) hm) h1 h2 h3
  · exact good_huge h hm hma h1 h3

/-! ### `13 ≤ a ≤ 21` -/

/-- The table of slopes. -/
def medium : ℕ → List (ℕ × ℚ)
  | 13 => medium13 | 14 => medium14 | 15 => medium15 | 16 => medium16 | 17 => medium17
  | 18 => medium18 | 19 => medium19 | 20 => medium20 | 21 => medium21 | _ => []

/-- The slope `ρ` is a correct lower bound, and the condition holds at the ends. -/
def slopeOK (a m : ℕ) (ρ : ℚ) : Bool :=
  decide (0 ≤ ρ) && endsOK a m ρ &&
  (List.range (a + 1)).all fun k =>
    decide (ρ * k ≤ phi 0 m k) && decide (ρ * k ≤ phi 1 m k) && decide (ρ * k ≤ phi 2 m k)

/-- The check for all `m` with `3 ≤ m ≤ a + 2`. -/
def mediumOK (a : ℕ) : Bool :=
  (List.range (a + 3)).all fun m => decide (m < 3) ||
    match (medium a).lookup m with
    | none => false
    | some ρ => slopeOK a m ρ

lemma medium_check : ∀ a ∈ [13, 14, 15, 16, 17, 18, 19, 20, 21], mediumOK a = true := by
  decide +kernel

lemma good_medium {a m α : ℕ} (ha : 13 ≤ a) (ha' : a ≤ 21) (hm : 3 ≤ m) (hma : m ≤ a + 2)
    (h1 : 1 ≤ α) (h2 : α ≤ (m - 2) * a) (h3 : α + 1 ≤ (a + 2).choose 2) : Good a m α := by
  have h := medium_check a (by simp; omega)
  have h := List.all_eq_true.1 h m (List.mem_range.2 (by omega))
  rw [Bool.or_eq_true, decide_eq_true_iff] at h
  have h := h.resolve_left (by omega)
  split at h
  · exact absurd h (by simp)
  · rename_i ρ _
    rw [slopeOK, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff] at h
    obtain ⟨⟨hρ, he⟩, hs⟩ := h
    refine good_of_ends hρ (fun j hj k hk => ?_) he h1 h2 h3
    have := List.all_eq_true.1 hs k (List.mem_range.2 (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_iff] at this
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · exact this.1.1
    · exact this.1.2
    · exact this.2

lemma good {a m α : ℕ} (ha : 13 ≤ a) (hm : 3 ≤ m) (hma : m ≤ a + 2)
    (h1 : 1 ≤ α) (h2 : α ≤ (m - 2) * a) (h3 : α + 1 ≤ (a + 2).choose 2) : Good a m α := by
  rcases Nat.lt_or_ge a 22 with h | h
  · exact good_medium ha (by omega) hm hma h1 h2 h3
  · exact good_mid h hm hma h1 h2 h3

/-! ### The theorem for `a ≥ 13` -/

variable {ι α : Type*} [Fintype ι] [DecidableEq α] {A B : ι → Finset α} {a : ℕ}

/-- `|II i| ≤ (m i - 2) a`. -/
lemma Sys.card_II_le (S : Sys A B a) (i : ι) : #(II A B i) ≤ #(A i) * a := by
  refine (S.sum_K i).trans ((Finset.sum_le_sum fun u hu => S.card_K_le hu).trans ?_)
  rw [Finset.sum_const, smul_eq_mul]

lemma cast_f_le {a m : ℕ} (h2 : 2 ≤ m) (hma : m ≤ a + 2) :
    ((m.choose 2 : ℕ) : ℚ) * ((a + 2 - m : ℕ) : ℚ) ≤ M a - m := by
  have := f_le_M h2 hma
  unfold f at this
  have h : ((m + m.choose 2 * (a + 2 - m) : ℕ) : ℚ) ≤ M a := by exact_mod_cast this
  push_cast at h ⊢
  linarith

/-- If `II i = ∅`, then `a - |A i| ≤ (M a - n) κ i`. -/
lemma Sys.local_zero (S : Sys A B a) (i : ι) (h : #(II A B i) = 0) :
    ((a - #(A i) : ℕ) : ℚ) ≤ ((M a : ℚ) - #(vset B)) * kappa A B i := by
  have hV := S.card_V i
  have hle := S.le i
  rw [h, add_zero] at hV
  rw [hV]
  have h1 := cast_f_le (a := a) (m := #(A i) + 2) (by omega) (by omega)
  have e : a + 2 - (#(A i) + 2) = a - #(A i) := by omega
  rw [e] at h1
  have hC := choose_pos' #(A i)
  have h2 := S.kappa_ge_one i
  have h0 : (0 : ℚ) ≤ M a - ((#(A i) + 2 : ℕ) : ℚ) := le_trans (by positivity) h1
  have h3 := mul_le_mul_of_nonneg_left h2 h0
  rw [mul_one, ← mul_assoc] at h3
  refine le_of_mul_le_mul_right ?_ hC
  linarith

/-- If `|II i| ≥ 1` and `a ≥ 13`, then `n < M a` and `a - |A i| < (M a - n) κ i`. -/
lemma Sys.local_large (S : Sys A B a) (ha : 13 ≤ a) (hN : 2 ≤ Fintype.card ι) (i : ι)
    (h : 1 ≤ #(II A B i)) : (#(vset B) : ℚ) < M a ∧
      ((a - #(A i) : ℕ) : ℚ) < ((M a : ℚ) - #(vset B)) * kappa A B i := by
  have hV := S.card_V i
  have hle := S.le i
  have hpos := S.A_pos hN i
  obtain ⟨ρ, hρ, hs, hg⟩ := good (m := #(A i) + 2) ha (by omega) (by omega) h
    (by simpa using S.card_II_le i) (by have := S.card_ge i; have := S.card_le; omega)
  have hV' : (#(vset B) : ℚ) = ((#(A i) + 2 : ℕ) : ℚ) + #(II A B i) := by rw [hV]; push_cast; ring
  have e : a + 2 - (#(A i) + 2) = a - #(A i) := by omega
  rw [e] at hg
  have hpos1 : (0 : ℚ) < 1 + ρ * #(II A B i) := by positivity
  have hpos2 : (0 : ℚ) < (M a : ℚ) - ((#(A i) + 2 : ℕ) : ℚ) - #(II A B i) := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hpos1.le
    have h0 : (0 : ℚ) ≤ (((#(A i) + 2).choose 2 : ℕ) : ℚ) * ((a - #(A i) : ℕ) : ℚ) := by positivity
    linarith
  have hC := choose_pos' #(A i)
  have h2 := S.kappa_ge i (t0 := 0) (t1 := 0) hρ
    (fun k hk => by rw [add_zero]; exact hs 0 (by norm_num) k hk)
    (fun k hk => by rw [add_zero]; exact hs 1 (by norm_num) k hk)
    (fun k hk => by rw [add_zero]; exact hs 2 (by norm_num) k hk)
  rw [mul_zero, mul_zero, add_zero, add_zero] at h2
  constructor
  · linarith
  · have h3 := mul_le_mul_of_nonneg_left h2 hpos2.le
    refine lt_of_mul_lt_mul_right ?_ hC.le
    have e2 : (M a : ℚ) - #(vset B) = (M a : ℚ) - ((#(A i) + 2 : ℕ) : ℚ) - #(II A B i) := by
      rw [hV']; ring
    rw [e2]
    linarith

/-- From the local inequalities to the global one. -/
lemma Sys.of_local (S : Sys A B a) (hn : #(vset B) ≤ M a)
    (h : ∀ i, ((a - #(A i) : ℕ) : ℚ) ≤ ((M a : ℚ) - #(vset B)) * kappa A B i) :
    #(vset B) + ∑ i, (a - #(A i)) ≤ M a := by
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ univ) => h i
  rw [← Finset.mul_sum] at h1
  have hn' : (0 : ℚ) ≤ (M a : ℚ) - #(vset B) := sub_nonneg.2 (by exact_mod_cast hn)
  have h2 := h1.trans (mul_le_mul_of_nonneg_left S.sum_kappa hn')
  rw [mul_one, ← Nat.cast_sum] at h2
  have : ((#(vset B) + ∑ i, (a - #(A i)) : ℕ) : ℚ) ≤ M a := by push_cast at h2 ⊢; linarith
  exact_mod_cast this

lemma Sys.of_local_strict (S : Sys A B a) (hn : #(vset B) ≤ M a)
    (h : ∀ i, ((a - #(A i) : ℕ) : ℚ) ≤ ((M a : ℚ) - #(vset B)) * kappa A B i)
    (h' : ∃ i, ((a - #(A i) : ℕ) : ℚ) < ((M a : ℚ) - #(vset B)) * kappa A B i) :
    #(vset B) + ∑ i, (a - #(A i)) < M a := by
  obtain ⟨i, hi⟩ := h'
  have h1 := Finset.sum_lt_sum (fun i (_ : i ∈ univ) => h i) ⟨i, mem_univ _, hi⟩
  rw [← Finset.mul_sum] at h1
  have hn' : (0 : ℚ) ≤ (M a : ℚ) - #(vset B) := sub_nonneg.2 (by exact_mod_cast hn)
  have h2 := h1.trans_le (mul_le_mul_of_nonneg_left S.sum_kappa hn')
  rw [mul_one, ← Nat.cast_sum] at h2
  have : ((#(vset B) + ∑ i, (a - #(A i)) : ℕ) : ℚ) < M a := by push_cast at h2 ⊢; linarith
  exact_mod_cast this

lemma le_M_of_le {a n : ℕ} (h : n ≤ a + 2) : n ≤ M a := by
  refine h.trans ((le_of_eq ?_).trans (f_le_M (a := a) (m := a + 2) (by omega) le_rfl))
  simp [f]

lemma Sys.vset_le (S : Sys A B a) (ha : 13 ≤ a) (hN : 2 ≤ Fintype.card ι) : #(vset B) ≤ M a := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i⟩ := this
  rcases Nat.eq_zero_or_pos #(II A B i) with h | h
  · refine le_M_of_le ?_
    have := S.card_V i; have := S.le i; omega
  · exact_mod_cast (S.local_large ha hN i h).1.le

theorem Sys.large (S : Sys A B a) (ha : 13 ≤ a) (hN : 2 ≤ Fintype.card ι) :
    #(vset B) + ∑ i, (a - #(A i)) ≤ M a := by
  refine S.of_local (S.vset_le ha hN) fun i => ?_
  rcases Nat.eq_zero_or_pos #(II A B i) with h | h
  · exact S.local_zero i h
  · exact (S.local_large ha hN i h).2.le

theorem Sys.large_strict (S : Sys A B a) (ha : 13 ≤ a) (hN : 2 ≤ Fintype.card ι)
    (h : ∃ i, #(II A B i) ≠ 0) : #(vset B) + ∑ i, (a - #(A i)) < M a := by
  obtain ⟨i, hi⟩ := h
  refine S.of_local_strict (S.vset_le ha hN) (fun i => ?_)
    ⟨i, (S.local_large ha hN i (Nat.pos_of_ne_zero hi)).2⟩
  rcases Nat.eq_zero_or_pos #(II A B i) with h | h
  · exact S.local_zero i h
  · exact (S.local_large ha hN i h).2.le

end Tuza
