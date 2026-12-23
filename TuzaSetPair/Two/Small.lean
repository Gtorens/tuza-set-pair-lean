module

public import TuzaSetPair.Two.Large

/-!
# The arithmetic for `2 ≤ a ≤ 12`

An entry `⟨n, r1, r2, λ, μ, sig⟩` of `TuzaSetPair.Two.CertData` covers the systems with `|V| = n` and
`r1 ≤ N ≤ r2` pairs. If `a + 2 - m i ≤ λ κ i - μ` for all `i`, then
`∑ (a + 2 - m i) ≤ λ - μ N ≤ λ - μ r1`. All checks are evaluated in the kernel (`decide +kernel`).
Two cases are left open here: `(a, n, N) = (3, 6, 5)` and `(4, 9, 8)`; see `TuzaSetPair.Two.Exceptions`.
-/

@[expose] public section

namespace Tuza

open Finset

/-- The minimum of `g 0, …, g n`. -/
def rmin (g : ℕ → ℚ) : ℕ → ℚ
  | 0 => g 0
  | n + 1 => min (rmin g n) (g (n + 1))

lemma rmin_le (g : ℕ → ℚ) : ∀ {n k : ℕ}, k ≤ n → rmin g n ≤ g k
  | 0, k, h => by obtain rfl : k = 0 := by omega
                  exact le_rfl
  | n + 1, k, h => by
    rcases Nat.lt_or_ge k (n + 1) with h' | h'
    · exact (min_le_left _ _).trans (rmin_le g (by omega))
    · obtain rfl : k = n + 1 := by omega
      exact min_le_right _ _

/-- `min (φ_0(m,k) - s k)` over `k ≤ a`. -/
def tau0 (a m : ℕ) (s : ℚ) : ℚ := rmin (fun k => phi 0 m k - s * k) a

/-- `min (φ_j(m,k) - s k)` over `k ≤ a` and `j = 1, 2`. -/
def tau1 (a m : ℕ) (s : ℚ) : ℚ := rmin (fun k => min (phi 1 m k) (phi 2 m k) - s * k) a

/-- The lower bound for `κ i` if `|V| = n`, `m i = m`, `pp i = p`. -/
def lower (a n m p : ℕ) (s : ℚ) : ℚ :=
  (1 + s * ((n - m : ℕ) : ℚ) + p * tau1 a m s + (((m - 2 : ℕ) : ℚ) - p) * tau0 a m s) /
    (m.choose 2 : ℕ)

variable {ι α : Type*} [Fintype ι] [DecidableEq α] {A B : ι → Finset α} {a : ℕ}

lemma Sys.lower_le (S : Sys A B a) (i : ι) {n m p : ℕ} {s : ℚ} (hs : 0 ≤ s) (hn : #(vset B) = n)
    (hm : #(A i) + 2 = m) (hp : pp A B i = p) : lower a n m p s ≤ kappa A B i := by
  subst hm
  have hV := S.card_V i
  have e : n - (#(A i) + 2) = #(II A B i) := by omega
  unfold lower
  rw [div_le_iff₀ (choose_pos' _), e, Nat.add_sub_cancel, ← hp]
  have key : ∀ k ≤ a, s * k + tau1 a (#(A i) + 2) s ≤
      min (phi 1 (#(A i) + 2) k) (phi 2 (#(A i) + 2) k) := fun k hk => by
    have := rmin_le (fun k => min (phi 1 (#(A i) + 2) k) (phi 2 (#(A i) + 2) k) - s * k) hk
    change tau1 a (#(A i) + 2) s ≤ _ at this
    linarith
  refine S.kappa_ge i hs (fun k hk => ?_) (fun k hk => (key k hk).trans (min_le_left _ _))
    (fun k hk => (key k hk).trans (min_le_right _ _))
  have := rmin_le (fun k => phi 0 (#(A i) + 2) k - s * k) hk
  change tau0 a (#(A i) + 2) s ≤ _ at this
  linarith

/-- The check of one entry; the bound is `λ - μ r1 < M a + d - n`. -/
def entryOK (a d : ℕ) (e : Entry) : Bool :=
  decide (0 ≤ e.la) && decide (0 ≤ e.mu) && decide (e.la - e.mu * e.r1 < (M a : ℚ) + d - e.n) &&
  (List.range (min (a + 2) e.n + 1)).all fun m =>
    decide (m < 3) || decide ((m - 2) * a < e.n - m) || decide (e.r2 < 1 + (e.n - m)) ||
    match e.sig.lookup m with
    | none => false
    | some s => decide (0 ≤ s) && (List.range (m - 1)).all fun p =>
        decide (e.r2 < 1 + p + (e.n - m)) ||
        decide (((a + 2 - m : ℕ) : ℚ) ≤ e.la * lower a e.n m p s - e.mu)

lemma Sys.of_entry (S : Sys A B a) (hN : 2 ≤ Fintype.card ι) {d : ℕ} {e : Entry}
    (hok : entryOK a d e = true) (hn : #(vset B) = e.n) (h1 : e.r1 ≤ Fintype.card ι)
    (h2 : Fintype.card ι ≤ e.r2) : #(vset B) + ∑ i, (a - #(A i)) < M a + d := by
  simp only [entryOK, Bool.and_eq_true, decide_eq_true_iff] at hok
  obtain ⟨⟨⟨hla, hmu⟩, hb⟩, hall⟩ := hok
  have key : ∀ i, ((a - #(A i) : ℕ) : ℚ) ≤ e.la * kappa A B i - e.mu := by
    intro i
    have hV := S.card_V i
    have hle := S.le i
    have hpos := S.A_pos hN i
    have hII := S.card_II_le i
    have hd := S.card_ge i
    have hp := pp_le (A := A) (B := B) i
    have h := List.all_eq_true.1 hall (#(A i) + 2) (List.mem_range.2 (by omega))
    have en : e.n - (#(A i) + 2) = #(II A B i) := by omega
    simp only [Bool.or_eq_true, decide_eq_true_iff, en, Nat.add_sub_cancel] at h
    have h := h.resolve_left (by omega)
    split at h
    · exact absurd h (by simp)
    · rename_i s _
      rw [Bool.and_eq_true, decide_eq_true_iff] at h
      have h' := List.all_eq_true.1 h.2 (pp A B i) (List.mem_range.2 (by omega))
      rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h'
      have h' := h'.resolve_left (by omega)
      have e2 : a + 2 - (#(A i) + 2) = a - #(A i) := by omega
      rw [e2] at h'
      have := mul_le_mul_of_nonneg_left (S.lower_le i h.1 hn rfl rfl) hla
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ univ) => key i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.cast_sum] at hsum
  have h3 := mul_le_mul_of_nonneg_left S.sum_kappa hla
  have h4 : (e.r1 : ℚ) * e.mu ≤ Fintype.card ι * e.mu :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hmu
  have : ((#(vset B) + ∑ i, (a - #(A i)) : ℕ) : ℚ) < ((M a + d : ℕ) : ℚ) := by
    push_cast at hsum ⊢
    rw [hn]
    linarith
  exact_mod_cast this

/-- The certificates. -/
def cert : ℕ → List Entry
  | 2 => cert2 | 3 => cert3 | 4 => cert4 | 5 => cert5 | 6 => cert6 | 7 => cert7
  | 8 => cert8 | 9 => cert9 | 10 => cert10 | 11 => cert11 | 12 => cert12 | _ => []

/-- `1` for the weak bound, `0` for the strict one (`a ≥ 7`). -/
def dd (a : ℕ) : ℕ := if a < 7 then 1 else 0

lemma cert_check2 : ∀ a ∈ [2, 3, 4, 5, 6, 7], (cert a).all (entryOK a (dd a)) = true := by
  decide +kernel
lemma cert_check8 : (cert 8).all (entryOK 8 (dd 8)) = true := by decide +kernel
lemma cert_check9 : (cert 9).all (entryOK 9 (dd 9)) = true := by decide +kernel
lemma cert_check10 : (cert 10).all (entryOK 10 (dd 10)) = true := by decide +kernel
lemma cert_check11 : (cert 11).all (entryOK 11 (dd 11)) = true := by decide +kernel
lemma cert_check12 : (cert 12).all (entryOK 12 (dd 12)) = true := by decide +kernel

lemma cert_check (h2 : 2 ≤ a) (h12 : a ≤ 12) : (cert a).all (entryOK a (dd a)) = true := by
  rcases Nat.lt_or_ge a 8 with h | h
  · exact cert_check2 a (by simp; omega)
  · obtain rfl | rfl | rfl | rfl | rfl : a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 := by omega
    · exact cert_check8
    · exact cert_check9
    · exact cert_check10
    · exact cert_check11
    · exact cert_check12

/-- The pairs `(n, N)` that are not covered by the certificates. -/
def openPair (a n r : ℕ) : Bool :=
  (a == 3 && n == 6 && r == 5) || (a == 4 && n == 9 && r == 8) || (Nat.ble 7 a && n == ms a)

/-- Every other pair `(n, r)` with `3 ≤ n ≤ 2r`, `n ≤ r + a + 1`, `r ≤ C(a+2,2)` is covered. -/
def coverOK (a : ℕ) : Bool :=
  (List.range ((a + 2).choose 2 + 1)).all fun r => (List.range (min (2 * r) (r + a + 1) + 1)).all fun n =>
    Nat.blt n 3 || openPair a n r || (cert a).any fun e => e.n == n && Nat.ble e.r1 r && Nat.ble r e.r2

lemma cover_check : ∀ a ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], coverOK a = true := by
  decide +kernel

theorem Sys.small (S : Sys A B a) (h2 : 2 ≤ a) (h12 : a ≤ 12) (hN : 2 ≤ Fintype.card ι) :
    (a = 3 ∧ #(vset B) = 6 ∧ Fintype.card ι = 5) ∨ (a = 4 ∧ #(vset B) = 9 ∧ Fintype.card ι = 8) ∨
    (7 ≤ a ∧ #(vset B) = ms a) ∨ #(vset B) + ∑ i, (a - #(A i)) < M a + dd a := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i⟩ := this
  have hV := S.card_V i
  have hle := S.le i
  have hpos := S.A_pos hN i
  have hd := S.card_ge i
  have hC := S.card_le
  have hn := card_vset_le S.two
  have h := cover_check a (by simp; omega)
  have h := List.all_eq_true.1 h (Fintype.card ι) (List.mem_range.2 (by omega))
  have h := List.all_eq_true.1 h #(vset B) (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, openPair, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.blt_eq,
    List.any_eq_true] at h
  rcases h with (h | (h | h) | h) | ⟨e, he, ⟨h1, h2'⟩, h3⟩
  · omega
  · exact Or.inl ⟨h.1.1, h.1.2, h.2⟩
  · exact Or.inr (Or.inl ⟨h.1.1, h.1.2, h.2⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (S.of_entry hN (List.all_eq_true.1 (cert_check h2 h12) e he)
      h1.symm h2' h3)))

/-! ### `7 ≤ a ≤ 12`, `n = ⌈(2a+4)/3⌉` -/

/-- The slopes for `n = ms a`. -/
def special : ℕ → List (ℕ × ℚ)
  | 7 => special7 | 8 => special8 | 9 => special9 | 10 => special10 | 11 => special11
  | 12 => special12 | _ => []

/-- For `m < n = ms a` the local inequality is strict. -/
def specialOK (a : ℕ) : Bool :=
  (List.range (ms a)).all fun m => decide (m < 3) ||
    match (special a).lookup m with
    | none => false
    | some s => decide (0 ≤ s) && (List.range (m - 1)).all fun p =>
        decide (((a + 2 - m : ℕ) : ℚ) < ((M a : ℚ) - ms a) * lower a (ms a) m p s)

lemma special_check : ∀ a ∈ [7, 8, 9, 10, 11, 12], specialOK a = true := by
  decide +kernel

lemma ms_le_M (ha : 2 ≤ a) : ms a ≤ M a := le_M_of_le (by have := ms_mem ha; omega)

lemma Sys.local_special (S : Sys A B a) (h7 : 7 ≤ a) (h12 : a ≤ 12) (hN : 2 ≤ Fintype.card ι)
    (hn : #(vset B) = ms a) (i : ι) (h : 1 ≤ #(II A B i)) :
    ((a - #(A i) : ℕ) : ℚ) < ((M a : ℚ) - #(vset B)) * kappa A B i := by
  have hV := S.card_V i
  have hpos := S.A_pos hN i
  have hp := pp_le (A := A) (B := B) i
  have hc := special_check a (by simp; omega)
  have hc := List.all_eq_true.1 hc (#(A i) + 2) (List.mem_range.2 (by omega))
  rw [Bool.or_eq_true, decide_eq_true_iff] at hc
  have hc := hc.resolve_left (by omega)
  split at hc
  · exact absurd hc (by simp)
  · rename_i s _
    rw [Bool.and_eq_true, decide_eq_true_iff] at hc
    have h' := List.all_eq_true.1 hc.2 (pp A B i) (List.mem_range.2 (by omega))
    rw [decide_eq_true_iff] at h'
    have e2 : a + 2 - (#(A i) + 2) = a - #(A i) := by omega
    rw [e2] at h'
    have h0 : (0 : ℚ) ≤ (M a : ℚ) - ms a :=
      sub_nonneg.2 (by exact_mod_cast ms_le_M (by omega : 2 ≤ a))
    rw [hn]
    exact h'.trans_le (mul_le_mul_of_nonneg_left (S.lower_le i hc.1 hn rfl rfl) h0)

/-- The strict inequality for `7 ≤ a ≤ 12`. -/
theorem Sys.small_strict (S : Sys A B a) (h7 : 7 ≤ a) (h12 : a ≤ 12) (hN : 2 ≤ Fintype.card ι)
    (h : ∃ i, #(II A B i) ≠ 0) : #(vset B) + ∑ i, (a - #(A i)) < M a := by
  rcases S.small (by omega) h12 hN with h1 | h1 | h1 | h1
  · omega
  · omega
  · obtain ⟨i, hi⟩ := h
    have hn : #(vset B) ≤ M a := h1.2 ▸ ms_le_M (by omega)
    refine S.of_local_strict hn (fun i => ?_)
      ⟨i, S.local_special h7 h12 hN h1.2 i (Nat.pos_of_ne_zero hi)⟩
    rcases Nat.eq_zero_or_pos #(II A B i) with h | h
    · exact S.local_zero i h
    · exact (S.local_special h7 h12 hN h1.2 i h).le
  · have : dd a = 0 := by simp [dd]; omega
    omega

/-- The weak inequality for `7 ≤ a ≤ 12`. -/
theorem Sys.small_seven (S : Sys A B a) (h7 : 7 ≤ a) (h12 : a ≤ 12) (hN : 2 ≤ Fintype.card ι) :
    #(vset B) + ∑ i, (a - #(A i)) ≤ M a := by
  by_cases h : ∃ i, #(II A B i) ≠ 0
  · exact (S.small_strict h7 h12 hN h).le
  · push Not at h
    have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨i⟩ := this
    refine S.of_local (le_M_of_le ?_) fun i => S.local_zero i (h i)
    have := S.card_V i; have := S.le i; have := h i; omega

end Tuza
