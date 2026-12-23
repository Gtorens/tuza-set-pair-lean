module

public import TuzaSetPair.Two.Unique

/-!
# Tuza's set-pair problem for every `b ≥ 2` and large `a`: definitions and arithmetic

`f a b m = m + C(m,b) (a + b - m)` is the size of the ground set in Tuza's construction with `|X| = m`,
`M a b` is its maximum over `b ≤ m ≤ a + b`, and `ms a b = ⌈b(a+b)/(b+1)⌉` is the only maximiser if
`a ≥ b ≥ 2`. `M_lower` is the bound `a^(b+1) ≤ e (b+1)! M a b`, and `final_ineq` is the only place
where the condition `a ≥ 500 (b+1)! (b+1)^(b+1)` is used.
-/

@[expose] public section

namespace TuzaGen

open Finset
open scoped Nat

/-- The size of the ground set in Tuza's construction with `|X| = m`. -/
def f (a b m : ℕ) : ℕ := m + m.choose b * (a + b - m)

/-- The maximum of `f a b m` over `b ≤ m ≤ a + b`. -/
def M (a b : ℕ) : ℕ := (Finset.Icc b (a + b)).sup (f a b)

/-- The size `m* = ⌈b(a+b)/(b+1)⌉`. -/
def ms (a b : ℕ) : ℕ := (b * (a + b) + b) / (b + 1)

/-- For `b = 2` this is the number from the module `TuzaSetPair.Two.Defs`. -/
theorem M_two (a : ℕ) : M a 2 = Tuza.M a := rfl

lemma f_le_M {a b m : ℕ} (h2 : b ≤ m) (hm : m ≤ a + b) : f a b m ≤ M a b :=
  Finset.le_sup (f := f a b) (Finset.mem_Icc.2 ⟨h2, hm⟩)

lemma le_choose {b m : ℕ} (h1 : 1 ≤ b) (h : b < m) : m ≤ m.choose b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Nat.choose_succ_succ']
    rcases Nat.lt_or_ge (c + 1) m with h' | h'
    · have := ih h'
      have := Nat.choose_pos (n := m) (k := c) (by omega)
      omega
    · obtain rfl : m = c + 1 := by omega
      rw [Nat.choose_self, Nat.choose_succ_self_right]

/-- The main identity for the difference `f (m+1) - f m`, with `m + 1 = j + b`, `a + b - m = w + 1`. -/
lemma f_succ_mul {a b m j w : ℕ} (hj : m + 1 = j + b) (hw : a + b = m + (w + 1)) :
    f a b (m + 1) * j + m.choose b * j = f a b m * j + j + m.choose b * (b * w) := by
  have h1 := Nat.choose_mul_succ_eq m b
  have e1 : m + 1 - b = j := by omega
  have e2 : a + b - (m + 1) = w := by omega
  have e3 : a + b - m = w + 1 := by omega
  rw [e1] at h1
  simp only [f, e2, e3]
  have h2 : (m + 1).choose b * w * j = m.choose b * (j + b) * w := by
    rw [← hj, h1]; ring
  calc (m + 1 + (m + 1).choose b * w) * j + m.choose b * j
      = (m + 1) * j + (m + 1).choose b * w * j + m.choose b * j := by ring
    _ = _ := by rw [h2]; ring

lemma f_lt_succ {a b m : ℕ} (hm : b ≤ m) (h : (b + 1) * m + 1 ≤ b * (a + b)) (hb : 1 ≤ b) :
    f a b m < f a b (m + 1) := by
  have hma : m < a + b := by
    by_contra hc
    have h1 : b * (a + b) ≤ b * m := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  obtain ⟨j, hj⟩ : ∃ j, m + 1 = j + b := ⟨m + 1 - b, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, a + b = m + (w + 1) := ⟨a + b - m - 1, by omega⟩
  have key := f_succ_mul hj hw
  have hjw : j ≤ b * w := by rw [hw] at h; nlinarith
  have h2 : m.choose b * j ≤ m.choose b * (b * w) := Nat.mul_le_mul_left _ hjw
  have h3 : f a b m * j < f a b (m + 1) * j := by omega
  exact Nat.lt_of_mul_lt_mul_right h3

lemma f_succ_lt {a b m : ℕ} (hb : 2 ≤ b) (hab : b ≤ a) (hm : b ≤ m) (hma : m < a + b)
    (h : b * (a + b) ≤ (b + 1) * m) : f a b (m + 1) < f a b m := by
  obtain ⟨j, hj⟩ : ∃ j, m + 1 = j + b := ⟨m + 1 - b, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, a + b = m + (w + 1) := ⟨a + b - m - 1, by omega⟩
  have key := f_succ_mul hj hw
  have hjw : b * w + 1 ≤ j := by rw [hw] at h; nlinarith
  have hbm : b < m := by
    by_contra hc
    obtain rfl : m = b := by omega
    nlinarith
  have hC := le_choose (by omega) hbm
  have h2 : m.choose b * (b * w + 1) ≤ m.choose b * j := Nat.mul_le_mul_left _ hjw
  rw [Nat.mul_add, mul_one] at h2
  have h3 : f a b (m + 1) * j < f a b m * j := by omega
  exact Nat.lt_of_mul_lt_mul_right h3

lemma lt_ms_iff {a b m : ℕ} : m < ms a b ↔ (b + 1) * m + 1 ≤ b * (a + b) := by
  unfold ms
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)]
  constructor <;> intro h <;> nlinarith

/-- `b < m* < a + b`. -/
lemma ms_mem {a b : ℕ} (hb : 2 ≤ b) (hab : b ≤ a) : b < ms a b ∧ ms a b < a + b := by
  refine ⟨lt_ms_iff.2 (by nlinarith), ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, a + b = n + 1 := ⟨a + b - 1, by omega⟩
  by_contra hc
  have h1 : n < ms a b := by omega
  rw [lt_ms_iff, hn] at h1
  nlinarith

lemma f_lt_ms_of_lt {a b m : ℕ} (hb : 2 ≤ b) (h2 : b ≤ m) (h : m < ms a b) :
    f a b m < f a b (ms a b) := by
  have key : ∀ k, m + 1 ≤ k → k ≤ ms a b → f a b m < f a b k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro h; exact f_lt_succ h2 (lt_ms_iff.1 h) (by omega)
    | succ k hk ih =>
      intro hk'
      exact (ih (by omega)).trans (f_lt_succ (by omega) (lt_ms_iff.1 hk') (by omega))
  exact key _ h le_rfl

lemma f_lt_ms_of_gt {a b m : ℕ} (hb : 2 ≤ b) (hab : b ≤ a) (hm : m ≤ a + b) (h : ms a b < m) :
    f a b m < f a b (ms a b) := by
  have h0 := ms_mem hb hab
  have key : ∀ k, ms a b + 1 ≤ k → k ≤ a + b → f a b k < f a b (ms a b) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      refine f_succ_lt hb hab (by omega) (by omega) ?_
      have := mt lt_ms_iff.2 (lt_irrefl (ms a b))
      omega
    | succ k hk ih =>
      intro hk'
      refine (f_succ_lt hb hab (by omega) (by omega) ?_).trans (ih (by omega))
      have := mt lt_ms_iff.2 (by omega : ¬ k < ms a b)
      omega
  exact key _ h hm

lemma f_lt_ms {a b m : ℕ} (hb : 2 ≤ b) (hab : b ≤ a) (h2 : b ≤ m) (hm : m ≤ a + b)
    (h : m ≠ ms a b) : f a b m < f a b (ms a b) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact f_lt_ms_of_lt hb h2 h
  · exact f_lt_ms_of_gt hb hab hm h

/-- The maximum is attained at `m* = ⌈b(a+b)/(b+1)⌉`. -/
theorem M_eq {a b : ℕ} (hb : 2 ≤ b) (hab : b ≤ a) : M a b = f a b (ms a b) := by
  apply le_antisymm
  · refine Finset.sup_le fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    by_cases h : m = ms a b
    · rw [h]
    · exact (f_lt_ms hb hab hm.1 hm.2 h).le
  · have := ms_mem hb hab
    exact f_le_M (by omega) (by omega)

/-- The maximiser is unique. -/
theorem f_eq_M_iff {a b m : ℕ} (hb : 2 ≤ b) (hab : b ≤ a) (h2 : b ≤ m) (hm : m ≤ a + b) :
    f a b m = M a b ↔ m = ms a b := by
  constructor
  · intro h
    by_contra hne
    have := f_lt_ms hb hab h2 hm hne
    rw [M_eq hb hab] at h
    omega
  · rintro rfl; exact (M_eq hb hab).symm

/-! ### The order of magnitude of `M a b` -/

lemma M_lower_nat {a b : ℕ} :
    a ^ (b + 1) * b ^ b ≤ (b + 1) ^ b * ((b + 1)! * M a b) := by
  obtain ⟨s, hs⟩ : ∃ s, s = (a + b) / (b + 1) := ⟨_, rfl⟩
  have hs1 : (b + 1) * s ≤ a + b := hs ▸ Nat.mul_div_le _ _
  have hs2 : a ≤ (b + 1) * s := by
    have := Nat.lt_div_mul_add (a := a + b) (b := b + 1) (by omega)
    rw [← hs] at this
    nlinarith
  have hsa : s ≤ a := by
    by_contra hc
    nlinarith [Nat.mul_le_mul_left (b + 1) (by omega : a + 1 ≤ s)]
  have h1 : f a b (a + b - s) ≤ M a b := f_le_M (by omega) (by omega)
  have h2 : (a + b - s).choose b * s ≤ M a b := by
    have : a + b - (a + b - s) = s := by omega
    rw [f, this] at h1
    omega
  have h3 : (a + 1 - s) ^ b ≤ b ! * (a + b - s).choose b := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    have := Nat.pow_sub_le_descFactorial (a + b - s) b
    have e : a + b - s + 1 - b = a + 1 - s := by omega
    rwa [e] at this
  have h4 : a * b ≤ (b + 1) * (a + 1 - s) := by
    obtain ⟨u, hu⟩ : ∃ u, a + 1 = s + u := ⟨a + 1 - s, by omega⟩
    have e : a + 1 - s = u := by omega
    rw [e]
    nlinarith
  calc a ^ (b + 1) * b ^ b = a * (a * b) ^ b := by rw [mul_pow, pow_succ]; ring
    _ ≤ ((b + 1) * s) * ((b + 1) * (a + 1 - s)) ^ b :=
      Nat.mul_le_mul hs2 (Nat.pow_le_pow_left h4 b)
    _ = (b + 1) ^ b * ((b + 1) * (s * (a + 1 - s) ^ b)) := by rw [mul_pow]; ring
    _ ≤ (b + 1) ^ b * ((b + 1) * (s * (b ! * (a + b - s).choose b))) := by gcongr
    _ = (b + 1) ^ b * ((b + 1)! * ((a + b - s).choose b * s)) := by
      rw [Nat.factorial_succ]; ring
    _ ≤ _ := by gcongr

lemma succ_pow_le {b : ℕ} (hb : 1 ≤ b) : ((b : ℝ) + 1) ^ b ≤ Real.exp 1 * (b : ℝ) ^ b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : (1 / (b : ℝ) + 1) ^ b ≤ Real.exp (1 / b) ^ b :=
    pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) b
  rw [← Real.exp_natCast_mul, mul_one_div_cancel hb'.ne'] at h1
  have h2 : ((b : ℝ) + 1) ^ b = (1 / (b : ℝ) + 1) ^ b * (b : ℝ) ^ b := by
    rw [← mul_pow]; congr 1; field_simp; ring
  rw [h2]
  gcongr

/-- `M a b ≥ a^(b+1) / (e (b+1)!)`. -/
theorem M_lower {a b : ℕ} (hb : 1 ≤ b) :
    (a : ℝ) ^ (b + 1) ≤ Real.exp 1 * (b + 1)! * M a b := by
  have h1 : (a : ℝ) ^ (b + 1) * (b : ℝ) ^ b ≤ ((b : ℝ) + 1) ^ b * ((b + 1)! * M a b) := by
    exact_mod_cast M_lower_nat (a := a) (b := b)
  have hb' : (0 : ℝ) < (b : ℝ) ^ b := by
    have : (0 : ℝ) < b := by exact_mod_cast hb
    positivity
  have h2 := h1.trans (mul_le_mul_of_nonneg_right (succ_pow_le hb) (by positivity))
  refine le_of_mul_le_mul_right (h2.trans (le_of_eq ?_)) hb'
  ring

/-- `(1 + x)^b ≤ 1/(1 - bx)`, without division. -/
lemma pow_mul_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (b : ℕ) : (1 + x) ^ b * (1 - b * x) ≤ 1 := by
  have h2 := one_add_mul_le_pow (a := -x) (by linarith) b
  calc (1 + x) ^ b * (1 - b * x) ≤ (1 + x) ^ b * (1 + -x) ^ b := by
        gcongr; linarith
    _ = ((1 + x) * (1 - x)) ^ b := by rw [← mul_pow]; ring
    _ ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)

lemma sq_le_of_large {a b : ℕ} (hb : 2 ≤ b) (ha : 500 * (b + 1)! * (b + 1) ^ (b + 1) ≤ a) :
    3000 * b ^ 2 ≤ a := by
  have h1 : 6 ≤ (b + 1)! := by
    have := Nat.factorial_le (by omega : 3 ≤ b + 1)
    simpa [Nat.factorial] using this
  have h2 : b ^ 2 ≤ (b + 1) ^ (b + 1) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc 3000 * b ^ 2 = 500 * 6 * b ^ 2 := by ring
    _ ≤ 500 * (b + 1)! * (b + 1) ^ (b + 1) := by gcongr
    _ ≤ a := ha

/-- `b C(a+b,b) ≤ (a + 2b)^b`. -/
lemma mul_choose_le_pow (a b : ℕ) : b * (a + b).choose b ≤ (a + 2 * b) ^ b := by
  calc b * (a + b).choose b ≤ b ! * (a + b).choose b := by gcongr; exact Nat.self_le_factorial b
    _ = (a + b).descFactorial b := (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
    _ ≤ (a + b) ^ b := Nat.descFactorial_le_pow _ _
    _ ≤ _ := Nat.pow_le_pow_left (by omega) b

/-- The only inequality that needs `a` to be large. -/
theorem final_ineq {a b : ℕ} (hb : 2 ≤ b) (ha : 500 * (b + 1)! * (b + 1) ^ (b + 1) ≤ a) :
    150 * ((b : ℝ) + 1) ^ (b + 1) * ((a : ℝ) + 2 * b) ^ b + b * ((a + b).choose b : ℝ) < M a b := by
  have hsq := sq_le_of_large hb ha
  have hb0 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hsq' : 3000 * (b : ℝ) ^ 2 ≤ a := by exact_mod_cast hsq
  have ha0 : (0 : ℝ) < a := by nlinarith
  -- `(a + 2b)^b ≤ 1.001 a^b`
  have h1 : ((a : ℝ) + 2 * b) ^ b * (1 - 1 / 1000) ≤ (a : ℝ) ^ b := by
    set x : ℝ := 2 * b / a with hx
    have hx0 : 0 ≤ x := by positivity
    have hbx : b * x ≤ 1 / 1000 := by
      rw [hx, ← mul_div_assoc, div_le_iff₀ ha0]; nlinarith
    have hx1 : x ≤ 1 := by nlinarith
    have e : (a : ℝ) + 2 * b = a * (1 + x) := by rw [hx]; field_simp
    rw [e, mul_pow]
    have h2 := pow_mul_le hx0 hx1 b
    have h3 : (1 + x) ^ b * (1 - 1 / 1000) ≤ (1 + x) ^ b * (1 - b * x) := by gcongr
    calc (a : ℝ) ^ b * (1 + x) ^ b * (1 - 1 / 1000)
        = (a : ℝ) ^ b * ((1 + x) ^ b * (1 - 1 / 1000)) := by ring
      _ ≤ (a : ℝ) ^ b * 1 := by gcongr; exact h3.trans h2
      _ = _ := mul_one _
  have h2 : (b : ℝ) * ((a + b).choose b : ℝ) ≤ ((a : ℝ) + 2 * b) ^ b := by
    exact_mod_cast mul_choose_le_pow a b
  have hK : (1 : ℝ) ≤ ((b : ℝ) + 1) ^ (b + 1) := one_le_pow₀ (by linarith)
  have hF : (0 : ℝ) < ((b + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have ha' : 500 * ((b + 1)! : ℝ) * ((b : ℝ) + 1) ^ (b + 1) ≤ a := by exact_mod_cast ha
  set K : ℝ := ((b : ℝ) + 1) ^ (b + 1)
  set P : ℝ := (a : ℝ) ^ b with hP
  set X : ℝ := ((a : ℝ) + 2 * b) ^ b
  have hP0 : 0 < P := by positivity
  have hX0 : 0 < X := by positivity
  have h3 : 500 * K * P ≤ Real.exp 1 * M a b := by
    have h4 := M_lower (a := a) (b := b) (by omega)
    rw [pow_succ, ← hP] at h4
    refine le_of_mul_le_mul_left ?_ hF
    calc ((b + 1)! : ℝ) * (500 * K * P) = P * (500 * ((b + 1)! : ℝ) * K) := by ring
      _ ≤ P * a := by gcongr
      _ ≤ _ := h4.trans (le_of_eq (by ring))
  have h4 : Real.exp 1 * M a b ≤ 2.7182818286 * M a b := by
    gcongr; exact Real.exp_one_lt_d9.le
  have h5 : X ≤ 1.002 * P := by nlinarith
  have h6 : K * X ≤ K * (1.002 * P) := by gcongr
  have h7 : X ≤ K * X := le_mul_of_one_le_left hX0.le hK
  have h8 : 0 < K * P := by positivity
  nlinarith

end TuzaGen
