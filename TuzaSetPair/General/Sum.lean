module

public import TuzaSetPair.General.Upper
public import TuzaSetPair.General.Lower

/-!
# The sum of the sizes of the outer sets

Step (6a): the lower count for one index `i` and the upper count for all triples together give
`∑ i, wt A b i · #(out A B i) ≤ 150 (b+1)^(b+1) (a+2b)^b · Pbad A B` (`sum_wt_out_le`).
-/

@[expose] public section

namespace TuzaGen

open Finset Tuza
open scoped Nat

/-! ### The constant -/

/-- The factor that the lower count gives for a set `K` with `k` elements. -/
noncomputable def cf (a b k : ℕ) : ℝ := 2 * b * 3 ^ k * ((a : ℝ) + 2 * b) ^ k / (k - 1)!

lemma cf_nonneg (a b k : ℕ) : 0 ≤ cf a b k := by unfold cf; positivity

lemma sum_inv_factorial_le (n : ℕ) : ∑ j ∈ range n, (1 : ℝ) / j ! ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := 1) zero_le_one n
  simpa using h

lemma sum_choose_le {a b : ℕ} (hb : 2 ≤ b) (d : ℕ) :
    ((∑ j ∈ range d, ((b - 1) * a) ^ j * a.choose (d - 1 - j) : ℕ) : ℝ) ≤
      Real.exp 1 * (((b - 1 : ℕ) : ℝ) ^ (d - 1) * (a : ℝ) ^ (d - 1)) := by
  have hb1 : (1 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b - 1)
  set c : ℝ := ((b - 1 : ℕ) : ℝ) with hc
  rw [Nat.cast_sum]
  have h1 : ∀ j ∈ range d, ((((b - 1) * a) ^ j * a.choose (d - 1 - j) : ℕ) : ℝ) ≤
      1 / ((d - 1 - j)! : ℝ) * (c ^ (d - 1) * (a : ℝ) ^ (d - 1)) := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    obtain ⟨m, hm⟩ : ∃ m, d - 1 = j + m := ⟨d - 1 - j, by omega⟩
    have e : d - 1 - j = m := by omega
    rw [e, hm, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, ← hc]
    have h2 : ((a.choose m : ℕ) : ℝ) ≤ (a : ℝ) ^ m / (m ! : ℝ) := Nat.choose_le_pow_div m a
    have h3 : (1 : ℝ) ≤ c ^ m := one_le_pow₀ hb1
    have h4 : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
    calc (c * a) ^ j * ((a.choose m : ℕ) : ℝ) ≤ (c * a) ^ j * ((a : ℝ) ^ m / (m ! : ℝ)) := by gcongr
      _ = c ^ j * 1 * ((a : ℝ) ^ (j + m) / (m ! : ℝ)) := by rw [mul_pow, pow_add]; ring
      _ ≤ c ^ j * c ^ m * ((a : ℝ) ^ (j + m) / (m ! : ℝ)) := by gcongr
      _ = _ := by rw [pow_add c]; ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul, Finset.sum_range_reflect (fun j => 1 / ((j)! : ℝ)) d]
  exact mul_le_mul_of_nonneg_right (sum_inv_factorial_le d) (by positivity)

lemma mu_le {a b d : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) :
    (mu a b d : ℝ) ≤ Real.exp 1 * (b * (3 * b + 1)) * ((b - 1 : ℕ) : ℝ) ^ (d - 1) *
      ((a : ℝ) + 2 * b) ^ d := by
  have h1 := sum_choose_le (a := a) hb d
  have hb0 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have h2 : (a : ℝ) ^ (d - 1) * (a + 1) ≤ ((a : ℝ) + 2 * b) ^ d := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    gcongr
    · linarith
    · linarith
  unfold mu
  rw [Nat.cast_mul]
  have e : ((b * ((3 * b + 1) * (a + 1)) : ℕ) : ℝ) = b * (3 * b + 1) * (a + 1) := by
    push_cast; ring
  rw [e]
  calc _ ≤ Real.exp 1 * (((b - 1 : ℕ) : ℝ) ^ (d - 1) * (a : ℝ) ^ (d - 1)) *
        (b * (3 * b + 1) * (a + 1)) := by gcongr
    _ = Real.exp 1 * (b * (3 * b + 1)) * ((b - 1 : ℕ) : ℝ) ^ (d - 1) *
        ((a : ℝ) ^ (d - 1) * (a + 1)) := by ring
    _ ≤ _ := by gcongr

/-- One term of the constant. -/
lemma cf_mul_mu_le {a b d q k : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (hk : 1 ≤ k) (h : d + q + k = b) :
    cf a b k * mu a b d ≤ 6 * Real.exp 1 * (b ^ 2 * (3 * b + 1)) / ((b : ℝ) + 1) ^ 2 *
      (((a : ℝ) + 2 * b) * (b + 1)) ^ (b - q) * (1 / (k - 1)!) := by
  have hb0 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hc : ((b - 1 : ℕ) : ℝ) ≤ (b : ℝ) + 1 := by
    have : ((b - 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.sub_le b 1
    linarith
  have hfac : (0 : ℝ) < ((k - 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h1 : (3 : ℝ) ^ k * ((b - 1 : ℕ) : ℝ) ^ (d - 1) ≤ 3 * ((b : ℝ) + 1) ^ (b - q) / ((b : ℝ) + 1) ^ 2 := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have e : b - q = k' + d' + 2 := by omega
    rw [e, Nat.add_sub_cancel, le_div_iff₀ (by positivity)]
    calc (3 : ℝ) ^ (k' + 1) * ((b - 1 : ℕ) : ℝ) ^ d' * ((b : ℝ) + 1) ^ 2
        = 3 * (3 ^ k' * ((b - 1 : ℕ) : ℝ) ^ d' * ((b : ℝ) + 1) ^ 2) := by ring
      _ ≤ 3 * (((b : ℝ) + 1) ^ k' * ((b : ℝ) + 1) ^ d' * ((b : ℝ) + 1) ^ 2) := by
          have : (3 : ℝ) ≤ b + 1 := by linarith
          gcongr
      _ = _ := by ring
  set X : ℝ := (a : ℝ) + 2 * b with hX
  have hX0 : 0 ≤ X := by positivity
  have h2 := mu_le (a := a) hb hd
  rw [← hX] at h2
  have e2 : b - q = k + d := by omega
  calc cf a b k * mu a b d ≤ (2 * b * 3 ^ k * X ^ k / (k - 1)!) *
        (Real.exp 1 * (b * (3 * b + 1)) * ((b - 1 : ℕ) : ℝ) ^ (d - 1) * X ^ d) := by
        unfold cf; gcongr
    _ = (2 * Real.exp 1 * (b ^ 2 * (3 * b + 1))) * X ^ (b - q) * (1 / (k - 1)!) *
        (3 ^ k * ((b - 1 : ℕ) : ℝ) ^ (d - 1)) := by rw [e2, pow_add]; ring
    _ ≤ (2 * Real.exp 1 * (b ^ 2 * (3 * b + 1))) * X ^ (b - q) * (1 / (k - 1)!) *
        (3 * ((b : ℝ) + 1) ^ (b - q) / ((b : ℝ) + 1) ^ 2) := by gcongr
    _ = _ := by rw [mul_pow]; ring

lemma one_add_pow_le {b : ℕ} {Y : ℝ} (hY : 9 * (b : ℝ) ≤ Y) (hY0 : 0 < Y) :
    (1 + Y) ^ b ≤ 9 / 8 * Y ^ b := by
  have h0 : 0 < 1 + Y := by linarith
  have h1 := one_add_mul_le_pow (a := -(1 / (1 + Y))) (by
    have : 1 / (1 + Y) ≤ 1 := by rw [div_le_one h0]; linarith
    linarith) b
  have e : 1 + -(1 / (1 + Y)) = Y / (1 + Y) := by field_simp; ring
  rw [e, div_pow, le_div_iff₀ (by positivity)] at h1
  have h2 : (b : ℝ) * (1 / (1 + Y)) ≤ 1 / 9 := by
    rw [mul_one_div, div_le_iff₀ h0]; linarith
  have h3 : (8 / 9 : ℝ) * (1 + Y) ^ b ≤ (1 + b * -(1 / (1 + Y))) * (1 + Y) ^ b := by
    gcongr; linarith
  linarith

/-- The constant in (6a). -/
lemma sum_cf_mu_le {a b : ℕ} (hb : 2 ≤ b) (hab : b ≤ a) :
    ∑ d ∈ Ico 1 b, (∑ q ∈ range (b - d), (b.choose q : ℝ) * cf a b (b - d - q)) * mu a b d ≤
      150 * ((b : ℝ) + 1) ^ (b + 1) * ((a : ℝ) + 2 * b) ^ b := by
  have hb0 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hab0 : (b : ℝ) ≤ a := by exact_mod_cast hab
  set H : ℝ := 6 * Real.exp 1 * (b ^ 2 * (3 * b + 1)) / ((b : ℝ) + 1) ^ 2 with hH
  set Y : ℝ := ((a : ℝ) + 2 * b) * (b + 1) with hY
  have hH0 : 0 ≤ H := by positivity
  have hY9 : 9 * (b : ℝ) ≤ Y := by rw [hY]; nlinarith
  have hY0 : 0 < Y := by linarith
  have he := Real.exp_pos 1
  have h1 : ∑ d ∈ Ico 1 b, (∑ q ∈ range (b - d), (b.choose q : ℝ) * cf a b (b - d - q)) * mu a b d ≤
      ∑ d ∈ Ico 1 b, ∑ q ∈ range (b - d),
        (b.choose q : ℝ) * (H * Y ^ (b - q)) * (1 / (b - q - 1 - d)!) := by
    refine Finset.sum_le_sum fun d hd => ?_
    have hd := Finset.mem_Ico.1 hd
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq := Finset.mem_range.1 hq
    have h2 := cf_mul_mu_le (a := a) hb hd.1 (by omega : 1 ≤ b - d - q) (by omega : d + q + (b - d - q) = b)
    have e : b - d - q - 1 = b - q - 1 - d := by omega
    rw [e] at h2
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have h2 : ∑ d ∈ Ico 1 b, ∑ q ∈ range (b - d),
        (b.choose q : ℝ) * (H * Y ^ (b - q)) * (1 / (b - q - 1 - d)!) =
      ∑ q ∈ range b, ∑ d ∈ Ico 1 (b - q),
        (b.choose q : ℝ) * (H * Y ^ (b - q)) * (1 / (b - q - 1 - d)!) := by
    refine Finset.sum_comm' fun d q => ?_
    simp only [Finset.mem_Ico, Finset.mem_range]; omega
  have h3 : ∀ n : ℕ, ∑ d ∈ Ico 1 n, (1 : ℝ) / (n - 1 - d)! ≤ Real.exp 1 := by
    intro n
    refine le_trans ?_ (sum_inv_factorial_le n)
    rw [← Finset.sum_range_reflect (fun j => (1 : ℝ) / (j)!) n]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro d hd
    exact Finset.mem_range.2 (Finset.mem_Ico.1 hd).2
  have h4 : ∑ q ∈ range b, ∑ d ∈ Ico 1 (b - q),
        (b.choose q : ℝ) * (H * Y ^ (b - q)) * (1 / (b - q - 1 - d)!) ≤
      ∑ q ∈ range (b + 1), H * Real.exp 1 * (1 ^ q * Y ^ (b - q) * (b.choose q : ℝ)) := by
    refine le_trans (Finset.sum_le_sum fun q _ => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ b))
        fun _ _ _ => by positivity)
    rw [← Finset.mul_sum]
    calc (b.choose q : ℝ) * (H * Y ^ (b - q)) * ∑ d ∈ Ico 1 (b - q), (1 : ℝ) / (b - q - 1 - d)!
        ≤ (b.choose q : ℝ) * (H * Y ^ (b - q)) * Real.exp 1 := by
          gcongr; exact h3 (b - q)
      _ = _ := by rw [one_pow]; ring
  rw [← Finset.mul_sum, ← add_pow] at h4
  refine h1.trans (h2.le.trans (h4.trans ?_))
  have h5 := one_add_pow_le hY9 hY0
  have he2 : Real.exp 1 * Real.exp 1 ≤ 7.3891 := by
    have h6 := Real.exp_one_lt_d9
    nlinarith
  have h7 : 6.75 * (Real.exp 1 * Real.exp 1) * ((b : ℝ) ^ 2 * (3 * b + 1)) ≤ 150 * ((b : ℝ) + 1) ^ 3 := by
    have h8 : (b : ℝ) ^ 2 * (3 * b + 1) ≤ 3 * ((b : ℝ) + 1) ^ 3 := by nlinarith
    calc _ ≤ 6.75 * 7.3891 * ((b : ℝ) ^ 2 * (3 * b + 1)) := by gcongr
      _ ≤ 50 * (3 * ((b : ℝ) + 1) ^ 3) := by
          refine mul_le_mul (by norm_num) h8 (by positivity) (by norm_num)
      _ = _ := by ring
  calc H * Real.exp 1 * (1 + Y) ^ b ≤ H * Real.exp 1 * (9 / 8 * Y ^ b) := by gcongr
    _ = 6.75 * (Real.exp 1 * Real.exp 1) * ((b : ℝ) ^ 2 * (3 * b + 1)) / ((b : ℝ) + 1) ^ 2 * Y ^ b := by
        rw [hH]; ring
    _ ≤ 150 * ((b : ℝ) + 1) ^ 3 / ((b : ℝ) + 1) ^ 2 * Y ^ b := by gcongr
    _ = _ := by rw [hY, mul_pow]; field_simp; ring

/-! ### The sums over `D` and `Q` -/

variable {ι α : Type*} [Fintype ι] [DecidableEq α] {A B : ι → Finset α} {a b : ℕ}

/-- The pairs `(D,Q)` with `D ⊆ A i` non-empty, `Q ⊆ B i` and `#D + #Q < b`. -/
def DQ (A B : ι → Finset α) (b : ℕ) (i : ι) : Finset (Finset α × Finset α) :=
  ((A i).powerset ×ˢ (B i).powerset).filter fun p => p.1.Nonempty ∧ #p.1 + #p.2 < b

omit [Fintype ι] [DecidableEq α] in
lemma mem_DQ {i : ι} {p : Finset α × Finset α} :
    p ∈ DQ A B b i ↔ p.1 ⊆ A i ∧ p.2 ⊆ B i ∧ p.1.Nonempty ∧ #p.1 + #p.2 < b := by
  simp [DQ, and_assoc]

/-- Every point of `out A B i` is in a set `B f`, and `B f` gives `D`, `Q` and `K`. -/
lemma card_out_le (h : IsISP A B) (hB : ∀ i, #(B i) = b) (i : ι) :
    #(out A B i) ≤ ∑ p ∈ DQ A B b i,
      (b - #p.1 - #p.2) * #(fam A B i p.1 p.2 (b - #p.1 - #p.2)) := by
  classical
  have h1 : out A B i ⊆ (DQ A B b i).biUnion fun p =>
      (fam A B i p.1 p.2 (b - #p.1 - #p.2)).biUnion id := by
    intro v hv
    obtain ⟨hvV, hvA, hvB⟩ := mem_out.1 hv
    obtain ⟨f, hf⟩ := mem_vset.1 hvV
    have hfi : f ≠ i := fun e => hvB (e ▸ hf)
    obtain ⟨t, ht, htA⟩ := h.meet hfi
    have hcov : B f = B f ∩ A i ∪ B f ∩ B i ∪ B f ∩ out A B i := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, mem_out]
      have := @subset_vset _ _ _ _ B f x
      tauto
    have hd1 : Disjoint (B f ∩ A i) (B f ∩ B i) :=
      (h.disj i).mono Finset.inter_subset_right Finset.inter_subset_right
    have hd2 : Disjoint (B f ∩ A i ∪ B f ∩ B i) (B f ∩ out A B i) := by
      refine Finset.disjoint_left.2 fun x hx hx' => ?_
      have h3 := mem_out.1 (Finset.mem_inter.1 hx').2
      rcases Finset.mem_union.1 hx with hx | hx
      · exact h3.2.1 (Finset.mem_inter.1 hx).2
      · exact h3.2.2 (Finset.mem_inter.1 hx).2
    have hcard : #(B f ∩ A i) + #(B f ∩ B i) + #(B f ∩ out A B i) = b := by
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, ← hcov, hB]
    have hvK : v ∈ B f ∩ out A B i := Finset.mem_inter.2 ⟨hf, hv⟩
    have hpos := Finset.card_pos.2 ⟨v, hvK⟩
    refine Finset.mem_biUnion.2 ⟨(B f ∩ A i, B f ∩ B i), mem_DQ.2 ⟨Finset.inter_subset_right,
      Finset.inter_subset_right, ⟨t, Finset.mem_inter.2 ⟨ht, htA⟩⟩, ?_⟩, ?_⟩
    · change #(B f ∩ A i) + #(B f ∩ B i) < b
      omega
    · refine Finset.mem_biUnion.2 ⟨B f ∩ out A B i, mem_fam.2 ⟨Finset.inter_subset_right, ?_, f, hcov⟩, hvK⟩
      change #(B f ∩ out A B i) = b - #(B f ∩ A i) - #(B f ∩ B i)
      omega
  refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => ?_))
  refine Finset.card_biUnion_le.trans (le_of_eq ?_)
  have e : ∀ K ∈ fam A B i p.1 p.2 (b - #p.1 - #p.2), #(id K) = b - #p.1 - #p.2 := fun K hK =>
    (mem_fam.1 hK).2.1
  rw [Finset.sum_congr rfl e, Finset.sum_const, smul_eq_mul, mul_comm]

/-- The lower count for one pair `(D,Q)`. -/
lemma fam_le (h : IsISP A B) (hAV : ∀ i, A i ⊆ vset B) (hA : ∀ i, #(A i) ≤ a)
    (hB : ∀ i, #(B i) = b) (hb : 2 ≤ b) (hab : b ≤ a) {i : ι} {D Q : Finset α} {k : ℕ}
    (hD : D ⊆ A i) (hD0 : D.Nonempty) (hQ : Q ⊆ B i) (hk : #D + #Q + k = b) (hk1 : 1 ≤ k) :
    wt A b i * ((k * #(fam A B i D Q k) : ℕ) : ℝ) ≤ cf a b k * Lact A B a i D := by
  have h1 := lower h hAV hA hB hb hab hD hD0 hQ hk hk1
  have hfac : (0 : ℝ) < ((k - 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have e : (k ! : ℝ) = k * (k - 1)! := by exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
  rw [e] at h1
  rw [cf, div_mul_eq_mul_div, le_div_iff₀ hfac, Nat.cast_mul]
  linarith

omit [DecidableEq α] in
lemma sum_small (S : Finset α) (n : ℕ) (g : ℕ → ℝ) :
    ∑ Q ∈ S.powerset with #Q < n, g #Q = ∑ q ∈ range n, ((#S).choose q : ℝ) * g q := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := range n) (g := Finset.card)
    (fun Q hQ => Finset.mem_range.2 (Finset.mem_filter.1 hQ).2)]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq := Finset.mem_range.1 hq
  have e : ((S.powerset.filter fun Q => #Q < n).filter fun Q => #Q = q) = S.powersetCard q := by
    ext Q
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hq⟩, h2⟩
  rw [e, Finset.sum_congr rfl fun Q hQ => by rw [(Finset.mem_powersetCard.1 hQ).2],
    Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

omit [Fintype ι] [DecidableEq α] in
/-- The sum over `DQ`, sorted by the sizes. -/
lemma sum_DQ (hB : ∀ i, #(B i) = b) (i : ι) (c : ℕ → ℝ) (L : Finset α → ℝ) :
    ∑ p ∈ DQ A B b i, c (b - #p.1 - #p.2) * L p.1 =
      ∑ d ∈ Ico 1 b, (∑ q ∈ range (b - d), (b.choose q : ℝ) * c (b - d - q)) *
        ∑ D ∈ (A i).powersetCard d, L D := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := Ico 1 b) (g := fun p => #p.1) (fun p hp => by
    obtain ⟨-, -, h1, h2⟩ := mem_DQ.1 hp
    have := Finset.card_pos.2 h1
    exact Finset.mem_Ico.2 ⟨this, by omega⟩)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd := Finset.mem_Ico.1 hd
  have e : ((DQ A B b i).filter fun p => #p.1 = d) =
      (A i).powersetCard d ×ˢ ((B i).powerset.filter fun Q => #Q < b - d) := by
    ext p
    rw [Finset.mem_filter, mem_DQ, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨⟨h1, h5⟩, h2, by omega⟩
    · rintro ⟨⟨h1, h5⟩, h2, h4⟩
      exact ⟨⟨h1, h2, Finset.card_pos.1 (by omega), by omega⟩, h5⟩
  rw [e, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hD := (Finset.mem_powersetCard.1 hD).2
  simp only [hD]
  rw [← Finset.sum_mul, sum_small (B i) (b - d) (fun q => c (b - d - q)), hB]

/-- The active sets for all indices together. -/
lemma sum_Lact_le (h : IsISP A B) (hAV : ∀ i, A i ⊆ vset B) (d : ℕ) :
    ∑ i, ∑ D ∈ (A i).powersetCard d, Lact A B a i D ≤ Sact A B a d := by
  classical
  let s : Finset ((_ : ι) × (_ : Finset α) × (Finset α × α)) :=
    univ.sigma fun i => ((A i).powersetCard d).sigma fun D =>
      pairs B (fun Y z => Act A B i Y z D ∧ #(vset B) ≤ (2 * a + 1) * (#Y + 1))
  let e : ((_ : ι) × (_ : Finset α) × (Finset α × α)) → Finset α × α × Finset α :=
    fun x => (x.2.2.1, x.2.2.2, x.2.1)
  have e1 : ∑ i, ∑ D ∈ (A i).powersetCard d, Lact A B a i D = ∑ x ∈ s, om #(vset B) #(e x).1 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_sigma]
    rfl
  have hmem : ∀ x ∈ s, #x.2.1 = d ∧ x.2.1 ⊆ A x.1 ∧ x.2.2.1 ⊆ vset B ∧ x.2.2.2 ∈ vset B ∧
      Act A B x.1 x.2.2.1 x.2.2.2 x.2.1 ∧ #(vset B) ≤ (2 * a + 1) * (#x.2.2.1 + 1) := by
    intro x hx
    obtain ⟨-, hx⟩ := Finset.mem_sigma.1 hx
    obtain ⟨h1, hx⟩ := Finset.mem_sigma.1 hx
    obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 h1
    obtain ⟨h3, h4, h5, h6⟩ := mem_pairs.1 hx
    exact ⟨h2, h1, h3, h4, h5, h6⟩
  have hinj : Set.InjOn e s := by
    rintro ⟨i, D, Y, z⟩ hx ⟨i', D', Y', z'⟩ hx' he
    have h1 := (hmem _ (Finset.mem_coe.1 hx)).2.2.2.2.1
    have h2 := (hmem _ (Finset.mem_coe.1 hx')).2.2.2.2.1
    have h1 : Act A B i Y z D := h1
    have h2 : Act A B i' Y' z' D' := h2
    obtain rfl : Y = Y' := congrArg Prod.fst he
    obtain rfl : z = z' := congrArg (fun t => t.2.1) he
    obtain rfl : D = D' := congrArg (fun t => t.2.2) he
    obtain rfl := h1.1.uniq h h2.1.B_sub
    rfl
  rw [e1, ← Finset.sum_image (f := fun t => om #(vset B) #t.1) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => om_nonneg _ _
  intro t ht
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hmem x hx
  exact mem_acts.2 ⟨h3, h4, h2.trans (hAV _), ⟨_, h5⟩, h1, h6⟩

/-- (6a) The sum of the sizes of the outer sets is at most a constant times the weight of the bad
pairs. -/
theorem sum_wt_out_le (h : IsISP A B) (hAV : ∀ i, A i ⊆ vset B) (hA : ∀ i, #(A i) ≤ a)
    (hB : ∀ i, #(B i) = b) (hb : 2 ≤ b) (hab : b ≤ a) :
    ∑ i, wt A b i * #(out A B i) ≤
      150 * ((b : ℝ) + 1) ^ (b + 1) * ((a : ℝ) + 2 * b) ^ b * Pbad A B := by
  set G : ℕ → ℝ := fun d => ∑ q ∈ range (b - d), (b.choose q : ℝ) * cf a b (b - d - q) with hG
  have hG0 : ∀ d, 0 ≤ G d := fun d =>
    Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (cf_nonneg _ _ _)
  have h1 : ∀ i, wt A b i * #(out A B i) ≤
      ∑ d ∈ Ico 1 b, G d * ∑ D ∈ (A i).powersetCard d, Lact A B a i D := by
    intro i
    rw [← sum_DQ hB i (cf a b) (Lact A B a i)]
    have h2 : (#(out A B i) : ℝ) ≤ ∑ p ∈ DQ A B b i,
        (((b - #p.1 - #p.2) * #(fam A B i p.1 p.2 (b - #p.1 - #p.2)) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast card_out_le h hB i
    refine (mul_le_mul_of_nonneg_left h2 (wt_pos A b i).le).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨h3, h4, h5, h6⟩ := mem_DQ.1 hp
    exact fam_le h hAV hA hB hb hab h3 h5 h4 (by omega) (by omega)
  calc ∑ i, wt A b i * #(out A B i)
      ≤ ∑ i, ∑ d ∈ Ico 1 b, G d * ∑ D ∈ (A i).powersetCard d, Lact A B a i D :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ d ∈ Ico 1 b, G d * ∑ i, ∑ D ∈ (A i).powersetCard d, Lact A B a i D := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ d ∈ Ico 1 b, G d * (mu a b d * Pbad A B) := by
        refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (hG0 d)
        exact (sum_Lact_le h hAV d).trans (Sact_le h hAV hA hB (by omega) d)
    _ = (∑ d ∈ Ico 1 b, G d * mu a b d) * Pbad A B := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun d _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_cf_mu_le hb hab) (Pbad_nonneg A B)

end TuzaGen
