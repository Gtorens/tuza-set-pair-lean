module

public import TuzaSetPair.General.Walk

/-!
# The lower count

Fix `i`, `D ⊆ A i`, `Q ⊆ B i` and `k = b - #D - #Q`. If many sets `K ⊆ out A B i` of size `k` give a set
`B f = D ∪ Q ∪ K`, then `D` is an active set for many pairs `(Y,z)` that are good for `i`:
`lower` bounds the weight `Lact A B a i D` of these pairs from below by the second moment method.
-/

@[expose] public section

namespace TuzaGen

open Finset Tuza
open scoped Nat

/-! ### Arithmetic of rising factorials -/

lemma alg_term {a b k m j : ℕ} (hj : j ≤ k) (hk : k < b) (hm : m ≤ a + b) :
    (a + j).choose j * (b + k).ascFactorial j * (m + 1).ascFactorial k ≤
      (b + 2 * k - 1).choose j * (a + 2 * b) ^ k * (m + 1 + k).ascFactorial j := by
  have h1 : (a + j).choose j * j ! ≤ (a + 2 * b) ^ j := by
    rw [mul_comm, ← Nat.ascFactorial_eq_factorial_mul_choose]
    exact (Nat.ascFactorial_le_pow_add a j).trans (Nat.pow_le_pow_left (by omega) j)
  have h2 : (b + k).ascFactorial j ≤ j ! * (b + 2 * k - 1).choose j := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose']
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose j (by omega))
  have h3 : (m + 1).ascFactorial k ≤ (m + 1 + k).ascFactorial j * (a + 2 * b) ^ (k - j) := by
    calc (m + 1).ascFactorial k ≤ (m + k) ^ k := Nat.ascFactorial_le_pow_add m k
      _ = (m + k) ^ j * (m + k) ^ (k - j) := by rw [← pow_add]; congr 1; omega
      _ ≤ (m + 1 + k) ^ j * (a + 2 * b) ^ (k - j) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) j) (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_succ_le_ascFactorial _ j)
  calc (a + j).choose j * (b + k).ascFactorial j * (m + 1).ascFactorial k
      ≤ (a + j).choose j * (j ! * (b + 2 * k - 1).choose j) *
          ((m + 1 + k).ascFactorial j * (a + 2 * b) ^ (k - j)) := by gcongr
    _ = ((a + j).choose j * j !) * ((b + 2 * k - 1).choose j * (m + 1 + k).ascFactorial j *
          (a + 2 * b) ^ (k - j)) := by ring
    _ ≤ (a + 2 * b) ^ j * ((b + 2 * k - 1).choose j * (m + 1 + k).ascFactorial j *
          (a + 2 * b) ^ (k - j)) := by gcongr
    _ = (b + 2 * k - 1).choose j * ((a + 2 * b) ^ j * (a + 2 * b) ^ (k - j)) *
          (m + 1 + k).ascFactorial j := by ring
    _ = _ := by rw [← pow_add]; congr 3; omega

lemma asc_three {b k : ℕ} (hk : k ≤ b) (l : ℕ) :
    (b + 2 * k).ascFactorial l ≤ 3 ^ l * b.ascFactorial l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ, pow_succ]
    calc (b + 2 * k + l) * (b + 2 * k).ascFactorial l
        ≤ (3 * (b + l)) * (3 ^ l * b.ascFactorial l) := Nat.mul_le_mul (by omega) ih
      _ = _ := by ring

lemma vandermonde (c k : ℕ) :
    ∑ j ∈ range (k + 1), k.choose j * c.choose j = (c + k).choose k := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  change _ = c.choose j * k.choose (k - j)
  rw [Nat.choose_symm (by omega), mul_comm]

/-- The final algebra of the second moment method. -/
lemma alg_sum {a b k m : ℕ} (hk : k < b) (hm : m ≤ a + b) :
    (k ! : ℝ) * ∑ j ∈ range (k + 1), ((k.choose j * (a + j).choose j : ℕ) : ℝ) *
      (b.ascFactorial (k + j) / (m + 1).ascFactorial (k + j)) ≤
      3 ^ k * ((a : ℝ) + 2 * b) ^ k * (b.ascFactorial k / (m + 1).ascFactorial k) ^ 2 := by
  have hQ : (0 : ℝ) < ((m + 1).ascFactorial k : ℕ) := by exact_mod_cast Nat.ascFactorial_pos m k
  set P : ℝ := ((b.ascFactorial k : ℕ) : ℝ) with hP
  set Q : ℝ := (((m + 1).ascFactorial k : ℕ) : ℝ) with hQd
  have hP0 : 0 ≤ P := Nat.cast_nonneg _
  have h1 : ∀ j ∈ range (k + 1), ((k.choose j * (a + j).choose j : ℕ) : ℝ) *
      (b.ascFactorial (k + j) / (m + 1).ascFactorial (k + j)) ≤
      ((k.choose j * (b + 2 * k - 1).choose j : ℕ) : ℝ) * (((a : ℝ) + 2 * b) ^ k * P / Q ^ 2) := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    rw [← Nat.ascFactorial_mul_ascFactorial b k j, ← Nat.ascFactorial_mul_ascFactorial (m + 1) k j]
    have h2 : (((a + j).choose j : ℕ) : ℝ) * ((b + k).ascFactorial j : ℕ) * Q ≤
        ((b + 2 * k - 1).choose j : ℕ) * ((a : ℝ) + 2 * b) ^ k * ((m + 1 + k).ascFactorial j : ℕ) := by
      rw [hQd]; exact_mod_cast alg_term (by omega : j ≤ k) hk hm
    have hQ' : (0 : ℝ) < ((m + 1 + k).ascFactorial j : ℕ) := by
      have := Nat.ascFactorial_pos (m + k) j
      have e : m + 1 + k = m + k + 1 := by omega
      rw [e]; exact_mod_cast this
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc, ← hP, ← hQd]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hP0 hQ.le)
    linarith [h3]
  have h4 := Finset.sum_le_sum h1
  rw [← Finset.sum_mul, ← Nat.cast_sum, vandermonde] at h4
  have h5 : k ! * (b + 2 * k - 1 + k).choose k ≤ 3 ^ k * b.ascFactorial k := by
    have e : b + 2 * k - 1 + k = b + 2 * k + k - 1 := by omega
    rw [e, ← Nat.ascFactorial_eq_factorial_mul_choose']
    exact asc_three hk.le k
  have h5' : (k ! : ℝ) * ((b + 2 * k - 1 + k).choose k : ℕ) ≤ 3 ^ k * P := by
    rw [hP]; exact_mod_cast h5
  calc _ ≤ (k ! : ℝ) * (((b + 2 * k - 1 + k).choose k : ℕ) * (((a : ℝ) + 2 * b) ^ k * P / Q ^ 2)) := by
        gcongr
    _ = ((k ! : ℝ) * ((b + 2 * k - 1 + k).choose k : ℕ)) * (((a : ℝ) + 2 * b) ^ k * P / Q ^ 2) := by
        ring
    _ ≤ (3 ^ k * P) * (((a : ℝ) + 2 * b) ^ k * P / Q ^ 2) := by gcongr
    _ = _ := by rw [div_pow]; ring

/-! ### The pairs with few points before `z` -/

lemma desc_mul_pow_le {r n c : ℕ} (h : r * c ≤ n) (hc : 1 ≤ c) (b : ℕ) :
    r.descFactorial b * c ^ b ≤ n.descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
    have h1 : (r - b) * c ≤ n - b := by
      rw [Nat.sub_mul]
      have : b ≤ b * c := Nat.le_mul_of_pos_right b hc
      omega
    calc (r - b) * r.descFactorial b * (c ^ b * c) = ((r - b) * c) * (r.descFactorial b * c ^ b) := by
          ring
      _ ≤ _ := Nat.mul_le_mul h1 ih

lemma choose_mul_pow_le {r n c : ℕ} (h : r * c ≤ n) (hc : 1 ≤ c) (b : ℕ) :
    r.choose b * c ^ b ≤ n.choose b := by
  have h1 := desc_mul_pow_le h hc b
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc] at h1
  exact Nat.le_of_mul_le_mul_left h1 (Nat.factorial_pos b)

lemma two_choose_le {a b m : ℕ} (hb : 2 ≤ b) (hab : b ≤ a) (hm : m ≤ a + b) :
    2 * m.choose b ≤ (2 * a + 1) ^ b := by
  calc 2 * m.choose b ≤ b ! * m.choose b :=
        Nat.mul_le_mul_right _ (hb.trans (Nat.self_le_factorial b))
    _ = m.descFactorial b := (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
    _ ≤ m ^ b := Nat.descFactorial_le_pow _ _
    _ ≤ _ := Nat.pow_le_pow_left (by omega) b

/-- The weight `b om(s+b-1)` of a set `Z` with `s` elements. -/
noncomputable def rho (b n s : ℕ) : ℝ := b * om n (s + (b - 1))

lemma rho_nonneg (b n s : ℕ) : 0 ≤ rho b n s := mul_nonneg (Nat.cast_nonneg _) (om_nonneg _ _)

/-- The condition `n ≤ (2a+1)(#Y+1)` for `#Y = s + b - 1`. -/
def Rk (a b n s : ℕ) : Prop := n ≤ (2 * a + 1) * (s + (b - 1) + 1)

instance (a b n s : ℕ) : Decidable (Rk a b n s) := by unfold Rk; infer_instance

lemma choose_mul_rho_le {c n t al s : ℕ} (hn : n = t + (c + 1) + al) (hs : s ≤ al) :
    (al.choose s : ℝ) * rho (c + 1) n s ≤ ((s + c).choose c : ℕ) / (n.choose (c + 1) : ℕ) := by
  have h1 : al.choose s ≤ (t + al).choose s := Nat.choose_le_choose s (by omega)
  have h2 : (t + al).choose s * s ! * (t + al - s)! = (t + al)! :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h3 : n.choose (c + 1) * (c + 1)! * (t + al)! = n ! := by
    have := Nat.choose_mul_factorial_mul_factorial (n := n) (k := c + 1) (by omega)
    have e : n - (c + 1) = t + al := by omega
    rwa [e] at this
  have h4 : (s + c).choose c * c ! * s ! = (s + c)! := by
    have := Nat.choose_mul_factorial_mul_factorial (n := s + c) (k := c) (by omega)
    rwa [Nat.add_sub_cancel] at this
  have e : n - (s + (c + 1 - 1)) - 1 = t + al - s := by omega
  have hC : (0 : ℝ) < (n.choose (c + 1) : ℕ) := by
    exact_mod_cast Nat.choose_pos (n := n) (k := c + 1) (by omega)
  have hF : (0 : ℝ) < (n ! : ℕ) := by exact_mod_cast Nat.factorial_pos n
  rw [rho, om, e, Nat.add_sub_cancel, le_div_iff₀ hC, ← mul_div_assoc, ← mul_div_assoc,
    div_mul_eq_mul_div, div_le_iff₀ hF]
  have key : al.choose s * ((c + 1) * ((s + c)! * (t + al - s)!)) * n.choose (c + 1) ≤
      (s + c).choose c * n ! := by
    calc al.choose s * ((c + 1) * ((s + c)! * (t + al - s)!)) * n.choose (c + 1)
        ≤ (t + al).choose s * ((c + 1) * ((s + c)! * (t + al - s)!)) * n.choose (c + 1) := by gcongr
      _ = (s + c).choose c * (n.choose (c + 1) * ((c + 1) * c !) *
            ((t + al).choose s * s ! * (t + al - s)!)) := by rw [← h4]; ring
      _ = _ := by rw [h2, ← Nat.factorial_succ, h3]
  exact_mod_cast key

variable {ι α : Type*} [Fintype ι] [DecidableEq α] {A B : ι → Finset α} {a b : ℕ}

/-- The sets `Z` that do not satisfy the rank condition have at most half of the weight. -/
lemma sum_not_rank_le (h : IsISP A B) (hAV : ∀ i, A i ⊆ vset B) (hA : ∀ i, #(A i) ≤ a)
    (hB : ∀ i, #(B i) = b) (hb : 2 ≤ b) (hab : b ≤ a) (i : ι) :
    ∑ Z ∈ (out A B i).powerset, (if Rk a b #(vset B) #Z then 0 else rho b #(vset B) #Z) ≤
      wt A b i / 2 := by
  have hn := card_vset h hAV hB i
  rw [Finset.sum_powerset_apply_card (fun s => if Rk a b #(vset B) s then 0 else rho b #(vset B) s)]
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  set n := #(vset B)
  set al := #(out A B i)
  set r := (n - 1) / (2 * a + 1) with hr
  have hrn : r * (2 * a + 1) ≤ n := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hC : (0 : ℝ) < (n.choose (c + 1) : ℕ) := by
    exact_mod_cast Nat.choose_pos (n := n) (k := c + 1) (by omega)
  have h1 : ∑ s ∈ range (al + 1), al.choose s • (if Rk a (c + 1) n s then 0 else rho (c + 1) n s) ≤
      ∑ s ∈ range (al + 1) with ¬ Rk a (c + 1) n s,
        (((s + c).choose c : ℕ) : ℝ) / (n.choose (c + 1) : ℕ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun s hs => ?_
    have hs := Finset.mem_range.1 hs
    by_cases hR : Rk a (c + 1) n s
    · simp [hR]
    · rw [ite_eq_right hR, ite_eq_left hR, nsmul_eq_mul]
      exact choose_mul_rho_le hn (by omega)
  refine h1.trans ?_
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have h2 : ∑ s ∈ range (al + 1) with ¬ Rk a (c + 1) n s, (s + c).choose c ≤ r.choose (c + 1) := by
    have h3 : ∀ s, ¬ Rk a (c + 1) n s → s + c + 1 ≤ r := by
      intro s hs
      unfold Rk at hs
      rw [hr, Nat.le_div_iff_mul_le (by omega), mul_comm]
      have e : s + (c + 1 - 1) + 1 = s + c + 1 := by omega
      rw [e] at hs
      omega
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [Finset.filter_eq_empty_iff.2 fun s _ hs => by have := h3 s hs; omega]
      simp
    · have h4 := Nat.sum_Icc_choose (r - 1) c
      have e : r - 1 + 1 = r := by omega
      rw [e] at h4
      rw [← h4, ← Finset.sum_image (s := (range (al + 1)).filter fun s => ¬ Rk a (c + 1) n s)
        (g := fun s => s + c) (f := fun m => m.choose c) fun x _ y _ hxy => by simpa using hxy]
      refine Finset.sum_le_sum_of_subset fun m hm => ?_
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hm
      have := h3 s (Finset.mem_filter.1 hs).2
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have h5 : #(A i) + (c + 1) ≤ a + (c + 1) := Nat.add_le_add_right (hA i) _
  have h6 := two_choose_le hb hab h5
  have h7 := choose_mul_pow_le hrn (by omega) (c + 1)
  have h8 : (∑ s ∈ range (al + 1) with ¬ Rk a (c + 1) n s, (s + c).choose c) *
      (2 * (#(A i) + (c + 1)).choose (c + 1)) ≤ n.choose (c + 1) :=
    (Nat.mul_le_mul h2 h6).trans h7
  have hC' : (0 : ℝ) < ((#(A i) + (c + 1)).choose (c + 1) : ℕ) := by
    exact_mod_cast Nat.choose_pos (n := #(A i) + (c + 1)) (k := c + 1) (by omega)
  rw [wt, div_div, div_le_div_iff₀ hC (by positivity), one_mul]
  have h9 : ((∑ s ∈ range (al + 1) with ¬ Rk a (c + 1) n s, (s + c).choose c : ℕ) : ℝ) *
      (2 * ((#(A i) + (c + 1)).choose (c + 1) : ℕ)) ≤ (n.choose (c + 1) : ℕ) := by exact_mod_cast h8
  linarith

/-! ### First moment -/

/-- Averaging: the sum over the supersets of `K` depends only on `#K`. -/
lemma choose_mul_sum_superset {S K : Finset α} (hK : K ⊆ S) (g : ℕ → ℝ) :
    ((#S).choose #K : ℝ) * ∑ Z ∈ S.powerset with K ⊆ Z, g #Z =
      ∑ Z ∈ S.powerset, ((#Z).choose #K : ℝ) * g #Z := by
  have h1 : ∀ K' ∈ S.powersetCard #K, ∑ Z ∈ S.powerset with K' ⊆ Z, g #Z =
      ∑ Z ∈ S.powerset with K ⊆ Z, g #Z := by
    intro K' hK'
    obtain ⟨hK', hc⟩ := Finset.mem_powersetCard.1 hK'
    rw [sum_superset_card hK, sum_superset_card hK', hc,
      Finset.sum_powerset_apply_card (fun s => g (s + #K)),
      Finset.sum_powerset_apply_card (fun s => g (s + #K)),
      Finset.card_sdiff_of_subset hK, Finset.card_sdiff_of_subset hK', hc]
  have h2 := Finset.sum_congr rfl h1
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul] at h2
  rw [← h2]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Z hZ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  rw [← Finset.card_powersetCard]
  congr 1
  ext K'
  rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powersetCard]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (Finset.mem_powerset.1 hZ), h.2⟩, h.1⟩⟩

/-- For every `K ⊆ out A B i` the sets `Z ⊇ K` with the rank condition have at least half of the weight
of all sets `Z ⊇ K`. -/
lemma half_le_rank (h : IsISP A B) (hAV : ∀ i, A i ⊆ vset B) (hA : ∀ i, #(A i) ≤ a)
    (hB : ∀ i, #(B i) = b) (hb : 2 ≤ b) (hab : b ≤ a) {i : ι} {K : Finset α}
    (hK : K ⊆ out A B i) :
    ∑ Z ∈ (out A B i).powerset with K ⊆ Z, rho b #(vset B) #Z ≤
      2 * ∑ Z ∈ (out A B i).powerset with K ⊆ Z,
        if Rk a b #(vset B) #Z then rho b #(vset B) #Z else 0 := by
  set n := #(vset B)
  set S := out A B i
  let g1 : ℕ → ℝ := fun s => if Rk a b n s then rho b n s else 0
  let g2 : ℕ → ℝ := fun s => if Rk a b n s then 0 else rho b n s
  have hg1 : ∀ s, 0 ≤ g1 s := fun s => by
    simp only [g1]; split_ifs; exacts [rho_nonneg _ _ _, le_rfl]
  have hg2 : ∀ s, 0 ≤ g2 s := fun s => by
    simp only [g2]; split_ifs; exacts [le_rfl, rho_nonneg _ _ _]
  have hg : ∀ s, rho b n s = g1 s + g2 s := fun s => by
    simp only [g1, g2]; split_ifs <;> simp
  have htot : ∑ Z ∈ S.powerset, g1 #Z + ∑ Z ∈ S.powerset, g2 #Z = wt A b i := by
    rw [← Finset.sum_add_distrib, ← sum_good_om h hAV hB (by omega) i,
      sum_good h hB i (fun s => om n s), Finset.mul_sum]
    exact Finset.sum_congr rfl fun Z _ => (hg _).symm
  have h2 : ∑ Z ∈ S.powerset, g2 #Z ≤ wt A b i / 2 := sum_not_rank_le h hAV hA hB hb hab i
  have h12 : ∑ Z ∈ S.powerset, g2 #Z ≤ ∑ Z ∈ S.powerset, g1 #Z := by linarith
  -- the threshold
  have hex : ∃ s, Rk a b n s := ⟨n, by unfold Rk; nlinarith⟩
  set s0 := Nat.find hex with hs0
  have hlt : ∀ s, ¬ Rk a b n s → s < s0 := by
    intro s hs
    by_contra hc
    have h3 := Nat.find_spec hex
    rw [← hs0] at h3
    refine hs ?_
    unfold Rk at h3 ⊢
    exact h3.trans (Nat.mul_le_mul_left _ (by omega))
  have hge : ∀ s, Rk a b n s → s0 ≤ s := fun s hs => Nat.find_min' hex hs
  have h3 : ∑ Z ∈ S.powerset, ((#Z).choose #K : ℝ) * g2 #Z ≤
      ∑ Z ∈ S.powerset, ((#Z).choose #K : ℝ) * g1 #Z := by
    calc ∑ Z ∈ S.powerset, ((#Z).choose #K : ℝ) * g2 #Z
        ≤ ∑ Z ∈ S.powerset, (s0.choose #K : ℝ) * g2 #Z := by
          refine Finset.sum_le_sum fun Z _ => ?_
          by_cases hR : Rk a b n #Z
          · simp [g2, hR]
          · have := Nat.choose_le_choose #K (hlt _ hR).le
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) (hg2 _)
      _ = (s0.choose #K : ℝ) * ∑ Z ∈ S.powerset, g2 #Z := by rw [Finset.mul_sum]
      _ ≤ (s0.choose #K : ℝ) * ∑ Z ∈ S.powerset, g1 #Z := by gcongr
      _ = ∑ Z ∈ S.powerset, (s0.choose #K : ℝ) * g1 #Z := by rw [Finset.mul_sum]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun Z _ => ?_
          by_cases hR : Rk a b n #Z
          · have := Nat.choose_le_choose #K (hge _ hR)
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) (hg1 _)
          · simp [g1, hR]
  rw [← choose_mul_sum_superset hK g1, ← choose_mul_sum_superset hK g2] at h3
  have hC : (0 : ℝ) < ((#S).choose #K : ℕ) := by
    exact_mod_cast Nat.choose_pos (Finset.card_le_card hK)
  have h4 := le_of_mul_le_mul_left h3 hC
  rw [Finset.sum_congr rfl fun Z _ => hg #Z, Finset.sum_add_distrib]
  change _ ≤ 2 * ∑ Z ∈ S.powerset with K ⊆ Z, g1 #Z
  linarith

/-! ### Second moment -/

open Classical in
/-- The sets `K ⊆ out A B i` with `k` elements for which `D ∪ Q ∪ K` is one of the sets `B f`. -/
noncomputable def fam (A B : ι → Finset α) (i : ι) (D Q : Finset α) (k : ℕ) : Finset (Finset α) :=
  ((out A B i).powersetCard k).filter fun K => ∃ f, B f = D ∪ Q ∪ K

lemma mem_fam {i : ι} {D Q K : Finset α} {k : ℕ} :
    K ∈ fam A B i D Q k ↔ K ⊆ out A B i ∧ #K = k ∧ ∃ f, B f = D ∪ Q ∪ K := by
  simp [fam, Finset.mem_powersetCard, and_assoc]

open Classical in
/-- At most `C(a+j,j)` sets `B f` contain a given set with `b - j` elements. -/
lemma card_containing_le (h : IsISP A B) (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = b)
    {C : Finset α} {j : ℕ} (hC : #C + j = b) :
    #(univ.filter fun f => C ⊆ B f) ≤ (a + j).choose j := by
  let A' : {f // C ⊆ B f} → Finset α := fun f => A f.1
  let B' : {f // C ⊆ B f} → Finset α := fun f => B f.1 \ C
  have h' : IsISP A' B' := by
    intro f g
    rw [← Subtype.coe_inj, ← h f.1 g.1, Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro H x hx hxg
      refine H hx (Finset.mem_sdiff.2 ⟨hxg, fun hxC => h.notMem_B hx (f.2 hxC)⟩)
    · intro H x hx hxg
      exact H hx (Finset.mem_sdiff.1 hxg).1
  have h1 := card_le_choose (a := a) (b := j) h' (fun f => hA f.1) fun f => by
    change #(B f.1 \ C) = j
    rw [Finset.card_sdiff_of_subset f.2, hB]; omega
  rwa [Fintype.card_subtype] at h1

/-- For given `K` there are at most `C(k,j) C(a+j,j)` sets `K'` in the family with `#(K' ∖ K) = j`. -/
lemma card_fam_le (h : IsISP A B) (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = b) {i : ι}
    {D Q K : Finset α} {k j : ℕ} (hD : D ⊆ A i) (hQ : Q ⊆ B i) (hk : #D + #Q + k = b) (hj : j ≤ k)
    (hK : K ∈ fam A B i D Q k) :
    #((fam A B i D Q k).filter fun K' => #(K' \ K) = j) ≤ k.choose j * (a + j).choose j := by
  classical
  obtain ⟨hKo, hKc, -⟩ := mem_fam.1 hK
  have hDQ : Disjoint D Q := Finset.disjoint_of_subset_left hD
    (Finset.disjoint_of_subset_right hQ (h.disj i))
  have hdo : ∀ {K' : Finset α}, K' ⊆ out A B i → Disjoint (D ∪ Q) K' := by
    intro K' hK'
    rw [Finset.disjoint_left]
    intro x hx hxK
    have h1 := mem_out.1 (hK' hxK)
    rcases Finset.mem_union.1 hx with hx | hx
    · exact h1.2.1 (hD hx)
    · exact h1.2.2 (hQ hx)
  have h1 : (fam A B i D Q k).filter (fun K' => #(K' \ K) = j) ⊆
      (K.powersetCard (k - j)).biUnion fun K0 => (fam A B i D Q k).filter fun K' => K0 ⊆ K' := by
    intro K' hK'
    obtain ⟨hK', hc⟩ := Finset.mem_filter.1 hK'
    refine Finset.mem_biUnion.2 ⟨K' ∩ K, Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, ?_⟩,
      Finset.mem_filter.2 ⟨hK', Finset.inter_subset_left⟩⟩
    have := Finset.card_sdiff_add_card_inter K' K
    have := (mem_fam.1 hK').2.1
    omega
  refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le_card_mul _ _
    ((a + j).choose j) fun K0 hK0 => ?_).trans ?_)
  · obtain ⟨hK0, hc0⟩ := Finset.mem_powersetCard.1 hK0
    have hcard : #(D ∪ Q ∪ K0) + j = b := by
      rw [Finset.card_union_of_disjoint (hdo (hK0.trans hKo)), Finset.card_union_of_disjoint hDQ]
      omega
    refine le_trans ?_ (card_containing_le h hA hB hcard)
    refine Finset.card_le_card_of_forall_subsingleton (fun K' f => B f = D ∪ Q ∪ K') ?_ ?_
    · intro K' hK'
      obtain ⟨hK', hs⟩ := Finset.mem_filter.1 hK'
      obtain ⟨-, -, f, hf⟩ := mem_fam.1 hK'
      exact ⟨f, Finset.mem_filter.2 ⟨mem_univ _, hf ▸ Finset.union_subset_union_right hs⟩, hf⟩
    · rintro f - K1 ⟨h1, e1⟩ K2 ⟨h2, e2⟩
      have h1 := hdo (mem_fam.1 (Finset.mem_filter.1 h1).1).1
      have h2 := hdo (mem_fam.1 (Finset.mem_filter.1 h2).1).1
      have e1 : B f = D ∪ Q ∪ K1 := e1
      have e2 : B f = D ∪ Q ∪ K2 := e2
      rw [← Finset.union_sdiff_cancel_left h1, ← e1, e2, Finset.union_sdiff_cancel_left h2]
  · rw [Finset.card_powersetCard, hKc, Nat.choose_symm hj]

/-- The weight of the pairs `(Y,z)` for which `D` is an active set, good for `i`, with the rank condition. -/
noncomputable def Lact (A B : ι → Finset α) (a : ℕ) (i : ι) (D : Finset α) : ℝ :=
  ∑ p ∈ pairs B (fun Y z => Act A B i Y z D ∧ #(vset B) ≤ (2 * a + 1) * (#Y + 1)), om #(vset B) #p.1

lemma Lact_nonneg (A B : ι → Finset α) (a : ℕ) (i : ι) (D : Finset α) : 0 ≤ Lact A B a i D :=
  Finset.sum_nonneg fun _ _ => om_nonneg _ _

open Classical in
/-- It is enough to look at the sets `Z` that contain a set of the family. -/
lemma two_mul_le_Lact (h : IsISP A B) (hB : ∀ i, #(B i) = b) {i : ι}
    {D Q : Finset α} {k : ℕ} (hD : D ⊆ A i) (hD0 : D.Nonempty) (hQ : Q ⊆ B i)
    (hk : #D + #Q + k = b) (hk1 : 1 ≤ k) :
    2 * ∑ Z ∈ (out A B i).powerset with
      Rk a b #(vset B) #Z ∧ ∃ K ∈ fam A B i D Q k, K ⊆ Z, om #(vset B) (#Z + (b - 1)) ≤
        Lact A B a i D := by
  set G := (out A B i).powerset.filter fun Z =>
    Rk a b #(vset B) #Z ∧ ∃ K ∈ fam A B i D Q k, K ⊆ Z with hG
  have hd := Finset.card_pos.2 hD0
  have h2 : 2 ≤ #(B i \ Q) := by rw [Finset.card_sdiff_of_subset hQ, hB]; omega
  have h1 : 2 * ∑ Z ∈ G, om #(vset B) (#Z + (b - 1)) ≤
      ∑ q ∈ G ×ˢ (B i \ Q), om #(vset B) (#q.1 + (b - 1)) := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun Z _ => ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (om_nonneg _ _)
  have hinj : Set.InjOn (fun q : Finset α × α => (q.1 ∪ (B i).erase q.2, q.2))
      (↑(G ×ˢ (B i \ Q)) : Set (Finset α × α)) := by
    have key : ∀ Z ∈ G, ∀ z, (Z ∪ (B i).erase z) \ B i = Z := by
      intro Z hZ z
      have hZ := Finset.mem_powerset.1 (Finset.mem_filter.1 hZ).1
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · exact absurd h1.2 h2
      · intro hx; exact ⟨Or.inl hx, (mem_out.1 (hZ hx)).2.2⟩
    rintro ⟨Z, z⟩ hq ⟨Z', z'⟩ hq' he
    have hq := (Finset.mem_product.1 (Finset.mem_coe.1 hq)).1
    have hq' := (Finset.mem_product.1 (Finset.mem_coe.1 hq')).1
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    have e1 : Z ∪ (B i).erase z = Z' ∪ (B i).erase z' := e1
    refine Prod.ext ?_ e2
    rw [← key Z hq z, e1]
    exact key Z' hq' z'
  refine h1.trans ?_
  have h3 : ∑ q ∈ G ×ˢ (B i \ Q), om #(vset B) (#q.1 + (b - 1)) =
      ∑ p ∈ (G ×ˢ (B i \ Q)).image (fun q => (q.1 ∪ (B i).erase q.2, q.2)), om #(vset B) #p.1 := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
    change _ = om _ #(q.1 ∪ (B i).erase q.2)
    rw [card_good_mk (hB i) (Finset.mem_powerset.1 (Finset.mem_filter.1 hq1).1)
      (Finset.mem_sdiff.1 hq2).1]
  rw [h3]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => om_nonneg _ _
  obtain ⟨⟨Z, z⟩, hq, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨hZ, hz⟩ := Finset.mem_product.1 hq
  obtain ⟨hZ, hR, K, hK, hKZ⟩ := Finset.mem_filter.1 hZ
  have hZ := Finset.mem_powerset.1 hZ
  obtain ⟨hzB, hzQ⟩ := Finset.mem_sdiff.1 hz
  have hzB : z ∈ B i := hzB
  have hzQ : z ∉ Q := hzQ
  obtain ⟨hKo, hKc, f, hf⟩ := mem_fam.1 hK
  have g := good_mk h hZ hzB
  have hBf : ∀ x, x ∈ B f ↔ x ∈ D ∨ x ∈ Q ∨ x ∈ K := fun x => by
    rw [hf, Finset.mem_union, Finset.mem_union, or_assoc]
  refine mem_pairs.2 ⟨g.sub, subset_vset B i hzB, ⟨g, hD0, f, ?_, ?_, ?_, ?_⟩, ?_⟩
  · ext x
    rw [Finset.mem_inter, hBf]
    constructor
    · rintro ⟨h1 | h1 | h1, h2⟩
      · exact h1
      · exact absurd h2 (h.notMem_A (hQ h1))
      · exact absurd h2 (mem_out.1 (hKo h1)).2.1
    · intro hx; exact ⟨Or.inl hx, hD hx⟩
  · change z ∉ B f
    rw [hBf, not_or, not_or]
    exact ⟨fun h1 => h.notMem_A hzB (hD h1), hzQ, fun h1 => (mem_out.1 (hKo h1)).2.2 hzB⟩
  · obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < #K)
    exact ⟨x, Finset.mem_inter.2 ⟨(hBf x).2 (Or.inr (Or.inr hx)), hKo hx⟩⟩
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.1 hx
    obtain ⟨-, hxA, hxB⟩ := mem_out.1 hx2
    rcases (hBf x).1 hx1 with h1 | h1 | h1
    · exact absurd (hD h1) hxA
    · exact absurd (hQ h1) hxB
    · exact Finset.mem_union_left _ (hKZ h1)
  · change _ ≤ (2 * a + 1) * (#(Z ∪ (B i).erase z) + 1)
    rw [card_good_mk (hB i) hZ hzB]
    exact hR

open Classical in
/-- (5) **The lower count.** -/
theorem lower (h : IsISP A B) (hAV : ∀ i, A i ⊆ vset B) (hA : ∀ i, #(A i) ≤ a)
    (hB : ∀ i, #(B i) = b) (hb : 2 ≤ b) (hab : b ≤ a) {i : ι} {D Q : Finset α} {k : ℕ}
    (hD : D ⊆ A i) (hD0 : D.Nonempty) (hQ : Q ⊆ B i) (hk : #D + #Q + k = b) (hk1 : 1 ≤ k) :
    (k ! : ℝ) * #(fam A B i D Q k) * wt A b i ≤
      2 * b * 3 ^ k * ((a : ℝ) + 2 * b) ^ k * Lact A B a i D := by
  set F := fam A B i D Q k with hF
  set S := out A B i with hS
  set n := #(vset B) with hn
  set m := #(A i) + b with hm
  set p := wt A b i with hp
  have hp0 : 0 < p := wt_pos A b i
  have hd := Finset.card_pos.2 hD0
  let W : Finset α → ℝ := fun Z => #(F.filter fun K => K ⊆ Z)
  let E : ℕ → ℝ := fun l => p * (b.ascFactorial l / (m + 1).ascFactorial l)
  have hE0 : ∀ l, 0 < E l := by
    intro l
    obtain ⟨c, hc⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have h1 := Nat.ascFactorial_pos c l
    have h2 := Nat.ascFactorial_pos m l
    simp only [E]
    rw [← hc] at h1
    positivity
  have hEsum : ∀ K ⊆ S, ∑ Z ∈ S.powerset with K ⊆ Z, rho b n #Z = E #K := fun K hK =>
    sum_supersets h hAV hB (by omega) hK
  have hFS : ∀ K ∈ F, K ⊆ S := fun K hK => (mem_fam.1 hK).1
  have hFc : ∀ K ∈ F, #K = k := fun K hK => (mem_fam.1 hK).2.1
  have hW : ∀ Z, W Z = ∑ K ∈ F, if K ⊆ Z then (1 : ℝ) else 0 := fun Z => by
    simp only [W]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  set G := S.powerset.filter fun Z => Rk a b n #Z ∧ ∃ K ∈ F, K ⊆ Z with hG
  set R := ∑ Z ∈ G, rho b n #Z with hR
  -- first moment
  have hT1 : (#F : ℝ) * E k ≤ 2 * ∑ Z ∈ G, rho b n #Z * W Z := by
    have h1 : ∑ Z ∈ G, rho b n #Z * W Z =
        ∑ Z ∈ S.powerset, (if Rk a b n #Z then rho b n #Z else 0) * W Z := by
      rw [hG, Finset.sum_filter]
      refine Finset.sum_congr rfl fun Z _ => ?_
      by_cases h1 : Rk a b n #Z
      · by_cases h2 : ∃ K ∈ F, K ⊆ Z
        · simp [h1, h2]
        · have : W Z = 0 := by
            simp only [W]
            rw [Finset.filter_eq_empty_iff.2 fun K hK hKZ => h2 ⟨K, hK, hKZ⟩]
            simp
          rw [this]; simp
      · simp [h1]
    have h2 : ∑ Z ∈ S.powerset, (if Rk a b n #Z then rho b n #Z else 0) * W Z =
        ∑ K ∈ F, ∑ Z ∈ S.powerset with K ⊆ Z, if Rk a b n #Z then rho b n #Z else 0 := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Z _ => ?_
      rw [hW, Finset.mul_sum]
      exact Finset.sum_congr rfl fun K _ => by by_cases h : K ⊆ Z <;> simp [h]
    rw [h1, h2, Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun K hK => ?_
    rw [← hFc K hK, ← hEsum K (hFS K hK)]
    exact half_le_rank h hAV hA hB hb hab (hFS K hK)
  -- second moment
  set U := ∑ j ∈ range (k + 1), ((k.choose j * (a + j).choose j : ℕ) : ℝ) * E (k + j) with hU
  have hT2 : ∑ Z ∈ S.powerset, rho b n #Z * W Z ^ 2 ≤ #F * U := by
    have h1 : ∑ Z ∈ S.powerset, rho b n #Z * W Z ^ 2 =
        ∑ K ∈ F, ∑ K' ∈ F, E (k + #(K' \ K)) := by
      have h2 : ∀ K ∈ F, ∀ K' ∈ F, E (k + #(K' \ K)) =
          ∑ Z ∈ S.powerset, rho b n #Z * ((if K ⊆ Z then 1 else 0) * if K' ⊆ Z then 1 else 0) := by
        intro K hK K' hK'
        have e : #(K ∪ K') = k + #(K' \ K) := by
          rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint
            Finset.disjoint_sdiff, hFc K hK]
        rw [← e, ← hEsum _ (Finset.union_subset (hFS K hK) (hFS K' hK')), Finset.sum_filter]
        refine Finset.sum_congr rfl fun Z _ => ?_
        by_cases h3 : K ⊆ Z <;> by_cases h4 : K' ⊆ Z <;> simp [Finset.union_subset_iff, h3, h4]
      rw [Finset.sum_congr rfl fun K hK => Finset.sum_congr rfl fun K' hK' => h2 K hK K' hK',
        Finset.sum_congr rfl fun K _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun Z _ => ?_
      rw [sq, hW, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun K _ => by rw [Finset.mul_sum]
    rw [h1, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun K hK => ?_
    have h3 : ∀ K' ∈ F, #(K' \ K) ∈ range (k + 1) := fun K' hK' => by
      have := Finset.card_le_card (Finset.sdiff_subset (s := K') (t := K))
      rw [hFc K' hK'] at this
      exact Finset.mem_range.2 (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to h3]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.sum_congr rfl fun K' hK' => by rw [(Finset.mem_filter.1 hK').2], Finset.sum_const,
      nsmul_eq_mul]
    have hj := Finset.mem_range.1 hj
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (card_fam_le h hA hB hD hQ hk (by omega) hK)) (hE0 _).le
  -- Cauchy–Schwarz
  have hCS : (∑ Z ∈ G, rho b n #Z * W Z) ^ 2 ≤ R * (#F * U) := by
    have h1 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul G (r := fun Z => rho b n #Z * W Z)
      (f := fun Z => rho b n #Z) (g := fun Z => rho b n #Z * W Z ^ 2) (fun Z _ => rho_nonneg _ _ _)
      (fun Z _ => mul_nonneg (rho_nonneg _ _ _) (sq_nonneg _)) (fun Z _ => le_of_eq (by ring))
    refine h1.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hT2)
      (Finset.sum_nonneg fun Z _ => rho_nonneg _ _ _))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun Z _ _ => mul_nonneg (rho_nonneg _ _ _) (sq_nonneg _)
  -- the algebra
  have hm' : m ≤ a + b := Nat.add_le_add_right (hA i) b
  have halg := alg_sum (a := a) (by omega : k < b) hm'
  have hU' : (k ! : ℝ) * p * U ≤ 3 ^ k * ((a : ℝ) + 2 * b) ^ k * E k ^ 2 := by
    have e : U = p * ∑ j ∈ range (k + 1), ((k.choose j * (a + j).choose j : ℕ) : ℝ) *
        (b.ascFactorial (k + j) / (m + 1).ascFactorial (k + j)) := by
      rw [hU, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [E]; ring
    have h1 := mul_le_mul_of_nonneg_left halg (sq_nonneg p)
    rw [e]
    simp only [E]
    refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_)) <;> ring
  have hU0 : 0 < U := by
    refine Finset.sum_pos (fun j hj => ?_) ⟨0, by simp⟩
    have hj := Finset.mem_range.1 hj
    have h1 := Nat.choose_pos (n := k) (k := j) (by omega)
    have h2 := Nat.choose_pos (n := a + j) (k := j) (by omega)
    exact mul_pos (by exact_mod_cast Nat.mul_pos h1 h2) (hE0 _)
  have hR' : 2 * R ≤ b * Lact A B a i D := by
    have h1 := two_mul_le_Lact (a := a) h hB hD hD0 hQ hk hk1
    have h2 : R = b * ∑ Z ∈ G, om n (#Z + (b - 1)) := by rw [hR, Finset.mul_sum]; rfl
    rw [h2]
    calc 2 * (b * ∑ Z ∈ G, om n (#Z + (b - 1))) = b * (2 * ∑ Z ∈ G, om n (#Z + (b - 1))) := by ring
      _ ≤ _ := by gcongr
  set X : ℝ := 3 ^ k * ((a : ℝ) + 2 * b) ^ k with hX
  have hX0 : 0 < X := by positivity
  have hF0 : (0 : ℝ) ≤ #F := Nat.cast_nonneg _
  have hmain : (k ! : ℝ) * #F * p ≤ 4 * X * R := by
    rcases hF0.eq_or_lt with h0 | h0
    · rw [← h0]
      have : 0 ≤ R := Finset.sum_nonneg fun Z _ => rho_nonneg _ _ _
      simp only [mul_zero, zero_mul]; positivity
    · have h1 : (#F : ℝ) * E k ^ 2 ≤ 4 * R * U := by
        refine le_of_mul_le_mul_left ?_ h0
        have h2 : ((#F : ℝ) * E k) ^ 2 ≤ (2 * ∑ Z ∈ G, rho b n #Z * W Z) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hF0 (hE0 k).le) hT1 2
        calc (#F : ℝ) * (#F * E k ^ 2) = ((#F : ℝ) * E k) ^ 2 := by ring
          _ ≤ (2 * ∑ Z ∈ G, rho b n #Z * W Z) ^ 2 := h2
          _ = 4 * (∑ Z ∈ G, rho b n #Z * W Z) ^ 2 := by ring
          _ ≤ 4 * (R * (#F * U)) := by gcongr
          _ = _ := by ring
      refine le_of_mul_le_mul_right ?_ hU0
      calc (k ! : ℝ) * #F * p * U = #F * ((k ! : ℝ) * p * U) := by ring
        _ ≤ #F * (X * E k ^ 2) := by gcongr
        _ = X * (#F * E k ^ 2) := by ring
        _ ≤ X * (4 * R * U) := by gcongr
        _ = _ := by ring
  calc (k ! : ℝ) * #F * p ≤ 4 * X * R := hmain
    _ = 2 * X * (2 * R) := by ring
    _ ≤ 2 * X * (b * Lact A B a i D) := by gcongr
    _ = _ := by rw [hX]; ring

end TuzaGen
