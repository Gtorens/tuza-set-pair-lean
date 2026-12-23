module

public import Mathlib

/-!
# Tuza's set-pair problem for `b = 2`: definitions

`IsISP A B` says that `A i ∩ B j = ∅` iff `i = j`. `M a` is the maximum over `2 ≤ m ≤ a + 2` of
`f a m = m + C(m,2) (a + 2 - m)`, the size of the ground set in Tuza's construction.
For a system with `|B i| = 2` the pairs `B i` are the edges of a graph; `Adj B` is its adjacency.
-/

@[expose] public section

namespace Tuza

open Finset

variable {ι α : Type*}

/-- `A i ∩ B j = ∅` iff `i = j`. -/
def IsISP (A B : ι → Finset α) : Prop := ∀ i j, Disjoint (A i) (B j) ↔ i = j

/-- The size of the ground set in Tuza's construction with `|X| = m`. -/
def f (a m : ℕ) : ℕ := m + m.choose 2 * (a + 2 - m)

/-- The maximum of `f a m` over `2 ≤ m ≤ a + 2`. -/
def M (a : ℕ) : ℕ := (Finset.Icc 2 (a + 2)).sup (f a)

lemma f_le_M {a m : ℕ} (h2 : 2 ≤ m) (hm : m ≤ a + 2) : f a m ≤ M a :=
  Finset.le_sup (f := f a) (Finset.mem_Icc.2 ⟨h2, hm⟩)

lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

lemma f_lt_succ {a m : ℕ} (h2 : 2 ≤ m) (h : 3 * m ≤ 2 * a + 3) : f a m < f a (m + 1) := by
  obtain ⟨w, rfl⟩ : ∃ w, a = w + m - 1 := ⟨a + 1 - m, by omega⟩
  have hC := two_mul_choose_two m
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have e1 : w + (n + 2) - 1 + 2 - (n + 2) = w + 1 := by omega
  have e2 : w + (n + 2) - 1 + 2 - (n + 2 + 1) = w := by omega
  have e3 : (n + 2 + 1).choose 2 = (n + 2) + (n + 2).choose 2 := by
    rw [Nat.choose_succ_succ' (n + 2) 1]; simp
  have hw : n + 1 ≤ 2 * w := by omega
  simp only [f, e1, e2, e3]
  have : 2 * (n + 2).choose 2 ≤ (n + 2) * (2 * w) := by
    rw [hC]; exact Nat.mul_le_mul_left _ (by omega)
  nlinarith

lemma f_succ_lt {a m : ℕ} (ha : 2 ≤ a) (hm : m ≤ a + 1) (h : 2 * a + 4 ≤ 3 * m) :
    f a (m + 1) < f a m := by
  obtain ⟨w, rfl⟩ : ∃ w, a = w + m - 1 := ⟨a + 1 - m, by omega⟩
  have hC := two_mul_choose_two m
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  have e1 : w + (n + 3) - 1 + 2 - (n + 3) = w + 1 := by omega
  have e2 : w + (n + 3) - 1 + 2 - (n + 3 + 1) = w := by omega
  have e3 : (n + 3 + 1).choose 2 = (n + 3) + (n + 3).choose 2 := by
    rw [Nat.choose_succ_succ' (n + 3) 1]; simp
  have hw : 2 * w + 2 ≤ n + 3 := by omega
  simp only [f, e1, e2, e3]
  have : (n + 3) * (2 * w + 1) ≤ 2 * (n + 3).choose 2 := by
    rw [hC]; exact Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- The size `m* = ⌈(2a+4)/3⌉`. -/
def ms (a : ℕ) : ℕ := (2 * a + 6) / 3

lemma f_lt_ms_of_lt {a m : ℕ} (h2 : 2 ≤ m) (h : m < ms a) : f a m < f a (ms a) := by
  unfold ms at *
  have key : ∀ k, m + 1 ≤ k → k ≤ (2 * a + 6) / 3 → f a m < f a k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; exact f_lt_succ h2 (by omega)
    | succ k hk ih => intro hk'; exact (ih (by omega)).trans (f_lt_succ (by omega) (by omega))
  exact key _ h le_rfl

lemma f_lt_ms_of_gt {a m : ℕ} (ha : 2 ≤ a) (hm : m ≤ a + 2) (h : ms a < m) :
    f a m < f a (ms a) := by
  unfold ms at *
  have key : ∀ k, (2 * a + 6) / 3 + 1 ≤ k → k ≤ a + 2 → f a k < f a ((2 * a + 6) / 3) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; exact f_succ_lt ha (by omega) (by omega)
    | succ k hk ih => intro hk'; exact (f_succ_lt ha (by omega) (by omega)).trans (ih (by omega))
  exact key _ h hm

lemma f_lt_ms {a m : ℕ} (ha : 2 ≤ a) (h2 : 2 ≤ m) (hm : m ≤ a + 2) (h : m ≠ ms a) :
    f a m < f a (ms a) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact f_lt_ms_of_lt h2 h
  · exact f_lt_ms_of_gt ha hm h

lemma ms_mem {a : ℕ} (ha : 2 ≤ a) : 3 ≤ ms a ∧ ms a ≤ a + 1 := by
  unfold ms; omega

lemma M_eq_ms {a : ℕ} (ha : 2 ≤ a) : M a = f a (ms a) := by
  apply le_antisymm
  · refine Finset.sup_le fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    by_cases h : m = ms a
    · rw [h]
    · exact (f_lt_ms ha hm.1 hm.2 h).le
  · have := ms_mem ha
    exact f_le_M (by omega) (by omega)

/-- The maximum is attained at `m = ⌈(2a+4)/3⌉ = (2a+6)/3`. -/
theorem M_eq {a : ℕ} (ha : 2 ≤ a) : M a = f a ((2 * a + 6) / 3) := M_eq_ms ha

/-- The maximiser is unique. -/
theorem f_eq_M_iff {a m : ℕ} (ha : 2 ≤ a) (h2 : 2 ≤ m) (hm : m ≤ a + 2) :
    f a m = M a ↔ m = (2 * a + 6) / 3 := by
  constructor
  · intro h
    by_contra hne
    have := f_lt_ms ha h2 hm hne
    rw [M_eq_ms ha] at h
    omega
  · rintro rfl; exact (M_eq ha).symm

/-- `M a ≥ (2a³ + 9a² + 27a + 27)/27`. -/
lemma M_lower {a : ℕ} (ha : 2 ≤ a) : 2 * a ^ 3 + 9 * a ^ 2 + 27 * a + 27 ≤ 27 * M a := by
  rw [M_eq ha]
  have hC := two_mul_choose_two ((2 * a + 6) / 3)
  obtain ⟨t, ht | ht | ht⟩ : ∃ t, a = 3 * t ∨ a = 3 * t + 1 ∨ a = 3 * t + 2 := ⟨a / 3, by omega⟩
  · have e : (2 * a + 6) / 3 = 2 * t + 2 := by omega
    have e' : a + 2 - (2 * t + 2) = t := by omega
    rw [e] at hC ⊢
    simp only [f, e']
    have hC' : (2 * t + 2).choose 2 = (t + 1) * (2 * t + 1) := by
      have : 2 * (2 * t + 2).choose 2 = 2 * ((t + 1) * (2 * t + 1)) := by
        rw [hC]; simp only [Nat.add_succ_sub_one]; ring
      omega
    rw [hC', ht]; nlinarith
  · have e : (2 * a + 6) / 3 = 2 * t + 2 := by omega
    have e' : a + 2 - (2 * t + 2) = t + 1 := by omega
    rw [e] at hC ⊢
    simp only [f, e']
    have hC' : (2 * t + 2).choose 2 = (t + 1) * (2 * t + 1) := by
      have : 2 * (2 * t + 2).choose 2 = 2 * ((t + 1) * (2 * t + 1)) := by
        rw [hC]; simp only [Nat.add_succ_sub_one]; ring
      omega
    rw [hC', ht]; nlinarith
  · have e : (2 * a + 6) / 3 = 2 * t + 3 := by omega
    have e' : a + 2 - (2 * t + 3) = t + 1 := by omega
    rw [e] at hC ⊢
    simp only [f, e']
    have hC' : (2 * t + 3).choose 2 = (t + 1) * (2 * t + 3) := by
      have : 2 * (2 * t + 3).choose 2 = 2 * ((t + 1) * (2 * t + 3)) := by
        rw [hC]; simp only [Nat.add_succ_sub_one]; ring
      omega
    rw [hC', ht]; nlinarith

/-! ### The graph of the pairs `B i` -/

/-- `{u, v}` is one of the sets `B l`. -/
def Adj [DecidableEq α] (B : ι → Finset α) (u v : α) : Prop := ∃ l, B l = {u, v}

/-- The union `V` of the sets `B i`. -/
def vset [Fintype ι] [DecidableEq α] (B : ι → Finset α) : Finset α := Finset.univ.biUnion B

/-- `T i = A i ∩ V`. -/
def T [Fintype ι] [DecidableEq α] (A B : ι → Finset α) (i : ι) : Finset α := A i ∩ vset B

open Classical in
/-- The neighbours of `u` that are neither in `A i` nor in `B i`. -/
noncomputable def K [Fintype ι] [DecidableEq α] (A B : ι → Finset α) (i : ι) (u : α) : Finset α :=
  (vset B).filter fun v => v ∉ A i ∧ v ∉ B i ∧ Adj B u v

open Classical in
/-- The number of neighbours of `u` in `B i`. -/
noncomputable def jj [DecidableEq α] (B : ι → Finset α) (i : ι) (u : α) : ℕ := #((B i).filter fun x => Adj B u x)

/-- `θ(m,k) = m(m-1)/(s(s-1)(s-2))` with `s = m + k`. -/
def theta (m k : ℕ) : ℚ := (m * (m - 1)) / ((m + k) * (m + k - 1) * (m + k - 2))

/-- `φ_j(m,k)`. -/
def phi (j m k : ℕ) : ℚ :=
  k / (m - 2) * (2 / (m + k) - (2 - j) * theta m k) + if j = 0 then 2 * theta m k else 0

/-- The weight of the pair `i`; here `m = |A i| + 2`. -/
noncomputable def kappa [Fintype ι] [DecidableEq α] (A B : ι → Finset α) (i : ι) : ℚ :=
  (1 + ∑ u ∈ A i, phi (jj B i u) (#(A i) + 2) #(K A B i u)) / ((#(A i) + 2).choose 2 : ℕ)

section
variable {A B : ι → Finset α}

lemma Adj.symm [DecidableEq α] {u v : α} (h : Adj B u v) : Adj B v u := by
  obtain ⟨l, hl⟩ := h; exact ⟨l, by rw [hl, Finset.pair_comm]⟩

lemma IsISP.disj (h : IsISP A B) (i : ι) : Disjoint (A i) (B i) := (h i i).2 rfl

lemma IsISP.meet (h : IsISP A B) {i l : ι} (hl : l ≠ i) : ∃ t ∈ B l, t ∈ A i := by
  by_contra hc
  push Not at hc
  exact hl ((h i l).1 (Finset.disjoint_right.2 hc)).symm

lemma IsISP.inj (h : IsISP A B) : Function.Injective B := by
  intro i l hil
  exact (h i l).1 (hil ▸ h.disj i)

lemma IsISP.notMem_A (h : IsISP A B) {i : ι} {x : α} (hx : x ∈ B i) : x ∉ A i :=
  Finset.disjoint_right.1 (h.disj i) hx

lemma IsISP.notMem_B (h : IsISP A B) {i : ι} {x : α} (hx : x ∈ A i) : x ∉ B i :=
  Finset.disjoint_left.1 (h.disj i) hx

variable [Fintype ι] [DecidableEq α]

lemma subset_vset (B : ι → Finset α) (i : ι) : B i ⊆ vset B :=
  Finset.subset_biUnion_of_mem B (Finset.mem_univ i)

lemma mem_vset {x : α} : x ∈ vset B ↔ ∃ i, x ∈ B i := by simp [vset]

lemma mem_K {i : ι} {u v : α} : v ∈ K A B i u ↔ v ∉ A i ∧ v ∉ B i ∧ Adj B u v := by
  classical
  simp only [K, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨-, -, l, hl⟩
  exact mem_vset.2 ⟨l, by simp [hl]⟩

/-- `(T i, B i)` is again an intersecting set-pair system. -/
lemma IsISP.T (h : IsISP A B) : IsISP (T A B) B := by
  intro i j
  rw [← h i j, Finset.disjoint_left, Finset.disjoint_left]
  refine ⟨fun H x hx hxj => H (Finset.mem_inter.2 ⟨hx, subset_vset B j hxj⟩) hxj,
    fun H x hx => H (Finset.mem_inter.1 hx).1⟩

lemma T_subset (A B : ι → Finset α) (i : ι) : T A B i ⊆ vset B := Finset.inter_subset_right

end

end Tuza
