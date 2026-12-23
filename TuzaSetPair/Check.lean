module

public import TuzaSetPair.Statements

/-!
# Checks of the definitions

Small consequences and numerical values which show that the definitions of `TuzaSetPair.Statements` have
the intended meaning. Nothing else depends on this file.
-/

@[expose] public section

namespace SetPair

open Finset
open scoped Nat

/-- The first values of `M(a, 2)`, for `a = 2, …, 12`. -/
example : (List.range 11).map (fun k => M (k + 2) 2) = [6, 10, 16, 25, 36, 51, 70, 92, 120, 153, 190] := by
  decide +kernel

/-- Some values for `b = 3`: in the excluded case `(4, 3)` and in the first two open cases. -/
example : M 4 3 = 26 ∧ M 5 3 = 46 ∧ M 6 3 = 77 := by decide +kernel

/-- The bound for `a` if `b = 2` and if `b = 3`. -/
example : 500 * (2 + 1)! * (2 + 1) ^ (2 + 1) = 81000 ∧ 500 * (3 + 1)! * (3 + 1) ^ (3 + 1) = 3072000 := by
  decide +kernel

/-- `n(2, 2) = 6`. -/
example : IsGreatest (groundSizes 2 2) (6 : ℕ) := by
  have h : M 2 2 = 6 := by decide +kernel
  exact h ▸ tuza_two le_rfl

/-- `n(4, 2) = 16`. -/
example : IsGreatest (groundSizes 4 2) (16 : ℕ) := by
  have h : M 4 2 = 16 := by decide +kernel
  exact h ▸ tuza_two (by norm_num)

/-- `v_max(3, 3) = 10`. -/
example : IsGreatest (criticalSizes 3 3) 10 := by
  have h : M 3 2 = 10 := by decide +kernel
  exact h ▸ vmax_three (by norm_num)

/-- The upper bound for a finite system, with the maximum written out. -/
example {ι α : Type*} [Fintype ι] [DecidableEq α] {a : ℕ} (ha : 2 ≤ a) {A B : ι → Finset α}
    (h : ∀ i j, Disjoint (A i) (B j) ↔ i = j) (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = 2) :
    ∃ m, 2 ≤ m ∧ m ≤ a + 2 ∧
      #(Finset.univ.biUnion fun i => A i ∪ B i) ≤ m + m.choose 2 * (a + 2 - m) := by
  have h1 := ground_le_two ha h hA hB
  have h2 : ground A B = ((Finset.univ.biUnion fun i => A i ∪ B i : Finset α) : Set α) := by
    ext x; simp [ground]
  rw [h2, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at h1
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup (Finset.Icc 2 (a + 2))
    ⟨2, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩ (tuzaSize a 2)
  rw [Finset.mem_Icc] at hm
  exact ⟨m, hm.1, hm.2, h1.trans_eq he⟩

/-- The best `m` for `b = 2` is `⌈(2a + 4) / 3⌉`. -/
example (a : ℕ) : mStar a 2 = (2 * a + 6) / 3 := by
  unfold mStar; congr 1

end SetPair
