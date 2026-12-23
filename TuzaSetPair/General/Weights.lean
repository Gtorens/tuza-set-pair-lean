module

public import TuzaSetPair.General.Arith

/-!
# Closing pairs and their weights

`V = vset B`, `n = #V`. A closing pair `(Y,z)` consists of a set `Y ⊆ V` that contains no `B l` and of
a point `z ∈ V ∖ Y` such that `Y ∪ {z}` contains some `B l`. Its weight is `om n #Y = #Y! (n-#Y-1)! / n!`.
The pair is good for `i` if `B i ⊆ Y ∪ {z}` and `A i` is disjoint from `Y ∪ {z}`; it is bad if it is good
for no `i`. The weights of all closing pairs have the sum at most `1` (`sum_CP_le`), the pairs that are good
for `i` have the weight `wt A b i = 1 / C(#(A i) + b, b)`, so `∑ wt + Pbad ≤ 1` (`sum_wt_add_Pbad_le`).
This contains Bollobás's inequality; the consequence `card_le_choose` is used later.
-/

@[expose] public section

namespace TuzaGen

open Finset Tuza
open scoped Nat

variable {ι α : Type*}

/-! ### Factorials -/

/-- The weight of a pair `(Y,z)` with `#Y = s`. -/
noncomputable def om (n s : ℕ) : ℝ := (s ! * (n - s - 1)! : ℕ) / (n ! : ℕ)

lemma om_nonneg (n s : ℕ) : 0 ≤ om n s := by unfold om; positivity

lemma om_pos (n s : ℕ) : 0 < om n s := by unfold om; positivity

/-- `1 / C(n,s)`. -/
noncomputable def gg (n s : ℕ) : ℝ := (s ! * (n - s)! : ℕ) / (n ! : ℕ)

lemma gg_nonneg (n s : ℕ) : 0 ≤ gg n s := by unfold gg; positivity

lemma gg_zero (n : ℕ) : gg n 0 = 1 := by
  have : ((n ! : ℕ) : ℝ) ≠ 0 := by positivity
  simp [gg, this]

lemma mul_om_left {n s k : ℕ} (h : n = s + (k + 1)) : ((k + 1 : ℕ) : ℝ) * om n s = gg n s := by
  have e1 : n - s - 1 = k := by omega
  have e2 : n - s = k + 1 := by omega
  rw [om, gg, e1, e2, Nat.factorial_succ]
  push_cast; ring

lemma mul_om_right (n s : ℕ) : ((s + 1 : ℕ) : ℝ) * om n s = gg n (s + 1) := by
  have e1 : n - s - 1 = n - (s + 1) := by omega
  rw [om, gg, e1, Nat.factorial_succ]
  push_cast; ring

/-- `∑_{Z ⊆ S} (#Z+p)! (#S-#Z+q)! = p! q! (#S+p+q+1)! / (p+q+1)!`. -/
lemma beta_powerset [DecidableEq α] (S : Finset α) : ∀ p q : ℕ,
    (∑ Z ∈ S.powerset, (#Z + p)! * (#S - #Z + q)!) * (p + q + 1)! =
      p ! * q ! * (#S + p + q + 1)! := by
  induction S using Finset.induction_on with
  | empty => intro p q; simp
  | insert x S hx ih =>
    intro p q
    have h1 : ∑ Z ∈ S.powerset, (#Z + p)! * (#(insert x S) - #Z + q)! =
        ∑ Z ∈ S.powerset, (#Z + p)! * (#S - #Z + (q + 1))! := by
      refine Finset.sum_congr rfl fun Z hZ => ?_
      have := Finset.card_le_card (Finset.mem_powerset.1 hZ)
      rw [Finset.card_insert_of_notMem hx]
      congr 2; omega
    have h2 : ∑ Z ∈ S.powerset, (#(insert x Z) + p)! * (#(insert x S) - #(insert x Z) + q)! =
        ∑ Z ∈ S.powerset, (#Z + (p + 1))! * (#S - #Z + q)! := by
      refine Finset.sum_congr rfl fun Z hZ => ?_
      have hZ' := Finset.mem_powerset.1 hZ
      rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem fun h => hx (hZ' h)]
      congr 2 <;> omega
    rw [Finset.sum_powerset_insert hx, h1, h2, Finset.card_insert_of_notMem hx]
    have i1 := ih p (q + 1)
    have i2 := ih (p + 1) q
    have e1 : p + (q + 1) + 1 = (p + q + 1) + 1 := by ring
    have e2 : p + 1 + q + 1 = (p + q + 1) + 1 := by ring
    have e3 : #S + p + (q + 1) + 1 = #S + 1 + p + q + 1 := by ring
    have e4 : #S + (p + 1) + q + 1 = #S + 1 + p + q + 1 := by ring
    rw [e1, e3, Nat.factorial_succ (p + q + 1), Nat.factorial_succ q] at i1
    rw [e2, e4, Nat.factorial_succ (p + q + 1), Nat.factorial_succ p] at i2
    refine Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (p + q + 1)) ?_
    set S1 := ∑ Z ∈ S.powerset, (#Z + p)! * (#S - #Z + (q + 1))!
    set S2 := ∑ Z ∈ S.powerset, (#Z + (p + 1))! * (#S - #Z + q)!
    calc (p + q + 1 + 1) * ((S1 + S2) * (p + q + 1)!)
        = S1 * ((p + q + 1 + 1) * (p + q + 1)!) + S2 * ((p + q + 1 + 1) * (p + q + 1)!) := by ring
      _ = (p + q + 1 + 1) * (p ! * q ! * (#S + 1 + p + q + 1)!) := by rw [i1, i2]; ring

/-- Sums over the sets `Z` with `K ⊆ Z ⊆ S`. -/
lemma sum_superset_card [DecidableEq α] {S K : Finset α} (hK : K ⊆ S) (g : ℕ → ℝ) :
    ∑ Z ∈ S.powerset with K ⊆ Z, g #Z = ∑ Z ∈ (S \ K).powerset, g (#Z + #K) := by
  refine Finset.sum_nbij' (fun Z => Z \ K) (fun Z => Z ∪ K) ?_ ?_ ?_ ?_ ?_
  · intro Z hZ
    rw [Finset.mem_filter, Finset.mem_powerset] at hZ
    exact Finset.mem_powerset.2 (Finset.sdiff_subset_sdiff hZ.1 le_rfl)
  · intro Z hZ
    rw [Finset.mem_powerset] at hZ
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.union_subset (hZ.trans Finset.sdiff_subset) hK, Finset.subset_union_right⟩
  · intro Z hZ
    rw [Finset.mem_filter] at hZ
    exact Finset.sdiff_union_of_subset hZ.2
  · intro Z hZ
    rw [Finset.mem_powerset] at hZ
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h1 h2
    · intro hx; exact ⟨Or.inl hx, (Finset.mem_sdiff.1 (hZ hx)).2⟩
  · intro Z hZ
    rw [Finset.mem_filter] at hZ
    rw [Finset.card_sdiff_add_card_eq_card hZ.2]

/-! ### Pairs -/

section system

variable [Fintype ι] [DecidableEq α]

/-- `Y` contains no `B l`. -/
def Indep (B : ι → Finset α) (Y : Finset α) : Prop := ∀ l, ¬ B l ⊆ Y

/-- Closing pairs. -/
def CP (B : ι → Finset α) (Y : Finset α) (z : α) : Prop :=
  Y ⊆ vset B ∧ z ∈ vset B ∧ z ∉ Y ∧ Indep B Y ∧ ∃ l, B l ⊆ insert z Y

/-- The pair `(Y,z)` is good for `i`. -/
def Good (A B : ι → Finset α) (i : ι) (Y : Finset α) (z : α) : Prop :=
  Y ⊆ vset B ∧ z ∈ B i ∧ z ∉ Y ∧ B i ⊆ insert z Y ∧ Disjoint (A i) (insert z Y)

/-- A closing pair that is good for no `i`. -/
def Bad (A B : ι → Finset α) (Y : Finset α) (z : α) : Prop :=
  CP B Y z ∧ ∀ i, ¬ Good A B i Y z

open Classical in
/-- The pairs `(Y,z)`, `Y ⊆ V`, `z ∈ V`, with the property `P`. -/
noncomputable def pairs (B : ι → Finset α) (P : Finset α → α → Prop) : Finset (Finset α × α) :=
  ((vset B).powerset ×ˢ vset B).filter fun p => P p.1 p.2

/-- The total weight of the bad pairs. -/
noncomputable def Pbad (A B : ι → Finset α) : ℝ := ∑ p ∈ pairs B (Bad A B), om #(vset B) #p.1

/-- `1 / C(#(A i) + b, b)`. -/
noncomputable def wt (A : ι → Finset α) (b : ℕ) (i : ι) : ℝ := 1 / ((#(A i) + b).choose b : ℕ)

/-- The points of `V` outside of `A i ∪ B i`. -/
def out (A B : ι → Finset α) (i : ι) : Finset α := vset B \ (A i ∪ B i)

variable {A B : ι → Finset α} {a b : ℕ}

lemma mem_pairs {P : Finset α → α → Prop} {p : Finset α × α} :
    p ∈ pairs B P ↔ p.1 ⊆ vset B ∧ p.2 ∈ vset B ∧ P p.1 p.2 := by
  simp [pairs, and_assoc]

omit [Fintype ι] [DecidableEq α] in
lemma wt_pos (A : ι → Finset α) (b : ℕ) (i : ι) : 0 < wt A b i := by
  have := Nat.choose_pos (n := #(A i) + b) (k := b) (by omega)
  unfold wt; positivity

lemma Pbad_nonneg (A B : ι → Finset α) : 0 ≤ Pbad A B :=
  Finset.sum_nonneg fun _ _ => om_nonneg _ _

lemma mem_out {i : ι} {x : α} : x ∈ out A B i ↔ x ∈ vset B ∧ x ∉ A i ∧ x ∉ B i := by
  simp [out]

lemma Good.sub {i : ι} {Y : Finset α} {z : α} (g : Good A B i Y z) : Y ⊆ vset B := g.1
lemma Good.memB {i : ι} {Y : Finset α} {z : α} (g : Good A B i Y z) : z ∈ B i := g.2.1
lemma Good.notMem {i : ι} {Y : Finset α} {z : α} (g : Good A B i Y z) : z ∉ Y := g.2.2.1
lemma Good.B_sub {i : ι} {Y : Finset α} {z : α} (g : Good A B i Y z) : B i ⊆ insert z Y := g.2.2.2.1
lemma Good.disj {i : ι} {Y : Finset α} {z : α} (g : Good A B i Y z) :
    Disjoint (A i) (insert z Y) := g.2.2.2.2

lemma Good.notMem_A {i : ι} {Y : Finset α} {z x : α} (g : Good A B i Y z) (hx : x ∈ A i) :
    x ∉ Y := fun h => Finset.disjoint_left.1 g.disj hx (Finset.mem_insert_of_mem h)

lemma Good.erase_sub {i : ι} {Y : Finset α} {z : α} (g : Good A B i Y z) : (B i).erase z ⊆ Y :=
  Finset.subset_insert_iff.1 g.B_sub

/-- `B i` is the only set of the system in `Y ∪ {z}`. -/
lemma Good.uniq (h : IsISP A B) {i l : ι} {Y : Finset α} {z : α} (g : Good A B i Y z)
    (hl : B l ⊆ insert z Y) : l = i := by
  by_contra hne
  obtain ⟨t, htB, htA⟩ := h.meet hne
  exact Finset.disjoint_left.1 g.disj htA (hl htB)

lemma Good.indep (h : IsISP A B) {i : ι} {Y : Finset α} {z : α} (g : Good A B i Y z) :
    Indep B Y := by
  intro l hl
  obtain rfl := g.uniq h (hl.trans (Finset.subset_insert _ _))
  exact g.notMem (hl g.memB)

lemma Good.cp (h : IsISP A B) {i : ι} {Y : Finset α} {z : α} (g : Good A B i Y z) : CP B Y z :=
  ⟨g.sub, subset_vset B i g.memB, g.notMem, g.indep h, i, g.B_sub⟩

/-! ### The sum of the weights of all closing pairs -/

lemma sum_pairs (P : Finset α → α → Prop) [∀ Y z, Decidable (P Y z)] (F : Finset α → ℝ) :
    ∑ p ∈ pairs B P, F p.1 =
      ∑ Y ∈ (vset B).powerset, (#((vset B).filter fun z => P Y z) : ℝ) * F Y := by
  classical
  rw [pairs, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun Y _ => ?_
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- The weights of the closing pairs have the sum at most `1`. -/
lemma sum_CP_le (B : ι → Finset α) : ∑ p ∈ pairs B (CP B), om #(vset B) #p.1 ≤ 1 := by
  classical
  set n := #(vset B) with hn
  have h1 : ∑ p ∈ pairs B (fun Y z => z ∉ Y ∧ Indep B Y), om n #p.1 =
      ∑ p ∈ pairs B (CP B), om n #p.1 +
        ∑ p ∈ pairs B (fun Y z => z ∉ Y ∧ Indep B (insert z Y)), om n #p.1 := by
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ⟨Y, z⟩
      rw [Finset.mem_union, mem_pairs, mem_pairs, mem_pairs]
      constructor
      · rintro ⟨hY, hz, hzY, hI⟩
        by_cases hc : Indep B (insert z Y)
        · exact Or.inr ⟨hY, hz, hzY, hc⟩
        · unfold Indep at hc
          push Not at hc
          exact Or.inl ⟨hY, hz, hY, hz, hzY, hI, hc⟩
      · rintro (⟨hY, hz, -, -, hzY, hI, -⟩ | ⟨hY, hz, hzY, hI⟩)
        · exact ⟨hY, hz, hzY, hI⟩
        · exact ⟨hY, hz, hzY, fun l hl => hI l (hl.trans (Finset.subset_insert _ _))⟩
    · rw [Finset.disjoint_left]
      rintro ⟨Y, z⟩ hp hq
      rw [mem_pairs] at hp hq
      obtain ⟨l, hl⟩ := hp.2.2.2.2.2.2
      exact hq.2.2.2 l hl
  have h2 : ∑ p ∈ pairs B (fun Y z => z ∉ Y ∧ Indep B (insert z Y)), om n #p.1 =
      ∑ p ∈ pairs B (fun Y z => z ∈ Y ∧ Indep B Y), om n (#p.1 - 1) := by
    refine Finset.sum_nbij' (fun p => (insert p.2 p.1, p.2)) (fun p => (p.1.erase p.2, p.2)) ?_ ?_
      ?_ ?_ ?_
    · rintro ⟨Y, z⟩ hp
      rw [mem_pairs] at hp ⊢
      exact ⟨Finset.insert_subset hp.2.1 hp.1, hp.2.1, Finset.mem_insert_self _ _, hp.2.2.2⟩
    · rintro ⟨Y, z⟩ hp
      rw [mem_pairs] at hp ⊢
      refine ⟨(Finset.erase_subset _ _).trans hp.1, hp.2.1, Finset.notMem_erase _ _, ?_⟩
      change Indep B (insert z (Y.erase z))
      rw [Finset.insert_erase hp.2.2.1]
      exact hp.2.2.2
    · rintro ⟨Y, z⟩ hp
      rw [mem_pairs] at hp
      simp [Finset.erase_insert hp.2.2.1]
    · rintro ⟨Y, z⟩ hp
      rw [mem_pairs] at hp
      simp [Finset.insert_erase hp.2.2.1]
    · rintro ⟨Y, z⟩ hp
      rw [mem_pairs] at hp
      simp [Finset.card_insert_of_notMem hp.2.2.1]
  have h3 : ∑ p ∈ pairs B (fun Y z => z ∉ Y ∧ Indep B Y), om n #p.1 =
      ∑ Y ∈ (vset B).powerset, if Indep B Y then (if #Y = n then 0 else gg n #Y) else 0 := by
    rw [sum_pairs (P := fun Y z => z ∉ Y ∧ Indep B Y) (F := fun Y => om n #Y)]
    refine Finset.sum_congr rfl fun Y hY => ?_
    have hY := Finset.mem_powerset.1 hY
    by_cases hI : Indep B Y
    · have e : (vset B).filter (fun z => z ∉ Y ∧ Indep B Y) = vset B \ Y := by
        ext x; simp [hI]
      have hc := Finset.card_sdiff_add_card_eq_card hY
      rw [e, ite_eq_left hI]
      by_cases hYn : #Y = n
      · have : #(vset B \ Y) = 0 := by omega
        rw [this, ite_eq_left hYn]; simp
      · obtain ⟨k, hk⟩ : ∃ k, #(vset B \ Y) = k + 1 := ⟨#(vset B \ Y) - 1, by omega⟩
        rw [ite_eq_right hYn, hk]
        exact mul_om_left (by omega)
    · rw [ite_eq_right hI, Finset.filter_eq_empty_iff.2 fun x _ hx => hI hx.2]; simp
  have h4 : ∑ p ∈ pairs B (fun Y z => z ∈ Y ∧ Indep B Y), om n (#p.1 - 1) =
      ∑ Y ∈ (vset B).powerset, if Indep B Y then (if Y = ∅ then 0 else gg n #Y) else 0 := by
    rw [sum_pairs (P := fun Y z => z ∈ Y ∧ Indep B Y) (F := fun Y => om n (#Y - 1))]
    refine Finset.sum_congr rfl fun Y hY => ?_
    have hY := Finset.mem_powerset.1 hY
    by_cases hI : Indep B Y
    · have e : (vset B).filter (fun z => z ∈ Y ∧ Indep B Y) = Y := by
        ext x; simp only [hI, and_true, Finset.mem_filter, and_iff_right_iff_imp]; exact @hY x
      rw [e, ite_eq_left hI]
      by_cases hYn : Y = ∅
      · rw [ite_eq_left hYn, hYn]; simp
      · have := Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hYn)
        obtain ⟨k, hk⟩ : ∃ k, #Y = k + 1 := ⟨#Y - 1, by omega⟩
        rw [ite_eq_right hYn, hk]
        exact mul_om_right n k
    · rw [ite_eq_right hI, Finset.filter_eq_empty_iff.2 fun x _ hx => hI hx.2]; simp
  have h5 : ∑ Y ∈ (vset B).powerset, (if Y = ∅ then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_eq' _ ∅, ite_eq_left (Finset.empty_mem_powerset _)]
  have h6 : ∑ p ∈ pairs B (CP B), om n #p.1 =
      ∑ Y ∈ (vset B).powerset, ((if Indep B Y then (if #Y = n then 0 else gg n #Y) else 0) -
        if Indep B Y then (if Y = ∅ then 0 else gg n #Y) else 0) := by
    rw [Finset.sum_sub_distrib, ← h3, ← h4, ← h2, h1]; ring
  rw [h6, ← h5]
  refine Finset.sum_le_sum fun Y _ => ?_
  have hg := gg_nonneg n #Y
  by_cases hY : Y = ∅
  · subst hY
    have := gg_zero n
    simp only [Finset.card_empty, ite_true, this]
    split_ifs <;> norm_num
  · simp only [ite_eq_right hY]
    split_ifs <;> linarith

/-! ### The pairs that are good for `i` -/

/-- The pairs that are good for `i` are the pairs `(Z ∪ (B i ∖ {z}), z)`, `Z ⊆ out A B i`, `z ∈ B i`. -/
lemma good_mk (h : IsISP A B) {i : ι} {Z : Finset α} {z : α} (hZ : Z ⊆ out A B i) (hz : z ∈ B i) :
    Good A B i (Z ∪ (B i).erase z) z := by
  have hZ' := fun x (hx : x ∈ Z) => mem_out.1 (hZ hx)
  refine ⟨Finset.union_subset (fun x hx => (hZ' x hx).1)
    ((Finset.erase_subset _ _).trans (subset_vset B i)), hz, ?_, ?_, ?_⟩
  · rw [Finset.mem_union]
    rintro (h1 | h1)
    · exact (hZ' z h1).2.2 hz
    · exact Finset.notMem_erase _ _ h1
  · intro x hx
    by_cases hxz : x = z
    · exact hxz ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hxz, hx⟩))
  · rw [Finset.disjoint_left]
    intro x hxA hx
    rw [Finset.mem_insert, Finset.mem_union, Finset.mem_erase] at hx
    rcases hx with rfl | hx | hx
    · exact h.notMem_A hz hxA
    · exact (hZ' x hx).2.1 hxA
    · exact h.notMem_A hx.2 hxA

lemma card_good_mk {i : ι} {Z : Finset α} {z : α} (hB : #(B i) = b) (hZ : Z ⊆ out A B i)
    (hz : z ∈ B i) : #(Z ∪ (B i).erase z) = #Z + (b - 1) := by
  rw [Finset.card_union_of_disjoint, Finset.card_erase_of_mem hz, hB]
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact (mem_out.1 (hZ hx)).2.2 (Finset.mem_erase.1 hx').2

/-- Sums over the good pairs of `i` as sums over the subsets of `out A B i`. -/
lemma sum_good (h : IsISP A B) (hB : ∀ i, #(B i) = b) (i : ι) (F : ℕ → ℝ) :
    ∑ p ∈ pairs B (Good A B i), F #p.1 =
      b * ∑ Z ∈ (out A B i).powerset, F (#Z + (b - 1)) := by
  have h1 : (b : ℝ) * ∑ Z ∈ (out A B i).powerset, F (#Z + (b - 1)) =
      ∑ q ∈ (out A B i).powerset ×ˢ B i, F (#q.1 + (b - 1)) := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z _ => ?_
    simp only [Finset.sum_const, nsmul_eq_mul, hB]
  rw [h1]
  symm
  refine Finset.sum_nbij' (fun q => (q.1 ∪ (B i).erase q.2, q.2)) (fun p => (p.1 \ B i, p.2)) ?_ ?_
    ?_ ?_ ?_
  · rintro ⟨Z, z⟩ hq
    rw [Finset.mem_product, Finset.mem_powerset] at hq
    have g := good_mk h hq.1 hq.2
    exact mem_pairs.2 ⟨g.sub, subset_vset B i hq.2, g⟩
  · rintro ⟨Y, z⟩ hp
    have g : Good A B i Y z := (mem_pairs.1 hp).2.2
    rw [Finset.mem_product, Finset.mem_powerset]
    refine ⟨fun x hx => ?_, g.memB⟩
    obtain ⟨hxY, hxB⟩ := Finset.mem_sdiff.1 hx
    exact mem_out.2 ⟨g.sub hxY, fun hxA => g.notMem_A hxA hxY, hxB⟩
  · rintro ⟨Z, z⟩ hq
    rw [Finset.mem_product, Finset.mem_powerset] at hq
    refine Prod.ext ?_ rfl
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h1.2 h2
    · intro hx; exact ⟨Or.inl hx, (mem_out.1 (hq.1 hx)).2.2⟩
  · rintro ⟨Y, z⟩ hp
    have g : Good A B i Y z := (mem_pairs.1 hp).2.2
    refine Prod.ext ?_ rfl
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro (h1 | h1)
      · exact h1.1
      · exact g.erase_sub h1
    · intro hx
      by_cases hxB : x ∈ B i
      · exact Or.inr (Finset.mem_erase.2 ⟨fun hxz => g.notMem (hxz ▸ hx), hxB⟩)
      · exact Or.inl ⟨hx, hxB⟩
  · rintro ⟨Z, z⟩ hq
    rw [Finset.mem_product, Finset.mem_powerset] at hq
    rw [card_good_mk (hB i) hq.1 hq.2]

/-- `n = #(A i) + b + #(out A B i)`. -/
lemma card_vset (h : IsISP A B) (hAV : ∀ i, A i ⊆ vset B) (hB : ∀ i, #(B i) = b) (i : ι) :
    #(vset B) = #(A i) + b + #(out A B i) := by
  have h1 : A i ∪ B i ⊆ vset B := Finset.union_subset (hAV i) (subset_vset B i)
  have h2 := Finset.card_sdiff_add_card_eq_card h1
  rw [Finset.card_union_of_disjoint (h.disj i), hB] at h2
  unfold out; omega

/-- The sum of `b om(#Z+b-1)` over the sets `Z` with `K ⊆ Z ⊆ out A B i`. -/
lemma sum_supersets (h : IsISP A B) (hAV : ∀ i, A i ⊆ vset B) (hB : ∀ i, #(B i) = b) (hb : 1 ≤ b)
    {i : ι} {K : Finset α} (hK : K ⊆ out A B i) :
    ∑ Z ∈ (out A B i).powerset with K ⊆ Z, (b : ℝ) * om #(vset B) (#Z + (b - 1)) =
      wt A b i * (b.ascFactorial #K / (#(A i) + b + 1).ascFactorial #K) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have hn := card_vset h hAV hB i
  set S := out A B i \ K with hS
  have hSK := Finset.card_sdiff_add_card_eq_card hK
  rw [← hS] at hSK
  have h1 : ∑ Z ∈ (out A B i).powerset with K ⊆ Z, ((c + 1 : ℕ) : ℝ) * om #(vset B) (#Z + (c + 1 - 1))
      = ∑ Z ∈ S.powerset, ((c + 1 : ℕ) : ℝ) * om #(vset B) (#Z + (#K + c)) := by
    rw [sum_superset_card hK (fun s => ((c + 1 : ℕ) : ℝ) * om #(vset B) (s + (c + 1 - 1)))]
    refine Finset.sum_congr rfl fun Z _ => ?_
    congr 2; omega
  rw [h1]
  set t := #(A i) with ht
  set l := #K with hl
  have h2 : ∑ Z ∈ S.powerset, ((c + 1 : ℕ) : ℝ) * om #(vset B) (#Z + (l + c)) =
      ((c + 1 : ℕ) : ℝ) / ((#(vset B))! : ℕ) *
        ((∑ Z ∈ S.powerset, (#Z + (l + c))! * (#S - #Z + t)! : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z hZ => ?_
    have := Finset.card_le_card (Finset.mem_powerset.1 hZ)
    have e : #(vset B) - (#Z + (l + c)) - 1 = #S - #Z + t := by omega
    rw [om, e]; ring
  have h3 := beta_powerset S (l + c) t
  have e1 : #S + (l + c) + t + 1 = #(vset B) := by omega
  rw [e1] at h3
  have h4 : c ! * (c + 1).ascFactorial l = (c + l)! := Nat.factorial_mul_ascFactorial c l
  have h5 : (t + (c + 1))! * (t + (c + 1) + 1).ascFactorial l = (t + (c + 1) + l)! :=
    Nat.factorial_mul_ascFactorial _ l
  have h6 : (t + (c + 1)).choose (c + 1) * (c + 1)! * t ! = (t + (c + 1))! := by
    have := Nat.choose_mul_factorial_mul_factorial (n := t + (c + 1)) (k := c + 1) (by omega)
    rwa [Nat.add_sub_cancel] at this
  rw [h2, wt, ← ht]
  have e2 : l + c + t + 1 = t + (c + 1) + l := by omega
  rw [e2, ← h5, Nat.add_comm l c, ← h4, ← h6, Nat.factorial_succ] at h3
  have hV : (((#(vset B))! : ℕ) : ℝ) ≠ 0 := by positivity
  have hC : (((t + (c + 1)).choose (c + 1) : ℕ) : ℝ) ≠ 0 := by
    have := Nat.choose_pos (n := t + (c + 1)) (k := c + 1) (by omega)
    positivity
  have hD : (((t + (c + 1) + 1).ascFactorial l : ℕ) : ℝ) ≠ 0 := by
    have := Nat.ascFactorial_pos (t + (c + 1)) l
    positivity
  have hc : ((c ! : ℕ) : ℝ) ≠ 0 := by positivity
  have ht' : ((t ! : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.add_comm c l] at h3
  set Q := ∑ Z ∈ S.powerset, (#Z + (l + c))! * (#S - #Z + t)!
  have h7 : (Q : ℝ) * ((t + (c + 1)).choose (c + 1) * ((c + 1 : ℕ) * c !) * t ! *
      (t + (c + 1) + 1).ascFactorial l) =
      c ! * (c + 1).ascFactorial l * t ! * (#(vset B))! := by exact_mod_cast h3
  field_simp
  have h8 : ((c ! : ℕ) : ℝ) * (t ! : ℕ) ≠ 0 := mul_ne_zero hc ht'
  apply mul_left_cancel₀ h8
  linear_combination h7

/-- The good pairs of `i` have the total weight `1 / C(#(A i) + b, b)`. -/
lemma sum_good_om (h : IsISP A B) (hAV : ∀ i, A i ⊆ vset B) (hB : ∀ i, #(B i) = b) (hb : 1 ≤ b)
    (i : ι) : ∑ p ∈ pairs B (Good A B i), om #(vset B) #p.1 = wt A b i := by
  have h1 := sum_supersets h hAV hB hb (Finset.empty_subset (out A B i))
  rw [sum_good h hB i (fun s => om #(vset B) s), Finset.mul_sum]
  simpa using h1

/-- **Bollobás's inequality** with the weight of the bad pairs. -/
theorem sum_wt_add_Pbad_le (h : IsISP A B) (hAV : ∀ i, A i ⊆ vset B) (hB : ∀ i, #(B i) = b)
    (hb : 1 ≤ b) : ∑ i, wt A b i + Pbad A B ≤ 1 := by
  classical
  refine le_trans (le_of_eq ?_) (sum_CP_le B)
  have h1 : pairs B (CP B) = (univ.biUnion fun i => pairs B (Good A B i)) ∪ pairs B (Bad A B) := by
    ext p
    rw [Finset.mem_union, Finset.mem_biUnion, mem_pairs, mem_pairs]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hc : ∃ i, Good A B i p.1 p.2
      · obtain ⟨i, hi⟩ := hc
        exact Or.inl ⟨i, mem_univ _, mem_pairs.2 ⟨h1, h2, hi⟩⟩
      · push Not at hc
        exact Or.inr ⟨h1, h2, h3, hc⟩
    · rintro (⟨i, -, hi⟩ | h1)
      · obtain ⟨h1, h2, h3⟩ := mem_pairs.1 hi
        exact ⟨h1, h2, h3.cp h⟩
      · exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
  rw [h1, Finset.sum_union, Finset.sum_biUnion]
  · rw [Finset.sum_congr rfl fun i _ => (sum_good_om h hAV hB hb i).symm]; rfl
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hq
    exact hij ((mem_pairs.1 hq).2.2.uniq h (mem_pairs.1 hp).2.2.B_sub)
  · rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hp
    exact (mem_pairs.1 hq).2.2.2 i (mem_pairs.1 hi).2.2

/-- A system with `#(A i) ≤ a` and `#(B i) = b` has at most `C(a+b,b)` pairs. -/
theorem card_le_choose (h : IsISP A B) (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = b) :
    Fintype.card ι ≤ (a + b).choose b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have : Subsingleton ι := ⟨fun i j => (h i j).1 (by
      rw [Finset.card_eq_zero.1 (hB j)]; exact Finset.disjoint_empty_right _)⟩
    simpa using Fintype.card_le_one_iff_subsingleton.2 this
  · have h1 := sum_wt_add_Pbad_le h.T (T_subset A B) hB hb
    have h2 := Pbad_nonneg (T A B) B
    have hC : (0 : ℝ) < ((a + b).choose b : ℕ) := by
      exact_mod_cast Nat.choose_pos (n := a + b) (k := b) (by omega)
    have h3 : ∑ _i : ι, 1 / (((a + b).choose b : ℕ) : ℝ) ≤ ∑ i, wt (T A B) b i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h4 : #(T A B i) ≤ a := (Finset.card_le_card Finset.inter_subset_left).trans (hA i)
      have h5 := Nat.choose_pos (n := #(T A B i) + b) (k := b) (by omega)
      unfold wt
      gcongr
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div] at h3
    have h6 := (h3.trans (by linarith)).trans_eq (rfl : (1 : ℝ) = 1)
    rw [div_le_one hC] at h6
    exact_mod_cast h6

end system

end TuzaGen
