module

public import TuzaSetPair.General.Walk

/-!
# The upper count

`Sact A B a d` is the total weight of the triples `(Y,z,D)` for which `D` is an active set with `d` elements
and `n ≤ (2a+1)(#Y+1)`. By the walk every such triple leads to a bad pair, and `Sact_le` counts how
many triples lead to the same bad pair: `Sact A B a d ≤ mu a b d · Pbad`.
-/

@[expose] public section

namespace TuzaGen

open Finset Tuza

/-- Counting along a relation: every `x ∈ s` is related to some `y ∈ t`, and every `y ∈ t` to at most
`N y` elements of `s`. -/
lemma sum_le_rel {σ τ : Type*} (s : Finset σ) (t : Finset τ) (r : σ → τ → Prop)
    [∀ x y, Decidable (r x y)] (w : σ → ℝ) (w' N : τ → ℝ) (h0 : ∀ y ∈ t, 0 ≤ w' y)
    (h1 : ∀ x ∈ s, ∃ y ∈ t, r x y ∧ w x ≤ w' y)
    (h2 : ∀ y ∈ t, (#(s.filter fun x => r x y) : ℝ) ≤ N y) :
    ∑ x ∈ s, w x ≤ ∑ y ∈ t, N y * w' y := by
  calc ∑ x ∈ s, w x ≤ ∑ x ∈ s, ∑ y ∈ t, if r x y then w' y else 0 := by
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨y, hy, hr, hw⟩ := h1 x hx
        have h3 := Finset.single_le_sum (f := fun y => if r x y then w' y else 0)
          (fun y hy => by split_ifs; exacts [h0 y hy, le_rfl]) hy
        simp only [ite_eq_left hr] at h3
        exact hw.trans h3
    _ = ∑ y ∈ t, ∑ x ∈ s, if r x y then w' y else 0 := Finset.sum_comm
    _ ≤ _ := by
        refine Finset.sum_le_sum fun y hy => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (h2 y hy) (h0 y hy)

lemma sum_union_le {σ : Type*} [DecidableEq σ] (s t : Finset σ) (w : σ → ℝ) (h : ∀ x, 0 ≤ w x) :
    ∑ x ∈ s ∪ t, w x ≤ ∑ x ∈ s, w x + ∑ x ∈ t, w x := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => h x)

/-- `om n s ≤ 2a · om n (s+1)` if `n ≤ (2a+1)(s+1)`. -/
lemma om_le_succ {n s a : ℕ} (hs : s + 1 < n) (h : n ≤ (2 * a + 1) * (s + 1)) :
    om n s ≤ 2 * a * om n (s + 1) := by
  obtain ⟨k, hk⟩ : ∃ k, n = (s + 1) + (k + 1) := ⟨n - s - 2, by omega⟩
  have h1 := (mul_om_right n s).trans (mul_om_left hk).symm
  have h2 : k + 1 ≤ 2 * a * (s + 1) := by
    have : (2 * a + 1) * (s + 1) = 2 * a * (s + 1) + (s + 1) := by ring
    omega
  have h3 : ((k + 1 : ℕ) : ℝ) ≤ 2 * a * ((s + 1 : ℕ) : ℝ) := by exact_mod_cast h2
  have h4 : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  refine le_of_mul_le_mul_left ?_ h4
  rw [h1]
  calc ((k + 1 : ℕ) : ℝ) * om n (s + 1) ≤ (2 * a * ((s + 1 : ℕ) : ℝ)) * om n (s + 1) :=
        mul_le_mul_of_nonneg_right h3 (om_nonneg _ _)
    _ = _ := by ring

variable {ι α : Type*} [Fintype ι] [DecidableEq α] {A B : ι → Finset α} {a b : ℕ}

open Classical in
/-- The triples `(Y,z,x)`, `Y ⊆ V`, `z, x ∈ V`, with the property `P` and `n ≤ (2a+1)(#Y+1)`. -/
noncomputable def triples (B : ι → Finset α) (a : ℕ) (P : Finset α → α → α → Prop) :
    Finset (Finset α × α × α) :=
  ((vset B).powerset ×ˢ vset B ×ˢ vset B).filter fun t =>
    P t.1 t.2.1 t.2.2 ∧ #(vset B) ≤ (2 * a + 1) * (#t.1 + 1)

lemma mem_triples {P : Finset α → α → α → Prop} {t : Finset α × α × α} :
    t ∈ triples B a P ↔ t.1 ⊆ vset B ∧ t.2.1 ∈ vset B ∧ t.2.2 ∈ vset B ∧ P t.1 t.2.1 t.2.2 ∧
      #(vset B) ≤ (2 * a + 1) * (#t.1 + 1) := by
  simp [triples, and_assoc]

/-- The weight of a set of triples. -/
noncomputable def W3 (B : ι → Finset α) (a : ℕ) (P : Finset α → α → α → Prop) : ℝ :=
  ∑ t ∈ triples B a P, om #(vset B) #t.1

lemma W3_nonneg (B : ι → Finset α) (a : ℕ) (P : Finset α → α → α → Prop) : 0 ≤ W3 B a P :=
  Finset.sum_nonneg fun _ _ => om_nonneg _ _

lemma W3_or_le {P P1 P2 : Finset α → α → α → Prop} (h : ∀ Y z x, P Y z x → P1 Y z x ∨ P2 Y z x) :
    W3 B a P ≤ W3 B a P1 + W3 B a P2 := by
  classical
  refine le_trans ?_ (sum_union_le _ _ _ fun _ => om_nonneg _ _)
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun _ _ _ => om_nonneg _ _
  rw [mem_triples] at ht
  rw [Finset.mem_union, mem_triples, mem_triples]
  obtain ⟨h1, h2, h3, h4, h5⟩ := ht
  rcases h _ _ _ h4 with h6 | h6
  · exact Or.inl ⟨h1, h2, h3, h6, h5⟩
  · exact Or.inr ⟨h1, h2, h3, h6, h5⟩

lemma Good.inter_eq {i : ι} {Y Y' : Finset α} {z x : α} (g : Good A B i Y z) (hx : x ∈ A i)
    (hY : Y' ⊆ Y) : A i ∩ insert x Y' = {x} := by
  ext w
  rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact h2
    · exact absurd (hY h2) (g.notMem_A h1)
  · rintro rfl; exact ⟨hx, Or.inl rfl⟩

/-! ### The three kinds of ends -/

/-- The first kind: `(Y+x, z)` is bad. -/
def E1 (A B : ι → Finset α) (Y : Finset α) (z x : α) : Prop :=
  ∃ h, Good A B h Y z ∧ x ∈ A h ∧ Bad A B (insert x Y) z

/-- The second kind: `(Y,x)` is bad. -/
def E2 (A B : ι → Finset α) (Y : Finset α) (z x : α) : Prop :=
  ∃ h, Good A B h Y z ∧ x ∈ A h ∧ Bad A B Y x

/-- The third kind: `(Y-y+x, z)` is bad and `(Y-y+x, y)` is good. -/
def E3 (A B : ι → Finset α) (Y : Finset α) (z x : α) : Prop :=
  ∃ h, Good A B h Y z ∧ x ∈ A h ∧ ∃ y ∈ Y, y ∉ B h ∧ Bad A B (insert x (Y.erase y)) z ∧
    ∃ g, Good A B g (insert x (Y.erase y)) y

/-- Some bad pair appears. -/
def ET (A B : ι → Finset α) (Y : Finset α) (z x : α) : Prop :=
  ∃ h, Good A B h Y z ∧ x ∈ A h ∧ ∃ U v, Term A B Y z h x U v

lemma ET_or {Y : Finset α} {z x : α} (h : ET A B Y z x) :
    E1 A B Y z x ∨ E2 A B Y z x ∨ E3 A B Y z x := by
  obtain ⟨h, hg, hx, U, v, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, y, hy, hyB, rfl, hgy⟩⟩ := h
  · exact Or.inl ⟨h, hg, hx, hb⟩
  · exact Or.inr (Or.inl ⟨h, hg, hx, hb⟩)
  · exact Or.inr (Or.inr ⟨h, hg, hx, y, hy, hyB, hb, hgy⟩)

lemma Bad.mem_pairs {Y : Finset α} {z : α} (h : Bad A B Y z) : (Y, z) ∈ pairs B (Bad A B) :=
  TuzaGen.mem_pairs.2 ⟨h.1.1, h.1.2.1, h⟩

lemma W3_E1 (hs : IsISP A B) (hB : ∀ i, #(B i) = b) :
    W3 B a (E1 A B) ≤ b * (2 * a) * Pbad A B := by
  classical
  have h1 := sum_le_rel (triples B a (E1 A B)) (pairs B (Bad A B))
    (fun t p => p = (insert t.2.2 t.1, t.2.1)) (fun t => om #(vset B) #t.1)
    (fun p => 2 * a * om #(vset B) #p.1) (fun _ => b)
    (fun p _ => by have := om_nonneg #(vset B) #p.1; positivity) ?_ ?_
  · refine h1.trans (le_of_eq ?_)
    rw [Pbad, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rintro ⟨Y, z, x⟩ ht
    obtain ⟨hY, hz, hx, ⟨h, hg, hxA, hb⟩, hr⟩ := mem_triples.1 ht
    have hxY : x ∉ Y := hg.notMem_A hxA
    refine ⟨_, hb.mem_pairs, rfl, ?_⟩
    change om _ #Y ≤ 2 * a * om _ #(insert x Y)
    rw [Finset.card_insert_of_notMem hxY]
    refine om_le_succ ?_ hr
    have h2 : insert z (insert x Y) ⊆ vset B := Finset.insert_subset hz (Finset.insert_subset hx hY)
    have h3 := Finset.card_le_card h2
    rw [Finset.card_insert_of_notMem hb.1.2.2.1, Finset.card_insert_of_notMem hxY] at h3
    omega
  · rintro ⟨U, v⟩ hp
    have hb : Bad A B U v := (mem_pairs.1 hp).2.2
    refine Nat.cast_le.2 (le_trans ?_ (card_one_le hs hB (z := v) hb.1.2.2.2.1))
    refine Finset.card_le_card_of_forall_subsingleton
      (fun t i => Good A B i t.1 t.2.1 ∧ t.2.2 ∈ A i) ?_ ?_
    · rintro ⟨Y, z, x⟩ ht
      obtain ⟨ht, he⟩ := Finset.mem_filter.1 ht
      obtain ⟨-, -, -, ⟨h, hg, hxA, -⟩, -⟩ := mem_triples.1 ht
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      refine ⟨h, Finset.mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, hg, hxA⟩
      · exact hg.B_sub.trans (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
      · rw [hg.inter_eq hxA le_rfl, Finset.card_singleton]
    · rintro i - ⟨Y, z, x⟩ ⟨ht, hg, hx⟩ ⟨Y', z', x'⟩ ⟨ht', hg', hx'⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Finset.mem_filter.1 ht).2
      obtain ⟨h1', h2'⟩ := Prod.mk.inj (Finset.mem_filter.1 ht').2
      have hg : Good A B i Y z := hg
      have hg' : Good A B i Y' z' := hg'
      have hx : x ∈ A i := hx
      have hx' : x' ∈ A i := hx'
      have h1 : U = insert x Y := h1
      have h1' : U = insert x' Y' := h1'
      have e1 := hg.inter_eq hx le_rfl
      have e2 := hg'.inter_eq hx' le_rfl
      rw [← h1] at e1
      rw [← h1', e1] at e2
      obtain rfl := Finset.singleton_injective e2
      have e3 : Y = U.erase x := by rw [h1, Finset.erase_insert (hg.notMem_A hx)]
      have e4 : Y' = U.erase x := by rw [h1', Finset.erase_insert (hg'.notMem_A hx')]
      rw [e3, e4]
      exact Prod.ext rfl (Prod.ext (h2.symm.trans h2') rfl)

lemma W3_E2 (hs : IsISP A B) (hA : ∀ i, #(A i) ≤ a) :
    W3 B a (E2 A B) ≤ (a + 1 : ℕ) * Pbad A B := by
  classical
  have h1 := sum_le_rel (triples B a (E2 A B)) (pairs B (Bad A B))
    (fun t p => p = (t.1, t.2.2)) (fun t => om #(vset B) #t.1)
    (fun p => om #(vset B) #p.1) (fun _ => ((a + 1 : ℕ) : ℝ)) (fun p _ => om_nonneg _ _) ?_ ?_
  · refine h1.trans (le_of_eq ?_)
    rw [Pbad, Finset.mul_sum]
  · rintro ⟨Y, z, x⟩ ht
    obtain ⟨-, -, -, ⟨h, hg, hxA, hb⟩, -⟩ := mem_triples.1 ht
    exact ⟨_, hb.mem_pairs, rfl, le_rfl⟩
  · rintro ⟨U, v⟩ -
    refine Nat.cast_le.2 (le_trans ?_ (card_good_z_le hs hA U))
    refine Finset.card_le_card_of_injOn (fun t => t.2.1) ?_ ?_
    · rintro ⟨Y, z, x⟩ ht
      obtain ⟨ht, he⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
      obtain ⟨-, hz, -, ⟨h, hg, -, -⟩, -⟩ := mem_triples.1 ht
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hz, h, hg⟩)
    · rintro ⟨Y, z, x⟩ ht ⟨Y', z', x'⟩ ht' hz
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).2
      obtain ⟨h1', h2'⟩ := Prod.mk.inj (Finset.mem_filter.1 (Finset.mem_coe.1 ht')).2
      exact Prod.ext (h1.symm.trans h1') (Prod.ext hz (h2.symm.trans h2'))

lemma W3_E3 (hs : IsISP A B) (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = b) :
    W3 B a (E3 A B) ≤ (b * (a + 1) : ℕ) * Pbad A B := by
  classical
  have h1 := sum_le_rel (triples B a (E3 A B)) (pairs B (Bad A B))
    (fun t p => p.2 = t.2.1 ∧ ∃ h y, Good A B h t.1 t.2.1 ∧ t.2.2 ∈ A h ∧ y ∈ t.1 ∧ y ∉ B h ∧
      p.1 = insert t.2.2 (t.1.erase y) ∧ ∃ g, Good A B g p.1 y)
    (fun t => om #(vset B) #t.1)
    (fun p => om #(vset B) #p.1) (fun _ => ((b * (a + 1) : ℕ) : ℝ)) (fun p _ => om_nonneg _ _) ?_ ?_
  · refine h1.trans (le_of_eq ?_)
    rw [Pbad, Finset.mul_sum]
  · rintro ⟨Y, z, x⟩ ht
    obtain ⟨-, -, -, ⟨h, hg, hxA, y, hyY, hyB, hb, hgy⟩, -⟩ := mem_triples.1 ht
    refine ⟨_, hb.mem_pairs, ⟨rfl, h, y, hg, hxA, hyY, hyB, rfl, hgy⟩, le_of_eq ?_⟩
    change om _ #Y = om _ #(insert x (Y.erase y))
    have hxY : x ∉ Y := hg.notMem_A hxA
    have hyY : y ∈ Y := hyY
    have := Finset.card_pos.2 ⟨y, hyY⟩
    rw [Finset.card_insert_of_notMem fun h => hxY (Finset.mem_erase.1 h).2,
      Finset.card_erase_of_mem hyY]
    congr 1; omega
  · rintro ⟨U, v⟩ hp
    have hb : Bad A B U v := (mem_pairs.1 hp).2.2
    have hcard := Nat.mul_le_mul (card_one_le hs hB (z := v) hb.1.2.2.2.1) (card_good_z_le hs hA U)
    rw [← Finset.card_product] at hcard
    refine Nat.cast_le.2 (le_trans ?_ hcard)
    refine Finset.card_le_card_of_forall_subsingleton
      (fun t q => Good A B q.1 t.1 t.2.1 ∧ t.2.2 ∈ A q.1 ∧ q.2 ∈ t.1 ∧
        U = insert t.2.2 (t.1.erase q.2)) ?_ ?_
    · rintro ⟨Y, z, x⟩ ht
      obtain ⟨-, hzv, h, y, hg, hxA, hyY, hyB, hU, g, hgy⟩ := Finset.mem_filter.1 ht
      have hU : U = insert x (Y.erase y) := hU
      have hzv : v = z := hzv
      refine ⟨(h, y), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨mem_univ _, ?_, ?_⟩,
        Finset.mem_filter.2 ⟨subset_vset B g hgy.memB, g, hgy⟩⟩, hg, hxA, hyY, hU⟩
      · intro w hw
        have h2 := hg.B_sub hw
        rw [Finset.mem_insert] at h2
        rw [hU, hzv, Finset.mem_insert, Finset.mem_insert, Finset.mem_erase]
        rcases h2 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inr ⟨by rintro rfl; exact hyB hw, h2⟩)
      · change #(A h ∩ U) = 1
        rw [hU, hg.inter_eq hxA (Finset.erase_subset _ _), Finset.card_singleton]
    · rintro ⟨i, y⟩ - ⟨Y, z, x⟩ ⟨ht, hg, hx, hy, h1⟩ ⟨Y', z', x'⟩ ⟨ht', hg', hx', hy', h1'⟩
      have h2 : v = z := (Finset.mem_filter.1 ht).2.1
      have h2' : v = z' := (Finset.mem_filter.1 ht').2.1
      have hg : Good A B i Y z := hg
      have hg' : Good A B i Y' z' := hg'
      have hx : x ∈ A i := hx
      have hx' : x' ∈ A i := hx'
      have hy : y ∈ Y := hy
      have hy' : y ∈ Y' := hy'
      have h1 : U = insert x (Y.erase y) := h1
      have h1' : U = insert x' (Y'.erase y) := h1'
      have e1 := hg.inter_eq hx (Finset.erase_subset y Y)
      have e2 := hg'.inter_eq hx' (Finset.erase_subset y Y')
      rw [← h1] at e1
      rw [← h1', e1] at e2
      obtain rfl := Finset.singleton_injective e2
      have e3 : Y = insert y (U.erase x) := by
        rw [h1, Finset.erase_insert fun h => hg.notMem_A hx (Finset.mem_erase.1 h).2,
          Finset.insert_erase hy]
      have e4 : Y' = insert y (U.erase x) := by
        rw [h1', Finset.erase_insert fun h => hg'.notMem_A hx' (Finset.mem_erase.1 h).2,
          Finset.insert_erase hy']
      rw [e3, e4]
      exact Prod.ext rfl (Prod.ext (h2.symm.trans h2') rfl)

lemma W3_ET (hs : IsISP A B) (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = b) :
    W3 B a (ET A B) ≤ ((3 * b + 1) * (a + 1) : ℕ) * Pbad A B := by
  have h1 : W3 B a (ET A B) ≤ W3 B a (E1 A B) + W3 B a (fun Y z x => E2 A B Y z x ∨ E3 A B Y z x) :=
    W3_or_le fun Y z x h => ET_or h
  have h2 : W3 B a (fun Y z x => E2 A B Y z x ∨ E3 A B Y z x) ≤ W3 B a (E2 A B) + W3 B a (E3 A B) :=
    W3_or_le fun Y z x h => h
  have h3 := W3_E1 (a := a) hs hB
  have h4 := W3_E2 hs hA
  have h5 := W3_E3 hs hA hB
  have h6 : (b * (2 * a) + (a + 1 : ℕ) + (b * (a + 1) : ℕ) : ℝ) ≤ ((3 * b + 1) * (a + 1) : ℕ) := by
    push_cast
    nlinarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b), (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have h7 := mul_le_mul_of_nonneg_right h6 (Pbad_nonneg A B)
  rw [add_mul, add_mul] at h7
  linarith

/-! ### All ends of walks -/

/-- The second possibility in `End`. -/
def EB (A B : ι → Finset α) (Y : Finset α) (z x : α) : Prop :=
  ∃ h, Good A B h Y z ∧ x ∈ A h ∧ ∃ y ∈ (B h).erase z, ∃ g, Good A B g (insert x (Y.erase y)) y ∧
    x ∈ B g ∧ z ∈ A g ∧ ∃ U v, Term A B (insert x (Y.erase y)) y g z U v

lemma W3_EB (hs : IsISP A B) (hB : ∀ i, #(B i) = b) :
    W3 B a (EB A B) ≤ (b - 1 : ℕ) * W3 B a (ET A B) := by
  classical
  have h1 := sum_le_rel (triples B a (EB A B)) (triples B a (ET A B))
    (fun t t' => t'.2.2 = t.2.1 ∧ ∃ g, Good A B g t'.1 t'.2.1 ∧ t'.2.1 ∈ t.1 ∧ t.2.2 ∉ t.1 ∧
      t'.1 = insert t.2.2 (t.1.erase t'.2.1) ∧ t.2.2 ∈ (B g).erase t'.2.1)
    (fun t => om #(vset B) #t.1)
    (fun t => om #(vset B) #t.1) (fun _ => ((b - 1 : ℕ) : ℝ)) (fun p _ => om_nonneg _ _) ?_ ?_
  · refine h1.trans (le_of_eq ?_)
    rw [W3, Finset.mul_sum]
  · rintro ⟨Y, z, x⟩ ht
    obtain ⟨-, hz, -, ⟨h, hg, hxA, y, hy, g, hgy, hxg, hzg, hT⟩, hr⟩ := mem_triples.1 ht
    have hxY : x ∉ Y := hg.notMem_A hxA
    have hyY : y ∈ Y := hg.erase_sub hy
    have hxy : x ≠ y := by rintro rfl; exact hxY hyY
    have hc : #(insert x (Y.erase y)) = #Y := by
      have := Finset.card_pos.2 ⟨y, hyY⟩
      rw [Finset.card_insert_of_notMem fun h => hxY (Finset.mem_erase.1 h).2,
        Finset.card_erase_of_mem hyY]
      omega
    refine ⟨(insert x (Y.erase y), y, z), mem_triples.2 ⟨hgy.sub, subset_vset B g hgy.memB, hz,
      ⟨g, hgy, hzg, hT⟩, ?_⟩, ⟨rfl, g, hgy, hyY, hxY, rfl, Finset.mem_erase.2 ⟨hxy, hxg⟩⟩, ?_⟩
    · change _ ≤ (2 * a + 1) * (#(insert x (Y.erase y)) + 1)
      rw [hc]; exact hr
    · change om _ #Y ≤ om _ #(insert x (Y.erase y))
      rw [hc]
  · rintro ⟨Y', y, z'⟩ ht'
    obtain ⟨-, -, -, ⟨g, hg, -, -⟩, -⟩ := mem_triples.1 ht'
    have hg : Good A B g Y' y := hg
    have hc : #((B g).erase y) = b - 1 := by rw [Finset.card_erase_of_mem hg.memB, hB]
    refine Nat.cast_le.2 (le_trans ?_ hc.le)
    refine Finset.card_le_card_of_injOn (fun t => t.2.2) ?_ ?_
    · rintro ⟨Y, z, x⟩ ht
      obtain ⟨-, -, g', hg', -, -, -, hx⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
      obtain rfl := hg.uniq hs hg'.B_sub
      exact Finset.mem_coe.2 hx
    · rintro ⟨Y1, z1, x1⟩ ht1 ⟨Y2, z2, x2⟩ ht2 hx
      obtain ⟨-, hz1, -, -, hy1, hx1, h1, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht1)
      obtain ⟨-, hz2, -, -, hy2, hx2, h2, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht2)
      have hx : x1 = x2 := hx
      subst hx
      have h1 : Y' = insert x1 (Y1.erase y) := h1
      have h2 : Y' = insert x1 (Y2.erase y) := h2
      have hx1 : x1 ∉ Y1 := hx1
      have hx2 : x1 ∉ Y2 := hx2
      have hy1 : y ∈ Y1 := hy1
      have hy2 : y ∈ Y2 := hy2
      have hz1 : z' = z1 := hz1
      have hz2 : z' = z2 := hz2
      have e3 : Y1 = insert y (Y'.erase x1) := by
        rw [h1, Finset.erase_insert fun h => hx1 (Finset.mem_erase.1 h).2, Finset.insert_erase hy1]
      have e4 : Y2 = insert y (Y'.erase x1) := by
        rw [h2, Finset.erase_insert fun h => hx2 (Finset.mem_erase.1 h).2, Finset.insert_erase hy2]
      rw [e3, e4, ← hz1, ← hz2]

lemma W3_End (hs : IsISP A B) (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = b) (hb : 1 ≤ b) :
    W3 B a (End A B) ≤ (b * ((3 * b + 1) * (a + 1)) : ℕ) * Pbad A B := by
  have h1 : W3 B a (End A B) ≤ W3 B a (ET A B) + W3 B a (EB A B) := by
    refine W3_or_le ?_
    rintro Y z x ⟨h, hg, hx, hT | hT⟩
    · exact Or.inl ⟨h, hg, hx, hT⟩
    · exact Or.inr ⟨h, hg, hx, hT⟩
  have h2 := W3_EB (a := a) hs hB
  have h3 := W3_ET hs hA hB
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h2
  calc W3 B a (End A B) ≤ ((c + 1 : ℕ) : ℝ) * W3 B a (ET A B) := by push_cast; linarith
    _ ≤ ((c + 1 : ℕ) : ℝ) * (((3 * (c + 1) + 1) * (a + 1) : ℕ) * Pbad A B) := by gcongr
    _ = _ := by push_cast; ring

/-! ### Active sets -/

open Classical in
/-- The triples `(Y,z,D)` with an active set `D` of size `d`, and `n ≤ (2a+1)(#Y+1)`. -/
noncomputable def acts (A B : ι → Finset α) (a d : ℕ) : Finset (Finset α × α × Finset α) :=
  ((vset B).powerset ×ˢ vset B ×ˢ (vset B).powerset).filter fun t =>
    (∃ i, Act A B i t.1 t.2.1 t.2.2) ∧ #t.2.2 = d ∧ #(vset B) ≤ (2 * a + 1) * (#t.1 + 1)

lemma mem_acts {d : ℕ} {t : Finset α × α × Finset α} : t ∈ acts A B a d ↔ t.1 ⊆ vset B ∧
    t.2.1 ∈ vset B ∧ t.2.2 ⊆ vset B ∧ (∃ i, Act A B i t.1 t.2.1 t.2.2) ∧ #t.2.2 = d ∧
      #(vset B) ≤ (2 * a + 1) * (#t.1 + 1) := by
  simp [acts, and_assoc]

/-- The total weight of the triples in `acts`. -/
noncomputable def Sact (A B : ι → Finset α) (a d : ℕ) : ℝ := ∑ t ∈ acts A B a d, om #(vset B) #t.1

/-- The factor in the upper count. -/
def mu (a b d : ℕ) : ℕ :=
  (∑ j ∈ range d, ((b - 1) * a) ^ j * a.choose (d - 1 - j)) * (b * ((3 * b + 1) * (a + 1)))

open Classical in
/-- For a given start `(Y0,z)` and a given set `S` there are few active sets `D ⊇ S`. -/
lemma card_D_le (hs : IsISP A B) (hA : ∀ i, #(A i) ≤ a) {d j : ℕ} (Y0 S : Finset α) (z : α)
    (hS : #S = j + 1) :
    #((acts A B a d).filter fun t => t.1 = Y0 ∧ t.2.1 = z ∧ S ⊆ t.2.2) ≤ a.choose (d - 1 - j) := by
  rcases Finset.eq_empty_or_nonempty
    ((acts A B a d).filter fun t => t.1 = Y0 ∧ t.2.1 = z ∧ S ⊆ t.2.2) with h0 | ⟨t0, ht0⟩
  · rw [h0]; simp
  obtain ⟨ht0, e1, e2, -⟩ := Finset.mem_filter.1 ht0
  obtain ⟨-, -, -, ⟨i, hi⟩, -⟩ := mem_acts.1 ht0
  have hi := hi.1
  rw [e1, e2] at hi
  refine le_trans ?_ (Nat.choose_le_choose (d - 1 - j) (hA i))
  rw [← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun t => t.2.2 \ S) ?_ ?_
  · rintro ⟨Y, w, D⟩ ht
    obtain ⟨ht, h1, h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
    obtain ⟨-, -, -, ⟨i', hi', -, f, hf, -⟩, hd, -⟩ := mem_acts.1 ht
    have h1 : Y = Y0 := h1
    have h2 : w = z := h2
    have h3 : S ⊆ D := h3
    have hf : B f ∩ A i' = D := hf
    have hi' : Good A B i' Y w := hi'
    have hd : #D = d := hd
    subst h1 h2
    obtain rfl := hi.uniq hs hi'.B_sub
    refine Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨?_, ?_⟩)
    · exact Finset.sdiff_subset.trans (hf ▸ Finset.inter_subset_right)
    · rw [Finset.card_sdiff_of_subset h3, hd, hS]; omega
  · rintro ⟨Y, w, D⟩ ht ⟨Y', w', D'⟩ ht' he
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
    obtain ⟨-, h1', h2', h3'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht')
    have he : D \ S = D' \ S := he
    have h3 : S ⊆ D := h3
    have h3' : S ⊆ D' := h3'
    have hD : D = D' := by
      rw [← Finset.sdiff_union_of_subset h3, ← Finset.sdiff_union_of_subset h3', he]
    exact Prod.ext (h1.trans h1'.symm) (Prod.ext (h2.trans h2'.symm) hD)

/-- (4a) The upper count. -/
theorem Sact_le (hs : IsISP A B) (hAV : ∀ i, A i ⊆ vset B) (hA : ∀ i, #(A i) ≤ a)
    (hB : ∀ i, #(B i) = b) (hb : 1 ≤ b) (d : ℕ) : Sact A B a d ≤ mu a b d * Pbad A B := by
  classical
  have h1 := sum_le_rel (acts A B a d) (range d ×ˢ triples B a (End A B))
    (fun t q => q.2.2.1 = t.2.1 ∧ ∃ P, (t.1, P) ∈ Back A B q.2.2.1 q.1 q.2.1 ∧ #P = q.1 ∧
      P ⊆ t.2.2 ∧ q.2.2.2 ∈ t.2.2 ∧ q.2.2.2 ∉ P)
    (fun t => om #(vset B) #t.1) (fun q => om #(vset B) #q.2.1)
    (fun q => ((((b - 1) * a) ^ q.1 * a.choose (d - 1 - q.1) : ℕ) : ℝ))
    (fun q _ => om_nonneg _ _) ?_ ?_
  · refine h1.trans ?_
    rw [Finset.sum_product]
    simp only
    have h2 : ∑ j ∈ range d, ∑ t ∈ triples B a (End A B),
        ((((b - 1) * a) ^ j * a.choose (d - 1 - j) : ℕ) : ℝ) * om #(vset B) #t.1 =
        ((∑ j ∈ range d, ((b - 1) * a) ^ j * a.choose (d - 1 - j) : ℕ) : ℝ) * W3 B a (End A B) := by
      rw [Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [W3, Finset.mul_sum]
    rw [h2, mu, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (W3_End hs hA hB hb) (Nat.cast_nonneg _)
  · rintro ⟨Y0, z, D⟩ ht
    obtain ⟨hY0, hz, hDV, ⟨i0, hact⟩, hd, hr⟩ := mem_acts.1 ht
    have hd : #D = d := hd
    have hz : z ∈ vset B := hz
    have hDV : D ⊆ vset B := hDV
    obtain ⟨j, hj, Y, P, x, hback, hP, hPD, hxD, hxP, hE⟩ := walk hs hAV hB hact
    have hc : #Y0 = #Y := card_of_mem_Back j Y _ hback
    have hYV : Y ⊆ vset B := by obtain ⟨h, hg, -⟩ := hE; exact hg.sub
    refine ⟨(j, Y, z, x), Finset.mem_product.2 ⟨Finset.mem_range.2 (hd ▸ hj), mem_triples.2
      ⟨hYV, hz, hDV hxD, hE, ?_⟩⟩, ⟨rfl, P, hback, hP, hPD, hxD, hxP⟩, ?_⟩
    · change _ ≤ (2 * a + 1) * (#Y + 1)
      rw [← hc]; exact hr
    · change om _ #Y0 ≤ om _ #Y
      rw [hc]
  · rintro ⟨j, Y, z, x⟩ -
    refine Nat.cast_le.2 ?_
    have h2 := (Finset.card_biUnion_le_card_mul (Back A B z j Y)
      (fun q => if #q.2 = j ∧ x ∉ q.2 then (acts A B a d).filter fun t =>
        t.1 = q.1 ∧ t.2.1 = z ∧ insert x q.2 ⊆ t.2.2 else ∅) (a.choose (d - 1 - j)) ?_).trans
        (Nat.mul_le_mul_right _ (card_Back_le hs hA hB z j Y))
    · refine (Finset.card_le_card ?_).trans h2
      rintro ⟨Y0, z', D⟩ ht
      obtain ⟨ht, hz, P, hback, hP, hPD, hxD, hxP⟩ := Finset.mem_filter.1 ht
      refine Finset.mem_biUnion.2 ⟨(Y0, P), hback, ?_⟩
      rw [ite_eq_left ⟨hP, hxP⟩]
      exact Finset.mem_filter.2 ⟨ht, rfl, hz.symm, Finset.insert_subset hxD hPD⟩
    · intro q _
      by_cases hq : #q.2 = j ∧ x ∉ q.2
      · rw [ite_eq_left hq]
        exact card_D_le hs hA _ _ _ (by rw [Finset.card_insert_of_notMem hq.2, hq.1])
      · rw [ite_eq_right hq]; simp

end TuzaGen
