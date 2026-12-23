module

public import TuzaSetPair.Two.Orders

/-!
# The weighted form of Bollobás's inequality for `b = 2`

For every finite intersecting set-pair system with `|B i| = 2` we have `∑ i, kappa A B i ≤ 1`.
Without the terms `phi` this is Bollobás's inequality. For a random order there are events
`evE i`, `evP i u`, `evQ i u` (`u ∈ A i`). They are pairwise disjoint, and `kappa A B i` is at most
the sum of the probabilities of the events that belong to `i`.
-/

@[expose] public section

namespace Tuza

open Finset

section events

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] {A B : ι → Finset α}

/-- Both elements of `B i` come before all elements of `A i`. -/
def evE (A B : ι → Finset α) (i : ι) (σ : Ord α) : Prop := ∀ w ∈ A i, ∀ x ∈ B i, σ x < σ w

open Classical in
/-- The first three elements of `A i ∪ B i` are `u` and the elements of `B i`, `u` is not the third,
and at least two neighbours of `u` come before `u`. -/
def evP (A B : ι → Finset α) (i : ι) (u : α) (σ : Ord α) : Prop :=
  (∀ w ∈ A i, w ≠ u → ∀ x ∈ B i, σ x < σ w) ∧ (∃ y ∈ B i, σ u < σ y) ∧
    2 ≤ #(univ.filter fun v => Adj B u v ∧ σ v < σ u)

/-- `u` has no neighbour in `B i`, the first three elements of `A i ∪ B i ∪ K A B i u` are `u` and the
elements of `B i`, and `u` is not the third. -/
def evQ (A B : ι → Finset α) (i : ι) (u : α) (σ : Ord α) : Prop :=
  (∀ x ∈ B i, ¬ Adj B u x) ∧ (∀ w ∈ A i, w ≠ u → ∀ x ∈ B i, σ x < σ w) ∧
    (∀ w ∈ K A B i u, ∀ x ∈ B i, σ x < σ w) ∧ ∃ y ∈ B i, σ u < σ y

/-- `z` is the closing element: `z` has a neighbour before it, and no pair lies before `z`. -/
def Cl (B : ι → Finset α) (σ : Ord α) (z : α) : Prop :=
  (∃ v, Adj B z v ∧ σ v < σ z) ∧ ∀ l, ¬ ∀ v ∈ B l, σ v < σ z

omit [Fintype ι] in
lemma Cl.unique {σ : Ord α} {z z' : α} (h : Cl B σ z) (h' : Cl B σ z') : z = z' := by
  have key : ∀ {z z' : α}, Cl B σ z → Cl B σ z' → ¬ σ z < σ z' := by
    rintro z z' ⟨⟨v, ⟨l, hl⟩, hv⟩, -⟩ ⟨-, h'⟩ hlt
    refine h' l fun w hw => ?_
    rw [hl, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hlt
    · exact hv.trans hlt
  exact σ.injective (le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h')))

/-- `y` is the later element of `B i` and the closing element, and `B i` is the only pair that is
closed by `y`. -/
def CE (B : ι → Finset α) (σ : Ord α) (i : ι) (y : α) : Prop :=
  y ∈ B i ∧ (∀ v ∈ B i, σ v ≤ σ y) ∧ Cl B σ y ∧ ∀ l, y ∈ B l → (∀ v ∈ B l, σ v ≤ σ y) → l = i

omit [Fintype ι] [DecidableEq α] in
lemma exists_max (σ : Ord α) {i : ι} (h : #(B i) = 2) :
    ∃ x ∈ B i, ∃ y ∈ B i, σ x < σ y ∧ (∀ v ∈ B i, σ v ≤ σ y) ∧ ∀ v ∈ B i, v ≠ y → v = x := by
  classical
  obtain ⟨p, q, hne, hB⟩ := Finset.card_eq_two.1 h
  have hp : p ∈ B i := by simp [hB]
  have hq : q ∈ B i := by simp [hB]
  rcases lt_or_gt_of_ne (σ.injective.ne hne) with hlt | hlt
  · refine ⟨p, hp, q, hq, hlt, ?_, ?_⟩ <;> intro v hv <;>
      rw [hB, Finset.mem_insert, Finset.mem_singleton] at hv
    · rcases hv with rfl | rfl
      · exact hlt.le
      · exact le_rfl
    · tauto
  · refine ⟨q, hq, p, hp, hlt, ?_, ?_⟩ <;> intro v hv <;>
      rw [hB, Finset.mem_insert, Finset.mem_singleton] at hv
    · rcases hv with rfl | rfl
      · exact le_rfl
      · exact hlt.le
    · tauto

omit [Fintype ι] in
/-- The common part of the events `evE` and `evQ`. -/
lemma ce_of (h : IsISP A B) (hB : ∀ i, #(B i) = 2) {σ : Ord α} {i : ι} {y : α} (hy : y ∈ B i)
    (hmax : ∀ v ∈ B i, σ v ≤ σ y)
    (hcl : ∀ l, l ≠ i → ∀ t ∈ B l, t ∈ A i → ¬ ∀ v ∈ B l, σ v ≤ σ y) : CE B σ i y := by
  refine ⟨hy, hmax, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨x, hx, y', hy', hlt, hmax', h2⟩ := exists_max σ (hB i)
    have : y' = y := σ.injective (le_antisymm (hmax y' hy') (hmax' y hy))
    subst this
    refine ⟨x, ⟨i, ?_⟩, hlt⟩
    ext v
    rw [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hv => or_iff_not_imp_left.2 (h2 v hv), ?_⟩
    rintro (rfl | rfl) <;> assumption
  · intro l hl
    by_cases hli : l = i
    · subst hli; exact lt_irrefl _ (hl y hy)
    · obtain ⟨t, ht, htA⟩ := h.meet hli
      exact hcl l hli t ht htA fun v hv => (hl v hv).le
  · intro l _ hl
    by_contra hli
    obtain ⟨t, ht, htA⟩ := h.meet hli
    exact hcl l hli t ht htA hl

omit [Fintype ι] in
lemma evE_ce (h : IsISP A B) (hB : ∀ i, #(B i) = 2) {σ : Ord α} {i : ι} (hE : evE A B i σ) :
    ∃ y, CE B σ i y ∧ ∀ t ∈ A i, ¬ σ t < σ y := by
  obtain ⟨x, hx, y, hy, hlt, hmax, h2⟩ := exists_max σ (hB i)
  refine ⟨y, ce_of h hB hy hmax fun l _ t ht htA hl => ?_, fun t ht => (hE t ht y hy).asymm⟩
  exact absurd (hE t htA y hy) (not_lt.2 (hl t ht))

lemma evQ_ce (h : IsISP A B) (hB : ∀ i, #(B i) = 2) {σ : Ord α} {i : ι} {u : α}
    (hQ : evQ A B i u σ) :
    ∃ y, CE B σ i y ∧ σ u < σ y ∧ ∀ t ∈ A i, σ t < σ y → t = u := by
  obtain ⟨x, hx, y, hy, hlt, hmax, h2⟩ := exists_max σ (hB i)
  obtain ⟨hj, hT, hK, y', hy', huy'⟩ := hQ
  have huy : σ u < σ y := huy'.trans_le (hmax y' hy')
  have huniq : ∀ t ∈ A i, σ t < σ y → t = u := by
    intro t ht hlt'
    by_contra hne
    exact absurd (hT t ht hne y hy) hlt'.asymm
  refine ⟨y, ce_of h hB hy hmax fun l hl t ht htA hle => ?_, huy, huniq⟩
  have hty : t ≠ y := fun e => h.notMem_A hy (e ▸ htA)
  have htu : t = u := huniq t htA (lt_of_le_of_ne (hle t ht) (σ.injective.ne hty))
  subst htu
  -- the other element of `B l`
  obtain ⟨w, hw⟩ : ∃ w, B l = {t, w} := by
    obtain ⟨p, q, -, hpq⟩ := Finset.card_eq_two.1 (hB l)
    rw [hpq, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨q, hpq⟩
    · exact ⟨p, by rw [hpq, Finset.pair_comm]⟩
  have hwt : w ≠ t := by
    rintro rfl
    have := hB l
    rw [hw, Finset.pair_eq_singleton, Finset.card_singleton] at this
    omega
  have hwl : w ∈ B l := by simp [hw]
  have hadj : Adj B t w := ⟨l, hw⟩
  by_cases hwB : w ∈ B i
  · exact hj w hwB hadj
  · have hwy : σ w < σ y :=
      lt_of_le_of_ne (hle w hwl) (σ.injective.ne fun e => hwB (e ▸ hy))
    by_cases hwA : w ∈ A i
    · exact hwt (huniq w hwA hwy)
    · exact absurd (hK w (mem_K.2 ⟨hwA, hwB, hadj⟩) y hy) hwy.asymm

omit [Fintype ι] in
lemma evP_cl (h : IsISP A B) {σ : Ord α} {i : ι} {u : α}
    (hP : evP A B i u σ) : Cl B σ u := by
  classical
  obtain ⟨hT, ⟨y, hy, huy⟩, h2⟩ := hP
  constructor
  · obtain ⟨v, hv⟩ := Finset.card_pos.1 (lt_of_lt_of_le two_pos h2)
    exact ⟨v, (Finset.mem_filter.1 hv).2⟩
  · intro l hl
    by_cases hli : l = i
    · subst hli; exact absurd (hl y hy) huy.asymm
    · obtain ⟨t, ht, htA⟩ := h.meet hli
      have hne : t ≠ u := by rintro rfl; exact lt_irrefl _ (hl t ht)
      exact absurd ((hT t htA hne y hy).trans (hl t ht)) huy.asymm

omit [Fintype ι] in
lemma ce_evP (hB : ∀ i, #(B i) = 2) {σ : Ord α} {i l : ι} {u y : α} (h : IsISP A B)
    (hC : CE B σ i y) (hP : evP A B l u σ) : False := by
  classical
  obtain rfl := hC.2.2.1.unique (evP_cl h hP)
  obtain ⟨hy, hmax, -, huniq⟩ := hC
  have hsub : (univ.filter fun v => Adj B y v ∧ σ v < σ y) ⊆ (B i).erase y := by
    intro v hv
    obtain ⟨-, ⟨l', hl'⟩, hv⟩ := Finset.mem_filter.1 hv
    have : l' = i := huniq l' (by simp [hl']) (by
      intro w hw
      rw [hl', Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact le_rfl
      · exact hv.le)
    subst this
    refine Finset.mem_erase.2 ⟨?_, by simp [hl']⟩
    rintro rfl; exact lt_irrefl _ hv
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hy, hB i] at h1
  have := hP.2.2.trans h1
  omega

/-- All events: `none` is `evE i`, `(true, u)` is `evP i u` and `(false, u)` is `evQ i u`. -/
def ev (A B : ι → Finset α) : ι × Option (Bool × α) → Ord α → Prop
  | (i, none), σ => evE A B i σ
  | (i, some (true, u)), σ => u ∈ A i ∧ evP A B i u σ
  | (i, some (false, u)), σ => u ∈ A i ∧ evQ A B i u σ

lemma ev_disjoint (h : IsISP A B) (hB : ∀ i, #(B i) = 2) (σ : Ord α)
    (e e' : ι × Option (Bool × α)) (he : ev A B e σ) (he' : ev A B e' σ) : e = e' := by
  -- events of the forms `evE` and `evQ`
  have hCE : ∀ {i l y y'}, CE B σ i y → CE B σ l y' → i = l ∧ y = y' := by
    intro i l y y' h1 h2
    obtain rfl := h1.2.2.1.unique h2.2.2.1
    exact ⟨h2.2.2.2 i h1.1 h1.2.1, rfl⟩
  have hPP : ∀ {i l u v}, u ∈ A i → v ∈ A l → evP A B i u σ → evP A B l v σ → i = l ∧ u = v := by
    intro i l u v hu hv h1 h2
    obtain rfl := (evP_cl h h1).unique (evP_cl h h2)
    refine ⟨?_, rfl⟩
    by_contra hne
    obtain ⟨y', hy', hy'A⟩ := h.meet (i := i) (l := l) (Ne.symm hne)
    obtain ⟨x', hx', hx'A⟩ := h.meet (i := l) (l := i) hne
    have hxu : x' ≠ u := by rintro rfl; exact h.notMem_A hx' hu
    have hyu : y' ≠ u := by rintro rfl; exact h.notMem_A hy' hv
    exact absurd (h1.1 y' hy'A hyu x' hx') (h2.1 x' hx'A hxu y' hy').asymm
  rcases e with ⟨i, _ | ⟨_ | _, u⟩⟩ <;> rcases e' with ⟨l, _ | ⟨_ | _, v⟩⟩
  · obtain ⟨y, hy, -⟩ := evE_ce h hB he
    obtain ⟨y', hy', -⟩ := evE_ce h hB he'
    rw [(hCE hy hy').1]
  · obtain ⟨y, hy, hn⟩ := evE_ce h hB he
    obtain ⟨y', hy', hv, -⟩ := evQ_ce h hB he'.2
    obtain ⟨rfl, rfl⟩ := hCE hy hy'
    exact absurd hv (hn v he'.1)
  · obtain ⟨y, hy, -⟩ := evE_ce h hB he
    exact (ce_evP hB h hy he'.2).elim
  · obtain ⟨y, hy, hn⟩ := evE_ce h hB he'
    obtain ⟨y', hy', hv, -⟩ := evQ_ce h hB he.2
    obtain ⟨rfl, rfl⟩ := hCE hy hy'
    exact absurd hv (hn u he.1)
  · obtain ⟨y, hy, hu, hn⟩ := evQ_ce h hB he.2
    obtain ⟨y', hy', hv, -⟩ := evQ_ce h hB he'.2
    obtain ⟨rfl, rfl⟩ := hCE hy hy'
    rw [hn v he'.1 hv]
  · obtain ⟨y, hy, -⟩ := evQ_ce h hB he.2
    exact (ce_evP hB h hy he'.2).elim
  · obtain ⟨y, hy, -⟩ := evE_ce h hB he'
    exact (ce_evP hB h hy he.2).elim
  · obtain ⟨y, hy, -⟩ := evQ_ce h hB he'.2
    exact (ce_evP hB h hy he.2).elim
  · obtain ⟨rfl, rfl⟩ := hPP he.1 he'.1 he.2 he'.2
    rfl

lemma sum_pr_le_one (h : IsISP A B) (hB : ∀ i, #(B i) = 2) :
    ∑ i, (pr (evE A B i) + ∑ u ∈ A i, (pr (evP A B i u) + pr (evQ A B i u))) ≤ 1 := by
  have h1 := pr_sum_le (s := (univ : Finset (ι × Option (Bool × α)))) (R := ev A B)
    (S := fun _ => True) (fun _ _ _ _ => trivial) (fun e _ e' _ σ => ev_disjoint h hB σ e e')
  rw [pr_of_forall fun _ => trivial, Fintype.sum_prod_type] at h1
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h1
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  refine le_trans (Finset.sum_le_sum fun u hu => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (A i)) fun u _ _ => add_nonneg (pr_nonneg _) (pr_nonneg _))
  exact add_le_add (pr_mono fun σ h => ⟨hu, h⟩) (pr_mono fun σ h => ⟨hu, h⟩)

/-! ### Probabilities -/

omit [DecidableEq α] in
lemma IsMin.lt {σ : Ord α} {S : Finset α} {a w : α} (h : IsMin σ S a) (hw : w ∈ S) (hne : w ≠ a) :
    σ a < σ w := lt_of_le_of_ne (h.2 w hw) (σ.injective.ne hne.symm)

lemma First3.lt {σ : Ord α} {S : Finset α} {a b c : α} (h : First3 σ S a b c) :
    σ a < σ b ∧ σ b < σ c ∧ ∀ w ∈ S, w ≠ a → w ≠ b → w ≠ c → σ c < σ w := by
  obtain ⟨ha, hb, hc⟩ := h
  have hb' := Finset.mem_erase.1 hb.1
  have hc' := Finset.mem_erase.1 hc.1
  exact ⟨ha.lt hb'.2 hb'.1, hb.lt hc'.2 hc'.1, fun w hw h1 h2 h3 =>
    hc.lt (Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, hw⟩⟩) h3⟩

lemma choose_two_cast (m : ℕ) : ((m.choose 2 : ℕ) : ℚ) = m * (m - 1) / 2 := Nat.cast_choose_two ℚ m

section one

variable {i : ι} {x y : α}

omit [Fintype ι] in
lemma pr_evE (h : IsISP A B) (hxy : x ≠ y) (hB : B i = {x, y}) :
    1 / (((#(A i) + 2).choose 2 : ℕ) : ℚ) ≤ pr (evE A B i) := by
  have hx : x ∈ B i := by simp [hB]
  have hy : y ∈ B i := by simp [hB]
  have hcard : #(A i ∪ B i) = #(A i) + 2 := by
    rw [Finset.card_union_of_disjoint (h.disj i), hB, Finset.card_pair hxy]
  have key : ∀ {x y : α}, B i = {x, y} → ∀ σ : Ord α, (True ∧ First2 σ (A i ∪ B i) x y) →
      evE A B i σ := by
    rintro x y hB σ ⟨-, h1, h2⟩ w hw v hv
    have hx : x ∈ B i := by simp [hB]
    have hy : y ∈ B i := by simp [hB]
    have hwx : w ≠ x := by rintro rfl; exact h.notMem_A hx hw
    have hwy : w ≠ y := by rintro rfl; exact h.notMem_A hy hw
    have hwS : w ∈ A i ∪ B i := Finset.mem_union_left _ hw
    rw [hB, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact h1.lt hwS hwx
    · exact h2.lt (Finset.mem_erase.2 ⟨hwx, hwS⟩) hwy
  have h1 := pr_add_le (key hB) (key (hB.trans (Finset.pair_comm x y))) (by
    rintro σ ⟨-, h1, -⟩ ⟨-, h2, -⟩; exact hxy (h1.unique h2))
  rw [pr_first2 (swapInv_true _) (Finset.mem_union_right _ hx) (Finset.mem_union_right _ hy) hxy,
    pr_first2 (swapInv_true _) (Finset.mem_union_right _ hy) (Finset.mem_union_right _ hx) hxy.symm,
    pr_of_forall fun _ => trivial, hcard] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [choose_two_cast]
  push_cast
  have : (0 : ℚ) ≤ #(A i) := Nat.cast_nonneg _
  have h3 : (#(A i) : ℚ) + 2 - 1 ≠ 0 := by linarith
  field_simp
  norm_num

omit [Fintype α] in
lemma K_disj (A B : ι → Finset α) (i : ι) (u : α) : Disjoint (A i ∪ B i) (K A B i u) := by
  refine Finset.disjoint_left.2 fun v hv hK => ?_
  obtain ⟨h1, h2, -⟩ := mem_K.1 hK
  rcases Finset.mem_union.1 hv with h | h
  · exact h1 h
  · exact h2 h

/-- `u` first: then the neighbours of `u` before `u` are the elements counted by `Z₁`. -/
lemma evP_of_u (h : IsISP A B) {u : α} (hB : B i = {x, y}) (hu : u ∈ A i) {σ : Ord α}
    (hZ : 2 ≤ Z σ (A i ∪ B i) (K A B i u) 1) (h3 : First3 σ (A i ∪ B i) u x y) :
    evP A B i u σ := by
  classical
  obtain ⟨h1, h2, h3⟩ := h3.lt
  have hx : x ∈ B i := by simp [hB]
  have hy : y ∈ B i := by simp [hB]
  refine ⟨?_, ⟨y, hy, h1.trans h2⟩, hZ.trans (Finset.card_le_card fun v hv => ?_)⟩
  · intro w hw hwu v hv
    have hwB := h.notMem_B hw
    have hlt : σ y < σ w :=
      h3 w (Finset.mem_union_left _ hw) hwu (fun e => hwB (e ▸ hx)) (fun e => hwB (e ▸ hy))
    rw [hB, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact h2.trans hlt
    · exact hlt
  · obtain ⟨hvK, hv⟩ := Finset.mem_filter.1 hv
    obtain ⟨hvA, -, hadj⟩ := mem_K.1 hvK
    refine Finset.mem_filter.2 ⟨mem_univ _, hadj, ?_⟩
    rw [Nat.lt_one_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hv
    refine lt_of_le_of_ne (not_lt.1 (hv (Finset.mem_union_left _ hu))) (σ.injective.ne ?_)
    rintro rfl; exact hvA hu

open Classical in
/-- `u` second, after `x`: then the neighbours of `u` before `u` are the elements counted by `Z₂`,
and `x` if it is adjacent to `u`. -/
lemma evP_of_x (h : IsISP A B) {u : α} (hB : B i = {x, y}) (hu : u ∈ A i) {σ : Ord α}
    (hZ : (if Adj B u x then 1 else 2) ≤ Z σ (A i ∪ B i) (K A B i u) 2)
    (h3 : First3 σ (A i ∪ B i) x u y) : evP A B i u σ := by
  obtain ⟨h1, h2, h3⟩ := h3.lt
  have hx : x ∈ B i := by simp [hB]
  have hy : y ∈ B i := by simp [hB]
  have hxu : x ≠ u := by rintro rfl; exact h.notMem_A hx hu
  refine ⟨?_, ⟨y, hy, h2⟩, ?_⟩
  · intro w hw hwu v hv
    have hwB := h.notMem_B hw
    have hlt : σ y < σ w :=
      h3 w (Finset.mem_union_left _ hw) (fun e => hwB (e ▸ hx)) hwu (fun e => hwB (e ▸ hy))
    rw [hB, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact (h1.trans h2).trans hlt
    · exact hlt
  · have key : ((K A B i u).filter fun v => #((A i ∪ B i).filter fun w => σ w < σ v) < 2) ⊆
        (univ.filter fun v => Adj B u v ∧ σ v < σ u).erase x := by
      intro v hv
      obtain ⟨hvK, hv⟩ := Finset.mem_filter.1 hv
      obtain ⟨hvA, hvB, hadj⟩ := mem_K.1 hvK
      refine Finset.mem_erase.2 ⟨by rintro rfl; exact hvB hx,
        Finset.mem_filter.2 ⟨mem_univ _, hadj, ?_⟩⟩
      by_contra hcon
      have hlt : σ u < σ v :=
        lt_of_le_of_ne (not_lt.1 hcon) (σ.injective.ne (by rintro rfl; exact hvA hu))
      refine absurd hv (not_lt.2 (Finset.one_lt_card.2 ⟨x, ?_, u, ?_, hxu⟩))
      · exact Finset.mem_filter.2 ⟨Finset.mem_union_right _ hx, h1.trans hlt⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ hu, hlt⟩
    have hc := Finset.card_le_card key
    change Z σ (A i ∪ B i) (K A B i u) 2 ≤ _ at hc
    split_ifs at hZ with hadj
    · have hmem : x ∈ univ.filter fun v => Adj B u v ∧ σ v < σ u :=
        Finset.mem_filter.2 ⟨mem_univ _, hadj, h1⟩
      rw [Finset.card_erase_of_mem hmem] at hc
      omega
    · exact hZ.trans (hc.trans (Finset.card_le_card (Finset.erase_subset _ _)))

/-- `P(evP) ≥ (4k/s - 2(2-j)kθ)/(m(m-1)(m-2))`. -/
lemma pr_evP (h : IsISP A B) {u : α} (hxy : x ≠ y) (hB : B i = {x, y}) (hu : u ∈ A i)
    {m k : ℕ} (hm : #(A i) + 2 = m) (hk : #(K A B i u) = k) :
    (4 * k / (m + k) - 2 * (2 - jj B i u) * k * theta m k : ℚ) / (m * (m - 1) * (m - 2)) ≤
      pr (evP A B i u) := by
  classical
  have hx : x ∈ B i := by simp [hB]
  have hy : y ∈ B i := by simp [hB]
  have hxu : x ≠ u := by rintro rfl; exact h.notMem_A hx hu
  have hyu : y ≠ u := by rintro rfl; exact h.notMem_A hy hu
  have hB' : B i = {y, x} := hB.trans (Finset.pair_comm x y)
  have hxS : x ∈ A i ∪ B i := Finset.mem_union_right _ hx
  have hyS : y ∈ A i ∪ B i := Finset.mem_union_right _ hy
  have huS : u ∈ A i ∪ B i := Finset.mem_union_left _ hu
  have hcard : #(A i ∪ B i) = m := by
    rw [Finset.card_union_of_disjoint (h.disj i), hB, Finset.card_pair hxy, hm]
  have hd := K_disj A B i u
  have hm3 : 3 ≤ m := by have := Finset.card_pos.2 ⟨u, hu⟩; omega
  have hm3' : (3 : ℚ) ≤ m := by exact_mod_cast hm3
  have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg _
  have hD : (0 : ℚ) < m * (m - 1) * (m - 2) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  -- the four orders
  have hsum : pr (fun σ => 2 ≤ Z σ (A i ∪ B i) (K A B i u) 1 ∧ First3 σ (A i ∪ B i) u x y) +
      pr (fun σ => 2 ≤ Z σ (A i ∪ B i) (K A B i u) 1 ∧ First3 σ (A i ∪ B i) u y x) +
      (pr (fun σ => (if Adj B u x then 1 else 2) ≤ Z σ (A i ∪ B i) (K A B i u) 2 ∧
        First3 σ (A i ∪ B i) x u y) +
      pr (fun σ => (if Adj B u y then 1 else 2) ≤ Z σ (A i ∪ B i) (K A B i u) 2 ∧
        First3 σ (A i ∪ B i) y u x)) ≤ pr (evP A B i u) := by
    refine le_trans (add_le_add
      (pr_add_le (U := fun σ => evP A B i u σ ∧ IsMin σ (A i ∪ B i) u) ?_ ?_ ?_)
      (pr_add_le (U := fun σ => evP A B i u σ ∧ ¬ IsMin σ (A i ∪ B i) u) ?_ ?_ ?_))
      (pr_add_le (fun σ h => h.1) (fun σ h => h.1) (fun σ h h' => h'.2 h.2))
    · exact fun σ hσ => ⟨evP_of_u h hB hu hσ.1 hσ.2, hσ.2.1⟩
    · exact fun σ hσ => ⟨evP_of_u h hB' hu hσ.1 hσ.2, hσ.2.1⟩
    · rintro σ ⟨-, -, h1, -⟩ ⟨-, -, h2, -⟩; exact hxy (h1.unique h2)
    · exact fun σ hσ => ⟨evP_of_x h hB hu hσ.1 hσ.2, fun hh => hxu (hσ.2.1.unique hh)⟩
    · exact fun σ hσ => ⟨evP_of_x h hB' hu hσ.1 hσ.2, fun hh => hyu (hσ.2.1.unique hh)⟩
    · rintro σ ⟨-, h1, -⟩ ⟨-, h2, -⟩; exact hxy (h1.unique h2)
  rw [pr_first3 (swapInv_Z hd 1 2) huS hxS hyS hxu.symm hyu.symm hxy,
    pr_first3 (swapInv_Z hd 1 2) huS hyS hxS hyu.symm hxu.symm hxy.symm,
    pr_first3 (swapInv_Z hd 2 _) hxS huS hyS hxu hxy hyu.symm,
    pr_first3 (swapInv_Z hd 2 _) hyS huS hxS hyu hxy.symm hxu.symm, hcard,
    ← add_div, ← add_div, ← add_div] at hsum
  refine le_trans (div_le_div_of_nonneg_right ?_ hD.le) hsum
  have z1 := pr_Z1_two hd
  have z2 : ∀ v : α, 1 - (m * (m - 1) : ℚ) / ((m + k) * (m + k - 1)) -
      (if Adj B u v then 0 else 1) * (2 * k * theta m k) ≤
      pr (fun σ => (if Adj B u v then 1 else 2) ≤ Z σ (A i ∪ B i) (K A B i u) 2) := by
    intro v
    split_ifs
    · have := pr_Z2_one hd (by omega); rw [hcard, hk] at this; linarith
    · have := pr_Z2_two hd (by omega); rw [hcard, hk] at this; linarith
  have hj : (jj B i u : ℚ) = 2 - (if Adj B u x then 0 else 1) - (if Adj B u y then 0 else 1) := by
    unfold jj
    rw [hB, Finset.filter_insert, Finset.filter_singleton]
    by_cases h1 : Adj B u x <;> by_cases h2 : Adj B u y <;> simp [h1, h2, Finset.card_pair hxy] <;> norm_num
  rw [hcard, hk] at z1
  have z2x := z2 x
  have z2y := z2 y
  rw [hj]
  have e : (4 * k / (m + k) : ℚ) = 2 * ((k * (k - 1)) / ((m + k) * (m + k - 1))) +
      2 * (1 - (m * (m - 1) : ℚ) / ((m + k) * (m + k - 1))) := by
    have h1 : (m + k : ℚ) ≠ 0 := by linarith
    have h2 : (m + k - 1 : ℚ) ≠ 0 := by linarith
    field_simp
    ring
  rw [e]
  linarith

/-- `P(evQ) ≥ 4/(s(s-1)(s-2))`. -/
lemma pr_evQ (h : IsISP A B) {u : α} (hxy : x ≠ y) (hB : B i = {x, y}) (hu : u ∈ A i)
    (hj : jj B i u = 0) {m k : ℕ} (hm : #(A i) + 2 = m) (hk : #(K A B i u) = k) :
    (4 : ℚ) / ((m + k) * (m + k - 1) * (m + k - 2)) ≤ pr (evQ A B i u) := by
  classical
  have hx : x ∈ B i := by simp [hB]
  have hy : y ∈ B i := by simp [hB]
  have hxu : x ≠ u := by rintro rfl; exact h.notMem_A hx hu
  have hyu : y ≠ u := by rintro rfl; exact h.notMem_A hy hu
  have hB' : B i = {y, x} := hB.trans (Finset.pair_comm x y)
  have hd := K_disj A B i u
  set S := (A i ∪ B i) ∪ K A B i u with hS
  have hxS : x ∈ S := Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hyS : y ∈ S := Finset.mem_union_left _ (Finset.mem_union_right _ hy)
  have huS : u ∈ S := Finset.mem_union_left _ (Finset.mem_union_left _ hu)
  have hcard : (#S : ℚ) = m + k := by
    rw [hS, Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint (h.disj i), hB,
      Finset.card_pair hxy, hm, hk]
    push_cast; rfl
  have hnadj : ∀ v ∈ B i, ¬ Adj B u v := by
    unfold jj at hj
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hj
    exact fun v hv => hj hv
  have key : ∀ {σ : Ord α}, σ u < σ x ∨ σ u < σ y →
      (∀ w ∈ S, w ≠ x → w ≠ y → w ≠ u → σ x < σ w ∧ σ y < σ w) → evQ A B i u σ := by
    intro σ h1 h2
    have h2' : ∀ w ∈ S, w ∉ B i → w ≠ u → ∀ v ∈ B i, σ v < σ w := by
      intro w hw hwB hwu v hv
      have := h2 w hw (fun e => hwB (e ▸ hx)) (fun e => hwB (e ▸ hy)) hwu
      rw [hB, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact this.1
      · exact this.2
    refine ⟨hnadj, fun w hw hwu => h2' w (Finset.mem_union_left _ (Finset.mem_union_left _ hw))
      (h.notMem_B hw) hwu, fun w hw => ?_, ?_⟩
    · obtain ⟨hwA, hwB, -⟩ := mem_K.1 hw
      exact h2' w (Finset.mem_union_right _ hw) hwB (by rintro rfl; exact hwA hu)
    · rcases h1 with h1 | h1
      · exact ⟨x, hx, h1⟩
      · exact ⟨y, hy, h1⟩
  have hsum : pr (fun σ => True ∧ First3 σ S u x y) + pr (fun σ => True ∧ First3 σ S u y x) +
      (pr (fun σ => True ∧ First3 σ S x u y) + pr (fun σ => True ∧ First3 σ S y u x)) ≤
      pr (evQ A B i u) := by
    refine le_trans (add_le_add
      (pr_add_le (U := fun σ => evQ A B i u σ ∧ IsMin σ S u) ?_ ?_ ?_)
      (pr_add_le (U := fun σ => evQ A B i u σ ∧ ¬ IsMin σ S u) ?_ ?_ ?_))
      (pr_add_le (fun σ h => h.1) (fun σ h => h.1) (fun σ h h' => h'.2 h.2))
    · rintro σ ⟨-, hσ⟩
      obtain ⟨h1, h2, h3⟩ := hσ.lt
      exact ⟨key (Or.inl h1) fun w hw a b c => ⟨h2.trans (h3 w hw c a b), h3 w hw c a b⟩, hσ.1⟩
    · rintro σ ⟨-, hσ⟩
      obtain ⟨h1, h2, h3⟩ := hσ.lt
      exact ⟨key (Or.inr h1) fun w hw a b c => ⟨h3 w hw c b a, h2.trans (h3 w hw c b a)⟩, hσ.1⟩
    · rintro σ ⟨-, -, h1, -⟩ ⟨-, -, h2, -⟩; exact hxy (h1.unique h2)
    · rintro σ ⟨-, hσ⟩
      obtain ⟨h1, h2, h3⟩ := hσ.lt
      exact ⟨key (Or.inr h2) fun w hw a b c =>
        ⟨(h1.trans h2).trans (h3 w hw a c b), h3 w hw a c b⟩, fun hh => hxu (hσ.1.unique hh)⟩
    · rintro σ ⟨-, hσ⟩
      obtain ⟨h1, h2, h3⟩ := hσ.lt
      exact ⟨key (Or.inl h2) fun w hw a b c =>
        ⟨h3 w hw b c a, (h1.trans h2).trans (h3 w hw b c a)⟩, fun hh => hyu (hσ.1.unique hh)⟩
    · rintro σ ⟨-, h1, -⟩ ⟨-, h2, -⟩; exact hxy (h1.unique h2)
  rw [pr_first3 (swapInv_true _) huS hxS hyS hxu.symm hyu.symm hxy,
    pr_first3 (swapInv_true _) huS hyS hxS hyu.symm hxu.symm hxy.symm,
    pr_first3 (swapInv_true _) hxS huS hyS hxu hxy hyu.symm,
    pr_first3 (swapInv_true _) hyS huS hxS hyu hxy.symm hxu.symm,
    pr_of_forall fun _ => trivial, hcard] at hsum
  refine le_trans (le_of_eq ?_) hsum
  ring

/-- `P(evP) + P(evQ) ≥ φ / C(m,2)`. -/
lemma pr_PQ (h : IsISP A B) {u : α} (hxy : x ≠ y) (hB : B i = {x, y}) (hu : u ∈ A i) :
    phi (jj B i u) (#(A i) + 2) #(K A B i u) / ((#(A i) + 2).choose 2 : ℕ) ≤
      pr (evP A B i u) + pr (evQ A B i u) := by
  have hP := pr_evP h hxy hB hu rfl rfl
  have hQ : (if jj B i u = 0 then (1 : ℚ) else 0) * ((4 : ℚ) / ((((#(A i) + 2 : ℕ) : ℚ) + #(K A B i u)) *
      (((#(A i) + 2 : ℕ) : ℚ) + #(K A B i u) - 1) * (((#(A i) + 2 : ℕ) : ℚ) + #(K A B i u) - 2))) ≤
      pr (evQ A B i u) := by
    split_ifs with hj
    · rw [one_mul]; exact pr_evQ h hxy hB hu hj rfl rfl
    · rw [zero_mul]; exact pr_nonneg _
  refine le_trans (le_of_eq ?_) (add_le_add hP hQ)
  have hm3 : 3 ≤ #(A i) + 2 := by have := Finset.card_pos.2 ⟨u, hu⟩; omega
  generalize #(A i) + 2 = m at *
  generalize #(K A B i u) = k at *
  generalize jj B i u = j at *
  clear hP hQ
  have hm3' : (3 : ℚ) ≤ m := by exact_mod_cast hm3
  have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg _
  rw [choose_two_cast]
  unfold phi theta
  have a1 : (m : ℚ) ≠ 0 := by linarith
  have a2 : (m - 1 : ℚ) ≠ 0 := by linarith
  have a3 : (m - 2 : ℚ) ≠ 0 := by linarith
  have b1 : (m + k : ℚ) ≠ 0 := by linarith
  have b2 : (m + k - 1 : ℚ) ≠ 0 := by linarith
  have b3 : (m + k - 2 : ℚ) ≠ 0 := by linarith
  split_ifs with hj
  · subst hj
    field_simp
    ring
  · field_simp
    ring

end one

/-- The weighted inequality, for a finite ground type. -/
lemma weighted_fintype (h : IsISP A B) (hB : ∀ i, #(B i) = 2) : ∑ i, kappa A B i ≤ 1 := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (sum_pr_le_one h hB)
  obtain ⟨x, y, hxy, hBi⟩ := Finset.card_eq_two.1 (hB i)
  unfold kappa
  rw [add_div, Finset.sum_div]
  exact add_le_add (pr_evE h hxy hBi) (Finset.sum_le_sum fun u hu => pr_PQ h hxy hBi hu)

end events

/-! ### Any ground type -/

section map

variable {ι α β : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]
  (A B : ι → Finset α) (e : α ↪ β)

omit [Fintype ι] in
lemma adj_map {u v : α} : Adj (fun i => (B i).map e) (e u) (e v) ↔ Adj B u v := by
  unfold Adj
  refine exists_congr fun l => ?_
  rw [← Finset.map_singleton, ← Finset.map_insert, (Finset.map_injective e).eq_iff]

lemma K_map (i : ι) (u : α) :
    K (fun i => (A i).map e) (fun i => (B i).map e) i (e u) = (K A B i u).map e := by
  ext v
  simp only [mem_K, Finset.mem_map]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨v, rfl⟩ : ∃ w, e w = v := by
      obtain ⟨l, hl⟩ := h3
      have : v ∈ (B l).map e := by
        change (B l).map e = _ at hl
        rw [hl]; simp
      obtain ⟨w, -, hw⟩ := Finset.mem_map.1 this
      exact ⟨w, hw⟩
    exact ⟨v, ⟨fun hv => h1 ⟨v, hv, rfl⟩, fun hv => h2 ⟨v, hv, rfl⟩, (adj_map B e).1 h3⟩, rfl⟩
  · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨by simpa using h1, by simpa using h2, (adj_map B e).2 h3⟩

omit [Fintype ι] in
lemma jj_map (i : ι) (u : α) : jj (fun i => (B i).map e) i (e u) = jj B i u := by
  classical
  unfold jj
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  refine Finset.filter_congr fun v _ => ?_
  exact adj_map (u := u) (v := v) B e

lemma kappa_map (i : ι) :
    kappa (fun i => (A i).map e) (fun i => (B i).map e) i = kappa A B i := by
  unfold kappa
  rw [Finset.sum_map]
  simp only [Finset.card_map, jj_map, K_map]

end map

section

variable {ι α : Type*} [Fintype ι] [DecidableEq α] {A B : ι → Finset α}

/-- **The weighted inequality**, for every finite intersecting set-pair system with `|B i| = 2`. -/
theorem weighted (h : IsISP A B) (hB : ∀ i, #(B i) = 2) : ∑ i, kappa A B i ≤ 1 := by
  set W : Finset α := univ.biUnion fun i => A i ∪ B i with hW
  have hAW : ∀ i, A i ⊆ W := fun i => Finset.subset_union_left.trans
    (Finset.subset_biUnion_of_mem (fun i => A i ∪ B i) (mem_univ i))
  have hBW : ∀ i, B i ⊆ W := fun i => Finset.subset_union_right.trans
    (Finset.subset_biUnion_of_mem (fun i => A i ∪ B i) (mem_univ i))
  let e : W ↪ α := Function.Embedding.subtype _
  let A' : ι → Finset W := fun i => (A i).subtype (· ∈ W)
  let B' : ι → Finset W := fun i => (B i).subtype (· ∈ W)
  have hA' : (fun i => (A' i).map e) = A := by
    funext i; exact Finset.subtype_map_of_mem fun x hx => hAW i hx
  have hB' : (fun i => (B' i).map e) = B := by
    funext i; exact Finset.subtype_map_of_mem fun x hx => hBW i hx
  have h' : IsISP A' B' := by
    intro i j
    rw [← h i j, ← Finset.disjoint_map e]
    rw [show (A' i).map e = A i from congrFun hA' i, show (B' j).map e = B j from congrFun hB' j]
  have hB2 : ∀ i, #(B' i) = 2 := by
    intro i
    rw [← hB i, ← Finset.card_map e, show (B' i).map e = B i from congrFun hB' i]
  have := weighted_fintype h' hB2
  rw [← hA', ← hB']
  simpa only [kappa_map] using this

/-- The weighted inequality for the sets `T i = A i ∩ V`, `V = ⋃ B i`. -/
theorem weighted_T (h : IsISP A B) (hB : ∀ i, #(B i) = 2) : ∑ i, kappa (T A B) B i ≤ 1 :=
  weighted h.T hB

end

end Tuza
