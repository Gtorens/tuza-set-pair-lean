module

public import TuzaSetPair.Two.Defs

/-!
# Random orders of a finite set

An order of `α` is a bijection `σ : α ≃ Fin |α|`. `pr R` is the proportion of the orders with `R`.
The only counting argument is `pr_isMin`: if `R` does not change when two elements of `S` are
exchanged, then every element of `S` is equally often the first element of `S`.
-/

@[expose] public section

namespace Tuza

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The orders of `α`. -/
abbrev Ord (α : Type*) [Fintype α] := α ≃ Fin (Fintype.card α)

open Classical in
/-- The probability of `R` for a random order. -/
noncomputable def pr (R : Ord α → Prop) : ℚ := #(univ.filter R) / (Fintype.card (Ord α) : ℚ)

lemma card_ord_pos : (0 : ℚ) < (Fintype.card (Ord α) : ℚ) := by
  have : Nonempty (Ord α) := ⟨Fintype.equivFin α⟩
  exact_mod_cast Fintype.card_pos

lemma pr_nonneg (R : Ord α → Prop) : 0 ≤ pr R := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma pr_mono {R S : Ord α → Prop} (h : ∀ σ, R σ → S σ) : pr R ≤ pr S := by
  classical
  refine div_le_div_of_nonneg_right ?_ card_ord_pos.le
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun σ _ => h σ)

lemma pr_congr {R S : Ord α → Prop} (h : ∀ σ, R σ ↔ S σ) : pr R = pr S :=
  le_antisymm (pr_mono fun σ => (h σ).1) (pr_mono fun σ => (h σ).2)

lemma pr_of_forall {R : Ord α → Prop} (h : ∀ σ, R σ) : pr R = 1 := by
  classical
  unfold pr
  rw [Finset.filter_true_of_mem fun σ _ => h σ, Finset.card_univ]
  exact div_self card_ord_pos.ne'

lemma pr_le_one (R : Ord α → Prop) : pr R ≤ 1 :=
  (pr_mono (S := fun _ => True) fun _ _ => trivial).trans (pr_of_forall fun _ => trivial).le

/-- Pairwise disjoint events. -/
lemma pr_sum_le {E : Type*} {s : Finset E} {R : E → Ord α → Prop} {S : Ord α → Prop}
    (h : ∀ e ∈ s, ∀ σ, R e σ → S σ)
    (hd : ∀ e ∈ s, ∀ e' ∈ s, ∀ σ, R e σ → R e' σ → e = e') : ∑ e ∈ s, pr (R e) ≤ pr S := by
  classical
  unfold pr
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ card_ord_pos.le
  rw [← Nat.cast_sum, ← Finset.card_biUnion]
  · refine Nat.cast_le.2 (Finset.card_le_card fun σ hσ => ?_)
    obtain ⟨e, he, hσ⟩ := Finset.mem_biUnion.1 hσ
    exact Finset.mem_filter.2 ⟨mem_univ _, h e he σ (Finset.mem_filter.1 hσ).2⟩
  · intro e he e' he' hne
    refine Finset.disjoint_left.2 fun σ h1 h2 => hne ?_
    exact hd e he e' he' σ (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2

/-- The union bound. -/
lemma pr_le_sum {E : Type*} {s : Finset E} {R : E → Ord α → Prop} {S : Ord α → Prop}
    (h : ∀ σ, S σ → ∃ e ∈ s, R e σ) : pr S ≤ ∑ e ∈ s, pr (R e) := by
  classical
  unfold pr
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ card_ord_pos.le
  rw [← Nat.cast_sum]
  refine Nat.cast_le.2 (le_trans (Finset.card_le_card fun σ hσ => ?_) Finset.card_biUnion_le)
  obtain ⟨e, he, hσ⟩ := h σ (Finset.mem_filter.1 hσ).2
  exact Finset.mem_biUnion.2 ⟨e, he, Finset.mem_filter.2 ⟨mem_univ _, hσ⟩⟩

lemma pr_or_le (R S : Ord α → Prop) : pr (fun σ => R σ ∨ S σ) ≤ pr R + pr S := by
  have := pr_le_sum (s := (univ : Finset Bool)) (R := fun b => if b then R else S)
    (S := fun σ => R σ ∨ S σ) (by
      rintro σ (h | h)
      · exact ⟨true, mem_univ _, h⟩
      · exact ⟨false, mem_univ _, h⟩)
  simpa using this

lemma pr_add_le {R S U : Ord α → Prop} (hR : ∀ σ, R σ → U σ) (hS : ∀ σ, S σ → U σ)
    (hd : ∀ σ, R σ → S σ → False) : pr R + pr S ≤ pr U := by
  have := pr_sum_le (s := (univ : Finset Bool)) (R := fun b => if b then R else S) (S := U)
    (by
      rintro (_ | _) - σ h
      · exact hS σ h
      · exact hR σ h)
    (by
      rintro (_ | _) - (_ | _) - σ h h'
      · rfl
      · exact (hd σ h' h).elim
      · exact (hd σ h h').elim
      · rfl)
  simpa using this

lemma pr_compl_ge (R : Ord α → Prop) : 1 - pr (fun σ => ¬ R σ) ≤ pr R := by
  have h := pr_or_le R (fun σ => ¬ R σ)
  rw [pr_of_forall fun σ => em (R σ)] at h
  linarith

/-- `R` does not change when two elements of `S` are exchanged. -/
def SwapInv (S : Finset α) (R : Ord α → Prop) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ σ : Ord α, R σ → R ((Equiv.swap a b).trans σ)

/-- `a` is the first element of `S`. -/
def IsMin (σ : Ord α) (S : Finset α) (a : α) : Prop := a ∈ S ∧ ∀ w ∈ S, σ a ≤ σ w

omit [DecidableEq α] in
lemma IsMin.unique {σ : Ord α} {S : Finset α} {a b : α} (ha : IsMin σ S a) (hb : IsMin σ S b) :
    a = b := σ.injective (le_antisymm (ha.2 b hb.1) (hb.2 a ha.1))

omit [DecidableEq α] in
lemma exists_isMin (σ : Ord α) {S : Finset α} (hS : S.Nonempty) : ∃ a, IsMin σ S a := by
  obtain ⟨a, ha, h⟩ := S.exists_min_image σ hS
  exact ⟨a, ha, h⟩

lemma pr_swap (a b : α) (R : Ord α → Prop) :
    pr (fun σ => R ((Equiv.swap a b).trans σ)) = pr R := by
  classical
  unfold pr
  congr 2
  refine Finset.card_bij (fun σ _ => (Equiv.swap a b).trans σ) ?_ ?_ ?_
  · intro σ hσ; exact Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 hσ).2⟩
  · intro σ _ τ _ h
    ext x
    have := congrArg (fun e : Ord α => e (Equiv.swap a b x)) h
    simpa using congrArg Fin.val this
  · intro σ hσ
    have e : (Equiv.swap a b).trans ((Equiv.swap a b).trans σ) = σ := by ext x; simp
    exact ⟨(Equiv.swap a b).trans σ, Finset.mem_filter.2 ⟨mem_univ _, by
      rw [e]; exact (Finset.mem_filter.1 hσ).2⟩, e⟩

omit [Fintype α] in
lemma swap_mem {S : Finset α} {a b w : α} (ha : a ∈ S) (hb : b ∈ S) (hw : w ∈ S) :
    Equiv.swap a b w ∈ S := by
  rw [Equiv.swap_apply_def]; split_ifs <;> assumption

lemma isMin_swap {σ : Ord α} {S : Finset α} {a b c : α} (ha : a ∈ S) (hb : b ∈ S)
    (h : IsMin σ S c) : IsMin ((Equiv.swap a b).trans σ) S (Equiv.swap a b c) := by
  refine ⟨swap_mem ha hb h.1, fun w hw => ?_⟩
  simp only [Equiv.trans_apply, Equiv.swap_apply_self]
  exact h.2 _ (swap_mem ha hb hw)

/-- Every element of `S` is equally often the first one. -/
lemma pr_isMin {S : Finset α} {R : Ord α → Prop} (hR : SwapInv S R) {a : α} (ha : a ∈ S) :
    pr (fun σ => R σ ∧ IsMin σ S a) = pr R / #S := by
  have key : ∀ b ∈ S, pr (fun σ => R σ ∧ IsMin σ S b) = pr (fun σ => R σ ∧ IsMin σ S a) := by
    have one : ∀ b ∈ S, ∀ c ∈ S,
        pr (fun σ => R σ ∧ IsMin σ S b) ≤ pr (fun σ => R σ ∧ IsMin σ S c) := by
      intro b hb c hc
      rw [← pr_swap b c (fun σ => R σ ∧ IsMin σ S c)]
      refine pr_mono fun σ h => ⟨hR b hb c hc σ h.1, ?_⟩
      have := isMin_swap hb hc h.2
      rwa [Equiv.swap_apply_left] at this
    exact fun b hb => le_antisymm (one b hb a ha) (one a ha b hb)
  have hsum : ∑ b ∈ S, pr (fun σ => R σ ∧ IsMin σ S b) = pr R := by
    apply le_antisymm
    · exact pr_sum_le (fun b _ σ h => h.1) (fun b _ c _ σ h h' => h.2.unique h'.2)
    · refine pr_le_sum fun σ h => ?_
      obtain ⟨b, hb⟩ := exists_isMin σ ⟨a, ha⟩
      exact ⟨b, hb.1, h, hb⟩
  rw [Finset.sum_congr rfl key, Finset.sum_const, nsmul_eq_mul] at hsum
  have : (0 : ℚ) < #S := by exact_mod_cast Finset.card_pos.2 ⟨a, ha⟩
  rw [eq_div_iff this.ne', ← hsum, mul_comm]

lemma swapInv_isMin {S : Finset α} {R : Ord α → Prop} (hR : SwapInv S R) (a : α) :
    SwapInv (S.erase a) (fun σ => R σ ∧ IsMin σ S a) := by
  intro b hb c hc σ h
  have hb' := Finset.mem_erase.1 hb
  have hc' := Finset.mem_erase.1 hc
  refine ⟨hR b hb'.2 c hc'.2 σ h.1, ?_⟩
  have := isMin_swap hb'.2 hc'.2 h.2
  rwa [Equiv.swap_apply_of_ne_of_ne hb'.1.symm hc'.1.symm] at this

/-- The first two elements of `S` are `a`, `b`. -/
def First2 (σ : Ord α) (S : Finset α) (a b : α) : Prop := IsMin σ S a ∧ IsMin σ (S.erase a) b

/-- The first three elements of `S` are `a`, `b`, `c`. -/
def First3 (σ : Ord α) (S : Finset α) (a b c : α) : Prop :=
  IsMin σ S a ∧ IsMin σ (S.erase a) b ∧ IsMin σ ((S.erase a).erase b) c

lemma pr_first2 {S : Finset α} {R : Ord α → Prop} (hR : SwapInv S R) {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    pr (fun σ => R σ ∧ First2 σ S a b) = pr R / (#S * (#S - 1)) := by
  have hb' : b ∈ S.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  rw [pr_congr (S := fun σ => (R σ ∧ IsMin σ S a) ∧ IsMin σ (S.erase a) b)
    (fun σ => by unfold First2; tauto), pr_isMin (swapInv_isMin hR a) hb', pr_isMin hR ha,
    Finset.card_erase_of_mem ha, div_div, Nat.cast_pred (Finset.card_pos.2 ⟨a, ha⟩)]

lemma pr_first3 {S : Finset α} {R : Ord α → Prop} (hR : SwapInv S R) {a b c : α}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pr (fun σ => R σ ∧ First3 σ S a b c) = pr R / (#S * (#S - 1) * (#S - 2)) := by
  have hb' : b ∈ S.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have hc' : c ∈ (S.erase a).erase b :=
    Finset.mem_erase.2 ⟨hbc.symm, Finset.mem_erase.2 ⟨hac.symm, hc⟩⟩
  have h1 : #(S.erase a) = #S - 1 := Finset.card_erase_of_mem ha
  have h2 : #((S.erase a).erase b) = #S - 1 - 1 := by rw [Finset.card_erase_of_mem hb', h1]
  have h3 : 0 < #S - 1 - 1 := h2 ▸ Finset.card_pos.2 ⟨c, hc'⟩
  have h4 : ((#S - 1 - 1 : ℕ) : ℚ) = #S - 2 := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; norm_num
  rw [pr_congr (S := fun σ => ((R σ ∧ IsMin σ S a) ∧ IsMin σ (S.erase a) b) ∧
      IsMin σ ((S.erase a).erase b) c) (fun σ => by unfold First3; tauto),
    pr_isMin (swapInv_isMin (swapInv_isMin hR a) b) hc', pr_isMin (swapInv_isMin hR a) hb',
    pr_isMin hR ha, h2, h4, h1, Nat.cast_pred (Finset.card_pos.2 ⟨a, ha⟩), div_div, div_div, mul_assoc]

lemma swapInv_true (S : Finset α) : SwapInv S (fun _ => True) := fun _ _ _ _ _ _ => trivial

lemma pr_true_and (R : Ord α → Prop) : pr (fun σ => True ∧ R σ) = pr R :=
  pr_congr fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-! ### Elements of `K` before the first two elements of `S'` -/

/-- The number of elements of `K` that come before the `q`-th element of `S'`. -/
def Z (σ : Ord α) (S' K : Finset α) (q : ℕ) : ℕ :=
  #(K.filter fun v => #(S'.filter fun w => σ w < σ v) < q)

lemma swapInv_Z {S' K : Finset α} (hd : Disjoint S' K) (q c : ℕ) :
    SwapInv S' (fun σ => c ≤ Z σ S' K q) := by
  intro a ha b hb σ h
  have : Z ((Equiv.swap a b).trans σ) S' K q = Z σ S' K q := by
    unfold Z
    congr 1
    refine Finset.filter_congr fun v hv => ?_
    have hva : v ≠ a := fun e => Finset.disjoint_left.1 hd ha (e ▸ hv)
    have hvb : v ≠ b := fun e => Finset.disjoint_left.1 hd hb (e ▸ hv)
    have : #(S'.filter fun w => ((Equiv.swap a b).trans σ) w < ((Equiv.swap a b).trans σ) v) =
        #(S'.filter fun w => σ w < σ v) := by
      refine Finset.card_bij (fun w _ => Equiv.swap a b w) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_filter] at hw ⊢
        refine ⟨swap_mem ha hb hw.1, ?_⟩
        simpa [Equiv.swap_apply_of_ne_of_ne hva hvb] using hw.2
      · intro w _ w' _ h; exact (Equiv.swap a b).injective h
      · intro w hw
        rw [Finset.mem_filter] at hw
        refine ⟨Equiv.swap a b w, ?_, by simp⟩
        rw [Finset.mem_filter]
        refine ⟨swap_mem ha hb hw.1, ?_⟩
        simpa [Equiv.swap_apply_of_ne_of_ne hva hvb] using hw.2
    rw [this]
  rw [this]; exact h

omit [DecidableEq α] in
lemma isMin_card_zero {σ : Ord α} {S S' : Finset α} {a : α} (h : IsMin σ S a) (hS : S' ⊆ S) :
    #(S'.filter fun w => σ w < σ a) = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun w hw => not_lt.2 (h.2 w (hS hw))

lemma isMin_card_one {σ : Ord α} {S S' : Finset α} {a b : α} (h : IsMin σ (S.erase a) b)
    (hS : S' ⊆ S) : #(S'.filter fun w => σ w < σ b) ≤ 1 := by
  refine (Finset.card_le_card (t := {a}) fun w hw => ?_).trans (Finset.card_singleton a).le
  rw [Finset.mem_filter] at hw
  by_contra hne
  exact absurd hw.2 (not_lt.2 (h.2 w (Finset.mem_erase.2
    ⟨fun e => hne (Finset.mem_singleton.2 e), hS hw.1⟩)))

lemma isMin_card_one' {σ : Ord α} {S S' : Finset α} {a b c : α}
    (h : IsMin σ ((S.erase a).erase b) c) (hS : S' ⊆ S) (h' : a ∉ S' ∨ b ∉ S') :
    #(S'.filter fun w => σ w < σ c) ≤ 1 := by
  have key : ∀ w ∈ S', σ w < σ c → w = a ∨ w = b := by
    intro w hw hlt
    by_contra hne
    push Not at hne
    exact absurd hlt (not_lt.2 (h.2 w (Finset.mem_erase.2 ⟨hne.2, Finset.mem_erase.2
      ⟨hne.1, hS hw⟩⟩)))
  rcases h' with h' | h'
  · refine (Finset.card_le_card (t := {b}) fun w hw => ?_).trans (Finset.card_singleton b).le
    rw [Finset.mem_filter] at hw
    rcases key w hw.1 hw.2 with rfl | rfl
    · exact absurd hw.1 h'
    · exact Finset.mem_singleton_self _
  · refine (Finset.card_le_card (t := {a}) fun w hw => ?_).trans (Finset.card_singleton a).le
    rw [Finset.mem_filter] at hw
    rcases key w hw.1 hw.2 with rfl | rfl
    · exact Finset.mem_singleton_self _
    · exact absurd hw.1 h'

omit [DecidableEq α] in
lemma one_le_Z {σ : Ord α} {S' K : Finset α} {q : ℕ} {v : α} (hv : v ∈ K)
    (h : #(S'.filter fun w => σ w < σ v) < q) : 1 ≤ Z σ S' K q :=
  Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hv, h⟩⟩

omit [DecidableEq α] in
lemma two_le_Z {σ : Ord α} {S' K : Finset α} {q : ℕ} {v w : α} (hv : v ∈ K) (hw : w ∈ K)
    (hne : v ≠ w) (h : #(S'.filter fun w => σ w < σ v) < q)
    (h' : #(S'.filter fun u => σ u < σ w) < q) : 2 ≤ Z σ S' K q :=
  Finset.one_lt_card.2 ⟨v, Finset.mem_filter.2 ⟨hv, h⟩, w, Finset.mem_filter.2 ⟨hw, h'⟩, hne⟩

section
variable {S' K : Finset α} (hd : Disjoint S' K)
include hd

omit [Fintype α] in
lemma card_union_cast : (#(S' ∪ K) : ℚ) = #S' + #K := by
  rw [Finset.card_union_of_disjoint hd]; push_cast; rfl

/-- `P(Z₂ ≥ 1) ≥ 1 - m(m-1)/(s(s-1))`. -/
lemma pr_Z2_one (hm : 3 ≤ #S') :
    1 - (#S' * (#S' - 1) : ℚ) / ((#S' + #K) * (#S' + #K - 1)) ≤
      pr (fun σ => 1 ≤ Z σ S' K 2) := by
  refine le_trans (sub_le_sub_left ?_ 1) (pr_compl_ge _)
  have hS' : S' ⊆ S' ∪ K := Finset.subset_union_left
  have h1 : pr (fun σ => ¬ 1 ≤ Z σ S' K 2) ≤
      ∑ e ∈ S'.offDiag, pr (fun σ => True ∧ First2 σ (S' ∪ K) e.1 e.2) := by
    refine pr_le_sum fun σ h => ?_
    have hne : (S' ∪ K).Nonempty := (Finset.card_pos.1 (by omega : 0 < #S')).mono hS'
    obtain ⟨a, ha⟩ := exists_isMin σ hne
    have hne' : ((S' ∪ K).erase a).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem ha.1]
      have := Finset.card_le_card hS'; omega
    obtain ⟨b, hb⟩ := exists_isMin σ hne'
    have hab := (Finset.mem_erase.1 hb.1).1
    refine ⟨(a, b), Finset.mem_offDiag.2 ⟨?_, ?_, hab.symm⟩, trivial, ha, hb⟩
    · refine (Finset.mem_union.1 ha.1).resolve_right fun haK => h ?_
      exact one_le_Z haK (by rw [isMin_card_zero ha hS']; norm_num)
    · refine (Finset.mem_union.1 (Finset.mem_erase.1 hb.1).2).resolve_right fun hbK => h ?_
      exact one_le_Z hbK (Nat.lt_succ_of_le (isMin_card_one hb hS'))
  refine h1.trans (le_of_eq ?_)
  have h2 : ∀ e ∈ S'.offDiag, pr (fun σ => True ∧ First2 σ (S' ∪ K) e.1 e.2) =
      1 / ((#S' + #K) * (#S' + #K - 1)) := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 he
    rw [pr_first2 (swapInv_true _) (hS' h1) (hS' h2) h3, pr_of_forall fun _ => trivial,
      card_union_cast hd]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.offDiag_card, nsmul_eq_mul,
    Nat.cast_sub (Nat.le_mul_self _)]
  push_cast; ring

/-- `P(Z₁ ≥ 2) ≥ k(k-1)/(s(s-1))`. -/
lemma pr_Z1_two :
    (#K * (#K - 1) : ℚ) / ((#S' + #K) * (#S' + #K - 1)) ≤ pr (fun σ => 2 ≤ Z σ S' K 1) := by
  have hS' : S' ⊆ S' ∪ K := Finset.subset_union_left
  have hK : K ⊆ S' ∪ K := Finset.subset_union_right
  have h1 : ∑ e ∈ K.offDiag, pr (fun σ => True ∧ First2 σ (S' ∪ K) e.1 e.2) ≤
      pr (fun σ => 2 ≤ Z σ S' K 1) := by
    refine pr_sum_le ?_ ?_
    · rintro ⟨a, b⟩ he σ ⟨-, ha, hb⟩
      obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 he
      dsimp only at h1 h2 h3 ha hb
      refine two_le_Z h1 h2 h3 (by rw [isMin_card_zero ha hS']; norm_num) ?_
      rw [Nat.lt_one_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw
      refine not_lt.2 (hb.2 w (Finset.mem_erase.2 ⟨?_, hS' hw⟩))
      rintro rfl; exact Finset.disjoint_left.1 hd hw h1
    · rintro ⟨a, b⟩ - ⟨a', b'⟩ - σ ⟨-, ha, hb⟩ ⟨-, ha', hb'⟩
      dsimp only at ha hb ha' hb'
      obtain rfl := ha.unique ha'
      obtain rfl := hb.unique hb'
      rfl
  refine le_trans (le_of_eq ?_) h1
  have h2 : ∀ e ∈ K.offDiag, pr (fun σ => True ∧ First2 σ (S' ∪ K) e.1 e.2) =
      1 / ((#S' + #K) * (#S' + #K - 1)) := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 he
    rw [pr_first2 (swapInv_true _) (hK h1) (hK h2) h3, pr_of_forall fun _ => trivial,
      card_union_cast hd]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.offDiag_card, nsmul_eq_mul,
    Nat.cast_sub (Nat.le_mul_self _)]
  push_cast; ring

/-- `P(Z₂ ≥ 2) ≥ 1 - m(m-1)/(s(s-1)) - 2kθ`. -/
lemma pr_Z2_two (hm : 3 ≤ #S') :
    1 - (#S' * (#S' - 1) : ℚ) / ((#S' + #K) * (#S' + #K - 1)) - 2 * #K * theta #S' #K ≤
      pr (fun σ => 2 ≤ Z σ S' K 2) := by
  have hS' : S' ⊆ S' ∪ K := Finset.subset_union_left
  have hK : K ⊆ S' ∪ K := Finset.subset_union_right
  have h1 : pr (fun σ => ¬ 2 ≤ Z σ S' K 2) ≤
      ∑ e ∈ S'.offDiag, pr (fun σ => True ∧ First2 σ (S' ∪ K) e.1 e.2) +
      ∑ e ∈ K ×ˢ S'.offDiag, (pr (fun σ => True ∧ First3 σ (S' ∪ K) e.1 e.2.1 e.2.2) +
        pr (fun σ => True ∧ First3 σ (S' ∪ K) e.2.1 e.1 e.2.2)) := by
    refine le_trans (pr_mono (S := fun σ => (∃ e ∈ S'.offDiag, First2 σ (S' ∪ K) e.1 e.2) ∨
      (∃ e ∈ K ×ˢ S'.offDiag, (First3 σ (S' ∪ K) e.1 e.2.1 e.2.2 ∨
        First3 σ (S' ∪ K) e.2.1 e.1 e.2.2))) ?_) ((pr_or_le _ _).trans (add_le_add ?_ ?_))
    · intro σ h
      have hcard := Finset.card_le_card hS'
      obtain ⟨a, ha⟩ := exists_isMin σ (Finset.card_pos.1 (by omega : 0 < #(S' ∪ K)))
      have e1 := Finset.card_erase_of_mem ha.1
      obtain ⟨b, hb⟩ := exists_isMin σ (Finset.card_pos.1 (by omega : 0 < #((S' ∪ K).erase a)))
      have e2 := Finset.card_erase_of_mem hb.1
      obtain ⟨c, hc⟩ := exists_isMin σ
        (Finset.card_pos.1 (by omega : 0 < #(((S' ∪ K).erase a).erase b)))
      have hab := (Finset.mem_erase.1 hb.1).1
      have hbS := (Finset.mem_erase.1 hb.1).2
      obtain ⟨hcb, hc'⟩ := Finset.mem_erase.1 hc.1
      obtain ⟨hca, hcS⟩ := Finset.mem_erase.1 hc'
      have za : #(S'.filter fun w => σ w < σ a) < 2 := by rw [isMin_card_zero ha hS']; norm_num
      have zb : #(S'.filter fun w => σ w < σ b) < 2 := Nat.lt_succ_of_le (isMin_card_one hb hS')
      have disj : ∀ {x}, x ∈ K → x ∉ S' := fun hx hx' => Finset.disjoint_left.1 hd hx' hx
      rcases Finset.mem_union.1 ha.1 with haS | haK
      · rcases Finset.mem_union.1 hbS with hbS | hbK
        · exact Or.inl ⟨(a, b), Finset.mem_offDiag.2 ⟨haS, hbS, hab.symm⟩, ha, hb⟩
        · right
          have hcS' : c ∈ S' := by
            refine (Finset.mem_union.1 hcS).resolve_right fun hcK => h ?_
            exact two_le_Z hbK hcK hcb.symm zb
              (Nat.lt_succ_of_le (isMin_card_one' hc hS' (Or.inr (disj hbK))))
          exact ⟨(b, a, c), Finset.mem_product.2 ⟨hbK, Finset.mem_offDiag.2
            ⟨haS, hcS', hca.symm⟩⟩, Or.inr ⟨ha, hb, hc⟩⟩
      · right
        have hbS' : b ∈ S' := by
          refine (Finset.mem_union.1 hbS).resolve_right fun hbK => h ?_
          exact two_le_Z haK hbK hab.symm za zb
        have hcS' : c ∈ S' := by
          refine (Finset.mem_union.1 hcS).resolve_right fun hcK => h ?_
          exact two_le_Z haK hcK hca.symm za
            (Nat.lt_succ_of_le (isMin_card_one' hc hS' (Or.inl (disj haK))))
        exact ⟨(a, b, c), Finset.mem_product.2 ⟨haK, Finset.mem_offDiag.2
          ⟨hbS', hcS', hcb.symm⟩⟩, Or.inl ⟨ha, hb, hc⟩⟩
    · exact pr_le_sum fun σ ⟨e, he, h⟩ => ⟨e, he, trivial, h⟩
    · refine (pr_le_sum (s := K ×ˢ S'.offDiag) (R := fun e σ =>
        (First3 σ (S' ∪ K) e.1 e.2.1 e.2.2 ∨ First3 σ (S' ∪ K) e.2.1 e.1 e.2.2))
        fun σ ⟨e, he, h⟩ => ⟨e, he, h⟩).trans (Finset.sum_le_sum fun e _ => ?_)
      simp only [true_and]
      exact pr_or_le _ _
  have h2 : ∀ e ∈ S'.offDiag, pr (fun σ => True ∧ First2 σ (S' ∪ K) e.1 e.2) =
      1 / ((#S' + #K) * (#S' + #K - 1)) := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 he
    rw [pr_first2 (swapInv_true _) (hS' h1) (hS' h2) h3, pr_of_forall fun _ => trivial,
      card_union_cast hd]
  have h3 : ∀ e ∈ K ×ˢ S'.offDiag, (pr (fun σ => True ∧ First3 σ (S' ∪ K) e.1 e.2.1 e.2.2) +
        pr (fun σ => True ∧ First3 σ (S' ∪ K) e.2.1 e.1 e.2.2)) =
      2 / ((#S' + #K) * (#S' + #K - 1) * (#S' + #K - 2)) := by
    intro e he
    obtain ⟨h0, he⟩ := Finset.mem_product.1 he
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 he
    have n1 : e.1 ≠ e.2.1 := fun h => Finset.disjoint_left.1 hd h1 (h ▸ h0)
    have n2 : e.1 ≠ e.2.2 := fun h => Finset.disjoint_left.1 hd h2 (h ▸ h0)
    rw [pr_first3 (swapInv_true _) (hK h0) (hS' h1) (hS' h2) n1 n2 h3,
      pr_first3 (swapInv_true _) (hS' h1) (hK h0) (hS' h2) n1.symm h3 n2,
      pr_of_forall fun _ => trivial, card_union_cast hd]
    ring
  rw [Finset.sum_congr rfl h2, Finset.sum_congr rfl h3, Finset.sum_const, Finset.sum_const,
    Finset.card_product, Finset.offDiag_card, nsmul_eq_mul, nsmul_eq_mul] at h1
  push_cast [Nat.cast_sub (Nat.le_mul_self #S')] at h1
  refine le_trans (le_of_eq ?_) ((sub_le_sub_left h1 1).trans (pr_compl_ge _))
  unfold theta
  ring

end

end Tuza
