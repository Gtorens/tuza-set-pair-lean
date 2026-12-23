module

public import TuzaSetPair.General.Main

/-!
# `τ`-critical hypergraphs with `τ = t ≥ 3`

The definitions are those of `TuzaSetPair.Two.Critical`: a hypergraph is a finite set of finite sets, and its vertices are
the elements of its edges. For `t ≥ 3` and `r ≥ 500 t! t^t` the largest number of vertices of a
`τ`-critical hypergraph with `τ = t` and with edges of size at most `r` is `M r (t-1)`
(`vmax_general`); it is attained by an `r`-uniform hypergraph, and the extremal hypergraph is unique
(`unique_critical`).
-/

@[expose] public section

namespace TuzaGen

open Finset Tuza
open scoped Nat

section upper

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {b : ℕ}

/-- For every edge `e` of a `τ`-critical hypergraph with `τ = b + 1` there is a set `B` of `b` vertices
that misses `e` and meets all other edges. -/
lemma exists_block (hc : Critical H) (ht : tau H = b + 1) {e : Finset V} (he : e ∈ H) :
    ∃ B : Finset V, #B = b ∧ Disjoint e B ∧ ∀ f ∈ H, f ≠ e → ¬ Disjoint f B := by
  obtain ⟨S0, hS0⟩ := exists_trans_of_pos (by omega : 0 < tau H)
  have h0 : ∃ S, Tuza.IsTrans (H.erase e) S := ⟨S0, fun f hf => hS0 f (Finset.mem_of_mem_erase hf)⟩
  obtain ⟨B, hB, hcard⟩ := exists_tau h0
  have h2 : #B ≤ b := by have := hc e he; omega
  have hd : Disjoint e B := by
    by_contra hnd
    have := tau_le (isTrans_of_erase hB (Finset.not_disjoint_iff_nonempty_inter.1 hnd))
    omega
  refine ⟨B, ?_, hd, fun f hf hfe => ?_⟩
  · by_contra hne
    obtain ⟨x, hx⟩ := hS0 e he
    have hx := (Finset.mem_inter.1 hx).1
    have h4 : IsTrans H (insert x B) := by
      refine isTrans_of_erase (e := e) (fun f hf => ?_) ⟨x, by simp [hx]⟩
      exact (hB f hf).mono (Finset.inter_subset_inter_left (Finset.subset_insert _ _))
    have := tau_le h4
    have := Finset.card_insert_le x B
    omega
  · exact Finset.not_disjoint_iff_nonempty_inter.2 (hB f (Finset.mem_erase.2 ⟨hfe, hf⟩))

/-- The set-pair system of a `τ`-critical hypergraph with `τ = b + 1`. -/
lemma exists_isp (hc : Critical H) (ht : tau H = b + 1) :
    ∃ B : H → Finset V, IsISP (fun e : H => e.1) B ∧ ∀ e, #(B e) = b := by
  choose B hB using fun e : H => exists_block hc ht e.2
  refine ⟨B, fun e e' => ⟨fun h => ?_, ?_⟩, fun e => (hB e).1⟩
  · by_contra hne
    exact (hB e').2.2 e.1 e.2 (fun he => hne (Subtype.ext he)) h
  · rintro rfl; exact (hB e).2.1

/-- **Upper bound**: for `t ≥ 3` and `r ≥ 500 t! t^t` a `τ`-critical hypergraph with `τ = t` and edges of
size at most `r` has at most `M r (t-1)` vertices. -/
theorem card_verts_le {r t : ℕ} (ht : 3 ≤ t) (hr : 500 * t ! * t ^ t ≤ r) (hc : Critical H)
    (hτ : tau H = t) (hH : ∀ e ∈ H, #e ≤ r) : #(verts H) ≤ M r (t - 1) := by
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨B, h, hB⟩ := exists_isp hc hτ
  have h1 := (Set.encard_le_encard (verts_subset_ground B)).trans
    (ground_le (by omega) hr h (fun e => hH e.1 e.2) hB)
  rw [Set.encard_coe_eq_coe_finsetCard] at h1
  exact_mod_cast h1

end upper

/-! ### The extremal hypergraph -/

section extremal

variable {m b w : ℕ}

/-- The hypergraph of the sets `A P` in Tuza's construction. -/
def genH (m b w : ℕ) : Finset (Finset (Fin m ⊕ (Blocks m b × Fin w))) := univ.image (genA m b w)

/-- More than `b - #Z` of the `b`-subsets of an `m`-set contain a given set `Z` with at most `b` elements. -/
lemma lt_card_containing (hm : b + 1 ≤ m) {Z : Finset (Fin m)} (hZ : #Z ≤ b) :
    b - #Z < #(((univ \ Z).powersetCard (b - #Z)).image fun Q => Z ∪ Q) := by
  have h1 : #(univ \ Z) = m - #Z := by
    rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_image_of_injOn, Finset.card_powersetCard, h1]
  · rcases Nat.eq_zero_or_pos (b - #Z) with h0 | h0
    · rw [h0, Nat.choose_zero_right]; exact Nat.one_pos
    · have := le_choose h0 (by omega : b - #Z < m - #Z)
      omega
  · intro Q hQ Q' hQ' he
    have h2 : ∀ Q ∈ (univ \ Z).powersetCard (b - #Z), Disjoint Z Q := fun Q hQ =>
      Finset.disjoint_sdiff.mono_right (Finset.mem_powersetCard.1 hQ).1
    have he : Z ∪ Q = Z ∪ Q' := he
    rw [← Finset.union_sdiff_cancel_left (h2 Q (Finset.mem_coe.1 hQ)), he,
      Finset.union_sdiff_cancel_left (h2 Q' (Finset.mem_coe.1 hQ'))]

/-- Fewer than `b + 1` points do not meet all edges. -/
lemma genH_trans (hm : b + 1 ≤ m) {S : Finset (Fin m ⊕ (Blocks m b × Fin w))}
    (hS : IsTrans (genH m b w) S) : b + 1 ≤ #S := by
  classical
  by_contra hlt
  -- a block `P` that contains the points of `S` in `X`, with no private element in `S`
  suffices h : ∃ P : Blocks m b, (∀ x, Sum.inl x ∈ S → x ∈ P.1) ∧ ∀ q, Sum.inr q ∈ S → q.1 ≠ P by
    obtain ⟨P, h1, h2⟩ := h
    obtain ⟨y, hy⟩ := hS (genA m b w P) (Finset.mem_image_of_mem _ (mem_univ P))
    obtain ⟨hyA, hyS⟩ := Finset.mem_inter.1 hy
    rcases y with x | q
    · exact mem_genA_inl.1 hyA (h1 x hyS)
    · exact h2 q hyS (mem_genA_inr.1 hyA)
  set Z : Finset (Fin m) := S.toLeft with hZ
  set R : Finset (Finset (Fin m)) := S.toRight.image fun q => q.1.1 with hR
  have h1 : #S.toLeft + #S.toRight = #S := Finset.card_toLeft_add_card_toRight
  have h2 : #R ≤ #S.toRight := Finset.card_image_le
  have h3 : #Z = #S.toLeft := rfl
  have h4 := lt_card_containing hm (Z := Z) (by omega)
  obtain ⟨P, hP, hPR⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt (by omega) h4 : #R < _)
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP
  obtain ⟨hQ1, hQ2⟩ := Finset.mem_powersetCard.1 hQ
  have hc : #(Z ∪ Q) = b := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hQ1), hQ2]; omega
  refine ⟨⟨Z ∪ Q, hc⟩, fun x hx => Finset.mem_union_left _ (Finset.mem_toLeft.2 hx), fun q hq he => hPR ?_⟩
  exact Finset.mem_image.2 ⟨q, Finset.mem_toRight.2 hq, congrArg Subtype.val he⟩

lemma genH_erase (P : Blocks m b) : IsTrans ((genH m b w).erase (genA m b w P)) (genB m b w P) := by
  intro e he
  obtain ⟨hne, he⟩ := Finset.mem_erase.1 he
  obtain ⟨Q, -, rfl⟩ := Finset.mem_image.1 he
  refine Finset.not_disjoint_iff_nonempty_inter.1 fun h => hne ?_
  rw [((gen_isISP m b w) Q P).1 h]

lemma genH_tau (hb : 1 ≤ b) (hm : b + 1 ≤ m) : tau (genH m b w) = b + 1 := by
  obtain ⟨P, -⟩ := exists_block_mem hb (by omega : b ≤ m) ⟨0, by omega⟩
  have hpos : 0 < #(genA m b w P) := by rw [card_genA]; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
  have h1 : IsTrans (genH m b w) (insert x (genB m b w P)) := by
    refine isTrans_of_erase (fun f hf => ?_) ⟨x, Finset.mem_inter.2 ⟨hx, by simp⟩⟩
    exact (genH_erase _ f hf).mono (Finset.inter_subset_inter_left (Finset.subset_insert _ _))
  apply le_antisymm
  · refine (tau_le h1).trans ((Finset.card_insert_le _ _).trans ?_)
    rw [card_genB]
  · obtain ⟨S, hS, hcard⟩ := exists_tau ⟨_, h1⟩
    rw [← hcard]; exact genH_trans hm hS

lemma genH_critical (hb : 1 ≤ b) (hm : b + 1 ≤ m) : Critical (genH m b w) := by
  intro e he
  obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 he
  rw [genH_tau hb hm]
  have := tau_le (genH_erase (w := w) P)
  rw [card_genB] at this
  omega

lemma genH_verts (hm : b + 1 ≤ m) : verts (genH m b w) = univ := by
  refine Finset.eq_univ_of_forall ?_
  rintro (x | q)
  · have h1 : b ≤ #((univ : Finset (Fin m)).erase x) := by
      rw [Finset.card_erase_of_mem (mem_univ x), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq h1
    exact Finset.mem_biUnion.2 ⟨genA m b w ⟨P, hPc⟩, Finset.mem_image_of_mem _ (mem_univ _),
      mem_genA_inl.2 fun hx => (Finset.mem_erase.1 (hP hx)).1 rfl⟩
  · exact Finset.mem_biUnion.2 ⟨genA m b w q.1, Finset.mem_image_of_mem _ (mem_univ _),
      mem_genA_inr.2 rfl⟩

end extremal

/-- **Lower bound**, for all `3 ≤ t ≤ r + 1`: there is an `r`-uniform `τ`-critical hypergraph with `τ = t`
and `M r (t-1)` vertices. -/
theorem exists_critical {r t : ℕ} (ht : 3 ≤ t) (hr : t ≤ r + 1) :
    ∃ (V : Type) (_ : DecidableEq V) (H : Finset (Finset V)), Critical H ∧ tau H = t ∧
      (∀ e ∈ H, #e = r) ∧ #(verts H) = M r (t - 1) := by
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hb : 2 ≤ b := by omega
  have hbr : b ≤ r := by omega
  have hm := ms_mem hb hbr
  refine ⟨Fin (ms r b) ⊕ (Blocks (ms r b) b × Fin (r + b - ms r b)), inferInstance,
    genH (ms r b) b (r + b - ms r b), genH_critical (by omega) hm.1, genH_tau (by omega) hm.1, ?_, ?_⟩
  · intro e he
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 he
    rw [card_genA]; omega
  · rw [genH_verts hm.1, Finset.card_univ, gen_card, M_eq hb hbr]

lemma le_succ_of_large {r t : ℕ} (ht : 3 ≤ t) (hr : 500 * t ! * t ^ t ≤ r) : t ≤ r + 1 := by
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 1 := ⟨t - 1, by omega⟩
  have := le_of_large (by omega : 2 ≤ b) hr
  omega

/-- **`v_max(r,t) = M r (t-1)`** for `t ≥ 3`, `r ≥ 500 t! t^t` and hypergraphs with edges of size at
most `r`. -/
theorem vmax_general {r t : ℕ} (ht : 3 ≤ t) (hr : 500 * t ! * t ^ t ≤ r) :
    IsGreatest {n : ℕ | ∃ (V : Type) (_ : DecidableEq V) (H : Finset (Finset V)), Critical H ∧
      tau H = t ∧ (∀ e ∈ H, #e ≤ r) ∧ #(verts H) = n} (M r (t - 1)) := by
  constructor
  · obtain ⟨V, _, H, h1, h2, h3, h4⟩ := exists_critical ht (le_succ_of_large ht hr)
    exact ⟨V, _, H, h1, h2, fun e he => (h3 e he).le, h4⟩
  · rintro n ⟨V, _, H, h1, h2, h3, rfl⟩
    exact card_verts_le ht hr h1 h2 h3

/-- **`v_max(r,t) = M r (t-1)`** for `t ≥ 3`, `r ≥ 500 t! t^t` and `r`-uniform hypergraphs. -/
theorem vmax_general_uniform {r t : ℕ} (ht : 3 ≤ t) (hr : 500 * t ! * t ^ t ≤ r) :
    IsGreatest {n : ℕ | ∃ (V : Type) (_ : DecidableEq V) (H : Finset (Finset V)), Critical H ∧
      tau H = t ∧ (∀ e ∈ H, #e = r) ∧ #(verts H) = n} (M r (t - 1)) := by
  constructor
  · exact exists_critical ht (le_succ_of_large ht hr)
  · rintro n ⟨V, _, H, h1, h2, h3, rfl⟩
    exact card_verts_le ht hr h1 h2 fun e he => (h3 e he).le

/-- **Uniqueness for `τ`-critical hypergraphs.** For `t ≥ 3` and `r ≥ 500 t! t^t` a `τ`-critical
hypergraph with `τ = t`, edges of size at most `r` and `M r (t-1)` vertices is an injective image of the
hypergraph `genH`. -/
theorem unique_critical {V : Type*} [DecidableEq V] {r t : ℕ} (ht : 3 ≤ t)
    (hr : 500 * t ! * t ^ t ≤ r) {H : Finset (Finset V)} (hc : Critical H) (hτ : tau H = t)
    (hH : ∀ e ∈ H, #e ≤ r) (hM : #(verts H) = M r (t - 1)) :
    ∃ g : Fin (ms r (t - 1)) ⊕
        (Blocks (ms r (t - 1)) (t - 1) × Fin (r + (t - 1) - ms r (t - 1))) ↪ V,
      H = (genH (ms r (t - 1)) (t - 1) (r + (t - 1) - ms r (t - 1))).image fun e => e.map g := by
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hM
  change ∃ g : Fin (ms r b) ⊕ (Blocks (ms r b) b × Fin (r + b - ms r b)) ↪ V,
    H = (genH (ms r b) b (r + b - ms r b)).image fun e => e.map g
  have hb : 2 ≤ b := by omega
  obtain ⟨B, h, hB⟩ := exists_isp hc hτ
  have h1 := Set.encard_le_encard (verts_subset_ground B)
  rw [Set.encard_coe_eq_coe_finsetCard, hM] at h1
  have h2 := ground_le hb hr h (fun e => hH e.1 e.2) hB
  obtain ⟨e, g, hg⟩ := unique_iso hb hr h (fun e => hH e.1 e.2) hB (le_antisymm h2 h1)
  refine ⟨g, ?_⟩
  ext E
  simp only [genH, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
  constructor
  · intro hE
    refine ⟨e.symm ⟨E, hE⟩, ?_⟩
    rw [← (hg _).1, Equiv.apply_symm_apply]
  · rintro ⟨P, rfl⟩
    rw [← (hg P).1]; exact (e P).2

end TuzaGen
