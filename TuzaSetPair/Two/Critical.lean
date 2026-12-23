module

public import TuzaSetPair.Two.Main

/-!
# `τ`-critical hypergraphs with `τ = 3`

A hypergraph is a finite set of finite sets (its edges); its vertices are the elements of its edges,
so there are no isolated vertices. The largest number of vertices of a `τ`-critical hypergraph with
`τ = 3` and with edges of size at most `r` is `M r`, for every `r ≥ 2`; it is attained by an
`r`-uniform hypergraph.
-/

@[expose] public section

namespace Tuza

open Finset

section defs

variable {V : Type*} [DecidableEq V]

/-- `S` is a transversal of `H`: it meets every edge. -/
def IsTrans (H : Finset (Finset V)) (S : Finset V) : Prop := ∀ e ∈ H, (e ∩ S).Nonempty

/-- The transversal number `τ(H)`: the least size of a transversal. -/
noncomputable def tau (H : Finset (Finset V)) : ℕ := sInf {n | ∃ S, IsTrans H S ∧ #S = n}

/-- `H` is `τ`-critical: the deletion of any edge lowers `τ`. -/
def Critical (H : Finset (Finset V)) : Prop := ∀ e ∈ H, tau (H.erase e) < tau H

/-- The set of the vertices that are in some edge. -/
def verts (H : Finset (Finset V)) : Finset V := H.biUnion id

lemma tau_le {H : Finset (Finset V)} {S : Finset V} (h : IsTrans H S) : tau H ≤ #S :=
  Nat.sInf_le ⟨S, h, rfl⟩

lemma exists_tau {H : Finset (Finset V)} (h : ∃ S, IsTrans H S) :
    ∃ S, IsTrans H S ∧ #S = tau H := by
  obtain ⟨S, hS⟩ := h
  exact Nat.sInf_mem (s := {n | ∃ S, IsTrans H S ∧ #S = n}) ⟨_, S, hS, rfl⟩

lemma exists_trans_of_pos {H : Finset (Finset V)} (h : 0 < tau H) : ∃ S, IsTrans H S := by
  obtain ⟨n, S, hS, -⟩ := Nat.nonempty_of_pos_sInf h
  exact ⟨S, hS⟩

lemma isTrans_of_erase {H : Finset (Finset V)} {e S : Finset V} (h : IsTrans (H.erase e) S)
    (he : (e ∩ S).Nonempty) : IsTrans H S := by
  intro f hf
  by_cases hfe : f = e
  · rw [hfe]; exact he
  · exact h f (Finset.mem_erase.2 ⟨hfe, hf⟩)

/-- For every edge `e` of a `τ`-critical hypergraph with `τ = 3` there is a set `B` of two vertices
that misses `e` and meets all other edges. -/
lemma Critical.exists_pair {H : Finset (Finset V)} (hc : Critical H) (h3 : tau H = 3)
    {e : Finset V} (he : e ∈ H) : ∃ B : Finset V, #B = 2 ∧ Disjoint e B ∧
      ∀ f ∈ H, f ≠ e → ¬ Disjoint f B := by
  obtain ⟨S0, hS0⟩ := exists_trans_of_pos (by omega : 0 < tau H)
  have h0 : ∃ S, IsTrans (H.erase e) S := ⟨S0, fun f hf => hS0 f (Finset.mem_of_mem_erase hf)⟩
  obtain ⟨B, hB, hcard⟩ := exists_tau h0
  have h2 : #B ≤ 2 := by have := hc e he; omega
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

/-- The set-pair system of a `τ`-critical hypergraph with `τ = 3`. -/
lemma Critical.exists_isp {H : Finset (Finset V)} (hc : Critical H) (h3 : tau H = 3) :
    ∃ B : H → Finset V, IsISP (fun e : H => e.1) B ∧ ∀ e, #(B e) = 2 := by
  choose B hB using fun e : H => hc.exists_pair h3 e.2
  refine ⟨B, fun e e' => ⟨fun h => ?_, ?_⟩, fun e => (hB e).1⟩
  · by_contra hne
    exact (hB e').2.2 e.1 e.2 (fun he => hne (Subtype.ext he)) h
  · rintro rfl; exact (hB e).2.1

lemma verts_subset_ground {H : Finset (Finset V)} (B : H → Finset V) :
    (↑(verts H) : Set V) ⊆ ⋃ e : H, (↑(e.1) ∪ ↑(B e) : Set V) := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
  exact Set.mem_iUnion.2 ⟨⟨e, he⟩, Or.inl hxe⟩

/-- **Upper bound**: a `τ`-critical hypergraph with `τ = 3` and edges of size at most `r` has at
most `M r` vertices. -/
theorem card_verts_le {r : ℕ} (hr : 2 ≤ r) {H : Finset (Finset V)} (hc : Critical H)
    (h3 : tau H = 3) (hH : ∀ e ∈ H, #e ≤ r) : #(verts H) ≤ M r := by
  obtain ⟨B, h, hB⟩ := hc.exists_isp h3
  have h1 := (Set.encard_le_encard (verts_subset_ground B)).trans
    (ground_le hr h (fun e => hH e.1 e.2) hB)
  rw [Set.encard_coe_eq_coe_finsetCard] at h1
  exact_mod_cast h1

end defs

/-! ### The extremal hypergraph -/

section extremal

variable {m w : ℕ}

/-- The hypergraph `H_r` of the sets `A P` in Tuza's construction. -/
def tuzaH (m w : ℕ) : Finset (Finset (Fin m ⊕ (Pairs m × Fin w))) := univ.image (tuzaA m w)

/-- Fewer than three points do not meet all edges. -/
lemma tuzaH_trans (hm : 3 ≤ m) {S : Finset (Fin m ⊕ (Pairs m × Fin w))}
    (hS : IsTrans (tuzaH m w) S) : 3 ≤ #S := by
  classical
  by_contra hlt
  -- a pair `P` that contains the points of `S` in `X`, with no private element in `S`
  suffices h : ∃ P : Pairs m, (∀ x, Sum.inl x ∈ S → x ∈ P.1) ∧ ∀ q, Sum.inr q ∈ S → q.1 ≠ P by
    obtain ⟨P, h1, h2⟩ := h
    obtain ⟨y, hy⟩ := hS (tuzaA m w P) (Finset.mem_image_of_mem _ (mem_univ P))
    obtain ⟨hyA, hyS⟩ := Finset.mem_inter.1 hy
    rcases y with x | q
    · exact mem_tuzaA_inl.1 hyA (h1 x hyS)
    · exact h2 q hyS (mem_tuzaA_inr.1 hyA)
  set Z : Finset (Fin m) := S.toLeft with hZ
  set R : Finset (Pairs m) := S.toRight.image Prod.fst with hR
  have hZR : #Z + #R ≤ 2 := by
    have h1 : #S.toLeft + #S.toRight = #S := Finset.card_toLeft_add_card_toRight
    have h2 : #R ≤ #S.toRight := Finset.card_image_le
    have h3 : #Z = #S.toLeft := rfl
    omega
  suffices h : ∃ P : Pairs m, Z ⊆ P.1 ∧ P ∉ R by
    obtain ⟨P, h1, h2⟩ := h
    refine ⟨P, fun x hx => h1 (Finset.mem_toLeft.2 hx), fun q hq he => h2 ?_⟩
    exact Finset.mem_image.2 ⟨q, Finset.mem_toRight.2 hq, he⟩
  -- it is enough to find more than `#R` pairs that contain `Z`
  suffices h : ∃ F : Finset (Pairs m), (∀ P ∈ F, Z ⊆ P.1) ∧ #R < #F by
    obtain ⟨F, h1, h2⟩ := h
    obtain ⟨P, hP, hPR⟩ := Finset.exists_mem_notMem_of_card_lt_card h2
    exact ⟨P, h1 P hP, hPR⟩
  obtain h | h | h : #Z = 0 ∨ #Z = 1 ∨ #Z = 2 := by omega
  · refine ⟨univ, fun P _ => ?_, ?_⟩
    · rw [Finset.card_eq_zero.1 h]; exact Finset.empty_subset _
    · rw [Finset.card_univ, card_pairs]
      have h1 : (3 : ℕ).choose 2 ≤ m.choose 2 := Nat.choose_le_choose 2 hm
      have h2 : (3 : ℕ).choose 2 = 3 := by decide
      omega
  · obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h
    have h1 : 1 < #((univ : Finset (Fin m)).erase z) := by
      rw [Finset.card_erase_of_mem (mem_univ z), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h1
    have hx := (Finset.mem_erase.1 hx).1
    have hy := (Finset.mem_erase.1 hy).1
    refine ⟨{⟨{z, x}, Finset.card_pair hx.symm⟩, ⟨{z, y}, Finset.card_pair hy.symm⟩}, ?_, ?_⟩
    · intro P hP
      rw [Finset.mem_insert, Finset.mem_singleton] at hP
      rw [hz]
      rcases hP with rfl | rfl <;> simp
    · rw [Finset.card_pair]
      · omega
      · intro he
        have he' : ({z, x} : Finset (Fin m)) = {z, y} := congrArg Subtype.val he
        have : x ∈ ({z, y} : Finset (Fin m)) := by rw [← he']; simp
        rw [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.elim hx hxy
  · exact ⟨{⟨Z, h⟩}, fun P hP => by rw [Finset.mem_singleton.1 hP],
      by rw [Finset.card_singleton]; omega⟩

lemma tuzaA_inj (m w : ℕ) : Function.Injective (tuzaA m w) := by
  intro P Q h
  exact ((tuza_isISP m w) P Q).1 (h ▸ (tuza_isISP m w).disj Q)

lemma tuzaH_erase (P : Pairs m) : IsTrans ((tuzaH m w).erase (tuzaA m w P)) (tuzaB m w P) := by
  intro e he
  obtain ⟨hne, he⟩ := Finset.mem_erase.1 he
  obtain ⟨Q, -, rfl⟩ := Finset.mem_image.1 he
  refine Finset.not_disjoint_iff_nonempty_inter.1 fun h => hne ?_
  rw [((tuza_isISP m w) Q P).1 h]

lemma tuzaH_tau (hm : 3 ≤ m) : tau (tuzaH m w) = 3 := by
  obtain ⟨P, -⟩ := exists_pair_mem (by omega : 2 ≤ m) ⟨0, by omega⟩
  have hpos : 0 < #(tuzaA m w P) := by rw [card_tuzaA]; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
  have h1 : IsTrans (tuzaH m w) (insert x (tuzaB m w P)) := by
    refine isTrans_of_erase (fun f hf => ?_) ⟨x, Finset.mem_inter.2 ⟨hx, by simp⟩⟩
    exact (tuzaH_erase _ f hf).mono (Finset.inter_subset_inter_left (Finset.subset_insert _ _))
  apply le_antisymm
  · refine (tau_le h1).trans ((Finset.card_insert_le _ _).trans ?_)
    rw [card_tuzaB]
  · obtain ⟨S, hS, hcard⟩ := exists_tau ⟨_, h1⟩
    rw [← hcard]; exact tuzaH_trans hm hS

lemma tuzaH_critical (hm : 3 ≤ m) : Critical (tuzaH m w) := by
  intro e he
  obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 he
  rw [tuzaH_tau hm]
  have := tau_le (tuzaH_erase (w := w) P)
  rw [card_tuzaB] at this
  omega

lemma tuzaH_verts (hm : 3 ≤ m) : verts (tuzaH m w) = univ := by
  refine Finset.eq_univ_of_forall ?_
  rintro (x | q)
  · have h1 : 1 < #((univ : Finset (Fin m)).erase x) := by
      rw [Finset.card_erase_of_mem (mem_univ x), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.1 h1
    have hy := (Finset.mem_erase.1 hy).1
    have hz := (Finset.mem_erase.1 hz).1
    refine Finset.mem_biUnion.2 ⟨tuzaA m w ⟨{y, z}, Finset.card_pair hyz⟩,
      Finset.mem_image_of_mem _ (mem_univ _), mem_tuzaA_inl.2 ?_⟩
    simp [hy.symm, hz.symm]
  · exact Finset.mem_biUnion.2 ⟨tuzaA m w q.1, Finset.mem_image_of_mem _ (mem_univ _),
      mem_tuzaA_inr.2 rfl⟩

end extremal

/-- The extremal hypergraph is `r`-uniform. -/
theorem exists_critical {r : ℕ} (hr : 2 ≤ r) :
    ∃ (V : Type) (_ : DecidableEq V) (H : Finset (Finset V)), Critical H ∧ tau H = 3 ∧
      (∀ e ∈ H, #e = r) ∧ #(verts H) = M r := by
  have hm := ms_mem hr
  refine ⟨Fin (ms r) ⊕ (Pairs (ms r) × Fin (r + 2 - ms r)), inferInstance,
    tuzaH (ms r) (r + 2 - ms r), tuzaH_critical hm.1, tuzaH_tau hm.1, ?_, ?_⟩
  · intro e he
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 he
    rw [card_tuzaA]; omega
  · rw [tuzaH_verts hm.1, Finset.card_univ, tuza_card, M_eq_ms hr]

/-- **`v_max(r,3) = M r`** for hypergraphs with edges of size at most `r`. -/
theorem vmax_three {r : ℕ} (hr : 2 ≤ r) :
    IsGreatest {n : ℕ | ∃ (V : Type) (_ : DecidableEq V) (H : Finset (Finset V)), Critical H ∧
      tau H = 3 ∧ (∀ e ∈ H, #e ≤ r) ∧ #(verts H) = n} (M r) := by
  constructor
  · obtain ⟨V, _, H, h1, h2, h3, h4⟩ := exists_critical hr
    exact ⟨V, _, H, h1, h2, fun e he => (h3 e he).le, h4⟩
  · rintro n ⟨V, _, H, h1, h2, h3, rfl⟩
    exact card_verts_le hr h1 h2 h3

/-- **`v_max(r,3) = M r`** for `r`-uniform hypergraphs. -/
theorem vmax_three_uniform {r : ℕ} (hr : 2 ≤ r) :
    IsGreatest {n : ℕ | ∃ (V : Type) (_ : DecidableEq V) (H : Finset (Finset V)), Critical H ∧
      tau H = 3 ∧ (∀ e ∈ H, #e = r) ∧ #(verts H) = n} (M r) := by
  constructor
  · exact exists_critical hr
  · rintro n ⟨V, _, H, h1, h2, h3, rfl⟩
    exact card_verts_le hr h1 h2 fun e he => (h3 e he).le

end Tuza
