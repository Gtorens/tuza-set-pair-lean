module

public import TuzaSetPair.General.Weights

/-!
# Local lemmas and the walk

`step` describes what happens if a point `z` of a good pair `(Y,z)` is replaced by a point `x ∈ A h`:
either a bad pair appears (`Term`), or the pair `(Y,x)` is good again. `walk` applies this step again and
again to a good pair with an active set `D`, until after fewer than `#D` rounds a bad pair appears.
`Back z j Y` is the set of the possible starting pairs of a walk with `j` rounds that ends in `Y`.
-/

@[expose] public section

namespace TuzaGen

open Finset Tuza

variable {ι α : Type*} [Fintype ι] [DecidableEq α] {A B : ι → Finset α} {a b : ℕ}

/-! ### Good pairs with the same first set -/

/-- (3a) Two good pairs `(Y,z)`, `(Y,z')` with `z ≠ z'`. -/
lemma Good.mem_A (h : IsISP A B) {g g' : ι} {Y : Finset α} {z z' : α} (h1 : Good A B g Y z)
    (h2 : Good A B g' Y z') (hz : z ≠ z') : z ∈ A g' := by
  have hg : g ≠ g' := by
    rintro rfl
    have := h1.B_sub h2.memB
    rw [Finset.mem_insert] at this
    rcases this with h3 | h3
    · exact hz h3.symm
    · exact h2.notMem h3
  obtain ⟨t, htB, htA⟩ := h.meet hg
  have := h1.B_sub htB
  rw [Finset.mem_insert] at this
  rcases this with rfl | h3
  · exact htA
  · exact absurd h3 (h2.notMem_A htA)

open Classical in
/-- For given `Y` at most `a + 1` points `z` give a good pair `(Y,z)`. -/
lemma card_good_z_le (h : IsISP A B) (hA : ∀ i, #(A i) ≤ a) (Y : Finset α) :
    #((vset B).filter fun z => ∃ g, Good A B g Y z) ≤ a + 1 := by
  by_cases hc : ∃ z g, Good A B g Y z
  · obtain ⟨z0, g0, h0⟩ := hc
    have hsub : ((vset B).filter fun z => ∃ g, Good A B g Y z) ⊆ insert z0 (A g0) := by
      intro z hz
      obtain ⟨g, hg⟩ := (Finset.mem_filter.1 hz).2
      by_cases hz0 : z = z0
      · exact hz0 ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hg.mem_A h h0 hz0)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hA g0) 1))
  · push Not at hc
    rw [Finset.filter_eq_empty_iff.2 fun z _ ⟨g, hg⟩ => hc z g hg]
    simp

open Classical in
/-- (3b) If `Y` contains no `B l`, then at most `b` indices `i` have `B i ⊆ Y ∪ {z}` and
`#(A i ∩ Y) = 1`. -/
lemma card_one_le (h : IsISP A B) (hB : ∀ i, #(B i) = b) {Y : Finset α} {z : α}
    (hI : Indep B Y) : #(univ.filter fun i => B i ⊆ insert z Y ∧ #(A i ∩ Y) = 1) ≤ b := by
  set S := univ.filter fun i => B i ⊆ insert z Y ∧ #(A i ∩ Y) = 1 with hS
  rcases S.eq_empty_or_nonempty with h0 | ⟨i0, hi0⟩
  · rw [h0]; simp
  have hz : ∀ i ∈ S, z ∈ B i := by
    intro i hi
    by_contra hzi
    exact hI i ((Finset.subset_insert_iff_of_notMem hzi).1 (Finset.mem_filter.1 hi).2.1)
  have hx : ∀ i, ∃ x, i ∈ S → A i ∩ Y = {x} := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hi).2.2
      exact ⟨x, fun _ => hx⟩
    · exact ⟨z, fun h => absurd h hi⟩
  choose x hx using hx
  have hxA : ∀ i ∈ S, x i ∈ A i := fun i hi =>
    (Finset.mem_inter.1 (hx i hi ▸ Finset.mem_singleton_self _ : x i ∈ A i ∩ Y)).1
  have key : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i ∈ B j ∧ x i ≠ z := by
    intro i hi j hj hij
    obtain ⟨t, htB, htA⟩ := h.meet hij.symm
    have htz : t ≠ z := by
      rintro rfl; exact h.notMem_A (hz i hi) htA
    have htY : t ∈ Y := Finset.mem_of_mem_insert_of_ne ((Finset.mem_filter.1 hj).2.1 htB) htz
    have : t ∈ A i ∩ Y := Finset.mem_inter.2 ⟨htA, htY⟩
    rw [hx i hi, Finset.mem_singleton] at this
    subst this
    exact ⟨htB, htz⟩
  have h1 : #(S.erase i0) ≤ #((B i0).erase z) := by
    refine Finset.card_le_card_of_injOn x (fun i hi => ?_) ?_
    · obtain ⟨hne, hi⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hi)
      have := key i hi i0 hi0 hne
      exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨this.2, this.1⟩)
    · intro i hi j hj hij
      have hi := (Finset.mem_erase.1 (Finset.mem_coe.1 hi)).2
      have hj := (Finset.mem_erase.1 (Finset.mem_coe.1 hj)).2
      by_contra hne
      exact h.notMem_A (hij ▸ (key i hi j hj hne).1) (hxA j hj)
  rw [Finset.card_erase_of_mem hi0, Finset.card_erase_of_mem (hz i0 hi0), hB] at h1
  have h2 := Finset.card_pos.2 ⟨z, hz i0 hi0⟩
  rw [hB] at h2
  omega

/-! ### One step -/

/-- The bad pair `(U,v)` that appears if `x ∈ A h` is added to the good pair `(Y,z)` of `h`: one of
`(Y+x, z)`, `(Y, x)`, `(Y-y+x, z)`; in the last case `(Y-y+x, y)` is good. -/
def Term (A B : ι → Finset α) (Y : Finset α) (z : α) (h : ι) (x : α) (U : Finset α) (v : α) : Prop :=
  Bad A B U v ∧ ((U = insert x Y ∧ v = z) ∨ (U = Y ∧ v = x) ∨
    (v = z ∧ ∃ y ∈ Y, y ∉ B h ∧ U = insert x (Y.erase y) ∧ ∃ g, Good A B g U y))

omit [Fintype ι] in
lemma insert_erase_swap {Y : Finset α} {x y : α} (hy : y ∈ Y) :
    insert y (insert x (Y.erase y)) = insert x Y := by
  rw [Finset.insert_comm, Finset.insert_erase hy]

/-- (3c) The step. -/
lemma step (hs : IsISP A B) (hAV : ∀ i, A i ⊆ vset B) (hB : ∀ i, #(B i) = b) {h : ι} {Y : Finset α}
    {z x : α} (hg : Good A B h Y z) (hx : x ∈ A h) :
    (∃ U v, Term A B Y z h x U v) ∨
      ∃ g, B g = insert x ((B h).erase z) ∧ z ∈ A g ∧ Good A B g Y x ∧
        ∀ y ∈ (B h).erase z, Good A B g (insert x (Y.erase y)) y := by
  have hxV := hAV h hx
  have hxY := hg.notMem_A hx
  have hxz : x ≠ z := by rintro rfl; exact hs.notMem_A hg.memB hx
  have hxB : x ∉ B h := hs.notMem_B hx
  by_cases hI : Indep B (insert x Y)
  · -- the pair `(Y+x, z)` is bad
    refine Or.inl ⟨insert x Y, z, ⟨⟨Finset.insert_subset hxV hg.sub, subset_vset B h hg.memB, ?_, hI,
      h, hg.B_sub.trans (Finset.insert_subset_insert _ (Finset.subset_insert _ _))⟩, ?_⟩,
      Or.inl ⟨rfl, rfl⟩⟩
    · rw [Finset.mem_insert, not_or]; exact ⟨hxz.symm, hg.notMem⟩
    · intro i hi
      obtain rfl := hi.uniq hs (hg.B_sub.trans
        (Finset.insert_subset_insert z (Finset.subset_insert x Y)))
      exact hi.notMem_A hx (Finset.mem_insert_self _ _)
  · unfold Indep at hI
    push Not at hI
    have hcp : CP B Y x := ⟨hg.sub, hxV, hxY, hg.indep hs, hI⟩
    by_cases hb : ∀ i, ¬ Good A B i Y x
    · exact Or.inl ⟨Y, x, ⟨hcp, hb⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    push Not at hb
    obtain ⟨g, hgx⟩ := hb
    have hsw : ∀ y ∈ (B g).erase x, Good A B g (insert x (Y.erase y)) y := by
      intro y hy
      have hyY := hgx.erase_sub hy
      obtain ⟨hyx, hyB⟩ := Finset.mem_erase.1 hy
      refine ⟨Finset.insert_subset hxV ((Finset.erase_subset _ _).trans hg.sub), hyB, ?_, ?_, ?_⟩
      · rw [Finset.mem_insert, not_or]; exact ⟨hyx, Finset.notMem_erase _ _⟩
      · rw [insert_erase_swap hyY]; exact hgx.B_sub
      · rw [insert_erase_swap hyY]; exact hgx.disj
    by_cases hsub : (B g).erase x ⊆ (B h).erase z
    · have he : (B g).erase x = (B h).erase z := by
        refine Finset.eq_of_subset_of_card_le hsub ?_
        rw [Finset.card_erase_of_mem hg.memB, Finset.card_erase_of_mem hgx.memB, hB, hB]
      have hBg : B g = insert x ((B h).erase z) := by
        rw [← he, Finset.insert_erase hgx.memB]
      have hgh : h ≠ g := by rintro rfl; exact hxB hgx.memB
      obtain ⟨t, htB, htA⟩ := hs.meet hgh
      have htz : t = z := by
        by_contra hne
        refine hs.notMem_A (?_ : t ∈ B g) htA
        rw [hBg]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, htB⟩)
      exact Or.inr ⟨g, hBg, htz ▸ htA, hgx, fun y hy => hsw y (he ▸ hy)⟩
    · obtain ⟨y, hy, hyh⟩ := Finset.not_subset.1 hsub
      have hyY := hgx.erase_sub hy
      have hyz : y ≠ z := by rintro rfl; exact hg.notMem hyY
      have hyB : y ∉ B h := fun h1 => hyh (Finset.mem_erase.2 ⟨hyz, h1⟩)
      have hgy := hsw y hy
      have hBh : B h ⊆ insert z (insert x (Y.erase y)) := by
        intro w hw
        by_cases hwz : w = z
        · exact hwz ▸ Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, ?_⟩))
          · rintro rfl; exact hyB hw
          · exact Finset.mem_of_mem_insert_of_ne (hg.B_sub hw) hwz
      refine Or.inl ⟨insert x (Y.erase y), z, ⟨⟨hgy.sub, subset_vset B h hg.memB, ?_, hgy.indep hs, h,
        hBh⟩, ?_⟩, Or.inr (Or.inr ⟨rfl, y, hyY, hyB, rfl, g, hgy⟩)⟩
      · rw [Finset.mem_insert, not_or]
        exact ⟨hxz.symm, fun h1 => hg.notMem (Finset.mem_erase.1 h1).2⟩
      · intro i hi
        obtain rfl := hi.uniq hs hBh
        exact hi.notMem_A hx (Finset.mem_insert_self _ _)

/-! ### The backward sets -/

open Classical in
/-- The possible starting pairs `(Y0,P)` of a walk with `j` rounds that ends in `Y`; `P` is the set of
the points that were added. -/
noncomputable def Back (A B : ι → Finset α) (z : α) : ℕ → Finset α → Finset (Finset α × Finset α)
  | 0, Y => {(Y, ∅)}
  | j + 1, Y => (univ.filter fun h => Good A B h Y z).biUnion fun h =>
      ((B h).erase z).biUnion fun x => (A h).biUnion fun y =>
        (Back A B z j (insert y (Y.erase x))).image fun q => (q.1, insert x q.2)

lemma mem_Back_succ {z : α} {j : ℕ} {Y : Finset α} {q : Finset α × Finset α} :
    q ∈ Back A B z (j + 1) Y ↔ ∃ h, Good A B h Y z ∧ ∃ x ∈ (B h).erase z, ∃ y ∈ A h,
      ∃ q' ∈ Back A B z j (insert y (Y.erase x)), (q'.1, insert x q'.2) = q := by
  simp only [Back, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]

lemma card_Back_le (hs : IsISP A B) (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) = b) (z : α) :
    ∀ (j : ℕ) (Y : Finset α), #(Back A B z j Y) ≤ ((b - 1) * a) ^ j := by
  classical
  intro j
  induction j with
  | zero => intro Y; simp [Back]
  | succ j ih =>
    intro Y
    rw [Back]
    have h1 : #(univ.filter fun h => Good A B h Y z) ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi l hl
      exact ((Finset.mem_filter.1 hl).2.uniq hs (Finset.mem_filter.1 hi).2.B_sub)
    refine (Finset.card_biUnion_le_card_mul _ _ (((b - 1) * a) ^ (j + 1)) fun h hh => ?_).trans
      ((Nat.mul_le_mul_right _ h1).trans (one_mul _).le)
    have hg := (Finset.mem_filter.1 hh).2
    refine (Finset.card_biUnion_le_card_mul _ _ (a * ((b - 1) * a) ^ j) fun x _ => ?_).trans ?_
    · refine (Finset.card_biUnion_le_card_mul _ _ (((b - 1) * a) ^ j) fun y _ => ?_).trans
        (Nat.mul_le_mul_right _ (hA h))
      exact Finset.card_image_le.trans (ih _)
    · rw [Finset.card_erase_of_mem hg.memB, hB, pow_succ]
      exact le_of_eq (by ring)

lemma card_of_mem_Back {z : α} : ∀ (j : ℕ) (Y : Finset α) (q : Finset α × Finset α),
    q ∈ Back A B z j Y → #q.1 = #Y := by
  intro j
  induction j with
  | zero => intro Y q hq; rw [Back, Finset.mem_singleton] at hq; rw [hq]
  | succ j ih =>
    intro Y q hq
    obtain ⟨h, hg, x, hx, y, hy, q', hq', rfl⟩ := mem_Back_succ.1 hq
    have hxY := hg.erase_sub hx
    have hyY := hg.notMem_A hy
    change #q'.1 = #Y
    rw [ih _ _ hq', Finset.card_insert_of_notMem fun h => hyY (Finset.mem_erase.1 h).2,
      Finset.card_erase_of_mem hxY]
    have := Finset.card_pos.2 ⟨x, hxY⟩
    omega

/-! ### The walk -/

/-- `D` is an active set for the pair `(Y,z)`, which is good for `i`. -/
def Act (A B : ι → Finset α) (i : ι) (Y : Finset α) (z : α) (D : Finset α) : Prop :=
  Good A B i Y z ∧ D.Nonempty ∧ ∃ f, B f ∩ A i = D ∧ z ∉ B f ∧ (B f ∩ out A B i).Nonempty ∧
    B f ∩ out A B i ⊆ Y

/-- The end of a walk: a bad pair `(U,v)` appears either directly from `(Y,z)` and `x`, or from the good
pair `(Y',y')` with `Y' = Y - y' + x` and `z`. -/
def End (A B : ι → Finset α) (Y : Finset α) (z x : α) : Prop :=
  ∃ h, Good A B h Y z ∧ x ∈ A h ∧ ((∃ U v, Term A B Y z h x U v) ∨
    ∃ y ∈ (B h).erase z, ∃ g, Good A B g (insert x (Y.erase y)) y ∧ x ∈ B g ∧ z ∈ A g ∧
      ∃ U v, Term A B (insert x (Y.erase y)) y g z U v)

/-- (3d) The walk. -/
lemma walk (hs : IsISP A B) (hAV : ∀ i, A i ⊆ vset B) (hB : ∀ i, #(B i) = b) {i0 : ι}
    {Y0 D : Finset α} {z : α} (hact : Act A B i0 Y0 z D) :
    ∃ j < #D, ∃ Y P x, (Y0, P) ∈ Back A B z j Y ∧ #P = j ∧ P ⊆ D ∧ x ∈ D ∧ x ∉ P ∧
      End A B Y z x := by
  obtain ⟨hg0, hD, f, hfD, hzf, ⟨k, hk⟩, hfY⟩ := hact
  obtain ⟨hkf, hko⟩ := Finset.mem_inter.1 hk
  obtain ⟨-, hkA, hkB⟩ := mem_out.1 hko
  have hDf : D ⊆ B f := hfD ▸ Finset.inter_subset_left
  have hDA : D ⊆ A i0 := hfD ▸ Finset.inter_subset_right
  have hkD : k ∉ D := fun h => hkA (hDA h)
  have hdpos := Finset.card_pos.2 hD
  -- the statement for a state in round `i`
  suffices H : ∀ r i Y P h, i + (r + 1) = #D → Good A B h Y z → (Y0, P) ∈ Back A B z i Y → #P = i →
      P ⊆ D → P ⊆ B h → B f \ Y = D \ P → k ∉ B h →
      ∃ j < #D, ∃ Y P x, (Y0, P) ∈ Back A B z j Y ∧ #P = j ∧ P ⊆ D ∧ x ∈ D ∧ x ∉ P ∧
        End A B Y z x by
    refine H (#D - 1) 0 Y0 ∅ i0 (by omega) hg0 (by simp [Back]) rfl (Finset.empty_subset _)
      (Finset.empty_subset _) ?_ hkB
    ext x
    simp only [Finset.mem_sdiff, Finset.notMem_empty, not_false_iff, and_true]
    constructor
    · rintro ⟨hxf, hxY⟩
      by_contra hxD
      have hxA : x ∉ A i0 := fun h => hxD (hfD ▸ Finset.mem_inter.2 ⟨hxf, h⟩)
      by_cases hxB : x ∈ B i0
      · by_cases hxz : x = z
        · exact hzf (hxz ▸ hxf)
        · exact hxY (hg0.erase_sub (Finset.mem_erase.2 ⟨hxz, hxB⟩))
      · exact hxY (hfY (Finset.mem_inter.2 ⟨hxf, mem_out.2 ⟨subset_vset B f hxf, hxA, hxB⟩⟩))
    · intro hx; exact ⟨hDf hx, hg0.notMem_A (hDA hx)⟩
  intro r
  induction r with
  | zero =>
    intro i Y P h hi hg hback hP hPD hPB hfYe hkh
    have hfh : f ≠ h := by rintro rfl; exact hkh hkf
    obtain ⟨x, hxf, hxA⟩ := hs.meet hfh
    have hxY := hg.notMem_A hxA
    have hxDP : x ∈ D \ P := hfYe ▸ Finset.mem_sdiff.2 ⟨hxf, hxY⟩
    obtain ⟨hxD, hxP⟩ := Finset.mem_sdiff.1 hxDP
    rcases step hs hAV hB hg hxA with hT | ⟨g, hBg, hzg, hgx, -⟩
    · exact ⟨i, by omega, Y, P, x, hback, hP, hPD, hxD, hxP, h, hg, hxA, Or.inl hT⟩
    · exfalso
      have h1 : #(D \ P) = 1 := by rw [Finset.card_sdiff_of_subset hPD]; omega
      obtain ⟨x', hx'⟩ := Finset.card_eq_one.1 h1
      have h2 : B f ⊆ insert x Y := by
        intro w hw
        by_cases hwY : w ∈ Y
        · exact Finset.mem_insert_of_mem hwY
        · have h3 : w ∈ D \ P := hfYe ▸ Finset.mem_sdiff.2 ⟨hw, hwY⟩
          rw [hx', Finset.mem_singleton] at h3 hxDP
          rw [h3, hxDP]; exact Finset.mem_insert_self _ _
      obtain rfl := hgx.uniq hs h2
      rw [hBg, Finset.mem_insert, Finset.mem_erase] at hkf
      rcases hkf with rfl | hkf
      · exact hkD hxD
      · exact hkh hkf.2
  | succ r ih =>
    intro i Y P h hi hg hback hP hPD hPB hfYe hkh
    have hfh : f ≠ h := by rintro rfl; exact hkh hkf
    obtain ⟨x, hxf, hxA⟩ := hs.meet hfh
    have hxY := hg.notMem_A hxA
    have hxDP : x ∈ D \ P := hfYe ▸ Finset.mem_sdiff.2 ⟨hxf, hxY⟩
    obtain ⟨hxD, hxP⟩ := Finset.mem_sdiff.1 hxDP
    have hxz : x ≠ z := by rintro rfl; exact hzf hxf
    rcases step hs hAV hB hg hxA with hT | ⟨g, hBg, hzg, hgx, hsw⟩
    · exact ⟨i, by omega, Y, P, x, hback, hP, hPD, hxD, hxP, h, hg, hxA, Or.inl hT⟩
    -- a point `y` of `B h`, different from `z`, outside of `B f`
    have hy : ∃ y ∈ (B h).erase z, y ∉ B f := by
      by_contra hc
      push Not at hc
      have hkY : k ∈ Y := by
        by_contra hkY
        have : k ∈ D \ P := hfYe ▸ Finset.mem_sdiff.2 ⟨hkf, hkY⟩
        exact hkD (Finset.mem_sdiff.1 this).1
      have hd : Disjoint ((B h).erase z) (D \ P) := by
        rw [← hfYe, Finset.disjoint_left]
        intro w hw hw'
        exact (Finset.mem_sdiff.1 hw').2 (hg.erase_sub hw)
      have hk' : k ∉ (B h).erase z ∪ (D \ P) := by
        rw [Finset.mem_union, not_or]
        exact ⟨fun h1 => hkh (Finset.mem_erase.1 h1).2, fun h1 => hkD (Finset.mem_sdiff.1 h1).1⟩
      have hsub : insert k ((B h).erase z ∪ (D \ P)) ⊆ B f :=
        Finset.insert_subset hkf (Finset.union_subset hc (Finset.sdiff_subset.trans hDf))
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hk', Finset.card_union_of_disjoint hd,
        Finset.card_erase_of_mem hg.memB, Finset.card_sdiff_of_subset hPD, hB, hB] at hc
      omega
    obtain ⟨y, hy, hyf⟩ := hy
    have hgy := hsw y hy
    have hyY := hg.erase_sub hy
    obtain ⟨hyz, hyB⟩ := Finset.mem_erase.1 hy
    have hxy : x ≠ y := by rintro rfl; exact hyf hxf
    have hxBg : x ∈ B g := hBg ▸ Finset.mem_insert_self _ _
    rcases step hs hAV hB hgy hzg with hT | ⟨g2, hBg2, hyg2, hg2, -⟩
    · exact ⟨i, by omega, Y, P, x, hback, hP, hPD, hxD, hxP, h, hg, hxA,
        Or.inr ⟨y, hy, g, hgy, hxBg, hzg, hT⟩⟩
    refine ih (i + 1) (insert x (Y.erase y)) (insert x P) g2 (by omega) hg2 ?_ ?_ ?_ ?_ ?_ ?_
    · refine mem_Back_succ.2 ⟨g2, hg2, x, ?_, y, hyg2, (Y0, P), ?_, rfl⟩
      · rw [hBg2]
        exact Finset.mem_erase.2 ⟨hxz, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxy, hxBg⟩)⟩
      · rw [Finset.erase_insert fun h1 => hxY (Finset.mem_erase.1 h1).2, Finset.insert_erase hyY]
        exact hback
    · rw [Finset.card_insert_of_notMem hxP, hP]
    · exact Finset.insert_subset hxD hPD
    · rw [hBg2, hBg]
      intro w hw
      rw [Finset.mem_insert] at hw
      refine Finset.mem_insert_of_mem ?_
      rcases hw with rfl | hw
      · exact Finset.mem_erase.2 ⟨hxy, Finset.mem_insert_self _ _⟩
      · refine Finset.mem_erase.2 ⟨?_, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, hPB hw⟩)⟩
        · rintro rfl; exact hyf (hDf (hPD hw))
        · rintro rfl; exact hzf (hDf (hPD hw))
    · ext w
      have h1 : w ∈ B f \ Y ↔ w ∈ D \ P := by rw [hfYe]
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or, not_and] at h1 ⊢
      constructor
      · rintro ⟨h2, h3, h4⟩
        have h5 : w ≠ y := by rintro rfl; exact hyf h2
        have h6 := h1.1 ⟨h2, h4 h5⟩
        exact ⟨h6.1, h3, h6.2⟩
      · rintro ⟨h2, h3, h4⟩
        have h5 := h1.2 ⟨h2, h4⟩
        exact ⟨h5.1, h3, fun _ => h5.2⟩
    · rw [hBg2, hBg]
      simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      refine ⟨by rintro rfl; exact hzf hkf, fun _ => ⟨by rintro rfl; exact hkD hxD, fun _ => hkh⟩⟩

end TuzaGen
