import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.CauchyDyadicHierarchy

/-! Assign pairs to one interaction list, with exact near-field fallback. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The top interaction list consists of separated boxes. Farther down the
    tree only the separated boxes with nearby parents are in the list. -/
def dyadicLevelInteraction : (j : ℕ) → Fin (dyadicLevelBoxes j) → Fin (dyadicLevelBoxes j) → Prop
  | 0, a, b => ¬cyclicBoxesNear a b
  | j + 1, a, b => ¬cyclicBoxesNear a b ∧
    cyclicBoxesNear (dyadicBoxParent (Fin.cast (dyadicLevelBoxes_succ j) a))
      (dyadicBoxParent (Fin.cast (dyadicLevelBoxes_succ j) b))

theorem dyadicLevelInteraction_separated (j : ℕ) {a b : Fin (dyadicLevelBoxes j)}
    (h : dyadicLevelInteraction j a b) : ¬cyclicBoxesNear a b := by
  cases j with
  | zero => exact h
  | succ j => exact h.1

/-- Each far pair is on exactly one of the actual box interaction lists;
    a pair in the leaf near field is on none. -/
theorem dyadicPair_interaction_partition {B D : ℕ} (hB : 0 < B)
    (a b : Fin (dyadicLevelBoxes D * B)) :
    (cyclicBoxesNear (dyadicLevelBoxOf hB le_rfl a) (dyadicLevelBoxOf hB le_rfl b) ∧
      ∀ j : Fin (D + 1), ¬dyadicLevelInteraction j.val
        (dyadicLevelBoxOf hB (Nat.le_of_lt_succ j.isLt) a)
        (dyadicLevelBoxOf hB (Nat.le_of_lt_succ j.isLt) b)) ∨
    (∃! j : Fin (D + 1), dyadicLevelInteraction j.val
      (dyadicLevelBoxOf hB (Nat.le_of_lt_succ j.isLt) a)
      (dyadicLevelBoxOf hB (Nat.le_of_lt_succ j.isLt) b)) := by
  classical
  let near (j : ℕ) := if h : j ≤ D then
    cyclicBoxesNear (dyadicLevelBoxOf hB h a) (dyadicLevelBoxOf hB h b) else False
  have hParent (j : ℕ) (hj : j < D) : near (j + 1) → near j := by
    simp only [near, dite_eq_left (show j + 1 ≤ D from hj), dite_eq_left (Nat.le_of_lt hj)]
    exact dyadicLevelBox_near_parent hB hj a b
  have hPast (i k : ℕ) (hik : i ≤ k) (hk : k ≤ D) (h : near k) : near i := by
    induction k, hik using Nat.le_induction with
    | base => exact h
    | succ l hl ih => exact ih (by omega) (hParent l (by omega) h)
  have hChar (j : ℕ) (hj : j ≤ D) : dyadicLevelInteraction j
      (dyadicLevelBoxOf hB hj a) (dyadicLevelBoxOf hB hj b) ↔
      ¬near j ∧ (j = 0 ∨ near (j - 1)) := by
    cases j with
    | zero => simp [dyadicLevelInteraction, near, hj]
    | succ j =>
      simp only [dyadicLevelInteraction, near, dite_eq_left hj, Nat.succ_sub_one, Nat.succ_ne_zero,
        false_or, dite_eq_left (Nat.le_of_lt (show j < D from hj)),
        dyadicLevelBoxOf_parent hB (show j < D from hj)]
  rcases dyadic_pair_first_separation near D hParent with h | ⟨j, hj, hUnique⟩
  · refine Or.inl ⟨by simpa [near] using h, ?_⟩
    intro l hl
    have hlD := Nat.le_of_lt_succ l.isLt
    exact ((hChar l.val hlD).mp hl).1 (hPast l.val D hlD le_rfl h)
  · refine Or.inr ⟨⟨j, Nat.lt_succ_of_le hj.1⟩, (hChar j hj.1).mpr hj.2, ?_⟩
    intro l hl
    have hlD := Nat.le_of_lt_succ l.isLt
    exact Fin.ext (hUnique l.val ⟨hlD, (hChar l.val hlD).mp hl⟩)

/-- Use the sole interaction level for a far pair and leave a near pair unassigned. -/
noncomputable def dyadicPairLevel {B D : ℕ} (hB : 0 < B)
    (a b : Fin (dyadicLevelBoxes D * B)) : Option (Fin (D + 1)) := by
  classical
  let interaction (j : Fin (D + 1)) := dyadicLevelInteraction j.val
    (dyadicLevelBoxOf hB (Nat.le_of_lt_succ j.isLt) a)
    (dyadicLevelBoxOf hB (Nat.le_of_lt_succ j.isLt) b)
  exact if h : ∃ j, interaction j then some h.choose else none

theorem dyadicPairLevel_eq_some {B D : ℕ} (hB : 0 < B)
    (a b : Fin (dyadicLevelBoxes D * B)) (j : Fin (D + 1)) :
    dyadicPairLevel hB a b = some j ↔ dyadicLevelInteraction j.val
      (dyadicLevelBoxOf hB (Nat.le_of_lt_succ j.isLt) a)
      (dyadicLevelBoxOf hB (Nat.le_of_lt_succ j.isLt) b) := by
  classical
  unfold dyadicPairLevel
  dsimp only
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    · intro hj
      rcases dyadicPair_interaction_partition hB a b with hNear | ⟨l, _, hl⟩
      · exact False.elim (hNear.2 j hj)
      · exact (hl _ h.choose_spec).trans (hl _ hj).symm
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun hj => h ⟨j, hj⟩


/-- A pair stays in the direct near field exactly when no level claims it. -/
theorem dyadicPairLevel_eq_none {B D : ℕ} (hB : 0 < B) (a b : Fin (dyadicLevelBoxes D * B)) :
    dyadicPairLevel hB a b = none ↔
      cyclicBoxesNear (dyadicLevelBoxOf hB le_rfl a) (dyadicLevelBoxOf hB le_rfl b) := by
  classical
  have hAncestor (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ D)
      (hn : cyclicBoxesNear (dyadicLevelBoxOf hB hk a) (dyadicLevelBoxOf hB hk b)) :
      cyclicBoxesNear (dyadicLevelBoxOf hB (hjk.trans hk) a) (dyadicLevelBoxOf hB (hjk.trans hk) b) := by
    induction k, hjk using Nat.le_induction with
    | base => exact hn
    | succ l hl ih =>
      have hlD : l < D := hk
      exact ih hlD.le (dyadicLevelBox_near_parent hB hlD a b hn)
  constructor
  · intro h
    rcases dyadicPair_interaction_partition hB a b with hNear | ⟨j,hj,_⟩
    · exact hNear.1
    · have he := (dyadicPairLevel_eq_some hB a b j).mpr hj
      rw [h] at he
      cases he
  · intro h
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro j hj
    have hNear := hAncestor j.val D (Nat.le_of_lt_succ j.isLt) le_rfl h
    exact dyadicLevelInteraction_separated j.val ((dyadicPairLevel_eq_some hB a b j).mp hj) hNear

theorem dyadicLevelInteraction_symm (j : ℕ) (a b : Fin (dyadicLevelBoxes j)) :
    dyadicLevelInteraction j a b ↔ dyadicLevelInteraction j b a := by
  have hSymm {n : ℕ} (x y : Fin n) : cyclicBoxesNear x y ↔ cyclicBoxesNear y x := by
    rw [cyclicBoxesNear_iff, cyclicBoxesNear_iff, add_comm]
  cases j with
  | zero => simp only [dyadicLevelInteraction, hSymm a b]
  | succ j =>
    simp only [dyadicLevelInteraction, hSymm a b, hSymm
      (dyadicBoxParent (Fin.cast (dyadicLevelBoxes_succ j) a))
      (dyadicBoxParent (Fin.cast (dyadicLevelBoxes_succ j) b))]

/-- At most five partners contribute to each box at any level. -/
theorem dyadicLevelInteraction_card_le (j : ℕ) (a : Fin (dyadicLevelBoxes j)) :
    (by classical exact (Finset.univ.filter (dyadicLevelInteraction j a)).card ≤ 5) := by
  classical
  cases j with
  | zero =>
    have he : Finset.univ.filter (dyadicLevelInteraction 0 a) =
        Finset.univ.filter (fun b => ¬cyclicBoxesNear a b) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dyadicLevelInteraction]
    rw [he]
    exact (cyclicBoxesInteraction_top_card_le a).trans (by decide : 3 ≤ 5)
  | succ j =>
    let e : Fin (dyadicLevelBoxes (j + 1)) ≃ Fin (2 * dyadicLevelBoxes j) :=
      finCongr (dyadicLevelBoxes_succ j)
    let a' := e a
    let L := Finset.univ.filter (dyadicLevelInteraction (j + 1) a)
    let R := Finset.univ.filter fun b => ¬cyclicBoxesNear a' b ∧
      cyclicBoxesNear (dyadicBoxParent a') (dyadicBoxParent b)
    have hNear (b : Fin (dyadicLevelBoxes (j + 1))) :
        cyclicBoxesNear a' (e b) ↔ cyclicBoxesNear a b := by
      simp only [cyclicBoxesNear_iff, a', e, finCongr_apply, Fin.val_cast]
      simp only [dyadicLevelBoxes_succ]
    have hMap : L.map e.toEmbedding ⊆ R := by
      intro b hb
      obtain ⟨c,hc,rfl⟩ := Finset.mem_map.mp hb
      have h := (Finset.mem_filter.mp hc).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact ⟨fun hc => h.1 ((hNear c).mp hc), h.2⟩
    have hCard := Finset.card_le_card hMap
    rw [Finset.card_map] at hCard
    exact hCard.trans (cyclicBoxesInteraction_card_le a')

/-- A box interaction list supports at most five box-widths of source coordinates. -/
theorem dyadicPairLevel_row_card_le {B D : ℕ} (hB : 0 < B)
    (a : Fin (dyadicLevelBoxes D * B)) (j : Fin (D + 1)) :
    (by classical exact (Finset.univ.filter fun b => dyadicPairLevel hB a b = some j).card ≤
      5 * dyadicLevelWidth B D j.val) := by
  classical
  let d := j.val
  have hd := Nat.le_of_lt_succ j.isLt
  let W := dyadicLevelWidth B D d
  let J := Finset.univ.filter (dyadicLevelInteraction d (dyadicLevelBoxOf hB hd a))
  let S := Finset.univ.filter fun b => dyadicPairLevel hB a b = some j
  have hW : 0 < W := Nat.mul_pos hB (by positivity)
  let f (b : S) : J × Fin W :=
    (⟨dyadicLevelBoxOf hB hd b.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (dyadicPairLevel_eq_some hB a b.val j).mp (Finset.mem_filter.mp b.property).2⟩⟩,
      ⟨b.val.val % W, Nat.mod_lt _ hW⟩)
  have hf : Function.Injective f := by
    intro a b he
    have hdiv : a.val.val / W = b.val.val / W :=
      congrArg (fun q : J × Fin W => q.1.val.val) he
    have hmod : a.val.val % W = b.val.val % W :=
      congrArg (fun q : J × Fin W => q.2.val) he
    apply Subtype.ext
    apply Fin.ext
    calc
      a.val.val = W * (a.val.val / W) + a.val.val % W := (Nat.div_add_mod _ _).symm
      _ = W * (b.val.val / W) + b.val.val % W := by rw [hdiv, hmod]
      _ = b.val.val := Nat.div_add_mod _ _
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hc
  exact hc.trans (Nat.mul_le_mul_right W (dyadicLevelInteraction_card_le d _))

/-- The same support bound applies to columns by symmetry of each list. -/
theorem dyadicPairLevel_col_card_le {B D : ℕ} (hB : 0 < B)
    (b : Fin (dyadicLevelBoxes D * B)) (j : Fin (D + 1)) :
    (by classical exact (Finset.univ.filter fun a => dyadicPairLevel hB a b = some j).card ≤
      5 * dyadicLevelWidth B D j.val) := by
  classical
  have he : (Finset.univ.filter fun a => dyadicPairLevel hB a b = some j) =
      (Finset.univ.filter fun a => dyadicPairLevel hB b a = some j) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dyadicPairLevel_eq_some]
    exact dyadicLevelInteraction_symm j.val _ _
  rw [he]
  exact dyadicPairLevel_row_card_le hB b j

/-- Each exact near-field evaluation reads at most five leaf boxes. -/
theorem dyadicPairLevel_near_card_le {B D : ℕ} (hB : 0 < B) (a : Fin (dyadicLevelBoxes D * B)) :
    (by classical exact (Finset.univ.filter fun b => dyadicPairLevel hB a b = none).card ≤ 5 * B) := by
  classical
  let box := dyadicLevelBoxOf hB (D := D) le_rfl
  let J := Finset.univ.filter (cyclicBoxesNear (box a))
  have hNear : (Finset.univ.filter fun b => dyadicPairLevel hB a b = none) =
      Finset.univ.filter (fun b => box b ∈ J) := by
    ext b
    simp only [J, box, Finset.mem_filter, Finset.mem_univ, true_and, dyadicPairLevel_eq_none]
  rw [hNear]
  apply (le_trans ?_) (Nat.mul_le_mul_right B (cyclicBoxesNear_card_le (box a)))
  change (Finset.univ.filter (fun b => box b ∈ J)).card ≤ J.card * B
  have h := dyadic_box_support_card_le hB J
  have hVal (b : Fin (dyadicLevelBoxes D * B)) : (box b).val = b.val / B := by
    simp [box, dyadicLevelBoxOf, dyadicLevelWidth]
  have hBox (b : Fin (dyadicLevelBoxes D * B)) :
      box b = ⟨b.val / B, (Nat.div_lt_iff_lt_mul hB).mpr b.isLt⟩ :=
    Fin.ext (hVal b)
  simpa only [hBox] using h

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
