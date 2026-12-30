import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveGeom

/-! The two extreme discriminant zeros below the equilibrium cutoff. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Set

variable {P : Params3}

private def branchScale (P : Params3) (law : ArrivalLaw) (y : ℝ) : ℝ :=
  match law with
  | .bernoulli => y * arrivalPGFReal .bernoulli P.lam3 y
  | .geometric => y

private def clearedA (P : Params3) (law : ArrivalLaw) (y : ℝ) : ℝ :=
  match law with
  | .bernoulli =>
      P.lam2 * ((1 - P.s2 - P.s3) * y + P.s3) * arrivalPGFReal .bernoulli P.lam3 y
  | .geometric => y * P.lam2 * (1 + P.lam3 * (1 - y))

private def clearedB (P : Params3) (law : ArrivalLaw) (y : ℝ) : ℝ :=
  match law with
  | .bernoulli =>
      ((1 - P.lam2) * ((1 - P.s2 - P.s3) * y + P.s3) + P.lam2 * P.s2 * y) *
        arrivalPGFReal .bernoulli P.lam3 y - y
  | .geometric =>
      (1 - P.s2 - P.s3) * y + P.s3 - y * (1 + P.lam2) * (1 + P.lam3 * (1 - y))

private def clearedDisc (P : Params3) (law : ArrivalLaw) (y : ℝ) : ℝ :=
  P.clearedB law y ^ 2 - 4 * P.clearedA law y * (P.branchScale law y * P.coeffC law y)

private lemma phi3_bern_pos (hB1 : P.Branch1) {y : ℝ} (hy : 0 ≤ y) :
    0 < arrivalPGFReal .bernoulli P.lam3 y := by
  unfold arrivalPGFReal
  nlinarith [P.lam3_lt_one hB1, mul_nonneg P.hlam3_pos.le hy]

private lemma branchScale_pos (hB1 : P.Branch1) (law : ArrivalLaw)
    {y : ℝ} (hy : 0 < y) : 0 < P.branchScale law y := by
  cases law
  · exact mul_pos hy (phi3_bern_pos hB1 hy.le)
  · exact hy

private lemma clearedA_eq (law : ArrivalLaw) {y : ℝ} (hy : y ≠ 0) :
    P.clearedA law y = P.branchScale law y * P.coeffA law y := by
  cases law <;> unfold clearedA branchScale coeffA <;> field_simp [hy] <;> ring

private lemma clearedB_eq (hB1 : P.Branch1) (law : ArrivalLaw) {y : ℝ} (hy : 0 < y) :
    P.clearedB law y = P.branchScale law y * P.coeffB law y := by
  cases law
  · have hphi := (phi3_bern_pos hB1 hy.le).ne'
    unfold clearedB branchScale coeffB
    field_simp [hy.ne', hphi]
    ring
  · unfold clearedB branchScale coeffB
    field_simp [hy.ne']
    ring

private lemma clearedDisc_eq (hB1 : P.Branch1) (law : ArrivalLaw) {y : ℝ} (hy : 0 < y) :
    P.clearedDisc law y = P.branchScale law y ^ 2 * P.discX law y := by
  unfold clearedDisc discX
  rw [clearedB_eq hB1 law hy, clearedA_eq law hy.ne']
  ring

private lemma exists_zero_between {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a < b) (ha : f a < 0) (hb : 0 < f b) :
    ∃ y ∈ Ioo a b, f y = 0 := by
  rcases intermediate_value_Icc hab.le hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f a) (f b) from ⟨ha.le, hb.le⟩) with ⟨y, hy, hzero⟩
  refine ⟨y, ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩, hzero⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith

/-- The extreme crossings enclose a negative value and the zero set is
separated from the two endpoints of the cutoff interval. -/
theorem lemma1_exists_extreme_discriminant_zeros (hB1 : P.Branch1) (law : ArrivalLaw) :
    ∃ y1 y2 : ℝ, 0 < y1 ∧ y1 < y2 ∧ y2 < P.yMax law ∧
      0 < P.coeffB law y1 ∧ P.coeffB law y2 < 0 ∧
      P.discX law y1 = 0 ∧ P.discX law y2 = 0 ∧
      (∀ y ∈ Icc y2 (P.yMax law), 0 ≤ P.discX law y) ∧
      (∃ y ∈ Ioo y1 y2, P.discX law y < 0) := by
  let m := P.yMax law
  let b := P.clearedB law
  let d := P.clearedDisc law
  have hm : 0 < m := yMax_pos hB1 law
  have hbCont : Continuous b := by
    dsimp [b]
    cases law <;> unfold clearedB arrivalPGFReal <;> fun_prop
  have hdCont : Continuous d := by
    dsimp [d]
    cases law <;> unfold clearedDisc clearedA clearedB branchScale arrivalPGFReal coeffC <;> fun_prop
  have hb0 : 0 < b 0 := by
    have h₂ := sub_pos.mpr (P.lam2_lt_one hB1)
    have h₃ := sub_pos.mpr (P.lam3_lt_one hB1)
    cases law
    · simpa [b, clearedB, arrivalPGFReal] using mul_pos (mul_pos h₂ P.s3_pos) h₃
    · simpa [b, clearedB] using P.s3_pos
  have hca := coeffC_gt_coeffA_yMax hB1 law
  have hsum := coeff_sum_yMax_eq_zero hB1 law
  have hdm : 0 < d m := by
    have hdisc : P.discX law m = (P.coeffC law m - P.coeffA law m) ^ 2 := by
      unfold discX
      rw [show P.coeffB law m = -(P.coeffA law m + P.coeffC law m) by linarith [hsum]]
      ring
    dsimp only [d]
    rw [clearedDisc_eq hB1 law hm, hdisc]
    exact mul_pos (sq_pos_of_pos (branchScale_pos hB1 law hm)) (sq_pos_of_pos (sub_pos.mpr hca.1))
  have hbm : b m < 0 := by
    dsimp only [b]
    rw [clearedB_eq hB1 law hm]
    exact mul_neg_of_pos_of_neg (branchScale_pos hB1 law hm) (by linarith [hca.1, hca.2, hsum])
  have hd0 : 0 < d 0 := by
    have hzero : P.branchScale law 0 = 0 := by cases law <;> simp [branchScale]
    dsimp only [d, clearedDisc]
    rw [hzero, zero_mul, mul_zero, sub_zero]
    exact sq_pos_of_pos hb0
  have hneg_of_b_zero (y : ℝ) (hy : y ∈ Ioc 0 m) (hb : b y = 0) : d y < 0 := by
    have hb' : P.coeffB law y = 0 := by
      dsimp only [b] at hb
      rw [clearedB_eq hB1 law hy.1] at hb
      exact (mul_eq_zero.mp hb).resolve_left (branchScale_pos hB1 law hy.1).ne'
    have hA := P.coeffA_pos_of_mem_Ioc law hy.1 (hy.2.trans (yMax_le_one law))
    dsimp only [d]
    rw [clearedDisc_eq hB1 law hy.1, discX, hb']
    have hneg : (0 : ℝ) ^ 2 - 4 * P.coeffA law y * P.coeffC law y < 0 := by
      nlinarith [mul_pos hA (coeffC_pos hB1 law y)]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (branchScale_pos hB1 law hy.1)) hneg
  obtain ⟨u, hu, hbu⟩ := exists_zero_between hbCont.neg hm (neg_lt_zero.mpr hb0) (neg_pos.mpr hbm)
  have hdu : d u < 0 :=
    hneg_of_b_zero u ⟨hu.1, hu.2.le⟩ (neg_eq_zero.mp hbu)
  obtain ⟨l, hl, hdl⟩ := exists_zero_between hdCont.neg hu.1 (neg_lt_zero.mpr hd0) (neg_pos.mpr hdu)
  obtain ⟨r, hr, hdr⟩ := exists_zero_between hdCont hu.2 hdu hdm
  let Z := Icc 0 m ∩ d ⁻¹' {0}
  have hZcompact : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage hdCont)
  have hlZ : l ∈ Z := ⟨⟨hl.1.le, hl.2.le.trans hu.2.le⟩, neg_eq_zero.mp hdl⟩
  have hrZ : r ∈ Z := ⟨⟨hu.1.le.trans hr.1.le, hr.2.le⟩, hdr⟩
  obtain ⟨y1, hy1Z, hleast⟩ := hZcompact.exists_isLeast ⟨l, hlZ⟩
  obtain ⟨y2, hy2Z, hgreatest⟩ := hZcompact.exists_isGreatest ⟨r, hrZ⟩
  have hy1mem : y1 ∈ Icc 0 m := hy1Z.1
  have hy2mem : y2 ∈ Icc 0 m := hy2Z.1
  have hd1 : d y1 = 0 := hy1Z.2
  have hd2 : d y2 = 0 := hy2Z.2
  have hy1 : 0 < y1 := lt_of_le_of_ne hy1mem.1 (by rintro rfl; linarith)
  have hy2 : y2 < m := lt_of_le_of_ne hy2mem.2 (by rintro rfl; linarith)
  have horder : y1 < y2 := (hleast hlZ).trans_lt (hl.2.trans (hr.1.trans_le (hgreatest hrZ)))
  have hnonneg_left (y : ℝ) (hy : y ∈ Icc 0 y1) : 0 ≤ d y := by
    by_contra! hneg
    have hypos : 0 < y := lt_of_le_of_ne hy.1 (by rintro rfl; linarith)
    obtain ⟨z, hz, hdz⟩ := exists_zero_between hdCont.neg hypos (neg_lt_zero.mpr hd0) (neg_pos.mpr hneg)
    have hzZ : z ∈ Z :=
      ⟨⟨hz.1.le, hz.2.le.trans (hy.2.trans hy1mem.2)⟩, neg_eq_zero.mp hdz⟩
    exact (hz.2.trans_le hy.2).not_ge (hleast hzZ)
  have hnonneg_right (y : ℝ) (hy : y ∈ Icc y2 m) : 0 ≤ d y := by
    by_contra! hneg
    have hyl : y < m := lt_of_le_of_ne hy.2 (by rintro rfl; linarith)
    obtain ⟨z, hz, hdz⟩ := exists_zero_between hdCont hyl hneg hdm
    have hzZ : z ∈ Z := ⟨⟨hy2mem.1.trans (hy.1.trans hz.1.le), hz.2.le⟩, hdz⟩
    exact (hy.1.trans_lt hz.1).not_ge (hgreatest hzZ)
  have hb1 : 0 < b y1 := by
    rcases lt_trichotomy (b y1) 0 with h | h | h
    · obtain ⟨z, hz, hbz⟩ := exists_zero_between hbCont.neg hy1 (neg_lt_zero.mpr hb0) (neg_pos.mpr h)
      exact False.elim ((hneg_of_b_zero z ⟨hz.1, hz.2.le.trans hy1mem.2⟩
        (neg_eq_zero.mp hbz)).not_ge (hnonneg_left z ⟨hz.1.le, hz.2.le⟩))
    · exact False.elim ((hneg_of_b_zero y1 ⟨hy1, hy1mem.2⟩ h).ne hd1)
    · exact h
  have hb2 : b y2 < 0 := by
    rcases lt_trichotomy (b y2) 0 with h | h | h
    · exact h
    · exact False.elim ((hneg_of_b_zero y2 ⟨hy1.trans horder, hy2mem.2⟩ h).ne hd2)
    · obtain ⟨z, hz, hbz⟩ := exists_zero_between hbCont.neg hy2 (neg_lt_zero.mpr h) (neg_pos.mpr hbm)
      exact False.elim ((hneg_of_b_zero z ⟨hy1.trans (horder.trans hz.1), hz.2.le⟩
        (neg_eq_zero.mp hbz)).not_ge (hnonneg_right z ⟨hz.1.le, hz.2.le⟩))
  have hb_sign (y : ℝ) (hy : 0 < y) : b y = P.branchScale law y * P.coeffB law y :=
    clearedB_eq hB1 law hy
  have hd_sign (y : ℝ) (hy : 0 < y) : d y = P.branchScale law y ^ 2 * P.discX law y :=
    clearedDisc_eq hB1 law hy
  refine ⟨y1, y2, hy1, horder, hy2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb_sign _ hy1] at hb1
    exact pos_of_mul_pos_right hb1 (branchScale_pos hB1 law hy1).le
  · rw [hb_sign _ (hy1.trans horder)] at hb2
    exact neg_of_mul_neg_right hb2 (branchScale_pos hB1 law (hy1.trans horder)).le
  · rw [hd_sign _ hy1] at hd1
    exact (mul_eq_zero.mp hd1).resolve_left (sq_pos_of_pos (branchScale_pos hB1 law hy1)).ne'
  · rw [hd_sign _ (hy1.trans horder)] at hd2
    exact (mul_eq_zero.mp hd2).resolve_left (sq_pos_of_pos (branchScale_pos hB1 law (hy1.trans horder))).ne'
  · intro y hy
    have hyp : 0 < y := hy1.trans (horder.trans_le hy.1)
    have h := hnonneg_right y hy
    rw [hd_sign _ hyp] at h
    exact nonneg_of_mul_nonneg_right h (sq_pos_of_pos (branchScale_pos hB1 law hyp))
  · refine ⟨u, ⟨(hleast hlZ).trans_lt hl.2, hr.1.trans_le (hgreatest hrZ)⟩, ?_⟩
    rw [hd_sign _ hu.1] at hdu
    exact neg_of_mul_neg_right hdu (sq_nonneg _)

/-- The ordered real endpoints exist for every Branch 1 parameter
choice and both arrival laws. -/
theorem lemma1_branch_endpoint_order (hB1 : P.Branch1) (law : ArrivalLaw) :
    ∃ y1 y2 : ℝ, 0 < y1 ∧ y1 < y2 ∧ y2 < P.yMax law ∧
      P.discX law y1 = 0 ∧ P.discX law y2 = 0 ∧
      (P.xPlusCurve law y1).re < 0 ∧ 1 < (P.xPlusCurve law y2).re ∧
      (P.xPlusCurve law y2).re < P.xEq law ∧
      (law = .bernoulli → 0 < arrivalPGFReal .bernoulli P.lam2 (P.xPlusCurve law y1).re) := by
  obtain ⟨y1, y2, hy1, h12, hy2, hB1y, hB2y, hD1, hD2, hDge, -⟩ :=
    lemma1_exists_extreme_discriminant_zeros hB1 law
  refine ⟨y1, y2, hy1, h12, hy2, hD1, hD2, ?_⟩
  exact lemma1_x1_x2_order hB1 law hy1 h12 hy2 hB1y hB2y hD1 hD2 hDge

end

open Lean Elab Command in
run_cmd do
  for n in [``lemma1_exists_extreme_discriminant_zeros, ``lemma1_branch_endpoint_order] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
