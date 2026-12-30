import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveGeom

/-! A strict negative discriminant witness beyond the equilibrium cutoff. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Set

variable {P : Params3}

theorem coeffB_continuousOn_pos (hlam3 : P.lam3 < 1) (law : ArrivalLaw) :
    ContinuousOn (P.coeffB law) (Ioi 0) := by
  have hinv : ContinuousOn (fun y : ℝ => y⁻¹ - 1) (Ioi 0) :=
    (continuousOn_id.inv₀ fun _ hy => (mem_Ioi.mp hy).ne').sub continuousOn_const
  have hlinear : ContinuousOn (fun y : ℝ => 1 - P.s2 + P.s3 * (y⁻¹ - 1)) (Ioi 0) :=
    continuousOn_const.add (continuousOn_const.mul hinv)
  cases law
  · change ContinuousOn (fun y : ℝ =>
      (1 - P.lam2) * (1 - P.s2 + P.s3 * (y⁻¹ - 1)) + P.lam2 * P.s2 -
        (1 - P.lam3 + P.lam3 * y)⁻¹) (Ioi 0)
    have hphi : ContinuousOn (fun y : ℝ => (1 - P.lam3 + P.lam3 * y)⁻¹) (Ioi 0) := by
      refine (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).inv₀ ?_
      intro y hy
      exact (add_pos_of_pos_of_nonneg (sub_pos.mpr hlam3)
        (mul_nonneg P.hlam3_pos.le (mem_Ioi.mp hy).le)).ne'
    exact ((continuousOn_const.mul hlinear).add continuousOn_const).sub hphi
  · change ContinuousOn (fun y : ℝ => 1 - P.s2 + P.s3 * (y⁻¹ - 1) -
      (1 + P.lam2) * (1 + P.lam3 * (1 - y))) (Ioi 0)
    exact hlinear.sub (by fun_prop)

private lemma exists_positive_B_with_intervening_positive_A (hlam2 : P.lam2 < 1) (law : ArrivalLaw)
    {m : ℝ} (hm : 0 < m) (hgeom : law = .geometric → m < 1 + P.lam3⁻¹) :
    ∃ e > m, 0 < P.coeffB law e ∧ ∀ y ∈ Ioo m e, 0 < P.coeffA law y := by
  have ht : 0 < 1 - P.s2 - P.s3 := by linarith [P.s2_add_s3_lt_one]
  cases law
  · let b := (1 - P.lam2) * (1 - P.s2 - P.s3) + P.lam2 * P.s2
    have hb : 0 < b := add_pos (mul_pos (sub_pos.mpr hlam2) ht)
      (mul_pos P.hlam2_pos P.s2_pos)
    let e := 1 + m + (1 + b⁻¹) / P.lam3
    have hδ : 0 < (1 + b⁻¹) / P.lam3 := div_pos (by positivity) P.hlam3_pos
    have he : m < e := by dsimp only [e]; linarith
    have hep : 0 < e := hm.trans he
    have hphi : arrivalPGFReal .bernoulli P.lam3 e = 2 + P.lam3 * m + b⁻¹ := by
      unfold arrivalPGFReal
      dsimp only [e]
      field_simp [P.hlam3_pos.ne']
      ring
    refine ⟨e, he, ?_, ?_⟩
    · have hinv : (arrivalPGFReal .bernoulli P.lam3 e)⁻¹ < b := by
        rw [hphi]
        have hprod := mul_pos P.hlam3_pos hm
        exact (inv_lt_comm₀ (by linarith [inv_pos.mpr hb]) hb).mpr (by linarith)
      have hterm : 0 < (1 - P.lam2) * P.s3 * e⁻¹ :=
        mul_pos (mul_pos (sub_pos.mpr hlam2) P.s3_pos) (inv_pos.mpr hep)
      unfold coeffB
      dsimp only [b] at hinv
      linarith
    · intro y hy
      have hy0 : 0 < y := hm.trans hy.1
      unfold coeffA
      exact mul_pos P.hlam2_pos (by nlinarith [mul_pos P.s3_pos (inv_pos.mpr hy0)])
  · let e := 1 + P.lam3⁻¹
    have he : 1 < e := lt_add_of_pos_right _ (inv_pos.mpr P.hlam3_pos)
    have hre : P.lam3 * e = 1 + P.lam3 := by
      dsimp only [e]
      rw [mul_add, mul_one, mul_inv_cancel₀ P.hlam3_pos.ne']
      ring
    refine ⟨e, hgeom rfl, ?_, ?_⟩
    · have he_inv := mul_pos P.s3_pos (inv_pos.mpr (zero_lt_one.trans he))
      change 0 < 1 - P.s2 + P.s3 * (e⁻¹ - 1) - (1 + P.lam2) * (1 + P.lam3 * (1 - e))
      rw [show 1 + P.lam3 * (1 - e) = 0 by linarith [hre, mul_sub P.lam3 1 e, mul_one P.lam3]]
      linarith
    · intro y hy
      have hp := mul_lt_mul_of_pos_left hy.2 P.hlam3_pos
      unfold coeffA
      exact mul_pos P.hlam2_pos (by nlinarith)

theorem exists_outer_negative_discriminant (hlam2 : P.lam2 < 1) (hlam3 : P.lam3 < 1)
    (law : ArrivalLaw) {m : ℝ} (hm : 0 < m) (hBm : P.coeffB law m < 0)
    (hgeom : law = .geometric → m < 1 + P.lam3⁻¹) :
    ∃ y > m, P.discX law y < 0 := by
  obtain ⟨e, he, hBe, hA⟩ := exists_positive_B_with_intervening_positive_A hlam2 law hm hgeom
  have hcont : ContinuousOn (P.coeffB law) (Icc m e) :=
    (coeffB_continuousOn_pos hlam3 law).mono (fun _ hy => hm.trans_le hy.1)
  obtain ⟨y, hy, hBy⟩ := intermediate_value_Icc he.le hcont
    (show (0 : ℝ) ∈ Icc (P.coeffB law m) (P.coeffB law e) from ⟨hBm.le, hBe.le⟩)
  have hy' : y ∈ Ioo m e := by
    refine ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩
    · rintro rfl
      linarith
    · rintro rfl
      linarith
  refine ⟨y, hy'.1, ?_⟩
  unfold discX
  rw [hBy]
  have hCy : 0 < P.coeffC law y := by
    cases law
    · exact mul_pos (sub_pos.mpr hlam2) P.s2_pos
    · exact P.s2_pos
  nlinarith [mul_pos (hA y hy') hCy]

/-- For either law the discriminant becomes strictly negative again above
the equilibrium cutoff. In the geometric case the witness lies before
the zero of the leading kernel coefficient. -/
theorem lemma1_exists_outer_negative_discriminant (hB1 : P.Branch1) (law : ArrivalLaw) :
    ∃ y > P.yMax law, P.discX law y < 0 := by
  have hca := coeffC_gt_coeffA_yMax hB1 law
  apply exists_outer_negative_discriminant (P.lam2_lt_one hB1) (P.lam3_lt_one hB1)
    law (yMax_pos hB1 law)
  · linarith [hca.1, hca.2, coeff_sum_yMax_eq_zero hB1 law]
  · intro _
    exact (yMax_le_one law).trans_lt (lt_add_of_pos_right _ (inv_pos.mpr P.hlam3_pos))

end

open Lean Elab Command in
run_cmd do
  for n in [``coeffB_continuousOn_pos, ``exists_outer_negative_discriminant,
      ``lemma1_exists_outer_negative_discriminant] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
