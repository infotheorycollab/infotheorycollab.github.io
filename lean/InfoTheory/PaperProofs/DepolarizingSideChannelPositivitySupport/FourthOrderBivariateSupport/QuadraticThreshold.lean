import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.AsymCapacityThreshold

/-!
# The exact maximum and discriminant threshold in Theorem 2(2)

The manuscript's finite exact-rational verification gives the two outer
sign bounds and the middle derivative sign. Strict monotonicity on the
middle interval is the consequence of that derivative sign used here.
-/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

/-- The three interval conclusions of the exact-rational discriminant certificate.
The lower endpoint of the numerical enclosure of `pLn` is sufficient to certify
the left sign on the interval with endpoint `pLn` itself. -/
structure FourthOrderDiscriminantCertificate : Prop where
  left_neg : ∀ p ∈ Set.Icc pLn (471 / 2000 : ℝ), discriminantG p < 0
  middle_mono : StrictMonoOn discriminantG (Set.Icc (471 / 2000 : ℝ) (589 / 2500))
  right_pos : ∀ p ∈ Set.Icc (589 / 2500 : ℝ) (1 / 4), 0 < discriminantG p

lemma asymPStar_mem_middle : asymPStar ∈ Set.Icc (471 / 2000 : ℝ) (589 / 2500) :=
  ⟨(by norm_num [pStarLo] : (471 / 2000 : ℝ) ≤ pStarLo).trans asymPStar_spec.1.1,
    asymPStar_spec.1.2.trans (by norm_num [pStarHi])⟩

lemma asymPStar_mem_unassisted_interval : asymPStar ∈ Set.Ioo pLn (1 / 4) :=
  ⟨(pLn_bracket.2.trans_lt (by norm_num [pLnHi, pStarLo] : pLnHi < pStarLo)).trans_le
      asymPStar_spec.1.1,
    asymPStar_spec.1.2.trans_lt (by norm_num [pStarHi])⟩

/-- Every point from the unassisted threshold up to the discriminant root has negative discriminant. -/
theorem discriminantG_neg_below_asymPStar (cert : FourthOrderDiscriminantCertificate)
    {p : ℝ} (hLn : pLn ≤ p) (hp : p < asymPStar) : discriminantG p < 0 := by
  rcases le_or_gt p (471 / 2000 : ℝ) with hLeft | hMid
  · exact cert.left_neg p ⟨hLn, hLeft⟩
  · have hg := cert.middle_mono
      ⟨hMid.le, hp.le.trans asymPStar_mem_middle.2⟩ asymPStar_mem_middle hp
    simpa only [asymPStar_spec.2] using hg

/-- The discriminant is positive to the right of the root through the quarter-noise point. -/
theorem discriminantG_pos_above_asymPStar (cert : FourthOrderDiscriminantCertificate)
    {p : ℝ} (hp : asymPStar < p) (hQuarter : p ≤ 1 / 4) : 0 < discriminantG p := by
  rcases le_or_gt p (589 / 2500 : ℝ) with hMid | hRight
  · have hg := cert.middle_mono asymPStar_mem_middle
      ⟨asymPStar_mem_middle.1.trans hp.le, hMid⟩ hp
    simpa only [asymPStar_spec.2] using hg
  · exact cert.right_pos p ⟨hRight.le, hQuarter⟩

/-- The enclosed fourth-order threshold is the unique discriminant root on the full
interval between the unassisted threshold and the quarter-noise point. -/
theorem asymPStar_eq_of_discriminantG_eq_zero (cert : FourthOrderDiscriminantCertificate)
    {p : ℝ} (hLn : pLn ≤ p) (hQuarter : p ≤ 1 / 4) (hZero : discriminantG p = 0) :
    p = asymPStar := by
  rcases lt_trichotomy p asymPStar with hBelow | hEqual | hAbove
  · exact False.elim ((discriminantG_neg_below_asymPStar cert hLn hBelow).ne hZero)
  · exact hEqual
  · exact False.elim ((discriminantG_pos_above_asymPStar cert hAbove hQuarter).ne hZero.symm)

/-- The fourth-order quadratic attains the stated greatest value over all real
perturbation coefficients, at `-Q1 p / (2 * Q2 p)`. -/
theorem fourthOrder_quadratic_maximum {p : ℝ} (hQ2 : Q2 p < 0) :
    IsGreatest (Set.range fun β : ℝ => Q2 p * β ^ 2 + Q1 p * β + Q0 p)
      (Q0 p - Q1 p ^ 2 / (4 * Q2 p)) := by
  let βStar := -Q1 p / (2 * Q2 p)
  have hComplete (β : ℝ) :
      Q2 p * β ^ 2 + Q1 p * β + Q0 p =
        Q0 p - Q1 p ^ 2 / (4 * Q2 p) + Q2 p * (β - βStar) ^ 2 := by
    dsimp [βStar]
    field_simp [hQ2.ne]
    ring
  refine ⟨⟨βStar, ?_⟩, ?_⟩
  · simp [hComplete βStar]
  · rintro _ ⟨β, rfl⟩
    simp only [hComplete]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hQ2.le (sq_nonneg _))

/-- Theorem 2(2), relative to the manuscript's exact-rational interval certificate.
The enclosed root is unique and the displayed maximum is positive throughout
the interval between the two thresholds. -/
theorem thm_fourth_order_quadratic_threshold (cert : FourthOrderDiscriminantCertificate) :
    (∀ p ∈ Set.Ioc pLn (1 / 4 : ℝ), Q2 p < 0) ∧
    (asymPStar ∈ Set.Ioo pLn (1 / 4) ∧ asymPStar ∈ Set.Icc pStarLo pStarHi ∧
      discriminantG asymPStar = 0 ∧
      ∀ p ∈ Set.Ioo pLn (1 / 4), discriminantG p = 0 → p = asymPStar) ∧
    ∀ p ∈ Set.Ioo pLn asymPStar,
      IsGreatest (Set.range fun β : ℝ => Q2 p * β ^ 2 + Q1 p * β + Q0 p)
        (Q0 p - Q1 p ^ 2 / (4 * Q2 p)) ∧ 0 < Q0 p - Q1 p ^ 2 / (4 * Q2 p) := by
  refine ⟨fun _ hp => Q2_neg_of_gt_pLn hp.1 hp.2, ?_, ?_⟩
  · exact ⟨asymPStar_mem_unassisted_interval, asymPStar_spec.1, asymPStar_spec.2,
      fun _ hp hZero => asymPStar_eq_of_discriminantG_eq_zero cert hp.1.le hp.2.le hZero⟩
  · intro p hp
    have hQ2 := Q2_neg_of_gt_pLn hp.1 (hp.2.trans asymPStar_mem_unassisted_interval.2).le
    have hg := discriminantG_neg_below_asymPStar cert hp.1.le hp.2
    refine ⟨fourthOrder_quadratic_maximum hQ2, ?_⟩
    have hValue : Q0 p - Q1 p ^ 2 / (4 * Q2 p) = discriminantG p / (4 * Q2 p) := by
      unfold discriminantG
      field_simp [hQ2.ne]
    rw [hValue]
    exact div_pos_of_neg_of_neg hg (mul_neg_of_pos_of_neg (by norm_num) hQ2)

run_cmd do
  for result in #[``discriminantG_neg_below_asymPStar, ``discriminantG_pos_above_asymPStar,
      ``asymPStar_eq_of_discriminantG_eq_zero, ``fourthOrder_quadratic_maximum,
      ``thm_fourth_order_quadratic_threshold] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
