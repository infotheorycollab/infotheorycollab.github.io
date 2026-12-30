import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveBranchCount

/-! Signs and root count for the dual quadratic in the asymmetric kernel. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Polynomial Set Filter Topology

variable {P : Params3}

private lemma dual_coeffA_pos (_hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℝ} (hx : 0 < x) (hxe : x ≤ P.xEq law) : 0 < P.coeffAy law x := by
  cases law
  · change 0 < P.lam3 * (1 - P.s3 + P.s2 * (x⁻¹ - 1))
    exact mul_pos P.hlam3_pos
      (by linarith [P.s2_add_s3_lt_one, mul_pos P.s2_pos (inv_pos.mpr hx)])
  · change 0 < P.lam3 * (1 + P.lam2 * (1 - x))
    have h := (le_div_iff₀ P.hlam2_pos).mp hxe
    exact mul_pos P.hlam3_pos
      (by nlinarith [P.s2_add_s3_lt_one, P.s3_pos, P.hlam2_pos])

private lemma dual_coeffC_pos (hB1 : P.Branch1) (law : ArrivalLaw) (x : ℝ) :
    0 < P.coeffCy law x := by
  cases law
  · exact mul_pos (sub_pos.mpr (P.lam3_lt_one hB1)) P.s3_pos
  · exact P.s3_pos

private lemma dual_coeff_sum_eq_zero (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℝ} (hx : x = 1 ∨ x = P.xEq law) :
    P.coeffAy law x + P.coeffBy law x + P.coeffCy law x = 0 := by
  have hs2 : 0 < 1 - P.s2 := by linarith [P.s2_add_s3_lt_one, P.s3_pos]
  have hlam2 := sub_pos.mpr (P.lam2_lt_one hB1)
  rcases hx with rfl | rfl
  · cases law <;> simp [coeffAy, coeffBy, coeffCy, coeffA, coeffB, coeffC, swap23, arrivalPGFReal] <;> ring
  · cases law
    · let xe := P.xEq .bernoulli
      have hxe : 0 < xe := zero_lt_one.trans (xEq_gt_one hB1 _)
      have hphi : 1 - P.lam2 + P.lam2 * xe = (1 - P.lam2) / (1 - P.s2) := by
        dsimp only [xe, xEq]
        field_simp [P.hlam2_pos.ne', hs2.ne']
        ring
      change P.lam3 * (1 - P.s3 + P.s2 * (xe⁻¹ - 1)) +
        ((1 - P.lam3) * (1 - P.s3 + P.s2 * (xe⁻¹ - 1)) + P.lam3 * P.s3 -
          (1 - P.lam2 + P.lam2 * xe)⁻¹) + (1 - P.lam3) * P.s3 = 0
      rw [hphi]
      dsimp only [xe, xEq]
      field_simp [P.hlam2_pos.ne', P.s2_pos.ne', hs2.ne', hlam2.ne']
      ring
    · let xe := P.xEq .geometric
      change P.lam3 * (1 + P.lam2 * (1 - xe)) +
        (1 - P.s3 + P.s2 * (xe⁻¹ - 1) - (1 + P.lam3) * (1 + P.lam2 * (1 - xe))) +
        P.s3 = 0
      dsimp only [xe, xEq]
      field_simp [P.hlam2_pos.ne', P.s2_pos.ne']
      ring

private lemma dual_discriminant_nonneg_ends (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℝ} (hx : x = 1 ∨ x = P.xEq law) : 0 ≤ P.swap23.discX law x := by
  have hsum := dual_coeff_sum_eq_zero hB1 law hx
  change 0 ≤ P.coeffBy law x ^ 2 - 4 * P.coeffAy law x * P.coeffCy law x
  rw [show P.coeffBy law x = -(P.coeffAy law x + P.coeffCy law x) by linarith [hsum]]
  nlinarith [sq_nonneg (P.coeffAy law x - P.coeffCy law x)]

theorem lemma1_dual_discriminant_positive_gap (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℝ} (h1 : 1 < x) (h2 : x < P.xEq law) : 0 < P.swap23.discX law x := by
  obtain ⟨ha, hc, hs, -⟩ := lemma1_dual_roots_on_Ioo hB1 law h1 h2
  have hprod : 0 < (-P.coeffBy law x - (P.coeffAy law x + P.coeffCy law x)) *
      (-P.coeffBy law x + (P.coeffAy law x + P.coeffCy law x)) := by
    exact mul_pos (by linarith) (by linarith)
  change 0 < P.coeffBy law x ^ 2 - 4 * P.coeffAy law x * P.coeffCy law x
  nlinarith [sq_nonneg (P.coeffAy law x - P.coeffCy law x)]

private lemma dual_coeffB_pos_some_small_x (hB1 : P.Branch1) (law : ArrivalLaw) :
    ∃ x ∈ Ioo (0 : ℝ) 1, 0 < P.coeffBy law x := by
  have ht : 0 < 1 - P.s3 - P.s2 := by linarith [P.s2_add_s3_lt_one]
  cases law
  · let c := (1 - P.lam3) * P.s2
    let g := 1 - P.lam2
    have hg : 0 < g := sub_pos.mpr (P.lam2_lt_one hB1)
    have hc : 0 < c := mul_pos (sub_pos.mpr (P.lam3_lt_one hB1)) P.s2_pos
    let x := min (1 / 2) (c * g / 2)
    have hx : 0 < x := lt_min (by norm_num) (div_pos (mul_pos hc hg) (by norm_num))
    have hxe : x ≤ c * g / 2 := min_le_right _ _
    have hx1 : x < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hbound : (g + P.lam2 * x)⁻¹ ≤ g⁻¹ := by
      apply inv_anti₀ hg
      linarith [mul_pos P.hlam2_pos hx]
    have hCX : 2 * g⁻¹ ≤ c * x⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hg hx]
      linarith
    refine ⟨x, ⟨hx, hx1⟩, ?_⟩
    change 0 < (1 - P.lam3) * (1 - P.s3 + P.s2 * (x⁻¹ - 1)) + P.lam3 * P.s3 -
      (g + P.lam2 * x)⁻¹
    have ht' := mul_pos (sub_pos.mpr (P.lam3_lt_one hB1)) ht
    have hrest := mul_pos P.hlam3_pos P.s3_pos
    have hginv := inv_pos.mpr hg
    dsimp only [c] at hCX
    linarith
  · let D := (1 + P.lam3) * (1 + P.lam2)
    have hD : 0 < D := mul_pos (by linarith [P.hlam3_pos]) (by linarith [P.hlam2_pos])
    let x := min (1 / 2) (P.s2 / (2 * D))
    have hx : 0 < x := lt_min (by norm_num) (div_pos P.s2_pos (by positivity))
    have hxe : x ≤ P.s2 / (2 * D) := min_le_right _ _
    have hx1 : x < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hdom : 2 * D ≤ P.s2 * x⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hx]
      simpa only [mul_comm x (2 * D)] using (le_div_iff₀ (show 0 < 2 * D by positivity)).mp hxe
    have hbound : (1 + P.lam3) * (1 + P.lam2 * (1 - x)) ≤ D := by
      dsimp only [D]
      apply mul_le_mul_of_nonneg_left _ (by linarith [P.hlam3_pos])
      linarith [mul_nonneg P.hlam2_pos.le hx.le]
    refine ⟨x, ⟨hx, hx1⟩, ?_⟩
    change 0 < 1 - P.s3 + P.s2 * (x⁻¹ - 1) - (1 + P.lam3) * (1 + P.lam2 * (1 - x))
    linarith

private lemma dual_discriminant_negative_before_one (hB1 : P.Branch1) (law : ArrivalLaw) :
    ∃ x ∈ Ioo (0 : ℝ) 1, P.swap23.discX law x < 0 := by
  obtain ⟨a, ha, hBa⟩ := dual_coeffB_pos_some_small_x hB1 law
  have hB1neg : P.coeffBy law 1 < 0 := by
    linarith [dual_coeff_sum_eq_zero hB1 law (Or.inl (rfl : (1 : ℝ) = 1)),
      dual_coeffA_pos hB1 law zero_lt_one (xEq_gt_one hB1 law).le,
      dual_coeffC_pos hB1 law 1]
  have hcont : ContinuousOn (P.coeffBy law) (Icc a 1) :=
    (coeffB_continuousOn_pos (P := P.swap23) (P.lam2_lt_one hB1) law).mono
      (fun _ hz => ha.1.trans_le hz.1)
  obtain ⟨z, hz, hBz⟩ := intermediate_value_Icc' ha.2.le hcont
    (show (0 : ℝ) ∈ Icc (P.coeffBy law 1) (P.coeffBy law a) from ⟨hB1neg.le, hBa.le⟩)
  have hz0 := ha.1.trans_le hz.1
  have hz1 : z < 1 := lt_of_le_of_ne hz.2 (by rintro rfl; linarith)
  refine ⟨z, ⟨hz0, hz1⟩, ?_⟩
  change P.coeffBy law z ^ 2 - 4 * P.coeffAy law z * P.coeffCy law z < 0
  rw [hBz]
  have hA := dual_coeffA_pos hB1 law hz0 (hz1.le.trans (xEq_gt_one hB1 _).le)
  nlinarith [mul_pos hA (dual_coeffC_pos hB1 law z)]

private lemma dual_discriminant_negative_after_xEq (hB1 : P.Branch1) (law : ArrivalLaw) :
    ∃ x > P.xEq law, P.swap23.discX law x < 0 := by
  have hpos := zero_lt_one.trans (xEq_gt_one hB1 law)
  have hBneg : P.coeffBy law (P.xEq law) < 0 := by
    linarith [dual_coeff_sum_eq_zero hB1 law (Or.inr rfl),
      dual_coeffA_pos hB1 law hpos le_rfl, dual_coeffC_pos hB1 law (P.xEq law)]
  refine exists_outer_negative_discriminant (P := P.swap23)
    (P.lam3_lt_one hB1) (P.lam2_lt_one hB1) law hpos hBneg ?_
  rintro rfl
  change P.s2 / P.lam2 < 1 + P.lam2⁻¹
  have hs2 : P.s2 < 1 := by linarith [P.s2_add_s3_lt_one, P.s3_pos]
  have h : P.s2 / P.lam2 < 1 / P.lam2 :=
    (div_lt_div_iff_of_pos_right P.hlam2_pos).mpr hs2
  rw [one_div] at h
  linarith

/-- The dual discriminant has two simple roots in `(0,1]`, and every other
complex root is real and at least the opposite-axis equilibrium point. -/
theorem lemma1_dual_simple_positive_roots (hB1 : P.Branch1) (law : ArrivalLaw) :
    let p := P.swap23.kernelDiscriminantPolynomial law
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r ≤ 1 ∧
      (p.map Complex.ofRealHom).roots.Nodup ∧
      (∀ z ∈ (p.map Complex.ofRealHom).roots,
        z.im = 0 ∧ 0 < z.re ∧ (z.re ≤ 1 ∨ P.xEq law ≤ z.re)) ∧
      (∀ x ∈ Ioc 0 (1 : ℝ), P.swap23.discX law x = 0 ↔ x = l ∨ x = r) := by
  classical
  let p := P.swap23.kernelDiscriminantPolynomial law
  let m := P.xEq law
  have hm : 1 < m := xEq_gt_one hB1 law
  have hm0 := zero_lt_one.trans hm
  have hlsw : P.swap23.lam3 < 1 := P.lam2_lt_one hB1
  have hp0 : 0 < p.eval 0 :=
    kernelDiscriminantPolynomial_eval_zero_pos (P.lam3_lt_one hB1) hlsw law
  have hp : p ≠ 0 := by
    intro h
    rw [h, eval_zero] at hp0
    exact (lt_irrefl _) hp0
  have hscale (x : ℝ) (hx : 0 < x) :
      ∃ c : ℝ, 0 < c ∧ p.eval x = c * P.swap23.discX law x :=
    kernelDiscriminantPolynomial_pos_scale hlsw law hx
  have hroot (x : ℝ) (hx : 0 < x) : p.eval x = 0 ↔ P.swap23.discX law x = 0 := by
    obtain ⟨c, hc, he⟩ := hscale x hx
    rw [he, mul_eq_zero, or_iff_right hc.ne']
  have hp_nonneg (x : ℝ) (hx : 0 < x) (h : 0 ≤ P.swap23.discX law x) : 0 ≤ p.eval x := by
    obtain ⟨c, hc, he⟩ := hscale x hx
    rw [he]
    exact mul_nonneg hc.le h
  have hp_neg (x : ℝ) (hx : 0 < x) (h : P.swap23.discX law x < 0) : p.eval x < 0 := by
    obtain ⟨c, hc, he⟩ := hscale x hx
    rw [he]
    exact mul_neg_of_pos_of_neg hc h
  have hp1 := hp_nonneg 1 zero_lt_one (dual_discriminant_nonneg_ends hB1 law (Or.inl rfl))
  have hpm := hp_nonneg m hm0 (dual_discriminant_nonneg_ends hB1 law (Or.inr rfl))
  obtain ⟨u, hu, hdu⟩ := dual_discriminant_negative_before_one hB1 law
  obtain ⟨v, hv, hdv⟩ := dual_discriminant_negative_after_xEq hB1 law
  have hpu := hp_neg u hu.1 hdu
  have hv0 := hm0.trans hv
  have hpv := hp_neg v hv0 hdv
  have hc : Continuous p.eval := p.continuous
  obtain ⟨l, hl, hlroot⟩ := intermediate_value_Icc' hu.1.le hc.continuousOn
    (show (0 : ℝ) ∈ Icc (p.eval u) (p.eval 0) from ⟨hpu.le, hp0.le⟩)
  obtain ⟨r, hr, hrroot⟩ := intermediate_value_Icc hu.2.le hc.continuousOn
    (show (0 : ℝ) ∈ Icc (p.eval u) (p.eval 1) from ⟨hpu.le, hp1⟩)
  obtain ⟨s, hs, hsroot⟩ := intermediate_value_Icc' hv.le hc.continuousOn
    (show (0 : ℝ) ∈ Icc (p.eval v) (p.eval m) from ⟨hpv.le, hpm⟩)
  have hl0 : 0 < l := lt_of_le_of_ne hl.1 (by rintro rfl; linarith)
  have hlu : l < u := lt_of_le_of_ne hl.2 (by rintro rfl; linarith)
  have hur : u < r := lt_of_le_of_ne hr.1 (by rintro rfl; linarith)
  have hsv : s < v := lt_of_le_of_ne hs.2 (by rintro rfl; linarith)
  have hlr := hlu.trans hur
  have hrs := hr.2.trans_lt (hm.trans_le hs.1)
  have hdeg : p.natDegree ≤ 4 := kernelDiscriminantPolynomial_degree_le law
  have hdata : ∃ T : Finset ℝ,
      (p.map Complex.ofRealHom).roots = (T.image ((↑) : ℝ → ℂ)).val ∧
      l ∈ T ∧ r ∈ T ∧ ∀ x ∈ T, x = l ∨ x = r ∨ m ≤ x := by
    by_cases h4 : p.coeff 4 = 0
    · let T : Finset ℝ := {l, r, s}
      have hdeg3 : p.natDegree ≤ 3 := by
        refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
        by_cases hn4 : n = 4
        · rwa [hn4]
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
      have hcard : T.card = 3 := by simp [T, hlr.ne, hrs.ne, (hlr.trans hrs).ne]
      refine ⟨T, roots_eq_image_of_card_le p hp T (by rwa [hcard]) ?_, by simp [T], by simp [T], ?_⟩
      · intro x hx
        simp [T] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · intro x hx
        simp [T] at hx
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hs.1)
    · have heq : p.natDegree = 4 := natDegree_eq_of_le_of_coeff_ne_zero hdeg h4
      have hpdeg : (0 : WithBot ℕ) < p.degree := by
        rw [degree_eq_natDegree hp, heq]
        decide
      have hlc : 0 ≤ p.leadingCoeff := by
        rw [← coeff_natDegree, heq]
        exact kernelDiscriminantPolynomial_coeff_four law
      have htop := p.tendsto_atTop_of_leadingCoeff_nonneg hpdeg hlc
      obtain ⟨e, he, hPe⟩ : ∃ e > v, 0 < p.eval e :=
        ((eventually_gt_atTop v).and (htop.eventually_gt_atTop 0)).exists
      obtain ⟨t, ht, htroot⟩ := intermediate_value_Icc he.le hc.continuousOn
        (show (0 : ℝ) ∈ Icc (p.eval v) (p.eval e) from ⟨hpv.le, hPe.le⟩)
      have hvt : v < t := lt_of_le_of_ne ht.1 (by rintro rfl; linarith)
      have hst := hsv.trans hvt
      let T : Finset ℝ := {l, r, s, t}
      have hcard : T.card = 4 := by
        simp [T, hlr.ne, hrs.ne, hst.ne, (hlr.trans hrs).ne,
          (hrs.trans hst).ne, (hlr.trans (hrs.trans hst)).ne]
      refine ⟨T, roots_eq_image_of_card_le p hp T (by rw [heq, hcard]) ?_, by simp [T],
        by simp [T], ?_⟩
      · intro x hx
        simp [T] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      · intro x hx
        simp [T] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hs.1)
        · exact Or.inr (Or.inr (hv.le.trans hvt.le))
  obtain ⟨T, hT, hlT, hrT, hclass⟩ := hdata
  refine ⟨l, r, hl0, hlr, hr.2, ?_, ?_, ?_⟩
  · rw [hT]
    exact (T.image ((↑) : ℝ → ℂ)).nodup
  · intro z hz
    rw [hT] at hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (show z ∈ T.image ((↑) : ℝ → ℂ) from hz)
    simp only [Complex.ofReal_re, Complex.ofReal_im, true_and]
    rcases hclass x hx with rfl | rfl | h
    · exact ⟨hl0, Or.inl (hlr.le.trans hr.2)⟩
    · exact ⟨hl0.trans hlr, Or.inl hr.2⟩
    · exact ⟨hm0.trans_le h, Or.inr h⟩
  · intro x hx
    have hmem : (x : ℂ) ∈ (p.map Complex.ofRealHom).roots ↔ p.eval x = 0 := by
      rw [Polynomial.mem_roots ((Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hp)]
      change (p.map Complex.ofRealHom).eval (Complex.ofRealHom x) = 0 ↔ _
      rw [eval_map_apply]
      simp
    rw [← hroot x hx.1, ← hmem, hT]
    change ((x : ℂ) ∈ T.image ((↑) : ℝ → ℂ)) ↔ _
    constructor
    · intro h
      obtain ⟨t, ht, he⟩ := Finset.mem_image.mp h
      rw [Complex.ofReal_injective he] at ht
      rcases hclass x ht with he | he | hmle
      · exact Or.inl he
      · exact Or.inr he
      · exact ((hx.2.trans_lt hm).not_ge hmle).elim
    · rintro (he | he)
      · rw [he]
        exact Finset.mem_image.mpr ⟨l, hlT, rfl⟩
      · rw [he]
        exact Finset.mem_image.mpr ⟨r, hrT, rfl⟩

end

open Lean Elab Command in
run_cmd do
  for n in [``lemma1_dual_discriminant_positive_gap, ``lemma1_dual_simple_positive_roots] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
