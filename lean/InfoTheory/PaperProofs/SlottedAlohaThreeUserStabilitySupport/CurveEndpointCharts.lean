import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveArcEmbedding
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! Real-analytic endpoint coordinates on the asymmetric kernel curve. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Complex Filter Polynomial Set Topology

variable {P : Params3}

private def discScale (P : Params3) (law : ArrivalLaw) (t : ℝ) : ℝ :=
  match law with
  | .bernoulli => t ^ 2 * (arrivalPGFReal .bernoulli P.lam3 t) ^ 2
  | .geometric => t ^ 2

private lemma discScale_pos (hB1 : P.Branch1) (law : ArrivalLaw) {t : ℝ} (ht : 0 < t) :
    0 < P.discScale law t := by
  cases law
  · have hp : 0 < 1 - P.lam3 + P.lam3 * t := by
      linarith [P.lam3_lt_one hB1, mul_pos P.hlam3_pos ht]
    exact mul_pos (sq_pos_of_pos ht) (sq_pos_of_pos hp)
  · exact sq_pos_of_pos ht

private lemma discriminant_eval_eq_scale (hB1 : P.Branch1) (law : ArrivalLaw)
    {t : ℝ} (ht : 0 < t) :
    (P.kernelDiscriminantPolynomial law).eval t = P.discScale law t * P.discX law t := by
  rw [kernelDiscriminantPolynomial_eval hB1 law ht]
  cases law <;> rfl

private lemma discriminant_derivative_ne_zero (hB1 : P.Branch1) (law : ArrivalLaw)
    {t : ℝ} (ht : 0 < t) (hDt : P.discX law t = 0) :
    (P.kernelDiscriminantPolynomial law).derivative.eval t ≠ 0 := by
  classical
  let p := P.kernelDiscriminantPolynomial law
  let q := p.map Complex.ofRealHom
  have hp0 := kernelDiscriminantPolynomial_eval_zero_pos (P.lam2_lt_one hB1) (P.lam3_lt_one hB1) law
  have hp : p ≠ 0 := by
    intro h
    change 0 < p.eval 0 at hp0
    simp [h] at hp0
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hp
  have hpz : p.IsRoot t := by
    change p.eval t = 0
    simp [p, discriminant_eval_eq_scale hB1 law ht, hDt]
  obtain ⟨_, _, _, _, _, hnodup, _, _⟩ := lemma1_discriminant_simple_positive_roots hB1 law
  have hm : q.rootMultiplicity (t : ℂ) ≤ 1 := by
    rw [← Polynomial.count_roots]
    exact (Multiset.nodup_iff_count_le_one.mp hnodup) _
  intro hz
  have ht' : (p.derivative).IsRoot t := hz
  have hmult : 1 < p.rootMultiplicity t := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).mpr ⟨hpz, ht'⟩
  have he : q.rootMultiplicity (t : ℂ) = p.rootMultiplicity t :=
    (Polynomial.eq_rootMultiplicity_map (p := p) (f := Complex.ofRealHom)
      Complex.ofReal_injective t).symm
  omega

private def curveHeightSquare (P : Params3) (law : ArrivalLaw) (t : ℝ) : ℝ :=
  -P.discX law t / (4 * (P.coeffA law t) ^ 2)

private def curveRealCoordinate (P : Params3) (law : ArrivalLaw) (t : ℝ) : ℝ :=
  -P.coeffB law t / (2 * P.coeffA law t)

private lemma coefficients_analyticAt (hB1 : P.Branch1) (law : ArrivalLaw)
    {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ (P.coeffA law) t ∧ AnalyticAt ℝ (P.coeffB law) t := by
  have ht0 : t ≠ 0 := ht.ne'
  have hphi : 1 - P.lam3 + P.lam3 * t ≠ 0 := by
    have hp : 0 < 1 - P.lam3 + P.lam3 * t := by
      linarith [P.lam3_lt_one hB1, mul_pos P.hlam3_pos ht]
    exact hp.ne'
  cases law
  · constructor
    · change AnalyticAt ℝ (fun y : ℝ => P.lam2 * (1 - P.s2 + P.s3 * (y⁻¹ - 1))) t
      fun_prop (disch := assumption)
    · change AnalyticAt ℝ (fun y : ℝ => (1 - P.lam2) * (1 - P.s2 + P.s3 * (y⁻¹ - 1)) +
        P.lam2 * P.s2 - (1 - P.lam3 + P.lam3 * y)⁻¹) t
      fun_prop (disch := assumption)
  · constructor
    · change AnalyticAt ℝ (fun y : ℝ => P.lam2 * (1 + P.lam3 * (1 - y))) t
      fun_prop
    · change AnalyticAt ℝ (fun y : ℝ => (1 - P.s2 + P.s3 * (y⁻¹ - 1)) -
        (1 + P.lam2) * (1 + P.lam3 * (1 - y))) t
      fun_prop (disch := assumption)

private lemma curveRealCoordinate_analyticAt (hB1 : P.Branch1) (law : ArrivalLaw)
    {t : ℝ} (ht : t ∈ Ioc 0 1) :
    AnalyticAt ℝ (P.curveRealCoordinate law) t := by
  obtain ⟨hA, hB⟩ := coefficients_analyticAt hB1 law ht.1
  have hden : (2 : ℝ) * P.coeffA law t ≠ 0 :=
    mul_ne_zero (by norm_num) (P.coeffA_pos_of_mem_Ioc law ht.1 ht.2).ne'
  exact hB.neg.div (analyticAt_const.mul hA) hden

private lemma curveHeightSquare_simple (hB1 : P.Branch1) (law : ArrivalLaw)
    {t : ℝ} (ht : t ∈ Ioc 0 1) (hDt : P.discX law t = 0) :
    AnalyticAt ℝ (P.curveHeightSquare law) t ∧
      deriv (P.curveHeightSquare law) t ≠ 0 := by
  let p := P.kernelDiscriminantPolynomial law
  let D : ℝ → ℝ := fun y => P.discScale law y * (4 * (P.coeffA law y) ^ 2)
  have hp : AnalyticAt ℝ p.eval t := AnalyticOnNhd.eval_polynomial p t (mem_univ _)
  have hpz : p.eval t = 0 := by simp [p, discriminant_eval_eq_scale hB1 law ht.1, hDt]
  have hpp : p.derivative.eval t ≠ 0 := discriminant_derivative_ne_zero hB1 law ht.1 hDt
  have hS : AnalyticAt ℝ (P.discScale law) t := by
    cases law
    · change AnalyticAt ℝ (fun y : ℝ => y ^ 2 * (1 - P.lam3 + P.lam3 * y) ^ 2) t
      fun_prop
    · change AnalyticAt ℝ (fun y : ℝ => y ^ 2) t
      fun_prop
  have hA := (coefficients_analyticAt hB1 law ht.1).1
  have hD : AnalyticAt ℝ D t := hS.mul (analyticAt_const.mul (hA.pow 2))
  have hDN : D t ≠ 0 :=
    mul_ne_zero (discScale_pos hB1 law ht.1).ne'
      (mul_ne_zero (by norm_num) (pow_ne_zero _ (P.coeffA_pos_of_mem_Ioc law ht.1 ht.2).ne'))
  have hEq : (fun y => -p.eval y / D y) =ᶠ[𝓝 t] P.curveHeightSquare law := by
    filter_upwards [Ioi_mem_nhds ht.1] with y hy
    change -(p.eval y) / (P.discScale law y * (4 * (P.coeffA law y) ^ 2)) =
      -P.discX law y / (4 * (P.coeffA law y) ^ 2)
    rw [show p.eval y = _ from discriminant_eval_eq_scale hB1 law hy, neg_mul_eq_mul_neg]
    exact mul_div_mul_left _ _ (discScale_pos hB1 law hy).ne'
  refine ⟨(hp.neg.div hD hDN).congr hEq, ?_⟩
  rw [← hEq.deriv_eq]
  have hDer := ((p.hasDerivAt t).neg.div hD.differentiableAt.hasDerivAt hDN).deriv
  change deriv (fun y => -p.eval y / D y) t =
    (-p.derivative.eval t * D t - (-p.eval t) * deriv D t) / (D t) ^ 2 at hDer
  rw [hDer, hpz, neg_zero, zero_mul, sub_zero]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hpp) hDN) (pow_ne_zero _ hDN)

private lemma xPlusCurve_im_sq_eq_height (law : ArrivalLaw) {y : ℝ}
    (hy : y ∈ Ioc 0 1) (hDy : P.discX law y ≤ 0) :
    (P.xPlusCurve law y).im ^ 2 = P.curveHeightSquare law y := by
  change (Real.sqrt (-P.discX law y) / (2 * P.coeffA law y)) ^ 2 =
    -P.discX law y / (4 * (P.coeffA law y) ^ 2)
  rw [div_pow, Real.sq_sqrt (neg_nonneg.mpr hDy), mul_pow]
  norm_num

/-- The two reflected arcs are locally a single real-analytic graph
over their imaginary coordinate at either simple endpoint. -/
theorem lemma1_endpoint_real_analytic_graph (hB1 : P.Branch1) (law : ArrivalLaw)
    {l r t : ℝ} (hl : 0 < l) (hlr : l < r) (hr : r < P.yMax law)
    (hDl : P.discX law l = 0) (hDr : P.discX law r = 0) (ht : t = l ∨ t = r)
    (hneg : ∀ y ∈ Ioo 0 (P.yMax law), P.discX law y < 0 ↔ y ∈ Ioo l r) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = (P.xPlusCurve law t).re ∧
      (∀ᶠ y in 𝓝 t, y ∈ Icc l r → (P.xPlusCurve law y).re = g (P.xPlusCurve law y).im ∧
        (P.xPlusCurve law y).re = g (-(P.xPlusCurve law y).im)) ∧
      (∀ᶠ w in 𝓝 (0 : ℝ), ∃ y ∈ Icc l r,
        (P.xPlusCurve law y).re = g w ∧ (P.xPlusCurve law y).im = |w|) := by
  let F := P.curveHeightSquare law
  let U := P.curveRealCoordinate law
  have htI : t ∈ Icc l r := by
    rcases ht with h | h
    · rw [h]
      exact ⟨le_rfl, hlr.le⟩
    · rw [h]
      exact ⟨hlr.le, le_rfl⟩
  have hDt : P.discX law t = 0 := ht.elim (fun e => e.symm ▸ hDl) (fun e => e.symm ▸ hDr)
  have hm := yMax_le_one (P := P) law
  have hty : t ∈ Ioc (0 : ℝ) 1 := ⟨hl.trans_le htI.1, htI.2.trans (hr.le.trans hm)⟩
  obtain ⟨hF, hF'⟩ := curveHeightSquare_simple hB1 law hty hDt
  have h0 : F t = 0 := by simp [F, curveHeightSquare, hDt]
  let V := hF.hasStrictDerivAt.localInverse F (deriv F t) t hF'
  have hV : AnalyticAt ℝ V 0 := h0 ▸ hF.analyticAt_localInverse hF'
  have hvl : ∀ᶠ y in 𝓝 t, V (F y) = y :=
    HasStrictDerivAt.eventually_left_inverse hF.hasStrictDerivAt hF'
  have hvr : ∀ᶠ w in 𝓝 (0 : ℝ), F (V w) = w := h0 ▸
    HasStrictDerivAt.eventually_right_inverse hF.hasStrictDerivAt hF'
  have hV0 : V 0 = t := by simpa only [h0] using hvl.self_of_nhds
  let g : ℝ → ℝ := fun w => U (V (w ^ 2))
  have hs : AnalyticAt ℝ (fun w : ℝ => w ^ 2) 0 := analyticAt_id.pow 2
  have hVs : AnalyticAt ℝ (fun w : ℝ => V (w ^ 2)) 0 :=
    hV.comp_of_eq (f := fun w : ℝ => w ^ 2) hs (by norm_num)
  have hU := curveRealCoordinate_analyticAt hB1 law hty
  have hbody : AnalyticAt ℝ g 0 :=
    hU.comp_of_eq (f := fun w : ℝ => V (w ^ 2)) hVs (by simpa using hV0)
  have hg0 : g 0 = (P.xPlusCurve law t).re := by
    change U (V ((0 : ℝ) ^ 2)) = U t
    rw [zero_pow (by decide : 2 ≠ 0), hV0]
  refine ⟨g, hbody, hg0, ?_, ?_⟩
  · filter_upwards [hvl] with y hy hyI
    have hy01 : y ∈ Ioc 0 (1 : ℝ) := ⟨hl.trans_le hyI.1, hyI.2.trans (hr.le.trans hm)⟩
    have hD : P.discX law y ≤ 0 := by
      rcases eq_or_lt_of_le hyI.1 with h | h
      · simp [← h, hDl]
      rcases eq_or_lt_of_le hyI.2 with h' | h'
      · simp [h', hDr]
      exact ((hneg y ⟨hy01.1, h'.trans hr⟩).mpr ⟨h, h'⟩).le
    have hsY := xPlusCurve_im_sq_eq_height law hy01 hD
    constructor
    · change U y = U (V ((P.xPlusCurve law y).im ^ 2))
      rw [hsY]
      exact congrArg U hy.symm
    · change U y = U (V ((-(P.xPlusCurve law y).im) ^ 2))
      rw [neg_sq, hsY]
      exact congrArg U hy.symm
  · have hVnear : ∀ᶠ w in 𝓝 (0 : ℝ), V w ∈ Ioo 0 (P.yMax law) :=
      hV.continuousAt.eventually_mem (IsOpen.mem_nhds isOpen_Ioo
        (show V 0 ∈ Ioo 0 (P.yMax law) by rw [hV0]; exact ⟨hty.1, htI.2.trans_lt hr⟩))
    have hS0 : Tendsto (fun w : ℝ => w ^ 2) (𝓝 0) (𝓝 0) := by
      have h : Tendsto (fun w : ℝ => w ^ 2) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2)) := hs.continuousAt
      simpa using h
    filter_upwards [hS0.eventually hVnear, hS0.eventually hvr] with w hw hwS
    by_cases hz : w = 0
    · subst w
      exact ⟨t, htI, hg0.symm, by simp [xPlusCurve, hDt]⟩
    let y := V (w ^ 2)
    have hy01 : y ∈ Ioc 0 (1 : ℝ) := ⟨hw.1, hw.2.le.trans hm⟩
    have hp : 0 < F y := by
      change 0 < F (V (w ^ 2))
      rw [hwS]
      exact sq_pos_of_ne_zero hz
    have hDy : P.discX law y < 0 := by
      change 0 < -P.discX law y / (4 * (P.coeffA law y) ^ 2) at hp
      have hden : 0 < 4 * (P.coeffA law y) ^ 2 :=
        mul_pos (by norm_num) (sq_pos_of_pos (P.coeffA_pos_of_mem_Ioc law hy01.1 hy01.2))
      linarith [(div_pos_iff_of_pos_right hden).mp hp]
    have hy := (hneg y hw).mp hDy
    have him : 0 ≤ (P.xPlusCurve law y).im :=
      div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num)
        (P.coeffA_pos_of_mem_Ioc law hy01.1 hy01.2).le)
    have hsY := (xPlusCurve_im_sq_eq_height law hy01 hDy.le).trans hwS
    refine ⟨y, ⟨hy.1.le, hy.2.le⟩, rfl, ?_⟩
    apply le_antisymm
    · exact (sq_le_sq₀ him (abs_nonneg w)).mp (by rw [sq_abs, hsY])
    · exact (sq_le_sq₀ (abs_nonneg w) him).mp (by rwa [sq_abs, hsY])

private theorem analyticAt_sqrt_of_pos {q : ℝ} (hq : 0 < q) :
    AnalyticAt ℝ Real.sqrt q := by
  let t := Real.sqrt q
  let F : ℝ → ℝ := fun x => x ^ 2
  have ht : 0 < t := Real.sqrt_pos.mpr hq
  have hFq : F t = q := Real.sq_sqrt hq.le
  have hF : AnalyticAt ℝ F t := analyticAt_id.pow 2
  have hF' : deriv F t ≠ 0 := by
    change deriv (fun x : ℝ => x ^ 2) t ≠ 0
    rw [(hasDerivAt_pow 2 t).deriv]
    simpa using ht.ne'
  let V := hF.hasStrictDerivAt.localInverse F (deriv F t) t hF'
  have hV : AnalyticAt ℝ V q := hFq ▸ hF.analyticAt_localInverse hF'
  have hVl : ∀ᶠ y in 𝓝 t, V (F y) = y :=
    HasStrictDerivAt.eventually_left_inverse hF.hasStrictDerivAt hF'
  have hVq : V q = t := by simpa only [hFq] using hVl.self_of_nhds
  have hVr : ∀ᶠ y in 𝓝 q, F (V y) = y := hFq ▸
    HasStrictDerivAt.eventually_right_inverse hF.hasStrictDerivAt hF'
  have hVp : 0 < V q := hVq ▸ ht
  refine hV.congr ?_
  filter_upwards [hVr, Ioi_mem_nhds hq, continuousAt_const.eventually_lt hV.continuousAt hVp]
    with y hy hpos hposV
  change (V y) ^ 2 = y at hy
  have hsq := Real.sq_sqrt (show 0 ≤ y from hpos.le)
  have hne : V y + Real.sqrt y ≠ 0 :=
    (add_pos_of_pos_of_nonneg hposV (Real.sqrt_nonneg _)).ne'
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_right hne
  linear_combination hy - hsq

private theorem coeffA_deriv_neg (law : ArrivalLaw) {t : ℝ} (ht : 0 < t) :
    deriv (P.coeffA law) t < 0 := by
  cases law
  · have hd := ((((hasDerivAt_inv ht.ne').sub_const (1 : ℝ)).const_mul P.s3).const_add
      (1 - P.s2)).const_mul P.lam2
    have he : deriv (P.coeffA .bernoulli) t =
        P.lam2 * (P.s3 * (-(t ^ 2)⁻¹)) := hd.deriv
    rw [he]
    exact mul_neg_of_pos_of_neg P.hlam2_pos
      (mul_neg_of_pos_of_neg P.s3_pos (neg_neg_of_pos (inv_pos.mpr (sq_pos_of_pos ht))))
  · have hd := ((((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul P.lam3).const_add
      (1 : ℝ)).const_mul P.lam2
    have he : deriv (P.coeffA .geometric) t = P.lam2 * (P.lam3 * (-1)) := hd.deriv
    rw [he]
    exact mul_neg_of_pos_of_neg P.hlam2_pos (mul_neg_of_pos_of_neg P.hlam3_pos (by norm_num))

/-- The open upper arc is real analytic and regular. Its two real
coordinates are analytic and the squared modulus has positive derivative. -/
theorem lemma1_upper_arc_real_analytic_regular (hB1 : P.Branch1) (law : ArrivalLaw)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (hDt : P.discX law t < 0) :
    AnalyticAt ℝ (fun y => (P.xPlusCurve law y).re) t ∧
    AnalyticAt ℝ (fun y => (P.xPlusCurve law y).im) t ∧
    0 < deriv (fun y => Complex.normSq (P.xPlusCurve law y)) t := by
  obtain ⟨hA, hB⟩ := coefficients_analyticAt hB1 law ht.1
  have hC : HasDerivAt (P.coeffC law) 0 t := by
    cases law
    · exact hasDerivAt_const t _
    · exact hasDerivAt_const t _
  have hCa : AnalyticAt ℝ (P.coeffC law) t := by cases law <;> exact analyticAt_const
  have hD : AnalyticAt ℝ (P.discX law) t :=
    (hB.pow 2).sub ((analyticAt_const.mul hA).mul hCa)
  have hAn := P.coeffA_pos_of_mem_Ioc law ht.1 ht.2.le
  have hS := (analyticAt_sqrt_of_pos (neg_pos.mpr hDt)).comp (f := fun y => -P.discX law y) hD.neg
  have hRe : AnalyticAt ℝ (fun y => (P.xPlusCurve law y).re) t :=
    curveRealCoordinate_analyticAt hB1 law ⟨ht.1, ht.2.le⟩
  have hIm : AnalyticAt ℝ (fun y => (P.xPlusCurve law y).im) t :=
    hS.div (analyticAt_const.mul hA) (mul_ne_zero (by norm_num) hAn.ne')
  refine ⟨hRe, hIm, ?_⟩
  have hev : (fun y => Complex.normSq (P.xPlusCurve law y)) =ᶠ[𝓝 t]
      (fun y => P.coeffC law y / P.coeffA law y) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht,
      hD.continuousAt.eventually_lt continuousAt_const hDt] with y hy hyD
    exact xPlusCurve_normSq law (P.coeffA_pos_of_mem_Ioc law hy.1 hy.2.le) hyD.le
  rw [hev.deriv_eq]
  have hDer := (hC.div hA.differentiableAt.hasDerivAt hAn.ne').deriv
  change deriv (fun y => P.coeffC law y / P.coeffA law y) t =
    (0 * P.coeffA law t - P.coeffC law t * deriv (P.coeffA law) t) / (P.coeffA law t) ^ 2 at hDer
  rw [hDer, zero_mul, zero_sub]
  exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (coeffC_pos hB1 law t) (coeffA_deriv_neg law ht.1)))
    (sq_pos_of_pos hAn)

open Lean Elab Command in
run_cmd do
  for n in [``lemma1_endpoint_real_analytic_graph, ``lemma1_upper_arc_real_analytic_regular] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
