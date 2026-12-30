import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianAnalytic
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianSecondDerivative
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianSignSlope

/-! Second-derivative conditions at maxima of the two-row Gaussian dual. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter Real Set
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau (normalPdf hasDerivAt_normalPdf)
open scoped Topology

private theorem second_deriv_nonpos_of_localMax {f : ℝ → ℝ} {x d : ℝ}
    (hmax : IsLocalMax f x)
    (hnear : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hderiv : HasDerivAt (deriv f) d x) : d ≤ 0 := by
  by_contra! hpos
  have hright := (hasDerivAt_iff_tendsto_slope_left_right.mp hderiv).2
  have hside := hright.eventually_const_lt hpos
  rw [eventually_nhdsWithin_iff] at hside
  have hm : ∀ᶠ y in 𝓝 x, f y ≤ f x := hmax
  have hh := (hm.and hnear).and hside
  obtain ⟨ε, hε, hloc⟩ := Metric.eventually_nhds_iff.mp hh
  let b := x + ε / 2
  have hb : x < b := by dsimp [b]; linarith only [hε]
  have hclose (y : ℝ) (hy : y ∈ Icc x b) : dist y x < ε := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
    have hu := hy.2
    dsimp [b] at hu
    linarith only [hu, hε]
  have hbclose := hloc (y := b) (hclose b ⟨hb.le, le_rfl⟩)
  have hcont : ContinuousOn f (Icc x b) := fun y hy =>
    ((hloc (y := y) (hclose y hy)).1.2.continuousAt).continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Ioo x b) := fun y hy =>
    (hloc (y := y) (hclose y (Ioo_subset_Icc_self hy))).1.2.differentiableWithinAt
  obtain ⟨z, hz, hslope⟩ := exists_deriv_eq_slope f hb hcont hdiff
  have hzpos := (hloc (y := z) (hclose z (Ioo_subset_Icc_self hz))).2 hz.1
  rw [slope_def_field, hmax.deriv_eq_zero, sub_zero] at hzpos
  have hz' := (div_pos_iff_of_pos_right (sub_pos.mpr hz.1)).mp hzpos
  exact hz'.not_ge (hslope.trans_le (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hbclose.1.1) (sub_nonneg.mpr hb.le)))

/-- The payoff in the two received coordinates. The quadratic coefficients
already include the positive power price. -/
noncomputable def marginPayoff (a c b k u v : ℝ) : ℝ :=
  gaussianDivergence u + gaussianDivergence v -
    b * gaussianSignMean u * gaussianSignMean v - a * u ^ 2 - c * v ^ 2 + k * u * v

/-- First derivative of the payoff with respect to the first margin. -/
noncomputable def marginPayoff_u (a b k u v : ℝ) : ℝ :=
  deriv gaussianDivergence u - b * (2 * normalPdf u) * gaussianSignMean v - 2 * a * u + k * v

private theorem marginPayoff_hasDerivAt_u (a c b k u v : ℝ) :
    HasDerivAt (fun x => marginPayoff a c b k x v) (marginPayoff_u a b k u v) u := by
  have hf := (analyticAt_gaussianDivergence u).differentiableAt.hasDerivAt
  have hm := ((gaussianSignMean_hasDerivAt u).const_mul b).mul_const (gaussianSignMean v)
  have hp := (hasDerivAt_pow 2 u).const_mul a
  have hl := ((hasDerivAt_id u).const_mul k).mul_const v
  have h := ((((hf.add_const (gaussianDivergence v)).sub hm).sub hp).sub_const (c * v ^ 2)).add hl
  convert h using 1
  · funext t
    simp only [marginPayoff, Pi.add_apply, Pi.sub_apply, id_eq]
  · norm_num [marginPayoff_u]
    <;> ring

theorem marginPayoff_u_zero_of_max {a c b k u v : ℝ}
    (hmax : ∀ x y, marginPayoff a c b k x y ≤ marginPayoff a c b k u v) :
    marginPayoff_u a b k u v = 0 := by
  have hm : IsLocalMax (fun x => marginPayoff a c b k x v) u :=
    Eventually.of_forall fun x => hmax x v
  exact hm.hasDerivAt_eq_zero (marginPayoff_hasDerivAt_u a c b k u v)

private theorem gaussianDivergence_even_at (v : ℝ) : gaussianDivergence (-v) = gaussianDivergence v := by
  simp [gaussianDivergence, gaussianPlus_neg, binEntropy_one_sub]

/-- A nonzero product of margins at a maximum has the strict sign
dictated by the mixed quadratic term and the product of Gaussian secants. -/
theorem marginPayoff_sign_at_max {a c b k u v : ℝ}
    (hk : 0 < k) (hu : u ≠ 0) (hv : v ≠ 0)
    (hmax : ∀ x y, marginPayoff a c b k x y ≤ marginPayoff a c b k u v) :
    0 < k * u * v - b * gaussianSignMean u * gaussianSignMean v := by
  let m := gaussianSignMean
  have heven : marginPayoff a c b k u v - marginPayoff a c b k u (-v) =
      2 * (k * u * v - b * m u * m v) := by
    simp only [marginPayoff, gaussianDivergence_even_at, gaussianSignMean_odd, neg_sq, m]
    ring
  have hnon : 0 ≤ k * u * v - b * m u * m v := by
    linarith only [heven, hmax u (-v)]
  refine lt_of_le_of_ne hnon ?_
  intro he
  have hflip : marginPayoff a c b k u v = marginPayoff a c b k u (-v) := by
    linarith only [heven, he]
  have h₁ := marginPayoff_u_zero_of_max hmax
  have h₂ := marginPayoff_u_zero_of_max (fun x y => (hmax x y).trans hflip.le)
  unfold marginPayoff_u at h₁ h₂
  rw [gaussianSignMean_odd] at h₂
  have hd : k * v = b * (2 * normalPdf u) * m v := by nlinarith only [h₁, h₂]
  have hbm : b * m v ≠ 0 := by
    intro hz
    have hfalse : k * v = 0 := by nlinarith only [hd, congrArg (fun x : ℝ => x * (2 * normalPdf u)) hz]
    exact (mul_ne_zero hk.ne' hv) hfalse
  have hsec : 2 * normalPdf u = m u / u := by
    apply (eq_div_iff hu).mpr
    apply mul_left_cancel₀ hbm
    nlinarith only [he, congrArg (fun x : ℝ => u * x) hd]
  exact (gaussianSignMean_ratio_gt_density hu).ne hsec

/-- Second derivative of the payoff with respect to the first margin. -/
noncomputable def marginCurvatureUU (a b u v : ℝ) : ℝ :=
  deriv (deriv gaussianDivergence) u + b * u * gaussianSignDensity u * gaussianSignMean v - 2 * a

/-- Second derivative of the payoff with respect to the second margin. -/
noncomputable def marginCurvatureVV (c b u v : ℝ) : ℝ :=
  marginCurvatureUU c b v u

/-- Mixed second derivative of the payoff in the two margins. -/
noncomputable def marginCurvatureUV (b k u v : ℝ) : ℝ :=
  k - b * gaussianSignDensity u * gaussianSignDensity v

private theorem marginPayoff_hasDerivAt_line (a c b k u v p q s : ℝ) :
    HasDerivAt (fun t => marginPayoff a c b k (u + p * t) (v + q * t))
      (marginPayoff_u a b k (u + p * s) (v + q * s) * p +
        marginPayoff_u c b k (v + q * s) (u + p * s) * q) s := by
  let x := u + p * s
  let y := v + q * s
  have hx := ((hasDerivAt_id s).const_mul p).const_add u
  have hy := ((hasDerivAt_id s).const_mul q).const_add v
  have hf₁ := (gaussianDivergence_hasDerivAt_sign x).comp s hx
  have hf₂ := (gaussianDivergence_hasDerivAt_sign y).comp s hy
  have hm₁ := (gaussianSignMean_hasDerivAt x).comp s hx
  have hm₂ := (gaussianSignMean_hasDerivAt y).comp s hy
  have h := ((((hf₁.add hf₂).sub ((hm₁.mul hm₂).const_mul b)).sub
    ((hx.pow 2).const_mul a)).sub ((hy.pow 2).const_mul c)).add ((hx.mul hy).const_mul k)
  convert h using 1
  · funext t
    simp only [marginPayoff, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
      Function.comp_apply, id_eq]
    ring
  · simp only [marginPayoff_u, Function.comp_apply, id_eq, x, y,
      (gaussianDivergence_hasDerivAt_sign _).deriv, gaussianSignDensity]
    ring

private theorem marginPayoff_u_hasDerivAt_line (a b k u v p q s : ℝ) :
    HasDerivAt (fun t => marginPayoff_u a b k (u + p * t) (v + q * t))
      (marginCurvatureUU a b (u + p * s) (v + q * s) * p +
        marginCurvatureUV b k (u + p * s) (v + q * s) * q) s := by
  let x := u + p * s
  let y := v + q * s
  have hx := ((hasDerivAt_id s).const_mul p).const_add u
  have hy := ((hasDerivAt_id s).const_mul q).const_add v
  have hf := (gaussianDivergence_deriv_hasDerivAt x).comp s hx
  have he := (gaussianSignDensity_hasDerivAt x).comp s hx
  have hm := (gaussianSignMean_hasDerivAt y).comp s hy
  have h := ((hf.sub ((he.mul hm).const_mul b)).sub (hx.const_mul (2 * a))).add (hy.const_mul k)
  convert h using 1
  · funext t
    simp only [marginPayoff_u, gaussianSignDensity, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      Function.comp_apply, id_eq]
    ring
  · simp only [marginCurvatureUU, marginCurvatureUV, Function.comp_apply, id_eq, x, y,
      (gaussianDivergence_deriv_hasDerivAt _).deriv, gaussianSignDensity]
    ring

theorem marginPayoff_hasDerivAt_deriv_line (a c b k u v p q s : ℝ) :
    let x := u + p * s
    let y := v + q * s
    HasDerivAt (deriv (fun t => marginPayoff a c b k (u + p * t) (v + q * t)))
      (marginCurvatureUU a b x y * p ^ 2 + 2 * marginCurvatureUV b k x y * p * q +
        marginCurvatureVV c b x y * q ^ 2) s := by
  let F := fun t : ℝ => marginPayoff a c b k (u + p * t) (v + q * t)
  have hd : deriv F = fun s => marginPayoff_u a b k (u + p * s) (v + q * s) * p +
      marginPayoff_u c b k (v + q * s) (u + p * s) * q :=
    funext fun s => (marginPayoff_hasDerivAt_line a c b k u v p q s).deriv
  change HasDerivAt (deriv F) _ s
  rw [hd]
  have h₁ := (marginPayoff_u_hasDerivAt_line a b k u v p q s).mul_const p
  have h₂ := (marginPayoff_u_hasDerivAt_line c b k v u q p s).mul_const q
  convert h₁.add h₂ using 1
  simp only [marginCurvatureVV, marginCurvatureUV]
  ring

theorem marginPayoff_curvature_nonpos_of_max {a c b k u v : ℝ}
    (hmax : ∀ x y, marginPayoff a c b k x y ≤ marginPayoff a c b k u v) (p q : ℝ) :
    marginCurvatureUU a b u v * p ^ 2 + 2 * marginCurvatureUV b k u v * p * q +
      marginCurvatureVV c b u v * q ^ 2 ≤ 0 := by
  let F := fun t : ℝ => marginPayoff a c b k (u + p * t) (v + q * t)
  have hm : IsLocalMax F 0 := Eventually.of_forall fun t => by simpa [F] using hmax (u + p * t) (v + q * t)
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ F s :=
    Eventually.of_forall fun s => (marginPayoff_hasDerivAt_line a c b k u v p q s).differentiableAt
  apply second_deriv_nonpos_of_localMax hm hnear
  simpa only [mul_zero, add_zero] using marginPayoff_hasDerivAt_deriv_line a c b k u v p q 0

theorem marginPayoff_swap (a c b k u v : ℝ) :
    marginPayoff c a b k v u = marginPayoff a c b k u v := by
  unfold marginPayoff
  ring

private theorem div_curvature_lt_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    deriv (deriv gaussianDivergence) t < deriv gaussianDivergence t / t := by
  rcases lt_or_gt_of_ne ht with ht | ht
  · have hp := gaussianDivergence_secondDeriv_lt (neg_pos.mpr ht)
    have he : gaussianSignDensity (-t) = gaussianSignDensity t := by
      rw [gaussianSignDensity_eq_exp (-t), neg_sq, ← gaussianSignDensity_eq_exp t]
    have ho : deriv gaussianDivergence (-t) = -deriv gaussianDivergence t := by
      rw [(gaussianDivergence_hasDerivAt_sign _).deriv, (gaussianDivergence_hasDerivAt_sign _).deriv,
        he, gaussianSignMean_odd]
      unfold logOdds
      rw [← sub_eq_add_neg, sub_neg_eq_add]
      ring
    rw [(gaussianDivergence_deriv_hasDerivAt (-t)).deriv, he, gaussianSignMean_odd, neg_sq,
      ho, neg_div_neg_eq, neg_mul_neg, ← (gaussianDivergence_deriv_hasDerivAt t).deriv] at hp
    exact hp
  · exact gaussianDivergence_secondDeriv_lt ht

private theorem signDensity_pos (t : ℝ) : 0 < gaussianSignDensity t :=
  mul_pos (by norm_num) (InfoTheory.PaperProofs.OpticalIntensityPeakPlateau.normalPdf_pos t)

private theorem marginCurvature_neg_of_mixed_ne_zero {a c b k u v : ℝ}
    (hmax : ∀ x y, marginPayoff a c b k x y ≤ marginPayoff a c b k u v)
    (hmix : marginCurvatureUV b k u v ≠ 0) : marginCurvatureUU a b u v < 0 := by
  let U := marginCurvatureUU a b u v
  let V := marginCurvatureVV c b u v
  let W := marginCurvatureUV b k u v
  have hquad := marginPayoff_curvature_nonpos_of_max hmax
  by_contra! hU
  have hU₀ : U = 0 := le_antisymm (by simpa [U] using hquad 1 0) hU
  let p := (|V| + 1) / (2 * W)
  have hp : 2 * W * p = |V| + 1 := mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hmix)
  have hc : U * p ^ 2 + 2 * W * p * 1 + V * 1 ^ 2 ≤ 0 := hquad p 1
  simp only [hU₀, zero_mul, zero_add, mul_one, one_pow, hp] at hc
  linarith only [hc, neg_abs_le V]

private theorem margins_nonzero_of_mixed_zero {a c b k u v : ℝ} (hk : 0 < k)
    (hmax : ∀ x y, marginPayoff a c b k x y ≤ marginPayoff a c b k u v)
    (hne : u ≠ 0 ∨ v ≠ 0) (hmix : marginCurvatureUV b k u v = 0) : u ≠ 0 ∧ v ≠ 0 := by
  have haxis {A C x y : ℝ} (hmax : ∀ s t, marginPayoff A C b k s t ≤ marginPayoff A C b k x y)
      (hxy : x ≠ 0 ∨ y ≠ 0) (hmix : marginCurvatureUV b k x y = 0) : x ≠ 0 := by
    intro hx
    subst x
    have hy : y ≠ 0 := hxy.resolve_left (by simp)
    have hstat := marginPayoff_u_zero_of_max hmax
    have hf₀ : deriv gaussianDivergence 0 = 0 := by
      rw [(gaussianDivergence_hasDerivAt_sign 0).deriv]
      simp [logOdds]
    change deriv gaussianDivergence 0 - b * gaussianSignDensity 0 * gaussianSignMean y -
      2 * A * 0 + k * y = 0 at hstat
    simp only [hf₀, mul_zero, sub_zero, zero_sub] at hstat
    have hk' := sub_eq_zero.mp hmix
    have hb : b ≠ 0 := by
      intro h
      simp only [h, zero_mul] at hk'
      exact hk.ne' hk'
    have he : gaussianSignDensity y * y = gaussianSignMean y := by
      apply mul_left_cancel₀ (mul_ne_zero hb (signDensity_pos 0).ne')
      nlinarith only [hstat, congrArg (fun s : ℝ => s * y) hk']
    exact (gaussianSignMean_ratio_gt_density hy).ne ((eq_div_iff hy).mpr he)
  refine ⟨haxis hmax hne hmix, haxis (A := c) (C := a) ?_ hne.symm ?_⟩
  · intro x y
    rw [marginPayoff_swap a c b k y x, marginPayoff_swap a c b k u v]
    exact hmax y x
  · simpa only [marginCurvatureUV, mul_right_comm b] using hmix

/-- Away from the origin, every global maximizer has a negative
second derivative in the first received coordinate. -/
theorem marginPayoff_curvatureUU_neg_at_nonzero_max {a c b k u v : ℝ} (hb : 0 ≤ b) (hk : 0 < k)
    (hmax : ∀ x y, marginPayoff a c b k x y ≤ marginPayoff a c b k u v) (hne : u ≠ 0 ∨ v ≠ 0) :
    marginCurvatureUU a b u v < 0 := by
  by_cases hmix : marginCurvatureUV b k u v = 0
  · obtain ⟨hu, hv⟩ := margins_nonzero_of_mixed_zero hk hmax hne hmix
    let e := gaussianSignDensity
    let m := gaussianSignMean
    let su := m u / u
    let sv := m v / v
    have hU : e u < su := gaussianSignMean_ratio_gt_density hu
    have hV : e v < sv := gaussianSignMean_ratio_gt_density hv
    have hsu : 0 < su := (signDensity_pos u).trans hU
    have hsv : 0 < sv := (signDensity_pos v).trans hV
    have hk' : k = b * e u * e v := sub_eq_zero.mp hmix
    have hb' : 0 < b := lt_of_le_of_ne hb (by intro h; simp only [← h, zero_mul] at hk'; exact hk.ne' hk')
    have hmu : m u = su * u := (div_mul_cancel₀ _ hu).symm
    have hmv : m v = sv * v := (div_mul_cancel₀ _ hv).symm
    have hcoeff : k - b * su * sv < 0 := by
      have hh := (mul_lt_mul_of_pos_right hU (signDensity_pos v)).trans
        (mul_lt_mul_of_pos_left hV hsu)
      have hbmul := mul_lt_mul_of_pos_left hh hb'
      nlinarith only [hk', hbmul]
    have hflip := marginPayoff_sign_at_max hk hu hv hmax
    have hf : 0 < (u * v) * (k - b * su * sv) := by
      change 0 < k * u * v - b * m u * m v at hflip
      rw [hmu, hmv] at hflip
      nlinarith only [hflip]
    have huv : u * v < 0 := by
      by_contra! h
      exact hf.not_ge (mul_nonpos_of_nonneg_of_nonpos h hcoeff.le)
    have hratio_eq : (v / u) * u ^ 2 = u * v := by field_simp [hu] <;> ring
    have hratio : v / u < 0 := by
      by_contra! h
      exact huv.not_ge (hratio_eq ▸ mul_nonneg h (sq_nonneg u))
    have hstationary := marginPayoff_u_zero_of_max hmax
    have hstat : 2 * a = deriv gaussianDivergence u / u - (b * e u * m v - k * v) / u := by
      unfold marginPayoff_u at hstationary
      change deriv gaussianDivergence u - b * e u * m v - 2 * a * u + k * v = 0 at hstationary
      field_simp [hu]
      nlinarith only [hstationary]
    have hnum : (b * e u * m v - k * v) / u = b * e u * (sv - e v) * (v / u) := by
      rw [hmv, hk']
      field_simp [hu] <;> ring
    have hn : (b * e u * m v - k * v) / u < 0 := by
      rw [hnum]
      exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hb' (signDensity_pos u)) (sub_pos.mpr hV)) hratio
    have hm : b * u * e u * m v < 0 := by
      rw [hmv]
      have h := mul_neg_of_pos_of_neg (mul_pos (mul_pos hb' (signDensity_pos u)) hsv) huv
      nlinarith only [h]
    change deriv (deriv gaussianDivergence) u + b * u * e u * m v - 2 * a < 0
    linarith only [div_curvature_lt_of_ne_zero hu, hstat, hn, hm]
  · exact marginCurvature_neg_of_mixed_ne_zero hmax hmix

theorem analyticAt_marginPayoff (a c b k : ℝ) (z : ℝ × ℝ) :
    AnalyticAt ℝ (fun w : ℝ × ℝ => marginPayoff a c b k w.1 w.2) z := by
  have hu : AnalyticAt ℝ Prod.fst z := analyticAt_fst
  have hv : AnalyticAt ℝ Prod.snd z := analyticAt_snd
  have h₁ := (analyticAt_gaussianDivergence z.1).comp (f := Prod.fst) (x := z) hu
  have h₂ := (analyticAt_gaussianDivergence z.2).comp (f := Prod.snd) (x := z) hv
  have hm₁ := (analyticAt_gaussianSignMean z.1).comp (f := Prod.fst) (x := z) hu
  have hm₂ := (analyticAt_gaussianSignMean z.2).comp (f := Prod.snd) (x := z) hv
  have hmix : AnalyticAt ℝ (fun w : ℝ × ℝ => b * gaussianSignMean w.1 * gaussianSignMean w.2) z :=
    (analyticAt_const.fun_mul hm₁).fun_mul hm₂
  have hP₁ : AnalyticAt ℝ (fun w : ℝ × ℝ => a * w.1 ^ 2) z :=
    analyticAt_const.fun_mul (hu.fun_pow 2)
  have hP₂ : AnalyticAt ℝ (fun w : ℝ × ℝ => c * w.2 ^ 2) z :=
    analyticAt_const.fun_mul (hv.fun_pow 2)
  have hP₁₂ : AnalyticAt ℝ (fun w : ℝ × ℝ => k * w.1 * w.2) z :=
    (analyticAt_const.fun_mul hu).fun_mul hv
  exact ((((h₁.fun_add h₂).fun_sub hmix).fun_sub hP₁).fun_sub hP₂).fun_add hP₁₂

private theorem analyticAt_marginPayoff_v_terms (c b k : ℝ) (z : ℝ × ℝ) {f e : ℝ → ℝ}
    (hf₀ : AnalyticAt ℝ f z.2) (he₀ : AnalyticAt ℝ e z.2) :
    AnalyticAt ℝ (fun w : ℝ × ℝ =>
      f w.2 - b * e w.2 * gaussianSignMean w.1 - 2 * c * w.2 + k * w.1) z := by
  have hu : AnalyticAt ℝ Prod.fst z := analyticAt_fst
  have hv : AnalyticAt ℝ Prod.snd z := analyticAt_snd
  have hf := hf₀.comp (f := Prod.snd) (x := z) hv
  have hd := he₀.comp (f := Prod.snd) (x := z) hv
  have hm := (analyticAt_gaussianSignMean z.1).comp (f := Prod.fst) (x := z) hu
  have hmix : AnalyticAt ℝ (fun w : ℝ × ℝ => b * e w.2 * gaussianSignMean w.1) z :=
    (analyticAt_const.fun_mul hd).fun_mul hm
  have hP₂ : AnalyticAt ℝ (fun w : ℝ × ℝ => 2 * c * w.2) z := analyticAt_const.fun_mul hv
  have hP₁ : AnalyticAt ℝ (fun w : ℝ × ℝ => k * w.1) z := analyticAt_const.fun_mul hu
  exact ((hf.fun_sub hmix).fun_sub hP₂).fun_add hP₁

theorem analyticAt_marginPayoff_v (c b k : ℝ) (z : ℝ × ℝ) :
    AnalyticAt ℝ (fun w : ℝ × ℝ => marginPayoff_u c b k w.2 w.1) z := by
  have he : gaussianSignDensity = deriv gaussianSignMean :=
    funext fun t => (gaussianSignMean_hasDerivAt t).deriv.symm
  have hd : AnalyticAt ℝ gaussianSignDensity z.2 := by
    rw [he]
    exact (analyticAt_gaussianSignMean z.2).deriv
  exact analyticAt_marginPayoff_v_terms c b k z (f := deriv gaussianDivergence)
    (e := gaussianSignDensity) (analyticAt_gaussianDivergence z.2).deriv hd

theorem fderiv_marginPayoff_v_snd (c b k u v : ℝ) :
    fderiv ℝ (fun w : ℝ × ℝ => marginPayoff_u c b k w.2 w.1) (u,v) (0,1) =
      marginCurvatureVV c b u v := by
  let G := fun w : ℝ × ℝ => marginPayoff_u c b k w.2 w.1
  let φ := fun s : ℝ => (u, v + s)
  have hφ : HasDerivAt φ (0, 1) 0 :=
    (hasDerivAt_const 0 u).prodMk ((hasDerivAt_id 0).const_add v)
  have hGd : HasFDerivAt G (fderiv ℝ G (u,v)) (u,v) :=
    (analyticAt_marginPayoff_v c b k (u,v)).differentiableAt.hasFDerivAt
  have hcomp := hGd.comp_hasDerivAt_of_eq 0 hφ (by simp [φ] : (u,v) = φ 0)
  have h := marginPayoff_u_hasDerivAt_line c b k v u 1 0 0
  have hl : HasDerivAt (G ∘ φ) (marginCurvatureVV c b u v) 0 := by
    simpa [G, φ, marginCurvatureVV, Function.comp_def] using h
  exact hcomp.deriv.symm.trans hl.deriv

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``marginPayoff_u_zero_of_max, ``marginPayoff_sign_at_max,
      ``marginPayoff_hasDerivAt_deriv_line, ``marginPayoff_curvature_nonpos_of_max, ``marginPayoff_swap,
      ``marginPayoff_curvatureUU_neg_at_nonzero_max, ``analyticAt_marginPayoff,
      ``analyticAt_marginPayoff_v, ``fderiv_marginPayoff_v_snd] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
