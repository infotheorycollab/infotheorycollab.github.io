import InfoTheory.PaperProofs.IharaConstantPpavSimplexSupport.QuantileStrip

/-!
# Uniform `C¹` Bound and Angular Mean of the Diagonal Kernel (Lemma 4)

Proves Lemma 4 (`lem:diag-kernel`):
For `a ∈ 𝒦` and `v ∈ ℝ` (with `θ = T_a(v)`), the diagonal kernel
`Φ_{v,a}(u) = log |(e^{i T_a(v)} - e^{i T_a(u)}) / (e^{iv} - e^{iu})|` (`u ≢ v mod 2π`),
`Φ_{v,a}(v) = log T_a'(v)`:
1. is `2π`-periodic and `C¹` on `ℝ` with `|∂_u Φ_{v,a}(u)| ≤ M₂(q, b)` uniformly in `a, v, u`;
2. has angular mean `(1 / (2π)) ∫_0^{2π} Φ_{v,a}(u) du = (1/2) log |H_a(e^{iθ} / s)|`.
-/

noncomputable section

open Real Complex Filter Topology Metric Set Finset BigOperators MeasureTheory

namespace InfoTheory.PaperProofs.IharaConstantPpavSimplex

/-! ### Definition of `diagKernel` and Elementary Identities -/

/-- The diagonal kernel `Φ_{v,a}(u)` from Lemma 4 (`lem:diag-kernel`). -/
def diagKernel (q : ℕ) (prof : StrictInteriorProfile q) (a : ℕ → ℝ) (v u : ℝ) : ℝ :=
  if Complex.exp (Complex.I * (v : ℂ)) = Complex.exp (Complex.I * (u : ℂ)) then
    Real.log (deriv (TMapReal q prof a) v)
  else
    Real.log (‖Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) -
      Complex.exp (Complex.I * (TMapReal q prof a u : ℂ))‖ /
      ‖Complex.exp (Complex.I * (v : ℂ)) - Complex.exp (Complex.I * (u : ℂ))‖)

/-- Uniform `C¹` derivative bound constant `M₂(q, b)` for `Φ_{v,a}`. -/
def M2 (q : ℕ) (prof : StrictInteriorProfile q) : ℝ :=
  max (1 / (2 * prof.eps * Real.sin (Real.pi / 16)) + 1 / (2 * Real.sin (Real.pi / 8)))
      (1 / prof.eps + 1 + M1 q prof / prof.eps ^ 3)

lemma M2_pos {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) : 0 < M2 q prof := by
  unfold M2
  refine lt_max_of_lt_right ?_
  have heps : 0 < prof.eps := prof.hslack
  have hM1 : 0 ≤ M1 q prof := M1_nonneg hq prof
  positivity

lemma norm_exp_I_sub_exp_I (α β : ℝ) :
    ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖ =
      2 * |Real.sin ((α - β) / 2)| := by
  have hfac : Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)) =
      Complex.exp (Complex.I * (((α + β) / 2 : ℝ) : ℂ)) *
        (2 * Complex.I * Complex.sin (((α - β) / 2 : ℝ) : ℂ)) := by
    rw [Complex.sin]
    have h1 : Complex.exp (Complex.I * (((α + β) / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((α - β) / 2 : ℝ) : ℂ)) = Complex.exp (Complex.I * (α : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (Complex.I * (((α + β) / 2 : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * (((α - β) / 2 : ℝ) : ℂ))) = Complex.exp (Complex.I * (β : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have h3 : (2 * Complex.I * ((Complex.exp (-(↑((α - β) / 2) * Complex.I)) -
        Complex.exp (↑((α - β) / 2) * Complex.I)) * Complex.I / 2)) =
        Complex.exp (Complex.I * (((α - β) / 2 : ℝ) : ℂ)) -
        Complex.exp (-(Complex.I * (((α - β) / 2 : ℝ) : ℂ))) := by
      have hm1 : ((((α - β) / 2 : ℝ) : ℂ) * Complex.I) = Complex.I * (((α - β) / 2 : ℝ) : ℂ) := by ring
      rw [hm1]
      calc 2 * Complex.I * ((Complex.exp (-(Complex.I * (((α - β) / 2 : ℝ) : ℂ))) -
              Complex.exp (Complex.I * (((α - β) / 2 : ℝ) : ℂ))) * Complex.I / 2)
          = (Complex.I * Complex.I) * (Complex.exp (-(Complex.I * (((α - β) / 2 : ℝ) : ℂ))) -
              Complex.exp (Complex.I * (((α - β) / 2 : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hI2]; ring
    have hneg : -(((α - β) / 2 : ℝ) : ℂ) * Complex.I = -((((α - β) / 2 : ℝ) : ℂ) * Complex.I) := by ring
    rw [hneg, h3, mul_sub, h1, h2]
  rw [hfac, norm_mul, norm_mul, norm_mul]
  have hnorm1 : ‖Complex.exp (Complex.I * (((α + β) / 2 : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [hnorm1, one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]

lemma TMapReal_add_two_pi {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (u : ℝ) :
    TMapReal q prof a (u + 2 * Real.pi) = TMapReal q prof a u + 2 * Real.pi := by
  have hprop := proposition_T_strip hq prof ha
  have huS : (u : ℂ) ∈ closedStrip (rhoStrip q prof) := by
    change |(u : ℂ).im| ≤ rhoStrip q prof; simp [(rhoStrip_pos hq prof).le]
  have hadd := hprop.2.2.2.2.2.2.2.1 (u : ℂ) huS
  unfold TMapReal
  have hcast : ((u + 2 * Real.pi : ℝ) : ℂ) = (u : ℂ) + 2 * (Real.pi : ℂ) := by push_cast; rfl
  rw [hcast, hadd]
  simp

lemma diagKernel_periodic {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (v u : ℝ) :
    diagKernel q prof a v (u + 2 * Real.pi) = diagKernel q prof a v u := by
  unfold diagKernel
  have hexp1 : Complex.exp (Complex.I * ((u + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (u : ℂ)) := by
    have h1 : Complex.I * ((u + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (u : ℂ) + 2 * Real.pi * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hexp2 : Complex.exp (Complex.I * (TMapReal q prof a (u + 2 * Real.pi) : ℂ)) =
      Complex.exp (Complex.I * (TMapReal q prof a u : ℂ)) := by
    rw [TMapReal_add_two_pi hq prof ha u]
    have h1 : Complex.I * ((TMapReal q prof a u + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (TMapReal q prof a u : ℂ) + 2 * Real.pi * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp1, hexp2]

lemma diagKernel_add_int_mul_two_pi {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (v u : ℝ) (k : ℤ) :
    diagKernel q prof a v (u + k * (2 * Real.pi)) = diagKernel q prof a v u := by
  have hper : Function.Periodic (diagKernel q prof a v) (2 * Real.pi) :=
    diagKernel_periodic hq prof ha v
  simpa [mul_comm] using hper.int_mul k u

/-! ### Smooth `sinc` Helper: `sinc(y) = ∫₀¹ cos(s y) ds` -/

/-- Integral representation of `sinc(y) = sin(y)/y = ∫₀¹ cos(s y) ds` (smooth everywhere on `ℝ`). -/
def sincInt (y : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, Real.cos (s * y)

lemma sincInt_eq_sin_div {y : ℝ} (hy : y ≠ 0) : sincInt y = Real.sin y / y := by
  unfold sincInt
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.sin (t * y) / y) (Real.cos (s * y)) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => t * y) y s := by simpa using (hasDerivAt_id s).mul_const y
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (t * y)) (Real.cos (s * y) * y) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (s * y)).comp s h1
    have h3 := h2.div_const y
    rwa [mul_div_cancel_right₀ _ hy] at h3
  have hint : IntervalIntegrable (fun s : ℝ => Real.cos (s * y)) MeasureTheory.volume 0 1 :=
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [one_mul, zero_mul, Real.sin_zero, zero_div, sub_zero] at hftc
  exact hftc

lemma sincInt_zero : sincInt 0 = 1 := by
  unfold sincInt; simp

lemma sincInt_neg (y : ℝ) : sincInt (-y) = sincInt y := by
  unfold sincInt
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [mul_neg, Real.cos_neg]

lemma sincInt_ge_quarter {y : ℝ} (hy : |y| ≤ 3 * Real.pi / 4) : (1 / 4 : ℝ) ≤ sincInt y := by
  suffices hpos : ∀ x : ℝ, 0 ≤ x → x ≤ 3 * Real.pi / 4 → (1 / 4 : ℝ) ≤ sincInt x by
    rcases le_total 0 y with h | h
    · exact hpos y h (by rwa [abs_of_nonneg h] at hy)
    · rw [← sincInt_neg]
      exact hpos (-y) (by linarith) (by rwa [abs_of_nonpos h] at hy)
  intro x hx0 hxle
  by_cases hx : x = 0
  · subst hx; rw [sincInt_zero]; norm_num
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    rw [sincInt_eq_sin_div hxpos.ne']
    rw [le_div_iff₀ hxpos]
    by_cases hhalf : x ≤ Real.pi / 2
    · have hsin := Real.mul_le_sin hx0 hhalf
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have h2pi : (1 / 4 : ℝ) * x ≤ 2 / Real.pi * x := by
        have h1 : (1 / 4 : ℝ) ≤ 2 / Real.pi := by
          rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
        exact mul_le_mul_of_nonneg_right h1 hx0
      linarith
    · push_neg at hhalf
      have hsin_eq : Real.sin x = Real.sin (Real.pi - x) := (Real.sin_pi_sub x).symm
      have hmem1 : Real.pi / 4 ≤ Real.pi - x := by linarith
      have hmem2 : Real.pi - x ≤ Real.pi / 2 := by linarith
      have hmono : Real.sin (Real.pi / 4) ≤ Real.sin (Real.pi - x) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmem2 hmem1
      rw [← hsin_eq, Real.sin_pi_div_four] at hmono
      have hsq2 : (7 / 5 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hpi : Real.pi < 3.2 := Real.pi_lt_d2.trans (by norm_num)
      nlinarith

lemma hasDerivAt_sincInt (y : ℝ) :
    HasDerivAt sincInt (∫ s in (0 : ℝ)..1, -(s * Real.sin (s * y))) y := by
  unfold sincInt
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y s => Real.cos (s * y))
    (F' := fun y s => -(s * Real.sin (s * y)))
    (bound := fun _ => (1 : ℝ))
    (s := Set.univ) (x₀ := y) (a := 0) (b := 1)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun z =>
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).aestronglyMeasurable)
    ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1)
    (by
      have hc : Continuous (fun s : ℝ => -(s * Real.sin (s * y))) := by fun_prop
      exact hc.aestronglyMeasurable)
    (ae_of_all _ fun s hs z _ => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hs.1.le]
      exact (mul_le_of_le_one_right hs.1.le (Real.abs_sin_le_one _)).trans hs.2)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 1)
    (ae_of_all _ fun s _ z _ => by
      have h1 : HasDerivAt (fun w : ℝ => s * w) s z := by simpa using (hasDerivAt_id z).const_mul s
      have h2 : HasDerivAt (fun w : ℝ => Real.cos (s * w)) (-Real.sin (s * z) * s) z :=
        (Real.hasDerivAt_cos (s * z)).comp z h1
      have heq : -Real.sin (s * z) * s = -(s * Real.sin (s * z)) := by ring
      rwa [heq] at h2)
  exact h.2

lemma abs_deriv_sincInt_le (y : ℝ) : |deriv sincInt y| ≤ 1 / 2 := by
  rw [(hasDerivAt_sincInt y).deriv]
  have h1 : ‖∫ s in (0 : ℝ)..1, -(s * Real.sin (s * y))‖ ≤ ∫ s in (0 : ℝ)..1, s := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous fun s : ℝ => ‖-(s * Real.sin (s * y))‖).intervalIntegrable 0 1)
      (continuous_id.intervalIntegrable 0 1) fun s hs => ?_
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_right hs.1 (Real.abs_sin_le_one _)
  have h2 : ∫ s in (0 : ℝ)..1, s = 1 / 2 := by
    rw [integral_id]; norm_num
  rw [Real.norm_eq_abs] at h1
  linarith

lemma contDiff_sincInt : ContDiff ℝ 1 sincInt := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y => (hasDerivAt_sincInt y).differentiableAt, ?_⟩
  have hfun : deriv sincInt = fun y => ∫ s in (0 : ℝ)..1, -(s * Real.sin (s * y)) := by
    ext y; exact (hasDerivAt_sincInt y).deriv
  rw [hfun]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by fun_prop) 0 1

/-! ### Smoothness Helpers for `TMapReal` -/

lemma TMapReal_differentiableAt {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (x : ℝ) :
    DifferentiableAt ℝ (TMapReal q prof a) x := by
  have hprop := proposition_T_strip hq prof ha
  have hxS : (x : ℂ) ∈ closedStrip (rhoStrip q prof) := by
    change |(x : ℂ).im| ≤ rhoStrip q prof; simp [(rhoStrip_pos hq prof).le]
  have hnhds : closedStrip (rhoStrip q prof) ∈ 𝓝 (x : ℂ) := by
    have hopen : IsOpen (openStrip (rhoStrip q prof)) :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    exact Filter.mem_of_superset (hopen.mem_nhds (by
      change |(x : ℂ).im| < rhoStrip q prof; simp [rhoStrip_pos hq prof]))
      (fun z hz => show |z.im| ≤ rhoStrip q prof from le_of_lt hz)
  have hdiffC : DifferentiableAt ℂ (TMap q prof a) (x : ℂ) :=
    (hprop.2.2.1 (x : ℂ) hxS).differentiableAt hnhds
  exact Complex.reCLM.differentiableAt.comp x
    ((hdiffC.restrictScalars ℝ).comp x Complex.ofRealCLM.differentiableAt)

lemma TMapReal_deriv_bounds {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (u : ℝ) :
    (1 / 2 : ℝ) < deriv (TMapReal q prof a) u ∧
    deriv (TMapReal q prof a) u ≤ 1 / prof.eps ∧
    |deriv (deriv (TMapReal q prof a)) u| ≤ M1 q prof / prof.eps ^ 3 :=
  (proposition_T_strip hq prof ha).2.2.2.2.2.2.2.2.2.2 u

lemma deriv_TMapReal_eq {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (x : ℝ) :
    deriv (TMapReal q prof a) x = 1 / (fDensity q prof.D₀ a (TMapReal q prof a x : ℂ)).re := by
  have hprop := proposition_T_strip hq prof ha
  have hFx : ∀ y : ℝ, (FMap q prof.D₀ a (TMapReal q prof a y : ℂ)).re = y := by
    intro y
    have hyS : (y : ℂ) ∈ closedStrip (rhoStrip q prof) := by
      change |(y : ℂ).im| ≤ rhoStrip q prof; simp [(rhoStrip_pos hq prof).le]
    have him0 : (TMap q prof a (y : ℂ)).im = 0 := hprop.2.2.2.2.2.2.1 y
    have hTeq : (TMapReal q prof a y : ℂ) = TMap q prof a (y : ℂ) :=
      Complex.ext rfl (by simp [him0])
    rw [hTeq, (hprop.2.2.2.1 (y : ℂ) hyS).2, Complex.ofReal_re]
  have hlt : |(TMapReal q prof a x : ℂ).im| < 2 * sigma1 q := by simp [sigma1_pos hq]
  have hFd : HasDerivAt (fun z : ℝ => (FMap q prof.D₀ a (z : ℂ)).re)
      (fDensity q prof.D₀ a (TMapReal q prof a x : ℂ)).re (TMapReal q prof a x) :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _
      (hasDerivAt_FMap hq prof a (θ := (TMapReal q prof a x : ℂ)) hlt).comp_ofReal
  have hcomp : HasDerivAt (fun y : ℝ => (FMap q prof.D₀ a (TMapReal q prof a y : ℂ)).re)
      ((fDensity q prof.D₀ a (TMapReal q prof a x : ℂ)).re * deriv (TMapReal q prof a) x) x :=
    hFd.comp x (TMapReal_differentiableAt hq prof ha x).hasDerivAt
  have heq_fn : (fun y : ℝ => (FMap q prof.D₀ a (TMapReal q prof a y : ℂ)).re) = id := funext hFx
  rw [heq_fn] at hcomp
  have hmul1 : (fDensity q prof.D₀ a (TMapReal q prof a x : ℂ)).re * deriv (TMapReal q prof a) x = 1 :=
    hcomp.unique (hasDerivAt_id x)
  have hfpos : 0 < (fDensity q prof.D₀ a (TMapReal q prof a x : ℂ)).re :=
    lt_of_lt_of_le prof.hslack (fDensity_real_bounds hq prof ha _).2.1
  rw [eq_div_iff hfpos.ne']; linarith

lemma continuous_deriv_TMapReal {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) :
    Continuous (deriv (TMapReal q prof a)) := by
  have hfun : deriv (TMapReal q prof a) =
      fun x => 1 / (fDensity q prof.D₀ a (TMapReal q prof a x : ℂ)).re :=
    funext (deriv_TMapReal_eq hq prof ha)
  rw [hfun]
  have hTcont : Continuous (TMapReal q prof a) :=
    continuous_iff_continuousAt.mpr fun x => (TMapReal_differentiableAt hq prof ha x).continuousAt
  refine continuous_const.div ?_ (fun x =>
    (lt_of_lt_of_le prof.hslack (fDensity_real_bounds hq prof ha _).2.1).ne')
  have hfcont : Continuous (fun x : ℝ => (fDensity q prof.D₀ a (x : ℂ)).re) :=
    Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun x => by
      have hlt : |(x : ℂ).im| < 2 * sigma1 q := by simp [sigma1_pos hq]
      exact (hasDerivAt_fDensity hq prof a hlt).continuousAt.comp Complex.continuous_ofReal.continuousAt)
  exact hfcont.comp hTcont

lemma differentiableAt_deriv_TMapReal {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (x : ℝ) :
    DifferentiableAt ℝ (deriv (TMapReal q prof a)) x := by
  have hfun : deriv (TMapReal q prof a) =
      fun y => 1 / (fDensity q prof.D₀ a (TMapReal q prof a y : ℂ)).re :=
    funext (deriv_TMapReal_eq hq prof ha)
  rw [hfun]
  have hlt : |(TMapReal q prof a x : ℂ).im| < 2 * sigma1 q := by simp [sigma1_pos hq]
  have hfd : DifferentiableAt ℝ (fun z : ℝ => (fDensity q prof.D₀ a (z : ℂ)).re) (TMapReal q prof a x) :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _
      (hasDerivAt_fDensity hq prof a (θ := (TMapReal q prof a x : ℂ)) hlt).comp_ofReal).differentiableAt
  exact (differentiableAt_const (1 : ℝ)).div (hfd.comp x (TMapReal_differentiableAt hq prof ha x))
    (lt_of_lt_of_le prof.hslack (fDensity_real_bounds hq prof ha _).2.1).ne'

lemma continuous_deriv_deriv_TMapReal {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) :
    Continuous (deriv (deriv (TMapReal q prof a))) := by
  have hprop := proposition_T_strip hq prof ha
  have hfun : deriv (deriv (TMapReal q prof a)) =
      fun x => -(fDensityDeriv q prof.D₀ a (TMapReal q prof a x : ℂ)).re /
        ((fDensity q prof.D₀ a (TMapReal q prof a x : ℂ)).re) ^ 3 := by
    ext x
    have hfun1 : deriv (TMapReal q prof a) =
        fun y => 1 / (fDensity q prof.D₀ a (TMapReal q prof a y : ℂ)).re :=
      funext (deriv_TMapReal_eq hq prof ha)
    rw [hfun1]
    have hlt : |(TMapReal q prof a x : ℂ).im| < 2 * sigma1 q := by simp [sigma1_pos hq]
    have hfd : HasDerivAt (fun z : ℝ => (fDensity q prof.D₀ a (z : ℂ)).re)
        (fDensityDeriv q prof.D₀ a (TMapReal q prof a x : ℂ)).re (TMapReal q prof a x) :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt _
        (hasDerivAt_fDensity hq prof a (θ := (TMapReal q prof a x : ℂ)) hlt).comp_ofReal
    have hTd : HasDerivAt (TMapReal q prof a)
        (1 / (fDensity q prof.D₀ a (TMapReal q prof a x : ℂ)).re) x := by
      have := (TMapReal_differentiableAt hq prof ha x).hasDerivAt
      rwa [deriv_TMapReal_eq hq prof ha x] at this
    have hcomp := hfd.comp x hTd
    have hfpos : 0 < (fDensity q prof.D₀ a (TMapReal q prof a x : ℂ)).re :=
      lt_of_lt_of_le prof.hslack (fDensity_real_bounds hq prof ha _).2.1
    have hinv : HasDerivAt (fun y => (1 : ℝ) / (fDensity q prof.D₀ a (TMapReal q prof a y : ℂ)).re)
        ((0 * (fDensity q prof.D₀ a (TMapReal q prof a x : ℂ)).re -
          1 * ((fDensityDeriv q prof.D₀ a (TMapReal q prof a x : ℂ)).re *
            (1 / (fDensity q prof.D₀ a (TMapReal q prof a x : ℂ)).re))) /
        (fDensity q prof.D₀ a (TMapReal q prof a x : ℂ)).re ^ 2) x :=
      (hasDerivAt_const x (1 : ℝ)).fun_div hcomp hfpos.ne'
    rw [hinv.deriv]
    have hfne := hfpos.ne'
    field_simp [hfne]; ring
  rw [hfun]
  have hTcont : Continuous (TMapReal q prof a) :=
    continuous_iff_continuousAt.mpr fun x => (TMapReal_differentiableAt hq prof ha x).continuousAt
  have hfd_cont : Continuous (fun x : ℝ => (fDensityDeriv q prof.D₀ a (x : ℂ)).re) := by
    have hopen2 : IsOpen (openStrip (2 * sigma1 q)) :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hcont_fd : ContinuousOn (deriv (fDensity q prof.D₀ a)) (openStrip (2 * sigma1 q)) :=
      (hprop.1.1.deriv hopen2).continuousOn
    refine Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun x => ?_)
    have hx_mem : (x : ℂ) ∈ openStrip (2 * sigma1 q) := by
      change |(x : ℂ).im| < 2 * sigma1 q; simp [sigma1_pos hq]
    have hev : deriv (fDensity q prof.D₀ a) =ᶠ[𝓝 (x : ℂ)] fDensityDeriv q prof.D₀ a :=
      Filter.mem_of_superset (hopen2.mem_nhds hx_mem) fun z hz => (hasDerivAt_fDensity hq prof a hz).deriv
    exact ((hcont_fd.continuousAt (hopen2.mem_nhds hx_mem)).congr hev).comp Complex.continuous_ofReal.continuousAt
  have hf_cont : Continuous (fun x : ℝ => (fDensity q prof.D₀ a (x : ℂ)).re) :=
    Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun x => by
      have hlt : |(x : ℂ).im| < 2 * sigma1 q := by simp [sigma1_pos hq]
      exact (hasDerivAt_fDensity hq prof a hlt).continuousAt.comp Complex.continuous_ofReal.continuousAt)
  exact (hfd_cont.comp hTcont).neg.div ((hf_cont.comp hTcont).pow 3) fun x =>
    pow_ne_zero 3 (lt_of_lt_of_le prof.hslack (fDensity_real_bounds hq prof ha _).2.1).ne'

/-! ### Smooth Quotient Helper: `Q(t) = ∫₀¹ T_a'(v + s t) ds` -/

def quotientInt (q : ℕ) (prof : StrictInteriorProfile q) (a : ℕ → ℝ) (v t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, deriv (TMapReal q prof a) (v + s * t)

lemma quotientInt_eq_div {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (v : ℝ) {t : ℝ} (ht : t ≠ 0) :
    quotientInt q prof a v t = (TMapReal q prof a (v + t) - TMapReal q prof a v) / t := by
  have hTdiff := TMapReal_differentiableAt hq prof ha
  have hT'cont := continuous_deriv_TMapReal hq prof ha
  unfold quotientInt
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ => TMapReal q prof a (v + r * t) / t)
        (deriv (TMapReal q prof a) (v + s * t)) s := by
    intro s _
    have h1 : HasDerivAt (fun r : ℝ => v + r * t) t s := by
      simpa using ((hasDerivAt_id s).mul_const t).const_add v
    have h2 : HasDerivAt (fun r : ℝ => TMapReal q prof a (v + r * t))
        (deriv (TMapReal q prof a) (v + s * t) * t) s := by
      simpa [Function.comp_def] using (hTdiff (v + s * t)).hasDerivAt.comp s h1
    have h3 := h2.div_const t
    rwa [mul_div_cancel_right₀ _ ht] at h3
  have hint : IntervalIntegrable (fun s : ℝ => deriv (TMapReal q prof a) (v + s * t))
      MeasureTheory.volume 0 1 :=
    (hT'cont.comp (by fun_prop)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [one_mul, zero_mul, add_zero] at hftc
  rw [← sub_div] at hftc
  exact hftc

/-! ### Lemma 4 (`lem:diag-kernel`): Uniform `C¹` Bound and Mean of the Diagonal Kernel -/

/-- Helper: `T_a(v + t) - T_a(v)` stays in `[-3π/2, 3π/2]` for `t ∈ [-π, π]`. -/
lemma TMapReal_sub_bounds {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (v t : ℝ) :
    (0 < t → t ≤ Real.pi → t / 2 ≤ TMapReal q prof a (v + t) - TMapReal q prof a v ∧
      TMapReal q prof a (v + t) - TMapReal q prof a v ≤ 3 * Real.pi / 2) ∧
    (-Real.pi ≤ t → t < 0 → -(3 * Real.pi / 2) ≤ TMapReal q prof a (v + t) - TMapReal q prof a v ∧
      TMapReal q prof a (v + t) - TMapReal q prof a v ≤ t / 2) := by
  have hTdiff := TMapReal_differentiableAt hq prof ha
  have hlow : ∀ x y : ℝ, x ≤ y → (y - x) / 2 ≤ TMapReal q prof a y - TMapReal q prof a x := by
    intro x y hxy
    have hmono : MonotoneOn (fun z => TMapReal q prof a z - z / 2) (Set.Icc x y) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x y)
        (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun z =>
          ((hTdiff z).continuousAt).sub (by fun_prop)))
        (fun z _ => ((hTdiff z).sub ((differentiableAt_id).div_const 2)).differentiableWithinAt) ?_
      intro z _
      have hd : deriv (fun w => TMapReal q prof a w - w / 2) z = deriv (TMapReal q prof a) z - 1 / 2 := by
        have h1 := (hTdiff z).hasDerivAt.sub ((hasDerivAt_id z).div_const 2)
        exact h1.deriv
      rw [hd]
      linarith [(TMapReal_deriv_bounds hq prof ha z).1]
    have h := hmono (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy
    linarith
  refine ⟨fun ht0 htpi => ⟨?_, ?_⟩, fun htpi ht0 => ⟨?_, ?_⟩⟩
  · have := hlow v (v + t) (by linarith); linarith
  · have h1 := hlow (v + t) (v + 2 * Real.pi) (by linarith)
    rw [TMapReal_add_two_pi hq prof ha v] at h1
    linarith
  · have h1 := hlow (v - 2 * Real.pi) (v + t) (by linarith)
    have hsub : TMapReal q prof a (v - 2 * Real.pi) = TMapReal q prof a v - 2 * Real.pi := by
      have := TMapReal_add_two_pi hq prof ha (v - 2 * Real.pi)
      have harg : v - 2 * Real.pi + 2 * Real.pi = v := by ring
      rw [harg] at this; linarith
    rw [hsub] at h1
    linarith
  · have := hlow (v + t) v (by linarith); linarith

set_option maxHeartbeats 400000 in
/-- Inner region (`|t| < π/2`) `C¹` and derivative bound for `Φ_{v,a}` at `v + t`. -/
private lemma diagKernel_inner_C1 {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (v t : ℝ)
    (ht_ge : -Real.pi ≤ t) (ht_le : t ≤ Real.pi) (hinner : |t| < Real.pi / 2) :
    ContDiffAt ℝ 1 (diagKernel q prof a v) (v + t) ∧
    |deriv (diagKernel q prof a v) (v + t)| ≤ M2 q prof := by
  have hTdiff := TMapReal_differentiableAt hq prof ha
  have hT'diff := differentiableAt_deriv_TMapReal hq prof ha
  have hT'cont := continuous_deriv_TMapReal hq prof ha
  have hT''cont := continuous_deriv_deriv_TMapReal hq prof ha
  have hTbounds := TMapReal_deriv_bounds hq prof ha
  let ψ : ℝ → ℝ := fun s => TMapReal q prof a (v + s) - TMapReal q prof a v
  let g_in : ℝ → ℝ := fun s =>
    Real.log (sincInt (ψ s / 2)) - Real.log (sincInt (s / 2)) + Real.log (quotientInt q prof a v s)
  have heq_on : ∀ s : ℝ, |s| < Real.pi / 2 → diagKernel q prof a v (v + s) = g_in s := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      have hexp : Complex.exp (Complex.I * (v : ℂ)) = Complex.exp (Complex.I * ((v + 0 : ℝ) : ℂ)) := by simp
      unfold diagKernel
      rw [if_pos hexp]
      have hψ0 : ψ 0 = 0 := by simp [ψ]
      have hQ0 : quotientInt q prof a v 0 = deriv (TMapReal q prof a) v := by
        unfold quotientInt; simp
      simp [g_in, hψ0, hQ0, sincInt_zero]
    · have hsin_ne : Real.sin (s / 2) ≠ 0 := by
        intro h0
        have habs : |s / 2| < Real.pi / 4 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        rcases lt_or_gt_of_ne hs0 with hneg | hpos
        · have h1 : -Real.pi < s / 2 := by linarith [Real.pi_pos, neg_abs_le (s / 2)]
          have := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) h1
          linarith
        · have h1 : s / 2 < Real.pi := by linarith [Real.pi_pos, le_abs_self (s / 2)]
          have := Real.sin_pos_of_pos_of_lt_pi (by linarith) h1
          linarith
      have hexp_ne : Complex.exp (Complex.I * (v : ℂ)) ≠ Complex.exp (Complex.I * ((v + s : ℝ) : ℂ)) := by
        intro heq
        have hnorm := norm_exp_I_sub_exp_I v (v + s)
        rw [heq, sub_self, norm_zero] at hnorm
        have hsub : (v - (v + s)) / 2 = -(s / 2) := by ring
        rw [hsub, Real.sin_neg, abs_neg] at hnorm
        have : |Real.sin (s / 2)| = 0 := by linarith
        exact hsin_ne (abs_eq_zero.mp this)
      unfold diagKernel
      rw [if_neg hexp_ne, norm_exp_I_sub_exp_I, norm_exp_I_sub_exp_I]
      have hsub1 : (TMapReal q prof a v - TMapReal q prof a (v + s)) / 2 = -(ψ s / 2) := by
        simp only [ψ]; ring
      have hsub2 : (v - (v + s)) / 2 = -(s / 2) := by ring
      rw [hsub1, hsub2, Real.sin_neg, Real.sin_neg, abs_neg, abs_neg,
        mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
      have hψ_bounds : |ψ s / 2| ≤ 3 * Real.pi / 4 := by
        have htb := TMapReal_sub_bounds hq prof ha v s
        rcases lt_or_gt_of_ne hs0 with hneg | hpos
        · have ⟨h1, h2⟩ := htb.2 (by linarith [neg_abs_le s, Real.pi_pos]) hneg
          rw [abs_le]; constructor <;> linarith [Real.pi_pos]
        · have ⟨h1, h2⟩ := htb.1 hpos (by linarith [le_abs_self s, Real.pi_pos])
          rw [abs_le]; constructor <;> linarith [Real.pi_pos]
      have hs_bounds : |s / 2| ≤ 3 * Real.pi / 4 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [Real.pi_pos]
      have hψ_ne : ψ s ≠ 0 := by
        have htb := TMapReal_sub_bounds hq prof ha v s
        rcases lt_or_gt_of_ne hs0 with hneg | hpos
        · have := (htb.2 (by linarith [neg_abs_le s, Real.pi_pos]) hneg).2; linarith
        · have := (htb.1 hpos (by linarith [le_abs_self s, Real.pi_pos])).1; linarith
      have hsinc1 : sincInt (ψ s / 2) = Real.sin (ψ s / 2) / (ψ s / 2) :=
        sincInt_eq_sin_div (div_ne_zero hψ_ne (by norm_num))
      have hsinc2 : sincInt (s / 2) = Real.sin (s / 2) / (s / 2) :=
        sincInt_eq_sin_div (div_ne_zero hs0 (by norm_num))
      have hQ : quotientInt q prof a v s = ψ s / s := quotientInt_eq_div hq prof ha v hs0
      have hsinc1_pos : 0 < sincInt (ψ s / 2) := lt_of_lt_of_le (by norm_num) (sincInt_ge_quarter hψ_bounds)
      have hsinc2_pos : 0 < sincInt (s / 2) := lt_of_lt_of_le (by norm_num) (sincInt_ge_quarter hs_bounds)
      have hQ_pos : 0 < quotientInt q prof a v s := by
        unfold quotientInt
        have hconst : (1 / 2 : ℝ) = ∫ _r in (0 : ℝ)..1, (1 / 2 : ℝ) := by simp
        have hle : (1 / 2 : ℝ) ≤ ∫ r in (0 : ℝ)..1, deriv (TMapReal q prof a) (v + r * s) := by
          rw [hconst]
          refine intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_const (c := (1 / 2 : ℝ)))
            ((hT'cont.comp (by fun_prop)).intervalIntegrable 0 1) fun r _ =>
              (hTbounds _).1.le
        linarith
      have hratio : |Real.sin (ψ s / 2)| / |Real.sin (s / 2)| =
          sincInt (ψ s / 2) / sincInt (s / 2) * quotientInt q prof a v s := by
        have h1 : |Real.sin (ψ s / 2)| = sincInt (ψ s / 2) * |ψ s / 2| := by
          have hpos1 : 0 < Real.sin (ψ s / 2) / (ψ s / 2) := hsinc1 ▸ hsinc1_pos
          have habs1 : |Real.sin (ψ s / 2) / (ψ s / 2)| = sincInt (ψ s / 2) := by
            rw [abs_of_pos hpos1, ← hsinc1]
          rw [← habs1, abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr (div_ne_zero hψ_ne (by norm_num)))]
        have h2 : |Real.sin (s / 2)| = sincInt (s / 2) * |s / 2| := by
          have hpos2 : 0 < Real.sin (s / 2) / (s / 2) := hsinc2 ▸ hsinc2_pos
          have habs2 : |Real.sin (s / 2) / (s / 2)| = sincInt (s / 2) := by
            rw [abs_of_pos hpos2, ← hsinc2]
          rw [← habs2, abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr (div_ne_zero hs0 (by norm_num)))]
        have h3 : |ψ s / 2| / |s / 2| = quotientInt q prof a v s := by
          have hposQ : 0 < ψ s / s := hQ ▸ hQ_pos
          rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), ← abs_div,
            abs_of_pos hposQ, ← hQ]
        rw [h1, h2]
        have hne2 : sincInt (s / 2) ≠ 0 := hsinc2_pos.ne'
        have hne3 : |s / 2| ≠ 0 := abs_ne_zero.mpr (div_ne_zero hs0 (by norm_num))
        calc sincInt (ψ s / 2) * |ψ s / 2| / (sincInt (s / 2) * |s / 2|)
            = sincInt (ψ s / 2) / sincInt (s / 2) * (|ψ s / 2| / |s / 2|) := by ring
          _ = _ := by rw [h3]
      rw [hratio, Real.log_mul (div_pos hsinc1_pos hsinc2_pos).ne' hQ_pos.ne',
        Real.log_div hsinc1_pos.ne' hsinc2_pos.ne']
  have hQ_deriv : ∀ s : ℝ, HasDerivAt (quotientInt q prof a v)
      (∫ r in (0 : ℝ)..1, r * deriv (deriv (TMapReal q prof a)) (v + r * s)) s := by
    intro s
    unfold quotientInt
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w r => deriv (TMapReal q prof a) (v + r * w))
      (F' := fun w r => r * deriv (deriv (TMapReal q prof a)) (v + r * w))
      (bound := fun _ => M1 q prof / prof.eps ^ 3)
      (s := Set.univ) (x₀ := s) (a := 0) (b := 1)
      Filter.univ_mem
      (Filter.Eventually.of_forall fun w => (hT'cont.comp (by fun_prop)).aestronglyMeasurable)
      ((hT'cont.comp (by fun_prop)).intervalIntegrable 0 1)
      ((continuous_id.mul (hT''cont.comp (by fun_prop))).aestronglyMeasurable)
      (ae_of_all _ fun r hr w _ => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr.1.le]
        exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans (hTbounds _).2.2)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => M1 q prof / prof.eps ^ 3) MeasureTheory.volume 0 1)
      (ae_of_all _ fun r _ w _ => by
        have h1 : HasDerivAt (fun z : ℝ => v + r * z) r w := by
          simpa using ((hasDerivAt_id w).const_mul r).const_add v
        have h2 := (hT'diff (v + r * w)).hasDerivAt.comp w h1
        simpa [Function.comp_def, mul_comm] using h2)
    exact h.2
  have hQ_c1 : ContDiff ℝ 1 (quotientInt q prof a v) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s => (hQ_deriv s).differentiableAt, ?_⟩
    have hfun : deriv (quotientInt q prof a v) =
        fun s => ∫ r in (0 : ℝ)..1, r * deriv (deriv (TMapReal q prof a)) (v + r * s) := by
      ext s; exact (hQ_deriv s).deriv
    rw [hfun]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop) 0 1
  have hψ_c1 : ContDiff ℝ 1 ψ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s => ((hTdiff (v + s)).comp s (differentiableAt_const v |>.add differentiableAt_id)).sub
      (differentiableAt_const _), ?_⟩
    have hfun : deriv ψ = fun s => deriv (TMapReal q prof a) (v + s) := by
      ext s
      have h1 : HasDerivAt (fun r : ℝ => v + r) 1 s := by simpa using (hasDerivAt_id s).const_add v
      have h2 := ((hTdiff (v + s)).hasDerivAt.comp s h1).sub_const (TMapReal q prof a v)
      simpa [ψ] using h2.deriv
    rw [hfun]; exact hT'cont.comp (by fun_prop)
  have hψt_bound : |ψ t / 2| ≤ 3 * Real.pi / 4 := by
    by_cases ht0 : t = 0
    · subst ht0; simp [ψ]; positivity
    · have htb := TMapReal_sub_bounds hq prof ha v t
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · have ⟨h1, h2⟩ := htb.2 ht_ge hneg
        rw [abs_le]; constructor <;> linarith [Real.pi_pos]
      · have ⟨h1, h2⟩ := htb.1 hpos ht_le
        rw [abs_le]; constructor <;> linarith [Real.pi_pos]
  have ht_bound : |t / 2| ≤ 3 * Real.pi / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [Real.pi_pos]
  have hsinc1_pos : (1 / 4 : ℝ) ≤ sincInt (ψ t / 2) := sincInt_ge_quarter hψt_bound
  have hsinc2_pos : (1 / 4 : ℝ) ≤ sincInt (t / 2) := sincInt_ge_quarter ht_bound
  have hQ_pos : (1 / 2 : ℝ) ≤ quotientInt q prof a v t := by
    unfold quotientInt
    have hconst : (1 / 2 : ℝ) = ∫ _r in (0 : ℝ)..1, (1 / 2 : ℝ) := by simp
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_const (c := (1 / 2 : ℝ)))
      ((hT'cont.comp (by fun_prop)).intervalIntegrable 0 1) fun r _ =>
        (hTbounds _).1.le
  have hg_c1 : ContDiffAt ℝ 1 g_in t := by
    have h1 : ContDiffAt ℝ 1 (fun s => Real.log (sincInt (ψ s / 2))) t :=
      ((contDiff_sincInt.contDiffAt.comp t (hψ_c1.contDiffAt.div_const 2)).log (by dsimp; linarith))
    have h2 : ContDiffAt ℝ 1 (fun s => Real.log (sincInt (s / 2))) t :=
      ((contDiff_sincInt.contDiffAt.comp t (contDiffAt_id.div_const 2)).log (by dsimp; linarith))
    have h3 : ContDiffAt ℝ 1 (fun s => Real.log (quotientInt q prof a v s)) t :=
      hQ_c1.contDiffAt.log (by linarith)
    exact (h1.sub h2).add h3
  have hev_nhds : diagKernel q prof a v =ᶠ[𝓝 (v + t)] (fun x => g_in (x - v)) := by
    have hopen : IsOpen {x : ℝ | |x - v| < Real.pi / 2} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    refine Filter.mem_of_superset (hopen.mem_nhds (by simpa using hinner)) fun x hx => ?_
    have h := heq_on (x - v) hx
    simpa [add_sub_cancel] using h
  constructor
  · have h0 : ContDiffAt ℝ 1 g_in (v + t - v) := by simpa [add_sub_cancel_left] using hg_c1
    have hsub_c1 : ContDiffAt ℝ 1 (fun x : ℝ => x - v) (v + t) := contDiffAt_id.sub contDiffAt_const
    have hcomp : ContDiffAt ℝ 1 (g_in ∘ fun x : ℝ => x - v) (v + t) := h0.comp (v + t) hsub_c1
    exact hcomp.congr_of_eventuallyEq hev_nhds
  · have hdeq : deriv (diagKernel q prof a v) (v + t) = deriv g_in t := by
      have h1 : HasDerivAt (fun x : ℝ => x - v) 1 (v + t) := (hasDerivAt_id (v + t)).sub_const v
      have h2 : HasDerivAt g_in (deriv g_in t) (v + t - v) := by
        simpa [add_sub_cancel_left] using (hg_c1.differentiableAt one_ne_zero).hasDerivAt
      have hcomp : HasDerivAt (fun x : ℝ => g_in (x - v)) (deriv g_in t) (v + t) := by
        have h3 := h2.comp (v + t) h1
        rw [mul_one] at h3
        exact h3
      exact (hcomp.congr_of_eventuallyEq hev_nhds).deriv
    rw [hdeq]
    have hψd : HasDerivAt ψ (deriv (TMapReal q prof a) (v + t)) t := by
      have h1 : HasDerivAt (fun r : ℝ => v + r) 1 t := by simpa using (hasDerivAt_id t).const_add v
      simpa [ψ] using ((hTdiff (v + t)).hasDerivAt.comp t h1).sub_const (TMapReal q prof a v)
    have hd1 : HasDerivAt (fun s => Real.log (sincInt (ψ s / 2)))
        (deriv sincInt (ψ t / 2) * (deriv (TMapReal q prof a) (v + t) / 2) / sincInt (ψ t / 2)) t := by
      have h1 := ((contDiff_sincInt.contDiffAt.differentiableAt one_ne_zero).hasDerivAt).comp t (hψd.div_const 2)
      simpa [Function.comp_def] using h1.log (by dsimp; linarith)
    have hd2 : HasDerivAt (fun s => Real.log (sincInt (s / 2)))
        (deriv sincInt (t / 2) * (1 / 2) / sincInt (t / 2)) t := by
      have h1 := ((contDiff_sincInt.contDiffAt.differentiableAt one_ne_zero).hasDerivAt).comp t ((hasDerivAt_id t).div_const 2)
      simpa [Function.comp_def] using h1.log (by dsimp; linarith)
    have hd3 : HasDerivAt (fun s => Real.log (quotientInt q prof a v s))
        ((∫ r in (0 : ℝ)..1, r * deriv (deriv (TMapReal q prof a)) (v + r * t)) /
          quotientInt q prof a v t) t :=
      (hQ_deriv t).log (by linarith)
    rw [((hd1.fun_sub hd2).fun_add hd3).deriv]
    have hb1 : |deriv sincInt (ψ t / 2) * (deriv (TMapReal q prof a) (v + t) / 2) /
        sincInt (ψ t / 2)| ≤ 1 / prof.eps := by
      rw [abs_div, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by linarith : 0 < sincInt (ψ t / 2))]
      have hT'le := (hTbounds (v + t)).2.1
      have hT'pos : 0 < deriv (TMapReal q prof a) (v + t) := by
        linarith [(hTbounds (v + t)).1]
      rw [abs_of_pos hT'pos]
      have hs' := abs_deriv_sincInt_le (ψ t / 2)
      have hnum : |deriv sincInt (ψ t / 2)| * (deriv (TMapReal q prof a) (v + t) / 2) ≤
          (1 / 2) * ((1 / prof.eps) / 2) := by gcongr
      calc |deriv sincInt (ψ t / 2)| * (deriv (TMapReal q prof a) (v + t) / 2) / sincInt (ψ t / 2)
          ≤ (1 / 2) * ((1 / prof.eps) / 2) / (1 / 4) := by
            have heps : 0 < prof.eps := prof.hslack
            exact div_le_div₀ (by positivity) hnum (by norm_num) hsinc1_pos
        _ = 1 / prof.eps := by ring
    have hb2 : |deriv sincInt (t / 2) * (1 / 2) / sincInt (t / 2)| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (by linarith : 0 < sincInt (t / 2))]
      have hs' := abs_deriv_sincInt_le (t / 2)
      calc |deriv sincInt (t / 2)| * (1 / 2) / sincInt (t / 2)
          ≤ (1 / 2) * (1 / 2) / (1 / 4) :=
            div_le_div₀ (by norm_num) (by linarith) (by norm_num) hsinc2_pos
        _ = 1 := by norm_num
    have hb3 : |(∫ r in (0 : ℝ)..1, r * deriv (deriv (TMapReal q prof a)) (v + r * t)) /
        quotientInt q prof a v t| ≤ M1 q prof / prof.eps ^ 3 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < quotientInt q prof a v t)]
      have hint_le : |∫ r in (0 : ℝ)..1, r * deriv (deriv (TMapReal q prof a)) (v + r * t)| ≤
          (1 / 2) * (M1 q prof / prof.eps ^ 3) := by
        have h1 : ‖∫ r in (0 : ℝ)..1, r * deriv (deriv (TMapReal q prof a)) (v + r * t)‖ ≤
            ∫ r in (0 : ℝ)..1, r * (M1 q prof / prof.eps ^ 3) := by
          refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
          refine intervalIntegral.integral_mono_on (by norm_num)
            ((by fun_prop : Continuous fun r : ℝ => ‖r * deriv (deriv (TMapReal q prof a)) (v + r * t)‖).intervalIntegrable 0 1)
            ((continuous_id.mul continuous_const).intervalIntegrable 0 1) fun r hr => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr.1]
          exact mul_le_mul_of_nonneg_left (hTbounds _).2.2 hr.1
        have h2 : ∫ r in (0 : ℝ)..1, r * (M1 q prof / prof.eps ^ 3) =
            (1 / 2) * (M1 q prof / prof.eps ^ 3) := by
          rw [intervalIntegral.integral_mul_const, integral_id]; norm_num
        rw [Real.norm_eq_abs] at h1; linarith
      have hM0 : 0 ≤ M1 q prof / prof.eps ^ 3 := div_nonneg (M1_nonneg hq prof) (pow_nonneg prof.hslack.le 3)
      calc |∫ r in (0 : ℝ)..1, r * deriv (deriv (TMapReal q prof a)) (v + r * t)| / quotientInt q prof a v t
          ≤ (1 / 2) * (M1 q prof / prof.eps ^ 3) / (1 / 2) :=
            div_le_div₀ (by positivity) hint_le (by norm_num) hQ_pos
        _ = M1 q prof / prof.eps ^ 3 := by ring
    have htri : |deriv sincInt (ψ t / 2) * (deriv (TMapReal q prof a) (v + t) / 2) / sincInt (ψ t / 2) -
        deriv sincInt (t / 2) * (1 / 2) / sincInt (t / 2) +
        (∫ r in (0 : ℝ)..1, r * deriv (deriv (TMapReal q prof a)) (v + r * t)) / quotientInt q prof a v t| ≤
        1 / prof.eps + 1 + M1 q prof / prof.eps ^ 3 := by
      calc _ ≤ |deriv sincInt (ψ t / 2) * (deriv (TMapReal q prof a) (v + t) / 2) / sincInt (ψ t / 2) -
          deriv sincInt (t / 2) * (1 / 2) / sincInt (t / 2)| +
          |(∫ r in (0 : ℝ)..1, r * deriv (deriv (TMapReal q prof a)) (v + r * t)) / quotientInt q prof a v t| :=
            abs_add_le _ _
        _ ≤ |deriv sincInt (ψ t / 2) * (deriv (TMapReal q prof a) (v + t) / 2) / sincInt (ψ t / 2)| +
            |deriv sincInt (t / 2) * (1 / 2) / sincInt (t / 2)| +
            |(∫ r in (0 : ℝ)..1, r * deriv (deriv (TMapReal q prof a)) (v + r * t)) / quotientInt q prof a v t| := by
            linarith [abs_sub (deriv sincInt (ψ t / 2) * (deriv (TMapReal q prof a) (v + t) / 2) / sincInt (ψ t / 2))
              (deriv sincInt (t / 2) * (1 / 2) / sincInt (t / 2))]
        _ ≤ 1 / prof.eps + 1 + M1 q prof / prof.eps ^ 3 := by linarith
    exact htri.trans (le_max_right _ _)

/-- Outer region (`π/2 ≤ |t| ≤ π`) `C¹` and derivative bound for `Φ_{v,a}` at `v + t`. -/
private lemma diagKernel_outer_C1 {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (v t : ℝ)
    (ht_ge : -Real.pi ≤ t) (ht_le : t ≤ Real.pi) (hinner : Real.pi / 2 ≤ |t|) :
    ContDiffAt ℝ 1 (diagKernel q prof a v) (v + t) ∧
    |deriv (diagKernel q prof a v) (v + t)| ≤ M2 q prof := by
  have hTdiff := TMapReal_differentiableAt hq prof ha
  have hT'cont := continuous_deriv_TMapReal hq prof ha
  have hTbounds := TMapReal_deriv_bounds hq prof ha
  let ψ : ℝ → ℝ := fun s => TMapReal q prof a (v + s) - TMapReal q prof a v
  have hsin_t : Real.sin (Real.pi / 8) ≤ |Real.sin (t / 2)| := by
    have hpos_sin : ∀ y : ℝ, Real.pi / 8 ≤ y → y ≤ Real.pi / 2 → Real.sin (Real.pi / 8) ≤ Real.sin y :=
      fun y h1 h2 => Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2 h1
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at hinner
      have h1 : Real.sin (Real.pi / 8) ≤ Real.sin (t / 2) := hpos_sin (t / 2) (by linarith) (by linarith)
      exact h1.trans (le_abs_self _)
    · rw [abs_of_nonpos ht0] at hinner
      have h1 : Real.sin (Real.pi / 8) ≤ Real.sin (-t / 2) := hpos_sin (-t / 2) (by linarith) (by linarith)
      have h2 : |Real.sin (t / 2)| = |Real.sin (-t / 2)| := by
        rw [show -t / 2 = -(t / 2) by ring, Real.sin_neg, abs_neg]
      rw [h2]; exact h1.trans (le_abs_self _)
  have hsin_ψt : Real.sin (Real.pi / 16) ≤ |Real.sin (ψ t / 2)| := by
    have htb := TMapReal_sub_bounds hq prof ha v t
    have hsin_range : ∀ y : ℝ, Real.pi / 16 ≤ y → y ≤ 3 * Real.pi / 4 →
        Real.sin (Real.pi / 16) ≤ Real.sin y := by
      intro y h1 h2
      by_cases hy : y ≤ Real.pi / 2
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy h1
      · push_neg at hy
        rw [← Real.sin_pi_sub y]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith) (by linarith)
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at hinner
      have ⟨h1, h2⟩ := htb.1 (by linarith [Real.pi_pos]) ht_le
      exact (hsin_range (ψ t / 2) (by linarith) (by linarith)).trans (le_abs_self _)
    · rw [abs_of_nonpos ht0] at hinner
      have ⟨h1, h2⟩ := htb.2 ht_ge (by linarith [Real.pi_pos])
      have h3 : |Real.sin (ψ t / 2)| = |Real.sin (-(ψ t / 2))| := by rw [Real.sin_neg, abs_neg]
      rw [h3]
      exact (hsin_range (-(ψ t / 2)) (by linarith) (by linarith)).trans (le_abs_self _)
  have hsin8_pos : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin16_pos : 0 < Real.sin (Real.pi / 16) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_t_ne : Real.sin (t / 2) ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hsin_t; linarith
  have hsin_ψt_ne : Real.sin (ψ t / 2) ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hsin_ψt; linarith
  let g_out : ℝ → ℝ := fun x =>
    Real.log (Real.sin ((TMapReal q prof a x - TMapReal q prof a v) / 2)) -
    Real.log (Real.sin ((x - v) / 2))
  have hev_out' : diagKernel q prof a v =ᶠ[𝓝 (v + t)] g_out := by
    have hcont1 : ContinuousAt (fun x : ℝ => Real.sin ((x - v) / 2)) (v + t) := by fun_prop
    have hcont2 : ContinuousAt (fun x : ℝ => Real.sin ((TMapReal q prof a x - TMapReal q prof a v) / 2)) (v + t) := by
      have hTc : Continuous (TMapReal q prof a) := continuous_iff_continuousAt.mpr fun x => (hTdiff x).continuousAt
      exact (Real.continuous_sin.comp (((hTc.sub continuous_const).div_const 2))).continuousAt
    have hnhds1 : ∀ᶠ x in 𝓝 (v + t), Real.sin ((x - v) / 2) ≠ 0 :=
      hcont1.eventually_ne (by simpa [add_sub_cancel_left] using hsin_t_ne)
    have hnhds2 : ∀ᶠ x in 𝓝 (v + t), Real.sin ((TMapReal q prof a x - TMapReal q prof a v) / 2) ≠ 0 :=
      hcont2.eventually_ne (by simpa [ψ] using hsin_ψt_ne)
    refine (hnhds1.and hnhds2).mono fun x ⟨hx1, hx2⟩ => ?_
    have hexp_ne : Complex.exp (Complex.I * (v : ℂ)) ≠ Complex.exp (Complex.I * (x : ℂ)) := by
      intro heq
      have hnorm := norm_exp_I_sub_exp_I v x
      rw [heq, sub_self, norm_zero] at hnorm
      have hsub : (v - x) / 2 = -((x - v) / 2) := by ring
      rw [hsub, Real.sin_neg, abs_neg] at hnorm
      exact hx1 (abs_eq_zero.mp (by linarith))
    unfold diagKernel
    rw [if_neg hexp_ne, norm_exp_I_sub_exp_I, norm_exp_I_sub_exp_I]
    have hsub1 : (TMapReal q prof a v - TMapReal q prof a x) / 2 =
        -((TMapReal q prof a x - TMapReal q prof a v) / 2) := by ring
    have hsub2 : (v - x) / 2 = -((x - v) / 2) := by ring
    rw [hsub1, hsub2, Real.sin_neg, Real.sin_neg, abs_neg, abs_neg,
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_div (abs_ne_zero.mpr hx2) (abs_ne_zero.mpr hx1),
      Real.log_abs, Real.log_abs]
  have hTc1 : ContDiff ℝ 1 (TMapReal q prof a) := contDiff_one_iff_deriv.mpr ⟨hTdiff, hT'cont⟩
  have hg_out_c1 : ContDiffAt ℝ 1 g_out (v + t) := by
    have h1 : ContDiffAt ℝ 1 (fun x => Real.sin ((TMapReal q prof a x - TMapReal q prof a v) / 2)) (v + t) :=
      Real.contDiff_sin.contDiffAt.comp _ ((hTc1.contDiffAt.sub contDiffAt_const).div_const 2)
    have h2 : ContDiffAt ℝ 1 (fun x => Real.sin ((x - v) / 2)) (v + t) :=
      Real.contDiff_sin.contDiffAt.comp _ ((contDiffAt_id.sub contDiffAt_const).div_const 2)
    exact (h1.log (by simpa [ψ] using hsin_ψt_ne)).sub (h2.log (by simpa [add_sub_cancel_left] using hsin_t_ne))
  constructor
  · exact hg_out_c1.congr_of_eventuallyEq hev_out'
  · rw [hev_out'.deriv_eq]
    have hd1 : HasDerivAt (fun x => Real.log (Real.sin ((TMapReal q prof a x - TMapReal q prof a v) / 2)))
        (Real.cos (ψ t / 2) * (deriv (TMapReal q prof a) (v + t) / 2) / Real.sin (ψ t / 2)) (v + t) := by
      have h1 : HasDerivAt (fun x => (TMapReal q prof a x - TMapReal q prof a v) / 2)
          (deriv (TMapReal q prof a) (v + t) / 2) (v + t) :=
        ((hTdiff (v + t)).hasDerivAt.sub_const _).div_const 2
      have h2 := (Real.hasDerivAt_sin _).comp (v + t) h1
      have h3 := h2.log (by simpa [ψ] using hsin_ψt_ne)
      simpa [ψ] using h3
    have hd2 : HasDerivAt (fun x => Real.log (Real.sin ((x - v) / 2)))
        (Real.cos (t / 2) * (1 / 2) / Real.sin (t / 2)) (v + t) := by
      have h1 : HasDerivAt (fun x => (x - v) / 2) (1 / 2) (v + t) :=
        ((hasDerivAt_id (v + t)).sub_const v).div_const 2
      have h2 := (Real.hasDerivAt_sin _).comp (v + t) h1
      have h3 := h2.log (by simpa [add_sub_cancel_left] using hsin_t_ne)
      simpa [add_sub_cancel_left] using h3
    rw [(hd1.fun_sub hd2).deriv]
    have hb1 : |Real.cos (ψ t / 2) * (deriv (TMapReal q prof a) (v + t) / 2) / Real.sin (ψ t / 2)| ≤
        1 / (2 * prof.eps * Real.sin (Real.pi / 16)) := by
      rw [abs_div, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hT'pos : 0 < deriv (TMapReal q prof a) (v + t) := by
        linarith [(hTbounds (v + t)).1]
      rw [abs_of_pos hT'pos]
      have hnum : |Real.cos (ψ t / 2)| * (deriv (TMapReal q prof a) (v + t) / 2) ≤ (1 / prof.eps) / 2 := by
        calc |Real.cos (ψ t / 2)| * (deriv (TMapReal q prof a) (v + t) / 2)
            ≤ 1 * (deriv (TMapReal q prof a) (v + t) / 2) :=
              mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
          _ ≤ (1 / prof.eps) / 2 := by linarith [(hTbounds (v + t)).2.1]
      have heps : 0 < prof.eps := prof.hslack
      calc |Real.cos (ψ t / 2)| * (deriv (TMapReal q prof a) (v + t) / 2) / |Real.sin (ψ t / 2)|
          ≤ ((1 / prof.eps) / 2) / Real.sin (Real.pi / 16) :=
            div_le_div₀ (by positivity) hnum hsin16_pos hsin_ψt
        _ = 1 / (2 * prof.eps * Real.sin (Real.pi / 16)) := by ring
    have hb2 : |Real.cos (t / 2) * (1 / 2) / Real.sin (t / 2)| ≤ 1 / (2 * Real.sin (Real.pi / 8)) := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hnum : |Real.cos (t / 2)| * (1 / 2) ≤ 1 / 2 := by
        nlinarith [Real.abs_cos_le_one (t / 2)]
      calc |Real.cos (t / 2)| * (1 / 2) / |Real.sin (t / 2)|
          ≤ (1 / 2) / Real.sin (Real.pi / 8) := div_le_div₀ (by norm_num) hnum hsin8_pos hsin_t
        _ = 1 / (2 * Real.sin (Real.pi / 8)) := by ring
    have htri := abs_sub
      (Real.cos (ψ t / 2) * (deriv (TMapReal q prof a) (v + t) / 2) / Real.sin (ψ t / 2))
      (Real.cos (t / 2) * (1 / 2) / Real.sin (t / 2))
    exact (by linarith : _ ≤ 1 / (2 * prof.eps * Real.sin (Real.pi / 16)) +
      1 / (2 * Real.sin (Real.pi / 8))).trans (le_max_left _ _)

/-- **Lemma 4(1) (`lem:diag-kernel`, Uniform `C¹` Bound of the Diagonal Kernel):**
For every `a ∈ 𝒦` and `v ∈ ℝ`, `Φ_{v,a}` is `2π`-periodic and `C¹` on `ℝ`, with
`|∂_u Φ_{v,a}(u)| ≤ M₂(q, b)` uniformly in `a, v, u`. -/
theorem lemma_diag_kernel_C1 {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (v : ℝ) :
    Function.Periodic (diagKernel q prof a v) (2 * Real.pi) ∧
    ContDiff ℝ 1 (diagKernel q prof a v) ∧
    ∀ u : ℝ, |deriv (diagKernel q prof a v) u| ≤ M2 q prof := by
  have hper : Function.Periodic (diagKernel q prof a v) (2 * Real.pi) :=
    diagKernel_periodic hq prof ha v
  have hloc : ∀ u : ℝ,
      ContDiffAt ℝ 1 (diagKernel q prof a v) u ∧
      |deriv (diagKernel q prof a v) u| ≤ M2 q prof := by
    intro u
    set k : ℤ := ⌊(u - v + Real.pi) / (2 * Real.pi)⌋
    set t : ℝ := u - v - (k : ℝ) * (2 * Real.pi)
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have ht_ge : -Real.pi ≤ t := by
      have hfl := Int.floor_le ((u - v + Real.pi) / (2 * Real.pi))
      have hmul : (k : ℝ) * (2 * Real.pi) ≤ u - v + Real.pi := by
        rwa [le_div_iff₀ h2pi_pos] at hfl
      linarith
    have ht_le : t ≤ Real.pi := by
      have hfl := Int.lt_floor_add_one ((u - v + Real.pi) / (2 * Real.pi))
      have hmul : u - v + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) := by
        rwa [div_lt_iff₀ h2pi_pos] at hfl
      linarith
    have hshift : diagKernel q prof a v =
        fun x => diagKernel q prof a v (x - (k : ℝ) * (2 * Real.pi)) := by
      ext x
      have := diagKernel_add_int_mul_two_pi hq prof ha v (x - (k : ℝ) * (2 * Real.pi)) k
      have harg : x - (k : ℝ) * (2 * Real.pi) + (k : ℝ) * (2 * Real.pi) = x := by ring
      rwa [harg] at this
    have hu_eq : u - (k : ℝ) * (2 * Real.pi) = v + t := by simp [t]; ring
    have hvt : ContDiffAt ℝ 1 (diagKernel q prof a v) (v + t) ∧
        |deriv (diagKernel q prof a v) (v + t)| ≤ M2 q prof := by
      by_cases hinner : |t| < Real.pi / 2
      · exact diagKernel_inner_C1 hq prof ha v t ht_ge ht_le hinner
      · exact diagKernel_outer_C1 hq prof ha v t ht_ge ht_le (not_lt.mp hinner)
    constructor
    · rw [hshift]
      have hvt1 : ContDiffAt ℝ 1 (diagKernel q prof a v) (u - (k : ℝ) * (2 * Real.pi)) :=
        hu_eq ▸ hvt.1
      exact hvt1.comp u (contDiffAt_id.sub contDiffAt_const)
    · have hdeq : deriv (diagKernel q prof a v) u = deriv (diagKernel q prof a v) (v + t) := by
        conv_lhs => rw [hshift]
        have hd : HasDerivAt (fun x => diagKernel q prof a v (x - (k : ℝ) * (2 * Real.pi)))
            (deriv (diagKernel q prof a v) (v + t)) u := by
          have h1 : HasDerivAt (fun x : ℝ => x - (k : ℝ) * (2 * Real.pi)) 1 u :=
            (hasDerivAt_id u).sub_const _
          have h2 := (hvt.1.differentiableAt one_ne_zero).hasDerivAt
          rw [← hu_eq] at h2
          simpa [Function.comp_def, hu_eq] using h2.comp u h1
        exact hd.deriv
      rw [hdeq]; exact hvt.2
  exact ⟨hper, contDiff_iff_contDiffAt.mpr fun u => (hloc u).1, fun u => (hloc u).2⟩

/-! ### Lemma 4(2) (`lem:diag-kernel`, Angular Mean Identity) -/

/-- Elementary domination inequality: for `A ≥ 0` and `B, C > 0`,
`|log ((A + B) / (A + C))| ≤ |log (B / C)|`. -/
private lemma abs_log_add_div_add_le {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 < C) :
    |Real.log ((A + B) / (A + C))| ≤ |Real.log (B / C)| := by
  have hAC : 0 < A + C := by linarith
  have hAB : 0 < A + B := by linarith
  rcases le_total B C with hBC | hCB
  · have h1 : B / C ≤ (A + B) / (A + C) := by
      rw [div_le_div_iff₀ hC hAC]; nlinarith
    have h2 : (A + B) / (A + C) ≤ 1 := by
      rw [div_le_one hAC]; linarith
    have hlog1 : Real.log (B / C) ≤ Real.log ((A + B) / (A + C)) :=
      Real.log_le_log (div_pos hB hC) h1
    have hlog2 : Real.log ((A + B) / (A + C)) ≤ 0 :=
      Real.log_nonpos (div_pos hAB hAC).le h2
    rw [abs_of_nonpos hlog2, abs_of_nonpos (hlog1.trans hlog2)]
    linarith
  · have h1 : 1 ≤ (A + B) / (A + C) := by
      rw [one_le_div hAC]; linarith
    have h2 : (A + B) / (A + C) ≤ B / C := by
      rw [div_le_div_iff₀ hAC hC]; nlinarith
    have hlog1 : 0 ≤ Real.log ((A + B) / (A + C)) := Real.log_nonneg h1
    have hlog2 : Real.log ((A + B) / (A + C)) ≤ Real.log (B / C) :=
      Real.log_le_log (div_pos hAB hAC) h2
    rw [abs_of_nonneg hlog1, abs_of_nonneg (hlog1.trans hlog2)]
    exact hlog2

/-- `‖e^{iα} - τ e^{iβ}‖² = (1 - τ)² + 4 τ sin²((β - α)/2)`. -/
private lemma norm_sq_exp_I_sub_mul_exp_I (α β τ : ℝ) :
    ‖Complex.exp (Complex.I * (α : ℂ)) - (τ : ℂ) * Complex.exp (Complex.I * (β : ℂ))‖ ^ 2 =
      (1 - τ) ^ 2 + 4 * τ * Real.sin ((β - α) / 2) ^ 2 := by
  have hfac : Complex.exp (Complex.I * (α : ℂ)) - (τ : ℂ) * Complex.exp (Complex.I * (β : ℂ)) =
      Complex.exp (Complex.I * (α : ℂ)) * (1 - (τ : ℂ) * Complex.exp (Complex.I * ((β - α : ℝ) : ℂ))) := by
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm (Complex.exp (Complex.I * (α : ℂ))) (τ : ℂ),
      mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hfac, norm_mul, mul_comm Complex.I (α : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hexp : Complex.exp (Complex.I * ((β - α : ℝ) : ℂ)) =
      (Real.cos (β - α) : ℂ) + (Real.sin (β - α) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [hexp]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_add,
    Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im, zero_mul, mul_one, zero_sub]
  have hcs : Real.cos (β - α) ^ 2 + Real.sin (β - α) ^ 2 = 1 := Real.cos_sq_add_sin_sq (β - α)
  have hhalf : Real.cos (β - α) = 1 - 2 * Real.sin ((β - α) / 2) ^ 2 := by
    have h2 := Real.cos_two_mul ((β - α) / 2)
    have harg : 2 * ((β - α) / 2) = β - α := by ring
    rw [harg] at h2
    have hsc := Real.sin_sq_add_cos_sq ((β - α) / 2)
    linarith
  calc (1 - τ * Real.cos (β - α)) * (1 - τ * Real.cos (β - α)) +
        (-(τ * Real.sin (β - α))) * (-(τ * Real.sin (β - α)))
      = 1 - 2 * τ * Real.cos (β - α) + τ ^ 2 * (Real.cos (β - α) ^ 2 + Real.sin (β - α) ^ 2) := by ring
    _ = 1 - 2 * τ * (1 - 2 * Real.sin ((β - α) / 2) ^ 2) + τ ^ 2 * 1 := by rw [hcs, hhalf]
    _ = (1 - τ) ^ 2 + 4 * τ * Real.sin ((β - α) / 2) ^ 2 := by ring

/-- Helper: `T_a(u + 2πk) = T_a(u) + 2πk` for all `k : ℤ`. -/
lemma TMapReal_add_int_mul_two_pi {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (u : ℝ) (k : ℤ) :
    TMapReal q prof a (u + (k : ℝ) * (2 * Real.pi)) = TMapReal q prof a u + (k : ℝ) * (2 * Real.pi) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : u + ((↑n + 1 : ℤ) : ℝ) * (2 * Real.pi) = (u + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
      push_cast; ring
    rw [h1, TMapReal_add_two_pi hq prof ha, ih]; push_cast; ring
  | pred n ih =>
    have h1 : (u + ((-↑n - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi = u + ((-↑n : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    have h2 := TMapReal_add_two_pi hq prof ha (u + ((-↑n - 1 : ℤ) : ℝ) * (2 * Real.pi))
    rw [h1, ih] at h2; push_cast at h2 ⊢; linarith

/-- Helper: `F_a(T_a(u)) = u` for all `u : ℝ`. -/
lemma TMapReal_right_inv {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (u : ℝ) :
    FMap q prof.D₀ a (TMapReal q prof a u : ℂ) = (u : ℂ) := by
  have hprop := proposition_T_strip hq prof ha
  have huS : (u : ℂ) ∈ closedStrip (rhoStrip q prof) := by
    change |(u : ℂ).im| ≤ rhoStrip q prof; simp [(rhoStrip_pos hq prof).le]
  have him : (TMap q prof a (u : ℂ)).im = 0 := hprop.2.2.2.2.2.2.1 u
  have hTeq : ((TMapReal q prof a u : ℝ) : ℂ) = TMap q prof a (u : ℂ) :=
    Complex.ext (by simp [TMapReal]) (by simp [him])
  rw [hTeq]
  exact (hprop.2.2.2.1 (u : ℂ) huS).2

/-- Helper: `F_a(θ + 2πk) = F_a(θ) + 2πk` for all `k : ℤ`. -/
private lemma FMap_add_int_mul_two_pi (q D₀ : ℕ) (a : ℕ → ℝ) (θ : ℂ) (k : ℤ) :
    FMap q D₀ a (θ + (k : ℂ) * (2 * Real.pi)) = FMap q D₀ a θ + (k : ℂ) * (2 * Real.pi) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : θ + ((↑n + 1 : ℤ) : ℂ) * (2 * Real.pi) = (θ + ((n : ℤ) : ℂ) * (2 * Real.pi)) + 2 * Real.pi := by
      push_cast; ring
    rw [h1, (FMap_symmetries q D₀ a _).2.1, ih]; push_cast; ring
  | pred n ih =>
    have h1 : (θ + ((-↑n - 1 : ℤ) : ℂ) * (2 * Real.pi)) + 2 * Real.pi = θ + ((-↑n : ℤ) : ℂ) * (2 * Real.pi) := by
      push_cast; ring
    have h2 := (FMap_symmetries q D₀ a (θ + ((-↑n - 1 : ℤ) : ℂ) * (2 * Real.pi))).2.1
    rw [h1, ih] at h2; push_cast at h2 ⊢; linear_combination -h2

/-- Regularized diagonal kernel `Φ_{v,a}^{(τ)}(u)` for `τ ∈ (0, 1)`. -/
def diagKernelReg (q : ℕ) (prof : StrictInteriorProfile q) (a : ℕ → ℝ) (v τ u : ℝ) : ℝ :=
  Real.log (‖Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) -
      (τ : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a u : ℂ))‖ /
    ‖Complex.exp (Complex.I * (v : ℂ)) - (τ : ℂ) * Complex.exp (Complex.I * (u : ℂ))‖)

/-- Uniform pointwise domination `|Φ_{v,a}^{(τ)}(u)| ≤ |Φ_{v,a}(u)|` for all `τ ∈ (0, 1)` and `u ∈ ℝ`. -/
private lemma abs_diagKernelReg_le {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (v : ℝ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (u : ℝ) :
    |diagKernelReg q prof a v τ u| ≤ |diagKernel q prof a v u| := by
  by_cases hsame : Complex.exp (Complex.I * (v : ℂ)) = Complex.exp (Complex.I * (u : ℂ))
  · -- When e^{iv} = e^{iu}, u - v ∈ 2πℤ, so T_a(u) - T_a(v) ∈ 2πℤ and e^{i T_a(u)} = e^{i T_a(v)}.
    have hsin0 : Real.sin ((v - u) / 2) = 0 := by
      have hn := norm_exp_I_sub_exp_I v u
      rw [hsame, sub_self, norm_zero] at hn
      exact abs_eq_zero.mp (by linarith)
    rw [Real.sin_eq_zero_iff] at hsin0
    obtain ⟨k, hk⟩ := hsin0
    have hu_eq : u = v + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
    have hTu : TMapReal q prof a u = TMapReal q prof a v + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hu_eq]; exact TMapReal_add_int_mul_two_pi hq prof ha v (-k)
    have hTsame : Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) =
        Complex.exp (Complex.I * (TMapReal q prof a u : ℂ)) := by
      rw [hTu]; push_cast
      have harg : Complex.I * ((TMapReal q prof a v : ℂ) + (-(k : ℂ)) * (2 * Real.pi)) =
          Complex.I * (TMapReal q prof a v : ℂ) + (-(k : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hreg0 : diagKernelReg q prof a v τ u = 0 := by
      unfold diagKernelReg
      rw [← hTsame, ← hsame]
      have h1 : ‖Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) -
          (τ : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a v : ℂ))‖ = 1 - τ := by
        rw [show Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) -
            (τ : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) =
            ((1 - τ : ℝ) : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) by push_cast; ring]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
      have h2 : ‖Complex.exp (Complex.I * (v : ℂ)) - (τ : ℂ) * Complex.exp (Complex.I * (v : ℂ))‖ = 1 - τ := by
        rw [show Complex.exp (Complex.I * (v : ℂ)) - (τ : ℂ) * Complex.exp (Complex.I * (v : ℂ)) =
            ((1 - τ : ℝ) : ℂ) * Complex.exp (Complex.I * (v : ℂ)) by push_cast; ring]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [h1, h2, div_self (by linarith), Real.log_one]
    rw [hreg0, abs_zero]; exact abs_nonneg _
  · -- When e^{iv} ≠ e^{iu}, both sin((u-v)/2) ≠ 0 and sin((T_a(u) - T_a(v))/2) ≠ 0.
    have hden_pos : 0 < ‖Complex.exp (Complex.I * (v : ℂ)) - Complex.exp (Complex.I * (u : ℂ))‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hsame)
    have hsin_u_ne : Real.sin ((u - v) / 2) ≠ 0 := by
      intro h0
      have hn := norm_exp_I_sub_exp_I v u
      have hsub : (v - u) / 2 = -((u - v) / 2) := by ring
      rw [hsub, Real.sin_neg, abs_neg, h0, abs_zero, mul_zero] at hn
      linarith
    have hTne : Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) ≠
        Complex.exp (Complex.I * (TMapReal q prof a u : ℂ)) := by
      intro heq
      have hsinT : Real.sin ((TMapReal q prof a v - TMapReal q prof a u) / 2) = 0 := by
        have hn := norm_exp_I_sub_exp_I (TMapReal q prof a v) (TMapReal q prof a u)
        rw [heq, sub_self, norm_zero] at hn
        exact abs_eq_zero.mp (by linarith)
      rw [Real.sin_eq_zero_iff] at hsinT
      obtain ⟨k, hk⟩ := hsinT
      have hTu : TMapReal q prof a u = TMapReal q prof a v + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; linarith
      have hprop := proposition_T_strip hq prof ha
      have hFu : (FMap q prof.D₀ a (TMapReal q prof a u : ℂ)).re = u := by
        have h := TMapReal_right_inv hq prof ha u
        exact congrArg Complex.re h
      have hFv : (FMap q prof.D₀ a (TMapReal q prof a v : ℂ)).re = v := by
        have h := TMapReal_right_inv hq prof ha v
        exact congrArg Complex.re h
      have hFshift : FMap q prof.D₀ a ((TMapReal q prof a v + ((-k : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
          FMap q prof.D₀ a (TMapReal q prof a v : ℂ) + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        simpa using FMap_add_int_mul_two_pi q prof.D₀ a (TMapReal q prof a v : ℂ) (-k)
      have hu_eq : u = v + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [← hFu, hTu, hFshift]; simp [hFv]
      apply hsame
      rw [hu_eq]; push_cast
      have harg : Complex.I * ((v : ℂ) + (-(k : ℂ)) * (2 * Real.pi)) =
          Complex.I * (v : ℂ) + (-(k : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hsin_T_ne : Real.sin ((TMapReal q prof a u - TMapReal q prof a v) / 2) ≠ 0 := by
      intro h0
      have hn := norm_exp_I_sub_exp_I (TMapReal q prof a v) (TMapReal q prof a u)
      have hsub : (TMapReal q prof a v - TMapReal q prof a u) / 2 =
          -((TMapReal q prof a u - TMapReal q prof a v) / 2) := by ring
      rw [hsub, Real.sin_neg, abs_neg, h0, abs_zero, mul_zero] at hn
      exact hTne (sub_eq_zero.mp (norm_eq_zero.mp hn))
    set A : ℝ := (1 - τ) ^ 2
    set B : ℝ := 4 * τ * Real.sin ((TMapReal q prof a u - TMapReal q prof a v) / 2) ^ 2
    set C : ℝ := 4 * τ * Real.sin ((u - v) / 2) ^ 2
    have hA : 0 ≤ A := sq_nonneg _
    have hB : 0 < B := mul_pos (mul_pos (by norm_num) hτ0) (sq_pos_of_ne_zero hsin_T_ne)
    have hC : 0 < C := mul_pos (mul_pos (by norm_num) hτ0) (sq_pos_of_ne_zero hsin_u_ne)
    have hreg_sq : diagKernelReg q prof a v τ u = (1 / 2) * Real.log ((A + B) / (A + C)) := by
      unfold diagKernelReg
      have hnum_pos : 0 < ‖Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) -
          (τ : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a u : ℂ))‖ := by
        have hsq := norm_sq_exp_I_sub_mul_exp_I (TMapReal q prof a v) (TMapReal q prof a u) τ
        have : 0 < ‖Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) -
            (τ : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a u : ℂ))‖ ^ 2 := by
          rw [hsq]; linarith
        exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0] at this; norm_num at this)
      have hden_pos' : 0 < ‖Complex.exp (Complex.I * (v : ℂ)) -
          (τ : ℂ) * Complex.exp (Complex.I * (u : ℂ))‖ := by
        have hsq := norm_sq_exp_I_sub_mul_exp_I v u τ
        have : 0 < ‖Complex.exp (Complex.I * (v : ℂ)) -
            (τ : ℂ) * Complex.exp (Complex.I * (u : ℂ))‖ ^ 2 := by
          rw [hsq]; linarith
        exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0] at this; norm_num at this)
      have hsq_eq : (‖Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) -
          (τ : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a u : ℂ))‖ /
          ‖Complex.exp (Complex.I * (v : ℂ)) - (τ : ℂ) * Complex.exp (Complex.I * (u : ℂ))‖) ^ 2 =
          (A + B) / (A + C) := by
        rw [div_pow, norm_sq_exp_I_sub_mul_exp_I, norm_sq_exp_I_sub_mul_exp_I]
      rw [← hsq_eq, Real.log_pow]; push_cast; ring
    have hdiag_sq : diagKernel q prof a v u = (1 / 2) * Real.log (B / C) := by
      unfold diagKernel
      rw [if_neg hsame]
      have hsq_eq : (‖Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) -
          Complex.exp (Complex.I * (TMapReal q prof a u : ℂ))‖ /
          ‖Complex.exp (Complex.I * (v : ℂ)) - Complex.exp (Complex.I * (u : ℂ))‖) ^ 2 = B / C := by
        rw [div_pow, norm_exp_I_sub_exp_I, norm_exp_I_sub_exp_I]
        have h1 : (TMapReal q prof a v - TMapReal q prof a u) / 2 =
            -((TMapReal q prof a u - TMapReal q prof a v) / 2) := by ring
        have h2 : (v - u) / 2 = -((u - v) / 2) := by ring
        rw [h1, h2, Real.sin_neg, Real.sin_neg, abs_neg, abs_neg, mul_pow, mul_pow, sq_abs, sq_abs]
        have hτne : τ ≠ 0 := hτ0.ne'
        simp only [B, C]; field_simp [hτne]
      rw [← hsq_eq, Real.log_pow]; push_cast; ring
    rw [hreg_sq, hdiag_sq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left (abs_log_add_div_add_le hA hB hC) (by norm_num)

/-- Fourier cosine expansion of `log ‖1 - τ e^{ix}‖` for `0 ≤ τ < 1`. -/
private lemma real_log_norm_one_sub_exp_I {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (x : ℝ) :
    Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * (x : ℂ))‖ =
      - ∑' n : ℕ, (τ ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * Real.cos (((n + 1 : ℕ) : ℝ) * x) := by
  set z : ℂ := (τ : ℂ) * Complex.exp (Complex.I * (x : ℂ))
  have hz_norm : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ0,
      mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hτ1
  have h1z_ne : 1 - z ≠ 0 := by
    intro h0
    have h1 : ‖z‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    linarith
  have hsum := Complex.hasSum_taylorSeries_neg_log' hz_norm
  have hre := Complex.reCLM.hasSum hsum
  have hre_lhs : Complex.reCLM (-Complex.log (1 - z)) = -Real.log ‖1 - z‖ := by
    change (-Complex.log (1 - z)).re = -Real.log ‖1 - z‖
    rw [Complex.neg_re, Complex.log_re]
  rw [hre_lhs] at hre
  have hterm : ∀ n : ℕ, Complex.reCLM (z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) =
      (τ ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * Real.cos (((n + 1 : ℕ) : ℝ) * x) := by
    intro n
    have hpow : z ^ (n + 1) = ((τ ^ (n + 1) : ℝ) : ℂ) * Complex.exp (Complex.I * ((((n + 1 : ℕ) : ℝ) * x : ℝ) : ℂ)) := by
      simp only [z, mul_pow, ← Complex.exp_nat_mul]
      push_cast; congr 2; ring
    rw [hpow]
    have hexp : Complex.exp (Complex.I * ((((n + 1 : ℕ) : ℝ) * x : ℝ) : ℂ)) =
        (Real.cos (((n + 1 : ℕ) : ℝ) * x) : ℂ) + (Real.sin (((n + 1 : ℕ) : ℝ) * x) : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hexp]
    change (((τ ^ (n + 1) : ℝ) : ℂ) * ((Real.cos (((n + 1 : ℕ) : ℝ) * x) : ℂ) +
      (Real.sin (((n + 1 : ℕ) : ℝ) * x) : ℂ) * Complex.I) / (((n + 1 : ℕ) : ℝ) : ℂ)).re = _
    rw [mul_div_right_comm, ← Complex.ofReal_div, Complex.re_ofReal_mul,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]
    ring
  have htsum := hre.tsum_eq
  have htsum' : ∑' n : ℕ, (τ ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * Real.cos (((n + 1 : ℕ) : ℝ) * x) =
      -Real.log ‖1 - z‖ := by
    rw [← htsum]; refine tsum_congr fun n => ?_; simpa [Nat.cast_add, Nat.cast_one] using (hterm n).symm
  linarith

/-- `∫₀^{2π} cos(m(x - c)) dx = 0` for `m : ℕ`, `m ≥ 1`. -/
private lemma integral_cos_nat_mul_sub_zero {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * (x - c)) = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => Real.sin ((m : ℝ) * (t - c)) / (m : ℝ))
        (Real.cos ((m : ℝ) * (x - c))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (m : ℝ) * (t - c)) (m : ℝ) x := by
      simpa using ((hasDerivAt_id x).sub_const c).const_mul (m : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => Real.sin ((m : ℝ) * (t - c)))
        (Real.cos ((m : ℝ) * (x - c)) * (m : ℝ)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin ((m : ℝ) * (x - c))).comp x h1
    have h3 := h2.div_const (m : ℝ)
    rwa [mul_div_cancel_right₀ _ hm_ne] at h3
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _)
  rw [hftc]
  have hper : Real.sin ((m : ℝ) * (2 * Real.pi - c)) = Real.sin ((m : ℝ) * (0 - c)) := by
    have harg : (m : ℝ) * (2 * Real.pi - c) = (m : ℝ) * (0 - c) + (m : ℕ) * (2 * Real.pi) := by ring
    rw [harg, Real.sin_add_nat_mul_two_pi]
  rw [hper, sub_self]

/-- Cosine orthogonality on `[0, 2π]`: for `m, r ≥ 1`,
`∫₀^{2π} cos(m(φ - θ)) cos(r φ) dφ = if m = r then π cos(m θ) else 0`. -/
private lemma integral_cos_sub_mul_cos {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * (φ - θ)) * Real.cos ((r : ℝ) * φ) =
      if m = r then Real.pi * Real.cos ((m : ℝ) * θ) else 0 := by
  have hprod : ∀ φ : ℝ, Real.cos ((m : ℝ) * (φ - θ)) * Real.cos ((r : ℝ) * φ) =
      (1 / 2) * Real.cos ((m : ℝ) * (φ - θ) - (r : ℝ) * φ) +
      (1 / 2) * Real.cos ((m : ℝ) * (φ - θ) + (r : ℝ) * φ) := by
    intro φ
    linarith [Real.cos_add ((m : ℝ) * (φ - θ)) ((r : ℝ) * φ),
      Real.cos_sub ((m : ℝ) * (φ - θ)) ((r : ℝ) * φ)]
  simp_rw [hprod]
  have hc1 : IntervalIntegrable (fun φ : ℝ => (1 / 2) * Real.cos ((m : ℝ) * (φ - θ) - (r : ℝ) * φ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun φ : ℝ => (1 / 2) * Real.cos ((m : ℝ) * (φ - θ) + (r : ℝ) * φ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hsum_zero : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * (φ - θ) + (r : ℝ) * φ) = 0 := by
    have hrew : ∀ φ : ℝ, (m : ℝ) * (φ - θ) + (r : ℝ) * φ =
        (((m + r : ℕ) : ℝ)) * (φ - (m : ℝ) * θ / ((m + r : ℕ) : ℝ)) := by
      intro φ
      have hmr : ((m + r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hmr]; ring
    simp_rw [hrew]
    exact integral_cos_nat_mul_sub_zero (by omega) _
  rw [hsum_zero, mul_zero, add_zero]
  by_cases hmr : m = r
  · subst hmr
    rw [if_pos rfl]
    have hconst : ∀ φ : ℝ, Real.cos ((m : ℝ) * (φ - θ) - (m : ℝ) * φ) = Real.cos ((m : ℝ) * θ) := by
      intro φ
      have harg : (m : ℝ) * (φ - θ) - (m : ℝ) * φ = -((m : ℝ) * θ) := by ring
      rw [harg, Real.cos_neg]
    simp_rw [hconst]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  · rw [if_neg hmr]
    suffices h0 : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * (φ - θ) - (r : ℝ) * φ) = 0 by
      rw [h0, mul_zero]
    rcases lt_or_gt_of_ne hmr with hlt | hgt
    · have hrew : ∀ φ : ℝ, Real.cos ((m : ℝ) * (φ - θ) - (r : ℝ) * φ) =
          Real.cos (((r - m : ℕ) : ℝ) * (φ - (-(m : ℝ) * θ) / ((r - m : ℕ) : ℝ))) := by
        intro φ
        have hne : ((r - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsub : ((r - m : ℕ) : ℝ) = (r : ℝ) - (m : ℝ) := Nat.cast_sub hlt.le
        rw [hsub] at hne
        rw [← Real.cos_neg]
        congr 1; rw [hsub]; field_simp [hne]; ring
      simp_rw [hrew]
      exact integral_cos_nat_mul_sub_zero (by omega) _
    · have hrew : ∀ φ : ℝ, Real.cos ((m : ℝ) * (φ - θ) - (r : ℝ) * φ) =
          Real.cos (((m - r : ℕ) : ℝ) * (φ - (m : ℝ) * θ / ((m - r : ℕ) : ℝ))) := by
        intro φ
        have hne : ((m - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsub : ((m - r : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub hgt.le
        rw [hsub] at hne
        congr 1; rw [hsub]; field_simp [hne]; ring
      simp_rw [hrew]
      exact integral_cos_nat_mul_sub_zero (by omega) _

/-- Uniformly dominated term-by-term interval integration of a `tsum`. -/
private lemma intervalIntegral_tsum_of_norm_le {a b : ℝ} {f : ℕ → ℝ → ℝ} {g : ℕ → ℝ}
    (hf_cont : ∀ n, Continuous (f n))
    (hg_nonneg : ∀ n, 0 ≤ g n)
    (hg_sum : Summable g)
    (hbound : ∀ n x, ‖f n x‖ ≤ g n) :
    ∫ x in a..b, (∑' n : ℕ, f n x) = ∑' n : ℕ, ∫ x in a..b, f n x := by
  let F : ℕ → ℝ → ℝ := fun N x => ∑ n ∈ Finset.range N, f n x
  have hF_meas : ∀ N, MeasureTheory.AEStronglyMeasurable (F N) (MeasureTheory.volume.restrict (Set.uIoc a b)) := by
    intro N
    have hcont : Continuous (F N) := by
      unfold F
      induction N with
      | zero => simp; exact continuous_const
      | succ k ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add (hf_cont k)
    exact hcont.aestronglyMeasurable
  have hF_bound : ∀ᶠ N in Filter.atTop, ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc a b → ‖F N x‖ ≤ ∑' n, g n :=
    Filter.Eventually.of_forall fun N => ae_of_all _ fun x _ => by
      calc ‖F N x‖ ≤ ∑ n ∈ Finset.range N, ‖f n x‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.range N, g n := Finset.sum_le_sum fun n _ => hbound n x
        _ ≤ ∑' n, g n := hg_sum.sum_le_tsum (Finset.range N) (fun n _ => hg_nonneg n)
  have hF_lim : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc a b →
      Filter.Tendsto (fun N => F N x) Filter.atTop (𝓝 (∑' n, f n x)) := by
    refine ae_of_all _ fun x _ => ?_
    have hsumm_x : Summable (fun n => f n x) :=
      Summable.of_norm_bounded hg_sum (fun n => hbound n x)
    exact hsumm_x.hasSum.tendsto_sum_nat
  have htend := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ∑' n, g n)
    (Filter.Eventually.of_forall hF_meas) hF_bound
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => ∑' n, g n) MeasureTheory.volume a b)
    hF_lim
  have hF_int : ∀ N, ∫ x in a..b, F N x = ∑ n ∈ Finset.range N, ∫ x in a..b, f n x := by
    intro N
    unfold F
    induction N with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      have hcont_k : Continuous (fun x => ∑ n ∈ Finset.range k, f n x) := by
        clear ih
        induction k with
        | zero => simp; exact continuous_const
        | succ m ihm => simp only [Finset.sum_range_succ]; exact ihm.add (hf_cont m)
      rw [intervalIntegral.integral_add (hcont_k.intervalIntegrable a b) ((hf_cont k).intervalIntegrable a b), ih]
  simp_rw [hF_int] at htend
  have hsumm_int : Summable (fun n => ∫ x in a..b, f n x) := by
    refine Summable.of_norm_bounded (hg_sum.mul_left |b - a|) fun n => ?_
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := g n)
      (a := a) (b := b) (f := f n) (fun x _ => hbound n x)
    linarith [mul_comm (g n) |b - a|]
  exact tendsto_nhds_unique htend hsumm_int.hasSum.tendsto_sum_nat

/-- `∫₀^{2π} log ‖1 - τ e^{i(φ - θ)}‖ dφ = 0` for `0 ≤ τ < 1`. -/
private lemma integral_log_norm_one_sub_zero {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ = 0 := by
  simp_rw [real_log_norm_one_sub_exp_I hτ0 hτ1]
  rw [intervalIntegral.integral_neg]
  have htsum := intervalIntegral_tsum_of_norm_le (a := 0) (b := 2 * Real.pi)
    (f := fun n (φ : ℝ) => (τ ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * Real.cos (((n + 1 : ℕ) : ℝ) * (φ - θ)))
    (g := fun n => τ ^ (n + 1))
    (fun n => by fun_prop)
    (fun n => pow_nonneg hτ0 _)
    ((summable_geometric_of_lt_one hτ0 hτ1).mul_left τ |>.congr fun n => by rw [← pow_succ'])
    (fun n φ => by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (pow_nonneg hτ0 _),
        abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
      have h1 : τ ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ≤ τ ^ (n + 1) :=
        div_le_self (pow_nonneg hτ0 _) (by exact_mod_cast Nat.succ_pos n)
      exact (mul_le_of_le_one_right (div_nonneg (pow_nonneg hτ0 _) (by positivity))
        (Real.abs_cos_le_one _)).trans h1)
  rw [htsum]
  have hzero : ∀ n : ℕ, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (τ ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * Real.cos (((n + 1 : ℕ) : ℝ) * (φ - θ)) = 0 := by
    intro n
    rw [intervalIntegral.integral_const_mul, integral_cos_nat_mul_sub_zero (Nat.succ_pos n) θ, mul_zero]
  simp_rw [hzero]
  simp

/-- `∫₀^{2π} log ‖1 - τ e^{i(φ - θ)}‖ cos(r φ) dφ = -π (τ^r / r) cos(r θ)` for `0 ≤ τ < 1`, `r ≥ 1`. -/
private lemma integral_log_norm_one_sub_mul_cos {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ * Real.cos ((r : ℝ) * φ) =
      -Real.pi * (τ ^ r / (r : ℝ)) * Real.cos ((r : ℝ) * θ) := by
  have hrew : ∀ φ : ℝ,
      Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ * Real.cos ((r : ℝ) * φ) =
      - ∑' n : ℕ, (τ ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        (Real.cos (((n + 1 : ℕ) : ℝ) * (φ - θ)) * Real.cos ((r : ℝ) * φ)) := by
    intro φ
    rw [real_log_norm_one_sub_exp_I hτ0 hτ1, neg_mul, ← tsum_mul_right]
    congr 2; ext n; ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_neg]
  have htsum := intervalIntegral_tsum_of_norm_le (a := 0) (b := 2 * Real.pi)
    (f := fun n (φ : ℝ) => (τ ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
      (Real.cos (((n + 1 : ℕ) : ℝ) * (φ - θ)) * Real.cos ((r : ℝ) * φ)))
    (g := fun n => τ ^ (n + 1))
    (fun n => by fun_prop)
    (fun n => pow_nonneg hτ0 _)
    ((summable_geometric_of_lt_one hτ0 hτ1).mul_left τ |>.congr fun n => by rw [← pow_succ'])
    (fun n φ => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_nonneg (pow_nonneg hτ0 _),
        abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
      have h1 : τ ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ≤ τ ^ (n + 1) :=
        div_le_self (pow_nonneg hτ0 _) (by exact_mod_cast Nat.succ_pos n)
      have h2 : |Real.cos (((n + 1 : ℕ) : ℝ) * (φ - θ))| * |Real.cos ((r : ℝ) * φ)| ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
              (abs_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
      exact (mul_le_of_le_one_right (div_nonneg (pow_nonneg hτ0 _) (by positivity)) h2).trans h1)
  rw [htsum]
  have hterm : ∀ n : ℕ, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (τ ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * (Real.cos (((n + 1 : ℕ) : ℝ) * (φ - θ)) * Real.cos ((r : ℝ) * φ)) =
      if n = r - 1 then Real.pi * (τ ^ r / (r : ℝ)) * Real.cos ((r : ℝ) * θ) else 0 := by
    intro n
    rw [intervalIntegral.integral_const_mul, integral_cos_sub_mul_cos (Nat.succ_pos n) hr θ]
    by_cases hnr : n = r - 1
    · have h1 : n + 1 = r := by omega
      rw [if_pos h1, if_pos hnr, show n.succ = r by omega, h1]; ring
    · have h1 : n + 1 ≠ r := by omega
      rw [if_neg h1, if_neg hnr, mul_zero]
  simp_rw [hterm]
  rw [tsum_ite_eq]; ring

/-- Exact integral of the regularized diagonal kernel for `0 < τ < 1`. -/
private lemma integral_diagKernelReg_eq {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (v : ℝ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), diagKernelReg q prof a v τ u =
      (1 / 2) * Real.log ‖HFunc prof.D₀ a
        ((τ : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) / Real.sqrt q)‖ := by
  set θ : ℝ := TMapReal q prof a v
  have hs_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by positivity)
  have hs_gt1 : 1 < Real.sqrt q := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num; exact_mod_cast (by omega : 1 < q)
  have hnorm_pos : ∀ α β : ℝ,
      0 < ‖Complex.exp (Complex.I * (α : ℂ)) - (τ : ℂ) * Complex.exp (Complex.I * (β : ℂ))‖ := by
    intro α β
    have h1 : ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖(τ : ℂ) * Complex.exp (Complex.I * (β : ℂ))‖ = τ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ0.le,
        mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
    have htri := norm_sub_norm_le (Complex.exp (Complex.I * (α : ℂ)))
      ((τ : ℂ) * Complex.exp (Complex.I * (β : ℂ)))
    linarith
  have hsplit : ∀ u : ℝ, diagKernelReg q prof a v τ u =
      Real.log ‖Complex.exp (Complex.I * (θ : ℂ)) - (τ : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a u : ℂ))‖ -
      Real.log ‖Complex.exp (Complex.I * (v : ℂ)) - (τ : ℂ) * Complex.exp (Complex.I * (u : ℂ))‖ := by
    intro u
    unfold diagKernelReg
    exact Real.log_div (hnorm_pos θ (TMapReal q prof a u)).ne' (hnorm_pos v u).ne'
  have hTcont : Continuous (TMapReal q prof a) :=
    continuous_iff_continuousAt.mpr fun x => (TMapReal_differentiableAt hq prof ha x).continuousAt
  have hc1 : Continuous (fun u : ℝ =>
      Real.log ‖Complex.exp (Complex.I * (θ : ℂ)) - (τ : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a u : ℂ))‖) :=
    (Continuous.norm (continuous_const.sub (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hTcont)))))).log
      fun u => (hnorm_pos θ (TMapReal q prof a u)).ne'
  have hc2 : Continuous (fun u : ℝ =>
      Real.log ‖Complex.exp (Complex.I * (v : ℂ)) - (τ : ℂ) * Complex.exp (Complex.I * (u : ℂ))‖) :=
    (Continuous.norm (continuous_const.sub (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))))).log
      fun u => (hnorm_pos v u).ne'
  simp_rw [hsplit]
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  -- Second integral is 0
  have hint2 : ∫ u in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖Complex.exp (Complex.I * (v : ℂ)) - (τ : ℂ) * Complex.exp (Complex.I * (u : ℂ))‖ = 0 := by
    have hnorm_eq : ∀ u : ℝ,
        ‖Complex.exp (Complex.I * (v : ℂ)) - (τ : ℂ) * Complex.exp (Complex.I * (u : ℂ))‖ =
        ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((u - v : ℝ) : ℂ))‖ := by
      intro u
      have hfac : Complex.exp (Complex.I * (v : ℂ)) - (τ : ℂ) * Complex.exp (Complex.I * (u : ℂ)) =
          Complex.exp (Complex.I * (v : ℂ)) * (1 - (τ : ℂ) * Complex.exp (Complex.I * ((u - v : ℝ) : ℂ))) := by
        rw [mul_sub, mul_one, ← mul_assoc, mul_comm (Complex.exp (Complex.I * (v : ℂ))) (τ : ℂ),
          mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hfac, norm_mul, mul_comm Complex.I (v : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
    simp_rw [hnorm_eq]
    exact integral_log_norm_one_sub_zero hτ0.le hτ1 v
  rw [hint2, sub_zero]
  -- Change of variables u = F_a(φ) on [0, 2π]
  let FReal : ℝ → ℝ := fun φ => (FMap q prof.D₀ a (φ : ℂ)).re
  have hprop := proposition_T_strip hq prof ha
  have hF0 : FReal 0 = 0 := by
    simp [FReal, (FMap_symmetries q prof.D₀ a 0).2.2.1]
  have hF2pi : FReal (2 * Real.pi) = 2 * Real.pi := by
    have h := (FMap_symmetries q prof.D₀ a 0).2.1
    rw [zero_add, (FMap_symmetries q prof.D₀ a 0).2.2.1, zero_add] at h
    have hre := congrArg Complex.re h
    simpa [FReal] using hre
  have hF_deriv : ∀ φ : ℝ, HasDerivAt FReal (fDensity q prof.D₀ a (φ : ℂ)).re φ := by
    intro φ
    have hlt : |(φ : ℂ).im| < 2 * sigma1 q := by simp [sigma1_pos hq]
    have h1 := (hasDerivAt_FMap hq prof a (θ := (φ : ℂ)) hlt).comp_ofReal
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt φ h1)
  have hF_deriv_cont : Continuous (fun φ : ℝ => (fDensity q prof.D₀ a (φ : ℂ)).re) :=
    Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun φ => by
      have hlt : |(φ : ℂ).im| < 2 * sigma1 q := by simp [sigma1_pos hq]
      exact (hasDerivAt_fDensity hq prof a hlt).continuousAt.comp Complex.continuous_ofReal.continuousAt)
  have hcov : ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖Complex.exp (Complex.I * (θ : ℂ)) - (τ : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a (FReal φ) : ℂ))‖ *
        (fDensity q prof.D₀ a (φ : ℂ)).re =
      ∫ u in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖Complex.exp (Complex.I * (θ : ℂ)) - (τ : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a u : ℂ))‖ := by
    have h := intervalIntegral.integral_comp_mul_deriv
      (g := fun u => Real.log ‖Complex.exp (Complex.I * (θ : ℂ)) -
        (τ : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a u : ℂ))‖)
      (f := FReal) (f' := fun φ => (fDensity q prof.D₀ a (φ : ℂ)).re)
      (a := 0) (b := 2 * Real.pi)
      (fun φ _ => hF_deriv φ) hF_deriv_cont.continuousOn hc1
    rw [hF0, hF2pi] at h
    simpa [mul_comm] using h
  rw [← hcov]
  -- Simplify T_a(FReal φ) = φ and ‖e^{iθ} - τ e^{iφ}‖ = ‖1 - τ e^{i(φ-θ)}‖
  have hTF : ∀ φ : ℝ, TMapReal q prof a (FReal φ) = φ := by
    intro φ
    have hreal : (FMap q prof.D₀ a (φ : ℂ)).im = 0 := by
      unfold FMap
      rw [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero, Complex.im_sum]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hsumm_c : Summable (fun k : ℕ =>
          ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
            Complex.sin ((d * (k + 1) : ℂ) * (φ : ℂ))) := by
        refine Summable.of_norm_bounded (g := fun k : ℕ => (Real.sqrt q)⁻¹ ^ (k + 1))
          ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hs_gt1)).mul_left _ |>.congr fun k => by rw [← pow_succ'])
          fun k => ?_
        rw [norm_mul, norm_div, ← Complex.ofReal_zpow, Complex.norm_real,
          Real.norm_of_nonneg (zpow_nonneg hs_pos.le _), Complex.norm_natCast]
        have hsin : ‖Complex.sin ((d * (k + 1) : ℂ) * (φ : ℂ))‖ ≤ 1 := by
          rw [show (d * (k + 1) : ℂ) * (φ : ℂ) = (((d : ℝ) * ((k + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
          exact Real.abs_sin_le_one _
        have hpow : (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℝ) ≤ (Real.sqrt q)⁻¹ ^ (k + 1) := by
          calc _ ≤ (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) :=
                div_le_self (zpow_nonneg hs_pos.le _) (by exact_mod_cast Nat.succ_pos k)
            _ ≤ (Real.sqrt q)⁻¹ ^ (k + 1) := by
                rw [show -(d * (k + 1) : ℤ) = -((d * (k + 1) : ℕ) : ℤ) by push_cast; rfl,
            zpow_neg, zpow_natCast, ← inv_pow]
                exact pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ hs_gt1).le
                  (Nat.le_mul_of_pos_left (k + 1) (by omega))
        exact (mul_le_of_le_one_right (div_nonneg (zpow_nonneg hs_pos.le _) (by positivity)) hsin).trans hpow
      rw [Complex.im_ofReal_mul]
      have him_tsum := (Complex.imCLM.hasSum hsumm_c.hasSum).tsum_eq
      change a d * Complex.imCLM _ = 0
      rw [← him_tsum]
      have hzero : ∀ k : ℕ, Complex.imCLM
          (((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
            Complex.sin ((d * (k + 1) : ℂ) * (φ : ℂ))) = 0 := by
        intro k
        change (((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
          Complex.sin ((d * (k + 1) : ℂ) * (φ : ℂ))).im = 0
        rw [← Complex.ofReal_zpow, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
          show (d * (k + 1) : ℂ) * (φ : ℂ) = (((d : ℝ) * ((k + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_sin, ← Complex.ofReal_mul, Complex.ofReal_im]
      simp_rw [hzero]; simp
    have hF_eq : ((FReal φ : ℝ) : ℂ) = FMap q prof.D₀ a (φ : ℂ) :=
      Complex.ext (by simp [FReal]) (by simp [hreal])
    have hmem : (φ : ℂ) ∈ closedStrip (sigma2 q prof / 2) := by
      change |(φ : ℂ).im| ≤ sigma2 q prof / 2; simp; linarith [sigma2_pos hq prof]
    have hFmem : FMap q prof.D₀ a (φ : ℂ) ∈ closedStrip (rhoStrip q prof) := by
      change |(FMap q prof.D₀ a (φ : ℂ)).im| ≤ rhoStrip q prof; rw [hreal, abs_zero]; exact (rhoStrip_pos hq prof).le
    have hleft := hprop.2.2.2.2.1 (φ : ℂ) hmem hFmem
    unfold TMapReal
    rw [hF_eq, hleft]; simp
  have hsimp_int : ∀ φ : ℝ,
      Real.log ‖Complex.exp (Complex.I * (θ : ℂ)) - (τ : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a (FReal φ) : ℂ))‖ =
      Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ := by
    intro φ
    rw [hTF φ]
    congr 1
    have hfac : Complex.exp (Complex.I * (θ : ℂ)) - (τ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) * (1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))) := by
      rw [mul_sub, mul_one, ← mul_assoc, mul_comm (Complex.exp (Complex.I * (θ : ℂ))) (τ : ℂ),
        mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hfac, norm_mul, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  simp_rw [hsimp_int]
  -- Expand (fDensity q prof.D₀ a φ).re
  have hf_re : ∀ φ : ℝ, (fDensity q prof.D₀ a (φ : ℂ)).re =
      1 - ∑ d ∈ Finset.Icc 1 prof.D₀, (d : ℝ) * a d *
        ∑' k : ℕ, (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ) := by
    intro φ
    unfold fDensity
    rw [Complex.sub_re, Complex.one_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hsumm_c : Summable (fun k : ℕ =>
        ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) * Complex.cos ((d * (k + 1) : ℂ) * (φ : ℂ))) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ => (Real.sqrt q)⁻¹ ^ (k + 1))
        ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hs_gt1)).mul_left _ |>.congr fun k => by rw [← pow_succ']) fun k => ?_
      rw [norm_mul, ← Complex.ofReal_zpow, Complex.norm_real,
        Real.norm_of_nonneg (zpow_nonneg hs_pos.le _)]
      have hcos : ‖Complex.cos ((d * (k + 1) : ℂ) * (φ : ℂ))‖ ≤ 1 := by
        rw [show (d * (k + 1) : ℂ) * (φ : ℂ) = ((((d * (k + 1) : ℕ) : ℝ) * φ : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
      have hpow : (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) ≤ (Real.sqrt q)⁻¹ ^ (k + 1) := by
        rw [show -(d * (k + 1) : ℤ) = -((d * (k + 1) : ℕ) : ℤ) by push_cast; rfl,
          zpow_neg, zpow_natCast, ← inv_pow]
        exact pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ hs_gt1).le
          (Nat.le_mul_of_pos_left (k + 1) (by omega))
      exact (mul_le_of_le_one_right (zpow_nonneg hs_pos.le _) hcos).trans hpow
    have hre_tsum := (Complex.reCLM.hasSum hsumm_c.hasSum).tsum_eq
    have hmul_re : ((d : ℂ) * (a d : ℂ) * ∑' k : ℕ,
        ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) * Complex.cos ((d * (k + 1) : ℂ) * (φ : ℂ))).re =
        (d : ℝ) * a d * (∑' k : ℕ,
        ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) * Complex.cos ((d * (k + 1) : ℂ) * (φ : ℂ))).re := by
      rw [show (d : ℂ) * (a d : ℂ) = (((d : ℝ) * a d : ℝ) : ℂ) by push_cast; ring,
        Complex.re_ofReal_mul]
    rw [hmul_re]
    change (d : ℝ) * a d * Complex.reCLM _ = _
    rw [← hre_tsum]
    congr 1; refine tsum_congr fun k => ?_
    change (((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) * Complex.cos ((d * (k + 1) : ℂ) * (φ : ℂ))).re = _
    rw [← Complex.ofReal_zpow,
      show (d * (k + 1) : ℂ) * (φ : ℂ) = ((((d * (k + 1) : ℕ) : ℝ) * φ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_mul, Complex.ofReal_re]
  -- Bound |log ‖1 - τ e^{i(φ-θ)}‖| by M_log on ℝ
  have hlog_cont : Continuous (fun φ : ℝ => Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖) := by
    refine (Continuous.norm (continuous_const.sub (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.sub continuous_const))))))).log fun φ => ?_
    have h1 : ‖(τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ = τ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ0.le,
        mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h2 := norm_sub_norm_le (1 : ℂ) ((τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ)))
    rw [norm_one, h1] at h2
    exact (by linarith : 0 < ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖).ne'
  have hlog_bound : ∀ φ : ℝ,
      |Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖| ≤ max |Real.log (1 - τ)| |Real.log (1 + τ)| := by
    intro φ
    have hnorm_τ : ‖(τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ = τ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ0.le,
        mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hlo : 1 - τ ≤ ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) ((τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ)))
      rw [norm_one, hnorm_τ] at h1; linarith
    have hhi : ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ ≤ 1 + τ := by
      have h1 := norm_sub_le (1 : ℂ) ((τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ)))
      rw [norm_one, hnorm_τ] at h1; linarith
    have hlog_lo : Real.log (1 - τ) ≤ Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ :=
      Real.log_le_log (by linarith) hlo
    have hlog_hi : Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ ≤ Real.log (1 + τ) :=
      Real.log_le_log (by linarith) hhi
    rw [abs_le]; constructor
    · linarith [neg_abs_le (Real.log (1 - τ)), le_max_left |Real.log (1 - τ)| |Real.log (1 + τ)|]
    · linarith [le_abs_self (Real.log (1 + τ)), le_max_right |Real.log (1 - τ)| |Real.log (1 + τ)|]
  set M_log : ℝ := max |Real.log (1 - τ)| |Real.log (1 + τ)|
  -- Evaluate the integral term-by-term
  have hper_d : ∀ d ∈ Finset.Icc 1 prof.D₀,
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ *
          ((d : ℝ) * a d * ∑' k : ℕ, (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ)) =
      Real.pi * a d * Real.log ‖1 - ((τ / Real.sqrt q) ^ d : ℂ) * Complex.exp (Complex.I * (((d : ℝ) * θ : ℝ) : ℂ))‖ := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hrew : ∀ φ : ℝ,
        Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ *
          ((d : ℝ) * a d * ∑' k : ℕ, (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ)) =
        (d : ℝ) * a d * ∑' k : ℕ, (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) *
          (Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ)) := by
      intro φ
      rw [← mul_assoc, mul_comm (Real.log _) ((d : ℝ) * a d), mul_assoc, ← tsum_mul_left]
      congr 2; ext k; ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul]
    have htsum := intervalIntegral_tsum_of_norm_le (a := 0) (b := 2 * Real.pi)
      (f := fun k (φ : ℝ) => (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) *
        (Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ)))
      (g := fun k => M_log * (Real.sqrt q)⁻¹ ^ (k + 1))
      (fun k => continuous_const.mul (hlog_cont.mul (Real.continuous_cos.comp (by fun_prop))))
      (fun k => mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (by positivity))
      (((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hs_gt1)).mul_left _ |>.congr fun k => by rw [← pow_succ']).mul_left M_log)
      (fun k φ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (zpow_nonneg hs_pos.le _)]
        have hpow : (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) ≤ (Real.sqrt q)⁻¹ ^ (k + 1) := by
          rw [show -(d * (k + 1) : ℤ) = -((d * (k + 1) : ℕ) : ℤ) by push_cast; rfl,
            zpow_neg, zpow_natCast, ← inv_pow]
          exact pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ hs_gt1).le
            (Nat.le_mul_of_pos_left (k + 1) (by omega))
        have h2 : |Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖| *
            |Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ)| ≤ M_log :=
          (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hlog_bound φ)
        calc (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) *
            (|Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖| *
              |Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ)|)
            ≤ (Real.sqrt q)⁻¹ ^ (k + 1) * M_log :=
              mul_le_mul hpow h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
          _ = M_log * (Real.sqrt q)⁻¹ ^ (k + 1) := mul_comm _ _)
    rw [htsum]
    have hterm : ∀ k : ℕ, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) *
          (Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ)) =
        -(Real.pi / (d : ℝ)) * ((((τ / Real.sqrt q) ^ d) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
          Real.cos (((k + 1 : ℕ) : ℝ) * ((d : ℝ) * θ))) := by
      intro k
      rw [intervalIntegral.integral_const_mul,
        integral_log_norm_one_sub_mul_cos hτ0.le hτ1 (Nat.mul_pos (by omega) (Nat.succ_pos k)) θ]
      rw [show -(d * (k + 1) : ℤ) = -((d * (k + 1) : ℕ) : ℤ) by push_cast; rfl,
        zpow_neg, zpow_natCast, div_pow, div_pow, ← pow_mul, ← pow_mul]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have harg : (((d * (k + 1) : ℕ) : ℝ)) * θ = ((k + 1 : ℕ) : ℝ) * ((d : ℝ) * θ) := by push_cast; ring
      have hsucc : k.succ = k + 1 := rfl
      rw [hsucc, harg, Nat.cast_mul, show ((Real.sqrt q) ^ (d * (k + 1)))⁻¹ = 1 / (Real.sqrt q) ^ (d * (k + 1)) by ring]
      field_simp [hd_ne, hk_ne]
    simp_rw [hterm]
    rw [tsum_mul_left]
    have hτs_nonneg : 0 ≤ (τ / Real.sqrt q) ^ d := pow_nonneg (div_nonneg hτ0.le hs_pos.le) d
    have hτs_lt1 : (τ / Real.sqrt q) ^ d < 1 := by
      have h1 : τ / Real.sqrt q < 1 := by rw [div_lt_one hs_pos]; linarith
      exact pow_lt_one₀ (div_nonneg hτ0.le hs_pos.le) h1 (by omega)
    have hlog_d := real_log_norm_one_sub_exp_I hτs_nonneg hτs_lt1 ((d : ℝ) * θ)
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast_τ : (((τ / Real.sqrt q) ^ d : ℝ) : ℂ) = ((τ : ℂ) / (Real.sqrt q : ℂ)) ^ d := by
      simp only [Complex.ofReal_pow, Complex.ofReal_div]
    rw [hcast_τ] at hlog_d
    set S_k : ℝ := ∑' k : ℕ,
      (((τ / Real.sqrt q) ^ d) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * ((d : ℝ) * θ))
    calc (d : ℝ) * a d * (-(Real.pi / (d : ℝ)) * S_k)
        = Real.pi * a d * (- S_k) := by field_simp [hd_ne]
      _ = Real.pi * a d * Real.log ‖1 - ((τ : ℂ) / (Real.sqrt q : ℂ)) ^ d * Complex.exp (Complex.I * (((d : ℝ) * θ : ℝ) : ℂ))‖ := by
          rw [← hlog_d]
  -- Combine over d ∈ Icc 1 D₀
  have hmain : ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ * (fDensity q prof.D₀ a (φ : ℂ)).re =
      - ∑ d ∈ Finset.Icc 1 prof.D₀, Real.pi * a d *
        Real.log ‖1 - ((τ / Real.sqrt q) ^ d : ℂ) * Complex.exp (Complex.I * (((d : ℝ) * θ : ℝ) : ℂ))‖ := by
    have hrew : ∀ φ : ℝ,
        Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ * (fDensity q prof.D₀ a (φ : ℂ)).re =
        Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ -
        ∑ d ∈ Finset.Icc 1 prof.D₀, Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ *
          ((d : ℝ) * a d * ∑' k : ℕ, (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ)) := by
      intro φ; rw [hf_re φ, mul_sub, mul_one, Finset.mul_sum]
    simp_rw [hrew]
    have hint_sum : ∀ d ∈ Finset.Icc 1 prof.D₀, IntervalIntegrable
        (fun φ : ℝ => Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ *
          ((d : ℝ) * a d * ∑' k : ℕ, (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ)))
        MeasureTheory.volume 0 (2 * Real.pi) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hcont_tsum : Continuous (fun φ : ℝ =>
          ∑' k : ℕ, (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ)) := by
        refine continuous_tsum (fun k => by fun_prop)
          ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hs_gt1)).mul_left _ |>.congr fun k => by rw [← pow_succ']) fun k φ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zpow_nonneg hs_pos.le _)]
        have hpow : (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) ≤ (Real.sqrt q)⁻¹ ^ (k + 1) := by
          rw [show -(d * (k + 1) : ℤ) = -((d * (k + 1) : ℕ) : ℤ) by push_cast; rfl,
            zpow_neg, zpow_natCast, ← inv_pow]
          exact pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ hs_gt1).le
            (Nat.le_mul_of_pos_left (k + 1) (by omega))
        exact (mul_le_of_le_one_right (zpow_nonneg hs_pos.le _) (Real.abs_cos_le_one _)).trans hpow
      exact (hlog_cont.mul (continuous_const.mul hcont_tsum)).intervalIntegrable _ _
    have hsum_int : ∀ s : Finset ℕ,
        (∀ d ∈ s, IntervalIntegrable
          (fun φ : ℝ => Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ *
            ((d : ℝ) * a d * ∑' k : ℕ, (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ)))
          MeasureTheory.volume 0 (2 * Real.pi)) →
        IntervalIntegrable (fun φ : ℝ => ∑ d ∈ s,
          Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ *
            ((d : ℝ) * a d * ∑' k : ℕ, (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ)))
          MeasureTheory.volume 0 (2 * Real.pi) ∧
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ d ∈ s,
          Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ *
            ((d : ℝ) * a d * ∑' k : ℕ, (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ)) =
        ∑ d ∈ s, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ *
            ((d : ℝ) * a d * ∑' k : ℕ, (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert d t hdt ih =>
        intro ht
        have ⟨ht_int, ht_eq⟩ := ih fun x hx => ht x (Finset.mem_insert_of_mem hx)
        have hd_int := ht d (Finset.mem_insert_self d t)
        have hrew_ins : (fun φ : ℝ => ∑ x ∈ insert d t,
            Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ *
              ((x : ℝ) * a x * ∑' k : ℕ, (Real.sqrt q) ^ (-(x * (k + 1) : ℤ)) * Real.cos (((x * (k + 1) : ℕ) : ℝ) * φ))) =
            (fun φ : ℝ => Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ *
              ((d : ℝ) * a d * ∑' k : ℕ, (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ)) +
              ∑ x ∈ t, Real.log ‖1 - (τ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ *
              ((x : ℝ) * a x * ∑' k : ℕ, (Real.sqrt q) ^ (-(x * (k + 1) : ℤ)) * Real.cos (((x * (k + 1) : ℕ) : ℝ) * φ))) := by
          ext φ; exact Finset.sum_insert hdt
        rw [hrew_ins, Finset.sum_insert hdt]
        exact ⟨hd_int.add ht_int, by rw [intervalIntegral.integral_add hd_int ht_int, ht_eq]⟩
    have ⟨hint_sum_all, hint_sum_eq⟩ := hsum_int (Finset.Icc 1 prof.D₀) hint_sum
    rw [intervalIntegral.integral_sub (hlog_cont.intervalIntegrable _ _) hint_sum_all,
      integral_log_norm_one_sub_zero hτ0.le hτ1 θ, zero_sub, hint_sum_eq]
    congr 1
    exact Finset.sum_congr rfl fun d hd => hper_d d hd
  rw [hmain]
  -- Match with (1/2) * Real.log ‖HFunc prof.D₀ a (τ e^{iθ} / √q)‖
  set z : ℂ := (τ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q
  have hH_norm : Real.log ‖HFunc prof.D₀ a z‖ =
      - ∑ d ∈ Finset.Icc 1 prof.D₀, a d *
        Real.log ‖1 - ((τ / Real.sqrt q) ^ d : ℂ) * Complex.exp (Complex.I * (((d : ℝ) * θ : ℝ) : ℂ))‖ := by
    unfold HFunc
    rw [Complex.norm_exp, Real.log_exp, Complex.re_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hzd : z ^ d = ((τ / Real.sqrt q) ^ d : ℂ) * Complex.exp (Complex.I * (((d : ℝ) * θ : ℝ) : ℂ)) := by
      simp only [z, div_pow, mul_pow, ← Complex.exp_nat_mul]
      push_cast; ring_nf
    have hzd_norm : ‖z ^ d‖ < 1 := by
      rw [hzd, norm_mul, norm_pow, ← Complex.ofReal_div, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hτ0.le hs_pos.le),
        mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact pow_lt_one₀ (div_nonneg hτ0.le hs_pos.le) (by rw [div_lt_one hs_pos]; linarith) (by omega)
    have h1zd_ne : 1 - z ^ d ≠ 0 := fun h0 => by
      have : ‖z ^ d‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
      linarith
    rw [show -((a d : ℂ)) * Complex.log (1 - z ^ d) = (((-a d : ℝ) : ℂ)) * Complex.log (1 - z ^ d) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.log_re, hzd]
    ring
  rw [hH_norm]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [show ∑ d ∈ Finset.Icc 1 prof.D₀, Real.pi * a d *
        Real.log ‖1 - ((τ / Real.sqrt q) ^ d : ℂ) * Complex.exp (Complex.I * (((d : ℝ) * θ : ℝ) : ℂ))‖ =
      Real.pi * ∑ d ∈ Finset.Icc 1 prof.D₀, a d *
        Real.log ‖1 - ((τ / Real.sqrt q) ^ d : ℂ) * Complex.exp (Complex.I * (((d : ℝ) * θ : ℝ) : ℂ))‖ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring]
  have hsum_eq : ∑ d ∈ Finset.Icc 1 prof.D₀, a d *
      Real.log ‖1 - ((τ / Real.sqrt q) ^ d : ℂ) * Complex.exp (Complex.I * (((d : ℝ) * θ : ℝ) : ℂ))‖ =
      ∑ d ∈ Finset.Icc 1 prof.D₀, a d *
      Real.log ‖1 - ((τ / Real.sqrt q) ^ d : ℂ) * Complex.exp (Complex.I * ((θ * (d : ℝ) : ℝ) : ℂ))‖ :=
    Finset.sum_congr rfl fun d _ => by rw [mul_comm (d : ℝ) θ]
  field_simp [hpi_ne]
  exact congrArg Neg.neg hsum_eq

set_option maxHeartbeats 400000 in
/-- **Lemma 4(2) (`lem:diag-kernel`, Angular Mean Identity):**
For every `a ∈ 𝒦` and `v ∈ ℝ`, with `θ = T_a(v)`,
`(1/(2π)) ∫₀^{2π} Φ_{v,a}(u) du = (1/2) log |H_a(e^{iθ}/s)|`. -/
theorem lemma_diag_kernel_mean {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (v : ℝ) :
    (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), diagKernel q prof a v u =
      (1 / 2) * Real.log ‖HFunc prof.D₀ a (Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) / Real.sqrt q)‖ := by
  have hC1 := lemma_diag_kernel_C1 hq prof ha v
  have hdiag_cont : Continuous (diagKernel q prof a v) := hC1.2.1.continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hdiag_cont.continuousOn
  have hM_all : ∀ u : ℝ, |diagKernel q prof a v u| ≤ M := by
    intro u
    set k : ℤ := ⌊u / (2 * Real.pi)⌋
    set t : ℝ := u - (k : ℝ) * (2 * Real.pi)
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have ht_mem : t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      constructor
      · have hfl := Int.floor_le (u / (2 * Real.pi))
        rw [le_div_iff₀ h2pi_pos] at hfl; linarith
      · have hfl := Int.lt_floor_add_one (u / (2 * Real.pi))
        rw [div_lt_iff₀ h2pi_pos] at hfl; linarith
    have heq : diagKernel q prof a v u = diagKernel q prof a v t := by
      have h := diagKernel_add_int_mul_two_pi hq prof ha v t k
      have harg : t + (k : ℝ) * (2 * Real.pi) = u := by simp [t]
      rwa [harg] at h
    rw [heq]; simpa [Real.norm_eq_abs] using hM t ht_mem
  let τ : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hτ_pos : ∀ n : ℕ, 0 < τ n := fun n => by
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    simp only [τ]; linarith
  have hτ_lt1 : ∀ n : ℕ, τ n < 1 := fun n => by
    simp only [τ]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hτ_lim : Filter.Tendsto τ Filter.atTop (𝓝 (1 : ℝ)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    simpa [τ] using tendsto_const_nhds.sub h0
  -- Dominated convergence on [0, 2π]
  have hTcont : Continuous (TMapReal q prof a) :=
    continuous_iff_continuousAt.mpr fun x => (TMapReal_differentiableAt hq prof ha x).continuousAt
  have hmeas : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable (diagKernelReg q prof a v (τ n))
      (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    intro n
    have hnorm_pos : ∀ α β : ℝ,
        0 < ‖Complex.exp (Complex.I * (α : ℂ)) - (τ n : ℂ) * Complex.exp (Complex.I * (β : ℂ))‖ := by
      intro α β
      have h1 : ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖(τ n : ℂ) * Complex.exp (Complex.I * (β : ℂ))‖ = τ n := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hτ_pos n).le,
          mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
      have htri := norm_sub_norm_le (Complex.exp (Complex.I * (α : ℂ)))
        ((τ n : ℂ) * Complex.exp (Complex.I * (β : ℂ)))
      linarith [hτ_lt1 n]
    have hc : Continuous (diagKernelReg q prof a v (τ n)) := by
      unfold diagKernelReg
      refine Continuous.log ?_ fun u =>
        (div_pos (hnorm_pos _ _) (hnorm_pos _ _)).ne'
      refine Continuous.div ?_ ?_ fun u => (hnorm_pos _ _).ne'
      · exact Continuous.norm (continuous_const.sub (continuous_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hTcont)))))
      · exact Continuous.norm (continuous_const.sub (continuous_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))))
    exact hc.aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ u ∂MeasureTheory.volume, u ∈ Set.uIoc 0 (2 * Real.pi) →
      ‖diagKernelReg q prof a v (τ n) u‖ ≤ M := fun n =>
    ae_of_all _ fun u _ => by
      rw [Real.norm_eq_abs]
      exact (abs_diagKernelReg_le hq prof ha v (hτ_pos n) (hτ_lt1 n) u).trans (hM_all u)
  have hlim_ae : ∀ᵐ u ∂MeasureTheory.volume, u ∈ Set.uIoc 0 (2 * Real.pi) →
      Filter.Tendsto (fun n => diagKernelReg q prof a v (τ n) u) Filter.atTop (𝓝 (diagKernel q prof a v u)) := by
    have hbad_zero : MeasureTheory.volume {u : ℝ | Complex.exp (Complex.I * (v : ℂ)) = Complex.exp (Complex.I * (u : ℂ))} = 0 := by
      have hsub : {u : ℝ | Complex.exp (Complex.I * (v : ℂ)) = Complex.exp (Complex.I * (u : ℂ))} ⊆
          Set.range (fun k : ℤ => v + (k : ℝ) * (2 * Real.pi)) := by
        intro u hu
        have hsin0 : Real.sin ((v - u) / 2) = 0 := by
          have hn := norm_exp_I_sub_exp_I v u
          rw [hu, sub_self, norm_zero] at hn
          exact abs_eq_zero.mp (by linarith)
        rw [Real.sin_eq_zero_iff] at hsin0
        obtain ⟨k, hk⟩ := hsin0
        exact ⟨-k, by push_cast; linarith⟩
      exact MeasureTheory.measure_mono_null hsub (Set.Countable.measure_zero (Set.countable_range _) _)
    have hae : ∀ᵐ (u : ℝ) ∂MeasureTheory.volume, Complex.exp (Complex.I * (v : ℂ)) ≠ Complex.exp (Complex.I * (u : ℂ)) := by
      rw [MeasureTheory.ae_iff]
      simpa only [not_not] using hbad_zero
    refine hae.mono fun u hu _ => ?_
    unfold diagKernelReg diagKernel
    rw [if_neg hu]
    have hden_ne : ‖Complex.exp (Complex.I * (v : ℂ)) - Complex.exp (Complex.I * (u : ℂ))‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu)
    have hnum_ne : ‖Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) -
        Complex.exp (Complex.I * (TMapReal q prof a u : ℂ))‖ ≠ 0 := by
      intro h0
      have hTeq : Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) =
          Complex.exp (Complex.I * (TMapReal q prof a u : ℂ)) := sub_eq_zero.mp (norm_eq_zero.mp h0)
      have hsinT : Real.sin ((TMapReal q prof a v - TMapReal q prof a u) / 2) = 0 := by
        have hn := norm_exp_I_sub_exp_I (TMapReal q prof a v) (TMapReal q prof a u)
        rw [hTeq, sub_self, norm_zero] at hn
        exact abs_eq_zero.mp (by linarith)
      rw [Real.sin_eq_zero_iff] at hsinT
      obtain ⟨k, hk⟩ := hsinT
      have hTu : TMapReal q prof a u = TMapReal q prof a v + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; linarith
      have hprop := proposition_T_strip hq prof ha
      have hFu : (FMap q prof.D₀ a (TMapReal q prof a u : ℂ)).re = u :=
        congrArg Complex.re (TMapReal_right_inv hq prof ha u)
      have hFv : (FMap q prof.D₀ a (TMapReal q prof a v : ℂ)).re = v :=
        congrArg Complex.re (TMapReal_right_inv hq prof ha v)
      have hu_eq : u = v + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [← hFu, hTu]
        have hFshift := FMap_add_int_mul_two_pi q prof.D₀ a (TMapReal q prof a v : ℂ) (-k)
        have hre := congrArg Complex.re hFshift
        simpa [hFv] using hre
      apply hu
      rw [hu_eq]; push_cast
      have harg : Complex.I * ((v : ℂ) + (-(k : ℂ)) * (2 * Real.pi)) =
          Complex.I * (v : ℂ) + (-(k : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have ht1 : Filter.Tendsto (fun n : ℕ =>
        ‖Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) -
          (τ n : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a u : ℂ))‖) Filter.atTop
        (𝓝 ‖Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) -
          Complex.exp (Complex.I * (TMapReal q prof a u : ℂ))‖) := by
      have hτc : Filter.Tendsto (fun n : ℕ => (τ n : ℂ)) Filter.atTop (𝓝 (1 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 1).comp hτ_lim
      have hmul : Filter.Tendsto (fun n : ℕ => (τ n : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a u : ℂ)))
          Filter.atTop (𝓝 ((1 : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a u : ℂ)))) :=
        hτc.mul tendsto_const_nhds
      rw [one_mul] at hmul
      exact (tendsto_const_nhds.sub hmul).norm
    have ht2 : Filter.Tendsto (fun n : ℕ =>
        ‖Complex.exp (Complex.I * (v : ℂ)) - (τ n : ℂ) * Complex.exp (Complex.I * (u : ℂ))‖) Filter.atTop
        (𝓝 ‖Complex.exp (Complex.I * (v : ℂ)) - Complex.exp (Complex.I * (u : ℂ))‖) := by
      have hτc : Filter.Tendsto (fun n : ℕ => (τ n : ℂ)) Filter.atTop (𝓝 (1 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 1).comp hτ_lim
      have hmul : Filter.Tendsto (fun n : ℕ => (τ n : ℂ) * Complex.exp (Complex.I * (u : ℂ)))
          Filter.atTop (𝓝 ((1 : ℂ) * Complex.exp (Complex.I * (u : ℂ)))) :=
        hτc.mul tendsto_const_nhds
      rw [one_mul] at hmul
      exact (tendsto_const_nhds.sub hmul).norm
    exact (ht1.div ht2 hden_ne).log (div_ne_zero hnum_ne hden_ne)
  have hlim_int := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (Filter.Eventually.of_forall hmeas) (Filter.Eventually.of_forall hbound)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => M) MeasureTheory.volume 0 (2 * Real.pi))
    hlim_ae
  have hlim_lhs := hlim_int.const_mul (1 / (2 * Real.pi))
  -- RHS limit as n → ∞
  have hlim_rhs : Filter.Tendsto (fun n : ℕ =>
      (1 / 2) * Real.log ‖HFunc prof.D₀ a
        ((τ n : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) / Real.sqrt q)‖)
      Filter.atTop
      (𝓝 ((1 / 2) * Real.log ‖HFunc prof.D₀ a
        (Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) / Real.sqrt q)‖)) := by
    have hs_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by positivity)
    have hs_gt1 : 1 < Real.sqrt q := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num; exact_mod_cast (by omega : 1 < q)
    set z0 : ℂ := Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) / Real.sqrt q
    have hz0_lt1 : ‖z0‖ < 1 := by
      rw [norm_div, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_of_nonneg hs_pos.le, div_lt_one hs_pos]
      exact hs_gt1
    have hH_cont : ContinuousAt (HFunc prof.D₀ a) z0 := by
      unfold HFunc
      refine Complex.continuous_exp.continuousAt.comp ?_
      have hsum_cont : ∀ s : Finset ℕ, (∀ d ∈ s, 1 ≤ d) →
          ContinuousAt (fun z : ℂ => ∑ d ∈ s, -(a d : ℂ) * Complex.log (1 - z ^ d)) z0 := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => intro _; simp; exact continuousAt_const
        | insert d t hdt ih =>
          intro ht
          have hsum_eq : (fun z : ℂ => ∑ x ∈ insert d t, -(a x : ℂ) * Complex.log (1 - z ^ x)) =
              (fun z : ℂ => (-(a d : ℂ) * Complex.log (1 - z ^ d)) +
                ∑ x ∈ t, -(a x : ℂ) * Complex.log (1 - z ^ x)) := by
            ext z; exact Finset.sum_insert hdt
          rw [hsum_eq]
          have hd1 : 1 ≤ d := ht d (Finset.mem_insert_self d t)
          have hre : 0 < (1 - z0 ^ d).re := by
            have hnorm : ‖z0 ^ d‖ < 1 := by
              rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz0_lt1 (by omega)
            simp only [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm (z0 ^ d)]
          have hsub_d : DifferentiableAt ℂ (fun z : ℂ => (1 : ℂ) - z ^ d) z0 :=
            (differentiableAt_const (1 : ℂ)).sub ((differentiableAt_id (𝕜 := ℂ)).pow d)
          have hlog_c : ContinuousAt (fun z : ℂ => Complex.log (1 - z ^ d)) z0 :=
            (hsub_d.clog (Or.inl hre)).continuousAt
          have hterm : ContinuousAt (fun z : ℂ => -(a d : ℂ) * Complex.log (1 - z ^ d)) z0 :=
            continuousAt_const.mul hlog_c
          exact hterm.add (ih fun x hx => ht x (Finset.mem_insert_of_mem hx))
      exact hsum_cont (Finset.Icc 1 prof.D₀) fun d hd => (Finset.mem_Icc.mp hd).1
    have hz_lim : Filter.Tendsto (fun n : ℕ =>
        (τ n : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) / Real.sqrt q) Filter.atTop (𝓝 z0) := by
      have h : Filter.Tendsto (fun n : ℕ =>
          (τ n : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) / (Real.sqrt q : ℂ))
          Filter.atTop (𝓝 ((1 : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) / (Real.sqrt q : ℂ))) :=
        ((Complex.continuous_ofReal.tendsto 1 |>.comp hτ_lim).mul tendsto_const_nhds).div_const (Real.sqrt q : ℂ)
      simpa [z0] using h
    have hH_ne : ‖HFunc prof.D₀ a z0‖ ≠ 0 := norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)
    exact (((hH_cont.tendsto.comp hz_lim).norm).log hH_ne).const_mul (1 / 2)
  have heq_seq : (fun n : ℕ => (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), diagKernelReg q prof a v (τ n) u) =
      (fun n : ℕ => (1 / 2) * Real.log ‖HFunc prof.D₀ a
        ((τ n : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a v : ℂ)) / Real.sqrt q)‖) := by
    ext n; exact integral_diagKernelReg_eq hq prof ha v (hτ_pos n) (hτ_lt1 n)
  rw [heq_seq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

end InfoTheory.PaperProofs.IharaConstantPpavSimplex
