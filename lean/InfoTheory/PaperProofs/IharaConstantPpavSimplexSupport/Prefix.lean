import InfoTheory.PaperProofs.IharaConstantPpavSimplexSupport.Estimates
import InfoTheory.PaperProofs.IharaConstantPpavSimplexSupport.EulerProduct

/-!
# Exponentially Small Exact Prefix Weights (Lemma 2)

Proves Lemma 2 (`lem:prefix`):
With `δ = (1/2) * min(1/4, η / (2 log(1/r))) ∈ (0, 1/8]`, `K = ⌊δ g⌋`, and
`a = a^{(g)} = (⌊g b_d⌋ / g)_{d=1}^{D₀} ∈ 𝒦`, for all sufficiently large `g` there exists
a unique tuple `(t_1, …, t_K) ∈ ℝ^K` such that for any `(t_{K+1}, …, t_g) ∈ ℝ^{g-K}`,
the monic polynomial `P(X) = P_{g,a}(X) + ∑_{j=1}^g t_j P_{g-j,a}(X)` and its reciprocal
`L(z) = z^g P(z⁻¹ + q z)` satisfy:
1. `L(z) ≡ H_a(z)^g (mod z^{K+1})` (equivalently, the first `K` coefficients of `L` match
   those of `∏_{d=1}^{D₀} (1 - X^d)^{-⌊g b_d⌋} ∈ ℤ[[X]]`);
2. `p_1, …, p_K ∈ ℤ` (determined solely by `t_1, …, t_K`);
3. `max_{1 ≤ j ≤ K} |t_j| ≤ 2 C₁ e^{-η g / 2}`.
-/

noncomputable section

open Real Complex Filter Topology Metric Set Finset BigOperators

namespace InfoTheory.PaperProofs.IharaConstantPpavSimplex

/-! ### Constants and Polynomial Expansions -/

/-- Prefix fraction `δ = (1/2) min(1/4, η / (2 log(1/r))) ∈ (0, 1/8]`. -/
def deltaConst (q : ℕ) (prof : StrictInteriorProfile q) : ℝ :=
  (1 / 2) * min (1 / 4) (etaConst q prof / (2 * Real.log (1 / rRad q prof)))

/-- Prefix length `K(g) = ⌊δ g⌋`. -/
def KPrefix (q : ℕ) (prof : StrictInteriorProfile q) (g : ℕ) : ℕ :=
  Nat.floor (deltaConst q prof * (g : ℝ))

/-- Perturbed real-root polynomial `P(X) = P_{g,a}(X) + ∑_{j=1}^g t_j P_{g-j,a}(X)`. -/
def prefixPoly (q : ℕ) (prof : StrictInteriorProfile q) (a : ℕ → ℝ) (g : ℕ) (t : ℕ → ℝ) :
    Polynomial ℝ :=
  PRef q prof a g + ∑ j ∈ Finset.Icc 1 g, Polynomial.C (t j) * PRef q prof a (g - j)

/-- Perturbed reciprocal polynomial `L(z) = L_{g,a}(z) + ∑_{j=1}^g t_j z^j L_{g-j,a}(z)`. -/
def prefixRecip (q : ℕ) (prof : StrictInteriorProfile q) (a : ℕ → ℝ) (g : ℕ) (t : ℕ → ℝ) :
    Polynomial ℂ :=
  LRef q prof a g + ∑ j ∈ Finset.Icc 1 g, Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j)

/-- Integer formal power series `H_{a^{(g)}}(X)^g = ∏_{d=1}^{D₀} (1 - X^d)^{-⌊g b_d⌋} ∈ ℤ[[X]]`. -/
def targetEulerPS (q : ℕ) (prof : StrictInteriorProfile q) (g : ℕ) : PowerSeries ℤ :=
  ∏ d ∈ Finset.Icc 1 prof.D₀, (((oneSubXPowUnit (R := ℤ) d)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ (Nat.floor ((g : ℝ) * prof.b d))

lemma deltaConst_pos {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) :
    0 < deltaConst q prof := by
  unfold deltaConst
  have hη : 0 < etaConst q prof := etaConst_pos hq prof
  have hr_pos : 0 < rRad q prof := rRad_pos hq prof
  have hr_lt1 : rRad q prof < 1 := lt_trans (rRad_lt_sixth hq prof) (by norm_num)
  have hlog : 0 < Real.log (1 / rRad q prof) := Real.log_pos (by rw [one_lt_div hr_pos]; exact hr_lt1)
  have hdiv : 0 < etaConst q prof / (2 * Real.log (1 / rRad q prof)) := by positivity
  have hmin : 0 < min (1 / 4) (etaConst q prof / (2 * Real.log (1 / rRad q prof))) :=
    lt_min (by norm_num) hdiv
  linarith

lemma deltaConst_le_eighth (q : ℕ) (prof : StrictInteriorProfile q) :
    deltaConst q prof ≤ 1 / 8 := by
  unfold deltaConst
  have h1 : min (1 / 4) (etaConst q prof / (2 * Real.log (1 / rRad q prof))) ≤ 1 / 4 := min_le_left _ _
  linarith

lemma deltaConst_mul_log_le {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) :
    deltaConst q prof * Real.log (1 / rRad q prof) ≤ etaConst q prof / 4 := by
  unfold deltaConst
  have hr_pos : 0 < rRad q prof := rRad_pos hq prof
  have hr_lt1 : rRad q prof < 1 := lt_trans (rRad_lt_sixth hq prof) (by norm_num)
  have hlog : 0 < Real.log (1 / rRad q prof) := Real.log_pos (by rw [one_lt_div hr_pos]; exact hr_lt1)
  have hmin : min (1 / 4) (etaConst q prof / (2 * Real.log (1 / rRad q prof))) ≤
      etaConst q prof / (2 * Real.log (1 / rRad q prof)) := min_le_right _ _
  calc (1 / 2) * min (1 / 4) (etaConst q prof / (2 * Real.log (1 / rRad q prof))) * Real.log (1 / rRad q prof)
      ≤ (1 / 2) * (etaConst q prof / (2 * Real.log (1 / rRad q prof))) * Real.log (1 / rRad q prof) := by gcongr
    _ = etaConst q prof / 4 := by field_simp [hlog.ne']; ring

lemma KPrefix_le_eighth {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) (g : ℕ) :
    (KPrefix q prof g : ℝ) ≤ (g : ℝ) / 8 := by
  unfold KPrefix
  have h0 : 0 ≤ deltaConst q prof * (g : ℝ) := mul_nonneg (deltaConst_pos hq prof).le (Nat.cast_nonneg g)
  calc (Nat.floor (deltaConst q prof * (g : ℝ)) : ℝ)
      ≤ deltaConst q prof * (g : ℝ) := Nat.floor_le h0
    _ ≤ (1 / 8) * (g : ℝ) := mul_le_mul_of_nonneg_right (deltaConst_le_eighth q prof) (Nat.cast_nonneg g)
    _ = (g : ℝ) / 8 := by ring

lemma prefixPoly_monic_and_deg (q : ℕ) (prof : StrictInteriorProfile q) (a : ℕ → ℝ)
    (g : ℕ) (t : ℕ → ℝ) :
    (prefixPoly q prof a g t).Monic ∧ (prefixPoly q prof a g t).natDegree = g := by
  unfold prefixPoly
  have hdeg_tail : (∑ j ∈ Finset.Icc 1 g, Polynomial.C (t j) * PRef q prof a (g - j)).degree <
      (PRef q prof a g).degree := by
    rw [Polynomial.degree_eq_natDegree (PRef_monic q prof a g).ne_zero, PRef_natDegree]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe g)).mpr ?_
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjg : j ≤ g := (Finset.mem_Icc.mp hj).2
    have h1 : (Polynomial.C (t j) * PRef q prof a (g - j)).degree ≤ (PRef q prof a (g - j)).degree := by
      calc _ ≤ (Polynomial.C (t j)).degree + (PRef q prof a (g - j)).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + (PRef q prof a (g - j)).degree := by gcongr; exact Polynomial.degree_C_le
        _ = (PRef q prof a (g - j)).degree := zero_add _
    rw [Polynomial.degree_eq_natDegree (PRef_monic q prof a (g - j)).ne_zero, PRef_natDegree] at h1
    exact lt_of_le_of_lt h1 (WithBot.coe_lt_coe.mpr (Nat.sub_lt (by omega) (by omega)))
  constructor
  · exact (PRef_monic q prof a g).add_of_left hdeg_tail
  · rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_tail, PRef_natDegree]

lemma prefixRecip_eval_eq_z_pow_mul_prefixPoly {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (g : ℕ) (t : ℕ → ℝ) {z : ℂ} (hz : z ≠ 0) :
    (prefixRecip q prof a g t).eval z =
      z ^ g * ((prefixPoly q prof a g t).map (algebraMap ℝ ℂ)).eval (z⁻¹ + (q : ℂ) * z) := by
  unfold prefixRecip prefixPoly
  rw [Polynomial.eval_add, Polynomial.map_add, Polynomial.eval_add, mul_add,
    LRef_eval_eq_z_pow_mul_PRef hq prof ha g hz]
  congr 1
  rw [Polynomial.map_sum]
  change Polynomial.evalRingHom z (∑ j ∈ Finset.Icc 1 g, Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j)) =
    z ^ g * Polynomial.evalRingHom (z⁻¹ + (q : ℂ) * z) (∑ j ∈ Finset.Icc 1 g, Polynomial.map (algebraMap ℝ ℂ) (Polynomial.C (t j) * PRef q prof a (g - j)))
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjg : j ≤ g := (Finset.mem_Icc.mp hj).2
  change Polynomial.eval z _ = z ^ g * Polynomial.eval (z⁻¹ + (q : ℂ) * z) _
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.map_mul, Polynomial.map_C, Complex.coe_algebraMap]
  rw [LRef_eval_eq_z_pow_mul_PRef hq prof ha (g - j) hz]
  have hpow : z ^ j * z ^ (g - j) = z ^ g := by rw [← pow_add, Nat.add_sub_cancel' hjg]
  calc (t j : ℂ) * z ^ j * (z ^ (g - j) * ((PRef q prof a (g - j)).map (algebraMap ℝ ℂ)).eval (z⁻¹ + (q : ℂ) * z))
      = (t j : ℂ) * (z ^ j * z ^ (g - j)) * ((PRef q prof a (g - j)).map (algebraMap ℝ ℂ)).eval (z⁻¹ + (q : ℂ) * z) := by ring
    _ = z ^ g * ((t j : ℂ) * ((PRef q prof a (g - j)).map (algebraMap ℝ ℂ)).eval (z⁻¹ + (q : ℂ) * z)) := by
        rw [hpow]; ring

/-! ### Taylor Coefficients, Real-Valuedness, and Power-Series Matching -/

/-- `n`-th Taylor coefficient `f^{(n)}(0) / n!` of a complex function at `0`. -/
def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / (Nat.factorial n : ℂ)

/-- If `f` is analytic on `ball 0 R` (`R > 0`) and real-valued on `(-R, R)`, then
all its derivatives at `0` are real. -/
private lemma im_iteratedDeriv_eq_zero_of_real {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hreal : ∀ x : ℝ, |x| < R → (f (x : ℂ)).im = 0) (n : ℕ) :
    (iteratedDeriv n f 0).im = 0 := by
  suffices hall : ∀ m : ℕ, ∀ x : ℝ, |x| < R → (iteratedDeriv m f (x : ℂ)).im = 0 by
    simpa using hall n 0 (by simpa using hR)
  intro m
  induction m with
  | zero => intro x hx; simpa [iteratedDeriv_zero] using hreal x hx
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hdiff_k : DifferentiableOn ℂ (iteratedDeriv k f) (Metric.ball (0 : ℂ) R) := by
      clear ih
      induction k with
      | zero => simpa [iteratedDeriv_zero] using hf
      | succ j ihj =>
        rw [iteratedDeriv_succ]
        exact ihj.deriv Metric.isOpen_ball
    have hx_mem : (x : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hx
    have hderiv_at : HasDerivAt (iteratedDeriv k f) (deriv (iteratedDeriv k f) (x : ℂ)) (x : ℂ) :=
      (hdiff_k.differentiableAt (Metric.isOpen_ball.mem_nhds hx_mem)).hasDerivAt
    have hreal_deriv : HasDerivAt (fun t : ℝ => iteratedDeriv k f (t : ℂ))
        (deriv (iteratedDeriv k f) (x : ℂ)) x := hderiv_at.comp_ofReal
    have him_deriv : HasDerivAt (fun t : ℝ => (iteratedDeriv k f (t : ℂ)).im)
        (deriv (iteratedDeriv k f) (x : ℂ)).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hreal_deriv
    have hev_zero : (fun t : ℝ => (iteratedDeriv k f (t : ℂ)).im) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      have hopen : IsOpen {t : ℝ | |t| < R} := isOpen_lt continuous_abs continuous_const
      exact Filter.mem_of_superset (hopen.mem_nhds hx) fun t ht => ih t ht
    have h0 : HasDerivAt (fun t : ℝ => (iteratedDeriv k f (t : ℂ)).im) 0 x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev_zero
    exact him_deriv.unique h0

/-- Cauchy coefficient estimate on `closedBall 0 R` for `taylorCoeff`. -/
private lemma norm_taylorCoeff_le {f : ℂ → ℂ} {R C : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) R))
    (hC : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f z‖ ≤ C) (n : ℕ) :
    ‖taylorCoeff f n‖ ≤ C / R ^ n := by
  unfold taylorCoeff
  have hdiff : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) R) :=
    ⟨hf.mono Metric.ball_subset_closedBall, by rw [closure_ball (0 : ℂ) hR.ne']; exact hf.continuousOn⟩
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hdiff
    (fun z hz => hC z (Metric.sphere_subset_closedBall hz))
  rw [norm_div, Complex.norm_natCast]
  have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
  rw [div_le_iff₀ hfac]
  calc ‖iteratedDeriv n f 0‖ ≤ (Nat.factorial n : ℝ) * C / R ^ n := hbound
    _ = C / R ^ n * (Nat.factorial n : ℝ) := by ring

/-- `taylorCoeff` of a polynomial equals its coefficient. -/
private lemma taylorCoeff_polynomial_eval (P : Polynomial ℂ) (n : ℕ) :
    taylorCoeff (fun z => P.eval z) n = P.coeff n := by
  unfold taylorCoeff
  have h0 : iteratedDeriv n (fun z => P.eval z) 0 = (Nat.factorial n : ℂ) * P.coeff n := by
    have heq : iteratedDeriv n (fun z : ℂ => P.eval z) 0 = (Polynomial.derivative^[n] P).eval 0 := by
      induction n generalizing P with
      | zero => simp
      | succ k ih =>
        rw [iteratedDeriv_succ', Function.iterate_succ_apply]
        have hder : deriv (fun z : ℂ => P.eval z) = fun z => (Polynomial.derivative P).eval z := by
          ext z; exact P.hasDerivAt z |>.deriv
        rw [hder, ih]
    rw [heq, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self]
    ring
  rw [h0, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- `taylorCoeff` of `w ↦ w ^ j * f w` shifts indices by `j`. -/
private lemma taylorCoeff_pow_mul {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (j m : ℕ) :
    taylorCoeff (fun w => w ^ j * f w) m = if m < j then 0 else taylorCoeff f (m - j) := by
  unfold taylorCoeff
  have hf_ana : AnalyticAt ℂ f 0 := hf.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
  have hmul : iteratedDeriv m (fun w : ℂ => w ^ j * f w) 0 =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℂ) *
        iteratedDeriv k (fun w : ℂ => w ^ j) 0 * iteratedDeriv (m - k) f 0 := by
    have h1 : ContDiffAt ℂ m (fun w : ℂ => w ^ j) 0 := (contDiff_id.pow j).contDiffAt
    have h2 : ContDiffAt ℂ m f 0 := hf_ana.contDiffAt.of_le le_top
    have hm := iteratedDeriv_mul (x := (0 : ℂ)) (n := m) h1 h2
    simpa [Pi.mul_def, mul_assoc] using hm
  have hpow_d : ∀ k : ℕ, iteratedDeriv k (fun w : ℂ => w ^ j) 0 =
      if k = j then (Nat.factorial j : ℂ) else 0 := by
    intro k
    have h := taylorCoeff_polynomial_eval (Polynomial.X ^ j : Polynomial ℂ) k
    simp only [taylorCoeff, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow] at h
    have hfac : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h1 : iteratedDeriv k (fun w : ℂ => w ^ j) 0 = (Nat.factorial k : ℂ) * (if k = j then 1 else 0) := by
      have := congrArg (· * (Nat.factorial k : ℂ)) h
      rw [div_mul_cancel₀ _ hfac] at this; rw [this]; ring
    rw [h1]; split_ifs with hk
    · subst hk; ring
    · ring
  rw [hmul]
  simp_rw [hpow_d]
  by_cases hmj : m < j
  · rw [if_pos hmj]
    have hzero : ∀ k ∈ Finset.range (m + 1), (Nat.choose m k : ℂ) *
        (if k = j then (Nat.factorial j : ℂ) else 0) * iteratedDeriv (m - k) f 0 = 0 := by
      intro k hk
      have hkne : k ≠ j := by simp only [Finset.mem_range] at hk; omega
      rw [if_neg hkne]; ring
    rw [Finset.sum_eq_zero hzero, zero_div]
  · rw [if_neg hmj]
    have hj_mem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]
      have hchoose : (Nat.choose m j : ℂ) * (Nat.factorial j : ℂ) * (Nat.factorial (m - j) : ℂ) =
          (Nat.factorial m : ℂ) := by
        exact_mod_cast (by
          have := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ m)
          linarith : Nat.choose m j * j.factorial * (m - j).factorial = m.factorial)
      have hfm : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hfmj : (Nat.factorial (m - j) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
      rw [div_eq_div_iff hfm hfmj]
      calc (Nat.choose m j : ℂ) * (Nat.factorial j : ℂ) * iteratedDeriv (m - j) f 0 * (Nat.factorial (m - j) : ℂ)
          = ((Nat.choose m j : ℂ) * (Nat.factorial j : ℂ) * (Nat.factorial (m - j) : ℂ)) *
              iteratedDeriv (m - j) f 0 := by ring
        _ = iteratedDeriv (m - j) f 0 * (Nat.factorial m : ℂ) := by rw [hchoose]; ring
    · intro k _ hkne; rw [if_neg hkne]; ring
    · intro hnot; exact absurd hj_mem hnot

/-- If `Q` and `z_a` are analytic at `0` with `z_a 0 = 0`, `deriv z_a 0 = 1`, and
`iteratedDeriv m (Q ∘ z_a) 0 = 0` for all `m ≤ K`, then `iteratedDeriv m Q 0 = 0` for all `m ≤ K`. -/
private lemma iteratedDeriv_eq_zero_of_comp_eq_zero {Q z_a : ℂ → ℂ} {K : ℕ}
    (hQ : AnalyticAt ℂ Q 0) (hz : AnalyticAt ℂ z_a 0)
    (hz0 : z_a 0 = 0) (hz' : deriv z_a 0 = 1)
    (hcomp : ∀ m ≤ K, iteratedDeriv m (Q ∘ z_a) 0 = 0) :
    ∀ m ≤ K, iteratedDeriv m Q 0 = 0 := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    -- Obtain local power series of Q and z_a at 0
    have hQ_zero_lt : ∀ k < m, iteratedDeriv k Q 0 = 0 := fun k hk => ih k hk (by omega)
    -- If m = 0, direct
    by_cases hm0 : m = 0
    · subst hm0
      have h0 := hcomp 0 hm
      simpa [iteratedDeriv_zero, Function.comp_def, hz0] using h0
    -- Write Q(z) = z^m * R(z) near 0 with R analytic at 0 and R(0) = Q^(m)(0) / m!
    have hQ_fac : ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ (∀ᶠ z in 𝓝 (0 : ℂ), Q z = z ^ m * R z) := by
      -- Induct on k ≤ m to factor out z^k using AnalyticAt.exists_eq_pow_mul
      suffices hfac : ∀ k ≤ m, ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ (∀ᶠ z in 𝓝 (0 : ℂ), Q z = z ^ k * R z) by
        exact hfac m le_rfl
      intro k hk
      induction k with
      | zero => exact ⟨Q, hQ, Filter.Eventually.of_forall fun z => by simp⟩
      | succ j ihj =>
        obtain ⟨Rj, hRj_ana, hRj_eq⟩ := ihj (by omega)
        have hRj_open : ∃ δ > 0, DifferentiableOn ℂ Rj (Metric.ball (0 : ℂ) δ) := by
          obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hRj_ana.eventually_analyticAt
          exact ⟨r, hr, fun z hz => (hball z hz).differentiableAt.differentiableWithinAt⟩
        obtain ⟨δ, hδ, hRj_diff⟩ := hRj_open
        have hRj0 : Rj 0 = 0 := by
          have heq_d : iteratedDeriv j Q 0 = iteratedDeriv j (fun z => z ^ j * Rj z) 0 :=
            (Filter.EventuallyEq.iteratedDeriv (hRj_eq : Q =ᶠ[𝓝 (0 : ℂ)] fun z => z ^ j * Rj z) j).self_of_nhds
          have htc := taylorCoeff_pow_mul hδ hRj_diff j j
          simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, taylorCoeff, iteratedDeriv_zero,
            Nat.factorial_zero, Nat.cast_one, div_one] at htc
          rw [← heq_d, hQ_zero_lt j (by omega), zero_div] at htc
          exact htc.symm
        -- Factor out z from Rj since Rj 0 = 0
        let Rnext : ℂ → ℂ := dslope Rj 0
        have hRnext_ana : AnalyticAt ℂ Rnext 0 :=
          ((Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))).mpr hRj_diff).analyticAt
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
        refine ⟨Rnext, hRnext_ana, hRj_eq.mono fun z hz => ?_⟩
        rw [hz, pow_succ, mul_assoc]
        congr 1
        have hd := sub_smul_dslope Rj 0 z
        simp only [sub_zero, hRj0, smul_eq_mul] at hd
        exact hd.symm
    obtain ⟨R, hR_ana, hR_eq⟩ := hQ_fac
    -- Similarly factor z_a(w) = w * u(w) with u analytic at 0 and u(0) = deriv z_a 0 = 1
    let u : ℂ → ℂ := dslope z_a 0
    have hu_ana : AnalyticAt ℂ u 0 := by
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hz.eventually_analyticAt
      have hz_diff : DifferentiableOn ℂ z_a (Metric.ball (0 : ℂ) r) :=
        fun w hw => (hball w hw).differentiableAt.differentiableWithinAt
      exact ((Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).mpr hz_diff).analyticAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    have hu0 : u 0 = 1 := by simp [u, dslope_same, hz']
    have hz_fac : ∀ w : ℂ, z_a w = w * u w := fun w => by
      have hd := sub_smul_dslope z_a 0 w
      simp only [sub_zero, hz0, smul_eq_mul] at hd
      exact hd.symm
    -- Now (Q ∘ z_a)(w) = w^m * (u(w)^m * R(z_a w)) near 0
    let S : ℂ → ℂ := fun w => u w ^ m * R (z_a w)
    have hS_ana : AnalyticAt ℂ S 0 := by
      have hRz : AnalyticAt ℂ (fun w => R (z_a w)) 0 := by
        have hR' : AnalyticAt ℂ R (z_a 0) := by rwa [hz0]
        exact hR'.comp hz
      exact (hu_ana.pow m).mul hRz
    have hcomp_eq : (Q ∘ z_a) =ᶠ[𝓝 (0 : ℂ)] (fun w => w ^ m * S w) := by
      have hcont : ContinuousAt z_a 0 := hz.continuousAt
      have hmem : ∀ᶠ w in 𝓝 (0 : ℂ), Q (z_a w) = z_a w ^ m * R (z_a w) :=
        hcont.eventually (by rwa [hz0])
      refine hmem.mono fun w hw => ?_
      simp only [Function.comp_def, S]
      rw [hw, hz_fac w, mul_pow]; ring
    have hS0 : S 0 = R 0 := by simp [S, hu0, hz0]
    -- Extract m-th Taylor coeff of both sides
    have hS_open : ∃ δ > 0, DifferentiableOn ℂ S (Metric.ball (0 : ℂ) δ) := by
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hS_ana.eventually_analyticAt
      exact ⟨r, hr, fun z hz => (hball z hz).differentiableAt.differentiableWithinAt⟩
    obtain ⟨δS, hδS, hS_diff⟩ := hS_open
    have hR_open : ∃ δ > 0, DifferentiableOn ℂ R (Metric.ball (0 : ℂ) δ) := by
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hR_ana.eventually_analyticAt
      exact ⟨r, hr, fun z hz => (hball z hz).differentiableAt.differentiableWithinAt⟩
    obtain ⟨δR, hδR, hR_diff⟩ := hR_open
    have h1 := taylorCoeff_pow_mul hδS hS_diff m m
    simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, taylorCoeff, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one] at h1
    have h2 := taylorCoeff_pow_mul hδR hR_diff m m
    simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, taylorCoeff, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one] at h2
    have hcomp_d : iteratedDeriv m (Q ∘ z_a) 0 = iteratedDeriv m (fun w => w ^ m * S w) 0 :=
      (hcomp_eq.iteratedDeriv m).self_of_nhds
    have hQ_d : iteratedDeriv m Q 0 = iteratedDeriv m (fun z => z ^ m * R z) 0 :=
      (Filter.EventuallyEq.iteratedDeriv (hR_eq : Q =ᶠ[𝓝 (0 : ℂ)] fun z => z ^ m * R z) m).self_of_nhds
    rw [← hcomp_d, hcomp m hm, zero_div] at h1
    rw [← hQ_d, ← hS0, ← h1] at h2
    have hfac : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    exact (div_eq_zero_iff.mp h2).resolve_right hfac

/-- The `m`-th Taylor coefficient of `z ↦ HFunc prof.D₀ (prof.truncProfile g) z ^ g` at `0`
equals `(targetEulerPS q prof g).coeff m`. -/
private lemma taylorCoeff_HFunc_pow_eq_targetEulerPS {q : ℕ} (hq : 2 ≤ q)
    (prof : StrictInteriorProfile q) {g : ℕ} (hg : 1 ≤ g) (m : ℕ) :
    taylorCoeff (fun z => HFunc prof.D₀ (prof.truncProfile g) z ^ g) m =
      ((PowerSeries.coeff m (targetEulerPS q prof g) : ℤ) : ℂ) := by
  -- For ‖z‖ < 1, HFunc(z)^g = ∏_{d=1}^{D₀} (1 - z^d)^{-⌊g b_d⌋}
  have hHg_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HFunc prof.D₀ (prof.truncProfile g) z ^ g =
      ∏ d ∈ Finset.Icc 1 prof.D₀, ((1 - z ^ d)⁻¹) ^ (Nat.floor ((g : ℝ) * prof.b d)) := by
    intro z hz
    have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    unfold HFunc
    rw [← Complex.exp_nat_mul, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hzd : ‖z ^ d‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hzn (by omega)
    have h1zd : 1 - z ^ d ≠ 0 := fun h0 => by
      have : ‖z ^ d‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
      linarith
    have htr : (g : ℂ) * (-(prof.truncProfile g d : ℂ) * Complex.log (1 - z ^ d)) =
        -((Nat.floor ((g : ℝ) * prof.b d) : ℕ) : ℂ) * Complex.log (1 - z ^ d) := by
      have hd_mem := Finset.mem_Icc.mp hd
      have hmulc : (g : ℂ) * (prof.truncProfile g d : ℂ) = ((Nat.floor ((g : ℝ) * prof.b d) : ℕ) : ℂ) := by
        simp only [StrictInteriorProfile.truncProfile, hd_mem.1, hd_mem.2, and_self, ↓reduceIte]
        have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hnonneg : 0 ≤ (g : ℝ) * prof.b d := mul_nonneg (Nat.cast_nonneg g) (prof.hb_nonneg d)
        have hfl_eq : Int.floor ((g : ℝ) * prof.b d) = (Nat.floor ((g : ℝ) * prof.b d) : ℤ) :=
          Int.floor_eq_iff.mpr ⟨Nat.floor_le hnonneg, by exact_mod_cast Nat.lt_floor_add_one ((g : ℝ) * prof.b d)⟩
        have hreal : (g : ℝ) * ((mkRat (Int.floor ((g : ℝ) * prof.b d)) g : ℚ) : ℝ) =
            (Nat.floor ((g : ℝ) * prof.b d) : ℝ) := by
          rw [hfl_eq, Rat.mkRat_eq_div]
          push_cast
          exact mul_div_cancel₀ _ hg_ne
        exact_mod_cast hreal
      calc (g : ℂ) * (-(prof.truncProfile g d : ℂ) * Complex.log (1 - z ^ d))
          = -((g : ℂ) * (prof.truncProfile g d : ℂ)) * Complex.log (1 - z ^ d) := by ring
        _ = -((Nat.floor ((g : ℝ) * prof.b d) : ℕ) : ℂ) * Complex.log (1 - z ^ d) := by rw [hmulc]
    rw [htr, neg_mul, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_log h1zd, inv_pow]
  -- Now match formal power series on ball 0 1:
  -- Let P(z) = ∏_{d=1}^{D₀} (1 - z^d)^{⌊g b_d⌋}. Then P(z) * H(z)^g = 1 on ball 0 1,
  -- and P_PS * targetEulerPS = 1 in ℤ[[X]]!
  let P_poly : Polynomial ℤ := ∏ d ∈ Finset.Icc 1 prof.D₀,
    (1 - Polynomial.X ^ d) ^ (Nat.floor ((g : ℝ) * prof.b d))
  have hP_mul_H : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (P_poly.map (algebraMap ℤ ℂ)).eval z * HFunc prof.D₀ (prof.truncProfile g) z ^ g = 1 := by
    intro z hz
    have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [hHg_eq z hz]
    simp only [P_poly, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hzd : ‖z ^ d‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hzn (by omega)
    have h1zd : 1 - z ^ d ≠ 0 := fun h0 => by
      have : ‖z ^ d‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
      linarith
    rw [← mul_pow, mul_inv_cancel₀ h1zd, one_pow]
  have hP_mul_PS : (P_poly : PowerSeries ℤ) * targetEulerPS q prof g = 1 := by
    have hP_coe : (P_poly : PowerSeries ℤ) =
        ∏ d ∈ Finset.Icc 1 prof.D₀, (1 - (PowerSeries.X : PowerSeries ℤ) ^ d) ^ (Nat.floor ((g : ℝ) * prof.b d)) := by
      change Polynomial.coeToPowerSeries.ringHom P_poly = _
      simp only [P_poly, map_prod, map_pow, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X]
    rw [hP_coe]
    unfold targetEulerPS
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [← mul_pow, ← val_oneSubXPowUnit (R := ℤ) hd1, Units.mul_inv, one_pow]
  have hP0 : (P_poly.coeff 0 : ℂ) = 1 := by
    have hP_eval0 : P_poly.eval 0 = 1 := by
      simp only [P_poly, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X]
      refine Finset.prod_eq_one fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      rw [zero_pow (by omega), sub_zero, one_pow]
    rw [← Polynomial.coeff_zero_eq_eval_zero] at hP_eval0
    rw [hP_eval0, Int.cast_one]
  -- By strong induction on m, taylorCoeff (H^g) m = (targetEulerPS.coeff m : ℂ)
  -- because both satisfy ∑_{j=0}^m P_poly.coeff (m - j) * c_j = δ_{m, 0}!
  have hH_diff : DifferentiableOn ℂ (fun z => HFunc prof.D₀ (prof.truncProfile g) z ^ g) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    refine (DifferentiableAt.pow ?_ g).differentiableWithinAt
    unfold HFunc
    refine DifferentiableAt.cexp ?_
    have hsum_d : ∀ s : Finset ℕ, (∀ d ∈ s, 1 ≤ d) →
        DifferentiableAt ℂ (fun w : ℂ => ∑ d ∈ s, -(prof.truncProfile g d : ℂ) * Complex.log (1 - w ^ d)) z := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert d t hdt ih =>
        intro ht
        have hsum_eq : (fun w : ℂ => ∑ x ∈ insert d t, -(prof.truncProfile g x : ℂ) * Complex.log (1 - w ^ x)) =
            (fun w : ℂ => (-(prof.truncProfile g d : ℂ) * Complex.log (1 - w ^ d)) +
              ∑ x ∈ t, -(prof.truncProfile g x : ℂ) * Complex.log (1 - w ^ x)) := by
          ext w; exact Finset.sum_insert hdt
        rw [hsum_eq]
        have hd1 : 1 ≤ d := ht d (Finset.mem_insert_self d t)
        have hre : 0 < (1 - z ^ d).re := by
          have hzd : ‖z ^ d‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hzn (by omega)
          simp only [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm (z ^ d)]
        have hsub_d : DifferentiableAt ℂ (fun w : ℂ => (1 : ℂ) - w ^ d) z :=
          (differentiableAt_const (1 : ℂ)).sub ((differentiableAt_id (𝕜 := ℂ)).pow d)
        exact ((hsub_d.clog (Or.inl hre)).const_mul _).add
          (ih fun x hx => ht x (Finset.mem_insert_of_mem hx))
    exact hsum_d (Finset.Icc 1 prof.D₀) fun d hd => (Finset.mem_Icc.mp hd).1
  -- Product rule for taylorCoeff at 0
  have hconv_H : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
      (P_poly.coeff k : ℂ) * taylorCoeff (fun z => HFunc prof.D₀ (prof.truncProfile g) z ^ g) (n - k) =
      if n = 0 then 1 else 0 := by
    intro n
    have hev : (fun z => (P_poly.map (algebraMap ℤ ℂ)).eval z * HFunc prof.D₀ (prof.truncProfile g) z ^ g) =ᶠ[𝓝 (0 : ℂ)]
        (fun _ => (1 : ℂ)) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1)))
        fun z hz => hP_mul_H z hz
    have hderiv_eq : iteratedDeriv n
        (fun z => (P_poly.map (algebraMap ℤ ℂ)).eval z * HFunc prof.D₀ (prof.truncProfile g) z ^ g) 0 =
        iteratedDeriv n (fun _ : ℂ => (1 : ℂ)) 0 := (hev.iteratedDeriv n).self_of_nhds
    have h1_d : iteratedDeriv n (fun _ : ℂ => (1 : ℂ)) 0 = if n = 0 then 1 else 0 := by
      cases n with
      | zero => simp
      | succ k => simp [iteratedDeriv_succ']
    have hleib := iteratedDeriv_mul (n := n)
      ((P_poly.map (algebraMap ℤ ℂ)).differentiable.contDiff.contDiffAt (x := (0 : ℂ)))
      ((hH_diff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1)))).contDiffAt.of_le le_top)
    change iteratedDeriv n ((fun x => (P_poly.map (algebraMap ℤ ℂ)).eval x) *
      (fun z => HFunc prof.D₀ (prof.truncProfile g) z ^ g)) 0 = _ at hderiv_eq
    rw [hleib, h1_d] at hderiv_eq
    have hfn : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hdiv := congrArg (· / (Nat.factorial n : ℂ)) hderiv_eq
    rw [Finset.sum_div] at hdiv
    have hrhs : (if n = 0 then (1 : ℂ) else 0) / (Nat.factorial n : ℂ) = if n = 0 then 1 else 0 := by
      split_ifs with hn0
      · subst hn0; simp
      · simp
    rw [hrhs] at hdiv
    rw [← hdiv]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hP_tc := taylorCoeff_polynomial_eval (P_poly.map (algebraMap ℤ ℂ)) k
    simp only [taylorCoeff, Polynomial.coeff_map, eq_intCast] at hP_tc
    have hchoose : (Nat.choose n k : ℂ) * (Nat.factorial k : ℂ) * (Nat.factorial (n - k) : ℂ) =
        (Nat.factorial n : ℂ) := by
      exact_mod_cast (by
        have := Nat.choose_mul_factorial_mul_factorial hkn
        linarith : Nat.choose n k * k.factorial * (n - k).factorial = n.factorial)
    have hfk : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfnk : (Nat.factorial (n - k) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hPk : iteratedDeriv k (fun z => (P_poly.map (algebraMap ℤ ℂ)).eval z) 0 =
        (Nat.factorial k : ℂ) * (P_poly.coeff k : ℂ) := by
      rw [← hP_tc]; field_simp [hfk]
    have hch_ne : (Nat.choose n k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    unfold taylorCoeff
    rw [hPk, ← hchoose]
    field_simp [hfk, hfnk, hch_ne]
  have hconv_PS : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
      (P_poly.coeff k : ℂ) * ((PowerSeries.coeff (n - k) (targetEulerPS q prof g) : ℤ) : ℂ) =
      if n = 0 then 1 else 0 := by
    intro n
    have h := congrArg (fun F => ((PowerSeries.coeff n F : ℤ) : ℂ)) hP_mul_PS
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a (P_poly : PowerSeries ℤ) * PowerSeries.coeff b (targetEulerPS q prof g))] at h
    push_cast at h
    have h1 : ((PowerSeries.coeff n (1 : PowerSeries ℤ) : ℤ) : ℂ) = if n = 0 then 1 else 0 := by
      rw [PowerSeries.coeff_one]; split_ifs <;> simp
    rw [h1] at h
    simpa [Polynomial.coeff_coe] using h
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h1 := hconv_H m
    have h2 := hconv_PS m
    rw [Finset.sum_range_succ'] at h1 h2
    simp only [Nat.sub_zero, hP0, one_mul] at h1 h2
    have hrest : ∑ k ∈ Finset.range m, (P_poly.coeff (k + 1) : ℂ) *
          taylorCoeff (fun z => HFunc prof.D₀ (prof.truncProfile g) z ^ g) (m - (k + 1)) =
        ∑ k ∈ Finset.range m, (P_poly.coeff (k + 1) : ℂ) *
          ((PowerSeries.coeff (m - (k + 1)) (targetEulerPS q prof g) : ℤ) : ℂ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : m - (k + 1) < m := by
        have := Finset.mem_range.mp hk; omega
      rw [ih _ hkm]
    rw [hrest] at h1
    linear_combination h1 - h2

/-! ### Lemma 2 (`lem:prefix`): Main Theorem -/

/-- Recursive definition of the unit-lower-triangular prefix weights `t_m` from Lemma 2. -/
private def prefixWeightRec (E : ℕ → ℕ → ℂ) (g : ℕ) : ℕ → ℂ
  | 0 => 0
  | m + 1 => -E g (m + 1) -
      ∑ j ∈ (Finset.Icc 1 m).attach,
        have _ : j.1 < m + 1 := Nat.lt_succ_of_le (Finset.mem_Icc.mp j.2).2
        prefixWeightRec E g j.1 * E (g - j.1) (m + 1 - j.1)
termination_by m => m

private lemma prefixWeightRec_zero (E : ℕ → ℕ → ℂ) (g : ℕ) : prefixWeightRec E g 0 = 0 := by
  rw [prefixWeightRec]

private lemma prefixWeightRec_pos (E : ℕ → ℕ → ℂ) (g : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    prefixWeightRec E g m = -E g m -
      ∑ j ∈ Finset.Icc 1 (m - 1), prefixWeightRec E g j * E (g - j) (m - j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [prefixWeightRec]
  simp only [Nat.add_sub_cancel]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 k) (fun j => prefixWeightRec E g j * E (g - j) (k + 1 - j))

set_option maxHeartbeats 2000000 in
/-- **Lemma 2 (`lem:prefix`, Exponentially Small Exact Prefix Weights):**
For all sufficiently large `g`, setting `K = KPrefix q prof g` and `a = prof.truncProfile g`,
there exists a unique tuple `(t_1, …, t_K) ∈ ℝ^K` (extended by `0` outside `1..K`) such that for
any `t : ℕ → ℝ` agreeing with it on `1..K`:
1. `(prefixRecip q prof a g t).coeff m = (targetEulerPS q prof g).coeff m` for all `0 ≤ m ≤ K`
   (i.e. `L(z) ≡ H_a(z)^g (mod z^{K+1})`);
2. the top `K` coefficients `p_m = (prefixPoly q prof a g t).coeff (g - m)` (`1 ≤ m ≤ K`)
   are integers determined solely by `t 1, …, t K`;
3. `|t j| ≤ 2 C₁ e^{-η g / 2}` for all `1 ≤ j ≤ K`. -/
theorem lemma_prefix {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) :
    ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g →
      let K := KPrefix q prof g
      let a := prof.truncProfile g
      ∃ t₀ : ℕ → ℝ,
        (∀ j ∈ Finset.Icc 1 K, |t₀ j| ≤ 2 * C1Const q prof * Real.exp (-(etaConst q prof * (g : ℝ) / 2))) ∧
        (∀ t : ℕ → ℝ, (∀ j ∈ Finset.Icc 1 K, t j = t₀ j) →
          (∀ m ≤ K, (prefixRecip q prof a g t).coeff m = ((PowerSeries.coeff m (targetEulerPS q prof g) : ℤ) : ℂ)) ∧
          (∀ m ∈ Finset.Icc 1 K, ∃ pm : ℤ,
            (prefixPoly q prof a g t).coeff (g - m) = (pm : ℝ) ∧
            ∀ t' : ℕ → ℝ, (∀ j ∈ Finset.Icc 1 K, t' j = t₀ j) →
              (prefixPoly q prof a g t').coeff (g - m) = (pm : ℝ))) ∧
        (∀ t : ℕ → ℝ,
          (∀ m ≤ K, (prefixRecip q prof a g t).coeff m = ((PowerSeries.coeff m (targetEulerPS q prof g) : ℤ) : ℂ)) →
          ∀ j ∈ Finset.Icc 1 K, t j = t₀ j) := by
  have hη : 0 < etaConst q prof := etaConst_pos hq prof
  have hC1 : 0 < C1Const q prof := C1Const_pos hq prof
  have hr_pos : 0 < rRad q prof := rRad_pos hq prof
  -- Choose G₀ large enough that g ≥ 2 and K * C₁ * exp(-η * (g - K)) ≤ 1/2
  have hlim : Filter.Tendsto (fun g : ℕ => (g : ℝ) * C1Const q prof * Real.exp (-(7 / 8 * etaConst q prof * (g : ℝ))))
      Filter.atTop (𝓝 0) := by
    have hpos : 0 < 7 / 8 * etaConst q prof := by positivity
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Filter.Tendsto (fun g : ℕ => (7 / 8 * etaConst q prof * (g : ℝ)) ^ 1 *
        Real.exp (-(7 / 8 * etaConst q prof * (g : ℝ)))) Filter.atTop (𝓝 0) :=
      h1.comp (Filter.Tendsto.const_mul_atTop hpos tendsto_natCast_atTop_atTop)
    have h3 := h2.const_mul (C1Const q prof / (7 / 8 * etaConst q prof))
    rw [mul_zero] at h3
    refine h3.congr fun g => ?_
    rw [pow_one]; field_simp [hpos.ne']
  obtain ⟨G₁, hG₁⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
  refine ⟨max 2 G₁, fun g hg => ?_⟩
  have hg2 : 2 ≤ g := le_trans (le_max_left _ _) hg
  have hg1 : G₁ ≤ g := le_trans (le_max_right _ _) hg
  have hsmall : (g : ℝ) * C1Const q prof * Real.exp (-(7 / 8 * etaConst q prof * (g : ℝ))) ≤ 1 / 2 := by
    have h := hG₁ g hg1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h.le
  dsimp only
  set K : ℕ := KPrefix q prof g
  set a : ℕ → ℝ := prof.truncProfile g
  have ha : prof.InBox a := prof.truncProfile_inBox (by omega)
  have hKg : K ≤ g := by
    have h1 := KPrefix_le_eighth hq prof g
    have h2 : (K : ℝ) ≤ (g : ℝ) := by linarith
    exact_mod_cast h2
  -- Obtain holomorphic inverse z_a on ball 0 (3r/2) from Lemma 5
  obtain ⟨z_a, hz_diff, hz0, hz'_0, hz_spec⟩ := lemma_rouche hq prof ha
  have hr32 : 0 < 3 / 2 * rRad q prof := by positivity
  have hcl_sub : Metric.closedBall (0 : ℂ) (rRad q prof) ⊆ Metric.ball (0 : ℂ) (3 / 2 * rRad q prof) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right]
    have hwn : ‖w‖ ≤ rRad q prof := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    linarith
  have hz_bound : ∀ w ∈ Metric.closedBall (0 : ℂ) (rRad q prof), ‖z_a w‖ ≤ r0Disk q prof :=
    fun w hw => (hz_spec w (hcl_sub hw)).2.1
  have hz_inv : ∀ w ∈ Metric.closedBall (0 : ℂ) (rRad q prof), wMap prof.D₀ a (z_a w) = w :=
    fun w hw => (hz_spec w (hcl_sub hw)).2.2.1
  -- Define ETilde h w = ERef q prof a h (z_a w)
  let ETilde : ℕ → ℂ → ℂ := fun h w => ERef q prof a h (z_a w)
  have hETilde_diff : ∀ h : ℕ, DifferentiableOn ℂ (ETilde h) (Metric.closedBall (0 : ℂ) (rRad q prof)) := by
    intro h
    exact ((proposition_estimates_disk hq prof ha h).2.1).comp
      (hz_diff.mono fun u hu => by
        rw [Metric.mem_ball, dist_zero_right]
        have hun : ‖u‖ ≤ rRad q prof := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
        linarith)
      (fun u hu => by rw [Metric.mem_closedBall, dist_zero_right]; exact hz_bound u hu)
  have hETilde_0 : ∀ h : ℕ, ETilde h 0 = 0 := fun h => by
    simp only [ETilde, hz0, (proposition_estimates_disk hq prof ha h).1]
  have hETilde_bound : ∀ h : ℕ, ∀ w ∈ Metric.closedBall (0 : ℂ) (rRad q prof),
      ‖ETilde h w‖ ≤ C1Const q prof * Real.exp (-(etaConst q prof * (h : ℝ))) := fun h w hw =>
    (proposition_estimates_disk hq prof ha h).2.2 (z_a w)
      (by rw [Metric.mem_closedBall, dist_zero_right]; exact hz_bound w hw)
  have hETilde_tc_bound : ∀ h n : ℕ,
      ‖taylorCoeff (ETilde h) n‖ ≤ C1Const q prof * Real.exp (-(etaConst q prof * (h : ℝ))) / rRad q prof ^ n :=
    fun h n => norm_taylorCoeff_le hr_pos (hETilde_diff h) (hETilde_bound h) n
  -- Real-valuedness of ETilde on (-r, r)
  have hETilde_real : ∀ h : ℕ, ∀ x : ℝ, |x| < rRad q prof → (ETilde h (x : ℂ)).im = 0 := by
    intro h x hx
    have hx_mem : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) (rRad q prof) := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hx.le
    -- First show z_a(x) is real: w_a(conj(z_a x)) = conj(w_a(z_a x)) = conj(x) = x, so by uniqueness conj(z_a x) = z_a x
    have hw_conj : ∀ z : ℂ, ‖z‖ ≤ r1Rad q prof → wMap prof.D₀ a (starRingEnd ℂ z) = starRingEnd ℂ (wMap prof.D₀ a z) := by
      intro z hzn
      have hr1_lt : r1Rad q prof < 1 / 2 := lt_of_le_of_lt (r1Rad_le_r0 q prof) (r0Disk_lt_half hq prof)
      unfold wMap HFunc
      rw [map_div₀, ← Complex.exp_conj, map_sum]
      congr 2
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      rw [map_mul, map_neg, Complex.conj_ofReal]
      congr 1
      have hzd : ‖z ^ d‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (by linarith) (by omega)
      have hre : 0 < (1 - z ^ d).re := by
        simp only [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm (z ^ d)]
      rw [← Complex.log_conj (1 - z ^ d) (by
        intro harg; have him := Complex.arg_eq_pi_iff.mp harg; linarith)]
      rw [map_sub, map_one, map_pow]
    -- Wait: uniqueness of z_a in lemma_rouche is on closedBall 0 r₁; use unique solution directly
    -- Even simpler: check that wMap(x) is real, and z_a(x) is real via conj_eq_iff_im
    have hz_real : (z_a (x : ℂ)).im = 0 := by
      have hx_open : (x : ℂ) ∈ Metric.ball (0 : ℂ) (3 / 2 * rRad q prof) := hcl_sub hx_mem
      obtain ⟨hzn1, _, hw_eq, huniq⟩ := hz_spec (x : ℂ) hx_open
      have hconj_in : starRingEnd ℂ (z_a (x : ℂ)) ∈ Metric.closedBall (0 : ℂ) (r1Rad q prof) := by
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_conj]; exact hzn1.le
      have hconj_w : wMap prof.D₀ a (starRingEnd ℂ (z_a (x : ℂ))) = (x : ℂ) := by
        rw [hw_conj (z_a (x : ℂ)) hzn1.le, hw_eq, Complex.conj_ofReal]
      have hconj_eq : starRingEnd ℂ (z_a (x : ℂ)) = z_a (x : ℂ) := huniq _ hconj_in hconj_w
      exact Complex.conj_eq_iff_im.mp hconj_eq
    -- Now L_{h,a}(z) and H_a(z) are real for real z
    have hL_real : ((LRef q prof a h).eval (z_a (x : ℂ))).im = 0 := by
      have hz_eq : z_a (x : ℂ) = ((z_a (x : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hz_real])
      rw [hz_eq, LRef_eval_eq_prod_quad hq prof ha h]
      have hcast : ∏ j ∈ Finset.range h,
          (1 - (2 * Real.sqrt q * Real.cos (TMapReal q prof a (uNode h j)) : ℂ) * ((z_a (x : ℂ)).re : ℂ) +
            (q : ℂ) * ((z_a (x : ℂ)).re : ℂ) ^ 2) =
          ((∏ j ∈ Finset.range h, (1 - 2 * Real.sqrt q * Real.cos (TMapReal q prof a (uNode h j)) * (z_a (x : ℂ)).re +
            (q : ℝ) * (z_a (x : ℂ)).re ^ 2) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_im]
    have hH_real : (HFunc prof.D₀ a (z_a (x : ℂ))).im = 0 := by
      have hz_eq : z_a (x : ℂ) = ((z_a (x : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hz_real])
      have hzn : |(z_a (x : ℂ)).re| < 1 := by
        have h1 := hz_bound (x : ℂ) hx_mem
        rw [hz_eq, Complex.norm_real, Real.norm_eq_abs] at h1
        exact lt_of_le_of_lt h1 (lt_trans (r0Disk_lt_half hq prof) (by norm_num))
      rw [hz_eq]; unfold HFunc
      have hsum_real : (∑ d ∈ Finset.Icc 1 prof.D₀, -(a d : ℂ) * Complex.log (1 - ((z_a (x : ℂ)).re : ℂ) ^ d)).im = 0 := by
        rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hpos : 0 < 1 - (z_a (x : ℂ)).re ^ d := by
          have habs : |(z_a (x : ℂ)).re ^ d| < 1 := by
            rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hzn (by omega)
          linarith [(abs_lt.mp habs).2]
        rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          ← Complex.ofReal_log hpos.le,
          show -((a d : ℂ)) * (Real.log (1 - (z_a (x : ℂ)).re ^ d) : ℂ) =
            (((-a d * Real.log (1 - (z_a (x : ℂ)).re ^ d) : ℝ) : ℂ)) by push_cast; ring,
          Complex.ofReal_im]
      rw [Complex.exp_im, hsum_real, Real.sin_zero, mul_zero]
    have hE_eq : ETilde h (x : ℂ) = (LRef q prof a h).eval (z_a (x : ℂ)) / HFunc prof.D₀ a (z_a (x : ℂ)) ^ h - 1 := rfl
    rw [hE_eq, Complex.sub_im, Complex.one_im, sub_zero]
    have hL_c : (LRef q prof a h).eval (z_a (x : ℂ)) = (((LRef q prof a h).eval (z_a (x : ℂ))).re : ℂ) :=
      Complex.ext rfl (by simp [hL_real])
    have hH_c : HFunc prof.D₀ a (z_a (x : ℂ)) = ((HFunc prof.D₀ a (z_a (x : ℂ))).re : ℂ) :=
      Complex.ext rfl (by simp [hH_real])
    rw [hL_c, hH_c, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_im]
  -- Define the unique unit-lower-triangular solution tC : ℕ → ℂ via strong recursion
  let tC : ℕ → ℂ := prefixWeightRec (fun h n => taylorCoeff (ETilde h) n) g
  have htC_zero : tC 0 = 0 := prefixWeightRec_zero _ g
  have htC_succ : ∀ m : ℕ, 1 ≤ m →
      tC m = -taylorCoeff (ETilde g) m -
        ∑ j ∈ Finset.Icc 1 (m - 1), tC j * taylorCoeff (ETilde (g - j)) (m - j) :=
    fun m hm => prefixWeightRec_pos _ g hm
  -- Show tC m is real for all m
  have htc_real : ∀ h n : ℕ, (taylorCoeff (ETilde h) n).im = 0 := fun h n => by
    unfold taylorCoeff
    have him := im_iteratedDeriv_eq_zero_of_real hr_pos
      ((hETilde_diff h).mono Metric.ball_subset_closedBall) (hETilde_real h) n
    have hEq : iteratedDeriv n (ETilde h) 0 = ((iteratedDeriv n (ETilde h) 0).re : ℂ) :=
      Complex.ext rfl (by simp [him])
    rw [hEq, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_im]
  have htC_real : ∀ m : ℕ, (tC m).im = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; rw [htC_zero, Complex.zero_im]
      · rw [htC_succ m (by omega), Complex.sub_im, Complex.neg_im, htc_real g m, neg_zero, zero_sub,
          neg_eq_zero, Complex.im_sum]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjm : j < m := by have := (Finset.mem_Icc.mp hj).2; omega
        rw [Complex.mul_im, ih j hjm, htc_real (g - j) (m - j)]; ring
  let t₀ : ℕ → ℝ := fun j => if j ∈ Finset.Icc 1 K then (tC j).re else 0
  have ht₀_eq : ∀ j ∈ Finset.Icc 1 K, (t₀ j : ℂ) = tC j := fun j hj => by
    simp only [t₀, hj, ↓reduceIte]
    exact Complex.ext rfl (by simp [htC_real j])
  -- Exponential bound: ∀ j ∈ Icc 1 K, |t₀ j| ≤ 2 C₁ e^{-η g / 2}
  have ht₀_bound : ∀ j ∈ Finset.Icc 1 K,
      |t₀ j| ≤ 2 * C1Const q prof * Real.exp (-(etaConst q prof * (g : ℝ) / 2)) := by
    by_cases hK0 : K = 0
    · intro j hj; simp only [hK0, Finset.mem_Icc] at hj; omega
    have hKne : (Finset.Icc 1 K).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    set M : ℝ := (Finset.Icc 1 K).sup' hKne (fun m => ‖tC m‖ * rRad q prof ^ m)
    have hM_nonneg : 0 ≤ M :=
      le_trans (by positivity : 0 ≤ ‖tC 1‖ * rRad q prof ^ 1)
        (Finset.le_sup' (f := fun m => ‖tC m‖ * rRad q prof ^ m) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
    have hM_le : ∀ m ∈ Finset.Icc 1 K,
        ‖tC m‖ * rRad q prof ^ m ≤
        C1Const q prof * Real.exp (-(etaConst q prof * (g : ℝ))) +
        (K : ℝ) * C1Const q prof * Real.exp (-(etaConst q prof * ((g - K : ℕ) : ℝ))) * M := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmK : m ≤ K := (Finset.mem_Icc.mp hm).2
      rw [htC_succ m hm1]
      have htri : ‖-taylorCoeff (ETilde g) m -
          ∑ j ∈ Finset.Icc 1 (m - 1), tC j * taylorCoeff (ETilde (g - j)) (m - j)‖ ≤
          ‖taylorCoeff (ETilde g) m‖ +
          ∑ j ∈ Finset.Icc 1 (m - 1), ‖tC j‖ * ‖taylorCoeff (ETilde (g - j)) (m - j)‖ := by
        calc _ ≤ ‖-taylorCoeff (ETilde g) m‖ +
                ‖∑ j ∈ Finset.Icc 1 (m - 1), tC j * taylorCoeff (ETilde (g - j)) (m - j)‖ := norm_sub_le _ _
          _ ≤ ‖taylorCoeff (ETilde g) m‖ +
                ∑ j ∈ Finset.Icc 1 (m - 1), ‖tC j * taylorCoeff (ETilde (g - j)) (m - j)‖ := by
                rw [norm_neg]; exact add_le_add le_rfl (norm_sum_le _ _)
          _ = _ := by simp_rw [norm_mul]
      have h1 : ‖taylorCoeff (ETilde g) m‖ * rRad q prof ^ m ≤
          C1Const q prof * Real.exp (-(etaConst q prof * (g : ℝ))) := by
        have hb := hETilde_tc_bound g m
        have hrp : 0 < rRad q prof ^ m := pow_pos hr_pos m
        have := mul_le_mul_of_nonneg_right hb hrp.le
        rwa [div_mul_cancel₀ _ hrp.ne'] at this
      have h2 : (∑ j ∈ Finset.Icc 1 (m - 1), ‖tC j‖ * ‖taylorCoeff (ETilde (g - j)) (m - j)‖) * rRad q prof ^ m ≤
          (K : ℝ) * C1Const q prof * Real.exp (-(etaConst q prof * ((g - K : ℕ) : ℝ))) * M := by
        rw [Finset.sum_mul]
        calc ∑ j ∈ Finset.Icc 1 (m - 1), ‖tC j‖ * ‖taylorCoeff (ETilde (g - j)) (m - j)‖ * rRad q prof ^ m
            ≤ ∑ _j ∈ Finset.Icc 1 (m - 1), C1Const q prof * Real.exp (-(etaConst q prof * ((g - K : ℕ) : ℝ))) * M := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
              have hjm : j ≤ m - 1 := (Finset.mem_Icc.mp hj).2
              have hjK : j ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hj1, by omega⟩
              have hr_split : rRad q prof ^ m = rRad q prof ^ j * rRad q prof ^ (m - j) := by
                rw [← pow_add, Nat.add_sub_cancel' (by omega)]
              have htc := hETilde_tc_bound (g - j) (m - j)
              have hrp : 0 < rRad q prof ^ (m - j) := pow_pos hr_pos (m - j)
              have htc_mul : ‖taylorCoeff (ETilde (g - j)) (m - j)‖ * rRad q prof ^ (m - j) ≤
                  C1Const q prof * Real.exp (-(etaConst q prof * ((g - j : ℕ) : ℝ))) := by
                have := mul_le_mul_of_nonneg_right htc hrp.le
                rwa [div_mul_cancel₀ _ hrp.ne'] at this
              have hexp_mono : Real.exp (-(etaConst q prof * ((g - j : ℕ) : ℝ))) ≤
                  Real.exp (-(etaConst q prof * ((g - K : ℕ) : ℝ))) := by
                refine Real.exp_le_exp.mpr ?_
                have hle : ((g - K : ℕ) : ℝ) ≤ ((g - j : ℕ) : ℝ) := by exact_mod_cast (by omega : g - K ≤ g - j)
                nlinarith
              have hMj : ‖tC j‖ * rRad q prof ^ j ≤ M := Finset.le_sup' (f := fun k => ‖tC k‖ * rRad q prof ^ k) hjK
              calc ‖tC j‖ * ‖taylorCoeff (ETilde (g - j)) (m - j)‖ * rRad q prof ^ m
                  = (‖taylorCoeff (ETilde (g - j)) (m - j)‖ * rRad q prof ^ (m - j)) * (‖tC j‖ * rRad q prof ^ j) := by
                    rw [hr_split]; ring
                _ ≤ (C1Const q prof * Real.exp (-(etaConst q prof * ((g - K : ℕ) : ℝ)))) * M := by
                    refine mul_le_mul (htc_mul.trans (by gcongr)) hMj (by positivity) (by positivity)
          _ = ((m - 1 : ℕ) : ℝ) * (C1Const q prof * Real.exp (-(etaConst q prof * ((g - K : ℕ) : ℝ))) * M) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          _ ≤ (K : ℝ) * (C1Const q prof * Real.exp (-(etaConst q prof * ((g - K : ℕ) : ℝ))) * M) := by
              have hle : ((m - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : m - 1 ≤ K)
              gcongr
          _ = (K : ℝ) * C1Const q prof * Real.exp (-(etaConst q prof * ((g - K : ℕ) : ℝ))) * M := by ring
      calc ‖-taylorCoeff (ETilde g) m -
              ∑ j ∈ Finset.Icc 1 (m - 1), tC j * taylorCoeff (ETilde (g - j)) (m - j)‖ * rRad q prof ^ m
          ≤ (‖taylorCoeff (ETilde g) m‖ +
              ∑ j ∈ Finset.Icc 1 (m - 1), ‖tC j‖ * ‖taylorCoeff (ETilde (g - j)) (m - j)‖) * rRad q prof ^ m :=
            mul_le_mul_of_nonneg_right htri (pow_nonneg hr_pos.le m)
        _ = ‖taylorCoeff (ETilde g) m‖ * rRad q prof ^ m +
            (∑ j ∈ Finset.Icc 1 (m - 1), ‖tC j‖ * ‖taylorCoeff (ETilde (g - j)) (m - j)‖) * rRad q prof ^ m := add_mul _ _ _
        _ ≤ _ := add_le_add h1 h2
    have hM_sup : M ≤ C1Const q prof * Real.exp (-(etaConst q prof * (g : ℝ))) +
        (K : ℝ) * C1Const q prof * Real.exp (-(etaConst q prof * ((g - K : ℕ) : ℝ))) * M :=
      Finset.sup'_le hKne _ hM_le
    have hcoeff_half : (K : ℝ) * C1Const q prof * Real.exp (-(etaConst q prof * ((g - K : ℕ) : ℝ))) ≤ 1 / 2 := by
      have hK8 := KPrefix_le_eighth hq prof g
      have hgK : 7 / 8 * (g : ℝ) ≤ ((g - K : ℕ) : ℝ) := by
        rw [Nat.cast_sub hKg]; linarith
      have hexp_le : Real.exp (-(etaConst q prof * ((g - K : ℕ) : ℝ))) ≤
          Real.exp (-(7 / 8 * etaConst q prof * (g : ℝ))) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hKg_r : (K : ℝ) ≤ (g : ℝ) := by linarith
      calc (K : ℝ) * C1Const q prof * Real.exp (-(etaConst q prof * ((g - K : ℕ) : ℝ)))
          ≤ (g : ℝ) * C1Const q prof * Real.exp (-(7 / 8 * etaConst q prof * (g : ℝ))) := by gcongr
        _ ≤ 1 / 2 := hsmall
    have hM_bound : M ≤ 2 * C1Const q prof * Real.exp (-(etaConst q prof * (g : ℝ))) := by nlinarith
    intro j hj
    have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
    have hnorm_eq : |t₀ j| = ‖tC j‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, ht₀_eq j hj]
    rw [hnorm_eq]
    have hMj : ‖tC j‖ * rRad q prof ^ j ≤ M := Finset.le_sup' (f := fun k => ‖tC k‖ * rRad q prof ^ k) hj
    have hr_lt1 : rRad q prof < 1 := lt_trans (rRad_lt_sixth hq prof) (by norm_num)
    have hr_mono : rRad q prof ^ K ≤ rRad q prof ^ j := pow_le_pow_of_le_one hr_pos.le hr_lt1.le hjK
    have hrK_pos : 0 < rRad q prof ^ K := pow_pos hr_pos K
    have hj_le : ‖tC j‖ ≤ M / rRad q prof ^ K := by
      rw [le_div_iff₀ hrK_pos]
      calc ‖tC j‖ * rRad q prof ^ K ≤ ‖tC j‖ * rRad q prof ^ j :=
            mul_le_mul_of_nonneg_left hr_mono (norm_nonneg _)
        _ ≤ M := hMj
    have hinv_rK : (rRad q prof ^ K)⁻¹ ≤ Real.exp (etaConst q prof * (g : ℝ) / 2) := by
      rw [← inv_pow, ← one_div]
      have h1 : (1 / rRad q prof) ^ K = Real.exp ((K : ℝ) * Real.log (1 / rRad q prof)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
      rw [h1]
      refine Real.exp_le_exp.mpr ?_
      have hK_le : (K : ℝ) ≤ deltaConst q prof * (g : ℝ) :=
        Nat.floor_le (mul_nonneg (deltaConst_pos hq prof).le (Nat.cast_nonneg g))
      have hlog_pos : 0 < Real.log (1 / rRad q prof) :=
        Real.log_pos (by rw [one_lt_div hr_pos]; exact hr_lt1)
      have hdl := deltaConst_mul_log_le hq prof
      calc (K : ℝ) * Real.log (1 / rRad q prof)
          ≤ deltaConst q prof * (g : ℝ) * Real.log (1 / rRad q prof) := by gcongr
        _ = (deltaConst q prof * Real.log (1 / rRad q prof)) * (g : ℝ) := by ring
        _ ≤ (etaConst q prof / 4) * (g : ℝ) := by gcongr
        _ ≤ etaConst q prof * (g : ℝ) / 2 := by nlinarith
    calc ‖tC j‖ ≤ M * (rRad q prof ^ K)⁻¹ := by rwa [div_eq_mul_inv] at hj_le
      _ ≤ (2 * C1Const q prof * Real.exp (-(etaConst q prof * (g : ℝ)))) *
            Real.exp (etaConst q prof * (g : ℝ) / 2) :=
          mul_le_mul hM_bound hinv_rK (by positivity) (by positivity)
      _ = 2 * C1Const q prof * (Real.exp (-(etaConst q prof * (g : ℝ))) * Real.exp (etaConst q prof * (g : ℝ) / 2)) := by ring
      _ = 2 * C1Const q prof * Real.exp (-(etaConst q prof * (g : ℝ) / 2)) := by
          rw [← Real.exp_add]; congr 2; ring
  -- Key equivalence for any t : ℕ → ℝ:
  -- (∀ m ≤ K, (prefixRecip ... t).coeff m = (targetEulerPS ...).coeff m) ↔ (∀ j ∈ Icc 1 K, t j = t₀ j)
  have hequiv : ∀ t : ℕ → ℝ,
      (∀ m ≤ K, (prefixRecip q prof a g t).coeff m = ((PowerSeries.coeff m (targetEulerPS q prof g) : ℤ) : ℂ)) ↔
      (∀ j ∈ Finset.Icc 1 K, t j = t₀ j) := by
    intro t
    -- Define Q(z) = L(z) / H_a(z)^g - 1 on ball 0 r₁
    let Q : ℂ → ℂ := fun z => (prefixRecip q prof a g t).eval z / HFunc prof.D₀ a z ^ g - 1
    have hH_diff_r0 : DifferentiableOn ℂ (HFunc prof.D₀ a) (Metric.closedBall (0 : ℂ) (r0Disk q prof)) := by
      intro z hz
      have hzn : ‖z‖ < 1 := lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
        (lt_trans (r0Disk_lt_half hq prof) (by norm_num))
      unfold HFunc
      refine (DifferentiableAt.cexp ?_).differentiableWithinAt
      have hsum_d : ∀ s : Finset ℕ, (∀ d ∈ s, 1 ≤ d) →
          DifferentiableAt ℂ (fun w : ℂ => ∑ d ∈ s, -(a d : ℂ) * Complex.log (1 - w ^ d)) z := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert d u hdu ih =>
          intro hu
          have hsum_eq : (fun w : ℂ => ∑ x ∈ insert d u, -(a x : ℂ) * Complex.log (1 - w ^ x)) =
              (fun w : ℂ => (-(a d : ℂ) * Complex.log (1 - w ^ d)) +
                ∑ x ∈ u, -(a x : ℂ) * Complex.log (1 - w ^ x)) := by
            ext w; exact Finset.sum_insert hdu
          rw [hsum_eq]
          have hd1 : 1 ≤ d := hu d (Finset.mem_insert_self d u)
          have hre : 0 < (1 - z ^ d).re := by
            have hzd : ‖z ^ d‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hzn (by omega)
            simp only [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm (z ^ d)]
          have hsub_d : DifferentiableAt ℂ (fun w : ℂ => (1 : ℂ) - w ^ d) z :=
            (differentiableAt_const (1 : ℂ)).sub ((differentiableAt_id (𝕜 := ℂ)).pow d)
          exact ((hsub_d.clog (Or.inl hre)).const_mul _).add
            (ih fun x hx => hu x (Finset.mem_insert_of_mem hx))
      exact hsum_d (Finset.Icc 1 prof.D₀) fun d hd => (Finset.mem_Icc.mp hd).1
    have hQ_diff : DifferentiableOn ℂ Q (Metric.closedBall (0 : ℂ) (r0Disk q prof)) :=
      (((prefixRecip q prof a g t).differentiable.differentiableOn).div
        (hH_diff_r0.pow g) (fun z _ => pow_ne_zero g (Complex.exp_ne_zero _))).sub (differentiableOn_const 1)
    have hQ_ana : AnalyticAt ℂ Q 0 :=
      (hQ_diff.mono Metric.ball_subset_closedBall).analyticAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (r0Disk_pos hq prof)))
    have hz_ana : AnalyticAt ℂ z_a 0 :=
      hz_diff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr32))
    -- Express (Q ∘ z_a)(w) = ETilde g w + ∑_{j=1}^g t_j w^j (1 + ETilde (g - j) w) on closedBall 0 r
    have hQz_eq : ∀ w ∈ Metric.closedBall (0 : ℂ) (rRad q prof),
        (Q ∘ z_a) w = ETilde g w +
          ∑ j ∈ Finset.Icc 1 g, (t j : ℂ) * w ^ j * (1 + ETilde (g - j) w) := by
      intro w hw
      simp only [Function.comp_def, Q, ETilde, ERef, prefixRecip]
      have hsum_ev : (∑ j ∈ Finset.Icc 1 g, Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j)).eval (z_a w) =
          ∑ j ∈ Finset.Icc 1 g, (Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j)).eval (z_a w) :=
        map_sum (Polynomial.evalRingHom (z_a w)) _ _
      rw [Polynomial.eval_add, hsum_ev, add_div, Finset.sum_div]
      have h1 : (LRef q prof a g).eval (z_a w) / HFunc prof.D₀ a (z_a w) ^ g +
          (∑ j ∈ Finset.Icc 1 g, (Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j)).eval (z_a w) /
            HFunc prof.D₀ a (z_a w) ^ g) - 1 =
          ((LRef q prof a g).eval (z_a w) / HFunc prof.D₀ a (z_a w) ^ g - 1) +
          ∑ j ∈ Finset.Icc 1 g, (Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j)).eval (z_a w) /
            HFunc prof.D₀ a (z_a w) ^ g := by ring
      rw [h1]; congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjg : j ≤ g := (Finset.mem_Icc.mp hj).2
      simp only [Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hw_eq : z_a w / HFunc prof.D₀ a (z_a w) = w := hz_inv w hw
      have hwj : w ^ j = z_a w ^ j / HFunc prof.D₀ a (z_a w) ^ j := by
        calc w ^ j = (z_a w / HFunc prof.D₀ a (z_a w)) ^ j := congrArg (· ^ j) hw_eq.symm
          _ = z_a w ^ j / HFunc prof.D₀ a (z_a w) ^ j := div_pow _ _ _
      have hH_split : HFunc prof.D₀ a (z_a w) ^ g = HFunc prof.D₀ a (z_a w) ^ j * HFunc prof.D₀ a (z_a w) ^ (g - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hjg]
      have hHne : HFunc prof.D₀ a (z_a w) ≠ 0 := Complex.exp_ne_zero _
      rw [hH_split, hwj]
      field_simp [hHne]; ring
    -- Compute taylorCoeff (Q ∘ z_a) m for 1 ≤ m ≤ K
    have hQz_tc : ∀ m ∈ Finset.Icc 1 K,
        taylorCoeff (Q ∘ z_a) m =
        taylorCoeff (ETilde g) m + (t m : ℂ) +
        ∑ j ∈ Finset.Icc 1 (m - 1), (t j : ℂ) * taylorCoeff (ETilde (g - j)) (m - j) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmK : m ≤ K := (Finset.mem_Icc.mp hm).2
      have hev : (Q ∘ z_a) =ᶠ[𝓝 (0 : ℂ)]
          (fun w => ETilde g w + ∑ j ∈ Finset.Icc 1 g, (t j : ℂ) * w ^ j * (1 + ETilde (g - j) w)) :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
          fun w hw => hQz_eq w (Metric.ball_subset_closedBall hw)
      have htc_eq : taylorCoeff (Q ∘ z_a) m =
          taylorCoeff (fun w => ETilde g w + ∑ j ∈ Finset.Icc 1 g, (t j : ℂ) * w ^ j * (1 + ETilde (g - j) w)) m := by
        unfold taylorCoeff; rw [(hev.iteratedDeriv m).self_of_nhds]
      rw [htc_eq]
      -- Expand taylorCoeff of sum
      have hterm_diff : ∀ j ∈ Finset.Icc 1 g,
          DifferentiableOn ℂ (fun w : ℂ => (t j : ℂ) * w ^ j * (1 + ETilde (g - j) w)) (Metric.ball (0 : ℂ) (rRad q prof)) :=
        fun j _ => ((differentiableOn_const _).mul (differentiableOn_id.pow j)).mul
          ((differentiableOn_const 1).add ((hETilde_diff (g - j)).mono Metric.ball_subset_closedBall))
      have hsum_diff : DifferentiableOn ℂ (fun w : ℂ => ∑ j ∈ Finset.Icc 1 g, (t j : ℂ) * w ^ j * (1 + ETilde (g - j) w))
          (Metric.ball (0 : ℂ) (rRad q prof)) := by
        intro w hw
        have hsum_d : ∀ s : Finset ℕ, (∀ j ∈ s, DifferentiableAt ℂ (fun u => (t j : ℂ) * u ^ j * (1 + ETilde (g - j) u)) w) →
            DifferentiableAt ℂ (fun u => ∑ j ∈ s, (t j : ℂ) * u ^ j * (1 + ETilde (g - j) u)) w := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert j u hju ih =>
            intro hu
            have hEq : (fun x => ∑ k ∈ insert j u, (t k : ℂ) * x ^ k * (1 + ETilde (g - k) x)) =
                (fun x => (t j : ℂ) * x ^ j * (1 + ETilde (g - j) x) +
                  ∑ k ∈ u, (t k : ℂ) * x ^ k * (1 + ETilde (g - k) x)) := by
              ext x; exact Finset.sum_insert hju
            rw [hEq]
            exact (hu j (Finset.mem_insert_self j u)).add (ih fun k hk => hu k (Finset.mem_insert_of_mem hk))
        exact (hsum_d (Finset.Icc 1 g) fun j hj =>
          (hterm_diff j hj).differentiableAt (Metric.isOpen_ball.mem_nhds hw)).differentiableWithinAt
      have hadd_tc : taylorCoeff (fun w => ETilde g w + ∑ j ∈ Finset.Icc 1 g, (t j : ℂ) * w ^ j * (1 + ETilde (g - j) w)) m =
          taylorCoeff (ETilde g) m +
          taylorCoeff (fun w => ∑ j ∈ Finset.Icc 1 g, (t j : ℂ) * w ^ j * (1 + ETilde (g - j) w)) m := by
        unfold taylorCoeff
        have h1 : ContDiffAt ℂ m (ETilde g) 0 :=
          (((hETilde_diff g).mono Metric.ball_subset_closedBall).analyticAt
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))).contDiffAt.of_le le_top
        have h2 : ContDiffAt ℂ m (fun w => ∑ j ∈ Finset.Icc 1 g, (t j : ℂ) * w ^ j * (1 + ETilde (g - j) w)) 0 :=
          (hsum_diff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))).contDiffAt.of_le le_top
        rw [iteratedDeriv_fun_add h1 h2, add_div]
      rw [hadd_tc]
      have hfinset_tc : ∀ s : Finset ℕ, (∀ j ∈ s, j ∈ Finset.Icc 1 g) →
          taylorCoeff (fun w => ∑ j ∈ s, (t j : ℂ) * w ^ j * (1 + ETilde (g - j) w)) m =
          ∑ j ∈ s, taylorCoeff (fun w => (t j : ℂ) * w ^ j * (1 + ETilde (g - j) w)) m := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => intro _; simp [taylorCoeff]
        | insert j u hju ih =>
          intro hu
          have hEq : (fun w => ∑ k ∈ insert j u, (t k : ℂ) * w ^ k * (1 + ETilde (g - k) w)) =
              (fun w => (t j : ℂ) * w ^ j * (1 + ETilde (g - j) w) +
                ∑ k ∈ u, (t k : ℂ) * w ^ k * (1 + ETilde (g - k) w)) := by
            ext w; exact Finset.sum_insert hju
          rw [hEq, Finset.sum_insert hju]
          have hc1 : ContDiffAt ℂ m (fun w => (t j : ℂ) * w ^ j * (1 + ETilde (g - j) w)) 0 :=
            ((hterm_diff j (hu j (Finset.mem_insert_self j u))).analyticAt
              (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))).contDiffAt.of_le le_top
          have hc2 : ContDiffAt ℂ m (fun w => ∑ k ∈ u, (t k : ℂ) * w ^ k * (1 + ETilde (g - k) w)) 0 := by
            have hd : DifferentiableOn ℂ (fun w => ∑ k ∈ u, (t k : ℂ) * w ^ k * (1 + ETilde (g - k) w))
                (Metric.ball (0 : ℂ) (rRad q prof)) := by
              intro w hw
              have hsd : ∀ s' : Finset ℕ, (∀ k ∈ s', k ∈ Finset.Icc 1 g) →
                  DifferentiableAt ℂ (fun x => ∑ k ∈ s', (t k : ℂ) * x ^ k * (1 + ETilde (g - k) x)) w := by
                intro s'; induction s' using Finset.induction_on with
                | empty => intro _; simp
                | insert k v hkv ihv =>
                  intro hv
                  have hE : (fun x => ∑ l ∈ insert k v, (t l : ℂ) * x ^ l * (1 + ETilde (g - l) x)) =
                      (fun x => (t k : ℂ) * x ^ k * (1 + ETilde (g - k) x) +
                        ∑ l ∈ v, (t l : ℂ) * x ^ l * (1 + ETilde (g - l) x)) := by
                    ext x; exact Finset.sum_insert hkv
                  rw [hE]
                  exact ((hterm_diff k (hv k (Finset.mem_insert_self k v))).differentiableAt
                    (Metric.isOpen_ball.mem_nhds hw)).add
                    (ihv fun l hl => hv l (Finset.mem_insert_of_mem hl))
              exact (hsd u fun k hk => hu k (Finset.mem_insert_of_mem hk)).differentiableWithinAt
            exact (hd.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))).contDiffAt.of_le le_top
          have hstep : taylorCoeff (fun w => (t j : ℂ) * w ^ j * (1 + ETilde (g - j) w) +
                ∑ k ∈ u, (t k : ℂ) * w ^ k * (1 + ETilde (g - k) w)) m =
              taylorCoeff (fun w => (t j : ℂ) * w ^ j * (1 + ETilde (g - j) w)) m +
              taylorCoeff (fun w => ∑ k ∈ u, (t k : ℂ) * w ^ k * (1 + ETilde (g - k) w)) m := by
            unfold taylorCoeff; rw [iteratedDeriv_fun_add hc1 hc2, add_div]
          rw [hstep, ih fun k hk => hu k (Finset.mem_insert_of_mem hk)]
      rw [hfinset_tc (Finset.Icc 1 g) fun _ hj => hj]
      have hterm_tc : ∀ j ∈ Finset.Icc 1 g,
          taylorCoeff (fun w => (t j : ℂ) * w ^ j * (1 + ETilde (g - j) w)) m =
          if m < j then 0
          else if m = j then (t j : ℂ)
          else (t j : ℂ) * taylorCoeff (ETilde (g - j)) (m - j) := by
        intro j _
        have hrew : (fun w : ℂ => (t j : ℂ) * w ^ j * (1 + ETilde (g - j) w)) =
            (fun w : ℂ => (t j : ℂ) * (w ^ j * (1 + ETilde (g - j) w))) := by ext w; ring
        rw [hrew]
        have hconst : taylorCoeff (fun w => (t j : ℂ) * (w ^ j * (1 + ETilde (g - j) w))) m =
            (t j : ℂ) * taylorCoeff (fun w => w ^ j * (1 + ETilde (g - j) w)) m := by
          unfold taylorCoeff; rw [iteratedDeriv_const_mul_field, mul_div_assoc]
        have hdiff_1E : DifferentiableOn ℂ (fun w : ℂ => (1 : ℂ) + ETilde (g - j) w) (Metric.ball (0 : ℂ) (rRad q prof)) :=
          fun w hw => (differentiableWithinAt_const (1 : ℂ)).add
            (((hETilde_diff (g - j)).mono Metric.ball_subset_closedBall) w hw)
        rw [hconst, taylorCoeff_pow_mul hr_pos hdiff_1E j m]
        by_cases hlt : m < j
        · rw [if_pos hlt, if_pos hlt, mul_zero]
        · rw [if_neg hlt, if_neg hlt]
          by_cases heq : m = j
          · rw [if_pos heq, heq, Nat.sub_self]
            simp [taylorCoeff, iteratedDeriv_zero, hETilde_0]
          · rw [if_neg heq]
            have hpos : 1 ≤ m - j := by omega
            have h1_zero : taylorCoeff (fun w : ℂ => 1 + ETilde (g - j) w) (m - j) =
                taylorCoeff (ETilde (g - j)) (m - j) := by
              unfold taylorCoeff
              have hc : ContDiffAt ℂ (m - j) (ETilde (g - j)) 0 :=
                (((hETilde_diff (g - j)).mono Metric.ball_subset_closedBall).analyticAt
                  (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))).contDiffAt.of_le le_top
              rw [iteratedDeriv_fun_add contDiffAt_const hc]
              have h1d : iteratedDeriv (m - j) (fun _ : ℂ => (1 : ℂ)) 0 = 0 := by
                cases hmj : m - j with
                | zero => omega
                | succ r => simp [iteratedDeriv_succ']
              rw [h1d, zero_add]
            rw [h1_zero]
      rw [Finset.sum_congr rfl hterm_tc]
      have hsplit1 : Finset.Icc 1 g = Finset.Icc 1 (m - 1) ∪ ({m} ∪ Finset.Icc (m + 1) g) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
      have hdisj1 : Disjoint (Finset.Icc 1 (m - 1)) ({m} ∪ Finset.Icc (m + 1) g) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hj1 hj2; omega
      have hdisj2 : Disjoint ({m} : Finset ℕ) (Finset.Icc (m + 1) g) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_singleton, Finset.mem_Icc] at hj1 hj2; omega
      rw [hsplit1, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
      have hmid : (if m < m then (0 : ℂ) else if m = m then (t m : ℂ) else (t m : ℂ) * taylorCoeff (ETilde (g - m)) (m - m)) =
          (t m : ℂ) := by simp
      have hhi : ∑ j ∈ Finset.Icc (m + 1) g,
          (if m < j then (0 : ℂ) else if m = j then (t j : ℂ) else (t j : ℂ) * taylorCoeff (ETilde (g - j)) (m - j)) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [if_pos (by have := (Finset.mem_Icc.mp hj).1; omega)]
      have hlo : ∑ j ∈ Finset.Icc 1 (m - 1),
          (if m < j then (0 : ℂ) else if m = j then (t j : ℂ) else (t j : ℂ) * taylorCoeff (ETilde (g - j)) (m - j)) =
          ∑ j ∈ Finset.Icc 1 (m - 1), (t j : ℂ) * taylorCoeff (ETilde (g - j)) (m - j) :=
        Finset.sum_congr rfl fun j hj => by
          have hjm : j < m := by have := (Finset.mem_Icc.mp hj).2; omega
          rw [if_neg (by omega), if_neg (by omega)]
      rw [hmid, hhi, hlo]; ring
    -- Also Q(z_a 0) = Q 0 = 0
    have hQz0 : (Q ∘ z_a) 0 = 0 := by
      rw [hQz_eq 0 (Metric.mem_closedBall_self hr_pos.le), hETilde_0 g]
      have hsum0 : ∑ j ∈ Finset.Icc 1 g, (t j : ℂ) * (0 : ℂ) ^ j * (1 + ETilde (g - j) 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          rw [zero_pow (by omega), mul_zero, zero_mul]
      rw [hsum0, add_zero]
    -- Now prove both directions of hequiv
    constructor
    · -- (→) If L ≡ H_a^g (mod z^{K+1}), then Q^(m)(0) = 0 for m ≤ K, so (Q ∘ z_a)^(m)(0) = 0, so t_j = t₀_j
      intro hmatch
      have hL_eq_H : ∀ m ≤ K, iteratedDeriv m (fun z => (prefixRecip q prof a g t).eval z - HFunc prof.D₀ a z ^ g) 0 = 0 := by
        intro m hm
        have hc1 : ContDiffAt ℂ m (fun z => (prefixRecip q prof a g t).eval z) 0 :=
          (prefixRecip q prof a g t).differentiable.contDiff.contDiffAt
        have hc2 : ContDiffAt ℂ m (fun z => HFunc prof.D₀ a z ^ g) 0 :=
          (((hH_diff_r0.pow g).mono Metric.ball_subset_closedBall).analyticAt
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (r0Disk_pos hq prof)))).contDiffAt.of_le le_top
        rw [iteratedDeriv_fun_sub hc1 hc2]
        have h1 := taylorCoeff_polynomial_eval (prefixRecip q prof a g t) m
        have h2 := taylorCoeff_HFunc_pow_eq_targetEulerPS hq prof (by omega : 1 ≤ g) m
        have h3 := hmatch m hm
        unfold taylorCoeff at h1 h2
        have hfac : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have h1' : iteratedDeriv m (fun z => (prefixRecip q prof a g t).eval z) 0 =
            (Nat.factorial m : ℂ) * (prefixRecip q prof a g t).coeff m := by
          rw [← h1]; field_simp [hfac]
        have h2' : iteratedDeriv m (fun z => HFunc prof.D₀ a z ^ g) 0 =
            (Nat.factorial m : ℂ) * ((PowerSeries.coeff m (targetEulerPS q prof g) : ℤ) : ℂ) := by
          change iteratedDeriv m (fun z => HFunc prof.D₀ a z ^ g) 0 / (Nat.factorial m : ℂ) = _ at h2
          rw [← h2]; field_simp [hfac]
        rw [h1', h2', h3, sub_self]
      have hQ_zero : ∀ m ≤ K, iteratedDeriv m Q 0 = 0 := by
        intro m hm
        have hQ_rew : Q = fun z => (HFunc prof.D₀ a z ^ g)⁻¹ *
            ((prefixRecip q prof a g t).eval z - HFunc prof.D₀ a z ^ g) := by
          ext z; simp only [Q]
          have hne : HFunc prof.D₀ a z ^ g ≠ 0 := pow_ne_zero g (Complex.exp_ne_zero _)
          field_simp [hne]
        rw [hQ_rew]
        have hc1 : ContDiffAt ℂ m (fun z => (HFunc prof.D₀ a z ^ g)⁻¹) 0 :=
          ((((hH_diff_r0.pow g).inv (fun z _ => pow_ne_zero g (Complex.exp_ne_zero _))).mono Metric.ball_subset_closedBall).analyticAt
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (r0Disk_pos hq prof)))).contDiffAt.of_le le_top
        have hc2 : ContDiffAt ℂ m (fun z => (prefixRecip q prof a g t).eval z - HFunc prof.D₀ a z ^ g) 0 :=
          ((prefixRecip q prof a g t).differentiable.contDiff.contDiffAt).sub
            ((((hH_diff_r0.pow g).mono Metric.ball_subset_closedBall).analyticAt
              (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (r0Disk_pos hq prof)))).contDiffAt.of_le le_top)
        rw [iteratedDeriv_fun_mul hc1 hc2]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hmk : m - k ≤ K := by omega
        rw [hL_eq_H (m - k) hmk]; ring
      -- Hence (Q ∘ z_a)^(m)(0) = 0 for all m ≤ K
      have hQz_zero : ∀ m ≤ K, iteratedDeriv m (Q ∘ z_a) 0 = 0 := by
        have hH0 : HFunc prof.D₀ a 0 = 1 := by
          unfold HFunc
          rw [Finset.sum_eq_zero fun d hd => by
            rw [zero_pow (by have := (Finset.mem_Icc.mp hd).1; omega), sub_zero, Complex.log_one, mul_zero],
            Complex.exp_zero]
        have hw_ana : AnalyticAt ℂ (wMap prof.D₀ a) 0 := by
          have hw_diff : DifferentiableOn ℂ (wMap prof.D₀ a) (Metric.ball (0 : ℂ) (r0Disk q prof)) :=
            differentiableOn_id.div (hH_diff_r0.mono Metric.ball_subset_closedBall) fun _ _ => Complex.exp_ne_zero _
          exact hw_diff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (r0Disk_pos hq prof)))
        have hw0 : wMap prof.D₀ a 0 = 0 := by simp [wMap, hH0]
        have hw' : deriv (wMap prof.D₀ a) 0 = 1 := by
          have h1 : HasDerivAt (wMap prof.D₀ a) 1 0 := by
            have hd := (hasDerivAt_id (0 : ℂ)).fun_div
              ((hH_diff_r0.mono Metric.ball_subset_closedBall).differentiableAt
                (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (r0Disk_pos hq prof)))).hasDerivAt
              (Complex.exp_ne_zero _)
            have hd' : HasDerivAt (fun z : ℂ => z / HFunc prof.D₀ a z) 1 0 := by
              simpa [hH0] using hd
            exact hd'
          exact h1.deriv
        have hcomp_id : ((Q ∘ z_a) ∘ wMap prof.D₀ a) =ᶠ[𝓝 (0 : ℂ)] Q := by
          have hcont : ContinuousAt (wMap prof.D₀ a) 0 := hw_ana.continuousAt
          have hmem : ∀ᶠ z in 𝓝 (0 : ℂ), wMap prof.D₀ a z ∈ Metric.ball (0 : ℂ) (rRad q prof) :=
            hcont.eventually (by rw [hw0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
          have hmem2 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.closedBall (0 : ℂ) (r1Rad q prof) :=
            Metric.closedBall_mem_nhds 0 (r1Rad_pos hq prof)
          refine (hmem.and hmem2).mono fun z ⟨hz1, hz2⟩ => ?_
          simp only [Function.comp_def]
          have hzeq : z = z_a (wMap prof.D₀ a z) :=
            (hz_spec (wMap prof.D₀ a z) (hcl_sub (Metric.ball_subset_closedBall hz1))).2.2.2 z hz2 rfl
          rw [← hzeq]
        have hQz_ana : AnalyticAt ℂ (Q ∘ z_a) 0 := (by rwa [hz0] : AnalyticAt ℂ Q (z_a 0)).comp hz_ana
        refine iteratedDeriv_eq_zero_of_comp_eq_zero hQz_ana hw_ana hw0 hw' fun m hm => ?_
        rw [(hcomp_id.iteratedDeriv m).self_of_nhds]
        exact hQ_zero m hm
      -- Induct on j ∈ Icc 1 K to show t j = t₀ j
      intro j hj
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
        have htc0 : taylorCoeff (Q ∘ z_a) j = 0 := by
          unfold taylorCoeff; rw [hQz_zero j hjK, zero_div]
        rw [hQz_tc j hj] at htc0
        have hsum_eq : ∑ l ∈ Finset.Icc 1 (j - 1), (t l : ℂ) * taylorCoeff (ETilde (g - l)) (j - l) =
            ∑ l ∈ Finset.Icc 1 (j - 1), tC l * taylorCoeff (ETilde (g - l)) (j - l) := by
          refine Finset.sum_congr rfl fun l hl => ?_
          have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
          have hlj : l < j := by have := (Finset.mem_Icc.mp hl).2; omega
          have hlK : l ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hl1, by omega⟩
          rw [ih l hlj hlK, ht₀_eq l hlK]
        rw [hsum_eq] at htc0
        have htC_eq : (t j : ℂ) = tC j := by
          rw [htC_succ j hj1]; linear_combination htc0
        have hre := congrArg Complex.re htC_eq
        rw [← ht₀_eq j hj] at htC_eq
        exact_mod_cast htC_eq
    · -- (←) If t j = t₀ j for all j ∈ Icc 1 K, then taylorCoeff (Q ∘ z_a) m = 0 for all m ≤ K,
      -- so iteratedDeriv m Q 0 = 0 for all m ≤ K, so L ≡ H_a^g (mod z^{K+1})!
      intro htagree
      have hQz_zero : ∀ m ≤ K, iteratedDeriv m (Q ∘ z_a) 0 = 0 := by
        intro m hm
        by_cases hm0 : m = 0
        · subst hm0; simpa [iteratedDeriv_zero] using hQz0
        · have hm_mem : m ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, hm⟩
          have htc := hQz_tc m hm_mem
          have htm : (t m : ℂ) = tC m := by rw [htagree m hm_mem, ht₀_eq m hm_mem]
          have hsum : ∑ j ∈ Finset.Icc 1 (m - 1), (t j : ℂ) * taylorCoeff (ETilde (g - j)) (m - j) =
              ∑ j ∈ Finset.Icc 1 (m - 1), tC j * taylorCoeff (ETilde (g - j)) (m - j) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjK : j ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
              have := (Finset.mem_Icc.mp hj).2; omega⟩
            rw [htagree j hjK, ht₀_eq j hjK]
          rw [htm, hsum, htC_succ m (by omega)] at htc
          have htc0 : taylorCoeff (Q ∘ z_a) m = 0 := by linear_combination htc
          unfold taylorCoeff at htc0
          exact (div_eq_zero_iff.mp htc0).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
      have hQ_zero := iteratedDeriv_eq_zero_of_comp_eq_zero hQ_ana hz_ana hz0 hz'_0 hQz_zero
      -- Deduce L(z) - H_a(z)^g = H_a(z)^g * Q(z) has 0 derivatives up to K
      intro m hm
      have hdiff_eq : (fun z => (prefixRecip q prof a g t).eval z - HFunc prof.D₀ a z ^ g) =
          (fun z => HFunc prof.D₀ a z ^ g * Q z) := by
        ext z; simp only [Q]
        have hne : HFunc prof.D₀ a z ^ g ≠ 0 := pow_ne_zero g (Complex.exp_ne_zero _)
        field_simp [hne]
      have hL_sub_H_0 : iteratedDeriv m (fun z => (prefixRecip q prof a g t).eval z - HFunc prof.D₀ a z ^ g) 0 = 0 := by
        rw [hdiff_eq]
        have hc1 : ContDiffAt ℂ m (fun z => HFunc prof.D₀ a z ^ g) 0 :=
          (((hH_diff_r0.pow g).mono Metric.ball_subset_closedBall).analyticAt
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (r0Disk_pos hq prof)))).contDiffAt.of_le le_top
        have hc2 : ContDiffAt ℂ m Q 0 := hQ_ana.contDiffAt.of_le le_top
        rw [iteratedDeriv_fun_mul hc1 hc2]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hQ_zero (m - k) (by omega)]; ring
      have hc1 : ContDiffAt ℂ m (fun z => (prefixRecip q prof a g t).eval z) 0 :=
        (prefixRecip q prof a g t).differentiable.contDiff.contDiffAt
      have hc2 : ContDiffAt ℂ m (fun z => HFunc prof.D₀ a z ^ g) 0 :=
        (((hH_diff_r0.pow g).mono Metric.ball_subset_closedBall).analyticAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (r0Disk_pos hq prof)))).contDiffAt.of_le le_top
      rw [iteratedDeriv_fun_sub hc1 hc2, sub_eq_zero] at hL_sub_H_0
      have h1 := taylorCoeff_polynomial_eval (prefixRecip q prof a g t) m
      have h2 := taylorCoeff_HFunc_pow_eq_targetEulerPS hq prof (by omega : 1 ≤ g) m
      unfold taylorCoeff at h1 h2
      rw [← h1, hL_sub_H_0, h2]
  -- Integrality and independence of p_1, ..., p_K from t_{K+1}, ..., t_g
  refine ⟨t₀, ht₀_bound, fun t htagree => ⟨(hequiv t).mpr htagree, ?_⟩, fun t hmatch => (hequiv t).mp hmatch⟩
  -- First show (prefixPoly t).coeff (g - m) depends only on t_1, ..., t_K for m ∈ Icc 1 K
  have hp_indep : ∀ m ∈ Finset.Icc 1 K, ∀ t' : ℕ → ℝ, (∀ j ∈ Finset.Icc 1 K, t' j = t₀ j) →
      (prefixPoly q prof a g t').coeff (g - m) = (prefixPoly q prof a g t).coeff (g - m) := by
    intro m hm t' ht'
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmK : m ≤ K := (Finset.mem_Icc.mp hm).2
    unfold prefixPoly
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
    rw [show (∑ j ∈ Finset.Icc 1 g, Polynomial.C (t' j) * PRef q prof a (g - j)).coeff (g - m) =
        ∑ j ∈ Finset.Icc 1 g, (Polynomial.C (t' j) * PRef q prof a (g - j)).coeff (g - m) from
        map_sum (Polynomial.lcoeff ℝ (g - m)) _ _,
      show (∑ j ∈ Finset.Icc 1 g, Polynomial.C (t j) * PRef q prof a (g - j)).coeff (g - m) =
        ∑ j ∈ Finset.Icc 1 g, (Polynomial.C (t j) * PRef q prof a (g - j)).coeff (g - m) from
        map_sum (Polynomial.lcoeff ℝ (g - m)) _ _]
    simp only [Polynomial.coeff_C_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases hjK : j ≤ K
    · have hj_mem : j ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, hjK⟩
      rw [ht' j hj_mem, htagree j hj_mem]
    · have hjg : j ≤ g := (Finset.mem_Icc.mp hj).2
      have hdeg : (PRef q prof a (g - j)).natDegree < g - m := by
        rw [PRef_natDegree]; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero, mul_zero]
  -- Prove by strong induction on m ∈ Icc 1 K that (prefixPoly t).coeff (g - m) ∈ ℤ
  have hmatch := (hequiv t).mpr htagree
  have hp_int : ∀ m : ℕ, 1 ≤ m → m ≤ K → ∃ pm : ℤ, (prefixPoly q prof a g t).coeff (g - m) = (pm : ℝ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm1 hmK
      -- Express prefixRecip in terms of prefixPoly coefficients:
      -- L(z) = ∑_{j=0}^g p_j z^j (1 + q z^2)^{g-j} where p_j = (prefixPoly t).coeff (g - j)
      have hL_poly_eq : prefixRecip q prof a g t =
          ∑ j ∈ Finset.range (g + 1),
            Polynomial.C (((prefixPoly q prof a g t).coeff (g - j) : ℝ) : ℂ) *
              Polynomial.X ^ j * (1 + Polynomial.C (q : ℂ) * Polynomial.X ^ 2) ^ (g - j) := by
        apply Polynomial.funext
        intro z
        by_cases hz : z = 0
        · subst hz
          -- Both evaluate to 1 at z = 0 (j = 0 term has p_0 = 1 since prefixPoly is monic of deg g)
          have hL0 : (prefixRecip q prof a g t).eval 0 = 1 := by
            unfold prefixRecip
            have hsum_ev : (∑ j ∈ Finset.Icc 1 g, Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j)).eval 0 =
                ∑ j ∈ Finset.Icc 1 g, (Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j)).eval 0 :=
              map_sum (Polynomial.evalRingHom 0) _ _
            rw [Polynomial.eval_add, LRef_eval_zero, hsum_ev]
            have h0 : ∑ j ∈ Finset.Icc 1 g,
                (Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j)).eval 0 = 0 :=
              Finset.sum_eq_zero fun j hj => by
                have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
                simp [zero_pow (by omega : j ≠ 0)]
            rw [h0, add_zero]
          have hsum_ev2 : (∑ j ∈ Finset.range (g + 1),
              Polynomial.C (((prefixPoly q prof a g t).coeff (g - j) : ℝ) : ℂ) *
                Polynomial.X ^ j * (1 + Polynomial.C (q : ℂ) * Polynomial.X ^ 2) ^ (g - j)).eval 0 =
              ∑ j ∈ Finset.range (g + 1),
              (Polynomial.C (((prefixPoly q prof a g t).coeff (g - j) : ℝ) : ℂ) *
                Polynomial.X ^ j * (1 + Polynomial.C (q : ℂ) * Polynomial.X ^ 2) ^ (g - j)).eval 0 :=
            map_sum (Polynomial.evalRingHom 0) _ _
          rw [hL0, hsum_ev2, Finset.sum_range_succ']
          simp only [Nat.sub_zero, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
            pow_zero, mul_one, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, one_pow]
          have hmon := (prefixPoly_monic_and_deg q prof a g t)
          have hpg : (prefixPoly q prof a g t).coeff g = 1 := by
            simpa [hmon.2] using hmon.1.coeff_natDegree
          have hrest : ∑ k ∈ Finset.range g,
              (((prefixPoly q prof a g t).coeff (g - (k + 1)) : ℝ) : ℂ) * (0 : ℂ) ^ (k + 1) = 0 :=
            Finset.sum_eq_zero fun k _ => by rw [zero_pow (Nat.succ_ne_zero k), mul_zero]
          rw [hpg, Complex.ofReal_one, hrest, zero_add]
        · have hsum_evz : (∑ j ∈ Finset.range (g + 1),
              Polynomial.C (((prefixPoly q prof a g t).coeff (g - j) : ℝ) : ℂ) *
                Polynomial.X ^ j * (1 + Polynomial.C (q : ℂ) * Polynomial.X ^ 2) ^ (g - j)).eval z =
              ∑ j ∈ Finset.range (g + 1),
              (Polynomial.C (((prefixPoly q prof a g t).coeff (g - j) : ℝ) : ℂ) *
                Polynomial.X ^ j * (1 + Polynomial.C (q : ℂ) * Polynomial.X ^ 2) ^ (g - j)).eval z :=
            map_sum (Polynomial.evalRingHom z) _ _
          rw [prefixRecip_eval_eq_z_pow_mul_prefixPoly hq prof ha g t hz, hsum_evz]
          have hdeg := (prefixPoly_monic_and_deg q prof a g t).2
          rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' (f := algebraMap ℝ ℂ) (n := g + 1) (by rw [hdeg]; omega)]
          rw [Finset.mul_sum]
          -- Reindex k = g - j
          refine Finset.sum_bij (fun k _ => g - k)
            (fun k hk => by simp only [Finset.mem_range] at hk ⊢; omega)
            (fun k1 hk1 k2 hk2 heq => by simp only [Finset.mem_range] at hk1 hk2; omega)
            (fun j hj => ⟨g - j, by simp only [Finset.mem_range] at hj ⊢; omega, by
              simp only [Finset.mem_range] at hj; omega⟩)
            (fun k hk => ?_)
          have hkg : k ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hsub : g - (g - k) = k := Nat.sub_sub_self hkg
          simp only [Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
            Complex.coe_algebraMap, hsub]
          have hpow_z : z ^ g = z ^ (g - k) * z ^ k := by rw [← pow_add, Nat.sub_add_cancel hkg]
          have hfac : z * (z⁻¹ + (q : ℂ) * z) = 1 + (q : ℂ) * z ^ 2 := by field_simp [hz]
          calc z ^ g * (((prefixPoly q prof a g t).coeff k : ℂ) * (z⁻¹ + (q : ℂ) * z) ^ k)
              = ((prefixPoly q prof a g t).coeff k : ℂ) * z ^ (g - k) * (z * (z⁻¹ + (q : ℂ) * z)) ^ k := by
                rw [hpow_z, mul_pow]; ring
            _ = ((prefixPoly q prof a g t).coeff k : ℂ) * z ^ (g - k) * (1 + (q : ℂ) * z ^ 2) ^ k := by
                rw [hfac]
      -- Extract coefficient of X^m from hL_poly_eq
      have hcoeff_m := congrArg (fun P => P.coeff m) hL_poly_eq
      have hsum_coeff : (∑ j ∈ Finset.range (g + 1),
          Polynomial.C (((prefixPoly q prof a g t).coeff (g - j) : ℝ) : ℂ) *
            Polynomial.X ^ j * (1 + Polynomial.C (q : ℂ) * Polynomial.X ^ 2) ^ (g - j)).coeff m =
          ∑ j ∈ Finset.range (g + 1),
          (Polynomial.C (((prefixPoly q prof a g t).coeff (g - j) : ℝ) : ℂ) *
            Polynomial.X ^ j * (1 + Polynomial.C (q : ℂ) * Polynomial.X ^ 2) ^ (g - j)).coeff m :=
        map_sum (Polynomial.lcoeff ℂ m) _ _
      rw [hmatch m hmK, hsum_coeff] at hcoeff_m
      -- Split j ∈ range (g + 1) into j < m, j = m, j > m
      have hsplit : Finset.range (g + 1) = Finset.range m ∪ ({m} ∪ Finset.Ico (m + 1) (g + 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
      have hdisj1 : Disjoint (Finset.range m) ({m} ∪ Finset.Ico (m + 1) (g + 1)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hj1 hj2; omega
      have hdisj2 : Disjoint ({m} : Finset ℕ) (Finset.Ico (m + 1) (g + 1)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_singleton, Finset.mem_Ico] at hj1 hj2; omega
      rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton] at hcoeff_m
      -- j > m terms have X^j factor, so coeff m is 0
      have hhi0 : ∑ j ∈ Finset.Ico (m + 1) (g + 1),
          (Polynomial.C (((prefixPoly q prof a g t).coeff (g - j) : ℝ) : ℂ) *
            Polynomial.X ^ j * (1 + Polynomial.C (q : ℂ) * Polynomial.X ^ 2) ^ (g - j)).coeff m = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hmj : m < j := by have := (Finset.mem_Ico.mp hj).1; omega
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_neg (by omega), mul_zero]
      -- j = m term is just p_m
      have hmid : (Polynomial.C (((prefixPoly q prof a g t).coeff (g - m) : ℝ) : ℂ) *
          Polynomial.X ^ m * (1 + Polynomial.C (q : ℂ) * Polynomial.X ^ 2) ^ (g - m)).coeff m =
          (((prefixPoly q prof a g t).coeff (g - m) : ℝ) : ℂ) := by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
        have h0 : ((1 + Polynomial.C (q : ℂ) * Polynomial.X ^ 2) ^ (g - m)).coeff 0 = 1 := by
          rw [Polynomial.coeff_zero_eq_eval_zero]; simp
        rw [h0, mul_one]
      -- Each j < m term is an integer (cast to ℂ)!
      have hlo_int : ∃ S : ℤ, ∑ j ∈ Finset.range m,
          (Polynomial.C (((prefixPoly q prof a g t).coeff (g - j) : ℝ) : ℂ) *
            Polynomial.X ^ j * (1 + Polynomial.C (q : ℂ) * Polynomial.X ^ 2) ^ (g - j)).coeff m = (S : ℂ) := by
        have hterm_int : ∀ j ∈ Finset.range m, ∃ sj : ℤ,
            (Polynomial.C (((prefixPoly q prof a g t).coeff (g - j) : ℝ) : ℂ) *
              Polynomial.X ^ j * (1 + Polynomial.C (q : ℂ) * Polynomial.X ^ 2) ^ (g - j)).coeff m = (sj : ℂ) := by
          intro j hj
          have hjm : j < m := Finset.mem_range.mp hj
          have hpj : ∃ pj : ℤ, (prefixPoly q prof a g t).coeff (g - j) = (pj : ℝ) := by
            by_cases hj0 : j = 0
            · subst hj0; refine ⟨1, ?_⟩
              have hmon := prefixPoly_monic_and_deg q prof a g t
              have hpg : (prefixPoly q prof a g t).coeff g = 1 := by
                simpa [hmon.2] using hmon.1.coeff_natDegree
              rw [Nat.sub_zero, hpg, Int.cast_one]
            · exact ih j hjm (by omega) (by omega)
          obtain ⟨pj, hpj⟩ := hpj
          have hpoly_int : ((1 + Polynomial.C (q : ℂ) * Polynomial.X ^ 2) ^ (g - j)).coeff (m - j) =
              ((((1 + Polynomial.C (q : ℤ) * Polynomial.X ^ 2) ^ (g - j)).coeff (m - j) : ℤ) : ℂ) := by
            have hmap : (1 + Polynomial.C (q : ℂ) * Polynomial.X ^ 2) ^ (g - j) =
                ((1 + Polynomial.C (q : ℤ) * Polynomial.X ^ 2) ^ (g - j)).map (algebraMap ℤ ℂ) := by
              simp [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
            rw [hmap, Polynomial.coeff_map]; simp
          refine ⟨pj * ((1 + Polynomial.C (q : ℤ) * Polynomial.X ^ 2) ^ (g - j)).coeff (m - j), ?_⟩
          rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_pos hjm.le,
            hpj, hpoly_int]
          push_cast; ring
        choose f hf using fun j (hj : j ∈ Finset.range m) => hterm_int j hj
        refine ⟨∑ j ∈ (Finset.range m).attach, f j.1 j.2, ?_⟩
        rw [Int.cast_sum, ← Finset.sum_attach (Finset.range m)]
        exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ => hf j hj
      obtain ⟨S, hS⟩ := hlo_int
      rw [hhi0, hmid, hS, add_zero] at hcoeff_m
      refine ⟨PowerSeries.coeff m (targetEulerPS q prof g) - S, ?_⟩
      have hceq : (((prefixPoly q prof a g t).coeff (g - m) : ℝ) : ℂ) =
          (((PowerSeries.coeff m (targetEulerPS q prof g) - S : ℤ) : ℝ) : ℂ) := by
        push_cast; linear_combination -hcoeff_m
      exact_mod_cast hceq
  intro m hm
  obtain ⟨pm, hpm⟩ := hp_int m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
  exact ⟨pm, hpm, fun t' ht' => by rw [hp_indep m hm t' ht', hpm]⟩

end InfoTheory.PaperProofs.IharaConstantPpavSimplex
