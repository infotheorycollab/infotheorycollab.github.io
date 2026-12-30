module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Compactness.Lindelof

/-! Generic points of the boundary diameter and uncountability
of the interior lifts used to remove imaginary intercepts. -/

public noncomputable section

open Complex Filter Set Metric
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- On a connected open set, coincidences of two different
holomorphic functions form a countable set. -/
theorem countable_coincidences {U : Set ℂ} (hc : IsPreconnected U)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hne : ¬ EqOn f g U) : ({z | f z = g z} ∩ U).Countable := by
  have h := (hf.eqOn_or_eventually_ne_of_preconnected hg hc).resolve_left hne
  exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (isDiscrete_of_codiscreteWithin h)

/-- A nonconstant analytic coordinate already takes uncountably many
values on any nonempty open subset. -/
theorem uncountable_coordinate_image {U V : Set ℂ} (hc : IsPreconnected U)
    (ho : IsOpen V) (hne : V.Nonempty) (hsub : V ⊆ U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hnc : ∀ c, ¬ EqOn f (fun _ => c) U) : ¬ (f '' V).Countable := by
  intro h
  have hcount : V.Countable := by
    refine (h.biUnion (t := fun c _ => {z | f z = c} ∩ U) (fun c _ =>
      countable_coincidences hc hf analyticOnNhd_const (hnc c))).mono ?_
    intro z hz
    exact mem_iUnion₂.mpr ⟨f z, mem_image_of_mem _ hz, rfl, hsub hz⟩
  obtain ⟨z, hz, hn⟩ := (hcount.dense_compl ℂ).inter_open_nonempty V ho hne
  exact hn hz

/-- The only derivative coincidences at generic points of the
imaginary diameter come from globally identical derivatives. -/
theorem exists_regular_rate_point {ι : Type*} [Countable ι] {U : Set ℂ}
    (ho : IsOpen U) (hc : IsPreconnected U) (g : ι → ℂ → ℂ)
    (hg : ∀ i, DifferentiableOn ℂ (g i) U) {W : Set ℂ}
    (hW : IsOpen W) (hWU : W ⊆ U) {z₀ : ℂ} (hz : z₀ ∈ W) (hz₀ : z₀.re = 0) :
    ∃ z ∈ W, z.re = 0 ∧ ∀ i j, deriv (g i) z = deriv (g j) z →
      ∀ w ∈ U, g i w - g j w = g i z - g j z := by
  classical
  let bad := fun i j => {z | deriv (g i) z = deriv (g j) z ∧
    ¬ EqOn (deriv (g i)) (deriv (g j)) U} ∩ U
  have hb (i j) : (bad i j).Countable := by
    by_cases he : EqOn (deriv (g i)) (deriv (g j)) U
    · simp [bad, he]
    refine (countable_coincidences hc ((hg i).analyticOnNhd ho).deriv
      ((hg j).analyticOnNhd ho).deriv he).mono ?_
    intro z hz'
    exact ⟨hz'.1.1, hz'.2⟩
  let line := fun t : ℝ => z₀ + (t : ℂ) * I
  have hline : Continuous line := by unfold line; fun_prop
  have hinj : Function.Injective line := fun _ _ he =>
    Complex.ofReal_injective (mul_right_cancel₀ I_ne_zero (add_left_cancel he))
  have hbad := (countable_iUnion fun i => countable_iUnion (hb i)).preimage hinj
  obtain ⟨t, ht, ht'⟩ := (hbad.dense_compl ℝ).inter_open_nonempty (line ⁻¹' W)
    (hW.preimage hline) ⟨0, by simpa [line] using hz⟩
  refine ⟨line t, ht, by simp [line, hz₀], ?_⟩
  intro i j he w hw
  have heq : EqOn (deriv (g i)) (deriv (g j)) U := by
    by_contra hn
    exact ht' (mem_iUnion₂.mpr ⟨i, j, ⟨he, hn⟩, hWU ht⟩)
  have hd : EqOn (deriv (fun v => g i v - g j v)) 0 U := by
    intro v hv
    have hi := (hg i).differentiableAt (ho.mem_nhds hv)
    have hj := (hg j).differentiableAt (ho.mem_nhds hv)
    rw [deriv_fun_sub hi hj, heq hv, sub_self, Pi.zero_apply]
  exact ho.is_const_of_deriv_eq_zero hc ((hg i).sub (hg j)) hd hw (hWU ht)


section ScaledSecondDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem tendsto_linear_apply {L : ℕ → E →L[ℂ] F} {L₀ : E →L[ℂ] F} {x : ℕ → E} {x₀ : E}
    (hL : Tendsto L atTop (𝓝 L₀)) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n => L n (x n)) atTop (𝓝 (L₀ x₀)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (L₀, x₀)).comp (hL.prodMk_nhds hx)

/-- Differentiating a relation twice and passing to the boundary kills
its quadratic Hessian term when the first derivative grows more slowly
than the reciprocal square root of the scale. -/
theorem differential_kills_scaled_second_derivative [CompleteSpace F]
    {P : E → F} {X X' : ℂ → E} {x₀ v : E} {z : ℕ → ℂ} {b : ℕ → ℂ}
    (hP : AnalyticAt ℂ P x₀) (hx : Tendsto (fun n => X (z n)) atTop (𝓝 x₀))
    (hX : ∀ᶠ n in atTop, ∀ᶠ w in 𝓝 (z n), HasDerivAt X (X' w) w)
    (hX' : ∀ᶠ n in atTop, DifferentiableAt ℂ X' (z n))
    (hvan : ∀ᶠ n in atTop, ∀ᶠ w in 𝓝 (z n), P (X w) = 0)
    (hsmall : Tendsto (fun n => b n • X' (z n)) atTop (𝓝 0))
    (hscale : Tendsto (fun n => (b n * b n) • deriv X' (z n)) atTop (𝓝 v)) :
    fderiv ℂ P x₀ v = 0 := by
  let D := fderiv ℂ P
  let H := fderiv ℂ D
  have hd : Tendsto (fun n => D (X (z n))) atTop (𝓝 (D x₀)) :=
    hP.fderiv.continuousAt.tendsto.comp hx
  have hh : Tendsto (fun n => H (X (z n))) atTop (𝓝 (H x₀)) :=
    hP.fderiv.fderiv.continuousAt.tendsto.comp hx
  have ht := (tendsto_linear_apply (tendsto_linear_apply hh hsmall) hsmall).add
    (tendsto_linear_apply hd hscale)
  have hlim : H x₀ 0 0 + D x₀ v = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_
    filter_upwards [hX, hX', hvan, hx.eventually hP.eventually_analyticAt] with n hn hn' hv hp
    have h₁ := hn.self_of_nhds
    have hd' : HasDerivAt (fun w => D (X w)) (H (X (z n)) (X' (z n))) (z n) :=
      hp.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt _ h₁
    have hh' := hd'.clm_apply hn'.hasDerivAt
    have heq : (fun _ : ℂ => (0 : F)) =ᶠ[𝓝 (z n)] fun w => D (X w) (X' w) := by
      filter_upwards [hn, hv.eventually_nhds, h₁.continuousAt.eventually hp.eventually_analyticAt]
        with w hw hw' hPw
      have he : HasDerivAt (fun v => P (X v)) (D (X w) (X' w)) w :=
        hPw.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hw
      have heq : (fun v => P (X v)) =ᶠ[𝓝 w] fun _ => (0 : F) := hw'
      exact (hasDerivAt_const w (0 : F)).unique (he.congr_of_eventuallyEq heq.symm)
    have hz := (hh'.congr_of_eventuallyEq heq).unique (hasDerivAt_const (z n) (0 : F))
    change H (X (z n)) (b n • X' (z n)) (b n • X' (z n)) +
      D (X (z n)) ((b n * b n) • deriv X' (z n)) = 0
    simpa only [map_smul, smul_apply, smul_smul, ← smul_add,
      smul_zero] using congrArg (fun u => (b n * b n) • u) hz
  simpa only [map_zero, zero_apply, zero_add] using hlim

/-- Local derivatives on neighborhoods of the approaching interior points.
The first scaled derivative vanishes, the second has the prescribed limit. -/
def ScaledJet (z : ℕ → ℂ) (b : ℕ → ℂ) (X : ℂ → E) (v : E) : Prop :=
  ∃ Y Z : ℂ → E,
    (∀ᶠ n in atTop, ∀ᶠ w in 𝓝 (z n), HasDerivAt X (Y w) w) ∧
    (∀ᶠ n in atTop, HasDerivAt Y (Z (z n)) (z n)) ∧
    Tendsto (fun n => b n • Y (z n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (b n * b n) • Z (z n)) atTop (𝓝 v)

namespace ScaledJet

variable {z b : ℕ → ℂ} {X : ℂ → E} {v : E} {ι : Type*} [Fintype ι]

theorem kills [CompleteSpace F] {P : E → F} {x₀ : E}
    (h : ScaledJet z b X v)
    (hP : AnalyticAt ℂ P x₀) (hx : Tendsto (fun n => X (z n)) atTop (𝓝 x₀))
    (hv : ∀ᶠ n in atTop, ∀ᶠ w in 𝓝 (z n), P (X w) = 0) :
    fderiv ℂ P x₀ v = 0 := by
  obtain ⟨Y,Z,hY,hZ,h1,h2⟩ := h
  refine differential_kills_scaled_second_derivative hP hx hY
    (hZ.mono fun _ h => h.differentiableAt) hv h1 (h2.congr' ?_)
  filter_upwards [hZ] with n hn
  rw [hn.deriv]

theorem prod {W : ℂ → F} {u : F} (h : ScaledJet z b X v) (g : ScaledJet z b W u) :
    ScaledJet z b (fun w => (X w, W w)) (v,u) := by
  obtain ⟨Y,Z,hY,hZ,h1,h2⟩ := h
  obtain ⟨A,B,hA,hB,h3,h4⟩ := g
  refine ⟨fun w => (Y w,A w), fun w => (Z w,B w), ?_, ?_,
    h1.prodMk_nhds h3, h2.prodMk_nhds h4⟩
  · filter_upwards [hY,hA] with n hy ha
    filter_upwards [hy,ha] with w hw hu
    exact hw.prodMk hu
  · filter_upwards [hZ,hB] with n hz hb
    exact hz.prodMk hb

theorem pi {g : ι → ℂ → E} {u : ι → E} (h : ∀ i, ScaledJet z b (g i) (u i)) :
    ScaledJet z b (fun w i => g i w) u := by
  choose Y Z hY hZ h1 h2 using h
  refine ⟨fun w i => Y i w, fun w i => Z i w, ?_, ?_,
    tendsto_pi_nhds.mpr h1, tendsto_pi_nhds.mpr h2⟩
  · filter_upwards [Filter.eventually_all.mpr hY] with n hn
    filter_upwards [Filter.eventually_all.mpr hn] with w hw
    exact hasDerivAt_pi.mpr hw
  · filter_upwards [Filter.eventually_all.mpr hZ] with n hn
    exact hasDerivAt_pi.mpr hn

theorem sum {g : ι → ℂ → E} {u : ι → E} (h : ∀ i, ScaledJet z b (g i) (u i)) :
    ScaledJet z b (fun w => ∑ i, g i w) (∑ i, u i) := by
  choose Y Z hY hZ h1 h2 using h
  refine ⟨fun w => ∑ i, Y i w, fun w => ∑ i, Z i w, ?_, ?_, ?_, ?_⟩
  · filter_upwards [Filter.eventually_all.mpr hY] with n hn
    filter_upwards [Filter.eventually_all.mpr hn] with w hw
    exact HasDerivAt.fun_sum fun i _ => hw i
  · filter_upwards [Filter.eventually_all.mpr hZ] with n hn
    exact HasDerivAt.fun_sum fun i _ => hn i
  · simpa only [Finset.sum_const_zero, Finset.smul_sum] using
      tendsto_finsetSum Finset.univ fun i _ => h1 i
  · simpa only [Finset.smul_sum] using tendsto_finsetSum Finset.univ fun i _ => h2 i

theorem analytic {a : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f a)
    (ha : Tendsto z atTop (𝓝 a)) (hb : Tendsto b atTop (𝓝 0)) :
    ScaledJet z b f 0 := by
  refine ⟨deriv f, deriv (deriv f), ?_, ?_, ?_, ?_⟩
  · filter_upwards [ha.eventually hf.eventually_analyticAt] with n hn
    exact hn.eventually_analyticAt.mono fun _ h => h.differentiableAt.hasDerivAt
  · exact (ha.eventually hf.eventually_analyticAt).mono fun _ h =>
      h.deriv.differentiableAt.hasDerivAt
  · simpa only [Function.comp_def, zero_smul] using hb.smul (hf.deriv.continuousAt.tendsto.comp ha)
  · simpa only [Function.comp_def, zero_mul, zero_smul] using
      (hb.mul hb).smul (hf.deriv.deriv.continuousAt.tendsto.comp ha)

/-- The lower chain-rule term has one spare factor of the vanishing scale. -/
theorem comp {a : ℂ} {f G : ℂ → ℂ} {u : ℂ}
    (hf : AnalyticAt ℂ f a) (ha : Tendsto z atTop (𝓝 a)) (hb : Tendsto b atTop (𝓝 0))
    (hG : ∀ᶠ n in atTop, AnalyticAt ℂ G (f (z n)))
    (hsmall : Tendsto (fun n => b n * deriv G (f (z n))) atTop (𝓝 0))
    (hlim : Tendsto (fun n => b n * b n * deriv (deriv G) (f (z n))) atTop (𝓝 u)) :
    ScaledJet z b (fun w => G (f w)) (u * deriv f a ^ 2) := by
  let Y w := deriv G (f w) * deriv f w
  let Z w := deriv (deriv G) (f w) * deriv f w * deriv f w + deriv G (f w) * deriv (deriv f) w
  have h1 := hf.deriv.continuousAt.tendsto.comp ha
  have h2 := hf.deriv.deriv.continuousAt.tendsto.comp ha
  refine ⟨Y,Z,?_,?_,?_,?_⟩
  · filter_upwards [ha.eventually hf.eventually_analyticAt, hG] with n hn hg
    filter_upwards [hn.eventually_analyticAt, hn.continuousAt.tendsto.eventually
        hg.eventually_analyticAt] with w hw hg'
    exact hg'.differentiableAt.hasDerivAt.comp w hw.differentiableAt.hasDerivAt
  · filter_upwards [ha.eventually hf.eventually_analyticAt, hG] with n hn hg
    exact (hg.deriv.differentiableAt.hasDerivAt.comp _ hn.differentiableAt.hasDerivAt).mul
      hn.deriv.differentiableAt.hasDerivAt
  · simpa only [Y, smul_eq_mul, Function.comp_apply, mul_assoc, zero_mul] using hsmall.mul h1
  · have ht := (hlim.mul (h1.pow 2)).add ((hb.mul hsmall).mul h2)
    rw [zero_mul, zero_mul, add_zero] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    simp only [Z, smul_eq_mul, Function.comp_apply]
    ring

end ScaledJet

end ScaledSecondDerivative

/-- Logarithmic boundary growth is harmless at the scale of the
square root of the inward displacement, including when the boundary
coordinate approaches its limit through a nonlinear holomorphic map. -/
theorem tendsto_sqrt_mul_of_log_growth {ε x : ℕ → ℝ} {a B C : ℝ} {f : ℕ → ℂ}
    (hε : Tendsto ε atTop (𝓝[>] 0)) (ha : 0 < a)
    (hx : Tendsto (fun n => x n / ε n) atTop (𝓝 a))
    (hg : ∀ᶠ n in atTop, ‖f n‖ ≤ C + B * (-Real.log (x n))) :
    Tendsto (fun n => (Real.sqrt (ε n) : ℂ) * f n) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => Real.sqrt (ε n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp (hε.mono_right nhdsWithin_le_nhds)
  have hl : Tendsto (fun n => Real.log (ε n) * Real.sqrt (ε n)) atTop (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_log_mul_rpow_nhdsGT_zero (show 0 < (1 / 2 : ℝ) by norm_num)).comp hε
  have hratio := ((Real.continuousAt_log ha.ne').tendsto.comp hx).mul hs
  have hmajor : Tendsto (fun n => Real.sqrt (ε n) * (C + B * (-Real.log (x n))))
      atTop (𝓝 0) := by
    have h := (hs.mul_const C).add (((hl.add hratio).neg).const_mul B)
    simp only [mul_zero, zero_mul, add_zero, neg_zero] at h
    refine h.congr' ?_
    filter_upwards [hε.eventually self_mem_nhdsWithin,
      hx.eventually (lt_mem_nhds ha)] with n he hn
    have he' : 0 < ε n := he
    have hn' : 0 < x n / ε n := hn
    have hlog : Real.log (x n) = Real.log (ε n) + Real.log (x n / ε n) := by
      rw [← Real.log_mul he'.ne' hn'.ne', mul_div_cancel₀ _ he'.ne']
    simp only [Function.comp_apply, hlog]
    ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
    (Eventually.of_forall fun n => norm_nonneg _) ?_
  filter_upwards [hg] with n hn
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)

end InfoTheory.PaperProofs.MarkovLz78Oscillations
