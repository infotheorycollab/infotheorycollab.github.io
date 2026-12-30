import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.TwoPointOptimality
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Width differentiation of the binary Poisson divergence

The derivative of the log output mixture with respect to the upper endpoint
is its posterior responsibility times the endpoint likelihood score.
-/

open Filter Set
open scoped Topology
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Output posterior probability of the upper endpoint under binary mixing. -/
noncomputable def poissonBinaryUpperPosterior (lam A p : ℝ) (y : ℕ) : ℝ :=
  p * Real.exp (-A + twoPointAlpha lam A * (y : ℝ)) /
    (1 - p + p * Real.exp (-A + twoPointAlpha lam A * (y : ℝ)))

theorem poissonBinaryUpperPosterior_eq {lam A p : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    (hp₀ : 0 < p) (hp₁ : p < 1) (y : ℕ) :
    poissonBinaryUpperPosterior lam A p y =
      p * poissonPmf (lam + A) y / twoPointQ lam A p y := by
  have hc := twoPointQ_eq_mul_exp_psi hlam hA hp₀ hp₁ y
  rw [twoPointPsi, Real.exp_log (twoPointPsi_arg_pos hp₀ hp₁ y)] at hc
  have hu : p * poissonPmf (lam + A) y =
      poissonPmf lam y * (p * Real.exp (-A + twoPointAlpha lam A * (y : ℝ))) := by
    rw [twoPointQ] at hc
    linarith only [hc]
  rw [hu, hc, mul_div_mul_left _ _ (poissonPmf_pos hlam y).ne']
  rfl

theorem poissonBinaryUpperPosterior_mem_Icc {lam A p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (y : ℕ) :
    poissonBinaryUpperPosterior lam A p y ∈ Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (by positivity) (twoPointPsi_arg_pos hp₀ hp₁ y).le, ?_⟩
  unfold poissonBinaryUpperPosterior
  apply (div_le_one (twoPointPsi_arg_pos hp₀ hp₁ y)).2
  linarith

private theorem twoPointPsi_hasDerivAt_peak {lam A p : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    (hp₀ : 0 < p) (hp₁ : p < 1) (y : ℕ) :
    HasDerivAt (fun s => twoPointPsi lam s p y)
      (poissonBinaryUpperPosterior lam A p y * ((y : ℝ) / (lam + A) - 1)) A := by
  have hdiv : HasDerivAt (fun s => 1 + s / lam) (1 / lam) A :=
    ((hasDerivAt_id A).div_const lam).const_add 1
  have hα : HasDerivAt (twoPointAlpha lam) ((lam + A)⁻¹) A := by
    have hh := hdiv.log (by positivity : 1 + A / lam ≠ 0)
    convert hh using 1
    · rfl
    · field_simp [hlam.ne', (show 0 < lam + A by positivity).ne']
      <;> ring
  have hscore := (hasDerivAt_id A).neg.add (hα.mul_const (y : ℝ))
  have hh := ((hscore.exp.const_mul p).const_add (1 - p)).log
    (twoPointPsi_arg_pos hp₀ hp₁ y).ne'
  convert hh using 1
  · rfl
  · simp only [poissonBinaryUpperPosterior, Pi.add_apply, Pi.neg_apply, id_eq, div_eq_mul_inv]
    ring

private theorem twoPointPsi_peak_deriv_bound {lam A p : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) (hp₀ : 0 < p) (hp₁ : p < 1) (y : ℕ) :
    ‖poissonBinaryUpperPosterior lam A p y * ((y : ℝ) / (lam + A) - 1)‖ ≤
      1 + (y : ℝ) / lam := by
  have hpost := poissonBinaryUpperPosterior_mem_Icc (lam := lam) (A := A) hp₀ hp₁ y
  have hy : 0 ≤ (y : ℝ) / (lam + A) := by positivity
  calc
    _ ≤ ‖(y : ℝ) / (lam + A) - 1‖ := by
      rw [norm_mul, Real.norm_eq_abs (poissonBinaryUpperPosterior lam A p y),
        abs_of_nonneg hpost.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hpost.2
    _ ≤ (y : ℝ) / (lam + A) + 1 := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hy, abs_one] using
        norm_sub_le ((y : ℝ) / (lam + A)) (1 : ℝ)
    _ ≤ _ := by
      have h := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) y) hlam
        (show lam ≤ lam + A by linarith)
      linarith

/-- Split off the moving-output contribution from a binary divergence,
allowing the tested intensity to move continuously. -/
private theorem hasDerivAt_binaryPeakCorrection {lam p x v : ℝ} {u A : ℝ → ℝ}
    (hlam : 0 < lam) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hu : 0 < u x) (hux : ContinuousAt u x) (hA : 0 < A x)
    (hAx : HasDerivAt A v x) :
    HasDerivAt (fun z => ∑' y : ℕ, poissonPmf (u z) y *
        (twoPointPsi lam (A z) p y - twoPointPsi lam (A x) p y))
      (∑' y : ℕ, poissonPmf (u x) y *
        (poissonBinaryUpperPosterior lam (A x) p y * ((y : ℝ) / (lam + A x) - 1) * v)) x := by
  let U := u x + 1
  let h : ℝ → ℕ → ℝ := fun z y =>
    poissonPmf (u z) y * slope (fun w => twoPointPsi lam (A w) p y) x z
  let m : ℕ → ℝ := fun y =>
    (U ^ y / (y.factorial : ℝ)) * ((1 + (y : ℝ) / lam) * (|v| + 1))
  have hU : 0 < U := by dsimp [U]; linarith
  have hsum₀ := (poissonPmf_hasSum_one hU.le).summable.mul_left (Real.exp U)
  have hsum₁ := (poissonPmf_hasSum_mean hU.le).summable.mul_left (Real.exp U)
  have hsimp (y : ℕ) :
      Real.exp U * poissonPmf U y = U ^ y / (y.factorial : ℝ) := by
    unfold poissonPmf
    rw [mul_div_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hm : Summable m := by
    refine ((hsum₀.add (hsum₁.div_const lam)).mul_right (|v| + 1)).congr fun y => ?_
    dsimp [m]
    rw [← mul_assoc, hsimp]
    ring
  have hh y : Tendsto (h · y) (𝓝[≠] x) (𝓝
      (poissonPmf (u x) y *
        (poissonBinaryUpperPosterior lam (A x) p y * ((y : ℝ) / (lam + A x) - 1) * v))) := by
    have hp : Continuous (fun z => poissonPmf z y) := by unfold poissonPmf; fun_prop
    exact ((hp.continuousAt.comp hux).tendsto.mono_left nhdsWithin_le_nhds).mul
      (((twoPointPsi_hasDerivAt_peak hlam hA hp₀ hp₁ y).comp x hAx).tendsto_slope)
  have hu₀ := (hux.eventually (Ioo_mem_nhds hu (show u x < U by simp [U]))).filter_mono
    (nhdsWithin_le_nhds (s := ({x} : Set ℝ)ᶜ))
  have hA₀ := (hAx.continuousAt.eventually (Ioi_mem_nhds hA)).filter_mono
    (nhdsWithin_le_nhds (s := ({x} : Set ℝ)ᶜ))
  have hv := hAx.tendsto_slope.norm.eventually
    (Iio_mem_nhds (show ‖v‖ < |v| + 1 by rw [Real.norm_eq_abs]; linarith))
  have hbound : ∀ᶠ z in 𝓝[≠] x, ∀ y, ‖h z y‖ ≤ m y := by
    filter_upwards [hu₀, hA₀, hv] with z huz hAz hvz y
    have hp : poissonPmf (u z) y ≤ U ^ y / (y.factorial : ℝ) := by
      unfold poissonPmf
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ 1 * (u z) ^ y := by
          exact mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith [huz.1]))
            (pow_nonneg huz.1.le _)
        _ ≤ _ := by simpa only [one_mul] using pow_le_pow_left₀ huz.1.le huz.2.le y
    have hLip := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (twoPointPsi_hasDerivAt_peak hlam hs hp₀ hp₁ y).hasDerivWithinAt)
      (fun s hs => twoPointPsi_peak_deriv_bound hlam hs hp₀ hp₁ y) hA hAz
    have hvz' : ‖slope A x z‖ ≤ |v| + 1 := le_of_lt hvz
    have hsec : ‖slope (fun w => twoPointPsi lam (A w) p y) x z‖ ≤
        (1 + (y : ℝ) / lam) * (|v| + 1) := by
      rw [slope_def_field, norm_div]
      apply (div_le_div_of_nonneg_right hLip (norm_nonneg (z - x))).trans
      rw [mul_div_assoc, ← norm_div, ← slope_def_field]
      exact mul_le_mul_of_nonneg_left hvz' (by positivity)
    change ‖poissonPmf (u z) y * _‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs (poissonPmf (u z) y),
      abs_of_nonneg (poissonPmf_nonneg huz.1.le y)]
    exact mul_le_mul hp hsec (norm_nonneg _) (by positivity)
  rw [hasDerivAt_iff_tendsto_slope]
  refine (tendsto_tsum_of_dominated_convergence hm hh hbound).congr' ?_
  filter_upwards with z
  rw [slope_def_field]
  simp only [sub_self, mul_zero, tsum_zero, sub_zero]
  rw [← tsum_div_const]
  congr 1
  funext y
  simp only [h, slope_def_field, mul_div_assoc]

/-- Width derivative at fixed binary mass. Moving the width and moving
the test point change its intensity at the same rate. Their derivative
difference is the posterior upper-endpoint score. -/
theorem centeredPoissonBinaryDiv_hasDerivAt_width {b a p t : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hp₀ : 0 < p) (hp₁ : p < 1)
    (ht : 0 < b + (a + t) / 2) :
    HasDerivAt
      (fun s => poissonKL ((b + (s + t) / 2) ^ 2) (twoPointQ (b ^ 2) (2 * b * s + s ^ 2) p))
      (deriv (fun z => poissonKL ((b + (a + z) / 2) ^ 2)
          (twoPointQ (b ^ 2) (2 * b * a + a ^ 2) p)) t -
        ∑' y : ℕ, poissonPmf ((b + (a + t) / 2) ^ 2) y *
          (2 * poissonBinaryUpperPosterior (b ^ 2) (2 * b * a + a ^ 2) p y *
            ((y : ℝ) - (b + a) ^ 2) / (b + a))) a := by
  let A : ℝ → ℝ := fun s => 2 * b * s + s ^ 2
  let u : ℝ → ℝ := fun s => (b + (s + t) / 2) ^ 2
  let test : ℝ → ℝ := fun z => (b + (a + z) / 2) ^ 2
  let g : ℝ → ℝ := fun r => poissonKL r (twoPointQ (b ^ 2) (A a) p)
  let C : ℝ → ℝ := fun s => ∑' y : ℕ, poissonPmf (u s) y *
    (twoPointPsi (b ^ 2) (A s) p y - twoPointPsi (b ^ 2) (A a) p y)
  have hbase : 0 < b ^ 2 := by positivity
  have hA : 0 < A a := by dsimp [A]; positivity
  have hu : 0 < u a := by dsimp [u]; positivity
  have hAd : HasDerivAt A (2 * (b + a)) a := by
    convert (((hasDerivAt_id a).const_mul (2 * b)).add (hasDerivAt_pow 2 a)) using 1
    · funext s
      dsimp [A]
      <;> ring
    · norm_num <;> ring
  have hud : HasDerivAt u (b + (a + t) / 2) a := by
    convert ((((hasDerivAt_id a).add_const t).div_const 2).const_add b).pow 2 using 1
    · rfl
    · norm_num
      <;> ring
  have htestd : HasDerivAt test (b + (a + t) / 2) t := by
    convert ((((hasDerivAt_id t).const_add a).div_const 2).const_add b).pow 2 using 1
    · rfl
    · norm_num
      <;> ring
  obtain ⟨K, hK, hgK⟩ := twoPointPsi_linear_bound hbase hA hp₀ hp₁
  have hlog := (((hasDerivAt_id (u a)).div_const (b ^ 2)).log
    (div_pos hu hbase).ne')
  have hexpect := hasDerivAt_poissonExpectation hu hK hgK
  have hg := (((((hasDerivAt_id (u a)).mul hlog).sub (hasDerivAt_id (u a))).add_const
      (b ^ 2)).sub hexpect).congr_of_eventuallyEq (f₁ := g) (by
    filter_upwards [Ioi_mem_nhds hu] with r hr
    exact poissonKL_twoPointQ_eq hbase hA hp₀ hp₁ hr)
  have hdu := hg.comp a hud
  have hdt := hg.comp t htestd
  have hc := hasDerivAt_binaryPeakCorrection hbase hp₀ hp₁ hu hud.continuousAt hA hAd
  have hscore : (∑' y : ℕ, poissonPmf (u a) y *
      (poissonBinaryUpperPosterior (b ^ 2) (A a) p y *
        ((y : ℝ) / (b ^ 2 + A a) - 1) * (2 * (b + a)))) =
      ∑' y : ℕ, poissonPmf (u a) y *
        (2 * poissonBinaryUpperPosterior (b ^ 2) (A a) p y *
          ((y : ℝ) - (b + a) ^ 2) / (b + a)) := by
    congr 1
    funext y
    have htot : b ^ 2 + A a = (b + a) ^ 2 := by dsimp [A]; ring
    rw [htot]
    field_simp
    <;> ring
  rw [show (fun z => poissonKL ((b + (a + z) / 2) ^ 2)
    (twoPointQ (b ^ 2) (2 * b * a + a ^ 2) p)) = g ∘ test by rfl, hdt.deriv, ← hscore]
  refine (hdu.sub hc).congr_of_eventuallyEq ?_
  filter_upwards [hud.continuousAt.eventually (Ioi_mem_nhds hu),
    hAd.continuousAt.eventually (Ioi_mem_nhds hA)] with s hus hAs
  change poissonKL (u s) (twoPointQ (b ^ 2) (A s) p) = g (u s) - C s
  rw [poissonKL_twoPointQ_eq hbase hAs hp₀ hp₁ hus]
  rw [show g (u s) = _ from poissonKL_twoPointQ_eq hbase hA hp₀ hp₁ hus]
  obtain ⟨K', _, hK'⟩ := twoPointPsi_linear_bound hbase hAs hp₀ hp₁
  dsimp only [C]
  simp only [mul_sub]
  rw [(summable_poissonPmf_mul_of_linear hus.le hK').tsum_sub
    (summable_poissonPmf_mul_of_linear hus.le hgK)]
  ring

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonBinaryUpperPosterior_eq,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredPoissonBinaryDiv_hasDerivAt_width] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
