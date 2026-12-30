import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor

/-! Taylor factorization along one coordinate, with the other coordinate as a parameter. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open Filter MeasureTheory Set
open scoped Topology

private noncomputable def directionalDerivative (e : ℝ × ℝ) (f : ℝ × ℝ → ℝ)
    (z : ℝ × ℝ) : ℝ := fderiv ℝ f z e

private theorem directionalDerivative_contDiffOn {m : ℕ} {u : Set (ℝ × ℝ)} (hu : IsOpen u)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (m + 1 : ℕ) f u) (e : ℝ × ℝ) :
    ContDiffOn ℝ m (directionalDerivative e f) u := by
  have hd : ContDiffOn ℝ m (fderiv ℝ f) u := hf.fderiv_of_isOpen hu (by norm_cast)
  exact hd.clm_apply contDiffOn_const

private theorem scale_first_mem_ball {r : ℝ} {z : ℝ × ℝ} (hz : z ∈ Metric.ball 0 r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t * z.1, z.2) ∈ Metric.ball (0 : ℝ × ℝ) r := by
  change z ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r at hz
  change (t * z.1, z.2) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r
  rw [← ball_prod_same] at hz ⊢
  simp only [mem_prod, Metric.mem_ball, Real.dist_eq, sub_zero] at hz ⊢
  refine ⟨?_, hz.2⟩
  rw [abs_mul, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hz.1

/-- The second-derivative integral for the Taylor factor along the first coordinate. -/
noncomputable def firstSquareFactor (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1,
    (1 - t) * directionalDerivative (1, 0) (directionalDerivative (1, 0) f) (t * z.1, z.2)

/-- Taking the square factor uses two derivatives, uniformly in the second coordinate. -/
theorem firstSquareFactor_contDiffOn {m : ℕ} {r : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (m + 2 : ℕ) f (Metric.ball 0 r)) :
    ContDiffOn ℝ m (firstSquareFactor f) (Metric.ball 0 r) := by
  let u : Set (ℝ × ℝ) := Metric.ball 0 r
  have h1 : ContDiffOn ℝ (m + 1 : ℕ) (directionalDerivative (1, 0) f) u :=
    directionalDerivative_contDiffOn Metric.isOpen_ball hf (1, 0)
  have h2 : ContDiffOn ℝ m
      (directionalDerivative (1, 0) (directionalDerivative (1, 0) f)) u :=
    directionalDerivative_contDiffOn Metric.isOpen_ball h1 (1, 0)
  have hMap : ContDiff ℝ m (fun w : (ℝ × ℝ) × ℝ => (w.2 * w.1.1, w.1.2)) := by fun_prop
  have hWeight : ContDiff ℝ m (fun w : (ℝ × ℝ) × ℝ => 1 - w.2) := by fun_prop
  have hCompose := h2.comp hMap.contDiffOn
    (show MapsTo (fun w : (ℝ × ℝ) × ℝ => (w.2 * w.1.1, w.1.2))
      (u ×ˢ Icc (0 : ℝ) 1) u from fun _ hw => scale_first_mem_ball hw.1 hw.2)
  exact (hWeight.contDiffOn.mul hCompose).parametric_integral Metric.isOpen_ball isCompact_Icc
    Subset.rfl isCompact_Icc.measure_ne_top


private theorem scaleFirst_hasDerivAt {f : ℝ × ℝ → ℝ} (z : ℝ × ℝ) (t : ℝ)
    (hf : DifferentiableAt ℝ f (t * z.1, z.2)) :
    HasDerivAt (fun s : ℝ => f (s * z.1, z.2))
      (z.1 * directionalDerivative (1, 0) f (t * z.1, z.2)) t := by
  have hc : HasDerivAt (fun s : ℝ => (s * z.1, z.2)) (z.1, 0) t := by
    simpa only [id_eq, one_mul] using
      HasDerivAt.prodMk ((hasDerivAt_id t).mul_const z.1) (hasDerivAt_const t z.2)
  have hvalue :
      fderiv ℝ f (t * z.1, z.2) (z.1, 0) =
        z.1 * directionalDerivative (1, 0) f (t * z.1, z.2) := by
    calc
      _ = fderiv ℝ f (t * z.1, z.2) (z.1 • ((1 : ℝ), (0 : ℝ))) := by simp
      _ = _ := by rw [map_smul]; rfl
  simpa only [Function.comp_def, hvalue] using hf.hasFDerivAt.comp_hasDerivAt t hc

private theorem secondTaylorIntegral {g : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 g t)
    (hg0 : g 0 = 0) (hd0 : deriv g 0 = 0) :
    g 1 = ∫ t in Icc (0 : ℝ) 1, (1 - t) * iteratedDeriv 2 g t := by
  have hu : uIcc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := uIcc_of_le zero_le_one
  have hcont : ContDiffOn ℝ (1 + 1 : ℕ) g (uIcc (0 : ℝ) 1) := by
    rw [hu]
    exact fun t ht => (hg t ht).contDiffWithinAt
  have h := taylor_integral_remainder (n := 1) hcont
  rw [hu] at h
  have hUnique : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hZero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hdWithin : iteratedDerivWithin 1 g (Icc (0 : ℝ) 1) 0 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hUnique ((hg 0 hZero).of_le (by norm_num)) hZero,
      iteratedDeriv_one, hd0]
  have hpoly : taylorWithinEval g 1 (Icc (0 : ℝ) 1) 0 1 = 0 := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, taylorWithinEval_succ, taylor_within_zero_eval, hg0, hdWithin]
    simp
  rw [hpoly, sub_zero, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc] at h
  apply h.trans
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv hUnique (hg t ht) ht]
  norm_num [smul_eq_mul]

/-- An even function that vanishes on the first-coordinate axis factors there by the square. -/
theorem firstSquareFactor_eq {r : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Metric.ball 0 r))
    (hzero : ∀ y : ℝ, (0, y) ∈ Metric.ball (0 : ℝ × ℝ) r → f (0, y) = 0)
    (heven : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, f (-z.1, z.2) = f z)
    {z : ℝ × ℝ} (hz : z ∈ Metric.ball 0 r) :
    f z = z.1 ^ 2 * firstSquareFactor f z := by
  let u : Set (ℝ × ℝ) := Metric.ball 0 r
  let path : ℝ → ℝ × ℝ := fun t => (t * z.1, z.2)
  let g : ℝ → ℝ := f ∘ path
  let d : ℝ → ℝ := fun t => z.1 * directionalDerivative (1, 0) f (path t)
  have hPath : ContDiff ℝ 2 path := by dsimp [path]; fun_prop
  have hMaps : MapsTo path (Icc (0 : ℝ) 1) u := fun _ ht => scale_first_mem_ball hz ht
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hPath0 : (0, z.2) ∈ u := by simpa only [path, zero_mul] using hMaps h0
  have hFirst : ContDiffOn ℝ 1 (directionalDerivative (1, 0) f) u :=
    directionalDerivative_contDiffOn Metric.isOpen_ball hf (1, 0)
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 g t := fun t ht =>
    (hf.contDiffAt (Metric.isOpen_ball.mem_nhds (hMaps ht))).comp t hPath.contDiffAt
  have hg0 : g 0 = 0 := by
    simpa only [g, Function.comp_apply, path, zero_mul] using hzero z.2 hPath0
  have hderiv (t : ℝ) (ht : path t ∈ u) : HasDerivAt g (d t) t :=
    scaleFirst_hasDerivAt z t
      ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds ht)).differentiableAt (by norm_num))
  have hEvenG : (fun t : ℝ => g (-t)) =ᶠ[𝓝 0] g := by
    filter_upwards [hPath.continuous.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hMaps h0))]
      with t ht
    simpa only [g, Function.comp_apply, path, neg_mul] using heven (path t) ht
  have hNeg : HasDerivAt (fun t => g (-t)) (-(d 0)) 0 := by
    have hDer : HasDerivAt g (d 0) (-(0 : ℝ)) := by simpa only [neg_zero] using hderiv 0 (hMaps h0)
    simpa only [Function.comp_def, mul_neg, mul_one] using
      hDer.comp 0 ((hasDerivAt_id (0 : ℝ)).neg)
  have hD0 : deriv g 0 = 0 := by
    have h1 := (hderiv 0 (hMaps h0)).deriv
    have h2 := (hNeg.congr_of_eventuallyEq hEvenG.symm).deriv
    linarith
  have hSecond (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDeriv 2 g t = z.1 ^ 2 *
        directionalDerivative (1, 0) (directionalDerivative (1, 0) f) (path t) := by
    have heq : deriv g =ᶠ[𝓝 t] d := by
      filter_upwards [hPath.continuous.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hMaps ht))]
        with s hs
      exact (hderiv s hs).deriv
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq]
    have hDf : DifferentiableAt ℝ (directionalDerivative (1, 0) f) (path t) :=
      (hFirst.contDiffAt (Metric.isOpen_ball.mem_nhds (hMaps ht))).differentiableAt (by norm_num)
    simpa [d, path, pow_succ, mul_assoc] using ((scaleFirst_hasDerivAt z t hDf).const_mul z.1).deriv
  have htaylor := secondTaylorIntegral hg hg0 hD0
  change f (1 * z.1, z.2) = _ at htaylor
  rw [one_mul] at htaylor
  rw [firstSquareFactor, ← integral_const_mul]
  apply htaylor.trans
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  rw [hSecond t ht]
  simp only [path]
  ring

run_cmd do
  for result in #[``firstSquareFactor_contDiffOn, ``firstSquareFactor_eq] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
