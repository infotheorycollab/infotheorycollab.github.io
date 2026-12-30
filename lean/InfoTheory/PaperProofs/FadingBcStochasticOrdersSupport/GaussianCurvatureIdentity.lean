import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCurvatureTail
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCurvatureFinite

open MeasureTheory Set
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Integral representation of a single Gaussian eigenvalue log term. -/
theorem gaussian_log_min_curvature {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    IntegrableOn (fun t : ℝ => min s t * (a^2/(1+a*t)^2)) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), min s t * (a^2/(1+a*t)^2)) = Real.log (1+a*s) := by
  let f := fun t : ℝ => min s t * (a^2/(1+a*t)^2)
  let g := fun t : ℝ => t * (a^2/(1+a*t)^2)
  let h := fun t : ℝ => s * (a^2/(1+a*t)^2)
  have hc : ContinuousOn g (uIcc (0 : ℝ) s) := by
    dsimp [g]
    have hn : ContinuousOn (fun _ : ℝ => a^2) (uIcc (0 : ℝ) s) := continuousOn_const
    have hd : ContinuousOn (fun x : ℝ => (1+a*x)^2) (uIcc (0 : ℝ) s) := by fun_prop
    refine continuousOn_id.mul (hn.div hd ?_)
    intro x hx
    have hx0 : 0 ≤ x := (show x ∈ Icc 0 s by simpa [uIcc_of_le hs] using hx).1
    change (1+a*x)^2 ≠ 0
    exact pow_ne_zero _ (by positivity)
  have hig : IntegrableOn g (Ioc 0 s) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp hc.intervalIntegrable
  have hih : IntegrableOn h (Ioi s) := Integrable.const_mul (gaussian_curvature_tail ha hs).1 s
  have hfg : EqOn g f (Ioc 0 s) := by
    intro t ht
    simp [f,g,min_eq_right ht.2]
  have hfh : EqOn h f (Ioi s) := by
    intro t ht
    simp [f,h,min_eq_left (mem_Ioi.mp ht).le]
  have hif1 : IntegrableOn f (Ioc 0 s) := hig.congr_fun hfg measurableSet_Ioc
  have hif2 : IntegrableOn f (Ioi s) := hih.congr_fun hfh measurableSet_Ioi
  have hsplit : (∫ t in Ioi (0 : ℝ), f t) = (∫ t in Ioc 0 s, g t) + (∫ t in Ioi s, h t) := by
    rw [← Ioc_union_Ioi_eq_Ioi hs, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hif1 hif2]
    congr 1
    · exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => (hfg ht).symm)
    · exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => (hfh ht).symm)
  have hg : (∫ t in Ioc 0 s, g t) = Real.log (1+a*s) + 1/(1+a*s) - 1 := by
    simpa [g, intervalIntegral.integral_of_le hs] using gaussian_curvature_weighted_integral ha hs
  have hh : (∫ t in Ioi s, h t) = s * (a/(1+a*s)) := by
    rw [show (∫ t in Ioi s, h t) = s * (∫ t in Ioi s, a^2/(1+a*t)^2) from integral_const_mul s (fun t : ℝ => a^2/(1+a*t)^2)]
    rw [(gaussian_curvature_tail ha hs).2]
  constructor
  · change IntegrableOn f (Ioi 0)
    rw [← Ioc_union_Ioi_eq_Ioi hs]
    exact hif1.union hif2
  · change (∫ t in Ioi (0 : ℝ), f t) = _
    rw [hsplit,hg,hh]
    have hn : 1+a*s ≠ 0 := by positivity
    field_simp
    ring

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_log_min_curvature).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_log_min_curvature depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
