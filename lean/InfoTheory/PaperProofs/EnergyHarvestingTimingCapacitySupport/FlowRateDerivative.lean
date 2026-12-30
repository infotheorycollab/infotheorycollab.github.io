import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowLagrangianSeries

/-! Derivatives of the mean and the ratio defining the timing rate. -/

noncomputable section

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace DAGFlow

variable {q₀ : ℝ}

/-- The partial derivative of the rate when the flow has locally summable
derivative columns and a positive mean. -/
def rateSlope (F : DAGFlow q₀) (q : ℝ) : ℝ :=
  (∑' j, F.lagrangianColumnSlope (F.atParameter q).rate q j) / (F.atParameter q).mean

/-- Derivatives of the destination-weighted output probabilities sum to the
derivative of the mean under a common summable bound. -/
theorem hasDerivAt_mean_of_dominated (F : DAGFlow q₀) {a b q : ℝ} (hq : q ∈ Set.Ioo a b)
    (hF : (F.atParameter q).FiniteMean) (u : ℕ → ℝ) (hu : Summable u)
    (hBound : ∀ (j : ℕ) (s : ℝ), s ∈ Set.Ioo a b →
      |(j : ℝ) * deriv (fun t => (F.atParameter t).outP j) s| ≤ u j) :
    HasDerivAt (fun s => (F.atParameter s).mean)
      (∑' j : ℕ, (j : ℝ) * deriv (fun t => (F.atParameter t).outP j) q) q := by
  have hD (j : ℕ) (s : ℝ) :
      HasDerivAt (fun t => (j : ℝ) * (F.atParameter t).outP j)
        ((j : ℝ) * deriv (fun t => (F.atParameter t).outP j) s) s := by
    rw [(F.hasDerivAt_outP_atParameter s j).deriv]
    exact (F.hasDerivAt_outP_atParameter s j).const_mul _
  change HasDerivAt (fun s => ∑' j : ℕ, (j : ℝ) * (F.atParameter s).outP j) _ q
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun (j : ℕ) s => (j : ℝ) * (F.atParameter s).outP j)
    (g' := fun (j : ℕ) s => (j : ℝ) * deriv (fun t => (F.atParameter t).outP j) s)
    hu isOpen_Ioo (convex_Ioo a b).isPreconnected (fun j s _ => hD j s)
    (fun j s hs => by simpa only [Real.norm_eq_abs] using hBound j s hs) hq hF hq

/-- The derivative of the rate is the derivative of the Lagrangian with
the time cost frozen at the rate at the base point, divided by the mean. -/
theorem hasDerivAt_rate_of_lagrangian (F : DAGFlow q₀) {q e g : ℝ}
    (hM : (F.atParameter q).mean ≠ 0)
    (hMean : HasDerivAt (fun s => (F.atParameter s).mean) e q)
    (hLag : HasDerivAt (fun s => (F.atParameter s).mutualInfo -
      (F.atParameter q).rate * (F.atParameter s).mean) g q) :
    HasDerivAt (fun s => (F.atParameter s).rate) (g / (F.atParameter q).mean) q := by
  let D := F.atParameter q
  let c := D.rate
  have hZero : D.mutualInfo - c * D.mean = 0 := by
    change D.mutualInfo - D.mutualInfo / D.mean * D.mean = 0
    rw [div_mul_cancel₀ _ (show D.mean ≠ 0 from hM), sub_self]
  have hDiv := hLag.fun_div hMean hM
  change HasDerivAt _ ((g * D.mean - (D.mutualInfo - c * D.mean) * e) / D.mean ^ 2) q at hDiv
  have hSlope : (g * D.mean - (D.mutualInfo - c * D.mean) * e) / D.mean ^ 2 = g / D.mean := by
    rw [hZero, zero_mul, sub_zero]
    field_simp [show D.mean ≠ 0 from hM]
  rw [hSlope] at hDiv
  apply (hDiv.add_const c).congr_of_eventuallyEq
  filter_upwards [hMean.continuousAt.eventually_ne hM] with s hs
  change (F.atParameter s).mutualInfo / (F.atParameter s).mean =
    ((F.atParameter s).mutualInfo - c * (F.atParameter s).mean) / (F.atParameter s).mean + c
  field_simp [hs]
  ring

end DAGFlow

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``DAGFlow.hasDerivAt_mean_of_dominated, ``DAGFlow.hasDerivAt_rate_of_lagrangian] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
