import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.WrappedComplex
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.WrappedContinuity

/-! The exact two-coordinate wrapped Gaussian formula and its high-SNR limit.
The period and power are extended at nonpositive values only to state the
ordinary real limit at positive infinity. -/

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Real NNReal Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Density in the variance parametrization of the manuscript. -/
noncomputable def wrappedNormalDensity (α x : ℝ) :=
  wrapDensity (Real.sqrt α)⁻¹ (x : UnitAddCircle)

noncomputable def wrappedNormalEntropy (α : ℝ) :=
  -(∫ x in Set.Ioc (0:ℝ) 1, wrappedNormalDensity α x * Real.log (wrappedNormalDensity α x))

theorem wrappedNormalDensity_formulas {α : ℝ} (hα : 0 < α) (x : ℝ) :
    wrappedNormalDensity α x =
      (∑' n : ℤ, 1/Real.sqrt (2*π*α) * Real.exp (-((x-n)^2)/(2*α))) ∧
    wrappedNormalDensity α x =
      1 + 2 * ∑' n : ℕ, Real.exp (-2*π^2*((n:ℝ)+1)^2*α) * Real.cos (2*π*(n+1)*x) := by
  have h : 0 < (Real.sqrt α)⁻¹ := by positivity
  have he : α = ((Real.sqrt α)⁻¹)⁻¹^2 := by rw [inv_inv,Real.sq_sqrt hα.le]
  exact ⟨wrapDensity_lattice h he x,wrapDensity_fourier h he x⟩

private theorem wrapEntropy_variance {L : ℝ} (hL : 0 < L) :
    wrapEntropy L = wrappedNormalEntropy (L⁻¹^2) := by
  unfold wrappedNormalEntropy wrappedNormalDensity
  rw [Real.sqrt_sq (inv_nonneg.mpr hL.le),inv_inv,wrapEntropy_interval]

/-- Actual physical mutual information of the two residues with the noisy symbol. -/
noncomputable def wrapRate (P L s : ℝ) : ℝ :=
  if h : 0 < L then
    letI : Fact (0 < L) := ⟨h⟩
    (jointInformation (wrapPhysicalJoint P.toNNReal L s)).toReal
  else 0

private theorem wrapRate_scale {P L s : ℝ} (hp : 0 < P) (hL : 0 < L) (hs : 0 ≤ s) :
    wrapRate P L s = 2 * (wrapEntropy L - wrapEntropy (L*Real.sqrt (1+s*P))) := by
  letI : Fact (0 < L) := ⟨hL⟩
  have h : 0 < (P.toNNReal : ℝ) := by rwa [Real.coe_toNNReal _ hp.le]
  rw [wrapRate,dif_pos hL,wrapPhysical_information P.toNNReal L s h hs,Real.coe_toNNReal _ hp.le]

/-- Theorem 7, including the zero squared gain. -/
theorem fading_wrap_exact {P L s : ℝ} (hp : 0 < P) (hL : 0 < L) (hs : 0 ≤ s) :
    wrapRate P L s = 2 * (wrappedNormalEntropy (L⁻¹^2) -
      wrappedNormalEntropy ((1+s*P)⁻¹ * L⁻¹^2)) := by
  rw [wrapRate_scale hp hL hs,wrapEntropy_variance hL,
    wrapEntropy_variance (show 0 < L*Real.sqrt (1+s*P) by positivity),
    mul_inv_rev,mul_pow,inv_pow (Real.sqrt _),Real.sq_sqrt (by positivity)]

private theorem high_power_scale {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    Tendsto (fun p : ℝ => (c/Real.sqrt p*Real.sqrt (1+s*p))⁻¹^2) atTop
      (𝓝 ((c*Real.sqrt s)⁻¹^2)) := by
  have h : Tendsto (fun p : ℝ => p⁻¹+s) atTop (𝓝 s) := by
    simpa using (tendsto_inv_atTop_zero.add_const s)
  rw [inv_pow,mul_pow,Real.sq_sqrt hs.le]
  refine ((h.const_mul (c^2)).inv₀ (by positivity)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with p hp
  rw [inv_pow,mul_pow,Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt hp.le]
  congr 1
  field_simp
  <;> ring

/-- Theorem 7, fixed positive squared gain and period c/√P. -/
theorem fading_wrap_high_snr {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    Tendsto (fun P : ℝ => wrapRate P (c/Real.sqrt P) s) atTop
      (𝓝 (-2 * wrappedNormalEntropy ((c^2*s)⁻¹))) := by
  have ha : Tendsto (fun p : ℝ => (c/Real.sqrt p)⁻¹^2) atTop atTop := by
    refine (tendsto_id.atTop_div_const (show 0 < c^2 by positivity)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with p hp
    rw [inv_div,div_pow,Real.sq_sqrt hp.le]
    rfl
  have h₁ := wrapEntropy_tendsto_uniform (fun p => c/Real.sqrt p)
    ((eventually_gt_atTop (0:ℝ)).mono fun p hp => by positivity) ha
  have hd : 0 < c*Real.sqrt s := by positivity
  have h₂ := wrapEntropy_tendsto_positive (fun p => c/Real.sqrt p*Real.sqrt (1+s*p))
    ((eventually_gt_atTop (0:ℝ)).mono fun p hp => by positivity) hd (high_power_scale hs hc)
  have h := (h₁.sub h₂).const_mul 2
  rw [wrapEntropy_variance hd,inv_pow,mul_pow,Real.sq_sqrt hs.le,zero_sub,mul_neg,
    ← neg_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with p hp
  exact (wrapRate_scale hp (by positivity) hs.le).symm

open Lean in
run_cmd do
  for decl in [``wrappedNormalDensity,``wrappedNormalEntropy,``wrappedNormalDensity_formulas,
      ``wrapRate,``fading_wrap_exact,``fading_wrap_high_snr] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
