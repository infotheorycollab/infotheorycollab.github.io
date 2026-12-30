import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.WrappedDensity

/-! Absolute convergence and the real cosine expansion of the wrapped law. -/

open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak
open scoped Real

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

noncomputable def wrapMode (α : ℝ) (j : ℤ) := Real.exp (-2*π^2*(j:ℝ)^2*α)

theorem wrapMode_summable {α : ℝ} (hα : 0 < α) : Summable (wrapMode α) := by
  let c := -2*π^2*α
  have hc : c < 0 := by
    unfold c
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (by positivity)) hα
  have hs : Summable (fun n : ℕ => wrapMode α n) := by
    refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) ?_
      (summable_geometric_of_lt_one (Real.exp_nonneg c) (Real.exp_lt_one_iff.mpr hc))
    intro n
    rw [wrapMode,Int.cast_natCast,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hn : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide) n
    calc
      _ = (n:ℝ)^2*c := by unfold c; ring
      _ ≤ _ := mul_le_mul_of_nonpos_right hn hc.le
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨hs,by simpa only [wrapMode,Int.cast_neg,neg_sq] using hs⟩

private theorem wrapCoeff {L : ℝ} (hL : 0 < L) (j : ℤ) :
    fourierCoeff (wrappedGaussian L 0) j = (wrapMode (L⁻¹^2) j : ℂ) := by
  rw [fourierCoeff_wrappedGaussian hL]
  simp only [zero_div,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one]
  unfold wrapMode
  rw [div_eq_mul_inv,mul_pow]
  ring_nf

theorem wrapDensity_hasSum_fourier {L : ℝ} (hL : 0 < L) (x : ℝ) :
    HasSum (fun j : ℤ => wrapMode (L⁻¹^2) j * Real.cos (2*π*j*x))
      (wrapDensity L (x : UnitAddCircle)) := by
  have hs : Summable (fourierCoeff (wrappedGaussian L 0)) := by
    have he : fourierCoeff (wrappedGaussian L 0) =
        fun j => (wrapMode (L⁻¹^2) j : ℂ) := funext (wrapCoeff hL)
    rw [he]
    exact Complex.summable_ofReal.mpr (wrapMode_summable (by positivity))
  have hf := has_pointwise_sum_fourier_series_of_summable (f := wrappedGaussian L 0)
    hs (x : UnitAddCircle)
  refine (Complex.hasSum_re hf).congr_fun ?_
  intro j
  rw [wrapCoeff hL, smul_eq_mul, fourier_coe_apply]
  have he : (2*↑π*Complex.I*(j:ℂ)*↑x/(↑(1:ℝ) : ℂ)) =
      ↑(2*π*(j:ℝ)*x)*Complex.I := by push_cast; ring
  rw [he,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]

/-- The manuscript's cosine series, indexed by m=n+1. -/
theorem wrapDensity_fourier {α L : ℝ} (hL : 0 < L) (hα : α = L⁻¹^2) (x : ℝ) :
    wrapDensity L (x : UnitAddCircle) =
      1 + 2 * ∑' n : ℕ, Real.exp (-2*π^2*((n:ℝ)+1)^2*α) * Real.cos (2*π*(n+1)*x) := by
  subst α
  let f := fun j : ℤ => wrapMode (L⁻¹^2) j * Real.cos (2*π*j*x)
  have hf : HasSum f (wrapDensity L (x : UnitAddCircle)) := wrapDensity_hasSum_fourier hL x
  obtain ⟨hp,hn'⟩ := summable_int_iff_summable_nat_and_neg.mp hf.summable
  have hn : Summable (fun n : ℕ => f (-(n+1 : ℤ))) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr hn'
  have he (j : ℤ) : f (-j) = f j := by
    simp [f,wrapMode,neg_mul,mul_neg]
  rw [← hf.tsum_eq,tsum_of_nat_of_neg_add_one hp hn,hp.tsum_eq_zero_add]
  simp_rw [he]
  simp only [f,wrapMode,Nat.cast_zero,Int.cast_zero,Nat.cast_add,Nat.cast_one,
    Int.cast_natCast,Int.cast_add,Int.cast_one,zero_pow (by decide : 2 ≠ 0),
    mul_zero,zero_mul,Real.exp_zero,Real.cos_zero,mul_one]
  ring

open Lean in
run_cmd do
  for decl in [``wrapMode,``wrapMode_summable,``wrapDensity_hasSum_fourier,
      ``wrapDensity_fourier] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
