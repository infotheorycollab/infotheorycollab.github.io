import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Arithmetic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory Real Filter
open scoped ENNReal Topology

namespace Reverse
open scoped RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

theorem exp_linear {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : exp x ≤ 1+2*x := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ))
    (sub_nonneg.mpr h₁) h₀ (sub_add_cancel 1 x)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,exp_zero] at h
  nlinarith [mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le h₀]

def cutoff (d τ H D A B p δ : ℝ) :=
  min (√(d/τ)) (min ((d*δ/(4*H*A))^(p-2)⁻¹)
    (min (d*δ/(4*H*B)) (√(d*δ/(8*D*τ)))))

/-- Scalar estimates for each of the three error charges. Here H = N(X)N(Y),
D = N(W)N(X+Y), and τ is the trace of ΛC. -/
theorem cutoff_bounds {d τ H D A B p δ : ℝ} (hd : 0 < d) (ht : 0 < τ)
    (hH : 0 < H) (hD : 0 < D) (hA : 0 < A) (hB : 0 < B) (hp : 2 < p)
    (hδ : 0 < δ) :
    0 < cutoff d τ H D A B p δ ∧
      ∀ t : ℝ, 0 < t → t ≤ cutoff d τ H D A B p δ →
      τ/d*t^2 ≤ 1 ∧ δ/4 ≤ δ-H/d*(A*t^(p-2)+B*t)-2*τ/d*D*t^2 := by
  have hb : 0 ≤ d/τ := by positivity
  have hp' : 0 < p-2 := by linarith
  have h₀ : 0 < cutoff d τ H D A B p δ := by
    unfold cutoff
    exact lt_min (Real.sqrt_pos.2 (by positivity)) (lt_min (by positivity)
      (lt_min (by positivity) (Real.sqrt_pos.2 (by positivity))))
  refine ⟨h₀,fun t hpos h => ?_⟩
  unfold cutoff at h
  simp only [le_min_iff] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have h₁' := pow_le_pow_left₀ hpos.le h₁ 2
  rw [Real.sq_sqrt hb] at h₁'
  have h₂' := (Real.le_rpow_inv_iff_of_pos hpos.le (by positivity) hp').mp h₂
  have h₄' := pow_le_pow_left₀ hpos.le h₄ 2
  rw [Real.sq_sqrt (by positivity)] at h₄'
  have e₁ : τ/d*t^2 ≤ 1 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hd).2
    convert (le_div_iff₀ ht).mp h₁' using 1 <;> ring
  have e₂ : H/d*(A*t^(p-2)) ≤ δ/4 := by
    have h' := (le_div_iff₀ (by positivity : 0 < 4*H*A)).mp h₂'
    calc
      H/d*(A*t^(p-2)) = (t^(p-2)*(4*H*A))/(4*d) := by field_simp <;> ring
      _ ≤ δ/4 := (div_le_iff₀ (by positivity : 0 < 4*d)).2 (by
        convert h' using 1 <;> ring)
  have e₃ : H/d*(B*t) ≤ δ/4 := by
    have h' := (le_div_iff₀ (by positivity : 0 < 4*H*B)).mp h₃
    calc
      H/d*(B*t) = (t*(4*H*B))/(4*d) := by field_simp <;> ring
      _ ≤ δ/4 := (div_le_iff₀ (by positivity : 0 < 4*d)).2 (by
        convert h' using 1 <;> ring)
  have e₄ : 2*τ/d*D*t^2 ≤ δ/4 := by
    have h' := (le_div_iff₀ (by positivity : 0 < 8*D*τ)).mp h₄'
    calc
      2*τ/d*D*t^2 = (t^2*(8*D*τ))/(4*d) := by field_simp <;> ring
      _ ≤ δ/4 := (div_le_iff₀ (by positivity : 0 < 4*d)).2 (by
        convert h' using 1 <;> ring)
  refine ⟨e₁,?_⟩
  rw [mul_add]
  linarith only [e₂,e₃,e₄]

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.exp_linear, ``Reverse.cutoff_bounds] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
