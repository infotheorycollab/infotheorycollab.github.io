import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Variational
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open Set

/-- An event of mass q identified on both sides of a channel. The
off-diagonal test value log(1/2) makes the exponential correction zero
without evaluating a likelihood ratio at zero. -/
theorem separation_test {q : ℝ} (hq : 0 < q) {A B : Set Ω}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hd : Disjoint A B)
    (pa : P.real A = q) (pb : P.real B = 0)
    (qa : Q.real A = q*q) (qb : Q.real B = 2*q*(1-q)) :
    ENNReal.ofReal (q * log q⁻¹) ≤ klDiv P Q := by
  let F := fun x => A.indicator (fun _ => log q⁻¹) x +
    B.indicator (fun _ => log (1/2)) x
  have hf : Integrable F P :=
    ((integrable_const _).indicator ha).add ((integrable_const _).indicator hb)
  have he : (fun x => exp (F x) - 1) =
      fun x => A.indicator (fun _ => q⁻¹-1) x + B.indicator (fun _ => (1:ℝ)/2-1) x := by
    funext x
    by_cases hx : x ∈ A
    · have hn := Set.disjoint_left.mp hd hx
      simp [F,hx,hn,Real.exp_neg,Real.exp_log hq]
    by_cases hy : x ∈ B
    · simp [F,hx,hy,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2)]
    simp [F,hx,hy]
  have hg : Integrable (fun x => exp (F x) - 1) Q := by
    rw [he]
    exact ((integrable_const _).indicator ha).add ((integrable_const _).indicator hb)
  have hp : (∫ x, F x ∂P) = q * log q⁻¹ := by
    unfold F
    rw [integral_add ((integrable_const _).indicator ha) ((integrable_const _).indicator hb),
      integral_indicator_const _ ha,integral_indicator_const _ hb,pa,pb,zero_smul,add_zero,smul_eq_mul]
  have hc : (∫ x, (exp (F x) - 1) ∂Q) = 0 := by
    rw [he,integral_add ((integrable_const _).indicator ha) ((integrable_const _).indicator hb),
      integral_indicator_const _ ha,integral_indicator_const _ hb,qa,qb,smul_eq_mul,smul_eq_mul]
    rw [mul_sub,mul_assoc q q, mul_inv_cancel₀ hq.ne']
    ring
  simpa only [hp,hc,sub_zero] using test_bound hf hg

open Lean in
run_cmd do
  for n in #[``separation_test] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
