import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderBayes
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.BayesQuadratic

/-! Exact quadratic filter update for the centered sign prior. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge
noncomputable section

variable (Q : FirstOrder) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
local notation "W" => bsc p hp hu

lemma FirstOrder.centered_step (n : ℕ) (y : Words n) (b : Bool) :
    let d := Q.source.bias
    let a := -(1-Q.q)
    let m := predict W Q.source n y
    let P := (inputPast W Q.source n).snd.pmf y
    let R := (inputPast W Q.source (n+1)).snd.pmf (Fin.snoc y b)
    R * (predict W Q.source (n+1) (Fin.snoc y b)-d) =
      R * (a*(m-d)) + P * (a*((1-2*p)*spin b)*(1-m^2)/2) := by
  intro d a m P R
  dsimp only [R,d,m,P,a]
  rw [mul_sub, Q.bsc_transition p hp hu n y b, bsc_predict_output]
  have h : (2-Q.q)*Q.source.bias = Q.q := by
    rw [Q.bias,mul_div_cancel₀ _ Q.denom_pos.ne']
  linear_combination -P*(1+(1-2*p)*spin b*m)/2 * h

lemma FirstOrder.variance_step (hr : (1-2*p)^2 < 1) (n : ℕ) (y : Words n) :
    let d := Q.source.bias
    let m := predict W Q.source n y
    let t := (1-2*p)^2
    (∑ b, (inputPast W Q.source (n+1)).snd.pmf (Fin.snoc y b) *
      (predict W Q.source (n+1) (Fin.snoc y b)-d)^2) =
    (inputPast W Q.source n).snd.pmf y *
      (((-(1-Q.q))*(m-d))^2 + (-(1-Q.q))^2 * (t*(1-m^2)^2/(1-t*m^2))) := by
  intro d m t
  rw [Fintype.sum_bool, add_comm]
  apply bayes_identity hr (abs_predict W Q.source n y)
  · simpa [spin] using bsc_predict_output p hp hu Q.source n y false
  · rw [bsc_predict_output]
    simp only [spin,↓reduceIte,m]
    ring
  · simpa [spin,m,d] using Q.centered_step p hp hu n y false
  · rw [Q.centered_step p hp hu n y true]
    simp only [spin,↓reduceIte,m,d]
    ring

def FirstOrder.risk (n : ℕ) :=
  av (inputPast W Q.source n).snd (fun y => (predict W Q.source n y-Q.source.bias)^2)

lemma FirstOrder.risk_step (hr : (1-2*p)^2 < 1) (n : ℕ) :
    Q.risk p hp hu (n+1) ≤ (1-Q.q)^2 *
      (Q.risk p hp hu n+(1-2*p)^2/(1-(1-2*p)^2)) := by
  let P := (inputPast W Q.source n).snd
  let f := fun y => (predict W Q.source n y-Q.source.bias)^2
  let c := (1-2*p)^2/(1-(1-2*p)^2)
  have he : (1-Q.q)^2*(Q.risk p hp hu n+c) =
      ∑ y, P.pmf y * ((1-Q.q)^2*(f y+c)) := by
    change _ = av P (fun y => (1-Q.q)^2*(f y+c))
    rw [av_scale]
    simp only [av,mul_add,sum_add_distrib,← sum_mul,P.sum_one,one_mul]
    rfl
  rw [he]
  unfold risk av
  rw [← (Fin.snocEquiv fun _ : Fin (n+1) => Bool).sum_comp, Fintype.sum_prod_type,sum_comm]
  refine sum_le_sum fun y _ => ?_
  simp only [Fin.snocEquiv_apply, Q.variance_step p hp hu hr n y]
  apply mul_le_mul_of_nonneg_left _ (P.nonneg y)
  rw [mul_pow,neg_sq,← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (bayes_variance hr (abs_predict W Q.source n y))) (sq_nonneg _)

end
run_cmd do
  for result in #[``FirstOrder.centered_step, ``FirstOrder.variance_step, ``FirstOrder.risk_step] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
