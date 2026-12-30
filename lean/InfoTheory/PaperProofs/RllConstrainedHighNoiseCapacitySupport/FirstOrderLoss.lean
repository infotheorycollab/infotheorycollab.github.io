import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderRisk
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.PredictGap
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderMarkov

/-! Lemma 7 for the BSC, finite-parameter loss estimate obtained by
passing the uniform finite-history predictor bound through the rate limit. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge Filter
open scoped Topology
noncomputable section

variable (Q : FirstOrder) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
local notation "W" => bsc p hp hu

def FirstOrder.bscEnvelope (t : ℝ) :=
  t/2*(Q.source.bias^2 + (1-Q.q)^2*t/((1-(1-Q.q)^2)*(1-t))) + t^2

theorem FirstOrder.bsc_window_bound (hq : 0 < Q.q) (hr : (1-2*p)^2 ≤ 1/4) (n : ℕ) :
    outputGap (bscWindow (Q.source.law (n+1)) p hp hu) ≤ Q.bscEnvelope ((1-2*p)^2) := by
  let P := (inputPast W Q.source n).snd
  let t := (1-2*p)^2
  let f := predict W Q.source n
  rw [bsc_predict_gap]
  calc
    _ ≤ av P (fun y => t/2*f y^2+t^2) :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (deficit_prior_bound hr (abs_predict W Q.source n y)) (P.nonneg _)
    _ = t/2 * av P (fun y => f y^2) + t^2 := by
      simp only [av, mul_add,sum_add_distrib,← sum_mul,P.sum_one,one_mul,mul_sum]
      congr 1
      refine sum_congr rfl fun y _ => ?_
      ring
    _ ≤ _ := by
      unfold P f bscEnvelope
      rw [Q.second_moment]
      refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by unfold t; positivity)) le_rfl
      exact Q.risk_bound p hp hu hq (by linarith) n

theorem FirstOrder.bsc_loss (hq : 0 < Q.q) (hr : (1-2*p)^2 ≤ 1/4) :
    ∃ R, RateLimit W Q.source R ∧ (∀ m : ℕ, 1 ≤ m → R ∈ markovRates W m) ∧
      Real.log 2 - Real.binEntropy p - R ≤ Q.bscEnvelope ((1-2*p)^2) := by
  obtain ⟨R,hR,_,hl⟩ := bsc_gap_limit Q.source p hp hu
  refine ⟨R,hR,fun _ hm => Q.rate_mem W hm hR,
    le_of_tendsto hl (Eventually.of_forall fun n => ?_)⟩
  simpa only [gap_eq] using Q.bsc_window_bound p hp hu hq hr n

end
run_cmd do
  for result in #[``FirstOrder.bsc_window_bound, ``FirstOrder.bsc_loss] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
