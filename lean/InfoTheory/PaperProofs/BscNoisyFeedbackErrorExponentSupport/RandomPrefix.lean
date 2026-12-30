import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.EnsembleAffinity
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.DirectedEstimate
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.OneBitSuffix

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

theorem random_prefix_bound {p q d lo hi ρ : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hq : 0 ≤ q ∧ q < 1/2) (hd : 0 < d ∧ d < 1/2) (hr : 0 < ρ ∧ ρ ≤ 1)
    (m l k : ℕ) :
    let V := shellBound m k (idPlus p q) d lo hi ρ
    noisyMinError p q (m+l) (k+2) ≤ ((k:ℝ)+2) *
      (2*exp (-(l:ℝ)*bscB p)*wordMean (m:=m) (distanceWeight p) +
       2*wordMean (m:=m) (directedEnvelope p d lo hi V)) := by
  intro V
  obtain ⟨G,hG⟩ := global_ml_exists m k (idPlus p q) d lo hi
  let E := fun Y => oneBitEncoder l Y (G Y)
  let c := 2*exp (-(l:ℝ)*bscB p)
  let D := wordMean (m:=m) (directedEnvelope p d lo hi V)
  let W := wordMean (m:=m) (distanceWeight p)
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => by unfold distanceWeight; positivity
  have hD : 0 ≤ D := by
    refine Finset.sum_nonneg fun _ _ => ?_
    unfold directedEnvelope distanceWeight
    split <;> positivity
  have hc : 0 ≤ c := by unfold c; positivity
  rw [show (k:ℝ)+2 = ((k+2:ℕ):ℝ) by norm_num]
  refine ensemble_affinity p q (by omega) E (add_nonneg (mul_nonneg hc hW) (by change 0 ≤ 2*D; positivity)) ?_
  intro i j hij
  let F := fun Y : Fin (k+2) → Word m => prefixAffinity p (Y i) (Y j)
  have h (Y : Fin (k+2) → Word m) :
      affinity p q (E Y) i j ≤ c*F Y + directedCost p q G i j Y + directedCost p q G j i Y := by
    refine (oneBit_overlap (p:=p) (q:=q) ⟨hp.1,by linarith [hp.2]⟩
      ⟨hq.1,by linarith [hq.2]⟩ Y (G Y) hij l).trans_eq ?_
    unfold directedCost F
    rw [prefix_comm p (Y j) (Y i)]
    unfold prefixAffinity c
    ring
  refine (iid_mono h).trans ?_
  rw [iid_add,iid_add,iid_mul]
  have h₁ : iidMean (directedCost p q G i j) ≤ D := directed_estimate hp hq hd hr hG hij.ne
  have h₂ : iidMean (directedCost p q G j i) ≤ D := directed_estimate hp hq hd hr hG hij.ne'
  have h₃ : c*iidMean F ≤ c*W := mul_le_mul_of_nonneg_left (prefix_estimate p hij.ne) hc
  change c*iidMean F + _ + _ ≤ c*W + 2*D
  linarith only [h₁,h₂,h₃]

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``random_prefix_bound
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "random_prefix_bound depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
