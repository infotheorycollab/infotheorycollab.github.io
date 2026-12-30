import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.MLAffinity
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PairEstimate

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport Real
noncomputable section
variable {m n K : ℕ}

theorem iid_sum (f : (Fin K → Word m) → Fin n → ℝ) :
    iidMean (fun X => ∑ i, f X i) = ∑ i, iidMean (fun X => f X i) := by
  simp only [iidMean,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem ensemble_affinity (p q : ℝ) (hK : 0 < K)
    (E : (Fin K → Word m) → FeedbackEncoder K n) {C : ℝ} (hC : 0 ≤ C)
    (hpair : ∀ i j, i < j → iidMean (fun X => affinity p q (E X) i j) ≤ C) :
    noisyMinError p q n K ≤ (K:ℝ)*C := by
  have h (i j : Fin K) : iidMean (fun X => if j = i then 0 else affinity p q (E X) i j) ≤ C := by
    rcases lt_trichotomy i j with h|h|h
    · simpa only [ite_eq_right h.ne'] using hpair i j h
    · subst j
      simpa [iid_const] using hC
    · simp only [ite_eq_right h.ne]
      simp_rw [fun X => affinity_comm p q (E X) i j]
      exact hpair j i h
  have ht := iid_mono (fun X => optimal_affinity p q hK (E X))
  rw [iid_const,iid_mul,iid_sum] at ht
  refine ht.trans ?_
  have hu (i : Fin K) :
      iidMean (fun X => ∑ j, if j = i then 0 else affinity p q (E X) i j) ≤ (K:ℝ)*C := by
    rw [iid_sum]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h i j))
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hu i))
    (show 0 ≤ 1/(K:ℝ) by positivity)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``ensemble_affinity
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "ensemble_affinity depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
