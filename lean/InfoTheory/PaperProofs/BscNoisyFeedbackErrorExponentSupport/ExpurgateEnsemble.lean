import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.EnsembleAffinity
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ExpurgateRows

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
noncomputable section
variable {m n K M : ℕ}

theorem expurgate_ensemble (p q : ℝ) (hK : K = 2*M) (hM : 0 < M)
    (E : (Fin K → Word m) → FeedbackEncoder K n) {L C : ℝ} (hL : 0 < L)
    (hC : 0 ≤ C) (hc : (K:ℝ)*C ≤ 1/2)
    (hpair : ∀ i j, i < j → iidMean (fun X => clipped p q L (E X) i j) ≤ C) :
    maximalCode p q n M L⁻¹ := by
  have h (i j : Fin K) : iidMean (fun X => clipped p q L (E X) i j) ≤ C := by
    rcases lt_trichotomy i j with h|h|h
    · exact hpair i j h
    · subst j
      simpa [clipped,iid_const] using hC
    · have ht (X) : clipped p q L (E X) i j = clipped p q L (E X) j i := by
        simp [clipped,h.ne,h.ne',affinity_comm p q (E X) i j]
      simp_rw [ht]
      exact hpair j i h
  let F := fun X => ∑ i, ∑ j, clipped p q L (E X) i j
  have he : iidMean F ≤ (M:ℝ) := by
    unfold F
    rw [iid_sum]
    have hu (i : Fin K) : iidMean (fun X => ∑ j, clipped p q L (E X) i j) ≤ 1/2 := by
      rw [iid_sum]
      refine (Finset.sum_le_sum fun j _ => h i j).trans ?_
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hc
    refine (Finset.sum_le_sum fun i _ => hu i).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hK]
    push_cast
    ring
  obtain ⟨X,_,hx⟩ := Finset.exists_min_image Finset.univ F Finset.univ_nonempty
  have hX : F X ≤ iidMean F :=
    (iid_const (k:=K) (m:=m) (F X)).symm.le.trans (iid_mono (fun Y => hx Y (Finset.mem_univ _)))
  exact expurgate_rows p q hK hM (E X) hL (hX.trans he)

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``expurgate_ensemble
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "expurgate_ensemble depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
