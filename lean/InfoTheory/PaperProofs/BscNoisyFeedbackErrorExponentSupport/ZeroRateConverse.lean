import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.MessageDeletion
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.OptimizedConverse

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Filter Topology

noncomputable def upperZeroRate (p q : ℝ) :=
  sSup ((fun R => upperExponent p q (rateMessages R)) '' Set.Ioi (0 : ℝ))

/-- The operational positive-rate limsup has a right limit at zero.
This is F₊, with both inequalities of the second display of Theorem 1(2). -/
theorem zero_rate_converse {p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2) :
    Tendsto (fun R => upperExponent p q (rateMessages R)) (𝓝[>] 0) (𝓝 (upperZeroRate p q)) ∧
    ∀ R : ℝ, 0 < R → upperExponent p q (rateMessages R) ≤ upperZeroRate p q ∧
      upperZeroRate p q ≤ couplingUpper p q (1/2) := by
  let E := fun R => upperExponent p q (rateMessages R)
  have hmono : AntitoneOn E (Set.Ioi (0:ℝ)) := by
    intro R hR S _ hrs
    have ht : Tendsto (rateMessages R) atTop atTop :=
      tendsto_nat_ceil_atTop.comp (Real.tendsto_exp_atTop.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hR))
    apply upperExponent_antitone hp hq _ _ (ht.eventually (eventually_ge_atTop 2))
    exact Eventually.of_forall fun n =>
      Nat.ceil_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrs (by positivity)))
  have hb : ∀ x ∈ E '' Set.Ioi 0, x ≤ couplingUpper p q (1/2) := by
    rintro _ ⟨R,hR,rfl⟩
    exact rate_converse hp hq hR
  have hbd : BddAbove (E '' Set.Ioi 0) := ⟨_,hb⟩
  refine ⟨hmono.tendsto_nhdsGT hbd, fun R hR => ?_⟩
  exact ⟨le_csSup hbd ⟨R,hR,rfl⟩, csSup_le ⟨E R,R,hR,rfl⟩ hb⟩

open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``zero_rate_converse
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "zero_rate_converse depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
