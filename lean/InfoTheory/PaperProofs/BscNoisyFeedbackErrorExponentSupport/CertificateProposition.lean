import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateNoiseless
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CouplingContraction

/-! Proposition 2 for an arbitrary certified row of Table II. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate

def separation (p qi Ui qt Ut L : ℝ) : Prop :=
  couplingUpper p qi (1/2) ≤ Ui ∧ couplingUpper p qt (2/3) ≤ Ut ∧
    L ≤ noiselessThree p ∧ Ui < L ∧ Ut < L ∧
    (∀ q ∈ Set.Ico qi (1/2), ∀ R : ℝ, 0 < R →
      upperExponent p q (rateMessages R) ≤ upperZeroRate p q ∧
      upperZeroRate p q ≤ couplingUpper p q (1/2) ∧
      couplingUpper p q (1/2) < noiselessThree p ∧
      ∀ upper, noiselessThree p = zeroExponent upper p 0) ∧
    (∀ q ∈ Set.Ico qt (1/2),
      asymptoticExponent true p q (fun _ => 3) ≤ couplingUpper p q (2/3) ∧
      couplingUpper p q (2/3) < noiselessThree p ∧
      ∀ upper, noiselessThree p = asymptoticExponent upper p 0 (fun _ => 3))

theorem separation_of_bounds {p qi Ui qt Ut L : ℝ}
    (hp : 0 < p ∧ p < 1/2) (hi : 0 < qi) (ht : 0 < qt)
    (hi' : Ui < L) (ht' : Ut < L)
    (hA : couplingUpper p qi (1/2) ≤ Ui) (hB : couplingUpper p qt (2/3) ≤ Ut)
    (hL : L ≤ noiselessThree p) : separation p qi Ui qt Ut L := by
  refine ⟨hA,hB,hL,hi',ht',?_,?_⟩
  · intro q hq R hR
    obtain ⟨h₁,h₂⟩ := (zero_rate_converse hp ⟨hi.trans_le hq.1,hq.2⟩).2 R hR
    have h := coupling_antitone hp hi hq.1 hq.2 (f:=1/2) (by norm_num)
    exact ⟨h₁,h₂,(h.trans hA).trans_lt (hi'.trans_le hL),
      fun upper => (noiseless_equalities hp upper).1.symm⟩
  · intro q hq
    have h := coupling_antitone hp ht hq.1 hq.2 (f:=2/3) (by norm_num)
    exact ⟨(three_upper hp ⟨ht.trans_le hq.1,hq.2⟩).2,
      (h.trans hB).trans_lt (ht'.trans_le hL),
      fun upper => (noiseless_equalities hp upper).2.symm⟩

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``separation_of_bounds do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "separation_of_bounds depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
