import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.IdentificationThreshold
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RandomGain

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Filter Set
noncomputable section

def lowerRate (p q R : ℝ) := liminf (fun n => blockExponent p q n (rateMessages R n)) atTop

def strictGainSet (p R : ℝ) := {q ∈ Ico (0:ℝ) (1/2) |
  upperExponent p (1/2) (rateMessages R) < lowerRate p q R}

def strictThreshold (p R : ℝ) := sSup (strictGainSet p R)

/-- The cited no-feedback comparison is isolated as hE. On the interval of
Burnashev's equality it holds with equality, which is all the transfer needs. -/
theorem threshold_transfer {p R : ℝ} (hp : 0 < p ∧ p < 1/2) (hR : 0 < R)
    (hr : expurgatedRate p ≤ R ∧ R < criticalRate p)
    (hE : upperExponent p (1/2) (rateMessages R) ≤ randomIntercept p - R) :
    ∃ q ∈ Ioc (0:ℝ) (1/2), identificationInfo p q (shellDistance p) = R-expurgatedRate p ∧
      q ≤ strictThreshold p R ∧ strictThreshold p R ≤ 1/2 ∧
      (R = expurgatedRate p → strictThreshold p R = 1/2) := by
  obtain ⟨q,hq,h,he,hq'⟩ := identification_threshold hp hr
  have hh : Ico (0:ℝ) q ⊆ strictGainSet p R := by
    intro t ht
    have ht' : 0 ≤ t ∧ t < 1/2 := ⟨ht.1,ht.2.trans_le hq.2⟩
    exact ⟨ht',hE.trans_lt (random_rate_gain hp ht' hR
      ((hq' t ⟨ht'.1,ht'.2.le⟩).2.mpr ht.2))⟩
  have hb : (1:ℝ)/2 ∈ upperBounds (strictGainSet p R) := fun _ ht => ht.1.2.le
  have hn := Set.nonempty_Ico.mpr hq.1
  have h₁ : q ≤ strictThreshold p R :=
    (csSup_Ico hq.1).symm.le.trans (csSup_le_csSup ⟨_,hb⟩ hn hh)
  have h₂ : strictThreshold p R ≤ 1/2 := csSup_le (hn.mono hh) hb
  exact ⟨q,hq,h,h₁,h₂,fun e => le_antisymm h₂ ((he.mpr e).symm.le.trans h₁)⟩

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``threshold_transfer
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "threshold_transfer depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
