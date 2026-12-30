import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CriticalIdentity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

def idPlus (p q : ℝ) := (1+(1-2*p)*(1-2*q))/2
def ccMix (a d ρ : ℝ) := (1-d)*a^(1/(1+ρ)) + d*((1:ℝ)/2)^(1/(1+ρ))
def ccTerm (a d b ρ : ℝ) := b^(1/(1+ρ)) * ccMix a d ρ ^ ρ
def ccRow (a d b ρ : ℝ) := ccTerm a d b ρ + ccTerm (1-a) d (1-b) ρ
def ccExponent (a d ρ : ℝ) :=
  -(1-d)*log (ccRow a d a ρ) - d*log (ccRow a d (1/2) ρ)

theorem idPlus_range {p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q < 1/2) :
    0 < idPlus p q ∧ idPlus p q < 1 := by
  have h : 0 < (1-2*p)*(1-2*q) := mul_pos (by linarith [hp.2]) (by linarith [hq.2])
  unfold idPlus
  constructor
  · linarith
  · nlinarith [hp.1,hp.2,hq.1]

theorem ccMix_pos {a d : ℝ} (ha : 0 < a) (hd : 0 < d ∧ d < 1) (ρ : ℝ) :
    0 < ccMix a d ρ := by
  have h₁ := sub_pos.mpr hd.2
  have h₂ := hd.1
  unfold ccMix
  positivity

theorem ccRow_zero (a d b : ℝ) : ccRow a d b 0 = 1 := by
  simp [ccRow,ccTerm]

theorem ccTerm_deriv {a d b : ℝ} (ha : 0 < a) (hd : 0 < d ∧ d < 1) (hb : 0 < b) :
    HasDerivAt (ccTerm a d b) (b*(log ((1-d)*a+d/2)-log b)) 0 := by
  have hi := hasDerivAt_id' (0:ℝ)
  have hh := (hasDerivAt_const (0:ℝ) (1:ℝ)).div (hi.const_add 1) (by norm_num)
  have hm := (((hasDerivAt_const _ a).rpow hh ha).const_mul (1-d)).add
    (((hasDerivAt_const _ (1/2:ℝ)).rpow hh (by norm_num)).const_mul d)
  have hu := ((hasDerivAt_const _ b).rpow hh hb).mul (hm.rpow hi (ccMix_pos ha hd 0))
  convert hu using 1
  · rfl
  norm_num [Pi.div_apply,Pi.add_apply]
  ring_nf

theorem ccRow_deriv {a d b : ℝ} (ha : 0 < a ∧ a < 1) (hd : 0 < d ∧ d < 1)
    (hb : 0 < b ∧ b < 1) :
    HasDerivAt (fun ρ => log (ccRow a d b ρ))
      (b*(log ((1-d)*a+d/2)-log b) + (1-b)*(log ((1-d)*(1-a)+d/2)-log (1-b))) 0 := by
  have h := (ccTerm_deriv ha.1 hd hb.1).add
    (ccTerm_deriv (sub_pos.mpr ha.2) hd (sub_pos.mpr hb.2))
  have hh := h.log (by change ccRow a d b 0 ≠ 0; rw [ccRow_zero]; norm_num)
  simpa only [ccRow,Pi.add_apply,show ccTerm a d b 0 + ccTerm (1-a) d (1-b) 0 = 1 from ccRow_zero a d b,div_one]
    using hh

/-- The derivative in Lemma 2 is exactly the identification mutual information. -/
theorem identification_slope {p q d : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hq : 0 ≤ q ∧ q < 1/2) (hd : 0 < d ∧ d < 1) :
    HasDerivAt (ccExponent (idPlus p q) d) (identificationInfo p q d) 0 := by
  have ha := idPlus_range hp hq
  have h := ((ccRow_deriv ha hd ha).const_mul (-(1-d))).sub
    ((ccRow_deriv ha hd (b:=1/2) (by norm_num)).const_mul d)
  convert h using 1
  · rfl
  unfold identificationInfo
  rw [show (1+(1-d)*((1-2*p)*(1-2*q)))/2 = (1-d)*idPlus p q + d/2 by unfold idPlus; ring]
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
  simp only [Real.binEntropy,log_inv,
    show (1:ℝ)/2 = 2⁻¹ by norm_num,
    show 1-((1-d)*idPlus p q+d/2) = (1-d)*(1-idPlus p q)+d/2 by ring]
  unfold idPlus
  ring

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``identification_slope
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "identification_slope depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
