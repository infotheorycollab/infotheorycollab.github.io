import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.EntropyPower
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.UniformSignal
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory Real Filter
open scoped ENNReal Topology

namespace Reverse
open scoped RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

variable [MeasurableSpace E] [BorelSpace E] {P Q : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
open Weak Ent

def commonGap (X Y W : Measure E) (t : ℝ) :=
  (power (signal W X t).snd * power (signal W Y t).snd - power X * power Y) / t^2 -
    power W * power (signal W (X ∗ Y) t).snd

theorem power_noise (hq : finiteLaw Q) (hp : Integrable (fun x => ‖x‖^2) P) (t : ℝ) :
    power (signal P Q t).snd = power Q *
      exp (2/(finrank ℝ E : ℝ) * (pairInfo (signal P Q t)).toReal) := by
  unfold power
  rw [(noise_identity hq.1 hq.2 hp t).2.2.1,mul_add,exp_add,← mul_assoc]

theorem scaled_real (P Q : Measure E) {t : ℝ} (ht : 0 < t) :
    (scaled P Q t).toReal = 2 * (pairInfo (signal P Q t)).toReal / t^2 := by
  rw [scaled,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  ring

theorem common_lower {W : Measure E} [IsProbabilityMeasure W] (hq : finiteLaw Q)
    (hp : finiteLaw P) (hw : Integrable (fun x => ‖x‖^2) W) {t : ℝ} (ht : 0 < t) :
    power Q * power P *
      (((scaled W Q t).toReal + (scaled W P t).toReal) / finrank ℝ E) -
      power W * power (signal W (Q ∗ P) t).snd ≤ commonGap Q P W t := by
  let d := (finrank ℝ E : ℝ)
  let u := (pairInfo (signal W Q t)).toReal
  let v := (pairInfo (signal W P t)).toReal
  unfold commonGap
  rw [power_noise hq hw,power_noise hp hw,scaled_real W Q ht,scaled_real W P ht]
  apply sub_le_sub_right
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  have h := Real.add_one_le_exp (2/d*(u+v))
  have he : exp (2/d*(u+v)) = exp (2/d*u) * exp (2/d*v) := by rw [mul_add,Real.exp_add]
  rw [he] at h
  have hh := mul_le_mul_of_nonneg_left h (mul_nonneg (power_pos Q).le (power_pos P).le)
  have hd : 0 < d := by unfold d; exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  change ((power Q * power P) * ((2*u/t^2 + 2*v/t^2)/d))*t^2 ≤
    (power Q * exp (2/d*u))*(power P * exp (2/d*v))-power Q*power P
  have hs : ((power Q * power P) * ((2*u/t^2 + 2*v/t^2)/d))*t^2 =
      power Q * power P * (2/d*(u+v)) := by field_simp
  rw [hs]
  linarith only [hh]

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.power_noise, ``Reverse.scaled_real, ``Reverse.common_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
