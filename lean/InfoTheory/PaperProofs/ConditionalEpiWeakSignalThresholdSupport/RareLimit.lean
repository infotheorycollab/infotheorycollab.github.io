import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.RareCost
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.RareStep
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ScaledSignal
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Rare
variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open Weak

def TailMass (P : Measure ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop, c / ((j:ℝ)^2 * radius j ^ 2) ≤ P.real (Ici (radius j/2))

theorem gain {α c d : ℝ} (ha : 2 < α) (hc : 0 < c) (hd : 0 < d) (B K : ℝ) :
    ∀ᶠ j in atTop, 0 ≤ d * log (radius j) - B ∧
      step α j ^ 2 / 2 * K ≤ c / ((j:ℝ)^2 * radius j ^ 2) * (d * log (radius j) - B) := by
  have ht := (scale_decay ha).const_mul (32*K)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < c*d/2 by positivity)),
    log_grows.eventually (eventually_ge_atTop (2*B/d)),eventually_gt_atTop 0] with j hj hu hj'
  have hl : 0 < log (radius j) := by rw [radius,log_exp];positivity
  have hr : 0 < radius j := exp_pos _
  rw [div_le_iff₀ hd] at hu
  have hp := mul_pos hd hl
  refine ⟨by nlinarith,?_⟩
  rw [← mul_div_assoc,div_lt_iff₀ hl] at hj
  rw [step]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hu hc.le]

theorem divergence {α : ℝ} (ha : 2 < α) (hp : TailMass P)
    (hi : Integrable (fun w : ℝ => |w|) P) (hq : 0 < Q.real (Ici 0))
    (hf : Integrable (fun x => exp (|x|^α/2)) Q) :
    limsup (scaled P Q) (𝓝[>] 0) = ∞ := by
  obtain ⟨c,hc,hp⟩ := hp
  let L := limsup (scaled P Q) (𝓝[>] 0)
  by_contra hne
  let K := L.toReal+1
  have hu : ∀ᶠ j in atTop, ENNReal.ofReal K ≤ scaled P Q (step α j) := by
    filter_upwards [hp,gain ha hc hq
      ((∫ x, exp (|x|^α/2) ∂Q) + 8 * ∫ x, |x| ∂P) K] with j hj hg
    have ht : 0 < cutoff α j := by unfold cutoff; positivity
    have hl : 1 ≤ radius j := Real.one_le_exp_iff.mpr (by positivity)
    have hb : ∀ x : ℝ, cutoff α j ≤ x → radius j ≤ exp (|x|^α/2) := by
      intro x hx
      rw [← log_le_iff_le_exp (by unfold radius;positivity),← cutoff_power ha]
      exact div_le_div_of_nonneg_right (rpow_le_rpow ht.le
        (hx.trans (le_abs_self _)) (by linarith)) (by norm_num)
    apply scale_up Q (step_pos α j)
    exact (ENNReal.ofReal_le_ofReal (hg.2.trans (mul_le_mul_of_nonneg_right hj hg.1))).trans
      (tail_test hi hf (fun _ => (exp_pos _).le) ht (step_pos α j) (step_eq α j) hl hb)
  have he : ENNReal.ofReal K ≤ L :=
    (le_liminf_of_le (by isBoundedDefault) hu).trans (le_trans liminf_le_limsup
      ((step_limit ha).limsup_comp_le_limsup (u := scaled P Q)))
  have hh := ENNReal.toReal_mono hne he
  rw [ENNReal.toReal_ofReal (by unfold K;positivity)] at hh
  exact (lt_add_of_pos_right L.toReal zero_lt_one).not_ge hh

end Rare

open Lean in
run_cmd do
  for n in #[``Rare.gain, ``Rare.divergence] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
