import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.RateLimit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Real
variable {t : ℕ} {α β : Type} {u v : ℝ}
open Filter
open scoped Topology
variable {P Q : ℕ → ℕ} {R T E : ℝ}

def Decay (D P Q : ℕ → ℕ) (E : ℝ) :=
  ∀ v : ℝ, v < E → ∀ᶠ t : ℕ in atTop,
    4*(D t:ℝ)*2^(v*t) ≤ (Q t:ℝ)*P t

theorem decay_of_error {D : ℕ → ℕ} {δ : ℕ → ℝ}
    (hd : Tendsto (fun t => δ t / t) atTop (𝓝 0))
    (h : ∀ᶠ t in atTop, (D t:ℝ) ≤ 2^(-E*t+δ t)*((P t:ℝ)*Q t)) :
    Decay D P Q E := by
  intro v hv
  obtain ⟨w,hw,hw'⟩ := exists_between hv
  filter_upwards [h,slack 2 hw,hd.eventually (gt_mem_nhds (sub_pos.mpr hw')),
    eventually_gt_atTop 0] with t ht hs he hn
  have h₀ : 0 < (2:ℝ) := by norm_num
  have hd' : δ t < (E-w)*t := (div_lt_iff₀ (by positivity)).mp he
  have ha : 2+(-E*t+δ t)+v*t ≤ 0 := by linarith only [hs,hd']
  have hc := rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) ha
  rw [rpow_add h₀,rpow_add h₀,rpow_zero,show (2:ℝ)^(2:ℝ) = 4 by norm_num] at hc
  calc
    _ ≤ 4*(2^(-E*t+δ t)*((P t:ℝ)*Q t))*2^(v*t) := by gcongr
    _ = (4*(2:ℝ)^(-E*t+δ t)*2^(v*t))*((Q t:ℝ)*P t) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hc

open Lean in
run_cmd do
  for n in #[``Decay, ``decay_of_error] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
