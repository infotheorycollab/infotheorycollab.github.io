import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.WindowEnergy
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PotentialNorm
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BlockPressure

/-! The transferred deletion potential gives a bounded holomorphic block pressure on a uniform inverse-length disk. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

open Stretch

def perturbation (L : ℕ) (z : ℂ) := defect (fun x : Word (7*L) => potential L (padded x) z)

def finitePressure (L : ℕ) (z : ℂ) := blockPressure (7*L) z (perturbation L z)

theorem deletion_energy {L : ℕ} (hl : 6 ≤ L) {z : ℂ}
    (hz : ‖z‖ ≤ (1/10000000:ℝ)/L) : energy (perturbation L z) ≤ (1/32:ℝ)^2 := by
  apply kernel_energy
  intro p hp
  have ht := potential_norm hl hp (hz.trans (div_le_div_of_nonneg_right
    (by norm_num : (1/10000000:ℝ) ≤ 1/1000) (Nat.cast_nonneg _)))
  refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (7*L))).trans ?_
  have hu := (le_div_iff₀ (show (0:ℝ) < L by positivity)).mp hz
  push_cast
  linarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ p)]

theorem analytic_perturbation (L : ℕ) {z : ℂ} (hz : z ≠ 1) (x y : Word (7*L)) :
    AnalyticAt ℂ (fun w => perturbation L w x y) z := by
  unfold perturbation defect sweep
  exact (Finset.analyticAt_fun_sum univ (fun i _ =>
    analytic_potential L (padded (window (Fin.append x y) i)) hz)).cexp'.sub analyticAt_const

theorem finite_holomorphic {L : ℕ} (hl : 6 ≤ L) :
    AnalyticOnNhd ℂ (finitePressure L) {z | ‖z‖ ≤ (1/20000000:ℝ)/L} ∧
    ∀ z : ℂ, ‖z‖ ≤ (1/20000000:ℝ)/L → ‖finitePressure L z‖ ≤ 4 := by
  have hp : (6:ℝ) ≤ L := by exact_mod_cast hl
  let s : Set ℂ := {z | ‖z‖ < (1/10000000:ℝ)/L}
  have hs : IsOpen s := isOpen_lt continuous_norm continuous_const
  have hin {z : ℂ} (hz : ‖z‖ ≤ (1/20000000:ℝ)/L) : z ∈ s :=
    lt_of_le_of_lt hz (div_lt_div_of_pos_right (by norm_num : (1/20000000:ℝ) < 1/10000000) (by positivity : (0:ℝ) < L))
  have ht (z : ℂ) (hz : z ∈ s) : ‖z‖ < 1 := by
    have hz' : ‖z‖ < (1/10000000:ℝ)/L := hz
    exact hz'.trans (by rw [div_lt_iff₀ (by positivity)]; linarith)
  have he (z : ℂ) (hz : z ∈ s) := deletion_energy hl (le_of_lt hz)
  have ha := block_analytic hs (fun z hz => analytic_perturbation L (show z ≠ 1 from
    fun H => by have := ht z hz; rw [H,norm_one] at this; exact this.false)) he (7*L)
  exact ⟨fun z hz => ha z (hin hz),fun z hz => block_bound (by omega) (he z (hin hz))
    (ht z (hin hz)).le⟩

open Lean in
run_cmd do
  for nm in #[``deletion_energy,``analytic_perturbation,``finite_holomorphic] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
