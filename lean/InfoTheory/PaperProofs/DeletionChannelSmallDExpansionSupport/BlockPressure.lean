import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.AnalyticRoot

/-! Analytic pressure branch for any normalized block kernel within the energy ball. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

variable {α : Type*} [Fintype α] [Nonempty α]
variable {K : α → α → ℂ}

def blockPressure (m : ℕ) (z : ℂ) (K : α → α → ℂ) :=
  (1-z) * ((Real.log 2:ℂ) + Complex.log (root K) / m) - Real.log 2

theorem root_slit (h : energy K ≤ (1/32:ℝ)^2) : root K ∈ Complex.slitPlane := by
  simpa only [show 1 + (root K - 1) = root K by ring] using Complex.mem_slitPlane_of_norm_lt_one
    (show ‖root K - 1‖ < 1 by linarith [root_close h])

theorem block_analytic {s : Set ℂ} {B : ℂ → α → α → ℂ} (hs : IsOpen s)
    (hk : ∀ z ∈ s, ∀ i j, AnalyticAt ℂ (fun w => B w i j) z)
    (h : ∀ z ∈ s, energy (B z) ≤ (1/32:ℝ)^2) (m : ℕ) :
    AnalyticOnNhd ℂ (fun z => blockPressure m z (B z)) s := by
  intro z hz
  have ha := (analytic_root hs hk h z hz).clog (root_slit (h z hz))
  unfold blockPressure
  exact ((analyticAt_const.sub analyticAt_id).mul
    (analyticAt_const.add ha.div_const)).sub analyticAt_const

theorem block_bound {m : ℕ} (hm : 1 ≤ m) (h : energy K ≤ (1/32:ℝ)^2) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖blockPressure m z K‖ ≤ 4 := by
  have he := Complex.norm_log_one_add_half_le_self
    (show ‖root K - 1‖ ≤ 1/2 by linarith [root_close h])
  rw [show 1 + (root K - 1) = root K by ring] at he
  have hv := norm_sub_le (1:ℂ) z
  rw [norm_one] at hv
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ht : ‖Complex.log (root K) / m‖ ≤ 1/2 := by
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by linarith)]
    linarith [root_close h]
  have hl : ‖(Real.log 2:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have hi := norm_add_le (Real.log 2:ℂ) (Complex.log (root K) / m)
  nlinarith [norm_nonneg (1-z)]

open Lean in
run_cmd do
  for nm in #[``root_slit,``block_analytic,``block_bound] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
