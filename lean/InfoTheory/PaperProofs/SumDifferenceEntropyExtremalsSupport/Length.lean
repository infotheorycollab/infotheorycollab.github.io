import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Eventual
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open Filter

def lengthFor (r : ℝ) (N : ℕ) := ⌊log N / r⌋₊

theorem length_grows {r : ℝ} (hr : 0 < r) :
    Tendsto (lengthFor r) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hr)

theorem length_window {r : ℝ} (hr : 0 < r) {N : ℕ} (hn : 1 ≤ (N:ℝ)) :
    Window r (lengthFor r N) N := by
  have hp : 0 < (N:ℝ) := by linarith
  have h₁ : (lengthFor r N:ℝ)*r ≤ log N :=
    (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (log_nonneg hn) hr.le))
  have h₂ : log N < ((lengthFor r N:ℝ)+1)*r :=
    (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
  constructor
  · exact (le_log_iff_exp_le hp).mp h₁
  rw [← exp_add,← log_le_iff_le_exp hp]
  linarith

theorem Window.log_bounds {r : ℝ} {N n : ℕ} (h : Window r n N) :
    n*r ≤ log N ∧ log N ≤ ((n:ℝ)+1)*r := by
  have hp : 0 < (N:ℝ) := (exp_pos _).trans_le h.1
  refine ⟨(le_log_iff_exp_le hp).mpr h.1,?_⟩
  rw [log_le_iff_le_exp hp,add_mul,one_mul,exp_add]
  exact h.2

open Lean in
run_cmd do
  for n in #[``lengthFor, ``length_grows, ``length_window, ``Window.log_bounds] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
