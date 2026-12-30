import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BinningCounts

/-! Combining the four finite Gaussian binning budgets. -/

open Filter Real
open scoped Topology

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- The actual integer number of competitors is below the exponential
union bound used in the receiver proof. -/
theorem binning_false_alarm {R J : ℝ} (hR : 0 ≤ R) (hJ : 0 ≤ J) (τ : ℝ) (n : ℕ) :
    (⌊exp (n*R)⌋₊ : ℝ) * (⌊exp (n*J)⌋₊ : ℝ) * exp (-(n*τ)) ≤
      exp (-(n:ℝ)*(τ-R-J)) := by
  have hm := (gaussian_binning_count hR n).2.1
  have hl := (gaussian_binning_count hJ n).2.1
  calc
    _ ≤ exp (n*R) * exp (n*J) * exp (-(n*τ)) := by gcongr
    _ = _ := by rw [← exp_add, ← exp_add]; congr 1; ring

theorem binning_exp_decay {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ => exp (-(n:ℝ)*β)) atTop (𝓝 0) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hβ
  convert tendsto_exp_neg_atTop_nhds_zero.comp h using 1
  funext n
  simp only [Function.comp_apply]
  congr 1
  ring

open Lean in
run_cmd do
  for decl in #[``binning_false_alarm, ``binning_exp_decay] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
