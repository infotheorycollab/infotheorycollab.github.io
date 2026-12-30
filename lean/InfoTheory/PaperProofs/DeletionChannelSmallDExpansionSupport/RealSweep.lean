import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SweepPath
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RealRoot
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BlockPressure
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RealPressure

/-! The holomorphic branch agrees on the real axis with the pressure of the original weighted shift. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

open Context Matrix

theorem root_power {v : Word n → ℝ}
    (h : energy (defect (fun x => (v x:ℂ))) ≤ (1/32:ℝ)^2)
    {t : ℝ} {r : Word n → ℝ} (hr : ∀ i, 0 < r i)
    (he : transition shift (base v) *ᵥ r = t • r) :
    root (defect (fun x => (v x:ℂ))) = ((t^n:ℝ):ℂ) := by
  let A := fun x y : Word n => exp (pathSum v (List.ofFn y) x)
  refine real_root h (A := A) (fun _ _ => exp_pos _) ?_ hr ?_
  · intro i j
    rw [defect,sweep_path,← Complex.ofReal_exp]
    unfold A
    ring
  intro i
  have hh := eigen_sweep v he i n
  simp only [end_register] at hh
  unfold A
  rw [hh,show Fintype.card (Word n) = 2^n by simp [Word],Nat.cast_pow,Nat.cast_ofNat,
    mul_assoc,mul_div_cancel_left₀ _ (by positivity)]

theorem pressure_match {v : Word n → ℝ} {d t : ℝ} {r : Word n → ℝ} (hn : 0 < n)
    (h : energy (defect (fun x => (v x:ℂ))) ≤ (1/32:ℝ)^2)
    (ht : 0 < t) (hr : ∀ i, 0 < r i)
    (he : transition shift (base v) *ᵥ r = t • r) :
    blockPressure n d (defect (fun x => (v x:ℂ))) = (pressure t d:ℂ) := by
  rw [blockPressure,root_power h hr he,← Complex.ofReal_log (pow_nonneg ht.le n),
    Real.log_pow,Complex.ofReal_mul,Complex.ofReal_natCast,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne'),pressure]
  push_cast
  rfl

open Lean in
run_cmd do
  for nm in #[``root_power,``pressure_match] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
