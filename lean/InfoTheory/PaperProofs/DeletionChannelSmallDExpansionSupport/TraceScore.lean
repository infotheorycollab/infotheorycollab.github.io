import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TraceMean

/-! Superadditivity before taking expectation with respect to the input. -/
noncomputable section
open Real
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

def ambiguity (d : ℝ) (x : List Bool) := traces d x (fun y => log (subseqCount x y : ℝ))

variable {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1)

include hd hu

theorem ambiguity_le (x : List Bool) : ambiguity d x ≤ x.length * log 2 := by
  unfold ambiguity
  refine le_trans ?_ (traces_const (d := d) x (x.length * log 2)).le
  apply traces_mono hd hu
  intro y hy
  rw [← log_pow]
  apply log_le_log (by positivity)
  exact_mod_cast count_upper x y

theorem ambiguity_join (x z : List Bool) : ambiguity d x + ambiguity d z ≤ ambiguity d (x ++ z) := by
  unfold ambiguity
  rw [traces_join]
  let G := fun y => log (subseqCount x y : ℝ)
  let J := fun w => log (subseqCount z w : ℝ)
  have hh (y w : List Bool) (hy : 0 < subseqCount x y) (hw : 0 < subseqCount z w) :
      G y + J w ≤ log (subseqCount (x ++ z) (y ++ w) : ℝ) := by
    unfold G J
    rw [← log_mul (by positivity) (by positivity)]
    apply log_le_log (by positivity)
    exact_mod_cast count_join x y z w
  have he : traces d x (fun y => traces d z (fun w => G y + J w)) =
      traces d x G + traces d z J := by
    simp only [traces_add,traces_const]
  refine he.ge.trans (traces_mono hd hu x ?_)
  intro y hy
  exact traces_mono hd hu z (fun w hw => hh y w hy hw)

open Lean in
run_cmd do
  for nm in #[``ambiguity_le,``ambiguity_join] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
