import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Windows
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Cylinders

/-! After observing M symbols every starting state has the same context.
The output cylinders then factor by the forecast for that context. -/
noncomputable section
open Finset Matrix
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
open Context Reset
variable {M : ℕ}

theorem forget_start (w : List Bool) (hw : M ≤ w.length) (i : Word M) :
    w.foldl shift i = lastState M w := by
  let a := w.take (w.length-M)
  let b := w.drop (w.length-M)
  have he : w = a ++ b := (List.take_append_drop _ _).symm
  have hb : b.length = M := by simp only [b,List.length_drop]; omega
  have hh (x : Word M) : List.ofFn (b.foldl shift x) = b := by
    rw [shift_word, show b.length = (List.ofFn x).length by simp [hb], List.drop_left]
  rw [lastState, he, List.foldl_append, List.foldl_append]
  exact List.ofFn_injective ((hh _).trans (hh _).symm)

theorem letter_mass (p : Word M → Bool → ℝ) (pi : Word M → ℝ) (w : List Bool) :
    cyl pi (letter shift p) w = ∑ i, pi i * pathWeight shift p w i := by
  change mass (pi ᵥ* (w.map (letter shift p)).prod) = _
  unfold mass
  simp_rw [vecMul_apply_eq_sum, letter_product]
  rw [sum_comm]
  simp [mul_ite]

theorem path_append (p : Word M → Bool → ℝ) (w v : List Bool) (i : Word M) :
    pathWeight shift p (w ++ v) i =
      pathWeight shift p w i * pathWeight shift p v (w.foldl shift i) := by
  induction w generalizing i with
  | nil => simp [pathWeight]
  | cons a w ih => simp [pathWeight,ih,mul_assoc]

theorem markov_factor (p : Word M → Bool → ℝ) (pi : Word M → ℝ)
    (w v : List Bool) (hw : M ≤ w.length) :
    cyl pi (letter shift p) (w ++ v) = cyl pi (letter shift p) w *
      pathWeight shift p v (lastState M w) := by
  rw [letter_mass, letter_mass, sum_mul]
  exact sum_congr rfl fun i _ => by rw [path_append, forget_start w hw, mul_assoc]

open Lean in
run_cmd do
  for nm in #[``forget_start, ``letter_mass, ``path_append, ``markov_factor] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
