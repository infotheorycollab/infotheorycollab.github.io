import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Rows

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem twice_bound {X s w w' r f f' v ρ R : ℝ}
    (hx : |X| ≤ 2) (hs : |X*s-1| ≤ ρ) (hr : 0 ≤ r)
    (hf : |f'| ≤ 1) (hv : |v| ≤ 2*R) (hd : |f-f'| ≤ 2*|v|)
    (hw : w-w' = 2*s*r) :
    |X*(w*f-w'*f')/2 - r*f| ≤ 2*(|w| * |v|) + (ρ+4*R)*r := by
  have he : X*(w*f-w'*f')/2 - r*f =
      X*w*(f-f')/2 + ((X*s-1)*f'+(f'-f))*r := by
    rw [show w' = w-2*s*r by linarith]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ (2*|w|)*(2*|v|)/2 := by gcongr
      _ = _ := by ring
  · rw [abs_mul,abs_of_nonneg hr]
    apply mul_le_mul_of_nonneg_right _ hr
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_sub_comm f' f]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hf).trans hs) (by linarith)

theorem phase_flip_bound {X s v f f' g ρ R : ℝ}
    (hx : |X| ≤ 2) (hs : |X*s-1| ≤ ρ) (hv : |v| ≤ 2*R) (hg : |g| ≤ 1)
    (hd : |f'-f-2*s*v*g| ≤ 4*v^2) :
    |X*(v*f-v*f')/2 + v^2*g| ≤ (8*R+ρ)*v^2 := by
  have he : X*(v*f-v*f')/2 + v^2*g =
      -(X*v*(f'-f-2*s*v*g))/2 - (X*s-1)*g*v^2 := by ring
  rw [he,add_mul]
  apply (abs_sub _ _).trans
  apply add_le_add
  · rw [abs_div,abs_neg,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ (2*(2*R))*(4*v^2)/2 := by gcongr; linarith [abs_nonneg v]
      _ = _ := by ring
  · rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg v)]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) hg).trans hs)
      (sq_nonneg _)

run_cmd do
  for result in #[``twice_bound, ``phase_flip_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
