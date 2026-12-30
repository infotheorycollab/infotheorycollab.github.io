import InfoTheory.PaperProofs.Dimension10MubRigiditySupport.Analysis

noncomputable section
namespace InfoTheory.PaperProofs.Dimension10MubRigidity
open scoped ComplexConjugate

def rowProduct (x y : Weights) : Weights := fun j => x j * conj (y j)
def turn (x : Weights) (a : Row) : Weights := fun j => x j * cis (a j)
def overlap (x y : Weights) := ∑ j, rowProduct x y j

theorem rotated_overlap (x y : Weights) (a b : Row) :
    overlap (turn x a) (turn y b) = overlap x y + changeSum (rowProduct x y) a b := by
  unfold overlap changeSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : conj (cis (b j)) = cis (-b j) := by
    simp [cis, ← Complex.exp_conj]
  unfold rowProduct turn
  rw [map_mul, h, sub_eq_add_neg (a j) (b j), cis_add]
  ring

def unitEquation (w : Weights) (a b : Row) := -Complex.I * changeSum w a b

theorem unit_zero (x y : Weights) (a b : Row) (h : overlap x y = 0) :
    overlap (turn x a) (turn y b) = 0 ↔ unitEquation (rowProduct x y) a b = 0 := by
  rw [rotated_overlap, h, zero_add]
  simp [unitEquation]

theorem cross_zero (x y : Weights) (a b : Row) :
    ‖overlap (turn x a) (turn y b)‖^2 = 10 ↔
    cross (overlap x y) (rowProduct x y) a b = 0 := by
  rw [rotated_overlap, cross]
  constructor <;> intro h <;> linarith

theorem unit_error (w : Weights) (hw : ∀ j, ‖w j‖ = 1) (a b : Row) :
    ‖unitEquation w a b - linearSum w a b‖ ≤ energy a + energy b := by
  have h : unitEquation w a b - linearSum w a b =
      -Complex.I * (changeSum w a b - linearSum w a b * Complex.I) := by
    unfold unitEquation
    linear_combination -(linearSum w a b) * Complex.I_sq
  rw [h, norm_mul, norm_neg, Complex.norm_I, one_mul]
  exact pair_error w hw a b

def Gaussian (z : ℂ) : Prop := (∃ m : ℤ, z.re = m) ∧ (∃ n : ℤ, z.im = n)

theorem integral_cross_coeff (z w : ℂ) (hz : Gaussian z) (hw : Gaussian w) :
    ∃ m : ℤ, (conj z * w).im = m := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hz
  obtain ⟨⟨c, hc⟩, d, hd⟩ := hw
  refine ⟨a*d - b*c, ?_⟩
  simp [Complex.mul_im, ha, hb, hc, hd]
  ring

run_cmd do
  for result in #[``rotated_overlap, ``unit_zero, ``cross_zero, ``unit_error, ``integral_cross_coeff] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.Dimension10MubRigidity
