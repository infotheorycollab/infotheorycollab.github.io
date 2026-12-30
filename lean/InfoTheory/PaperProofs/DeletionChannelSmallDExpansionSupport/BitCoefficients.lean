import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RealCoefficients

/-! Normalize the limiting coefficients in bits, and absorb the fixed prefactor into a geometric bound for strictly positive orders. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey

variable {n : ℕ}

open Filter
open scoped Topology
variable {P : ℕ → ℂ → ℂ} {Y : ℝ → ℝ} {N : ℕ} {b c B : ℝ}

def bitCoeff (P : ℕ → ℂ → ℂ) (N j : ℕ) := (scaleCoeff P N j).re / log 2

theorem ScaleModel.coeff_real (h : ScaleModel P (fun x => Y x) N b c B) (j : ℕ) :
    ((scaleCoeff P N j).re:ℂ) = scaleCoeff P N j := by
  apply Complex.ext
  · rfl
  · exact (h.imaginary_zero j).symm

theorem ScaleModel.bit_limit (h : ScaleModel P (fun x => Y x) N b c B) (j : ℕ) :
    Tendsto (fun k => coefficient (P k) j / (log 2:ℝ)) atTop (𝓝 (bitCoeff P N j:ℂ)) := by
  rw [bitCoeff,Complex.ofReal_div,h.coeff_real]
  exact (h.coeff_limit j).div_const _

theorem ScaleModel.bit_bound (h : ScaleModel P (fun x => Y x) N b c B) :
    ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, 1 ≤ j → |bitCoeff P N j| ≤ K^j * j.factorial := by
  let D := B * exp (c/2) * (1 - exp (-c/2))⁻¹
  let A := max (1:ℝ) (D / log 2)
  let H := 1 / (radius b N * c)
  have hl : 0 < log 2 := log_pos (by norm_num)
  have ha : 1 ≤ A := le_max_left _ _
  have hc := h.decay
  have hb := h.to_pieces.pos
  have hp : 0 < H := by unfold H; positivity
  refine ⟨A*H,by positivity,?_⟩
  intro j hj
  have ht : D/log 2 ≤ A^j := by
    exact (show D/log 2 ≤ A from le_max_right _ _).trans (by simpa using pow_le_pow_right₀ ha hj)
  have hn : |(scaleCoeff P N j).re| ≤ D * H^j * j.factorial :=
    (Complex.abs_re_le_norm _).trans (h.to_pieces.coeff_bound j)
  rw [bitCoeff,abs_div,abs_of_pos hl,mul_pow]
  refine (div_le_div_of_nonneg_right hn hl.le).trans ?_
  rw [mul_div_right_comm,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity))
    (by positivity)

open Lean in
run_cmd do
  for nm in #[``ScaleModel.coeff_real,``ScaleModel.bit_limit,``ScaleModel.bit_bound] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey
end
