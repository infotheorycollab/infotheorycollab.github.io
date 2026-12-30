import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! One-distinguished-coordinate divergence and its rescaled extension.
All logarithms in the SBM paper are natural. -/
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
noncomputable section

def F (q : ℕ) (x : ℝ) :=
  ((1 + (q - 1 : ℝ)*x) * Real.log (1 + (q - 1 : ℝ)*x) +
    (q - 1 : ℝ)*(1-x)*Real.log (1-x)) / q

def H (q : ℕ) (x : ℝ) := if x = 0 then (q - 1 : ℝ)/2 else F q x / x^2

def R (q : ℕ) (c t x : ℝ) :=
  t^2 * (H q (t*x) + c*(q-1)/2) / (H q x + c*(q-1)/2)

def alphaKL (q : ℕ) := (q * Real.log q - q + 1) / (q - 1 : ℝ)^2

def cSym (q : ℕ) := 2 * alphaKL q / (q - 1)

@[simp] theorem F_zero (q : ℕ) : F q 0 = 0 := by simp [F]

@[simp] theorem H_zero (q : ℕ) : H q 0 = (q - 1 : ℝ)/2 := by simp [H]

theorem F_eq (q : ℕ) (x : ℝ) : F q x = H q x * x^2 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [H,if_neg hx,div_mul_cancel₀ _ (pow_ne_zero _ hx)]

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
