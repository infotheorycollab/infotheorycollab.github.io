import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.SphericalExponent
import Lean.Util.CollectAxioms

/-! Sanity checks for the cited Kabatiansky–Levenshtein input: the optimum
`sphericalCodeMax` is a genuine maximum (no junk value from an unbounded `sSup`),
it is at least two in every positive dimension, and the cited exponent is
positive at every acute angle. -/

noncomputable section

open InfoTheory Real
open scoped InnerProductSpace

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

/-- An antipodal pair is a spherical code for every threshold in `[-1, 1)`, so the
quantity bounded by the cited theorem is at least two in every positive dimension. -/
theorem two_le_sphericalCodeMax {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs₁ : -1 ≤ s) (hs : s < 1) :
    2 ≤ sphericalCodeMax N s := by
  classical
  let e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let p : Fin 2 → EuclideanSpace ℝ (Fin N) := fun i => if i = 0 then e else -e
  apply le_sphericalCodeMax hs p
  · intro i
    fin_cases i <;> simp [p, he]
  · intro i j hij
    have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
    fin_cases i <;> fin_cases j <;> simp_all [p, inner_neg_left, inner_neg_right]

/-- The cited exponent is finite and positive at every acute angle. -/
theorem klSineExponent_pos {θ : ℝ} (hθ : 0 < θ) (hacute : θ < π/2) :
    0 < klSineExponent (Real.sin θ) := by
  rw [kl_sine_eq_cosine hθ hacute]
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hacute⟩
  have hsn : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [pi_pos])
  have hc1 : Real.cos θ < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  exact klExponent_pos ⟨hc, hc1⟩

run_cmd do
  for result in #[``two_le_sphericalCodeMax, ``klSineExponent_pos] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
