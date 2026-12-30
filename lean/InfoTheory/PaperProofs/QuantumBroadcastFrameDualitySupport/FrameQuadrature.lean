import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Midpoint

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace Midpoint
variable {D U : Type} [Fintype D] [Fintype U]

def mass (z : ℂ) := z.re^2 + z.im^2
def cross (z w : ℂ) := z.re*w.re+z.im*w.im

lemma mass_nonneg (z : ℂ) : 0 ≤ mass z := add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Complete the square after expressing both vectors in an eigenbasis. -/
lemma majorize (z w : ℂ) {a : ℝ} (ha : 0 < a) :
    mass z * (1-a⁻¹) ≤ mass z - 2*cross z w + a*mass w := by
  unfold mass cross
  field_simp
  linarith only [sq_nonneg (z.re - a*w.re),sq_nonneg (z.im - a*w.im)]

def score (l : D → ℝ) (z : D → ℂ) := ∑ i, mass (z i)*log (l i)
def trial (l : D → ℝ) (z w : D → ℂ) (t : ℝ) :=
  1 - 2*(∑ i, cross (z i) (w i)) + ∑ i, den (l i) t*mass (w i)

lemma trial_bound {l : D → ℝ} (hl : ∀ i, l i ∈ Icc (0:ℝ) 1)
    {z : D → ℂ} (hz : ∑ i, mass (z i) = 1) (w : D → ℂ) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) :
    ∑ i, mass (z i)*(1-(den (l i) t)⁻¹) ≤ trial l z w t := by
  have h (i : D) : 0 < den (l i) t := add_pos_of_pos_of_nonneg
    (sub_pos.mpr ht.2) (mul_nonneg ht.1.le (hl i).1)
  have u := Finset.sum_le_sum (s := Finset.univ) fun i _ => majorize (z i) (w i) (h i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,hz,← Finset.mul_sum] at u
  exact u

/-- Matrix logarithm certificate in an orthonormal eigenbasis of the frame
operator. The test vectors may have components in its kernel. -/
theorem quad (g : Grid) {l : D → ℝ} (hl : ∀ i, l i ∈ Icc (0:ℝ) 1)
    {z : D → ℂ} (hz : ∑ i, mass (z i) = 1) (hs : ∀ i, l i = 0 → mass (z i) = 0)
    (w : ℕ → D → ℂ) :
    score l z ≤ ∑ j ∈ Finset.range g.m, g.weight j * trial l z (w j) (g.t j) := by
  have h (i : D) :
      mass (z i) * log (l i) ≤ ∑ j ∈ Finset.range g.m,
        g.weight j * (mass (z i)*(1-(den (l i) (g.t j))⁻¹)) := by
    rcases (hl i).1.eq_or_lt with e|e
    · simp [hs i e.symm]
    have u := mul_le_mul_of_nonneg_left (scalar g ⟨e,(hl i).2⟩) (mass_nonneg (z i))
    rw [Finset.mul_sum] at u
    exact u.trans_eq (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  unfold score
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (trial_bound hl hz _ (g.valid (Finset.mem_range.mp hj)))
    (g.positive (Finset.mem_range.mp hj)).le

end Midpoint

open Lean in
run_cmd do
  for n in #[``Midpoint.quad] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
