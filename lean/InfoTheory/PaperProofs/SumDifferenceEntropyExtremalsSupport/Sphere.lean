import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals

open scoped Classical
variable {ι : Type} [Fintype ι]

def energy (x : ι → ℤ) := ∑ i, (x i)^2
def dot (x y : ι → ℤ) := ∑ i, x i * y i

theorem radial {x y : ι → ℤ} (h : energy x = energy y) :
    2*dot x (y-x) + energy (y-x) = 0 := by
  have he : 2*dot x (y-x) + energy (y-x) = energy y - energy x := by
    unfold dot energy
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    ring
  rw [he,h,sub_self]

theorem energy_pos {u : ι → ℤ} {j : ι} (h : u j ≠ 0) : 0 < energy u :=
  Finset.sum_pos' (fun i _ => sq_nonneg (u i)) ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero h⟩

theorem scale_dot {u v : ι → ℤ} {a b : ℤ} (h : ∀ i, b * v i = a * u i) (x : ι → ℤ) :
    b * dot x v = a * dot x u := by
  unfold dot
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm,h,mul_left_comm]

theorem scale_energy {u v : ι → ℤ} {a b : ℤ} (h : ∀ i, b * v i = a * u i) :
    b^2 * energy v = a^2 * energy u := by
  unfold energy
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_pow,← mul_pow,h]

theorem sphere_line {x u v : ι → ℤ}
    (hu : 2*dot x u + energy u = 0) (hv : 2*dot x v + energy v = 0)
    (he : 0 < energy u) {a b : ℤ} (hb : b ≠ 0)
    (h : ∀ i, b*v i = a*u i) : v = 0 ∨ v = u := by
  have hh : a*(a-b)*energy u = 0 := by
    linear_combination b^2 * hv - a*b * hu - 2*b * scale_dot h x - scale_energy h
  rcases mul_eq_zero.mp (mul_eq_zero.mp hh |>.resolve_right he.ne') with ha|ha
  · left
    funext i
    exact (mul_eq_zero.mp (by simpa [ha] using h i : b*v i = 0)).resolve_left hb
  right
  funext i
  exact mul_left_cancel₀ hb (by rw [sub_eq_zero.mp ha] at h; exact h i)

open Lean in
run_cmd do
  for n in #[``energy, ``dot, ``radial, ``energy_pos, ``scale_dot, ``scale_energy, ``sphere_line] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
