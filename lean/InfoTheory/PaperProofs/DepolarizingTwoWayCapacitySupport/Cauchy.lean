import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Arc
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Mode
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Boundary
open Finset

theorem shape_bound (z : ℂ) {m s : ℕ} (ht : 3*m ≤ 2*s) :
    ‖(1+3*z)^(2*m) * (1-z)^s‖ ≤ (1+‖z‖)^(3*m+s) := by
  have hp : 0 < 1+‖z‖ := by positivity
  have hb : ‖1-z‖^2/(1+‖z‖)^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using norm_sub_le (1:ℂ) z) _
  have hc := interpolate (by positivity) (by positivity) hb (arc_complex z) ht
  rw [div_pow,div_pow,div_mul_div_comm,div_le_iff₀ (by positivity),one_mul] at hc
  have he : (‖(1+3*z)^(2*m) * (1-z)^s‖)^2 ≤ ((1+‖z‖)^(3*m+s))^2 := by
    rw [norm_mul,norm_pow,norm_pow,mul_pow]
    simp only [← pow_mul] at hc ⊢
    rw [← pow_add] at hc
    convert hc using 2 <;> ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp he

theorem uniform_bound {n : ℕ} (v : ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z : ℂ, ‖∑ j ∈ range (n+1), (↑(n.choose j) * v j) * z^j‖ ≤ M*(1+‖z‖)^n)
    {k : ℕ} (hk : k ≤ n) :
    ‖v k‖ ≤ M*(n+1:ℝ) := by
  let r := radius n k
  have he := circle (fun j => ↑(n.choose j) * v j) (Nat.lt_succ_of_le hk)
    (radius_nn hk) (M := M*(1+r)^n) (fun z hz => by simpa [hz,r] using h z)
  rw [norm_mul,Complex.norm_natCast] at he
  have ht := he.trans (mul_le_mul_of_nonneg_left (mode_bound hk) hM)
  have hp : 0 < term n r k :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk)) (radius_power hk)
  apply le_of_mul_le_mul_right _ hp
  unfold term r at *
  linarith

theorem cauchy_uniform {m s n : ℕ} (hn : n = 3*m+s) (ht : 9*m ≤ 2*n)
    (v : ℕ → ℂ)
    (hv : ∀ z : ℂ, ∑ j ∈ range (n+1), (↑(n.choose j) * v j) * z^j =
      v 0 * ((1+3*z)^(2*m) * (1-z)^s))
    {k : ℕ} (hk : k ≤ n) : ‖v k‖ ≤ ‖v 0‖*(n+1:ℝ) := by
  refine uniform_bound v (norm_nonneg _) (fun z => ?_) hk
  rw [hv,norm_mul,hn]
  exact mul_le_mul_of_nonneg_left (shape_bound z (by omega : 3*m ≤ 2*s)) (norm_nonneg _)

end Boundary

open Lean in
run_cmd do
  for n in #[``Boundary.shape_bound, ``Boundary.uniform_bound, ``Boundary.cauchy_uniform] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
