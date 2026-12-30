import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockLabels
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Real

open Matrix Set
open scoped Matrix Kronecker ComplexOrder ComplexConjugate
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
namespace Block
variable {I : Type} [Fintype I] [DecidableEq I]
variable {d : ℕ}

theorem Y_solve {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    K (T a) s (Y a s) = H d := by
  have h1 (i) : ((1-s)*a i+s:ℝ) ≠ 0 := by
    simpa using (interpolate_pos (ha i) zero_lt_one hs).ne'
  have h2 (i) : ((1-s)+s*a i:ℝ) ≠ 0 := by
    simpa using (interpolate_pos zero_lt_one (ha i) hs).ne'
  ext i j
  rcases i with _|(_|i) <;> rcases j with _|(_|j) <;>
    simp [K,T,Y,H,level,diagonal_mul,mul_diagonal]
  · have hn := Complex.ofReal_ne_zero.mpr (h2 j)
    push_cast at hn
    field_simp
    <;> ring
  · have hn := Complex.ofReal_ne_zero.mpr (h1 i)
    push_cast at hn
    field_simp
    <;> ring

theorem residual_identity (a c : Fin d → ℝ) (s : ℝ) :
    K (S c) s (Y a s) = edge d (weight a c s) (weight a c (1-s)) := by
  ext i j
  rcases i with _|(_|i) <;> rcases j with _|(_|j) <;>
    simp [K,S,Y,edge,Matrix.mul_apply,Fintype.sum_option,weight,Finset.mul_sum]
  all_goals
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [div_eq_mul_inv]
    ring

theorem orthogonal (a : Fin d → ℝ) (s u v : ℝ) :
    ((Y a s)ᴴ * edge d u v).trace = 0 := by
  simp [Matrix.trace,Matrix.mul_apply,Y,edge,Fintype.sum_option]

end Block
open Lean in
run_cmd do
  for n in #[``Block.Y_solve, ``Block.residual_identity, ``Block.orthogonal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
