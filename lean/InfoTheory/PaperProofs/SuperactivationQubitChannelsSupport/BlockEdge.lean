import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockLabels
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockSolve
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

theorem edge_left (a : Fin d → ℝ) (u v : ℝ) :
    T a * edge d u v = edge d u v := by
  ext i j
  rcases i with _|(_|i) <;> rcases j with _|(_|j) <;>
    simp [T,edge,diagonal_mul,level]

theorem edge_right (a : Fin d → ℝ) (u v : ℝ) :
    edge d u v * T a = edge d u v := by
  ext i j
  rcases i with _|(_|i) <;> rcases j with _|(_|j) <;>
    simp [T,edge,mul_diagonal,level]

theorem edge_norm (d : ℕ) (u v : ℝ) :
    ((edge d u v)ᴴ * edge d u v).trace = ((u^2+v^2 : ℝ):ℂ) := by
  simp [Matrix.trace,Matrix.mul_apply,edge,Fintype.sum_option]
  <;> ring

theorem edge_solve (a : Fin d → ℝ) (u v : ℝ) (W Z : Op I) (s : ℝ) :
    K (T a ⊗ₖ W) s (edge d u v ⊗ₖ Z) = edge d u v ⊗ₖ K W s Z := by
  rw [K,← mul_kronecker_mul,← mul_kronecker_mul,edge_left,edge_right,K,
    kronecker_add,kronecker_smul,kronecker_smul]

theorem edge_value {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (u v : ℝ)
    {W : Op I} (hw : IsStrictlyPos W) (D : Op I) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    fisher (T a ⊗ₖ W) (edge d u v ⊗ₖ D) s = (u^2+v^2) * fisher W D s := by
  obtain ⟨Z,hz⟩ := exists_solution hw D hs
  have hp := (T_pos ha).kronecker (hw.isHermitian.posDef_iff_eigenvalues_pos.mpr hw.eigenvalues_pos)
  have hf : IsStrictlyPos (T a ⊗ₖ W) := ⟨hp.posSemidef,hp.eigenvalues_pos⟩
  have he := edge_solve a u v W Z s
  rw [hz] at he
  rw [at_solution (invertible hf hs) he,at_solution (invertible hw hs) hz,
    conjTranspose_kronecker,← mul_kronecker_mul,trace_kronecker,edge_norm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

end Block
open Lean in
run_cmd do
  for n in #[``Block.edge_left, ``Block.edge_right, ``Block.edge_norm, ``Block.edge_solve, ``Block.edge_value] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
