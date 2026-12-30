import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockKernel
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

def solve (x : I → ℝ) (D : Op I) (s : ℝ) : Op I :=
  Matrix.of fun i j => D i j / (((1-s)*x i+s*x j:ℝ):ℂ)

theorem solve_diag {x : I → ℝ} (hx : ∀ i, 0 < x i) (D : Op I)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    K (diagonal fun i => (x i:ℂ)) s (solve x D s) = D := by
  ext i j
  simp only [K,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,diagonal_mul,mul_diagonal,
    solve,of_apply]
  have h : (((1-s)*x i+s*x j:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (interpolate_pos (hx i) (hx j) hs).ne'
  push_cast at *
  field_simp

theorem solve_conj {U W D Y : Op I} (hl : Uᴴ*U = 1) (hr : U*Uᴴ = 1)
    {s : ℝ} (hy : K W s Y = Uᴴ*D*U) : K (U*W*Uᴴ) s (U*Y*Uᴴ) = D := by
  calc
    _ = U * K W s Y * Uᴴ := by
      simp only [K,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,hl,Matrix.one_mul]
    _ = D := by rw [hy,← Matrix.mul_assoc,← Matrix.mul_assoc,hr,Matrix.one_mul,
      Matrix.mul_assoc,hr,Matrix.mul_one]

theorem exists_solution {W : Op I} (hw : IsStrictlyPos W)
    (D : Op I) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ Y, K W s Y = D := by
  have hh := hw.isHermitian
  let U : Op I := hh.eigenvectorUnitary
  let Z := solve hh.eigenvalues (Uᴴ*D*U) s
  refine ⟨U*Z*Uᴴ,?_⟩
  conv_lhs => arg 1; rw [spectral_decomp_mat hh]
  exact solve_conj (eigenvectorUnitary_mul_left hh) (eigenvectorUnitary_mul_right hh)
    (solve_diag hw.eigenvalues_pos _ hs)

theorem invertible {W : Op I} (hw : IsStrictlyPos W)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : IsUnit (super W s) := by
  apply mulVec_surjective_iff_isUnit.mp
  intro v
  obtain ⟨D,rfl⟩ := (vec_bijective (m:=I) (n:=I) (R:=ℂ)).surjective v
  obtain ⟨Y,h⟩ := exists_solution hw D hs
  exact ⟨Y.vec,by rw [to_vec,h]⟩

end Block
open Lean in
run_cmd do
  for n in #[``Block.solve_diag, ``Block.solve_conj, ``Block.exists_solution, ``Block.invertible] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
