import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TieEnvironment

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

open Filter



def signs : Small := Matrix.of fun i j => (chi j i:ℂ)
def diagC (z : Four → ℝ) : Small := Matrix.diagonal (fun i => (z i:ℂ))

lemma signs_unit : IsUnit signs := by
  have h : signs * signs = (4:ℂ) • (1:Small) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [signs,chi,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]
  have e : signs * ((4:ℂ)⁻¹ • signs) = 1 := by
    rw [Matrix.mul_smul,h,smul_smul]
    norm_num
  exact ⟨⟨signs,_,e,mul_eq_one_comm.mp e⟩,rfl⟩

lemma diagC_pd {z : Four → ℝ} (hz : ∀ i, 0 < z i) : (diagC z).PosDef :=
  Matrix.PosDef.diagonal fun i => Complex.zero_lt_real.mpr (hz i)

lemma env_factor (h z : Four → ℝ) :
    envMat h z = (2:ℂ)⁻¹ • ((diagC h * signs) * diagC z * (diagC h * signs)ᴴ) := by
  ext i j
  simp [envMat,entry,diagC,signs,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.mul_apply,
    Matrix.diagonal_apply,Fin.sum_univ_four,Complex.star_def]
  ring

lemma env_pd {h z : Four → ℝ} (hh : ∀ i, 0 < h i) (hz : ∀ i, 0 < z i) :
    (envMat h z).PosDef := by
  rw [env_factor]
  have hu := (diagC_pd hh).isUnit.mul signs_unit
  exact ((diagC_pd hz).mul_mul_conjTranspose_same
    (vecMul_injective_iff_isUnit.mpr hu)).smul (inv_pos.mpr (by norm_num))

open Lean in
run_cmd do
  for n in #[``signs_unit, ``diagC_pd, ``env_factor, ``env_pd] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
end
