import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Singular
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {A B C D X Y E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype X] [Fintype Y] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq X] [DecidableEq Y] [DecidableEq E] [DecidableEq F]

lemma product_extension {ρ τ : Op Bit} (h : IsState ρ) (k : IsState τ) :
    Filter.K (ρ ⊗ₖ τ) := by
  refine ⟨h.kron k,(ρ ⊗ₖ τ) ⊗ₖ τ,((h.kron k).kron k).1,?_,?_⟩
  · ext ⟨i,b⟩ ⟨j,c⟩
    simp only [trR,Matrix.of_apply,kronecker_apply,← Finset.mul_sum]
    change _ * τ.trace = _
    rw [k.2,mul_one]
  ext ⟨i,b⟩ ⟨j,c⟩
  simp only [trR,Matrix.of_apply,Filter.exchange,Matrix.submatrix_apply,Filter.flip,
    kronecker_apply,← Finset.sum_mul,← Finset.mul_sum]
  change ρ i j * τ.trace * τ b c = _
  rw [k.2,mul_one]

lemma singular_lift {ρ : Op (Bit × Bit)} (h : IsState ρ) (hu : ¬ IsUnit (trR ρ)) :
    ∃ (K : Op Bit) (N : Chan Bit Bit (Bit × Bit)), Filter.K N.choi ∧ ρ = alice K N.choi := by
  let J := mixed 2 ⊗ₖ trL ρ
  have hj : Filter.K J := product_extension (mixed_state 2) h.right
  have hm : trR J = (2:ℂ)⁻¹ • (1 : Op Bit) := by
    ext i j
    simp only [J,trR,Matrix.of_apply,kronecker_apply,← Finset.mul_sum]
    change mixed 2 i j * (trL ρ).trace = _
    rw [h.right.2,mul_one]
    norm_num [mixed]
  refine ⟨(Real.sqrt 2:ℂ) • trR ρ,reconstruct J hj.1 hm,?_,?_⟩
  · rw [reconstructed]; exact hj
  rw [reconstructed,alice_smul,Real.mul_self_sqrt (by norm_num)]
  have he : alice (trR ρ) J = ((2:ℂ)⁻¹ • trR ρ) ⊗ₖ trL ρ := by
    simp only [alice,J,conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_one,
      Matrix.one_mul,Matrix.mul_one,h.left.1.isHermitian.eq,mixed,Matrix.mul_smul,Matrix.smul_mul,
      singular_projection h.left hu]
    norm_num
  rw [he,smul_kronecker,smul_smul,Complex.ofReal_ofNat,mul_inv_cancel₀ (by norm_num),one_smul]
  exact singular_product h hu

lemma local_channel {ρ : Op (Bit × Bit)} (h : IsState ρ) (d : Filter.ChoiAD) :
    ∃ (K : Op Bit) (N : Chan Bit Bit (Bit × Bit)),
      (IsUnit K ∨ N.AD) ∧ ρ = alice K N.choi := by
  by_cases hu : IsUnit (trR ρ)
  · obtain ⟨K,N,hk,he⟩ := faithful_choi h hu
    exact ⟨K,N,Or.inl hk,he⟩
  obtain ⟨K,N,hk,he⟩ := singular_lift h hu
  exact ⟨K,N,Or.inr ((d N).mpr hk),he⟩


open Lean in
run_cmd do
  for n in #[``product_extension, ``singular_lift, ``local_channel] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
