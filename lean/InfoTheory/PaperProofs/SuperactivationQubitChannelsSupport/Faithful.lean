import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Reconstruct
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

lemma alice_cancel {K : Op A} (hu : IsUnit K) (ρ : Op (A × B)) :
    alice K (alice K⁻¹ ρ) = ρ := by
  rw [alice_mul,Matrix.mul_nonsing_inv K ((isUnit_iff_isUnit_det K).mp hu)]
  simp [alice,one_kronecker_one]

lemma whiten {ρ : Op (Bit × B)} (h : IsState ρ) (hu : IsUnit (trR ρ)) :
    ∃ K : Op Bit, IsUnit K ∧ trR (alice K ρ) = (2:ℂ)⁻¹ • (1 : Op Bit) := by
  let T := rootState (trR ρ)
  have he : T * Tᴴ = trR ρ := rootState_eq h.left
  have ht : IsUnit T.det := by
    have hx := (isUnit_iff_isUnit_det _).mp hu
    rw [← he,det_mul] at hx
    exact isUnit_of_mul_isUnit_left hx
  refine ⟨halfAmp • T⁻¹,?_,?_⟩
  · have ha : halfAmp ≠ 0 := by
      intro hz
      have hh := halfAmp_sq
      rw [hz,zero_mul] at hh
      norm_num at hh
    rw [isUnit_iff_isUnit_det,det_smul,det_nonsing_inv,Ring.inverse_eq_inv]
    exact ((isUnit_iff_ne_zero.mpr ha).pow _).mul ht.inv
  rw [alice_marginal,← he,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,Complex.star_def,conj_halfAmp,halfAmp_sq,one_div,
    ← Matrix.mul_assoc T⁻¹ T,Matrix.nonsing_inv_mul T ht,Matrix.one_mul,
    ← conjTranspose_mul,Matrix.nonsing_inv_mul T ht,conjTranspose_one]

lemma faithful_choi {ρ : Op (Bit × B)} (h : IsState ρ) (hu : IsUnit (trR ρ)) :
    ∃ (K : Op Bit) (N : Chan Bit B (Bit × B)), IsUnit K ∧ ρ = alice K N.choi := by
  obtain ⟨K,hk,hm⟩ := whiten h hu
  have hh := state_of_marginal (ρ:=alice K ρ) (h.1.mul_mul_conjTranspose_same _) hm
  refine ⟨K⁻¹,reconstruct _ hh hm,?_,?_⟩
  · rw [isUnit_iff_isUnit_det,det_nonsing_inv,Ring.inverse_eq_inv]; exact ((isUnit_iff_isUnit_det K).mp hk).inv
  rw [reconstructed,alice_mul,Matrix.nonsing_inv_mul K ((isUnit_iff_isUnit_det K).mp hk)]
  simp [alice,one_kronecker_one]


open Lean in
run_cmd do
  for n in #[``alice_cancel, ``whiten, ``faithful_choi] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
