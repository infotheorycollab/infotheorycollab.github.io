import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Faithful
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

lemma sandwich_two (U Y : Op Bit) (h : U.det = 0) : U * Y * U = (U * Y).trace • U := by
  have he : U * Y * U = (U * Y).trace • U - U.det • Y.adjugate := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_two,Matrix.det_fin_two,
        Matrix.adjugate_fin_two] <;> ring
  simpa [h] using he

lemma singular_projection {U : Op Bit} (h : IsState U) (hu : ¬ IsUnit U) : U * U = U := by
  have hd : U.det = 0 := by simpa [isUnit_iff_isUnit_det,isUnit_iff_ne_zero] using hu
  simpa [h.2] using sandwich_two U 1 hd

lemma alice_support {ρ : Op (Bit × Bit)} (h : IsState ρ) (hu : ¬ IsUnit (trR ρ)) :
    (trR ρ ⊗ₖ (1 : Op Bit)) * ρ = ρ := by
  let K := (1: Op Bit) - trR ρ
  let T := K ⊗ₖ (1 : Op Bit)
  have ht : alice K ρ = 0 := by
    apply (h.1.mul_mul_conjTranspose_same T).trace_eq_zero_iff.mp
    change (alice K ρ).trace = 0
    rw [← trace_trR,alice_marginal,
      show K * trR ρ = 0 by unfold K; rw [Matrix.sub_mul,Matrix.one_mul,
        singular_projection h.left hu,sub_self],Matrix.zero_mul,Matrix.trace_zero]
  have he : T * rootState ρ * (T * rootState ρ)ᴴ = 0 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (rootState ρ),rootState_eq h,← Matrix.mul_assoc]
    exact ht
  have hz : T * ρ = 0 := by
    rw [← rootState_eq h,← Matrix.mul_assoc,self_mul_conjTranspose_eq_zero.mp he,Matrix.zero_mul]
  unfold T K at hz
  rw [show ((1:Op Bit) - trR ρ) ⊗ₖ (1 : Op Bit) = (1:Op (Bit × Bit)) -
    trR ρ ⊗ₖ (1 : Op Bit) by
      rw [← one_kronecker_one]
      ext ⟨a,b⟩ ⟨x,y⟩; simp only [Matrix.sub_apply,kronecker_apply,sub_mul],Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at hz
  exact hz.symm

lemma singular_product {ρ : Op (Bit × Bit)} (h : IsState ρ) (hu : ¬ IsUnit (trR ρ)) :
    ρ = trR ρ ⊗ₖ trL ρ := by
  let A := trR ρ
  have hd : A.det = 0 := by simpa [isUnit_iff_isUnit_det,isUnit_iff_ne_zero,A] using hu
  have ha : Aᴴ = A := h.left.1.isHermitian.eq
  have hl : (A ⊗ₖ (1:Op Bit)) * ρ = ρ := alice_support h hu
  have hr : ρ * (A ⊗ₖ (1:Op Bit)) = ρ := by
    simpa only [conjTranspose_mul,conjTranspose_kronecker,ha,conjTranspose_one,h.1.isHermitian.eq]
      using congrArg Matrix.conjTranspose hl
  ext ⟨a,b⟩ ⟨c,d⟩
  let Y := Filter.block ρ b d
  have he : A * Y = Y := by
    ext i j
    simpa [Y,Filter.block,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,mul_ite,
      ite_mul] using congrArg (fun M => M (i,b) (j,d)) hl
  have he' : Y * A = Y := by
    ext i j
    simpa [Y,Filter.block,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,mul_ite,
      ite_mul] using congrArg (fun M => M (i,b) (j,d)) hr
  have ht := sandwich_two A Y hd
  rw [he,he'] at ht
  rw [kronecker_apply,mul_comm]
  exact congrArg (fun M => M a c) ht


open Lean in
run_cmd do
  for n in #[``sandwich_two, ``singular_projection, ``alice_support, ``singular_product] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
