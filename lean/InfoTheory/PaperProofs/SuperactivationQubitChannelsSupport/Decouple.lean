import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Endpoints
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {A B E X Y : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype X] [Fintype Y]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq X] [DecidableEq Y]
  (N : Chan X B E) (M : Matrix (X × Y) A ℂ)

lemma refEnv_product (ρ : Op A) (τ : Op X) :
    N.refEnv (ρ ⊗ₖ τ) = ρ ⊗ₖ N.env τ := by
  simp only [Chan.refEnv,extend,Chan.env]
  ext ⟨a,b⟩ ⟨i,j⟩
  simp only [trL,Matrix.of_apply,kronecker_apply, Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  simp only [mul_left_comm,mul_assoc,mul_comm]

lemma decouple {ρ : Op A} {τ : Op X} (h : IsState ρ) (k : IsState τ)
    (he : jointR M = ρ ⊗ₖ τ) : infoB N M - infoE N M = 0 := by
  rw [← branches_cancel,coh_send,coh_lose,he,refOut_product,refEnv_product,
    conditional_product h (N.out_state k),conditional_product h (N.env_state k)]
  ring

lemma trace_jointR : (jointR M).trace = (M * Mᴴ).trace := by
  rw [← trace_trL,trL_jointR,rhoB,trace_trR]

lemma Pure.joint {M : Matrix (X × Y) A ℂ} (h : Pure M) : IsState (jointR M) := by
  let V : Matrix (A × X) Y ℂ := Matrix.of fun p y => M (p.2,y) p.1
  have he : jointR M = V * Vᴴ := by
    ext i j
    simp [jointR,V,Matrix.mul_apply]
  refine ⟨?_,(trace_jointR _).trans h⟩
  rw [he]
  exact posSemidef_self_mul_conjTranspose _


open Lean in
run_cmd do
  for n in #[``refEnv_product, ``decouple, ``trace_jointR, ``Pure.joint] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
