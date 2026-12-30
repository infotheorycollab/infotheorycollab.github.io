import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Regroup
import Mathlib.Analysis.Matrix.Order
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {A B C D X Y : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

lemma IsState.kron {ρ : Op X} {τ : Op Y} (h : IsState ρ) (k : IsState τ) :
    IsState (ρ ⊗ₖ τ) := by
  exact ⟨h.1.kronecker k.1,by rw [trace_kronecker,h.2,k.2,mul_one]⟩

lemma S_kron {ρ : Op X} {τ : Op Y} (h : IsState ρ) (k : IsState τ) :
    S (ρ ⊗ₖ τ) = S ρ + S τ := by
  let U := h.1.isHermitian.eigenvectorUnitary
  let V := k.1.isHermitian.eigenvectorUnitary
  let p := h.1.isHermitian.eigenvalues
  let q := k.1.isHermitian.eigenvalues
  have hu : U.valᴴ * U.val = 1 := U.property.1
  have hv : V.valᴴ * V.val = 1 := V.property.1
  have he : (U.val ⊗ₖ V.val)ᴴ * (U.val ⊗ₖ V.val) = 1 := by
    rw [conjTranspose_kronecker,← mul_kronecker_mul,hu,hv,one_kronecker_one]
  have hr : ρ = U.val * Matrix.diagonal (RCLike.ofReal ∘ p) * U.valᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      h.1.isHermitian.spectral_theorem
  have ht : τ = V.val * Matrix.diagonal (RCLike.ofReal ∘ q) * V.valᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      k.1.isHermitian.spectral_theorem
  rw [hr,ht,mul_kronecker_mul,mul_kronecker_mul,← conjTranspose_kronecker,
    S_iso _ he,S_iso _ hu,S_iso _ hv,diagonal_kronecker_diagonal,S_diag,S_diag,S_diag,
    Fintype.sum_prod_type]
  have hp : ∑ i, p i = 1 := h.spectrum.sum_one
  have hq : ∑ i, q i = 1 := k.spectrum.sum_one
  have ht' (i : X) (j : Y) :
      negPLogP (p i * q j) = p i * negPLogP (q j) + negPLogP (p i) * q j :=
    ent_prod (h.1.eigenvalues_nonneg _) (k.1.eigenvalues_nonneg _)
  simp [Complex.mul_re, ht',
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hp,hq,one_mul,mul_one]
  rw [add_comm]

variable (N : Chan X A B) (L : Chan Y C D)

lemma Chan.tensor_joint (ρ : Op X) (τ : Op Y) (a i : A) (b j : B) (c k : C) (d l : D) :
    ((N.tensor L).V * (ρ ⊗ₖ τ) * (N.tensor L).Vᴴ) ((a,c),(b,d)) ((i,k),(j,l)) =
      (N.V * ρ * N.Vᴴ) (a,b) (i,j) * (L.V * τ * L.Vᴴ) (c,d) (k,l) := by
  have h (x : X) (y : Y) :
      ((N.tensor L).V * (ρ ⊗ₖ τ)) ((a,c),(b,d)) (x,y) =
        (N.V * ρ) (a,b) x * (L.V * τ) (c,d) y := by
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,Chan.tensor,Matrix.of_apply,
      kronecker_apply, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
      mul_mul_mul_comm _ _ _ _))
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp_rw [h]
  conv_rhs => lhs; rw [Matrix.mul_apply]
  conv_rhs => rhs; rw [Matrix.mul_apply]
  rw [Finset.sum_mul_sum]
  simp only [Chan.tensor,Matrix.of_apply,Matrix.conjTranspose_apply,Complex.star_def,map_mul]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
    mul_mul_mul_comm _ _ _ _))

lemma Chan.tensor_out (ρ : Op X) (τ : Op Y) :
    (N.tensor L).out (ρ ⊗ₖ τ) = N.out ρ ⊗ₖ L.out τ := by
  ext ⟨a,c⟩ ⟨i,k⟩
  simp only [Chan.out,trR,Matrix.of_apply,kronecker_apply,Fintype.sum_prod_type,
    Chan.tensor_joint, Finset.sum_mul_sum]

lemma Chan.tensor_env (ρ : Op X) (τ : Op Y) :
    (N.tensor L).env (ρ ⊗ₖ τ) = N.env ρ ⊗ₖ L.env τ := by
  ext ⟨b,d⟩ ⟨j,l⟩
  simp only [Chan.env,trL,Matrix.of_apply,kronecker_apply,Fintype.sum_prod_type,
    Chan.tensor_joint, Finset.sum_mul_sum]

lemma Chan.tensor_ic {ρ : Op X} {τ : Op Y} (h : IsState ρ) (k : IsState τ) :
    (N.tensor L).ic (ρ ⊗ₖ τ) = N.ic ρ + L.ic τ := by
  rw [Chan.ic,Chan.tensor_out,Chan.tensor_env,S_kron (N.out_state h) (L.out_state k),
    S_kron (N.env_state h) (L.env_state k), Chan.ic,Chan.ic]
  ring

lemma Chan.append [Nonempty X] [Nonempty Y] : N.Q1 ≤ (N.tensor L).Q1 := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  apply N.Q1_le
  intro ρ hρ
  have hy := projector_state (point_norm y)
  have h := (N.tensor L).ic_le_Q1 (hρ.kron hy)
  rwa [Chan.tensor_ic _ _ hρ hy,Chan.ic_pure,add_zero] at h


open Lean in
run_cmd do
  for n in #[``IsState.kron, ``S_kron, ``Chan.tensor_joint, ``Chan.tensor_out, ``Chan.tensor_env, ``Chan.tensor_ic, ``Chan.append] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
