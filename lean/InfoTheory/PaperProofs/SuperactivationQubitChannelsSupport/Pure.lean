import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Product
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {A B C D X Y : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def Pure (M : Matrix X A ℂ) := (M * Mᴴ).trace = 1

lemma Pure.state {M : Matrix X A ℂ} (h : Pure M) : IsState (M * Mᴴ) :=
  ⟨posSemidef_self_mul_conjTranspose _,h⟩

lemma Pure.apply {M : Matrix X A ℂ} (h : Pure M) {V : Matrix B X ℂ}
    (e : Vᴴ * V = 1) : Pure (V*M) := by
  rw [Pure,Matrix.conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using (h.state.conj e).2

def rhoB (M : Matrix (B × C) A ℂ) : Op B := trR (M * Mᴴ)
def rhoE (M : Matrix (B × C) A ℂ) : Op C := trL (M * Mᴴ)
def coh (M : Matrix (B × C) A ℂ) := S (rhoB M) - S (rhoE M)

lemma Chan.coherent (N : Chan X B C) (M : Matrix X A ℂ) :
    N.ic (M * Mᴴ) = coh (N.V * M) := by
  simp only [Chan.ic,Chan.out,Chan.env,coh,rhoB,rhoE,Matrix.conjTranspose_mul,Matrix.mul_assoc]

lemma coh_scale (M : Matrix (B × C) A ℂ) (c : ℂ) :
    coh (c • M) = Complex.normSq c * coh M := by
  have hh : (c • M)*(c • M)ᴴ = (Complex.normSq c : ℂ) • (M * Mᴴ) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def,Complex.mul_conj]
  have hr : rhoB (c • M) = (Complex.normSq c : ℂ) • rhoB M := by
    ext i j
    rw [rhoB,hh]; simp [rhoB,trR,Finset.mul_sum]
  have he : rhoE (c • M) = (Complex.normSq c : ℂ) • rhoE M := by
    ext i j
    rw [rhoE,hh]; simp [rhoE,trL,Finset.mul_sum]
  have hl : (rhoB M).PosSemidef := by
    have hv : rhoB M = ∑ j : C, (M * Mᴴ).submatrix (fun i => (i,j)) (fun i => (i,j)) := by
      ext i j; simp [rhoB,trR,Matrix.sum_apply]
    rw [hv]
    exact posSemidef_sum _ fun _ _ => (posSemidef_self_mul_conjTranspose _).submatrix _
  have hk : (rhoE M).PosSemidef := by
    have hv : rhoE M = ∑ i : B, (M * Mᴴ).submatrix (fun j => (i,j)) (fun j => (i,j)) := by
      ext i j; simp [rhoE,trL,Matrix.sum_apply]
    rw [hv]
    exact posSemidef_sum _ fun _ _ => (posSemidef_self_mul_conjTranspose _).submatrix _
  rw [coh,hr,he,S_smul hl (Complex.normSq_nonneg _),S_smul hk (Complex.normSq_nonneg _),
    coh, rhoB,rhoE,trace_trR,trace_trL]
  ring

lemma coh_local (M : Matrix (B × C) A ℂ) {P : Matrix X B ℂ} {Q : Matrix Y C ℂ}
    (h : Pᴴ * P = 1) (k : Qᴴ * Q = 1) :
    coh ((P ⊗ₖ Q) * M) = coh M := by
  have he : (P ⊗ₖ Q) * M * ((P ⊗ₖ Q) * M)ᴴ =
      (P ⊗ₖ Q) * (M*Mᴴ) * (P ⊗ₖ Q)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [coh,rhoB,rhoE,he,trR_iso _ _ k,trL_iso _ _ h,S_iso _ h,S_iso _ k]
  rfl

lemma coh_reference (M : Matrix (B × C) A ℂ) {U : Matrix A D ℂ} (h : U * Uᴴ = 1) :
    coh (M * U) = coh M := by
  have he : M * U * (M * U)ᴴ = M * Mᴴ := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U,h,Matrix.one_mul]
  rw [coh,rhoB,rhoE,he]
  rfl


open Lean in
run_cmd do
  for n in #[``Pure, ``Pure.state, ``Pure.apply, ``rhoB, ``rhoE, ``coh, ``Chan.coherent, ``coh_scale, ``coh_local, ``coh_reference] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
