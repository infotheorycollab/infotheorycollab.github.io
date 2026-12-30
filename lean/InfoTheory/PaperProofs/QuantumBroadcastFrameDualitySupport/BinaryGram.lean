import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.GramPower
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Contraction

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral
open Real Matrix Set Polynomial TwoBasis
open scoped Matrix Classical ComplexConjugate
variable {D : Type} [Fintype D] [DecidableEq D]

lemma binary_roots (M : Op (Fin 2)) {x y : ℝ} (ht : M.trace = (x:ℂ) + y)
    (hd : M.det = (x:ℂ) * y) : M.charpoly.roots = {(x:ℂ),(y:ℂ)} := by
  have h : M.charpoly = (X-C (x:ℂ))*(X-C (y:ℂ)) := by
    rw [charpoly_fin_two,ht,hd,map_add,map_mul]
    ring
  rw [h,roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C,roots_X_sub_C]
  rfl

def coin (p : ℝ) : Fin 2 → ℝ := ![p,1-p]

/-- The two-column determinant uses the squared modulus of the cross overlap. -/
lemma binary_entropy (V : Matrix D (Fin 2) ℂ)
    (hu : ∀ i, (Vᴴ * V) i i = 1) {p c : ℝ}
    (ho : (Vᴴ * V) 0 1 * (Vᴴ * V) 1 0 = (c:ℂ))
    (hp : p ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    negS (weighted V (coin p)) = -g (1-4*(1-c)*p*(1-p)) := by
  let delta := 1-4*(1-c)*p*(1-p)
  let u := (1+sqrt delta)/2
  have h₀ : 0 ≤ delta := by
    unfold delta
    nlinarith [sq_nonneg (1-2*p),mul_nonneg (mul_nonneg hc.1 hp.1) (sub_nonneg.mpr hp.2)]
  have hdet : u*(1-u) = p*(1-p)*(1-c) := by
    unfold u
    have h := sq_sqrt h₀
    unfold delta at *
    nlinarith
  let W := Matrix.diagonal (fun i => (coin p i : ℂ))
  let M := (Vᴴ * V) * W
  have ht : M.trace = (u:ℂ) + (↑(1-u) : ℂ) := by
    simp [M,Matrix.trace,Matrix.diag,W,Matrix.mul_diagonal,Fin.sum_univ_two,coin,hu]
  have hd : M.det = (u:ℂ) * (↑(1-u) : ℂ) := by
    rw [← Complex.ofReal_mul,hdet]
    simp only [M,W,Matrix.det_mul,Matrix.det_fin_two,hu,ho,Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ (show (0:Fin 2) ≠ 1 by decide),
      Matrix.diagonal_apply_ne _ (show (1:Fin 2) ≠ 0 by decide)]
    simp [coin]
    ring
  have h := cycle entropyTerm (by simp [entropyTerm]) (V*W) Vᴴ
  rw [← Matrix.mul_assoc,binary_roots M ht hd] at h
  change negS (weighted V (coin p)) = _ at h
  rw [h]
  change _ = -binEntropy u
  simp [entropyTerm,binEntropy,log_inv]
  ring

theorem binary_upper (V : Matrix D (Fin 2) ℂ)
    (hu : ∀ i, (Vᴴ * V) i i = 1) {p c μ : ℝ}
    (ho : (Vᴴ * V) 0 1 * (Vᴴ * V) 1 0 = (c:ℂ))
    (hp : p ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) μ) (hm : μ ≤ 1) :
    binEntropy p + negS (weighted V (coin p)) ≤ log 2 - g μ := by
  rw [binary_entropy V hu ho hp ⟨hc.1,hc.2.trans hm⟩,← sub_eq_add_neg]
  exact two_basis hc hm hp

open Lean in
run_cmd do
  for n in #[``binary_roots, ``binary_entropy, ``binary_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral
end
