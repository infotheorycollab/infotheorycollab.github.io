import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Model
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.DisjointSpectrum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open Polynomial QuantumBroadcastFrameDuality.Spectral
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

lemma S_cycle (M : Matrix A B ℂ) (N : Matrix B A ℂ) : S (M*N) = S (N*M) := by
  have h := congrArg Polynomial.roots (charpoly_mul_comm' M N)
  rw [roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero),
      roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero)] at h
  have hv := congrArg (fun s => (Multiset.map (fun z : ℂ => negPLogP z.re) s).sum) h
  simp only [roots_X_pow,Multiset.map_add,Multiset.sum_add,
    zero_map (fun z : ℂ => negPLogP z.re) (by simp [negPLogP]),zero_add] at hv
  exact hv

lemma S_iso (M : Matrix A B ℂ) (h : Mᴴ * M = 1) (ρ : Op B) :
    S (M * ρ * Mᴴ) = S ρ := by
  rw [S_cycle,← Matrix.mul_assoc,h, Matrix.one_mul]

lemma S_zero : S (0 : Op A) = 0 := by
  rw [S,charpoly_zero,roots_X_pow]
  exact zero_map _ (by simp [negPLogP]) _

lemma S_add {ρ τ : Op A} (h : ρ * τ = 0) : S (ρ+τ) = S ρ + S τ := by
  have e := congrArg Polynomial.roots (poly_add h)
  rw [roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero),
    roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero)] at e
  have he := congrArg (fun s => (Multiset.map (fun z : ℂ => negPLogP z.re) s).sum) e
  simp only [Multiset.map_add,Multiset.sum_add] at he
  change S ρ + S τ = S 0 + S (ρ+τ) at he
  rw [S_zero,zero_add] at he
  exact he.symm

lemma S_sum {I : Type} (ρ : I → Op A) (s : Finset I)
    (h : ∀ i j, i ≠ j → ρ i * ρ j = 0) : S (∑ i ∈ s, ρ i) = ∑ i ∈ s, S (ρ i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,S_zero]
  | @insert i s hi ih =>
    have hz : ρ i * (∑ j ∈ s, ρ j) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => h _ _ (by rintro rfl; exact hi hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,S_add hz,ih]

lemma S_diag (p : A → ℂ) : S (Matrix.diagonal p) = ∑ i, negPLogP (p i).re := by
  rw [S, Matrix.charpoly_diagonal,Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]

lemma ent_prod {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    negPLogP (p*q) = p*negPLogP q + negPLogP p*q := by
  rcases hp.eq_or_lt with h|h
  · simp [← h,negPLogP]
  rcases hq.eq_or_lt with k|k
  · simp [← k,negPLogP]
  simp only [negPLogP, ite_eq_right (not_le.mpr h), ite_eq_right (not_le.mpr k),
    ite_eq_right (not_le.mpr (mul_pos h k)),log2,Real.log_mul h.ne' k.ne']
  ring

lemma S_smul {ρ : Op A} (h : ρ.PosSemidef) {p : ℝ} (hp : 0 ≤ p) :
    S ((p:ℂ) • ρ) = p * S ρ + negPLogP p * ρ.trace.re := by
  let W := h.isHermitian.eigenvectorUnitary
  let d := h.isHermitian.eigenvalues
  have hdiag : ρ = W.val * Matrix.diagonal (RCLike.ofReal ∘ d) * W.valᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      h.isHermitian.spectral_theorem
  have hw : W.valᴴ * W.val = 1 := W.property.1
  have ht : ρ.trace.re = ∑ i, d i := by
    simpa using congrArg Complex.re h.isHermitian.trace_eq_sum_eigenvalues
  rw [ht,hdiag,← Matrix.smul_mul,← Matrix.mul_smul,
    S_iso _ hw,S_iso _ hw,← Matrix.diagonal_smul,S_diag,S_diag]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simpa [d] using ent_prod hp (h.eigenvalues_nonneg i)


open Lean in
run_cmd do
  for n in #[``S_cycle, ``S_iso, ``S_zero, ``S_add, ``S_sum, ``S_diag, ``ent_prod, ``S_smul] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
