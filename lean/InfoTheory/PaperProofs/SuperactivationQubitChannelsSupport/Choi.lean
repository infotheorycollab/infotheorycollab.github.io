import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Tensor
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

variable {X B E : Type} [Fintype X] [DecidableEq X] [Fintype B] [Fintype E]
  (N : Chan X B E)

lemma trace_trR (ρ : Op (X × B)) : (trR ρ).trace = ρ.trace := by
  simp only [Matrix.trace,Matrix.diag,trR,Matrix.of_apply,Fintype.sum_prod_type]

lemma trace_trL (ρ : Op (X × B)) : (trL ρ).trace = ρ.trace := by
  simp only [Matrix.trace,Matrix.diag,trL,Matrix.of_apply,Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma Chan.choi_trR : trR N.choi = (Fintype.card X : ℂ)⁻¹ • (1 : Op X) := by
  ext x y
  simp only [trR,choi,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    ← Finset.sum_div]
  have he := N.orth y x
  simp_rw [mul_comm (conj _)] at he
  rw [he,div_eq_mul_inv,mul_comm]
  simp [eq_comm]

lemma Chan.choi_state [Nonempty X] : IsState N.choi := by
  constructor
  · let A : Matrix (X × B) E ℂ := Matrix.of fun i e => N.V (i.2,e) i.1
    have h : N.choi = (Fintype.card X : ℂ)⁻¹ • (A * Aᴴ) := by
      ext i j
      simp only [choi, A, Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,
        Matrix.smul_apply,smul_eq_mul,Complex.star_def,div_eq_mul_inv]
      rw [mul_comm]
    rw [h]
    apply (posSemidef_self_mul_conjTranspose A).smul
    have hpos := Complex.zero_le_real.mpr (show (0 : ℝ) ≤ (Fintype.card X : ℝ)⁻¹ by positivity)
    simpa using hpos
  · rw [← trace_trR,N.choi_trR, Matrix.trace_smul, Matrix.trace_one,smul_eq_mul]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)


open Lean in
run_cmd do
  for n in #[``trace_trR, ``trace_trL, ``Chan.choi_trR, ``Chan.choi_state] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
