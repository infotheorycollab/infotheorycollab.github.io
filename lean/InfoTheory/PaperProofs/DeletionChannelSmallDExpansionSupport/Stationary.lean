import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Perron
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp

/-! A probability row fixed by a primitive stochastic matrix. -/
noncomputable section
open Finset Matrix
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

theorem stationary_probability (Q : Matrix ι ι ℝ) (hq : ∀ i j, 0 ≤ Q i j)
    (rows : ∀ i, ∑ j, Q i j = 1)
    (k : ℕ) (hk : 0 < k) (hp : ∀ i j, 0 < (Q^k) i j) :
    ∃ π : ι → ℝ, (∀ i, 0 < π i) ∧ ∑ i, π i = 1 ∧ π ᵥ* Q = π := by
  have hp' : ∀ i j, 0 < (Qᵀ^k) i j := by
    rw [← transpose_pow]
    exact fun i j => hp j i
  obtain ⟨t,x,_,hx,he⟩ := perron_positive Qᵀ (fun i j => hq j i) k hk hp'
  rw [mulVec_transpose] at he
  have hs : 0 < ∑ i, x i := sum_pos (fun i _ => hx i) univ_nonempty
  have hm : (∑ i, (x ᵥ* Q) i) = ∑ i, x i := by
    simp_rw [vecMul_apply_eq_sum]
    rw [sum_comm]
    simp_rw [← mul_sum, rows, mul_one]
  rw [he] at hm
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at hm
  have ht : t = 1 := mul_right_cancel₀ hs.ne' (hm.trans (one_mul _).symm)
  rw [ht, one_smul] at he
  refine ⟨(∑ i, x i)⁻¹ • x, fun i => mul_pos (inv_pos.mpr hs) (hx i), ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, inv_mul_cancel₀ hs.ne']
  · rw [smul_vecMul, he]

open Lean in
run_cmd do
  for ax in ← collectAxioms ``stationary_probability do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
