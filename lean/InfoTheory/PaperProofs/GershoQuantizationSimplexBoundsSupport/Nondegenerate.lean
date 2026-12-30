import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Tests
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Matrix
open scoped RealInnerProductSpace

theorem test_independent {n : ℕ} (hn : n ≤ 3) {p : Fin (n+1) → Source 3}
    (h : positionTest n p ≠ 0) :
    LinearIndependent ℝ (fun i : Fin n => p i.succ - p 0) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  by_contra e
  have hnz : g ≠ 0 := fun h => e (congrFun h i)
  have z : (liftDiff p).det = 0 := by
    apply Matrix.exists_vecMul_eq_zero_iff.mp
    refine ⟨g,hnz,?_⟩
    funext j
    have hj : j.val < 3 := lt_of_lt_of_le j.isLt hn
    have u := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (⟨j.val,hj⟩ : Fin 3)) hg
    simp only [map_sum,map_smul,map_sub,map_zero,EuclideanSpace.coe_proj,smul_eq_mul] at u
    simpa only [vecMul,dotProduct,liftDiff,of_apply,liftEntry,dif_pos hj,Pi.zero_apply] using u
  exact h (by unfold positionTest; rw [z,zero_mul])

theorem test_affine {n : ℕ} (hn : n ≤ 3) {p : Fin (n+1) → Source 3}
    (h : positionTest n p ≠ 0) : AffineIndependent ℝ p := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0,
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin (n+1)))]
  simpa [Function.comp_def,finSuccAboveEquiv_apply,Fin.zero_succAbove] using test_independent hn h

theorem test_cutoff {n : ℕ} (hn : n ≤ 3) {p : Fin (n+1) → Source 3}
    (h : positionTest n p ≠ 0) (c : Source 3)
    (hc : ∀ i, ‖p i-c‖^2 = 49/36) (l : Fin (n+1) → ℝ)
    (hnz : l ≠ 0) :
    ∑ i, l i • (p i-c) ≠ 0 := by
  intro he
  have z : (shifted p).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨l,hnz,?_⟩
    funext i
    have u := congrArg (fun v => ⟪p i-c,v⟫) he
    simp only [inner_sum,real_inner_smul_right,inner_zero_right] at u
    change ∑ j, shifted p i j * l j = 0
    rw [← mul_zero (-2:ℝ),← u,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [shifted,of_apply]
    rw [show p i - p j = (p i-c)-(p j-c) by abel,norm_sub_sq_real,hc,hc]
    ring
  exact h (by unfold positionTest; rw [if_pos hn,z,mul_zero])

theorem test_cosphere {p : Fin 5 → Source 3} (h : positionTest 4 p ≠ 0)
    (c : Source 3) (w : ℝ) (hc : ∀ i, ‖p i-c‖^2 = w) : False := by
  let v : Fin 4 → ℝ := ![-2*c 0,-2*c 1,-2*c 2,1]
  have hn : v ≠ 0 := by
    intro e
    have u := congrFun e 3
    norm_num [v] at u
  have z : (liftDiff p).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v,hn,?_⟩
    funext i
    have u := (hc i.succ).trans (hc 0).symm
    rw [norm_sub_sq_real,norm_sub_sq_real] at u
    simp only [PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ,Finset.univ_eq_empty,
      Finset.sum_empty, add_zero] at u
    norm_num [mulVec,dotProduct,liftDiff,liftEntry,v,Fin.sum_univ_succ]
    <;> linarith! only [u]
  exact h (by unfold positionTest; rw [z,zero_mul])

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
