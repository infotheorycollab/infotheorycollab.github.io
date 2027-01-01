import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.SmallCuts

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ThreeUsers
open VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1200000
noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
def four : VLSAInstance (ZMod 5) 1 1 4 where
  F := Matrix.of (fun _ _ => 1)
  G := Matrix.of (fun _ k => ![0,1,2,3] k)
  col_ne_zero := fun _ => ⟨0,one_ne_zero⟩
  rank_F := by
    rw [Matrix.rank,show LinearMap.range (Matrix.mulVecLin
      (Matrix.of fun (_ : Fin 1) (_ : Fin 4) => (1 : ZMod 5))) = ⊤ from ?_]
    · simp
    rw [Submodule.eq_top_iff']
    intro v
    exact ⟨![v 0,0,0,0],by ext i;fin_cases i;simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]⟩
  rank_FG := by
    let A := stackMatrix (Matrix.of fun (_ : Fin 1) (_ : Fin 4) => (1 : ZMod 5))
      (Matrix.of fun (_ : Fin 1) (k : Fin 4) => ![0,1,2,3] k)
    have h : LinearMap.range A.mulVecLin = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro v
      refine ⟨![v (.inl 0)-v (.inr 0),v (.inr 0),0,0],?_⟩
      change A.mulVec ![v (.inl 0)-v (.inr 0),v (.inr 0),0,0] = v
      ext i; rcases i with i|i <;> fin_cases i <;>
        simp [A,stackMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
      · change 1*(v (.inl 0)-v (.inr 0))+1*v (.inr 0) = v (.inl 0);simp
      · change 0*(v (.inl 0)-v (.inr 0))+1*v (.inr 0) = v (.inr 0);simp
    change Module.finrank (ZMod 5) (LinearMap.range A.mulVecLin) = 1+1
    rw [h];simp

lemma four_half : four.R_Z_lin_star = 1/2 := by
  let A : Finset (Fin 4) := {0,1}
  let B : Finset (Fin 4) := {2,3}
  have ha : four.rho A = 1 := by
    apply rho_eq_N_of_supported_right_inv four A (Matrix.of fun k _ => ![-1,1,0,0] k)
    · ext i j;simp [four,Matrix.mul_apply,Fin.sum_univ_succ]
    · ext i j;fin_cases i;fin_cases j;simp [four,Matrix.mul_apply,Fin.sum_univ_succ]
    · intro k;fin_cases k <;> simp [A]
  have hb : four.rho B = 1 := by
    apply rho_eq_N_of_supported_right_inv four B (Matrix.of fun k _ => ![0,0,-1,1] k)
    · ext i j;simp [four,Matrix.mul_apply,Fin.sum_univ_succ]
    · ext i j;fin_cases i;fin_cases j;norm_num [four,Matrix.mul_apply,Fin.sum_univ_succ]
    · intro k;fin_cases k <;> simp [B]
  have hc : Convex ℝ four.R_lin := (R_lin_structure four).2.1
  have hu : (fun _ => (1:ℝ)/2) ∈ four.R_lin := by
    convert hc (indicatorVec_mem_R_lin four A ha) (indicatorVec_mem_R_lin four B hb)
      (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num) using 1
    ext i;fin_cases i <;> norm_num [A,B,indicatorVec]
  have hl (r : ℝ) (hr : (fun _ => r) ∈ four.R_lin) : 1/2 ≤ r := by
    obtain ⟨h1,h2⟩ := thm_collapse_a_i four (by decide)
    rw [h1,h2] at hr
    have hh := hr.2.2
    norm_num at hh;linarith
  exact le_antisymm (csInf_le ⟨1/2,fun r hr => hl r hr⟩ hu) (le_csInf ⟨_,hu⟩ fun r hr => hl r hr)

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ThreeUsers
