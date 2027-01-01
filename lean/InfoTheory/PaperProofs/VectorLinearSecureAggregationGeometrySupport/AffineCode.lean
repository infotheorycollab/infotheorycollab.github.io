import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Kakeya

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Kakeya
open VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {M K : ℕ}

/-- The parity check may be any presentation of the affine code.
The public functional is only specified on this code. -/
theorem affine (inst : VLSAInstance F M 1 K) (e : Fin K ≃ F)
    (hf : ∀ v, inst.F.mulVec v = 0 ↔ ∃ a b : F, ∀ i, v i = a + e i * b)
    (hg : ∀ v, inst.F.mulVec v = 0 →
      inst.G.mulVec v 0 = v (e.symm 1)-v (e.symm 0)) :
    inst.R_Z_lin_star = 1 - 1 / (Fintype.card F : ℝ) ∧
    inst.R_Z_star = exponent F ∧
    Filter.Tendsto (fun n : ℕ => logSize F n / n) Filter.atTop (nhds inst.R_Z_star) := by
  let A : Matrix (Fin K) (Fin 1) F := Matrix.of fun i _ => e i
  let B : Matrix (Fin K) (Fin 1) F := Matrix.of fun _ _ => 1
  have ha := (hf e).mpr ⟨0,1,by simp⟩
  have hb := (hf (fun _ => 1)).mpr ⟨1,0,by simp⟩
  have hA : inst.F * A = 0 := by ext i j; exact congrFun ha i
  have hB : inst.F * B = 0 := by ext i j; exact congrFun hb i
  have hC : inst.G * A = 1 := by
    ext i j; rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
    exact (hg _ ha).trans (by simp)
  have hD : inst.G * B = 0 := by
    ext i j; rw [Subsingleton.elim i 0]
    exact (hg _ hb).trans (by simp)
  have hs (v : Fin K → F) (h : inst.F.mulVec v = 0) :
      ∃ u w, v = A.mulVec u + B.mulVec w := by
    obtain ⟨a,b,hv⟩ := (hf v).mp h
    exact ⟨fun _ => b,fun _ => a,funext fun i => by
      simp [hv,A,B,Matrix.mulVec,dotProduct,add_comm]⟩
  exact thm_kakeya inst ⟨A,B,hA,hB,hC,hD,hs⟩ e (fun _ => rfl) (fun _ => rfl)

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Kakeya
