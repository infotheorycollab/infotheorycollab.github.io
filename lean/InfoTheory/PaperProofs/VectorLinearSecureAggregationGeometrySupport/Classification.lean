import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Scaling
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.PairedBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ThreeUsers
open VLSAInstance
open scoped BigOperators Matrix IntermediateField
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {M N : ℕ}

lemma other_dimensions (I : VLSAInstance F M N 3) (h : ¬(M = 1 ∧ N = 1)) :
    EqualRegions I := by
  obtain ⟨j,_⟩ := I.col_ne_zero 0
  by_cases hn : N = 0
  · subst N; exact empty_secret I
  exact no_slack I (by have := j.isLt;omega)

variable (I : VLSAInstance F 1 1 3)

theorem normalize (h : Function.Injective (ratio I)) :
    ∃ (a : F) (h0 : a ≠ 0) (h1 : a ≠ 1), Nonempty (Scaling (instK3 a h0 h1) I) := by
  let g := ratio I
  let d := g 1-g 0
  let a := (g 2-g 0)/d
  have hd : d ≠ 0 := sub_ne_zero.mpr (h.ne (by decide))
  have h0 : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr (h.ne (by decide))) hd
  have h1 : a ≠ 1 := fun he => h.ne (by decide : (2:Fin 3) ≠ 1)
    (sub_left_inj.mp ((div_eq_one_iff_eq hd).mp he))
  have hg (i : Fin 3) : (instK3 a h0 h1).G 0 i = (g i-g 0)/d := by
    fin_cases i <;> simp [instK3,a,show g 1-g 0 = d from rfl,hd]
  refine ⟨a,h0,h1,⟨⟨fun i => d⁻¹ / I.F 0 i,d⁻¹,g 0/d,fun i =>
    div_ne_zero (inv_ne_zero hd) (column_ne I i),inv_ne_zero hd,?_,?_⟩⟩⟩
  · intro i; simp [instK3,mul_div_cancel₀ _ (column_ne I i)]
  · intro i
    rw [hg]
    change _ = (g i-g 0)/d+g 0/d*1
    rw [mul_one,← add_div,sub_add_cancel]
    change _ = (I.G 0 i/I.F 0 i)/d
    field_simp [column_ne I i]

theorem generic (p : ℕ) [Fact p.Prime] [CharP F p] (h : Function.Injective (ratio I)) :
    ∃ (a : F) (h0 : a ≠ 0) (h1 : a ≠ 1), Nonempty (Scaling (instK3 a h0 h1) I) ∧
      I.R_lin = I.P_bin ∧ I.P_bin = deficit ∧ I.R_Z_lin_star = 2/3 ∧
      I.R_Z_star < 2/3 ∧ I.R_lin ⊂ I.R_ind ∧
      (a ∉ (⊥ : Subfield F) → I.R_ind = I.P_cut ∧ I.P_cut = cuts ∧ I.R_Z_star = 1/2) := by
  obtain ⟨a,h0,h1,⟨e⟩⟩ := normalize I h
  obtain ⟨hi,hc,hl,hb⟩ := e.regions
  obtain ⟨hL,hB,hs⟩ := thm_linear a h0 h1
  obtain ⟨ht,_,hu⟩ := thm_strict a h0 h1
  refine ⟨a,h0,h1,⟨e⟩,hl.symm.trans (hL.trans hb),hb.symm.trans hB,?_,?_,?_,?_⟩
  · unfold VLSAInstance.R_Z_lin_star;rw [← hl];exact hs
  · unfold VLSAInstance.R_Z_star;rw [← hi];exact ht
  · rw [← hl,← hi];exact hu
  · intro ha
    obtain ⟨hR,hP,hz,_⟩ := thm_nonprime a h0 h1 p ha
    exact ⟨hi.symm.trans (hR.trans hc),hc.symm.trans hP,by
      unfold VLSAInstance.R_Z_star;rw [← hi];exact hz⟩
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ThreeUsers
