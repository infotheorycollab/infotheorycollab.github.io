import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.FiberDegree
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
open Polynomial
open scoped BigOperators Matrix IntermediateField
set_option maxHeartbeats 1400000
noncomputable section
variable {F : Type} [Field F] [IsAlgClosed F] {m n : ℕ}

lemma factor_step {h : Binary F} (hh : h.IsHomogeneous (n+1)) (hn : h ≠ 0) :
    ∃ g : Binary F, g ≠ 0 ∧ g.IsHomogeneous n ∧ g ∣ h := by
  let p := affineChart h
  have hp : p ≠ 0 := chart_ne hh hn
  have hd : p.natDegree ≤ n+1 := chart_degree hh
  have he : p.homogenize (n+1) = h := homogenize_eq_of_isHomogeneous hh rfl
  by_cases hl : p.natDegree ≤ n
  · refine ⟨p.homogenize n,mt (eq_zero_of_homogenize_eq_zero hl) hp,
      isHomogeneous_homogenize _,(1:F[X]).homogenize 1,?_⟩
    rw [← homogenize_mul _ _ hl (by simp),mul_one,he]
  have hpos : p.degree ≠ 0 := by
    intro hz
    rw [degree_eq_natDegree hp] at hz
    have ht : p.natDegree = 0 := by simpa using hz
    omega
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p hpos
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hx
  have hnq : q ≠ 0 := fun h => hp (by rw [hq,h,mul_zero])
  rw [hq,natDegree_mul (X_sub_C_ne_zero _) hnq,natDegree_X_sub_C] at hd
  have hhq : q.natDegree ≤ n := by omega
  refine ⟨q.homogenize n,mt (eq_zero_of_homogenize_eq_zero hhq) hnq,
    isHomogeneous_homogenize _,(X-C x).homogenize 1,?_⟩
  rw [← homogenize_mul _ _ hhq (by simp),mul_comm,← hq,he]

lemma factor_degree {h : Binary F} (hh : h.IsHomogeneous n) (hn : h ≠ 0) (hm : m ≤ n) :
    ∃ g : Binary F, g ≠ 0 ∧ g.IsHomogeneous m ∧ g ∣ h := by
  induction hm generalizing h with
  | refl => exact ⟨_,hn,hh,dvd_refl _⟩
  | step _ ih =>
    obtain ⟨g,hg,he,hd⟩ := factor_step hh hn
    obtain ⟨f,hf,hf',hfd⟩ := ih he hg
    exact ⟨_,hf,hf',hfd.trans hd⟩

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
