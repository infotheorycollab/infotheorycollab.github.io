import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Ring.Real

/-! Minimize the subeigenvalue over the compact nonnegative unit sphere.
This version does not require any irreducibility hypothesis. -/
noncomputable section
open Finset Matrix
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def Feasible (W : Matrix ι ι ℝ) (B : ℝ) : Set (ℝ × (ι → ℝ)) :=
  (Set.Icc 0 B ×ˢ Set.Icc (0 : ι → ℝ) 1) ∩
    ((⋃ i : ι, {z | z.2 i = 1}) ∩ ⋂ i : ι, {z | (W *ᵥ z.2) i ≤ z.1 * z.2 i})

omit [Nonempty ι] in
theorem feasible_compact (W : Matrix ι ι ℝ) (B : ℝ) :
    IsCompact (Feasible W B) := by
  apply (isCompact_Icc.prod isCompact_Icc).inter_right
  refine IsClosed.inter (isClosed_iUnion_of_finite fun i => ?_) (isClosed_iInter fun i => ?_)
  · exact isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const
  · apply isClosed_le _ (continuous_fst.mul ((continuous_apply i).comp continuous_snd))
    simp only [mulVec, dotProduct]
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul
      ((continuous_apply i).comp continuous_snd))

theorem min_subeigen (W : Matrix ι ι ℝ) (hw : ∀ i j, 0 ≤ W i j) :
    ∃ (t : ℝ) (x : ι → ℝ), 0 ≤ t ∧ 0 ≤ x ∧ (∃ i, x i = 1) ∧
      (∀ i, (W *ᵥ x) i ≤ t * x i) ∧
      ∀ (s : ℝ) (y : ι → ℝ), 0 ≤ s → (∀ i, 0 < y i) →
        (∀ i, (W *ᵥ y) i ≤ s * y i) → t ≤ s := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (W *ᵥ (1 : ι → ℝ)) univ_nonempty
  let B := (W *ᵥ (1 : ι → ℝ)) i
  have hB : 0 ≤ B := by
    simp only [B, mulVec, dotProduct, Pi.one_apply, mul_one]
    exact sum_nonneg fun j _ => hw i j
  have h0 : (B,(1:ι → ℝ)) ∈ Feasible W B := by
    refine ⟨⟨⟨hB,le_rfl⟩,⟨zero_le_one,le_rfl⟩⟩,Set.mem_iUnion.mpr ⟨i,rfl⟩,
      Set.mem_iInter.mpr fun j => ?_⟩
    simpa [B] using hi j (mem_univ _)
  obtain ⟨⟨t,x⟩,hz,hmin⟩ := (feasible_compact W B).exists_isMinOn ⟨_,h0⟩ continuous_fst.continuousOn
  obtain ⟨⟨⟨ht,ht'⟩,hx⟩,hex,he⟩ := hz
  refine ⟨t,x,ht,hx.1,Set.mem_iUnion.mp hex,Set.mem_iInter.mp he,?_⟩
  intro s y hs hy he
  rcases le_total B s with hb | hb
  · exact le_trans ht' hb
  obtain ⟨j,_,hj⟩ := univ.exists_max_image y univ_nonempty
  have hp := hy j
  apply hmin (a := (s, (y j)⁻¹ • y))
  refine ⟨⟨⟨hs,hb⟩,⟨fun k => ?_,fun k => ?_⟩⟩,Set.mem_iUnion.mpr ⟨j,?_⟩,
    Set.mem_iInter.mpr fun k => ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr hp.le) (hy k).le
  · exact (inv_mul_le_iff₀ hp).mpr (by simpa using hj k (mem_univ _))
  · exact inv_mul_cancel₀ hp.ne'
  · change (W *ᵥ ((y j)⁻¹ • y)) k ≤ s * ((y j)⁻¹ * y k)
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm s]
    exact mul_le_mul_of_nonneg_left (he k) (inv_nonneg.mpr hp.le)

open Lean in
run_cmd do
  for nm in #[``feasible_compact, ``min_subeigen] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
