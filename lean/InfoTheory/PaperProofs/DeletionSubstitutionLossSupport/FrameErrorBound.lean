import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameErrorMean
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory Real
noncomputable section

open MeasureTheory
open Bridge
open Tiling (changeAt knotTime excess)
open Profile (Space)
variable {n h b m : ℕ} [NeZero h] [NeZero b] {q w T δ c s : ℝ}
variable {x : Word n} {P : Space b m} {M : ℕ → Measure (Joined n b)}

theorem framePrior_sum (hq : q ∈ Interior) (f : Word n → ℝ) :
    (∑ z : FrameState h n, (framePrior hq h n).pmf z * f z.2) =
      ∑ a, (masks hq n).pmf a * f a := by
  simp only [framePrior,ProbDist.prod,Fintype.sum_prod_type,mul_assoc,← Finset.mul_sum,
    one_mul]
  rw [← Finset.sum_mul,ProbDist.sum_one,one_mul]

theorem bucket_integrable (hq : q ∈ Interior) (hC : ∀ k ≤ n, CountBridge k T (knotTime δ)
    (fun u => roundedVector u T w (knotTime δ)) (M k)) (z0 : FrameState h n) :
    Integrable (fun a => alignmentError x P q w T δ c s (bucketMap z0 a,a.2))
      (bucketMeasure hq M z0) := by
  obtain ⟨hp,hg,hz⟩ := bucket_joint hq z0 hC (frame_observed_pos hq z0)
  letI := hp
  exact alignmentError_integrable hg.meas hz

theorem average_error (hq : q ∈ Interior) (hT : 0 < T) (hc : 0 ≤ c)
    (hu : ∀ i : Fin b, knotTime δ i ∈ Set.Icc 0 T)
    (hC : ∀ k ≤ n, CountBridge k T (knotTime δ)
      (fun u => roundedVector u T w (knotTime δ)) (M k)) {E R : ℝ}
    (he : (∑ a, (masks hq n).pmf a * ∫ y, knotError T w δ y ∂M (count a)) ≤ E)
    (hR : ∀ i : Fin n, (∑ a, (masks hq n).pmf a *
      |Tiling.residual q (knotTime δ (Tiling.cellAt b i)/T) a i|) / w ≤ R) :
    (∑ z0 : FrameState h n, (framePrior hq h n).pmf z0 * ∫ y,
      alignmentError x P q w T δ c s (bucketMap z0 y,y.2) ∂bucketMeasure hq M z0) ≤
      4*c*(∑ i, changeAt x i)*(E+R) + 4*√T * excess c δ s P x := by
  have hm : ∀ z0 z : FrameState h n, Integrable
      (fun a => alignmentError x P q w T δ c s (bucketMap z0 a,a.2)) (bridgeComponent M z) := by
    intro z0 z
    letI : IsProbabilityMeasure (M (count z.2)) := (hC _ (count_le _)).prob
    letI : IsProbabilityMeasure (bridgeComponent M z) :=
      (Measure.isProbabilityMeasure_map_iff
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd).aemeasurable).mpr inferInstance
    exact alignmentError_integrable
      ((measurable_of_finite (fun z => inBucket z0 z z.2)).comp measurable_fst)
      (component_snd hC z)
  have hn : ∀ z : FrameState h n, Integrable
      (fun a => alignmentError x P q w T δ c s ((z.1,repair (count z.2) a.1),a.2)) (M (count z.2)) := by
    intro z
    letI : IsProbabilityMeasure (M (count z.2)) := (hC _ (count_le _)).prob
    exact alignmentError_integrable (measurable_const.prodMk
      ((measurable_of_finite (repair _)).comp measurable_fst)) ⟨measurable_snd,(hC _ (count_le _)).snd⟩
  rw [bucket_average hq hC _ hm hn]
  refine (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (component_error hq hT hc hu hC z) ((framePrior hq h n).nonneg z)).trans ?_
  let J := ∑ i, changeAt x i
  let L (u : Word n) := ∫ y, knotError T w δ y ∂M (count u)
  let F (u : Word n) := ∑ a, (sampleMasks hq n (count u)).pmf a * cellDisplacementError (b:=b) x q w T δ a
  let H := 4*√T * excess c δ s P x
  change (∑ z : FrameState h n, (framePrior hq h n).pmf z * (4*c*(J*L z.2+F z.2)+H)) ≤ _
  rw [framePrior_sum hq (fun a => 4*c*(J*L a+F a)+H)]
  have hsum :
      (∑ a, (masks hq n).pmf a * (4*c*(J*L a+F a)+H)) =
        4*c*(J*(∑ a, (masks hq n).pmf a*L a) + (∑ a, (masks hq n).pmf a*F a)) + H := by
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    rw [← Finset.sum_mul,ProbDist.sum_one,one_mul]
    congr 1
    congr 1 <;> exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hsum]
  have hl : (∑ u, (masks hq n).pmf u * cellDisplacementError (b:=b) x q w T δ u) ≤
      (∑ i, changeAt x i) * R := by
    unfold cellDisplacementError
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simp_rw [mul_left_comm ((masks hq n).pmf _) (changeAt x i),← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Tiling.change_range _ _).1
    simp_rw [← mul_div_assoc,← Finset.sum_div]
    exact hR i
  have ha : (∑ a, (masks hq n).pmf a * F a) =
      ∑ u, (masks hq n).pmf u * cellDisplacementError (b:=b) x q w T δ u :=
    sample_disintegrate hq (fun _ => cellDisplacementError (b:=b) x q w T δ)
  have hz : 0 ≤ J := Finset.sum_nonneg fun _ _ => (Tiling.change_range _ _).1
  have he' := mul_le_mul_of_nonneg_left he hz
  rw [ha]
  change _ ≤ 4*c*J*(E+R)+H
  exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add he' hl) (by positivity)) le_rfl).trans_eq
    (by ring)

end

run_cmd do
  for result in #[``framePrior_sum, ``bucket_integrable, ``average_error] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
