import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameError
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory Real
noncomputable section

open MeasureTheory
open Bridge
open Tiling (roundingError weightError changeAt knotTime changesIn excess)
open Profile (Space intensity)
variable {n h b m : ℕ} [NeZero b] [NeZero h] {q w T δ c s : ℝ}
variable {x : Word n} {P : Space b m}
variable {M : ℕ → Measure (Joined n b)}

def knotError (T w δ : ℝ) (z : Joined n b) :=
  maxError (roundedVector z.1 T w (knotTime δ),z.2)

def cellDisplacementError (x : Word n) (q w T δ : ℝ) (u : Word n) :=
  ∑ i : Fin n, changeAt x i * (|Tiling.residual q (knotTime δ (Tiling.cellAt b i)/T) u i|/w)

theorem weight_mean {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Positions b} (hY : MeasurePreserving Y μ (Profile.bridge T (knotTime δ)))
    (hT : 0 < T) (hu : ∀ i : Fin b, knotTime δ i ∈ Set.Icc 0 T) :
    (∫ z, weightError x P c δ s (Y z) ∂μ) ≤ 4*√T * excess c δ s P x := by
  let g (i : Fin b) := max (c*changesIn x i - δ*intensity s (P i)) 0
  change (∫ z, ∑ i, 4*g i*|Y z i| ∂μ) ≤ 4*√T * ∑ i, g i
  have hi (i : Fin b) : Integrable (fun z => 4*g i*|Y z i|) μ :=
    (hY.integrable_comp_of_integrable (Profile.bridge_int _ _ i)).const_mul _
  rw [integral_finsetSum Finset.univ (fun i _ => hi i),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : (∫ z, |Y z i| ∂μ) = ∫ z, |z i| ∂Profile.bridge T (knotTime δ) := by
    have hm := (Profile.bridge_int T (knotTime δ) i).aestronglyMeasurable
    rw [← hY.map_eq] at hm ⊢
    exact (integral_map hY.measurable.aemeasurable hm).symm
  rw [integral_const_mul,he]
  have hb := mul_le_mul_of_nonneg_left (Profile.bridge_abs hT hu i)
    (show 0 ≤ 4*g i from mul_nonneg (by norm_num) (le_max_right _ _))
  linarith only [hb]

theorem component_error (hq : q ∈ Interior) (hT : 0 < T) (hc : 0 ≤ c)
    (hu : ∀ i : Fin b, knotTime δ i ∈ Set.Icc 0 T)
    (hC : ∀ k ≤ n, CountBridge k T (knotTime δ)
      (fun u => roundedVector u T w (knotTime δ)) (M k)) (z : FrameState h n) :
    (∫ a, alignmentError x P q w T δ c s ((z.1,repair (count z.2) a.1),a.2) ∂M (count z.2)) ≤
      4*c*((∑ i, changeAt x i) * (∫ a, knotError T w δ a ∂M (count z.2)) +
        ∑ u, (sampleMasks hq n (count z.2)).pmf u * cellDisplacementError (b:=b) x q w T δ u) +
      4*√T * excess c δ s P x := by
  let k := count z.2
  have hk : k ≤ n := count_le _
  letI : IsProbabilityMeasure (M k) := (hC k hk).prob
  let Y : Joined n b → Positions b := Prod.snd
  have hY : MeasurePreserving Y (M k) (Profile.bridge T (knotTime δ)) :=
    ⟨measurable_snd,(hC k hk).snd⟩
  have hi : Integrable (knotError T w δ) (M k) := (hC k hk).int
  have hj : Integrable (fun a : Joined n b =>
      cellDisplacementError (b:=b) x q w T δ (repair k a.1)) (M k) :=
    finite_comp_int (cellDisplacementError (b:=b) x q w T δ)
      ((measurable_of_finite (repair k)).comp measurable_fst) (measurable_of_finite _)
  have hw : Integrable (fun a => weightError x P c δ s (Y a)) (M k) := by
    unfold weightError
    exact integrable_finsetSum _ fun i _ =>
      (hY.integrable_comp_of_integrable (Profile.bridge_int _ _ i)).const_mul _
  have hsplit : ∀ᵐ a ∂M k,
      alignmentError x P q w T δ c s ((z.1,repair k a.1),a.2) =
        4*c*((∑ i, changeAt x i)*knotError T w δ a + cellDisplacementError (b:=b) x q w T δ (repair k a.1)) +
          weightError x P c δ s (Y a) := by
    filter_upwards [(hC k hk).repaired hk] with a ha
    unfold alignmentError roundingError knotError cellDisplacementError Y
    rw [ha]
    simp only [mul_add,Finset.sum_add_distrib,Finset.sum_mul]
  let f (a : Joined n b) := (∑ i, changeAt x i)*knotError T w δ a
  let g (a : Joined n b) := cellDisplacementError (b:=b) x q w T δ (repair k a.1)
  have hs : Integrable f (M k) := hi.const_mul _
  have hg : Integrable g (M k) := hj
  rw [integral_congr_ae hsplit]
  change (∫ a, (fun a => 4*c*(f a+g a)) a + weightError x P c δ s (Y a) ∂M k) ≤ _
  rw [integral_add (show Integrable (fun a => 4*c*(f a+g a)) (M k) from (hs.add hg).const_mul _) hw,
    integral_const_mul,integral_add hs hg]
  have hf : (∫ a, f a ∂M k) = (∑ i, changeAt x i)*(∫ a, knotError T w δ a ∂M k) :=
    integral_const_mul _ _
  have htest : (∫ a, g a ∂M k) = ∑ u, (sampleMasks hq n k).pmf u *
      cellDisplacementError (b:=b) x q w T δ u :=
    ((hC k hk).image hq hk).test (cellDisplacementError (b:=b) x q w T δ)
  rw [hf,htest]
  exact add_le_add le_rfl (weight_mean hY hT hu)

end

run_cmd do
  for result in #[``weight_mean, ``component_error] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
