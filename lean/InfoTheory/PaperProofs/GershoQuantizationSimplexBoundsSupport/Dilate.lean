import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Invariance
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Scale

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open MeasureTheory Module
open scoped Pointwise
variable {d : ℕ}

noncomputable def dilation (d : ℕ) (t : ℝ) (ht : 0 < t) : Source d ≃ₗ[ℝ] Source d where
  toFun x := t • x
  invFun x := t⁻¹ • x
  left_inv _ := inv_smul_smul₀ ht.ne' _
  right_inv _ := smul_inv_smul₀ ht.ne' _
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _

theorem dilated_group (b : PeriodBasis d) (g : Source d ≃ₗ[ℝ] Source d) :
    periodGroup (b.map g) = (periodGroup b).map (g.toLinearMap.restrictScalars ℤ) := by
  unfold periodGroup
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

theorem dilated_sites (b : PeriodBasis d) (g : Source d ≃ₗ[ℝ] Source d) (X : Set (Source d)) :
    sites (b.map g) (g '' X) = g '' sites b X := by
  ext p
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,hp⟩
    rw [dilated_group] at hp
    obtain ⟨z,hz,(he : g z = p-g a)⟩ := hp
    exact ⟨z+a,⟨a,ha,by simpa⟩,by rw [map_add,he,sub_add_cancel]⟩
  · rintro ⟨x,⟨a,ha,hx⟩,rfl⟩
    refine ⟨g a,Set.mem_image_of_mem _ ha,?_⟩
    rw [dilated_group]
    exact ⟨x-a,hx,map_sub g x a⟩

theorem dilated_sep (b : PeriodBasis d) (g : Source d ≃ₗ[ℝ] Source d) (X : Set (Source d))
    (h : Separated b X) : Separated (b.map g) (g '' X) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
  rw [dilated_group] at he
  obtain ⟨z,hz,(eq : g z = g x - g y)⟩ := he
  rw [← map_sub] at eq
  exact congrArg g (h x hx y hy (g.injective eq ▸ hz))

theorem change_scale (b : PeriodBasis d) (t : ℝ) (ht : 0 < t) (f : Source d → ℝ) :
    (∫ x in ZSpan.fundamentalDomain (b.map (dilation d t ht)), f x) =
      t^d * ∫ x in ZSpan.fundamentalDomain b, f (t • x) := by
  rw [← ZSpan.map_fundamentalDomain,
    Measure.setIntegral_comp_smul_of_pos volume f _ ht, smul_eq_mul]
  have dim : finrank ℝ (Source d) = d := by simp [Source]
  rw [dim, mul_inv_cancel_left₀ (by positivity)]
  rfl

theorem detVol_scale (b : PeriodBasis d) (t : ℝ) (ht : 0 < t) :
    detVol (b.map (dilation d t ht)) = t^d * detVol b := by
  simpa [detVol, setIntegral_const] using change_scale b t ht (fun _ => 1)

theorem density_scale (b : PeriodBasis d) (t : ℝ) (ht : 0 < t) (X : Set (Source d)) :
    density (b.map (dilation d t ht)) (dilation d t ht '' X) = density b X / t^d := by
  unfold density
  rw [Set.ncard_image_of_injective _ (dilation d t ht).injective, detVol_scale,
    div_mul_eq_div_div_swap]

theorem mean_scale (b : PeriodBasis d) (t : ℝ) (ht : 0 < t) (X : Set (Source d))
    (hne : X.Nonempty) :
    spatialMean (b.map (dilation d t ht))
      (sites (b.map (dilation d t ht)) (dilation d t ht '' X)) =
      t^2 * spatialMean b (sites b X) := by
  have hs : (sites b X).Nonempty := by
    obtain ⟨a,ha⟩ := hne
    exact ⟨a,a,ha,by simp⟩
  unfold spatialMean
  rw [dilated_sites, change_scale, detVol_scale, mul_div_mul_left _ _ (by positivity)]
  have eq (x : Source d) : Metric.infDist (t • x) (dilation d t ht '' sites b X) =
      t * Metric.infDist x (sites b X) := dist_scale _ hs _ ht x
  simp_rw [eq, mul_pow]
  rw [integral_const_mul, mul_div_assoc]

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
