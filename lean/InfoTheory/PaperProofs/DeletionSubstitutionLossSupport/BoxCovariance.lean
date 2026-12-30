import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GaussianCertificates
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Rectangles
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Signs
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open MeasureTheory ProbabilityTheory Real InfoTheory Filter Topology
variable {b m : ℕ} {δ s T B : ℝ}
noncomputable section

abbrev Bins (b m : ℕ) := Fin b × Fin (m+1)

def bandCell (d : ℝ) (i : ℕ) := Set.Ico ((i:ℝ)*d) ((i+1)*d)
def boxSet (δ s : ℝ) (u : Bins b m) :=
  bandCell δ u.1.val ×ˢ bandCell s u.2.val

def boxTest (δ s : ℝ) (u : Bins b m) : Test :=
  (boxSet δ s u).indicator fun _ => (√(δ*s))⁻¹

theorem band_unique {i j : ℕ} {y : ℝ} (hd : 0 < δ) (hi : y ∈ bandCell δ i)
    (hj : y ∈ bandCell δ j) : i = j := by
  have a : (i:ℝ) < j+1 := (mul_lt_mul_iff_left₀ hd).mp (hi.1.trans_lt hj.2)
  have b : (j:ℝ) < i+1 := (mul_lt_mul_iff_left₀ hd).mp (hj.1.trans_lt hi.2)
  have : i < j+1 := by exact_mod_cast a
  have : j < i+1 := by exact_mod_cast b
  omega

theorem band_inside {i : Fin b} {y : ℝ} (hd : 0 < δ) (ht : (b:ℝ)*δ = T)
    (hi : y ∈ bandCell δ i.val) : y ∈ Set.Ico 0 T := by
  refine ⟨(mul_nonneg (Nat.cast_nonneg _) hd.le).trans hi.1,hi.2.trans_le ?_⟩
  rw [← ht]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) hd.le

theorem box_regular (hd : 0 < δ) (hs : 0 < s) (ht : (b:ℝ)*δ = T) (hB : ((m:ℝ)+1)*s = B)
    (u : Bins b m) : Regular (boxTest δ s u) T B := by
  refine ⟨measurable_const.indicator (measurableSet_Ico.prod measurableSet_Ico),
    ⟨|(√(δ*s))⁻¹|,abs_nonneg _,fun z => ?_⟩,fun z hz => ?_,rect_continuous _ _ _ _ continuous_const⟩
  · by_cases h : z ∈ boxSet δ s u
    · simp [boxTest,h]
    simp [boxTest,h]
  · refine Set.indicator_of_notMem (fun h : z ∈ boxSet δ s u => hz ⟨band_inside (i := u.1) hd ht h.1,
      band_inside (i := u.2) hs (by push_cast; exact hB) h.2⟩) _

theorem band_size (hd : 0 < δ) (i : ℕ) : volume.real (bandCell δ i) = δ := by
  unfold bandCell
  rw [Real.volume_real_Ico_of_le (by linarith)]
  ring

theorem box_covariance (hd : 0 < δ) (hs : 0 < s) :
    testCov (boxTest (b := b) (m := m) δ s) = 1 := by
  ext u v
  rw [testCov,Matrix.of_apply,Matrix.one_apply]
  by_cases h : u = v
  · subst v
    rw [ite_eq_left rfl]
    have he (z) : boxTest δ s u z * boxTest δ s u z =
        (boxSet δ s u).indicator (fun _ => ((√(δ*s))⁻¹)^2) z := by
      by_cases hh : z ∈ boxSet δ s u <;> simp [boxTest,hh,sq]
    simp_rw [he]
    have hmeas : MeasurableSet (boxSet δ s u) := measurableSet_Ico.prod measurableSet_Ico
    rw [integral_indicator_const _ hmeas,
      boxSet,Measure.volume_eq_prod,measureReal_prod_prod,band_size hd,band_size hs,
      smul_eq_mul,inv_pow,sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]
  rw [ite_eq_right h]
  have he (z) : boxTest δ s u z * boxTest δ s v z = 0 := by
    by_cases hu : z ∈ boxSet δ s u
    · have hv : z ∉ boxSet δ s v := fun hv => h (Prod.ext
        (Fin.ext (band_unique hd hu.1 hv.1)) (Fin.ext (band_unique hs hu.2 hv.2)))
      simp [boxTest,hv]
    simp [boxTest,hu]
  simp_rw [he]
  simp

theorem box_noise (hd : 0 < δ) (hs : 0 < s) :
    testNoise (boxTest (b := b) (m := m) δ s) = Profile.normalLaw _ := by
  unfold testNoise Profile.normalLaw
  simp only [box_covariance hd hs,multivariateGaussian_zero_one]
  rfl

end

run_cmd do
  for result in #[``band_unique, ``band_inside, ``box_regular, ``band_size, ``box_covariance, ``box_noise] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
