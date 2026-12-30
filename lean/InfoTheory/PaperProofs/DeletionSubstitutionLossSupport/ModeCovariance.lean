import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LagModes
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open InfoTheory Real MeasureTheory ProbabilityTheory Filter Topology
variable {b m : ℕ} {δ s T B : ℝ}
noncomputable section

abbrev Modes (b m : ℕ) := Fin b × Fin (m+1) × Bool
def binOf (u : Modes b m) : Bins b m := (u.1,u.2.1)

def modeTest (δ s : ℝ) (u : Modes b m) : Test :=
  (boxSet δ s (binOf u)).indicator fun z => mode u.2.2 (z.2/s-u.2.1.val) / √(δ*s)

theorem mode_bound (a : Bool) {t : ℝ} (ht : t ∈ Set.Ico (0:ℝ) 1) :
    |mode a t| ≤ 2 := by
  have h : √3 ≤ 2 := by norm_num [sqrt_le_iff]
  cases a
  · simp only [mode,affineLag,modeLeft,modeRight,Bool.false_eq_true,if_false]
    have hp := sqrt_nonneg 3
    rw [abs_le]
    constructor <;> nlinarith [ht.1,ht.2]
  · simp [mode,affineLag,modeLeft,modeRight]

theorem mode_regular (hd : 0 < δ) (hs : 0 < s) (ht : (b:ℝ)*δ = T)
    (hB : ((m:ℝ)+1)*s = B) (u : Modes b m) : Regular (modeTest δ s u) T B := by
  have hc : Continuous (fun z : ℝ × ℝ => mode u.2.2 (z.2/s-u.2.1.val) / √(δ*s)) := by
    unfold mode affineLag
    fun_prop
  refine ⟨hc.measurable.indicator (measurableSet_Ico.prod measurableSet_Ico),
    ⟨2/√(δ*s),by positivity,fun z => ?_⟩,fun z hz => ?_,rect_continuous _ _ _ _ hc⟩
  · by_cases h : z ∈ boxSet δ s (binOf u)
    · rw [modeTest,Set.indicator_of_mem h,abs_div,abs_of_pos (by positivity : 0 < √(δ*s))]
      have hx : u.2.1.val * s ≤ z.2 := h.2.1
      have hy : z.2 < ((u.2.1.val:ℝ)+1)*s := h.2.2
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mode_bound
      exact ⟨sub_nonneg.mpr ((le_div_iff₀ hs).mpr hx),
        sub_lt_iff_lt_add'.mpr ((div_lt_iff₀ hs).mpr hy)⟩
    rw [modeTest,Set.indicator_of_notMem h,abs_zero]
    positivity
  · refine Set.indicator_of_notMem (fun h : z ∈ boxSet δ s (binOf u) =>
      hz ⟨band_inside (i := u.1) hd ht h.1,band_inside (i := u.2.1) hs
        (by push_cast; exact hB) h.2⟩) _

theorem mode_covariance (hd : 0 < δ) (hs : 0 < s) :
    testCov (modeTest (b := b) (m := m) δ s) = 1 := by
  ext u v
  rw [testCov,Matrix.of_apply,Matrix.one_apply]
  by_cases h : binOf u = binOf v
  · obtain ⟨i,j,a⟩ := u
    obtain ⟨k,l,c⟩ := v
    simp only [binOf,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    have he (z) : modeTest δ s (i,j,a) z * modeTest δ s (i,j,c) z =
        (boxSet δ s (i,j)).indicator
          (fun z => mode a (z.2/s-j.val)*mode c (z.2/s-j.val)/(δ*s)) z := by
      by_cases hh : z ∈ boxSet δ s (i,j)
      · simp only [modeTest,binOf,Set.indicator_of_mem hh,div_mul_div_comm,
          mul_self_sqrt (by positivity : 0 ≤ δ*s)]
      simp [modeTest,binOf,hh]
    simp_rw [he]
    rw [integral_indicator (show MeasurableSet (boxSet δ s (i,j))
      from measurableSet_Ico.prod measurableSet_Ico),integral_div,
      integrate_box hd hs (i,j) (fun t => mode a t * mode c t),mode_gram]
    simp only [Prod.mk.injEq,true_and]
    field_simp
  have huv : u ≠ v := fun hh => h (congrArg binOf hh)
  rw [ite_eq_right huv]
  have he (z) : modeTest δ s u z * modeTest δ s v z = 0 := by
    by_cases hu : z ∈ boxSet δ s (binOf u)
    · have hv : z ∉ boxSet δ s (binOf v) := fun hv => h (Prod.ext
        (Fin.ext (band_unique hd hu.1 hv.1)) (Fin.ext (band_unique hs hu.2 hv.2)))
      simp [modeTest,hv]
    simp [modeTest,hu]
  simp_rw [he]
  simp

theorem mode_noise (hd : 0 < δ) (hs : 0 < s) :
    testNoise (modeTest (b := b) (m := m) δ s) = Profile.normalLaw _ := by
  unfold testNoise Profile.normalLaw
  simp only [mode_covariance hd hs,multivariateGaussian_zero_one]
  rfl

end

run_cmd do
  for result in #[``mode_bound, ``mode_regular, ``mode_covariance, ``mode_noise] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
