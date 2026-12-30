module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Scale
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-! # Triangular kernels with integrable nonnegative Fourier transform -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Complex Real Set
open scoped Topology FourierTransform ComplexConjugate Convolution
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
def spec (f : ℝ → ℝ) := fun y => (𝓕 (cm f) y).re
def box (a : ℝ) := (Icc (-a/2) (a/2)).indicator (fun _ => (1:ℝ))
def tent (a x : ℝ) := max (a - |x|) 0
variable {f F : ℝ → ℝ} {a : ℝ}

theorem real_spec (hf : ∀ x, f (-x) = f x) : 𝓕 (cm f) = cm (spec f) := by
  funext y
  change _ = ((𝓕 (cm f) y).re : ℂ)
  symm
  apply Complex.conj_eq_iff_re.mp
  have he : 𝓕⁻ (cm f) = 𝓕 (cm f) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    simp only [cm,hf]
    rfl
  conv_rhs => rw [← he]
  rw [Real.fourier_eq',Real.fourierInv_eq',← integral_conj]
  simp [cm,smul_eq_mul,← exp_conj,map_ofNat]

theorem tent_eq (a : ℝ) : cm (tent a) = cm (box a) ⋆[ContinuousLinearMap.mul ℂ ℂ] cm (box a) := by
  funext x
  let s := Icc (max (-a/2) (x-a/2)) (min (a/2) (x+a/2))
  have h : (fun t => cm (box a) t * cm (box a) (x-t)) =
      s.indicator (fun _ => (1:ℂ)) := by
    funext t
    have he : t ∈ s ↔ t ∈ Icc (-a/2) (a/2) ∧ x-t ∈ Icc (-a/2) (a/2) := by
      simp only [s,mem_Icc,max_le_iff,le_min_iff]
      constructor <;> rintro ⟨⟨h1,h2⟩,h3,h4⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    simp only [cm,box,indicator,he]
    split_ifs <;> simp_all
  rw [convolution_def]
  change _ = ∫ t, cm (box a) t * cm (box a) (x-t)
  rw [h,integral_indicator measurableSet_Icc,setIntegral_const]
  simp only [volume_real_Icc,Complex.real_smul,mul_one,cm,tent]
  congr 2
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h,min_eq_right (by linarith),max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg h,min_eq_left (by linarith),max_eq_right (by linarith)]
    ring

theorem box_int (a : ℝ) : Integrable (box a) :=
  (integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

theorem tent_compact (a : ℝ) : HasCompactSupport (tent a) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -a) (b := a))
  intro x hx
  change max (a - |x|) 0 ≠ 0 at hx
  have h := lt_of_not_ge (mt max_eq_right hx)
  exact abs_le.mp (by linarith)

theorem tent_cont (a : ℝ) : Continuous (tent a) := by unfold tent; fun_prop

theorem vanish_compact (h : HasCompactSupport f) : Tendsto f (cocompact ℝ) (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [h.compl_mem_cocompact] with x hx
  exact (image_eq_zero_of_notMem_tsupport hx).symm

theorem tent_pair (a : ℝ) : Pair (tent a) (fun y => spec (box a) y ^ 2) where
  cont := tent_cont a
  vanish := vanish_compact (tent_compact a)
  even := by simp [tent]
  int := (tent_cont a).integrable_of_hasCompactSupport (tent_compact a)
  ft := by
    have he (x : ℝ) : box a (-x) = box a x := by
      have h : -x ∈ Icc (-a/2) (a/2) ↔ x ∈ Icc (-a/2) (a/2) := by
        simp only [mem_Icc]
        constructor <;> intro h <;> constructor <;> linarith
      simp only [box,indicator,h]
    funext y
    rw [tent_eq,Real.fourier_mul_convolution_eq (cInt (box_int a)) (cInt (box_int a)),
      real_spec he]
    simp only [cm,sq,ofReal_mul]

theorem tent_area (ha : 0 ≤ a) : (∫ x, tent a x) = a^2 := by
  have hb : (∫ x, box a x) = a := by
    rw [box,integral_indicator measurableSet_Icc,setIntegral_const,
      volume_real_Icc_of_le (by linarith),smul_eq_mul]
    ring
  have hz : spec (box a) 0 = a := by
    simp [spec,Real.fourier_eq,cm,integral_complex_ofReal,hb]
  rw [(tent_pair a).origin,hz]

theorem tent_pos (a x : ℝ) : 0 ≤ tent a x := le_max_right _ _

theorem tent_cap (ha : 0 ≤ a) (y : ℝ) : spec (box a) y ^ 2 ≤ a ^ 2 := by
  have h := (tent_pair a).bound y
  simpa only [Real.norm_eq_abs,abs_of_nonneg (tent_pos a _),abs_of_nonneg (sq_nonneg (spec (box a) y)),
    tent_area ha] using h

theorem tent_int (a : ℝ) : Integrable (fun y => spec (box a) y ^ 2) :=
  (tent_pair a).hat_int (fun _ => sq_nonneg _)

theorem moment_compact (hc : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x => |x| * f x) :=
  (continuous_id.abs.mul hc).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_left (f := fun x => |x|) hs)

theorem unit_tent : Dual (tent 1) (fun y => spec (box 1) y ^ 2) where
  toPair := tent_pair 1
  pos := tent_pos 1
  freq _ := sq_nonneg _
  mass := by simpa using tent_area zero_le_one
  finite := moment_compact (tent_cont 1) (tent_compact 1)

theorem dual_exists : {d | dualC d}.Nonempty :=
  ⟨_,_,_,unit_tent,rfl,tent_compact 1⟩

theorem dual_ne : {d | dual d}.Nonempty := ⟨_,_,_,unit_tent,rfl⟩

theorem Pair.reverse (hf : Pair f F) (hF : Integrable F) : Pair F f where
  cont := hf.trans_cont
  vanish := by
    have h := Real.zero_at_infty_fourier (cm f)
    rw [hf.ft] at h
    exact Complex.continuous_re.continuousAt.tendsto.comp h
  even y := by
    have h : 𝓕⁻ (cm f) = 𝓕 (cm f) := by
      rw [Real.fourierInv_eq_fourier_comp_neg]
      simp only [cm,hf.even]
      rfl
    have he := congrFun h y
    rw [Real.fourierInv_eq_fourier_neg,hf.ft] at he
    exact ofReal_injective he
  int := hF
  ft := hf.inv hF
