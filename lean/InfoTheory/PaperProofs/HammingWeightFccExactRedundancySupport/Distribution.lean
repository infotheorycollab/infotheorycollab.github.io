module
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Wave
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-!
# The two distributional forms of the Boas–Kac extremal

A spatial test φ acts in the coordinate t=x/(2π). Thus an angular frequency k
corresponds to the ordinary transform of φ evaluated at k. We sum over signed
integers, pairing k and −k to obtain the cosine convention of the paper.
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set Bornology Asymptotics TopologicalSpace
open scoped Topology FourierTransform SchwartzMap
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line

def weight (k : ℤ) := oddPart k - triCoeff k

theorem weight_mem (k : ℤ) : weight k ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (tri_le _),(sub_le_self _ (tri_nn k)).trans (oddPart_mem k).2⟩

theorem weight_even (k : ℤ) : weight (-k) = weight k := by simp [weight,oddPart,coeff_even]

theorem weight_pos (k : ℤ) : 0 < weight k ↔ Odd k ∧ 1 < (k:ℝ)^2 := by
  unfold weight triCoeff oddPart
  by_cases h : Odd k
  · have hk : k ≠ 0 := by rintro rfl; simp at h
    have hh : 0 < (k:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hk)
    rw [ite_eq_left h,sub_pos,div_lt_one hh,and_iff_right h]
  simp [h]

theorem weight_contact (k : ℤ) (hk : 0 < weight k) :
    DoubleZero (fun ξ => power sine (cyc ξ)) k := by
  obtain ⟨⟨n,rfl⟩,hn⟩ := (weight_pos k).mp hk
  apply sine_double hn
  push_cast
  exact odd_cos n

variable (φ : 𝓢(ℝ,ℂ))

theorem lattice_sum (t : ℝ) : Summable (fun n : ℤ => φ (t+n)) := by
  let K : Compacts ℝ := ⟨{t},isCompact_singleton⟩
  let f : C(ℝ,ℂ) := ⟨φ,φ.continuous⟩
  have hd : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) :=
    φ.isBigO_cocompact_rpow (-2)
  have h := summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((isBigO_norm_restrict_cocompact f two_pos hd K).comp_tendsto Int.tendsto_coe_cofinite)
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ h
  exact fun k => ((f.comp (ContinuousMap.addRight (k:ℝ))).restrict (K : Set ℝ)).norm_coe_le_norm ⟨t,show t ∈ ({t} : Set ℝ) from mem_singleton _⟩

theorem sampled_sum : Summable (fun n : ℤ => φ n) := by simpa using lattice_sum φ 0

def series (w : ℤ → ℝ) (φ : 𝓢(ℝ,ℂ)) := ∑' k : ℤ, (w k:ℂ)*φ k

theorem series_sum {w : ℤ → ℝ} (h : ∀ k, w k ∈ Icc (0:ℝ) 1) :
    Summable (fun k : ℤ => (w k:ℂ)*φ k) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (sampled_sum φ).norm
  intro k
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h k).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (h k).2

theorem tone_half (k : ℤ) : tone k (1/2) = 1-2*(oddPart k:ℂ) := by
  rw [tone_eq,show 2*π*k*(1/2) = k*π by ring,Complex.exp_ofReal_mul_I,
    Real.sin_int_mul_pi,Real.cos_int_mul_pi]
  unfold oddPart
  split
  next h =>
    rw [h.neg_one_zpow]
    norm_num
  next h =>
    rw [(Int.not_odd_iff_even.mp h).neg_one_zpow]
    norm_num

theorem odd_comb : (∑' n : ℤ, φ n) - (∑' n : ℤ, φ (1/2+n)) =
    2 * series oddPart (𝓕 φ) := by
  have h₀ := φ.tsum_eq_tsum_fourier 0
  simp only [zero_add] at h₀
  have hs := φ.tsum_eq_tsum_fourier (1/2)
  have hu (n : ℤ) : 𝓕 φ n * fourier n ((1/2 : ℝ) : UnitAddCircle) =
      𝓕 φ n - 2*((oddPart n:ℂ)*𝓕 φ n) := by
    rw [← tone,tone_half]
    ring
  have he (n : ℤ) : fourier n ((0:ℝ) : UnitAddCircle) = 1 := by simp
  simp only [he,mul_one] at h₀
  simp_rw [hu] at hs
  rw [Summable.tsum_sub (sampled_sum _) ((series_sum (𝓕 φ) oddPart_mem).mul_left _),
    tsum_mul_left] at hs
  rw [h₀,hs,sub_sub_cancel]
  rfl

theorem tone_neg (k : ℤ) (t : ℝ) :
    tone (-k) t = Complex.exp (↑(-2*π*t*k : ℝ)*Complex.I) := by
  rw [tone_eq]
  push_cast
  congr 1
  ring

theorem tone_ft (k : ℤ) : (∫ t, tone (-k) t * φ t) = 𝓕 φ k := by
  change _ = 𝓕 (φ : ℝ → ℂ) k
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [tone_neg,smul_eq_mul]

theorem tri_test :
    (2*(π:ℂ)) * (∫ t, (triangle (ang t):ℂ)*φ t) = 2*series triCoeff (𝓕 φ) := by
  let F (k : ℤ) (t : ℝ) := (triCoeff k:ℂ)*(tone (-k) t*φ t)
  have hi (k : ℤ) : Integrable (F k) := by
    apply Integrable.const_mul
    have h : Continuous (tone (-k)) := by unfold tone; fun_prop
    exact φ.integrable.bdd_mul (c := 1) h.aestronglyMeasurable
      (ae_of_all _ fun x => (tone_norm _ _).le)
  have hs : Summable (fun k : ℤ => ∫ t, ‖F k t‖) := by
    simp only [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (tri_nn _),
      tone_norm,one_mul,integral_const_mul]
    exact tri_sum.mul_right _
  have he (t : ℝ) : (triangle (ang t):ℂ) * φ t = (∑' k, F k t)/(π:ℂ) := by
    rw [triangle_neg_series,div_mul_eq_mul_div,← tsum_mul_right]
    simp only [F,mul_assoc]
  have ht (k : ℤ) : (∫ t, F k t) = (triCoeff k:ℂ)*𝓕 φ k := by
    unfold F
    rw [integral_const_mul,tone_ft]
  simp_rw [he,integral_div,← integral_tsum_of_summable_integral_norm hi hs,ht]
  unfold series
  field_simp

def bk (φ : 𝓢(ℝ,ℂ)) := φ 0 - 2*series weight (𝓕 φ)

theorem series_split : series weight φ = series oddPart φ - series triCoeff φ := by
  have h : ∀ k, triCoeff k ∈ Icc (0:ℝ) 1 :=
    fun k => ⟨tri_nn _,(tri_le _).trans (oddPart_mem _).2⟩
  unfold series weight
  simp_rw [Complex.ofReal_sub,sub_mul]
  exact (series_sum φ oddPart_mem).tsum_sub (series_sum φ h)

/-- The signed comb, split into its odd and even lattices.
The term at zero cancels the missing n = 0 even-lattice point. -/
theorem bk_space :
    bk φ = 2*(π:ℂ)*(∫ t, (triangle (ang t):ℂ)*φ t) +
      (∑' n : ℤ, φ (1/2+n)) - ((∑' n : ℤ, φ n)-φ 0) := by
  rw [bk,series_split,tri_test]
  linear_combination odd_comb φ

theorem sample_ft (k : ℤ) : 𝓕 (𝓕 φ) k = φ (-(k:ℝ)) := by
  have he := congrFun (φ.continuous.fourierInv_fourier_eq φ.integrable
    (𝓕 φ).integrable) (-(k:ℝ))
  rw [Real.fourierInv_eq_fourier_neg,neg_neg] at he
  exact he

theorem bk_spectrum : bk (𝓕 φ) = (∫ ξ, φ ξ)-2*series weight φ := by
  have h : 𝓕 φ 0 = ∫ ξ, φ ξ := by
    change 𝓕 (φ : ℝ → ℂ) 0 = _
    simp [Real.fourier_eq]
  rw [bk,h]
  unfold series
  conv_rhs => rw [← (Equiv.neg ℤ).tsum_eq (fun k : ℤ => (weight k:ℂ)*φ k)]
  simp only [sample_ft,Equiv.neg_apply,weight_even,Int.cast_neg]

theorem series_norm :
    ‖series weight φ‖ ≤ (∑' k : ℤ, 1/(k:ℝ)^2)*SchwartzMap.seminorm ℂ 2 0 φ := by
  have hs := Real.summable_one_div_int_pow.mpr (by decide : 1 < (2:ℕ))
  unfold series
  apply (norm_tsum_le_tsum_norm (series_sum φ weight_mem).norm).trans
  rw [← tsum_mul_right]
  apply Summable.tsum_le_tsum _ (series_sum φ weight_mem).norm (hs.mul_right _)
  intro k
  by_cases hk : k = 0
  · simp [hk,weight,oddPart,triCoeff]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_mem k).1]
  apply (mul_le_of_le_one_left (norm_nonneg _) (weight_mem k).2).trans
  rw [one_div,le_inv_mul_iff₀ (sq_pos_of_ne_zero (by exact_mod_cast hk : (k:ℝ) ≠ 0))]
  simpa [sq_abs] using SchwartzMap.le_seminorm' ℂ 2 0 φ k

open ContinuousLinearMap

def combCLM : 𝓢(ℝ,ℂ) →L[ℂ] ℂ := by
  refine SchwartzMap.mkCLMtoNormedSpace (series weight) ?_ ?_ ?_
  · intro f g
    unfold series
    simp only [_root_.add_apply,mul_add]
    exact (series_sum f weight_mem).tsum_add (series_sum g weight_mem)
  · intro a f
    change series weight (a • f) = a * series weight f
    unfold series
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    change (weight k:ℂ)*(a*f k) = a*((weight k:ℂ)*f k)
    ring
  refine ⟨{(2,0)},∑' k : ℤ, 1/(k:ℝ)^2,tsum_nonneg (fun _ => by positivity),?_⟩
  intro f
  rw [Finset.sup_singleton]
  exact series_norm f

def combDist : 𝓢'(ℝ,ℂ) := toPointwiseConvergenceCLM _ _ _ _ combCLM

def extremalDist : 𝓢'(ℝ,ℂ) := TemperedDistribution.delta (0:ℝ) - (2:ℂ) • 𝓕 combDist

theorem extremal_eval : extremalDist φ = bk φ := rfl

theorem extremal_spectrum :
    𝓕 extremalDist φ = (∫ ξ, φ ξ)-2*series weight φ := bk_spectrum φ

theorem spectrum_cap (h : ∀ x, 0 ≤ (φ x).re) :
    (𝓕 extremalDist φ).re ≤ (∫ ξ, φ ξ).re := by
  rw [extremal_spectrum,Complex.sub_re]
  apply sub_le_self
  unfold series
  rw [two_mul,Complex.add_re,Complex.re_tsum (series_sum φ weight_mem),← two_mul]
  exact mul_nonneg (by norm_num) (tsum_nonneg fun k => by
    simpa [Complex.mul_re] using mul_nonneg (weight_mem k).1 (h k))

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
