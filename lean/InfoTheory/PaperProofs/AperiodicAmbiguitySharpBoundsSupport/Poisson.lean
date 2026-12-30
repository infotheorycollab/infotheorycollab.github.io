module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Aliases
public import Mathlib.Analysis.Fourier.PoissonSummation

/-! Exact sampling and uniform multiplier estimate by Poisson summation. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Real MeasureTheory FourierTransform Asymptotics Filter
open Complex (I)

def modulated (N w t : ℝ) := ((extended (t/N) : ℂ)*Complex.exp (-((w*t : ℝ) : ℂ)*I))/N

theorem modulated_transform {N : ℝ} (hn : 0 < N) (w j : ℝ) :
    𝓕 (modulated N w) j = ↑(cosine (N*(w+2*π*j))) := by
  rw [← angular_eq,angular,fourier_real_eq_integral_exp_smul]
  let f := fun t : ℝ => (extended t : ℂ)*Complex.exp (-((N*(w+2*π*j)*t : ℝ) : ℂ)*I)
  calc
    _ = ∫ t : ℝ, f (t/N) / (N : ℂ) := by
      apply integral_congr_ae
      filter_upwards with t
      rw [smul_eq_mul, modulated,mul_div_assoc',← mul_assoc,mul_comm _ (extended _ : ℂ),
        mul_assoc,← Complex.exp_add]
      unfold f
      congr 3
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hn.ne']
      ring
    _ = _ := by
      rw [integral_div,Measure.integral_comp_div, abs_of_pos hn, Complex.real_smul]
      exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hn.ne')

theorem multiplier {N w : ℝ} (hn : 0 < N) (hw : |w| ≤ π) :
    ∃ x : ℝ, (∑' m : ℤ, modulated N w m) = (x : ℂ) ∧
      x ≤ 4/π^2 + 2/N^2 + 2/(π*N^3) := by
  have hc : Continuous (modulated N w) := by unfold modulated extended; fun_prop
  have hd : modulated N w =O[cocompact ℝ] fun t : ℝ => |t|^(-(2:ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards [(isCompact_Icc (a := -N) (b := N)).compl_mem_cocompact] with t ht
    have h : 1 ≤ |t/N| := by
      rw [abs_div, abs_of_pos hn, le_div_iff₀ hn, one_mul]
      exact le_of_not_gt fun h => ht (Set.Ioo_subset_Icc_self (abs_lt.mp h))
    simp [modulated, extended_vanish h]
    exact sq_nonneg _
  obtain ⟨hs,hu⟩ := aliases hn hw
  have hf : Summable (fun j : ℤ => 𝓕 (modulated N w) j) := by
    simp_rw [modulated_transform hn]
    exact Complex.summable_ofReal.mpr hs
  refine ⟨_,?_,hu⟩
  have he := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc (by norm_num) hd hf 0
  simpa [modulated_transform hn, Complex.ofReal_tsum] using he

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
