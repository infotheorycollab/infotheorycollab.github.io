module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Fourier

/-! Extended-support Fourier transform with angular frequencies. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Real MeasureTheory
open Complex (I)

def extended (t : ℝ) := 2*(max (1-|t|) 0)^2 - max (1-|t|) 0

theorem extended_continuous : Continuous extended := by unfold extended; fun_prop

theorem extended_vanish {t : ℝ} (h : 1 ≤ |t|) : extended t = 0 := by
  simp [extended,max_eq_right (sub_nonpos.mpr h)]

theorem extended_inside {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 1) : extended t = base t := by
  simp [extended,base,abs_of_nonneg h.1,max_eq_left (sub_nonneg.mpr h.2)]

theorem extended_neg (t : ℝ) : extended (-t) = extended t := by simp [extended]

theorem even_fold {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : Continuous f) (hz : ∀ t, 1 ≤ |t| → f t = 0) :
    (∫ t, f t) = ∫ t in (0 : ℝ)..1, f t + f (-t) := by
  have hs : Function.support f ⊆ Set.Ioc (-1 : ℝ) 1 := by
    intro t ht
    have ha : |t| < 1 := lt_of_not_ge fun h => ht (hz t h)
    exact ⟨(abs_lt.mp ha).1,(abs_lt.mp ha).2.le⟩
  erw [← intervalIntegral.integral_eq_integral_of_support_subset hs,
    intervalIntegral.integral_add (hf.intervalIntegrable _ _)
      ((hf.comp continuous_neg).intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg,neg_zero,add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]

theorem primitive (a b : ℝ) :
    (∫ t in a..b, base t) =
      (b-3*b^2/2+2*b^3/3) - (a-3*a^2/2+2*a^3/3) := by
  let G := fun x : ℝ => x-3*x^2/2+2*x^3/3
  have h (t : ℝ) : HasDerivAt G (base t) t := by
    have hi := hasDerivAt_id' t
    convert (hi.sub (((hi.pow 2).const_mul 3).div_const 2)).add
      (((hi.pow 3).const_mul 2).div_const 3) using 1
    unfold base
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((show Continuous base by unfold base; fun_prop).intervalIntegrable _ _)

theorem extended_norm : (∫ t, |extended t|) = 1/2 := by
  have hf := extended_continuous.abs
  rw [even_fold _ hf (fun t h => by simp [extended_vanish h])]
  simp_rw [extended_neg,← two_mul]
  rw [intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (1/2)) (hf.intervalIntegrable (1/2) 1)]
  have h1 : (∫ t in (0 : ℝ)..1/2, |extended t|) = ∫ t in (0 : ℝ)..1/2, base t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    dsimp only
    rw [extended_inside ⟨ht.1,by linarith [ht.2]⟩,abs_of_nonneg]
    unfold base
    nlinarith [ht.2]
  have h2 : (∫ t in (1/2 : ℝ)..1, |extended t|) = ∫ t in (1/2 : ℝ)..1, -base t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    dsimp only
    rw [extended_inside ⟨by linarith [ht.1],ht.2⟩,abs_of_nonpos]
    unfold base
    nlinarith [ht.1,ht.2]
  rw [h1,h2,intervalIntegral.integral_neg,primitive,primitive]
  norm_num

def angular (x : ℝ) := ∫ t : ℝ, (extended t : ℂ)*Complex.exp (-((x*t : ℝ) : ℂ)*I)

theorem angular_eq (x : ℝ) : angular x = (cosine x : ℂ) := by
  have hc : Continuous (fun t : ℝ => (extended t : ℂ)*Complex.exp (-((x*t : ℝ) : ℂ)*I)) :=
    by unfold extended; fun_prop
  rw [angular,even_fold _ hc (fun t h => by simp [extended_vanish h]),cosine,
    Complex.ofReal_mul,Complex.ofReal_ofNat,← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by norm_num)] at ht
  simp only [extended_neg,extended_inside ht,mul_neg,Complex.ofReal_neg,neg_neg,
    Complex.ofReal_mul,Complex.ofReal_cos]
  rw [← Complex.cos_add_sin_I, ← Complex.cos_add_sin_I,Complex.cos_neg,Complex.sin_neg]
  ring

theorem angular_max : angular π = ((4/π^2 : ℝ) : ℂ) ∧
    ∀ x, (angular x).re ≤ 4/π^2 := by
  simp only [angular_eq,Complex.ofReal_re,cosine_max.1]
  exact ⟨trivial,cosine_max.2⟩

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
