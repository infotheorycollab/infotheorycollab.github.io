import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.PhaseReadout
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Algebra.Order.ToIntervalMod

/-! The exact one-coordinate noise law and centered truncated error. -/
noncomputable section
open Real Finset MeasureTheory
open scoped ENNReal
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
open Window
variable {L q N : ℕ}

def density (L q : ℕ) (x : ℝ) :=
  weight (size L q) (boxes L q) x/(2*π*energy (size L q) (boxes L q))

def noise (L q : ℕ) : Measure ℝ :=
  (volume.restrict (Set.Ioc (-π) π)).withDensity (fun x => ENNReal.ofReal (density L q x))

lemma den_cont (L q : ℕ) : Continuous (density L q) := by
  unfold density weight poly z; fun_prop

lemma den_pos (hl : 1 ≤ L) (hq : 1 ≤ q) (x : ℝ) : 0 ≤ density L q x :=
  div_nonneg (sq_nonneg _) (by have := energy_pos hl hq;positivity)

lemma noise_prob (hl : 1 ≤ L) (hq : 1 ≤ q) : IsProbabilityMeasure (noise L q) := by
  constructor
  have hi := (den_cont L q).intervalIntegrable (-π) π (μ:=volume)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [pi_pos])] at hi
  rw [noise,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (den_pos hl hq)),
    ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  unfold density
  rw [intervalIntegral.integral_div,mass,div_self (by have := energy_pos hl hq;positivity),
    ENNReal.ofReal_one]

lemma noise_integral (hl : 1 ≤ L) (hq : 1 ≤ q) (f : ℝ → ℝ) :
    ∫ x, f x ∂noise L q = (∫ x in -π..π, f x * density L q x) := by
  rw [noise,integral_withDensity_eq_integral_toReal_smul
    (den_cont L q).measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),
    intervalIntegral.integral_of_le (by linarith [pi_pos])]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (den_pos hl hq _),smul_eq_mul,mul_comm])

def wrap (x : ℝ) := toIocMod (show 0 < 2*π by positivity) (-π) x

theorem wrapped (hl : 1 ≤ L) (hq : 1 ≤ q) (hn : 0<N) (α : ℝ) (f : ℝ → ℝ) :
    (∑ j ∈ range N, (∫ φ in (0:ℝ)..2*π,
        f (wrap ((Grover.grid N j-α)-φ)) *
          Grover.prob N (size L q) (boxes L q) φ α j))/(2*π) =
      ∫ x, f x ∂noise L q := by
  have hp : Function.Periodic (fun x => f (wrap x)) (2*π) :=
    fun x => by simp only [wrap,toIocMod_add_right]
  rw [Grover.shifted_law hn _ _ α _ hp,noise_integral hl hq,← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr_Ioo_of_le (by linarith [pi_pos])
  intro x hx
  have he : wrap x=x := by rw [wrap,toIocMod_eq_self];exact ⟨hx.1,by linarith [hx.2]⟩
  simp [he,density,mul_div_assoc]

def bounded (L : ℕ) (x : ℝ) := if |x| ≤ width L then x/width L else 0

lemma bounded_abs (hl : 70 ≤ L) (x : ℝ) : |bounded L x| ≤ 1 := by
  have h := (width_bounds hl).1
  unfold bounded
  split
  · rw [abs_div,abs_of_pos h,div_le_iff₀ h,one_mul];assumption
  simp

lemma bounded_integrable (hl : 70 ≤ L) (hq : 2 ≤ q) :
    Integrable (bounded L) (noise L q) := by
  letI := noise_prob (show 1 ≤ L by omega) (show 1 ≤ q by omega)
  refine Integrable.mono' (integrable_const (1:ℝ)) ?_ (ae_of_all _ fun x => ?_)
  · unfold bounded
    exact (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      (measurable_id.div_const _) measurable_const).aestronglyMeasurable
  rw [Real.norm_eq_abs]
  exact bounded_abs hl _

lemma bounded_centered (hl : 70 ≤ L) (hq : 2 ≤ q) :
    ∫ x, bounded L x ∂noise L q = 0 := by
  rw [noise_integral (by omega) (by omega)]
  let f := fun x => bounded L x * density L q x
  have he (x : ℝ) : f (-x) = -f x := by
    unfold f density bounded
    rw [even_weight,abs_neg]
    split <;> ring
  have hh := intervalIntegral.integral_comp_neg (a:=-π) (b:=π) f
  simp_rw [he] at hh
  rw [intervalIntegral.integral_neg,neg_neg] at hh
  change (∫ x in -π..π, f x)=0
  linarith

lemma noise_tail (hl : 70 ≤ L) (hq : 2 ≤ q) :
    (noise L q).real {x | width L < |x|} ≤ exp (-(2*q)) := by
  have hd := width_bounds hl
  have hπ := Real.pi_gt_three
  let s := {x | width L < |x|}
  let f := s.indicator (fun _ => (1:ℝ))
  let g := fun x => f x * density L q x
  have hs : MeasurableSet s := measurableSet_lt measurable_const continuous_abs.measurable
  have hi (a b : ℝ) : IntervalIntegrable g volume a b := by
    have h (a b : ℝ) : IntegrableOn g (Set.Ioc a b) := by
      have hi := (den_cont L q).integrableOn_Icc (a:=a) (b:=b) (μ:=volume)
      have he : g=s.indicator (density L q) := by
        ext x; by_cases h : x ∈ s <;> simp [g,f,h]
      rw [he]
      exact (hi.mono_set Set.Ioc_subset_Icc_self).integrable.indicator hs
    exact ⟨h _ _,h _ _⟩
  have ht : (∫ x in -π..π, g x) =
      (∫ x in -π..-width L, density L q x) + (∫ x in width L..π, density L q x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-π) (-width L)) (hi _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-width L) (width L)) (hi _ _)]
    have hz : (∫ x in -width L..width L, g x)=0 := by
      refine Eq.trans (intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_) intervalIntegral.integral_zero
      intro x hx
      rw [Set.uIcc_of_le (by linarith [hd.1])] at hx
      have hn : x ∉ s := not_lt_of_ge (abs_le.mpr hx)
      simp [g,f,hn]
    rw [hz,zero_add]
    congr 1
    · apply intervalIntegral.integral_congr_Ioo_of_le (by linarith [hd.2])
      intro x hx
      have hm : x ∈ s := show width L < |x| by linarith [hx.2,neg_le_abs x]
      simp [g,f,hm]
    apply intervalIntegral.integral_congr_Ioo_of_le (by linarith [hd.2])
    intro x hx
    have hm : x ∈ s := hx.1.trans_le (le_abs_self _)
    simp [g,f,hm]
  rw [← integral_indicator_one hs,noise_integral (by omega) (by omega)]
  change (∫ x in -π..π, g x) ≤ _
  rw [ht]
  unfold density
  rw [intervalIntegral.integral_div,intervalIntegral.integral_div,← add_div]
  exact Grover.bad_mass hl hq
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
