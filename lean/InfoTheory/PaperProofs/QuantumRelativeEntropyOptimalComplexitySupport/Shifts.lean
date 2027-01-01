import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Noise
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.Floor

noncomputable section
open Matrix Real Finset MeasureTheory
open scoped ENNReal Classical
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
open Window
variable {L q N : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def phaseLaw : Measure ℝ :=
  ENNReal.ofReal (2*π)⁻¹ • volume.restrict (Set.Ioc 0 (2*π))

instance phase_probability : IsProbabilityMeasure phaseLaw := by
  constructor
  rw [phaseLaw,Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    smul_eq_mul,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one]

lemma measurable_wrap : Measurable wrap := by
  unfold wrap
  simp_rw [toIocMod_eq_sub_fract_mul,Int.fract]
  fun_prop

def likelihood (L q : ℕ) (α : I → ℝ) (y : I → Fin N) (φ : I → ℝ) :=
  ∏ i, Grover.prob N (size L q) (boxes L q) (φ i) (α i) (y i)

def residual (α : I → ℝ) (y : I → Fin N) (φ : I → ℝ) (i : I) :=
  wrap (Grover.grid N (y i)-α i-φ i)

lemma measurable_residual (α : I → ℝ) (y : I → Fin N) : Measurable (residual α y) :=
  by apply measurable_pi_lambda; intro i; exact measurable_wrap.comp (show Measurable (fun φ : I → ℝ => Grover.grid N (y i)-α i-φ i) by fun_prop)

lemma like_nonneg (L q : ℕ) (α : I → ℝ) (y : I → Fin N) (φ : I → ℝ) :
    0 ≤ likelihood L q α y φ := by
  have he : 0 ≤ energy (size L q) (boxes L q) := sum_nonneg (fun _ _ => sq_nonneg _)
  exact prod_nonneg fun _ _ => div_nonneg (div_nonneg (sq_nonneg _) (by positivity)) he

lemma like_normalized (hl : 1≤L) (hq : 1≤q) (hn : 0<N) (hm : size L q ≤ N)
    (α φ : I → ℝ) : ∑ y : I → Fin N, likelihood L q α y φ = 1 := by
  unfold likelihood
  rw [← Fintype.prod_sum (fun i (j : Fin N) => Grover.prob N (size L q) (boxes L q) (φ i) (α i) j)]
  apply prod_eq_one
  intro i _
  rw [Fin.sum_univ_eq_sum_range]
  exact Grover.normalized hn hm _ (energy_pos hl hq) _ _

def observed (N L q : ℕ) (α : I → ℝ) :=
  Measure.sum fun y : I → Fin N =>
    ((Measure.pi (fun _ : I => phaseLaw)).withDensity (fun φ =>
      ENNReal.ofReal (likelihood L q α y φ))).map (residual α y)

lemma observed_apply (hl : 1≤L) (hq : 1≤q) (hn : 0<N) (hm : size L q ≤ N)
    (α : I → ℝ) {s : Set (I → ℝ)} (hs : MeasurableSet s) :
    observed N L q α s = ENNReal.ofReal
      (∫ φ, ∑ y : I → Fin N, s.indicator (fun _ => (1:ℝ)) (residual α y φ) *
        likelihood L q α y φ ∂Measure.pi (fun _ : I => phaseLaw)) := by
  let μ := Measure.pi (fun _ : I => phaseLaw)
  have hi (y : I → Fin N) : Integrable (likelihood L q α y) μ := by
    have hc : Continuous (likelihood L q α y) := by
      unfold likelihood Grover.prob weight poly z;fun_prop
    refine Integrable.mono' (integrable_const (1:ℝ)) hc.aestronglyMeasurable (ae_of_all _ fun φ => ?_)
    rw [Real.norm_of_nonneg (like_nonneg _ _ _ _ _)]
    exact (single_le_sum (s:=univ) (f:=fun y => likelihood L q α y φ)
      (fun i _ => like_nonneg _ _ _ _ _) (mem_univ y)).trans_eq (like_normalized hl hq hn hm _ _)
  let t := fun y : I → Fin N => residual α y ⁻¹' s
  have ht y : MeasurableSet (t y) := (measurable_residual α y) hs
  have he (y : I → Fin N) (φ : I → ℝ) :
      s.indicator (fun _ => (1:ℝ)) (residual α y φ) * likelihood L q α y φ =
        (t y).indicator (likelihood L q α y) φ := by
    by_cases h : residual α y φ ∈ s <;> simp [t,h]
  simp_rw [he]
  rw [observed,Measure.sum_apply _ hs,tsum_fintype,integral_finsetSum _
    (fun y _ => (hi y).indicator (ht y)),ENNReal.ofReal_sum_of_nonneg]
  · apply sum_congr rfl
    intro y _
    rw [Measure.map_apply (measurable_residual α y) hs,withDensity_apply _ (ht y),
      integral_indicator (ht y),ofReal_integral_eq_lintegral_ofReal (hi y).integrableOn
        (ae_of_all _ (like_nonneg _ _ _ _))]
  intro y _
  exact integral_nonneg (fun x => Set.indicator_nonneg (fun x _ => like_nonneg _ _ _ _ _) x)

lemma observed_eq (hl : 1≤L) (hq : 1≤q) (hn : 0<N) (hm : size L q ≤ N)
    (α : I → ℝ) :
    letI := noise_prob hl hq
    observed N L q α = Measure.pi (fun _ : I => noise L q) := by
  letI := noise_prob hl hq
  symm
  apply Measure.pi_eq
  intro s hs
  rw [observed_apply hl hq hn hm α (MeasurableSet.univ_pi hs)]
  let f (i : I) (x : ℝ) (j : Fin N) :=
    (s i).indicator (fun _ => (1:ℝ)) (wrap (Grover.grid N j-α i-x)) *
      Grover.prob N (size L q) (boxes L q) x (α i) j
  have ht (φ : I → ℝ) (y : I → Fin N) :
      (Set.univ.pi s).indicator (fun _ => (1:ℝ)) (residual α y φ) *
        likelihood L q α y φ = ∏ i, f i (φ i) (y i) := by
    unfold f
    rw [Finset.prod_mul_distrib]
    by_cases h : residual α y φ ∈ Set.univ.pi s
    · have he (i : I) : wrap (Grover.grid N (y i)-α i-φ i) ∈ s i := h i (Set.mem_univ _)
      simp [h,he,likelihood]
    simp only [Set.indicator_of_notMem h,zero_mul]
    simp only [Set.mem_univ_pi,not_forall] at h
    obtain ⟨i,hi⟩ := h
    unfold residual at hi
    rw [prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _),zero_mul]
  have hc (i : I) (j : Fin N) :
      Integrable (fun x => f i x j) phaseLaw := by
    have he : Continuous (fun x => Grover.prob N (size L q) (boxes L q) x (α i) j) := by
      unfold Grover.prob weight poly z;fun_prop
    have h1 := he.integrableOn_Icc (a:=0) (b:=2*π) (μ:=volume)
    have h2 : Integrable (fun x => Grover.prob N (size L q) (boxes L q) x (α i) j) phaseLaw :=
      (h1.mono_set Set.Ioc_subset_Icc_self).integrable.smul_measure ENNReal.ofReal_ne_top
    have heq : (fun x => f i x j) =
        ((fun x => wrap (Grover.grid N j-α i-x)) ⁻¹' s i).indicator
        (fun x => Grover.prob N (size L q) (boxes L q) x (α i) j) := by
      ext x;by_cases h : wrap (Grover.grid N j-α i-x) ∈ s i <;> simp [f,h]
    rw [heq]
    exact h2.indicator ((measurable_wrap.comp (measurable_const.sub measurable_id)) (hs i))
  have hv (i : I) : (∫ x, ∑ j, f i x j ∂phaseLaw) = (noise L q).real (s i) := by
    rw [integral_finsetSum _ (fun j _ => hc i j),← integral_indicator_one (hs i),
      ← wrapped hl hq hn (α i),Finset.sum_div,← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    rw [phaseLaw,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
      ← intervalIntegral.integral_of_le (by positivity),div_eq_inv_mul]
    rfl
  have hs1 (φ : I → ℝ) := Fintype.prod_sum (fun i j => f i (φ i) j)
  simp_rw [ht,← hs1]
  rw [integral_fintype_prod_eq_prod (fun i x => ∑ j, f i x j)]
  simp_rw [hv]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => measureReal_nonneg)]
  simp [Measure.real]
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
