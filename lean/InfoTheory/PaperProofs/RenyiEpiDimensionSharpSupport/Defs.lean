import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import InfoTheory.Core
import InfoTheory.Problems.RenyiEntropyPowerSharp
import InfoTheory.Known.Certificates.RenyiEntropyPowerSharp

/-!
# Core Definitions and Preliminaries for `renyi-epi-dimension-sharp`

Defines the Rényi entropy power `N_α`, general `d`-dimensional density convolution `convDensityD`,
ordinary Young's inequality (via Jensen's inequality), dilation invariance, the power-mean ratio
`R_β(f, g)`, the optimal fixed-dimensional constants `c_d(α)` and `β_d(α)`, the Ram–Sason / Li
scalar kernels `γ, h, D_a, K_α, c_RS, c_*(α, n), β_L(α)`, and tensorization monotonicity
(inner bounds of Proposition 2).
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

open InfoTheory InfoTheory.Problems.RenyiEntropyPowerSharp

/-- Euclidean norm squared on `Fin d → ℝ`. -/
def euclidNormSq {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i : Fin d, (x i) ^ 2

/-- Euclidean norm on `Fin d → ℝ`. -/
noncomputable def euclidNorm {d : ℕ} (x : Fin d → ℝ) : ℝ := Real.sqrt (euclidNormSq x)

lemma euclidNormSq_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ euclidNormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma euclidNorm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ euclidNorm x :=
  Real.sqrt_nonneg _

lemma euclidNorm_sq {d : ℕ} (x : Fin d → ℝ) : (euclidNorm x) ^ 2 = euclidNormSq x :=
  Real.sq_sqrt (euclidNormSq_nonneg x)

/-- Product of nonnegative reals raised to a real power `α`. -/
lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (α : ℝ) :
    (∏ i ∈ s, f i) ^ α = ∏ i ∈ s, (f i) ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Measurable shear equivalence `(x, y) ↦ (x - y, y)` on `ℝ^d × ℝ^d`. -/
def shearSubEquiv (d : ℕ) : ((Fin d → ℝ) × (Fin d → ℝ)) ≃ᵐ ((Fin d → ℝ) × (Fin d → ℝ)) where
  toFun p := (p.1 - p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd

lemma measurePreserving_shearSub (d : ℕ) :
    MeasurePreserving (shearSubEquiv d) (volume.prod volume) (volume.prod volume) := by
  classical
  refine ⟨(shearSubEquiv d).measurable, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply (shearSubEquiv d).measurable (hs.prod ht)]
  have hpre : (shearSubEquiv d) ⁻¹' (s ×ˢ t) = { p | p.2 ∈ t ∧ p.1 - p.2 ∈ s } := by
    ext p; simp [shearSubEquiv, and_comm]
  have hpre_meas : MeasurableSet { p : (Fin d → ℝ) × (Fin d → ℝ) | p.2 ∈ t ∧ p.1 - p.2 ∈ s } :=
    hpre ▸ (hs.prod ht).preimage (shearSubEquiv d).measurable
  rw [hpre, Measure.prod_apply_symm hpre_meas]
  have hslice : ∀ y : Fin d → ℝ,
      volume { x : Fin d → ℝ | y ∈ t ∧ x - y ∈ s } = if y ∈ t then volume s else 0 := fun y => by
    by_cases hy : y ∈ t
    · rw [if_pos hy]
      have hset : { x : Fin d → ℝ | y ∈ t ∧ x - y ∈ s } = (fun x => x - y) ⁻¹' s := by
        ext x; simp [hy]
      rw [hset]
      exact (measurePreserving_sub_right (volume : Measure (Fin d → ℝ)) y).measure_preimage
        hs.nullMeasurableSet
    · rw [if_neg hy]
      have hset : { x : Fin d → ℝ | y ∈ t ∧ x - y ∈ s } = ∅ := by ext x; simp [hy]
      rw [hset, measure_empty]
  have hind : (fun y : Fin d → ℝ => volume { x : Fin d → ℝ | y ∈ t ∧ x - y ∈ s }) =
      t.indicator (fun _ => volume s) := by
    funext y; rw [hslice y]; by_cases hy : y ∈ t <;> simp [hy]
  change (∫⁻ y : Fin d → ℝ, volume { x : Fin d → ℝ | y ∈ t ∧ x - y ∈ s } ∂volume) = volume s * volume t
  rw [hind, lintegral_indicator ht, setLIntegral_const, mul_comm]

/-- The `L^α`-integral `∫ f(x)^α dx` for a density `f` on `ℝ^d`. -/
noncomputable def renyiNormPow {d : ℕ} (α : ℝ) (f : Density d) : ℝ :=
  ∫ x : Fin d → ℝ, (f.pdf x) ^ α

/-- The `L^α`-norm `(∫ f(x)^α dx)^(1/α)` for a density `f` on `ℝ^d`. -/
noncomputable def renyiLAlpha {d : ℕ} (α : ℝ) (f : Density d) : ℝ :=
  (renyiNormPow α f) ^ (1 / α)

/-- Alias for `renyiEntropyPower α f = exp((2/d) h_α(f))`. -/
noncomputable abbrev renyiPower {d : ℕ} (α : ℝ) (f : Density d) : ℝ :=
  renyiEntropyPower α f

lemma renyiNormPow_nonneg {d : ℕ} (α : ℝ) (f : Density d) : 0 ≤ renyiNormPow α f :=
  integral_nonneg fun x => Real.rpow_nonneg (f.nonneg x) α

lemma renyiNormPow_pos {d : ℕ} {α : ℝ} (hα : 0 < α) {f : Density d}
    (hf : HasFiniteRenyiEntropy α f) : 0 < renyiNormPow α f := by
  by_contra hle
  push Not at hle
  have hzero : ∫ x : Fin d → ℝ, (f.pdf x) ^ α = 0 :=
    le_antisymm hle (renyiNormPow_nonneg α f)
  have hae : (fun x => (f.pdf x) ^ α) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (f.nonneg x) α) hf).mp hzero
  have hf_ae : f.pdf =ᵐ[volume] 0 := by
    filter_upwards [hae] with x hx
    change (f.pdf x) ^ α = 0 at hx
    exact (Real.rpow_eq_zero (f.nonneg x) hα.ne').mp hx
  have hint : ∫ x : Fin d → ℝ, f.pdf x = 0 := by
    rw [integral_congr_ae hf_ae]; simp
  linarith [f.integral_one]

lemma renyiPower_pos {d : ℕ} (α : ℝ) (f : Density d) : 0 < renyiPower α f :=
  Real.exp_pos _

lemma renyiPower_eq_rpow {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 1 < α) {f : Density d}
    (hf : HasFiniteRenyiEntropy α f) :
    renyiPower α f = (renyiNormPow α f) ^ (-(2 / ((d : ℝ) * (α - 1)))) := by
  have hpos : 0 < renyiNormPow α f := renyiNormPow_pos (by linarith) hf
  unfold renyiPower renyiEntropyPower renyiDiffEntropy
  rw [Real.rpow_def_of_pos hpos]
  congr 1
  change (2 / (d : ℝ)) * ((1 / (1 - α)) * Real.log (renyiNormPow α f)) =
    Real.log (renyiNormPow α f) * -(2 / ((d : ℝ) * (α - 1)))
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα1 : α - 1 ≠ 0 := by linarith
  have h1α : 1 - α ≠ 0 := by linarith
  field_simp
  ring

lemma renyiPower_eq_LAlpha_rpow {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 1 < α) {f : Density d}
    (hf : HasFiniteRenyiEntropy α f) :
    renyiPower α f = (renyiLAlpha α f) ^ (-(2 * α / ((d : ℝ) * (α - 1)))) := by
  have hpos : 0 < renyiNormPow α f := renyiNormPow_pos (by linarith) hf
  rw [renyiPower_eq_rpow hd hα hf, renyiLAlpha, ← Real.rpow_mul hpos.le]
  congr 1
  have hα0 : α ≠ 0 := by linarith
  field_simp

lemma renyiPower_antitone_of_normPow_le {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 1 < α)
    {f g : Density d} (hf : HasFiniteRenyiEntropy α f) (hg : HasFiniteRenyiEntropy α g)
    (hle : renyiNormPow α f ≤ renyiNormPow α g) :
    renyiPower α g ≤ renyiPower α f := by
  rw [renyiPower_eq_rpow hd hα hf, renyiPower_eq_rpow hd hα hg]
  have hpos_f : 0 < renyiNormPow α f := renyiNormPow_pos (by linarith) hf
  have hpos_g : 0 < renyiNormPow α g := renyiNormPow_pos (by linarith) hg
  have hexp : 0 < 2 / ((d : ℝ) * (α - 1)) := by positivity
  rw [Real.rpow_neg hpos_f.le, Real.rpow_neg hpos_g.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hpos_f _) (Real.rpow_le_rpow hpos_f.le hle hexp.le)

lemma renyiPower_congr_pdf {d : ℕ} {α : ℝ} {f g : Density d} (h : ∀ x, f.pdf x = g.pdf x) :
    renyiPower α f = renyiPower α g := by
  unfold renyiPower renyiEntropyPower renyiDiffEntropy
  have heq : (fun x => (f.pdf x) ^ α) = fun x => (g.pdf x) ^ α := funext fun x => by rw [h x]
  rw [heq]

/-- Convolution of two densities on `ℝ^d` as a `Density d`. -/
noncomputable def convDensityD {d : ℕ} (f g : Density d) : Density d where
  pdf := densityConv f g
  nonneg x := integral_nonneg fun y => mul_nonneg (f.nonneg y) (g.nonneg (x - y))
  integrable := by
    have hbase : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => f.pdf p.2 * g.pdf p.1)
        (volume.prod volume) := by
      simpa [mul_comm] using g.integrable.mul_prod f.integrable
    have hprod : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => f.pdf p.2 * g.pdf (p.1 - p.2))
        (volume.prod volume) :=
      ((measurePreserving_shearSub d).integrable_comp_emb (shearSubEquiv d).measurableEmbedding).mpr hbase
    exact hprod.integral_prod_left
  integral_one := by
    have hbase : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => f.pdf p.2 * g.pdf p.1)
        (volume.prod volume) := by
      simpa [mul_comm] using g.integrable.mul_prod f.integrable
    have hprod : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => f.pdf p.2 * g.pdf (p.1 - p.2))
        (volume.prod volume) :=
      ((measurePreserving_shearSub d).integrable_comp_emb (shearSubEquiv d).measurableEmbedding).mpr hbase
    change ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ, f.pdf y * g.pdf (x - y) = 1
    rw [integral_integral_swap hprod]
    have hinner : ∀ y : Fin d → ℝ, (∫ x : Fin d → ℝ, f.pdf y * g.pdf (x - y)) = f.pdf y := fun y => by
      rw [integral_const_mul, integral_sub_right_eq_self g.pdf y, g.integral_one, mul_one]
    simp_rw [hinner, f.integral_one]

lemma convDensityD_comm {d : ℕ} (f g : Density d) (x : Fin d → ℝ) :
    (convDensityD f g).pdf x = (convDensityD g f).pdf x := by
  change (∫ y : Fin d → ℝ, f.pdf y * g.pdf (x - y)) = ∫ y : Fin d → ℝ, g.pdf y * f.pdf (x - y)
  have h := integral_sub_left_eq_self (fun y : Fin d → ℝ => g.pdf y * f.pdf (x - y)) volume x
  rw [← h]
  congr 1; funext y
  rw [sub_sub_cancel, mul_comm]

/-- Ordinary Young's inequality for densities via Jensen's inequality:
`∫ (f * g)^α ≤ ∫ g^α` whenever `α > 1` and `g ∈ L^α`. -/
theorem hasFiniteRenyiEntropy_conv_right {d : ℕ} {α : ℝ} (hα : 1 < α)
    (f g : Density d) (hg : HasFiniteRenyiEntropy α g) :
    HasFiniteRenyiEntropy α (convDensityD f g) ∧
      renyiNormPow α (convDensityD f g) ≤ renyiNormPow α g := by
  have hbase : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => f.pdf p.2 * (g.pdf p.1) ^ α)
      (volume.prod volume) := by
    simpa [mul_comm] using hg.mul_prod f.integrable
  have hprod : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => f.pdf p.2 * (g.pdf (p.1 - p.2)) ^ α)
      (volume.prod volume) :=
    ((measurePreserving_shearSub d).integrable_comp_emb (shearSubEquiv d).measurableEmbedding).mpr hbase
  have hdom_int : Integrable (fun x : Fin d → ℝ => ∫ y : Fin d → ℝ, f.pdf y * (g.pdf (x - y)) ^ α) volume :=
    hprod.integral_prod_left
  have hdom_val : (∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ, f.pdf y * (g.pdf (x - y)) ^ α) = renyiNormPow α g := by
    rw [integral_integral_swap hprod]
    have hinner : ∀ y : Fin d → ℝ, (∫ x : Fin d → ℝ, f.pdf y * (g.pdf (x - y)) ^ α) = f.pdf y * renyiNormPow α g :=
      fun y => by
        rw [integral_const_mul]
        congr 1
        exact integral_sub_right_eq_self (fun z => (g.pdf z) ^ α) y
    simp_rw [hinner, integral_mul_const, f.integral_one, one_mul]
  have hae_int : ∀ᵐ x : Fin d → ℝ ∂volume,
      Integrable (fun y => f.pdf y * (g.pdf (x - y)) ^ α) volume ∧
      Integrable (fun y => f.pdf y * g.pdf (x - y)) volume := by
    have h1 := hprod.prod_right_ae
    have hb1 : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => f.pdf p.2 * g.pdf p.1)
        (volume.prod volume) := by simpa [mul_comm] using g.integrable.mul_prod f.integrable
    have hprod1 : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => f.pdf p.2 * g.pdf (p.1 - p.2))
        (volume.prod volume) :=
      ((measurePreserving_shearSub d).integrable_comp_emb (shearSubEquiv d).measurableEmbedding).mpr hb1
    have h2 := hprod1.prod_right_ae
    filter_upwards [h1, h2] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  have hpt : ∀ᵐ x : Fin d → ℝ ∂volume,
      ((convDensityD f g).pdf x) ^ α ≤ ∫ y : Fin d → ℝ, f.pdf y * (g.pdf (x - y)) ^ α := by
    filter_upwards [hae_int] with x ⟨hxα, hx1⟩
    set A := (convDensityD f g).pdf x
    have hA_nn : 0 ≤ A := (convDensityD f g).nonneg x
    rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
    · rw [← hA0, Real.zero_rpow (by linarith)]
      exact integral_nonneg fun y => mul_nonneg (f.nonneg y) (Real.rpow_nonneg (g.nonneg _) α)
    · have htang : ∀ t : ℝ, 0 ≤ t →
          A ^ α + α * A ^ (α - 1) * (t - A) ≤ t ^ α := fun t ht => by
        have hy := Real.geom_mean_le_arith_mean2_weighted
          (show (0 : ℝ) ≤ 1 / α by positivity)
          (show (0 : ℝ) ≤ 1 - 1 / α by rw [sub_nonneg]; exact (div_le_one (by linarith)).mpr hα.le)
          (show (0 : ℝ) ≤ (t / A) ^ α by positivity) (show (0 : ℝ) ≤ 1 by norm_num) (by ring)
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith : α ≠ 0),
          Real.rpow_one, Real.one_rpow, mul_one] at hy
        have hy' := mul_le_mul_of_nonneg_left hy (show 0 ≤ α * A ^ α by positivity)
        have hdiv : (t / A) ^ α = t ^ α / A ^ α := Real.div_rpow ht hA_nn α
        have hAα_pos : 0 < A ^ α := Real.rpow_pos_of_pos hA_pos α
        have hAα1 : A ^ (α - 1) * A = A ^ α := by
          rw [← Real.rpow_add_one hA_pos.ne', sub_add_cancel]
        rw [hdiv] at hy'
        have hlhs : α * A ^ α * (t / A) = α * A ^ (α - 1) * t := by
          rw [← hAα1]; field_simp [hA_pos.ne']
        have hrhs : α * A ^ α * (1 / α * (t ^ α / A ^ α) + (1 - 1 / α) * 1) =
            t ^ α + (α - 1) * A ^ α := by
          field_simp [hAα_pos.ne', (by linarith : α ≠ 0)]
        rw [hlhs, hrhs] at hy'
        have hAterm : α * A ^ (α - 1) * A = α * A ^ α := by rw [mul_assoc, hAα1]
        linarith
      have hlin : Integrable (fun y => f.pdf y * (A ^ α + α * A ^ (α - 1) * (g.pdf (x - y) - A))) volume := by
        have heq : (fun y => f.pdf y * (A ^ α + α * A ^ (α - 1) * (g.pdf (x - y) - A))) =
            fun y => (A ^ α - α * A ^ (α - 1) * A) * f.pdf y + (α * A ^ (α - 1)) * (f.pdf y * g.pdf (x - y)) := by
          funext y; ring
        rw [heq]
        exact (f.integrable.const_mul _).add (hx1.const_mul _)
      have hle := integral_mono hlin hxα fun y =>
        mul_le_mul_of_nonneg_left (htang (g.pdf (x - y)) (g.nonneg _)) (f.nonneg y)
      have heq_int : (∫ y : Fin d → ℝ, f.pdf y * (A ^ α + α * A ^ (α - 1) * (g.pdf (x - y) - A))) = A ^ α := by
        have heq : (fun y => f.pdf y * (A ^ α + α * A ^ (α - 1) * (g.pdf (x - y) - A))) =
            fun y => (A ^ α - α * A ^ (α - 1) * A) * f.pdf y + (α * A ^ (α - 1)) * (f.pdf y * g.pdf (x - y)) := by
          funext y; ring
        rw [heq, integral_add (f.integrable.const_mul _) (hx1.const_mul _),
          integral_const_mul, integral_const_mul, f.integral_one]
        change (A ^ α - α * A ^ (α - 1) * A) * 1 + α * A ^ (α - 1) * A = A ^ α
        ring
      rwa [heq_int] at hle
  have hmeas_conv : AEStronglyMeasurable (fun x : Fin d → ℝ => ((convDensityD f g).pdf x) ^ α) volume :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ α)).comp_aestronglyMeasurable
      (convDensityD f g).integrable.aestronglyMeasurable
  have hint_conv : HasFiniteRenyiEntropy α (convDensityD f g) := by
    refine hdom_int.mono' hmeas_conv ?_
    filter_upwards [hpt] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ((convDensityD f g).nonneg x) α)]
    exact hx
  refine ⟨hint_conv, ?_⟩
  rw [← hdom_val]
  exact integral_mono_ae hint_conv hdom_int hpt

theorem hasFiniteRenyiEntropy_conv {d : ℕ} {α : ℝ} (hα : 1 < α)
    {f g : Density d} (hf : HasFiniteRenyiEntropy α f) (hg : HasFiniteRenyiEntropy α g) :
    HasFiniteRenyiEntropy α (convDensityD f g) ∧
      renyiNormPow α (convDensityD f g) ≤ min (renyiNormPow α f) (renyiNormPow α g) := by
  obtain ⟨h1, hle_g⟩ := hasFiniteRenyiEntropy_conv_right hα f g hg
  obtain ⟨_, hle_f⟩ := hasFiniteRenyiEntropy_conv_right hα g f hf
  have hcomm_norm : renyiNormPow α (convDensityD f g) = renyiNormPow α (convDensityD g f) := by
    unfold renyiNormPow; congr 1; funext x; rw [convDensityD_comm]
  exact ⟨h1, le_min (hcomm_norm ▸ hle_f) hle_g⟩

theorem renyiPower_conv_ge_max {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 1 < α)
    {f g : Density d} (hf : HasFiniteRenyiEntropy α f) (hg : HasFiniteRenyiEntropy α g) :
    max (renyiPower α f) (renyiPower α g) ≤ renyiPower α (convDensityD f g) := by
  obtain ⟨hfg, hmin⟩ := hasFiniteRenyiEntropy_conv hα hf hg
  exact max_le
    (renyiPower_antitone_of_normPow_le hd hα hfg hf (hmin.trans (min_le_left _ _)))
    (renyiPower_antitone_of_normPow_le hd hα hfg hg (hmin.trans (min_le_right _ _)))

/-- Dilation `f_σ(x) = σ^{-d} f(x / σ)` of a density on `ℝ^d`. -/
noncomputable def dilateDensity {d : ℕ} (σ : ℝ) (hσ : 0 < σ) (f : Density d) : Density d where
  pdf x := σ ^ (-(d : ℤ)) * f.pdf (fun i => x i / σ)
  nonneg x := mul_nonneg (zpow_nonneg hσ.le _) (f.nonneg _)
  integrable := by
    have hcomp := (f.integrable).comp_smul (show σ⁻¹ ≠ 0 by positivity)
    have heq : (fun x : Fin d → ℝ => σ ^ (-(d : ℤ)) * f.pdf (fun i => x i / σ)) =
        fun x => σ ^ (-(d : ℤ)) * f.pdf (σ⁻¹ • x) := by
      funext x; congr 2; funext i; simp [div_eq_inv_mul]
    rw [heq]
    exact hcomp.const_mul _
  integral_one := by
    have heq : (fun x : Fin d → ℝ => σ ^ (-(d : ℤ)) * f.pdf (fun i => x i / σ)) =
        fun x => σ ^ (-(d : ℤ)) * f.pdf (σ⁻¹ • x) := by
      funext x; congr 2; funext i; simp [div_eq_inv_mul]
    rw [heq, integral_const_mul, Measure.integral_comp_smul volume f.pdf σ⁻¹]
    simp only [Module.finrank_pi, Fintype.card_fin, inv_pow, inv_inv,
      abs_of_pos (pow_pos hσ d), smul_eq_mul,
      f.integral_one, mul_one, zpow_neg, zpow_natCast]
    exact inv_mul_cancel₀ (pow_pos hσ d).ne'

lemma hasFiniteRenyiEntropy_dilate {d : ℕ} {α : ℝ} (σ : ℝ) (hσ : 0 < σ) {f : Density d}
    (hf : HasFiniteRenyiEntropy α f) : HasFiniteRenyiEntropy α (dilateDensity σ hσ f) := by
  have heq : (fun x : Fin d → ℝ => ((dilateDensity σ hσ f).pdf x) ^ α) =
      fun x => (σ ^ (-(d : ℤ))) ^ α * (f.pdf (σ⁻¹ • x)) ^ α := by
    funext x
    change (σ ^ (-(d : ℤ)) * f.pdf (fun i => x i / σ)) ^ α = _
    rw [Real.mul_rpow (zpow_nonneg hσ.le _) (f.nonneg _)]
    have harg : (fun i => x i / σ) = σ⁻¹ • x := by funext i; simp [div_eq_inv_mul]
    rw [harg]
  unfold HasFiniteRenyiEntropy
  rw [heq]
  exact (hf.comp_smul (show σ⁻¹ ≠ 0 by positivity)).const_mul _

lemma renyiNormPow_dilate {d : ℕ} {α : ℝ} (σ : ℝ) (hσ : 0 < σ) (f : Density d) :
    renyiNormPow α (dilateDensity σ hσ f) = σ ^ ((d : ℝ) * (1 - α)) * renyiNormPow α f := by
  have heq : (fun x : Fin d → ℝ => ((dilateDensity σ hσ f).pdf x) ^ α) =
      fun x => (σ ^ (-(d : ℤ))) ^ α * (f.pdf (σ⁻¹ • x)) ^ α := by
    funext x
    change (σ ^ (-(d : ℤ)) * f.pdf (fun i => x i / σ)) ^ α = _
    rw [Real.mul_rpow (zpow_nonneg hσ.le _) (f.nonneg _)]
    have harg : (fun i => x i / σ) = σ⁻¹ • x := by funext i; simp [div_eq_inv_mul]
    rw [harg]
  unfold renyiNormPow
  rw [heq, integral_const_mul, Measure.integral_comp_smul volume (fun x => (f.pdf x) ^ α) σ⁻¹]
  simp only [Module.finrank_pi, Fintype.card_fin, inv_pow, inv_inv,
    abs_of_pos (pow_pos hσ d), smul_eq_mul, ← mul_assoc]
  congr 1
  rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast σ d, ← Real.rpow_neg hσ.le,
    ← Real.rpow_mul hσ.le, ← Real.rpow_add hσ]
  congr 1; ring

lemma renyiPower_dilate {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 1 < α) (σ : ℝ) (hσ : 0 < σ)
    {f : Density d} (hf : HasFiniteRenyiEntropy α f) :
    renyiPower α (dilateDensity σ hσ f) = σ ^ 2 * renyiPower α f := by
  have hfd := hasFiniteRenyiEntropy_dilate (α := α) σ hσ hf
  rw [renyiPower_eq_rpow hd hα hfd, renyiPower_eq_rpow hd hα hf, renyiNormPow_dilate σ hσ f,
    Real.mul_rpow (Real.rpow_nonneg hσ.le _) (renyiNormPow_nonneg α f), ← Real.rpow_mul hσ.le]
  congr 1
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα1 : α - 1 ≠ 0 := by linarith
  have hexp : (d : ℝ) * (1 - α) * -(2 / ((d : ℝ) * (α - 1))) = 2 := by field_simp; ring
  rw [hexp, Real.rpow_two]

lemma convDensityD_dilate {d : ℕ} (σ : ℝ) (hσ : 0 < σ) (f g : Density d) (x : Fin d → ℝ) :
    (convDensityD (dilateDensity σ hσ f) (dilateDensity σ hσ g)).pdf x =
      (dilateDensity σ hσ (convDensityD f g)).pdf x := by
  change (∫ y : Fin d → ℝ, (σ ^ (-(d : ℤ)) * f.pdf (fun i => y i / σ)) *
      (σ ^ (-(d : ℤ)) * g.pdf (fun i => (x - y) i / σ))) =
    σ ^ (-(d : ℤ)) * ∫ u : Fin d → ℝ, f.pdf u * g.pdf ((fun i => x i / σ) - u)
  have heq : (fun y : Fin d → ℝ => (σ ^ (-(d : ℤ)) * f.pdf (fun i => y i / σ)) *
      (σ ^ (-(d : ℤ)) * g.pdf (fun i => (x - y) i / σ))) =
      fun y => (σ ^ (-(d : ℤ)) * σ ^ (-(d : ℤ))) *
        ((fun u => f.pdf u * g.pdf ((fun i => x i / σ) - u)) (σ⁻¹ • y)) := by
    funext y
    have h1 : (fun i => y i / σ) = σ⁻¹ • y := by funext i; simp [div_eq_inv_mul]
    have h2 : (fun i => (x - y) i / σ) = (fun i => x i / σ) - σ⁻¹ • y := by
      funext i; simp [Pi.sub_apply, div_eq_inv_mul, sub_div, mul_sub]
    rw [h1, h2]; ring
  rw [heq, integral_const_mul,
    Measure.integral_comp_smul volume (fun u => f.pdf u * g.pdf ((fun i => x i / σ) - u)) σ⁻¹]
  simp only [Module.finrank_pi, Fintype.card_fin, inv_pow, inv_inv,
    abs_of_pos (pow_pos hσ d), smul_eq_mul,
    ← mul_assoc, zpow_neg, zpow_natCast]
  congr 1
  field_simp [(pow_pos hσ d).ne']

/-- Power mean `P_β(A, B) = (A^β + B^β)^(1/β)`. -/
noncomputable def powerMean (β A B : ℝ) : ℝ :=
  (A ^ β + B ^ β) ^ (1 / β)

lemma powerMean_pos {β A B : ℝ} (hA : 0 < A) (hB : 0 < B) : 0 < powerMean β A B :=
  Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos hA β) (Real.rpow_pos_of_pos hB β)) _

lemma powerMean_one {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : powerMean 1 A B = A + B := by
  unfold powerMean; simp

lemma powerMean_comm (β A B : ℝ) : powerMean β A B = powerMean β B A := by
  unfold powerMean; rw [add_comm]

lemma powerMean_mul_left {β c A B : ℝ} (hβ : β ≠ 0) (hc : 0 < c) (hA : 0 < A) (hB : 0 < B) :
    powerMean β (c * A) (c * B) = c * powerMean β A B := by
  unfold powerMean
  rw [Real.mul_rpow hc.le hA.le, Real.mul_rpow hc.le hB.le, ← mul_add,
    Real.mul_rpow (Real.rpow_nonneg hc.le β) (add_nonneg (Real.rpow_nonneg hA.le β) (Real.rpow_nonneg hB.le β)),
    ← Real.rpow_mul hc.le, mul_one_div_cancel hβ, Real.rpow_one]

lemma powerMean_strictAnti_beta {A B β1 β2 : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hβ1 : 0 < β1) (hlt : β1 < β2) :
    powerMean β2 A B < powerMean β1 A B := by
  have hβ2 : 0 < β2 := hβ1.trans hlt
  have hS : 0 < A ^ β1 + B ^ β1 := add_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)
  set x := A ^ β1 / (A ^ β1 + B ^ β1)
  set y := B ^ β1 / (A ^ β1 + B ^ β1)
  have hx0 : 0 < x := div_pos (Real.rpow_pos_of_pos hA _) hS
  have hy0 : 0 < y := div_pos (Real.rpow_pos_of_pos hB _) hS
  have hxy : x + y = 1 := by dsimp only [x, y]; rw [← add_div, div_self hS.ne']
  have hx1 : x < 1 := by linarith
  have hy1 : y < 1 := by linarith
  have hq : 1 < β2 / β1 := (one_lt_div hβ1).mpr hlt
  have hxpow : x ^ (β2 / β1) < x := by
    have h1 := Real.rpow_lt_rpow_of_exponent_gt hx0 hx1 hq
    rwa [Real.rpow_one] at h1
  have hypow : y ^ (β2 / β1) < y := by
    have h1 := Real.rpow_lt_rpow_of_exponent_gt hy0 hy1 hq
    rwa [Real.rpow_one] at h1
  have hsum_lt : x ^ (β2 / β1) + y ^ (β2 / β1) < 1 := by linarith
  have hsum_eq : x ^ (β2 / β1) + y ^ (β2 / β1) =
      (A ^ β2 + B ^ β2) / (A ^ β1 + B ^ β1) ^ (β2 / β1) := by
    dsimp only [x, y]
    rw [Real.div_rpow (Real.rpow_nonneg hA.le _) hS.le,
      Real.div_rpow (Real.rpow_nonneg hB.le _) hS.le, ← add_div,
      ← Real.rpow_mul hA.le, ← Real.rpow_mul hB.le, mul_div_cancel₀ _ hβ1.ne']
  rw [hsum_eq, div_lt_one (Real.rpow_pos_of_pos hS _)] at hsum_lt
  have hfin := Real.rpow_lt_rpow (add_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hB.le _))
    hsum_lt (show 0 < 1 / β2 by positivity)
  rw [← Real.rpow_mul hS.le] at hfin
  have hexp : β2 / β1 * (1 / β2) = 1 / β1 := by field_simp [hβ1.ne', hβ2.ne']
  rw [hexp] at hfin
  exact hfin

/-- The normalized R-EPI ratio `R_β(f, g) = N_α(f * g) / P_β(N_α(f), N_α(g))`. -/
noncomputable def repiRatio {d : ℕ} (α β : ℝ) (f g : Density d) : ℝ :=
  renyiPower α (convDensityD f g) / powerMean β (renyiPower α f) (renyiPower α g)

lemma repiRatio_pos {d : ℕ} (α β : ℝ) (f g : Density d) : 0 < repiRatio α β f g :=
  div_pos (renyiPower_pos α _) (powerMean_pos (renyiPower_pos α f) (renyiPower_pos α g))

lemma repiRatio_comm {d : ℕ} (α β : ℝ) (f g : Density d) :
    repiRatio α β f g = repiRatio α β g f := by
  unfold repiRatio
  rw [powerMean_comm, renyiPower_congr_pdf (convDensityD_comm f g)]

lemma repiRatio_dilate {d : ℕ} (hd : 1 ≤ d) {α β : ℝ} (hα : 1 < α) (hβ : β ≠ 0)
    (σ : ℝ) (hσ : 0 < σ) {f g : Density d}
    (hf : HasFiniteRenyiEntropy α f) (hg : HasFiniteRenyiEntropy α g) :
    repiRatio α β (dilateDensity σ hσ f) (dilateDensity σ hσ g) = repiRatio α β f g := by
  have hfg := (hasFiniteRenyiEntropy_conv hα hf hg).1
  unfold repiRatio
  rw [renyiPower_congr_pdf (convDensityD_dilate σ hσ f g),
    renyiPower_dilate hd hα σ hσ hfg, renyiPower_dilate hd hα σ hσ hf,
    renyiPower_dilate hd hα σ hσ hg,
    powerMean_mul_left hβ (sq_pos_of_pos hσ) (renyiPower_pos α f) (renyiPower_pos α g),
    mul_div_mul_left _ _ (sq_pos_of_pos hσ).ne']

lemma repiRatio_one_ge_half {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 1 < α)
    {f g : Density d} (hf : HasFiniteRenyiEntropy α f) (hg : HasFiniteRenyiEntropy α g) :
    (1 / 2 : ℝ) ≤ repiRatio α 1 f g := by
  unfold repiRatio
  rw [powerMean_one (renyiPower_pos α f).le (renyiPower_pos α g).le]
  have hmax := renyiPower_conv_ge_max hd hα hf hg
  have hpos : 0 < renyiPower α f + renyiPower α g := add_pos (renyiPower_pos α f) (renyiPower_pos α g)
  rw [div_le_div_iff₀ (by norm_num) hpos]
  linarith [le_max_left (renyiPower α f) (renyiPower α g), le_max_right (renyiPower α f) (renyiPower α g)]

/-- `n`-summand Ram–Sason constant `c_*(α, n)`. -/
noncomputable def cStarN (α : ℝ) (n : ℕ) : ℝ :=
  α ^ (1 / (α - 1)) * (1 - (α - 1) / ((n : ℝ) * α)) ^ ((n : ℝ) * α / (α - 1) - 1)

/-- Two-summand Ram–Sason constant `c_*(α) = sharpRenyiConst α`. -/
noncomputable abbrev cStar (α : ℝ) : ℝ := sharpRenyiConst α

lemma cStar_eq_cStarN_two {α : ℝ} (hα : 1 < α) : cStar α = cStarN α 2 := by
  unfold cStar
  rw [InfoTheory.Known.Certificates.RenyiEntropyPowerSharp.sharpRenyiConst_eq_ramSason' hα]
  unfold cStarN
  have hα0 : α ≠ 0 := by linarith
  have hα1 : α - 1 ≠ 0 := by linarith
  congr 2
  · push_cast; field_simp
  · push_cast; field_simp

/-- Li's dimension-free power-sum exponent `β_L(α) = ln 2 / ln(2 c_*(α))`. -/
noncomputable def betaL (α : ℝ) : ℝ :=
  Real.log 2 / Real.log (2 * cStar α)

/-- Auxiliary strictly convex function `γ(u) = ((1 - a u)/a) ln(1 - a u)` where `a = 1 - 1/α`. -/
noncomputable def gammaAux (α u : ℝ) : ℝ :=
  let a := 1 - 1 / α
  ((1 - a * u) / a) * Real.log (1 - a * u)

/-- Binary entropy `h(λ) = -λ ln λ - (1 - λ) ln(1 - λ)`. -/
noncomputable def binEnt (lam : ℝ) : ℝ :=
  -lam * Real.log lam - (1 - lam) * Real.log (1 - lam)

/-- Divergence-like defect `D_a(λ) = γ(0) + γ(1) - γ(λ) - γ(1 - λ)`. -/
noncomputable def defectD (α lam : ℝ) : ℝ :=
  gammaAux α 0 + gammaAux α 1 - gammaAux α lam - gammaAux α (1 - lam)

/-- Multiplicative Young–Hölder kernel `K_α(λ) = exp(h(λ) - D_a(λ))`. -/
noncomputable def kernelK (α lam : ℝ) : ℝ :=
  Real.exp (binEnt lam - defectD α lam)

/-- Ram–Sason ratio-dependent constant `c_RS(α, t) = sup_{λ ∈ (0,1)} K_α(λ) t^{1-λ} / (1 + t)`. -/
noncomputable def cRS (α t : ℝ) : ℝ :=
  sSup { y : ℝ | ∃ lam ∈ Ioo (0 : ℝ) 1, y = kernelK α lam * t ^ (1 - lam) / (1 + t) }

/-- Optimal fixed-dimensional unrestricted linear R-EPI constant `c_d(α)`. -/
noncomputable def optLinearConst (d : ℕ) (α : ℝ) : ℝ :=
  sInf { y : ℝ | ∃ (f g : Density d),
    HasFiniteRenyiEntropy α f ∧ HasFiniteRenyiEntropy α g ∧ y = repiRatio α 1 f g }

/-- Optimal fixed-dimensional power-sum R-EPI exponent `β_d(α)`. -/
noncomputable def optPowerExp (d : ℕ) (α : ℝ) : ℝ :=
  sInf { β : ℝ | 0 < β ∧ ∀ (f g : Density d),
    HasFiniteRenyiEntropy α f → HasFiniteRenyiEntropy α g → 1 ≤ repiRatio α β f g }

/-- Measurable equivalence `(Fin (k * d) → ℝ) ≃ᵐ (Fin k → Fin d → ℝ)` preserving Lebesgue volume. -/
def blockSplitEquiv (k d : ℕ) : (Fin (k * d) → ℝ) ≃ᵐ (Fin k → Fin d → ℝ) where
  toFun x j i := x (finProdFinEquiv (j, i))
  invFun y p := y (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  left_inv x := by funext p; exact congrArg x (finProdFinEquiv.apply_symm_apply p)
  right_inv y := by funext j i; simp
  measurable_toFun :=
    measurable_pi_iff.mpr fun j =>
      measurable_pi_iff.mpr fun i => measurable_pi_apply (finProdFinEquiv (j, i))
  measurable_invFun :=
    measurable_pi_iff.mpr fun p =>
      (measurable_pi_apply (finProdFinEquiv.symm p).2).comp
        (measurable_pi_apply (finProdFinEquiv.symm p).1)

lemma measurePreserving_blockSplit (k d : ℕ) :
    MeasurePreserving (blockSplitEquiv k d)
      (volume : Measure (Fin (k * d) → ℝ))
      (Measure.pi fun _ : Fin k => (volume : Measure (Fin d → ℝ))) := by
  refine ⟨(blockSplitEquiv k d).measurable, ?_⟩
  change Measure.map (blockSplitEquiv k d) (Measure.pi fun _ : Fin (k * d) => (volume : Measure ℝ)) =
    Measure.pi fun _ : Fin k => (Measure.pi fun _ : Fin d => (volume : Measure ℝ))
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hinv : Measure.map (blockSplitEquiv k d).symm
      (Measure.pi fun _ : Fin k => (Measure.pi fun _ : Fin d => (volume : Measure ℝ))) =
      Measure.pi fun _ : Fin (k * d) => (volume : Measure ℝ) := by
    symm
    refine Measure.pi_eq fun t ht => ?_
    rw [Measure.map_apply (blockSplitEquiv k d).symm.measurable (MeasurableSet.univ_pi ht)]
    have hpre : (blockSplitEquiv k d).symm ⁻¹' Set.univ.pi t =
        Set.univ.pi fun j : Fin k => Set.univ.pi fun i : Fin d => t (finProdFinEquiv (j, i)) := by
      ext y; simp only [Set.mem_preimage, Set.mem_univ_pi, blockSplitEquiv, MeasurableEquiv.symm_mk,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      constructor
      · intro h j i
        have hj := h (finProdFinEquiv (j, i))
        change y (finProdFinEquiv.symm (finProdFinEquiv (j, i))).1
            (finProdFinEquiv.symm (finProdFinEquiv (j, i))).2 ∈ t (finProdFinEquiv (j, i)) at hj
        rwa [finProdFinEquiv.symm_apply_apply] at hj
      · intro h p
        have hp := h (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
        rwa [finProdFinEquiv.apply_symm_apply] at hp
    rw [hpre, Measure.pi_pi]
    have hinner : ∀ j : Fin k,
        (Measure.pi fun _ : Fin d => (volume : Measure ℝ))
          (Set.univ.pi fun i : Fin d => t (finProdFinEquiv (j, i))) =
        ∏ i : Fin d, volume (t (finProdFinEquiv (j, i))) := fun j => Measure.pi_pi _ _
    simp_rw [hinner]
    rw [← Fintype.prod_prod_type', ← Equiv.prod_comp finProdFinEquiv (fun p => volume (t p))]
  rw [← hinv, Measure.map_map (blockSplitEquiv k d).measurable (blockSplitEquiv k d).symm.measurable]
  have hid : (blockSplitEquiv k d) ∘ (blockSplitEquiv k d).symm = id := funext (blockSplitEquiv k d).right_inv
  rw [hid, Measure.map_id]
  exact Measure.pi_pi _ _

/-- The `k`-fold tensor product density `f^{⊗k}` on `ℝ^{k * d}`. -/
noncomputable def tensorDensity {d : ℕ} (k : ℕ) (f : Density d) : Density (k * d) where
  pdf x := ∏ j : Fin k, f.pdf (blockSplitEquiv k d x j)
  nonneg x := Finset.prod_nonneg fun _ _ => f.nonneg _
  integrable := by
    let g : (Fin k → Fin d → ℝ) → ℝ := fun y => ∏ j : Fin k, f.pdf (y j)
    have hbase : Integrable g (Measure.pi fun _ : Fin k => (volume : Measure (Fin d → ℝ))) :=
      Integrable.fintype_prod (f := fun _ : Fin k => f.pdf) (fun _ : Fin k => f.integrable)
    exact ((measurePreserving_blockSplit k d).integrable_comp_emb (g := g)
      (blockSplitEquiv k d).measurableEmbedding).mpr hbase
  integral_one := by
    have h1 := (measurePreserving_blockSplit k d).integral_comp'
      (f := blockSplitEquiv k d) (g := fun y : Fin k → Fin d → ℝ => ∏ j : Fin k, f.pdf (y j))
    change (∫ x : Fin (k * d) → ℝ, ∏ j : Fin k, f.pdf (blockSplitEquiv k d x j)) = 1
    rw [h1]
    change (∫ y : Fin k → Fin d → ℝ, ∏ j : Fin k, f.pdf (y j)
      ∂(Measure.pi fun _ : Fin k => (volume : Measure (Fin d → ℝ)))) = 1
    rw [MeasureTheory.integral_fintype_prod_eq_prod]
    simp [f.integral_one]

lemma hasFiniteRenyiEntropy_tensor {d k : ℕ} {α : ℝ} {f : Density d}
    (hf : HasFiniteRenyiEntropy α f) : HasFiniteRenyiEntropy α (tensorDensity k f) := by
  have heq : (fun x : Fin (k * d) → ℝ => ((tensorDensity k f).pdf x) ^ α) =
      fun x => ∏ j : Fin k, (f.pdf (blockSplitEquiv k d x j)) ^ α := by
    funext x
    change (∏ j : Fin k, f.pdf (blockSplitEquiv k d x j)) ^ α = _
    exact finset_prod_rpow (Finset.univ : Finset (Fin k)) (fun j => f.pdf (blockSplitEquiv k d x j))
      (fun j _ => f.nonneg _) α
  unfold HasFiniteRenyiEntropy; rw [heq]
  let g : (Fin k → Fin d → ℝ) → ℝ := fun y => ∏ j : Fin k, (f.pdf (y j)) ^ α
  have hbase : Integrable g (Measure.pi fun _ : Fin k => (volume : Measure (Fin d → ℝ))) :=
    Integrable.fintype_prod (f := fun _ : Fin k => fun z => (f.pdf z) ^ α) (fun _ : Fin k => hf)
  exact ((measurePreserving_blockSplit k d).integrable_comp_emb (g := g)
    (blockSplitEquiv k d).measurableEmbedding).mpr hbase

lemma renyiNormPow_tensor {d k : ℕ} {α : ℝ} (f : Density d) :
    renyiNormPow α (tensorDensity k f) = (renyiNormPow α f) ^ k := by
  have heq : (fun x : Fin (k * d) → ℝ => ((tensorDensity k f).pdf x) ^ α) =
      fun x => ∏ j : Fin k, (f.pdf (blockSplitEquiv k d x j)) ^ α := by
    funext x
    change (∏ j : Fin k, f.pdf (blockSplitEquiv k d x j)) ^ α = _
    exact finset_prod_rpow (Finset.univ : Finset (Fin k)) (fun j => f.pdf (blockSplitEquiv k d x j))
      (fun j _ => f.nonneg _) α
  unfold renyiNormPow; rw [heq]
  rw [(measurePreserving_blockSplit k d).integral_comp' (f := blockSplitEquiv k d)
    (g := fun y : Fin k → Fin d → ℝ => ∏ j : Fin k, (f.pdf (y j)) ^ α)]
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun (_ : Fin k) (z : Fin d → ℝ) => (f.pdf z) ^ α)]
  simp

lemma renyiPower_tensor {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) {α : ℝ} (hα : 1 < α)
    {f : Density d} (hf : HasFiniteRenyiEntropy α f) :
    renyiPower α (tensorDensity k f) = renyiPower α f := by
  have hkd : 1 ≤ k * d := Nat.mul_pos hk hd
  rw [renyiPower_eq_rpow hkd hα (hasFiniteRenyiEntropy_tensor hf),
    renyiPower_eq_rpow hd hα hf, renyiNormPow_tensor,
    ← Real.rpow_natCast (renyiNormPow α f) k,
    ← Real.rpow_mul (renyiNormPow_nonneg α f)]
  congr 1
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα1 : α - 1 ≠ 0 := by linarith
  push_cast; field_simp

lemma convDensityD_tensor {d k : ℕ} (f g : Density d) (x : Fin (k * d) → ℝ) :
    (convDensityD (tensorDensity k f) (tensorDensity k g)).pdf x =
      (tensorDensity k (convDensityD f g)).pdf x := by
  change (∫ y : Fin (k * d) → ℝ,
      (∏ j : Fin k, f.pdf (blockSplitEquiv k d y j)) *
      (∏ j : Fin k, g.pdf (blockSplitEquiv k d (x - y) j))) =
    ∏ j : Fin k, ∫ u : Fin d → ℝ, f.pdf u * g.pdf (blockSplitEquiv k d x j - u)
  have heq : (fun y : Fin (k * d) → ℝ =>
      (∏ j : Fin k, f.pdf (blockSplitEquiv k d y j)) *
      (∏ j : Fin k, g.pdf (blockSplitEquiv k d (x - y) j))) =
      fun y => ∏ j : Fin k, (f.pdf (blockSplitEquiv k d y j) *
        g.pdf (blockSplitEquiv k d x j - blockSplitEquiv k d y j)) := by
    funext y; rw [← Finset.prod_mul_distrib]; rfl
  rw [heq, (measurePreserving_blockSplit k d).integral_comp' (f := blockSplitEquiv k d)
    (g := fun y : Fin k → Fin d → ℝ => ∏ j : Fin k, (f.pdf (y j) * g.pdf (blockSplitEquiv k d x j - y j)))]
  exact MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (j : Fin k) (u : Fin d → ℝ) => f.pdf u * g.pdf (blockSplitEquiv k d x j - u))

lemma repiRatio_tensor {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) {α β : ℝ} (hα : 1 < α)
    {f g : Density d} (hf : HasFiniteRenyiEntropy α f) (hg : HasFiniteRenyiEntropy α g) :
    repiRatio α β (tensorDensity k f) (tensorDensity k g) = repiRatio α β f g := by
  have hfg := (hasFiniteRenyiEntropy_conv hα hf hg).1
  unfold repiRatio
  rw [renyiPower_congr_pdf (convDensityD_tensor f g),
    renyiPower_tensor hd hk hα hfg, renyiPower_tensor hd hk hα hf,
    renyiPower_tensor hd hk hα hg]

/-- Standard Gaussian density on `ℝ^d` (`∏_i (2π)^{-1/2} exp(-x_i^2/2)`). -/
noncomputable def stdGaussianD (d : ℕ) : Density d where
  pdf x := ∏ i : Fin d, gaussianPdf1D 1 (x i)
  nonneg x := Finset.prod_nonneg fun i _ => by
    unfold gaussianPdf1D; positivity
  integrable := by
    have h1 : Integrable (gaussianPdf1D 1) volume := by
      unfold gaussianPdf1D
      have hb : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by norm_num)
      have heq : (fun t : ℝ => (1 / Real.sqrt (2 * Real.pi * 1)) * Real.exp (-(t ^ 2) / (2 * 1))) =
          fun t => (1 / Real.sqrt (2 * Real.pi * 1)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
        funext t; congr 2; ring
      rw [heq]; exact hb.const_mul _
    change Integrable (fun x : Fin d → ℝ => ∏ i : Fin d, gaussianPdf1D 1 (x i))
      (Measure.pi fun _ : Fin d => (volume : Measure ℝ))
    exact Integrable.fintype_prod (f := fun _ : Fin d => gaussianPdf1D 1) (fun _ : Fin d => h1)
  integral_one := by
    change (∫ x : Fin d → ℝ, ∏ i : Fin d, gaussianPdf1D 1 (x i)
      ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ))) = 1
    rw [MeasureTheory.integral_fintype_prod_eq_prod]
    have h1 : ∫ t : ℝ, gaussianPdf1D 1 t = 1 := by
      unfold gaussianPdf1D
      have heq : (fun t : ℝ => (1 / Real.sqrt (2 * Real.pi * 1)) * Real.exp (-(t ^ 2) / (2 * 1))) =
          fun t => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
        funext t; rw [mul_one, mul_one]; congr 2; ring
      rw [heq, integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
      have hpi : Real.sqrt (Real.pi / (1 / 2 : ℝ)) = Real.sqrt (2 * Real.pi) := by
        congr 1; ring
      rw [hpi]
      exact one_div_mul_cancel (Real.sqrt_pos.mpr (by positivity)).ne'
    simp [h1]

lemma hasFiniteRenyiEntropy_stdGaussianD (d : ℕ) {α : ℝ} (hα : 0 < α) :
    HasFiniteRenyiEntropy α (stdGaussianD d) := by
  have heq : (fun x : Fin d → ℝ => ((stdGaussianD d).pdf x) ^ α) =
      fun x => ∏ i : Fin d, (gaussianPdf1D 1 (x i)) ^ α := by
    funext x
    change (∏ i : Fin d, gaussianPdf1D 1 (x i)) ^ α = _
    exact finset_prod_rpow Finset.univ (fun i => gaussianPdf1D 1 (x i))
      (fun i _ => by unfold gaussianPdf1D; positivity) α
  unfold HasFiniteRenyiEntropy; rw [heq]
  have h1 : Integrable (fun t : ℝ => (gaussianPdf1D 1 t) ^ α) volume := by
    have heq1 : (fun t : ℝ => (gaussianPdf1D 1 t) ^ α) =
        fun t => (1 / Real.sqrt (2 * Real.pi * 1)) ^ α * Real.exp (-(α / 2) * t ^ 2) := by
      funext t; unfold gaussianPdf1D
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; ring
    rw [heq1]
    exact (integrable_exp_neg_mul_sq (show 0 < α / 2 by positivity)).const_mul _
  change Integrable (fun x : Fin d → ℝ => ∏ i : Fin d, (gaussianPdf1D 1 (x i)) ^ α)
    (Measure.pi fun _ : Fin d => (volume : Measure ℝ))
  exact Integrable.fintype_prod (f := fun _ : Fin d => fun t => (gaussianPdf1D 1 t) ^ α) (fun _ : Fin d => h1)

lemma convDensityD_stdGaussianD (d : ℕ) (x : Fin d → ℝ) :
    (convDensityD (stdGaussianD d) (stdGaussianD d)).pdf x =
      (dilateDensity (Real.sqrt 2) (Real.sqrt_pos.mpr (by norm_num)) (stdGaussianD d)).pdf x := by
  change (∫ y : Fin d → ℝ, (∏ i : Fin d, gaussianPdf1D 1 (y i)) *
      (∏ i : Fin d, gaussianPdf1D 1 ((x - y) i))) =
    (Real.sqrt 2) ^ (-(d : ℤ)) * ∏ i : Fin d, gaussianPdf1D 1 (x i / Real.sqrt 2)
  have heq : (fun y : Fin d → ℝ => (∏ i : Fin d, gaussianPdf1D 1 (y i)) *
      (∏ i : Fin d, gaussianPdf1D 1 ((x - y) i))) =
      fun y => ∏ i : Fin d, (gaussianPdf1D 1 (y i) * gaussianPdf1D 1 (x i - y i)) := by
    funext y; rw [← Finset.prod_mul_distrib]; rfl
  rw [heq]
  change (∫ y : Fin d → ℝ, ∏ i : Fin d, (gaussianPdf1D 1 (y i) * gaussianPdf1D 1 (x i - y i))
    ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ))) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun i t => gaussianPdf1D 1 t * gaussianPdf1D 1 (x i - t))]
  have h1d : ∀ a : ℝ, (∫ t : ℝ, gaussianPdf1D 1 t * gaussianPdf1D 1 (a - t)) =
      (Real.sqrt 2)⁻¹ * gaussianPdf1D 1 (a / Real.sqrt 2) := fun a => by
    unfold gaussianPdf1D
    have hcomp : (fun t : ℝ => (1 / Real.sqrt (2 * Real.pi * 1)) * Real.exp (-(t ^ 2) / (2 * 1)) *
        ((1 / Real.sqrt (2 * Real.pi * 1)) * Real.exp (-((a - t) ^ 2) / (2 * 1)))) =
        fun t => ((1 / (2 * Real.pi)) * Real.exp (-(a ^ 2 / 4))) *
          Real.exp (-((t - a / 2) ^ 2)) := by
      funext t
      have hsq : Real.sqrt (2 * Real.pi * 1) * Real.sqrt (2 * Real.pi * 1) = 2 * Real.pi := by
        rw [Real.mul_self_sqrt (by positivity), mul_one]
      have hexp : Real.exp (-(t ^ 2) / (2 * 1)) * Real.exp (-((a - t) ^ 2) / (2 * 1)) =
          Real.exp (-(a ^ 2 / 4)) * Real.exp (-((t - a / 2) ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc (1 / Real.sqrt (2 * Real.pi * 1)) * Real.exp (-(t ^ 2) / (2 * 1)) *
            ((1 / Real.sqrt (2 * Real.pi * 1)) * Real.exp (-((a - t) ^ 2) / (2 * 1)))
          = (1 / (Real.sqrt (2 * Real.pi * 1) * Real.sqrt (2 * Real.pi * 1))) *
              (Real.exp (-(t ^ 2) / (2 * 1)) * Real.exp (-((a - t) ^ 2) / (2 * 1))) := by ring
        _ = ((1 / (2 * Real.pi)) * Real.exp (-(a ^ 2 / 4))) * Real.exp (-((t - a / 2) ^ 2)) := by
            rw [hsq, hexp]; ring
    rw [hcomp, integral_const_mul, integral_sub_right_eq_self (fun u => Real.exp (-(u ^ 2))) (a / 2)]
    have hg : (∫ u : ℝ, Real.exp (-(u ^ 2))) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [hg]
    have hsq2 : (a / Real.sqrt 2) ^ 2 / (2 * 1) = a ^ 2 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [show -((a / Real.sqrt 2) ^ 2) / (2 * 1) = -(a ^ 2 / 4) by rw [neg_div, hsq2]]
    have hpi : Real.sqrt (2 * Real.pi * 1) = Real.sqrt 2 * Real.sqrt Real.pi := by
      rw [mul_one, Real.sqrt_mul (by norm_num)]
    rw [hpi]
    have hsq2p : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hpip : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hpi_eq : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi := (Real.mul_self_sqrt Real.pi_pos.le).symm
    have h2_eq : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
    calc 1 / (2 * Real.pi) * Real.exp (-(a ^ 2 / 4)) * Real.sqrt Real.pi
        = 1 / ((Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt Real.pi * Real.sqrt Real.pi)) *
            Real.exp (-(a ^ 2 / 4)) * Real.sqrt Real.pi := by rw [← h2_eq, ← hpi_eq]
      _ = (Real.sqrt 2)⁻¹ * (1 / (Real.sqrt 2 * Real.sqrt Real.pi) * Real.exp (-(a ^ 2 / 4))) := by
          field_simp [hsq2p.ne', hpip.ne']
  simp_rw [h1d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [zpow_neg, zpow_natCast, inv_pow]

lemma repiRatio_one_stdGaussianD {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 1 < α) :
    repiRatio α 1 (stdGaussianD d) (stdGaussianD d) = 1 := by
  have hG := hasFiniteRenyiEntropy_stdGaussianD d (show 0 < α by linarith)
  unfold repiRatio
  rw [powerMean_one (renyiPower_pos α _).le (renyiPower_pos α _).le,
    renyiPower_congr_pdf (convDensityD_stdGaussianD d),
    renyiPower_dilate hd hα (Real.sqrt 2) (Real.sqrt_pos.mpr (by norm_num)) hG,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hpos := renyiPower_pos α (stdGaussianD d)
  field_simp [hpos.ne']; ring

lemma optLinearConst_le_one {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 1 < α) :
    optLinearConst d α ≤ 1 := by
  have hG := hasFiniteRenyiEntropy_stdGaussianD d (show 0 < α by linarith)
  refine csInf_le ⟨1 / 2, ?_⟩ ⟨stdGaussianD d, stdGaussianD d, hG, hG, (repiRatio_one_stdGaussianD hd hα).symm⟩
  rintro y ⟨f, g, hf, hg, rfl⟩
  exact repiRatio_one_ge_half hd hα hf hg

/-- **Proposition 2 (inner bounds):** `c_{kd}(α) ≤ c_d(α)`. -/
theorem prop_tensorization_inner {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) {α : ℝ} (hα : 1 < α) :
    optLinearConst (k * d) α ≤ optLinearConst d α := by
  have hkd : 1 ≤ k * d := Nat.mul_pos hk hd
  have hne : { y : ℝ | ∃ (f g : Density d),
      HasFiniteRenyiEntropy α f ∧ HasFiniteRenyiEntropy α g ∧ y = repiRatio α 1 f g }.Nonempty := by
    have hG := hasFiniteRenyiEntropy_stdGaussianD d (show 0 < α by linarith)
    exact ⟨_, stdGaussianD d, stdGaussianD d, hG, hG, rfl⟩
  have hbdd : BddBelow { y : ℝ | ∃ (f g : Density (k * d)),
      HasFiniteRenyiEntropy α f ∧ HasFiniteRenyiEntropy α g ∧ y = repiRatio α 1 f g } := by
    refine ⟨1 / 2, ?_⟩
    rintro y ⟨f, g, hf, hg, rfl⟩
    exact repiRatio_one_ge_half hkd hα hf hg
  refine le_csInf hne ?_
  rintro y ⟨f, g, hf, hg, rfl⟩
  refine csInf_le hbdd ?_
  exact ⟨tensorDensity k f, tensorDensity k g, hasFiniteRenyiEntropy_tensor hf,
    hasFiniteRenyiEntropy_tensor hg, (repiRatio_tensor hd hk hα hf hg).symm⟩

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp
