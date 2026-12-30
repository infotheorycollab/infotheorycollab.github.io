import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Core Definitions and Basic Invariances for the Order-Two Rényi EPI on ℝ

Defines probability densities on `ℝ`, the `L²` squared norm `l2Sq`, convolution `conv`,
triple convolution `tripleConv`, autoconvolution energy `J`, the two-law functional `Phi`,
dilation `dilate`, symmetric decreasing functions `IsSymmDecr`, and the optimal constants
`jConst` and `cStar`. Also proves dilation/translation invariances, Young's inequality
for `L¹ * L² → L²`, the a priori bound `Phi(f, g) ≥ max(U, V)² / (U² + V²) ≥ 1/2`,
`cStar ≤ 1 / (2 * jConst²)`, and the polarization identity for even functions.
-/

open MeasureTheory Set Filter

namespace InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

/-- A probability density on `ℝ`: measurable, nonnegative, integrable, with integral `1`. -/
def IsDensity (f : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f volume ∧ (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ ∫ x, f x = 1

/-- Finite `L²(ℝ)` norm condition (`MemLp f 2 volume`). -/
def HasFiniteL2 (f : ℝ → ℝ) : Prop :=
  MemLp f 2 volume

/-- Squared `L²(ℝ)` norm `‖f‖² = ∫ f(x)² dx`. -/
noncomputable def l2Sq (f : ℝ → ℝ) : ℝ :=
  ∫ x, (f x) ^ 2

/-- `L²(ℝ)` norm `‖f‖ = √(∫ f(x)² dx)`. -/
noncomputable def l2Norm (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (l2Sq f)

/-- `L²(ℝ)` inner product `⟨f, g⟩ = ∫ f(x) g(x) dx`. -/
noncomputable def l2Inner (f g : ℝ → ℝ) : ℝ :=
  ∫ x, f x * g x

/-- Convolution on `ℝ`: `(f * g)(x) = ∫ f(y) g(x - y) dy`. -/
noncomputable def conv (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, f y * g (x - y)

/-- Triple self-convolution `T_f = (f * f) * f`. -/
noncomputable def tripleConv (f : ℝ → ℝ) : ℝ → ℝ :=
  conv (conv f f) f

/-- Autoconvolution energy `J(f) = ‖f * f‖²`. -/
noncomputable def J (f : ℝ → ℝ) : ℝ :=
  l2Sq (conv f f)

/-- Order-two Rényi entropy power `N₂(f) = (∫ f²)⁻²`. -/
noncomputable def renyiN2 (f : ℝ → ℝ) : ℝ :=
  ((l2Sq f)⁻¹) ^ 2

/-- Two-law Rényi EPI ratio `Φ(f, g) = N₂(f * g) / (N₂(f) + N₂(g)) = 1 / (M² (U⁻² + V⁻²))`. -/
noncomputable def Phi (f g : ℝ → ℝ) : ℝ :=
  1 / (l2Sq (conv f g) ^ 2 * (((l2Sq f)⁻¹) ^ 2 + ((l2Sq g)⁻¹) ^ 2))

/-- Probability-preserving dilation `(S_s f)(x) = s f(s x)`. -/
def dilate (s : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  s * f (s * x)

/-- Translation `(τ_a f)(x) = f(x - a)`. -/
def translate (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (x - a)

/-- Even function on `ℝ`. -/
def IsEvenFn (f : ℝ → ℝ) : Prop :=
  ∀ x, f (-x) = f x

/-- Symmetric decreasing function on `ℝ`: even and nonincreasing on `[0, ∞)`. -/
def IsSymmDecr (f : ℝ → ℝ) : Prop :=
  IsEvenFn f ∧ AntitoneOn f (Ici 0)

/-- The fixed interval `I = [-3/4, 3/4]` and its length `L = 3/2`. -/
noncomputable def I : Set ℝ := Icc (-(3 / 4 : ℝ)) (3 / 4 : ℝ)
noncomputable def L : ℝ := 3 / 2

/-- Half-length (radius) of `{q > 0}` for a symmetric decreasing function. -/
noncomputable def radius (q : ℝ → ℝ) : ℝ :=
  sSup {x : ℝ | 0 ≤ x ∧ 0 < q x}

/-- Optimal i.i.d. autoconvolution ratio `j = sup { J(f) / ‖f‖² }`. -/
noncomputable def jConst : ℝ :=
  sSup {r : ℝ | ∃ f, IsDensity f ∧ HasFiniteL2 f ∧ 0 < l2Sq f ∧ r = J f / l2Sq f}

/-- Sharp order-two Rényi EPI constant on `ℝ`: `c*(2, 1) = inf Φ(f, g)`. -/
noncomputable def cStar : ℝ :=
  sInf {r : ℝ | ∃ f g, IsDensity f ∧ HasFiniteL2 f ∧ IsDensity g ∧ HasFiniteL2 g ∧ r = Phi f g}

/-! ### Basic `L²` properties -/

lemma l2Sq_nonneg (f : ℝ → ℝ) : 0 ≤ l2Sq f :=
  integral_nonneg (fun _ => sq_nonneg _)

lemma l2Norm_nonneg (f : ℝ → ℝ) : 0 ≤ l2Norm f :=
  Real.sqrt_nonneg _

lemma l2Norm_sq (f : ℝ → ℝ) : l2Norm f ^ 2 = l2Sq f :=
  Real.sq_sqrt (l2Sq_nonneg f)

lemma integrable_sq_of_hasFiniteL2 {f : ℝ → ℝ} (hf : HasFiniteL2 f) :
    Integrable (fun x => (f x) ^ 2) volume :=
  hf.integrable_sq

lemma integrable_mul_of_hasFiniteL2 {f g : ℝ → ℝ} (hf : HasFiniteL2 f) (hg : HasFiniteL2 g) :
    Integrable (fun x => f x * g x) volume :=
  hf.integrable_mul hg

lemma l2Inner_self (f : ℝ → ℝ) : l2Inner f f = l2Sq f := by
  simp [l2Inner, l2Sq, sq]

lemma l2Inner_comm (f g : ℝ → ℝ) : l2Inner f g = l2Inner g f := by
  simp only [l2Inner, mul_comm]

lemma l2Inner_le_mul_l2Norm {f g : ℝ → ℝ} (hf : HasFiniteL2 f) (hg : HasFiniteL2 g) :
    |l2Inner f g| ≤ l2Norm f * l2Norm g := by
  have h1 : ∀ t : ℝ, 0 ≤ l2Sq f + 2 * t * l2Inner f g + t ^ 2 * l2Sq g := by
    intro t
    have h0 : 0 ≤ ∫ x, (f x + t * g x) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
    have hff : Integrable (fun x => (f x) ^ 2) volume := hf.integrable_sq
    have hgg : Integrable (fun x => (g x) ^ 2) volume := hg.integrable_sq
    have hfg : Integrable (fun x => f x * g x) volume := hf.integrable_mul hg
    have hexp : (fun x => (f x + t * g x) ^ 2) =
        fun x => (f x) ^ 2 + (2 * t) * (f x * g x) + t ^ 2 * (g x) ^ 2 := by
      ext x; ring
    rw [hexp] at h0
    have hint1 : Integrable (fun x => (f x) ^ 2 + (2 * t) * (f x * g x)) volume :=
      hff.add (hfg.const_mul _)
    rw [integral_add hint1 (hgg.const_mul _), integral_add hff (hfg.const_mul _),
        integral_const_mul, integral_const_mul] at h0
    simpa [l2Sq, l2Inner, mul_assoc] using h0
  have hdisc : l2Inner f g ^ 2 ≤ l2Sq f * l2Sq g := by
    by_cases hg0 : l2Sq g = 0
    · by_contra hlt
      push_neg at hlt
      rw [hg0, mul_zero] at hlt
      have hne : l2Inner f g ≠ 0 := by intro h0; rw [h0] at hlt; norm_num at hlt
      have := h1 (-(l2Sq f + 1) / (2 * l2Inner f g))
      rw [hg0, mul_zero, add_zero] at this
      have hcalc : l2Sq f + 2 * (-(l2Sq f + 1) / (2 * l2Inner f g)) * l2Inner f g = -1 := by
        field_simp [hne]; ring
      linarith
    · have hgpos : 0 < l2Sq g := lt_of_le_of_ne (l2Sq_nonneg g) (Ne.symm hg0)
      have := h1 (-l2Inner f g / l2Sq g)
      have hcalc : l2Sq f + 2 * (-l2Inner f g / l2Sq g) * l2Inner f g +
          (-l2Inner f g / l2Sq g) ^ 2 * l2Sq g =
          (l2Sq f * l2Sq g - l2Inner f g ^ 2) / l2Sq g := by
        field_simp [hg0]; ring
      rw [hcalc] at this
      have hnum : 0 ≤ l2Sq f * l2Sq g - l2Inner f g ^ 2 := by
        exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith)
      linarith
  rw [← Real.sqrt_sq_eq_abs, l2Norm, l2Norm, ← Real.sqrt_mul (l2Sq_nonneg f)]
  exact Real.sqrt_le_sqrt hdisc

lemma l2Sq_pos_of_isDensity {f : ℝ → ℝ} (hf : IsDensity f) (hf2 : HasFiniteL2 f) :
    0 < l2Sq f := by
  by_contra hle
  push_neg at hle
  have h0 : l2Sq f = 0 := le_antisymm hle (l2Sq_nonneg f)
  have hae : (fun x => (f x) ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf2.integrable_sq).mp h0
  have hf0 : f =ᵐ[volume] 0 := hae.mono fun x hx => by
    simp only [Pi.zero_apply] at hx ⊢
    exact sq_eq_zero_iff.mp hx
  have hint : ∫ x, f x = 0 := by
    rw [integral_congr_ae hf0]; simp
  linarith [hf.2.2.2]

/-! ### Dilation and translation invariances -/

lemma l2Sq_dilate {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    l2Sq (dilate s f) = s * l2Sq f := by
  unfold l2Sq dilate
  have h1 : (fun x => (s * f (s * x)) ^ 2) = fun x => s ^ 2 * (f (s * x)) ^ 2 := by
    ext x; ring
  rw [h1, integral_const_mul]
  have hsub := Measure.integral_comp_mul_left (fun x => (f x) ^ 2) s
  rw [hsub, abs_of_pos (inv_pos.mpr hs)]
  simp only [smul_eq_mul]
  field_simp [hs.ne']

lemma integral_dilate {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    ∫ x, dilate s f x = ∫ x, f x := by
  unfold dilate
  rw [integral_const_mul, Measure.integral_comp_mul_left f s, abs_of_pos (inv_pos.mpr hs)]
  simp only [smul_eq_mul]
  field_simp [hs.ne']

lemma isDensity_dilate {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ} (hf : IsDensity f) :
    IsDensity (dilate s f) := by
  have hcomp : Integrable (fun x => f (s * x)) volume := hf.2.2.1.comp_mul_left' hs.ne'
  refine ⟨hcomp.aestronglyMeasurable.const_mul s, ?_, hcomp.const_mul s, ?_⟩
  · intro x; exact mul_nonneg hs.le (hf.2.1 _)
  · rw [integral_dilate hs, hf.2.2.2]

lemma hasFiniteL2_dilate {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ} (hf : HasFiniteL2 f) :
    HasFiniteL2 (dilate s f) := by
  have hsq : Integrable (fun x => (f (s * x)) ^ 2) volume :=
    hf.integrable_sq.comp_mul_left' hs.ne'
  have hmeas : AEStronglyMeasurable (dilate s f) volume := by
    have hqmp : QuasiMeasurePreserving (fun x : ℝ => s * x) volume volume :=
      Measure.quasiMeasurePreserving_smul (μ := volume) hs.ne'
    exact (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).const_mul s
  rw [HasFiniteL2, memLp_two_iff_integrable_sq hmeas]
  have h1 : (fun x => (dilate s f x) ^ 2) = fun x => s ^ 2 * (f (s * x)) ^ 2 := by
    ext x; unfold dilate; ring
  rw [h1]
  exact hsq.const_mul _

lemma conv_dilate {s : ℝ} (hs : 0 < s) (f g : ℝ → ℝ) :
    conv (dilate s f) (dilate s g) = dilate s (conv f g) := by
  ext x
  unfold conv dilate
  have h1 : (fun y => s * f (s * y) * (s * g (s * (x - y)))) =
      fun y => s ^ 2 * (f (s * y) * g (s * x - s * y)) := by
    ext y; ring_nf
  rw [h1, integral_const_mul]
  have hsub := Measure.integral_comp_mul_left (fun u => f u * g (s * x - u)) s
  rw [hsub, abs_of_pos (inv_pos.mpr hs)]
  simp only [smul_eq_mul]
  field_simp [hs.ne']

lemma J_dilate {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    J (dilate s f) = s * J f := by
  unfold J
  rw [conv_dilate hs, l2Sq_dilate hs]

lemma Phi_dilate {s : ℝ} (hs : 0 < s) (f g : ℝ → ℝ) :
    Phi (dilate s f) (dilate s g) = Phi f g := by
  unfold Phi
  rw [conv_dilate hs, l2Sq_dilate hs, l2Sq_dilate hs, l2Sq_dilate hs]
  have hs0 : s ≠ 0 := hs.ne'
  field_simp [hs0]

lemma l2Sq_translate (a : ℝ) (f : ℝ → ℝ) :
    l2Sq (translate a f) = l2Sq f := by
  unfold l2Sq translate
  exact integral_sub_right_eq_self (fun x => (f x) ^ 2) a

lemma conv_translate (a b : ℝ) (f g : ℝ → ℝ) :
    conv (translate a f) (translate b g) = translate (a + b) (conv f g) := by
  ext x
  unfold conv translate
  have h1 : (fun y => f (y - a) * g (x - y - b)) =
      fun y => f (y - a) * g ((x - (a + b)) - (y - a)) := by
    ext y; congr 2; ring
  rw [h1]
  exact integral_sub_right_eq_self (fun u => f u * g (x - (a + b) - u)) a

lemma Phi_translate (a b : ℝ) (f g : ℝ → ℝ) :
    Phi (translate a f) (translate b g) = Phi f g := by
  unfold Phi
  rw [conv_translate, l2Sq_translate, l2Sq_translate, l2Sq_translate]

lemma Phi_self (f : ℝ → ℝ) :
    Phi f f = 1 / (2 * (J f / l2Sq f) ^ 2) := by
  unfold Phi J
  by_cases hU : l2Sq f = 0
  · simp [hU]
  · field_simp [hU]; ring

lemma conv_comm (f g : ℝ → ℝ) : conv f g = conv g f := by
  ext x
  unfold conv
  have h := integral_sub_left_eq_self (fun u => g u * f (x - u)) volume x
  simpa [sub_sub_cancel, mul_comm] using h

lemma Phi_comm (f g : ℝ → ℝ) : Phi f g = Phi g f := by
  unfold Phi
  rw [conv_comm, add_comm]

lemma isEven_conv {f g : ℝ → ℝ} (hf : IsEvenFn f) (hg : IsEvenFn g) :
    IsEvenFn (conv f g) := by
  intro x
  unfold conv
  have h := integral_neg_eq_self (fun y => f y * g (-x - y)) volume
  rw [← h]
  congr 1; ext y
  rw [hf y, show -x - -y = -(x - y) by ring, hg (x - y)]

/-! ### Young's inequality for `L¹ * L² → L²` and a priori lower bound -/

/-- Pointwise Cauchy–Schwarz for convolution: `((f * g)(x))² ≤ (∫ |f|) * ∫ |f(y)| g(x - y)² dy`
whenever `y ↦ |f(y)| g(x - y)²` is integrable. -/
lemma conv_sq_le_l1_mul {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : HasFiniteL2 g) (x : ℝ)
    (hfg2 : Integrable (fun y => |f y| * (g (x - y)) ^ 2) volume) :
    (conv f g x) ^ 2 ≤ (∫ y, |f y|) * ∫ y, |f y| * (g (x - y)) ^ 2 := by
  have h1meas : AEStronglyMeasurable (fun y => Real.sqrt |f y|) volume := by
    have h := Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable.norm
    simpa only [Real.norm_eq_abs] using h
  have h1 : HasFiniteL2 (fun y => Real.sqrt |f y|) := by
    rw [HasFiniteL2, memLp_two_iff_integrable_sq h1meas]
    simpa [Real.sq_sqrt (abs_nonneg _), Real.norm_eq_abs] using hf.norm
  have hinner : |conv f g x| ≤
      l2Inner (fun y => Real.sqrt |f y|) (fun y => Real.sqrt |f y| * |g (x - y)|) := by
    have hle : |conv f g x| ≤ ∫ y, |f y * g (x - y)| := by
      unfold conv
      exact abs_integral_le_integral_abs
    refine hle.trans (le_of_eq ?_)
    unfold l2Inner
    congr 1; ext y
    rw [abs_mul, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
  have h2abs : HasFiniteL2 (fun y => Real.sqrt |f y| * |g (x - y)|) := by
    have hmp_sub : MeasurePreserving (fun y : ℝ => x - y) volume volume := by
      have h := (measurePreserving_add_left (volume : Measure ℝ) x).comp (Measure.measurePreserving_neg volume)
      simpa only [Function.comp_def, ← sub_eq_add_neg] using h
    have hg_sub : AEStronglyMeasurable (fun y => |g (x - y)|) volume := by
      have h := (hg.aestronglyMeasurable.comp_measurePreserving hmp_sub).norm
      simpa only [Real.norm_eq_abs, Function.comp_def] using h
    have hmeas : AEStronglyMeasurable (fun y => Real.sqrt |f y| * |g (x - y)|) volume :=
      h1meas.mul hg_sub
    rw [HasFiniteL2, memLp_two_iff_integrable_sq hmeas]
    simpa [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs] using hfg2
  have hcs2 := l2Inner_le_mul_l2Norm h1 h2abs
  have hnn : 0 ≤ l2Inner (fun y => Real.sqrt |f y|) (fun y => Real.sqrt |f y| * |g (x - y)|) :=
    integral_nonneg (fun y => mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)))
  rw [abs_of_nonneg hnn] at hcs2
  have hbound : |conv f g x| ≤
      l2Norm (fun y => Real.sqrt |f y|) * l2Norm (fun y => Real.sqrt |f y| * |g (x - y)|) :=
    hinner.trans hcs2
  have hsq : |conv f g x| ^ 2 ≤
      (l2Norm (fun y => Real.sqrt |f y|) * l2Norm (fun y => Real.sqrt |f y| * |g (x - y)|)) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_abs, abs_of_nonneg (mul_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _))]
      exact hbound)
  rw [sq_abs, mul_pow, l2Norm_sq, l2Norm_sq] at hsq
  unfold l2Sq at hsq
  simpa [Real.sq_sqrt (abs_nonneg _), mul_pow, sq_abs] using hsq

/-- `(x, y) ↦ (x - y, y)` as a `MeasurableEquiv` on `ℝ × ℝ`. -/
def subSndEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun p := (p.1 - p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd

/-- `(x, y) ↦ (x - y, y)` preserves `volume.prod volume`. -/
lemma measurePreserving_sub_snd_prod :
    MeasurePreserving subSndEquiv (volume.prod volume) (volume.prod volume) := by
  refine ⟨subSndEquiv.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply subSndEquiv.measurable hs,
      Measure.prod_apply_symm (hs.preimage subSndEquiv.measurable), Measure.prod_apply_symm hs]
  congr 1; ext y
  have hpre : (fun x : ℝ => (x, y)) ⁻¹' (subSndEquiv ⁻¹' s) =
      (fun x : ℝ => x - y) ⁻¹' ((fun x : ℝ => (x, y)) ⁻¹' s) := rfl
  rw [hpre]
  exact (measurePreserving_sub_right volume y).measure_preimage
    (hs.preimage measurable_prodMk_right).nullMeasurableSet

/-- Young's inequality for `L¹ * L² → L²`: `‖f * g‖₂² ≤ (∫ |f|)² ‖g‖₂²` and `f * g ∈ L²`. -/
lemma integrable_prod_abs_mul_sq {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : HasFiniteL2 g) :
    Integrable (fun p : ℝ × ℝ => |f p.2| * (g (p.1 - p.2)) ^ 2) (volume.prod volume) := by
  have hprod : Integrable (fun p : ℝ × ℝ => |f p.2| * (g p.1) ^ 2) (volume.prod volume) := by
    have h := (hg.integrable_sq.mul_prod hf.norm)
    simpa [mul_comm, Real.norm_eq_abs] using h
  exact (measurePreserving_sub_snd_prod.integrable_comp_emb subSndEquiv.measurableEmbedding).mpr hprod

lemma l2Sq_conv_le {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : HasFiniteL2 g) :
    l2Sq (conv f g) ≤ (∫ y, |f y|) ^ 2 * l2Sq g := by
  have hprod := integrable_prod_abs_mul_sq hf hg
  have hae : ∀ᵐ x ∂volume, Integrable (fun y => |f y| * (g (x - y)) ^ 2) volume :=
    hprod.prod_right_ae
  have hRHS_int : Integrable (fun x => (∫ y, |f y|) * ∫ y, |f y| * (g (x - y)) ^ 2) volume :=
    (hprod.integral_prod_left).const_mul _
  have hLHS_le : ∀ᵐ x ∂volume, (conv f g x) ^ 2 ≤
      (∫ y, |f y|) * ∫ y, |f y| * (g (x - y)) ^ 2 :=
    hae.mono fun x hx => conv_sq_le_l1_mul hf hg x hx
  have hLHS_int : Integrable (fun x => (conv f g x) ^ 2) volume := by
    have hmeas : AEStronglyMeasurable (conv f g) volume := by
      have hprod_fg : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2 * g (p.1 - p.2))
          (volume.prod volume) := by
        have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2) (volume.prod volume) :=
          hf.aestronglyMeasurable.comp_snd
        have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => g (p.1 - p.2)) (volume.prod volume) :=
          (hg.aestronglyMeasurable.comp_fst).comp_measurePreserving measurePreserving_sub_snd_prod
        exact h1.mul h2
      exact hprod_fg.integral_prod_right'
    refine hRHS_int.mono' (hmeas.pow 2) (hLHS_le.mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  have hstep : l2Sq (conv f g) ≤ ∫ x, (∫ y, |f y|) * ∫ y, |f y| * (g (x - y)) ^ 2 :=
    integral_mono_ae hLHS_int hRHS_int hLHS_le
  rw [integral_const_mul] at hstep
  have hfub : ∫ x, ∫ y, |f y| * (g (x - y)) ^ 2 = (∫ y, |f y|) * l2Sq g := by
    rw [integral_integral_swap hprod]
    have hinner : ∀ y, ∫ x, |f y| * (g (x - y)) ^ 2 = |f y| * l2Sq g := by
      intro y
      rw [integral_const_mul]
      congr 1
      exact integral_sub_right_eq_self (fun u => (g u) ^ 2) y
    simp_rw [hinner, integral_mul_const]
  rw [hfub] at hstep
  linarith [sq (∫ y, |f y|)]

lemma hasFiniteL2_conv {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : HasFiniteL2 g) :
    HasFiniteL2 (conv f g) := by
  have hprod := integrable_prod_abs_mul_sq hf hg
  have hae : ∀ᵐ x ∂volume, Integrable (fun y => |f y| * (g (x - y)) ^ 2) volume :=
    hprod.prod_right_ae
  have hRHS_int : Integrable (fun x => (∫ y, |f y|) * ∫ y, |f y| * (g (x - y)) ^ 2) volume :=
    (hprod.integral_prod_left).const_mul _
  have hmeas : AEStronglyMeasurable (conv f g) volume := by
    have hprod_fg : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2 * g (p.1 - p.2))
        (volume.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2) (volume.prod volume) :=
        hf.aestronglyMeasurable.comp_snd
      have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => g (p.1 - p.2)) (volume.prod volume) :=
        (hg.aestronglyMeasurable.comp_fst).comp_measurePreserving measurePreserving_sub_snd_prod
      exact h1.mul h2
    exact hprod_fg.integral_prod_right'
  rw [HasFiniteL2, memLp_two_iff_integrable_sq hmeas]
  refine hRHS_int.mono' (hmeas.pow 2) (hae.mono fun x hx => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact conv_sq_le_l1_mul hf hg x hx

lemma l2Sq_conv_le_min {f g : ℝ → ℝ} (hf : IsDensity f) (hf2 : HasFiniteL2 f)
    (hg : IsDensity g) (hg2 : HasFiniteL2 g) :
    l2Sq (conv f g) ≤ min (l2Sq f) (l2Sq g) := by
  have h1 : l2Sq (conv f g) ≤ l2Sq g := by
    have h := l2Sq_conv_le hf.2.2.1 hg2
    have habs : ∫ y, |f y| = 1 := by
      have : (fun y => |f y|) = f := by ext y; exact abs_of_nonneg (hf.2.1 y)
      rw [this, hf.2.2.2]
    rw [habs] at h
    simpa using h
  have h2 : l2Sq (conv f g) ≤ l2Sq f := by
    rw [conv_comm]
    have h := l2Sq_conv_le hg.2.2.1 hf2
    have habs : ∫ y, |g y| = 1 := by
      have : (fun y => |g y|) = g := by ext y; exact abs_of_nonneg (hg.2.1 y)
      rw [this, hg.2.2.2]
    rw [habs] at h
    simpa using h
  exact le_min h2 h1

/-- Equation (3): a priori lower bound `Φ(f, g) ≥ max(U, V)² / (U² + V²) ≥ 1/2`. -/
lemma Phi_ge_max_sq_div {f g : ℝ → ℝ} (hf : IsDensity f) (hf2 : HasFiniteL2 f)
    (hg : IsDensity g) (hg2 : HasFiniteL2 g) (hMpos : 0 < l2Sq (conv f g)) :
    max (l2Sq f) (l2Sq g) ^ 2 / (l2Sq f ^ 2 + l2Sq g ^ 2) ≤ Phi f g := by
  set U := l2Sq f
  set V := l2Sq g
  set M := l2Sq (conv f g)
  have hU : 0 < U := l2Sq_pos_of_isDensity hf hf2
  have hV : 0 < V := l2Sq_pos_of_isDensity hg hg2
  have hM : M ≤ min U V := l2Sq_conv_le_min hf hf2 hg hg2
  have hMsq : M ^ 2 ≤ (min U V) ^ 2 := sq_le_sq' (by linarith [le_min hU.le hV.le]) hM
  unfold Phi
  have hden1 : 0 < U ^ 2 + V ^ 2 := by positivity
  have hden2 : 0 < M ^ 2 * ((U⁻¹) ^ 2 + (V⁻¹) ^ 2) := by positivity
  rw [div_le_div_iff₀ hden1 hden2, one_mul]
  have hid : (U⁻¹) ^ 2 + (V⁻¹) ^ 2 = (U ^ 2 + V ^ 2) / (U ^ 2 * V ^ 2) := by
    field_simp [hU.ne', hV.ne']; ring
  rw [hid]
  have hprod : max U V ^ 2 * min U V ^ 2 = U ^ 2 * V ^ 2 := by
    rcases le_total U V with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]
  have hstep : max U V ^ 2 * (M ^ 2 * ((U ^ 2 + V ^ 2) / (U ^ 2 * V ^ 2))) ≤
      max U V ^ 2 * (min U V ^ 2 * ((U ^ 2 + V ^ 2) / (U ^ 2 * V ^ 2))) := by
    gcongr
  refine hstep.trans (le_of_eq ?_)
  have hUV0 : U ^ 2 * V ^ 2 ≠ 0 := by positivity
  calc max U V ^ 2 * (min U V ^ 2 * ((U ^ 2 + V ^ 2) / (U ^ 2 * V ^ 2)))
      = (max U V ^ 2 * min U V ^ 2) * ((U ^ 2 + V ^ 2) / (U ^ 2 * V ^ 2)) := by ring
    _ = (U ^ 2 * V ^ 2) * ((U ^ 2 + V ^ 2) / (U ^ 2 * V ^ 2)) := by rw [hprod]
    _ = U ^ 2 + V ^ 2 := mul_div_cancel₀ _ hUV0

lemma half_le_max_sq_div (U V : ℝ) (hU : 0 < U) (hV : 0 < V) :
    (1 : ℝ) / 2 ≤ max U V ^ 2 / (U ^ 2 + V ^ 2) := by
  have hden : 0 < U ^ 2 + V ^ 2 := by positivity
  rw [div_le_div_iff₀ (by norm_num) hden]
  rcases le_total U V with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith

end InfoTheory.PaperProofs.RenyiEpiOrderTwoLine
