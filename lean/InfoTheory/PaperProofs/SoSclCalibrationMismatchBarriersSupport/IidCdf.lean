module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! External iid Berry–Esseen input and application. Shevtsova (2011),
Corollary 1 with Eq. (1), uses a strict CDF, mean zero, second moment one
and a finite third absolute moment. The premise below contains no channel,
truncation, code, or decoder. It is an explicit input, not a new axiom. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Cdf
open MeasureTheory ProbabilityTheory Real Filter
open scoped Classical

universe u

def Φ (z : ℝ) := (gaussianReal 0 1).real (Set.Iio z)

def iid {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (M : ℕ) :=
  Measure.pi (fun _ : Fin M => μ)

def Shevtsova : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ), Measurable X → Integrable X μ → (∫ y, X y ∂μ) = 0 →
    Integrable (fun y => X y ^ 2) μ → (∫ y, X y ^ 2 ∂μ) = 1 →
    Integrable (fun y => |X y|^3) μ →
    ∀ M : ℕ, 0 < M → ∀ z : ℝ,
    |(iid μ M).real {ω | (∑ i, X (ω i)) < z * √(M:ℝ)} - Φ z| ≤
      0.4748 * (∫ y, |X y|^3 ∂μ) / √(M:ℝ)

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

instance (M : ℕ) : IsProbabilityMeasure (iid μ M) := by unfold iid; infer_instance

theorem standardized (be : Shevtsova.{u}) (M : ℕ) (hn : 0 < M)
    (X : Ω → ℝ) (hm : Measurable X) (ix : Integrable X μ) (hx : (∫ y, X y ∂μ) = 0)
    (ix2 : Integrable (fun y => X y ^ 2) μ) (V : ℝ) (hv : 0 < V)
    (hx2 : (∫ y, X y ^ 2 ∂μ) = V) (B : ℝ) (hb : ∀ y, |X y| ≤ B) (z : ℝ) :
    Φ z - B/√((M:ℝ)*V) ≤ (iid μ M).real {ω | (∑ i, X (ω i)) < z * √((M:ℝ)*V)} := by
  let Z := fun y => X y / √V
  have hs := sqrt_pos.mpr hv
  have hz : Measurable Z := hm.div_const _
  have h1 : (∫ y, Z y ∂μ) = 0 := by unfold Z; rw [integral_div,hx,zero_div]
  have i2 : Integrable (fun y => Z y^2) μ := by
    simp only [Z, div_pow, sq_sqrt hv.le]
    exact ix2.div_const V
  have h2 : (∫ y, Z y^2 ∂μ) = 1 := by
    simp only [Z,div_pow,sq_sqrt hv.le]
    rw [integral_div,hx2,div_self hv.ne']
  have b (y : Ω) : |Z y|^3 ≤ B/√V * Z y^2 := by
    rw [pow_succ',sq_abs]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold Z
    rw [abs_div,abs_of_pos hs]
    exact div_le_div_of_nonneg_right (hb y) hs.le
  have i3 : Integrable (fun y => |Z y|^3) μ := by
    apply (i2.const_mul (B/√V)).mono' ((continuous_abs.measurable.comp hz).pow_const _).aestronglyMeasurable
    apply Eventually.of_forall
    intro y
    rw [norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
    exact b y
  have h3 := integral_mono i3 (i2.const_mul (B/√V)) b
  rw [integral_const_mul,h2,mul_one] at h3
  have h := (abs_le.mp (be μ Z hz (ix.div_const _) h1 i2 h2 i3 M hn z)).1
  have he : {ω : Fin M → Ω | (∑ i, Z (ω i)) < z * √(M:ℝ)} =
      {ω | (∑ i, X (ω i)) < z * √((M:ℝ)*V)} := by
    ext ω
    simp only [Set.mem_ofPred_eq,Z,← Finset.sum_div,div_lt_iff₀ hs,
      sqrt_mul (Nat.cast_nonneg _), mul_assoc]
  rw [he] at h
  have h4 : 0.4748 * (∫ y, |Z y|^3 ∂μ) ≤ B/√V :=
    le_trans (mul_le_of_le_one_left (integral_nonneg fun _ => by positivity)
      (by norm_num : (0.4748:ℝ) ≤ 1)) h3
  have h5 := div_le_div_of_nonneg_right h4 (sqrt_nonneg (M:ℝ))
  rw [show B/√V/√(M:ℝ) = B/(√(M:ℝ)*√V) by simp only [div_eq_mul_inv,mul_inv]; ring] at h5
  rw [sqrt_mul (Nat.cast_nonneg _)] at h ⊢
  linarith only [h,h5]

theorem coefficient {M δ V b : ℝ} (hm : 0 < M) (hd : 0 < δ) (hv : δ/2 ≤ V) (hb : 4 ≤ b) :
    (2*b+1)/√(M*V) ≤ 4*b/√(M*δ) := by
  have v : 0 < V := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hb' : 0 < b := by linarith
  have h := sqrt_le_sqrt (mul_le_mul_of_nonneg_left (show δ ≤ 2*V by linarith) hm.le)
  rw [show M*(2*V) = 2*(M*V) by ring,sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*b+1)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  have h2 : √(2:ℝ) ≤ 3/2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith

/-- Application to a centered score and its lower truncation. Event
inclusion turns the strict-CDF theorem into the required non-strict lower
bound, even when the channel has atoms. -/
theorem truncated (be : Shevtsova.{u}) (M : ℕ) (hn : 16 ≤ M)
    (X : Ω → ℝ) (hm : Measurable X) (hu : ∀ y, X y ≤ 1)
    (b δ : ℝ) (hb : 4 ≤ b) (hd : 0 < δ) (t : ℝ) :
    let Y := fun y => max (X y) (-(2*b))
    let a := ∫ y, Y y ∂μ
    let V := ∫ y, (Y y-a)^2 ∂μ
    0 ≤ a → a ≤ 2*b/(M:ℝ)^2 → δ/2 ≤ V →
    Φ ((t-2*b/M)/√((M:ℝ)*V)) - 4*b/√((M:ℝ)*δ) ≤
      (iid μ M).real {ω | (∑ i, X (ω i)) ≤ t} := by
  intro Y a V ha hb' hv
  have hn' : 0 < M := by omega
  have hM : 0 < (M:ℝ) := Nat.cast_pos.mpr hn'
  have hy : Measurable Y := hm.max measurable_const
  have hyl (y : Ω) : -(2*b) ≤ Y y := le_max_right _ _
  have hyu (y : Ω) : Y y ≤ 1 := max_le (hu y) (by linarith)
  have iy : Integrable Y μ := by
    apply Integrable.of_bound hy.aestronglyMeasurable (2*b)
    apply Eventually.of_forall
    intro y
    rw [norm_eq_abs,abs_le]
    exact ⟨hyl y, (hyu y).trans (by linarith)⟩
  have ha' : a ≤ 1 := by
    have h := integral_mono iy (integrable_const (1:ℝ)) hyu
    simpa [a] using h
  let Z := fun y => Y y-a
  have hz : Measurable Z := hy.sub measurable_const
  have iz : Integrable Z μ := iy.sub (integrable_const _)
  have h1 : (∫ y, Z y ∂μ) = 0 := by
    unfold Z
    rw [integral_sub iy (integrable_const _)]
    simp [a]
  have h2 (y : Ω) : |Z y| ≤ 2*b+1 := by
    rw [abs_le]
    unfold Z
    constructor <;> linarith [hyu y,hyl y]
  have i2 : Integrable (fun y => Z y^2) μ := by
    apply Integrable.of_bound (hz.pow_const _).aestronglyMeasurable ((2*b+1)^2)
    apply Eventually.of_forall
    intro y
    simpa [norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h2 y) 2
  have v : 0 < V := by linarith
  have h := standardized be M hn' Z hz iz h1 i2 V v rfl _ h2 ((t-2*b/M)/√((M:ℝ)*V))
  rw [div_mul_cancel₀ _ (by positivity : √((M:ℝ)*V) ≠ 0)] at h
  apply le_trans ((sub_le_sub_left (coefficient hM hd hv hb) _).trans h)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  change (∑ i, Z (ω i)) < t-2*b/M at hω
  simp only [Z,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hω
  have hm' : (M:ℝ)*a ≤ 2*b/M := by
    rw [le_div_iff₀ hM]
    rw [le_div_iff₀ (by positivity : 0 < (M:ℝ)^2)] at hb'
    linarith only [hb']
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (show X (ω i) ≤ Y (ω i) from le_max_left _ _)).trans (by linarith)

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Cdf
