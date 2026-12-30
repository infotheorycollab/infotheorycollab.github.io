import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.ScalarPoisson
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The leading constants for power-law envelopes, and the comparison of the letter sums
with the integrals defining them. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.EnvelopeUniversalRedundancy

/-- The properties of the two scalar functions used in the sum-integral comparison. -/
structure ScalarGrowth (h : ℝ → ℝ) : Prop where
  mono : Monotone h
  nonneg : ∀ a, 0 ≤ h a
  le_self : ∀ a, 0 ≤ a → h a ≤ a
  le_log : ∀ a, 0 ≤ a → h a ≤ Real.log (a + 2)

theorem scalarGrowth_regret : ScalarGrowth scalarRegret where
  mono := scalarRegret_mono
  nonneg := scalarRegret_nonneg
  le_self _ := scalarRegret_le_self
  le_log _ := scalarRegret_le_log

theorem scalarGrowth_redundancy : ScalarGrowth scalarRedundancy where
  mono := scalarRedundancy_mono
  nonneg := scalarRedundancy_nonneg
  le_self a ha := (scalarRedundancy_le_scalarRegret a).trans (scalarRegret_le_self ha)
  le_log a ha := (scalarRedundancy_le_scalarRegret a).trans (scalarRegret_le_log ha)

/-- The integral of a scalar function along the power-law envelope. -/
noncomputable def envelopeConstant (h : ℝ → ℝ) (α C : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), h (C * x ^ (-α))

variable {h : ℝ → ℝ} (hh : ScalarGrowth h) {α D : ℝ}

theorem powerCap_antitone (hα : 0 ≤ α) (hD : 0 ≤ D) :
    AntitoneOn (fun x : ℝ => D * x ^ (-α)) (Ioi 0) := fun x hx y _ hxy =>
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)) hD

include hh

theorem scalar_antitone (hα : 0 ≤ α) (hD : 0 ≤ D) :
    AntitoneOn (fun x : ℝ => h (D * x ^ (-α))) (Ioi 0) := fun _ hx _ hy hxy =>
  hh.mono (powerCap_antitone hα hD hx hy hxy)

private theorem scalar_measurable (hα : 0 ≤ α) (hD : 0 ≤ D) {s : Set ℝ} (hs : s ⊆ Ioi 0)
    (hms : MeasurableSet s) :
    AEStronglyMeasurable (fun x : ℝ => h (D * x ^ (-α))) (volume.restrict s) :=
  (aemeasurable_restrict_of_antitoneOn hms ((scalar_antitone hh hα hD).mono hs)).aestronglyMeasurable

private theorem scalar_le_near_zero (hD : 0 ≤ D) {x : ℝ} (hx : 0 < x)
    (hx1 : x ≤ 1) (hα : 0 ≤ α) : h (D * x ^ (-α)) ≤ Real.log (D + 2) - α * Real.log x := by
  have hp : 1 ≤ x ^ (-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 (by linarith)
  refine (hh.le_log _ (by positivity)).trans ?_
  have : D * x ^ (-α) + 2 ≤ (D + 2) * x ^ (-α) := by nlinarith
  refine (Real.log_le_log (by positivity) this).trans_eq ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hx]
  ring

omit hh in
private theorem log_integrableOn : IntegrableOn Real.log (Ioc (0 : ℝ) 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp intervalIntegral.intervalIntegrable_log'

theorem scalar_near_zero (hα : 0 ≤ α) (hD : 0 ≤ D) :
    IntegrableOn (fun x : ℝ => h (D * x ^ (-α))) (Ioc 0 1) ∧
      ∫ x in Ioc (0 : ℝ) 1, h (D * x ^ (-α)) ≤ Real.log (D + 2) + α := by
  have hc : IntegrableOn (fun _ : ℝ => Real.log (D + 2)) (Ioc (0 : ℝ) 1) :=
    integrableOn_const (by simp)
  have hl : IntegrableOn (fun x : ℝ => α * Real.log x) (Ioc (0 : ℝ) 1) :=
    Integrable.const_mul log_integrableOn α
  have hb : IntegrableOn (fun x : ℝ => Real.log (D + 2) - α * Real.log x) (Ioc 0 1) := hc.sub hl
  have hi : IntegrableOn (fun x : ℝ => h (D * x ^ (-α))) (Ioc 0 1) := by
    refine hb.mono' (scalar_measurable hh hα hD Ioc_subset_Ioi_self measurableSet_Ioc) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
    rw [Real.norm_of_nonneg (hh.nonneg _)]
    exact scalar_le_near_zero hh hD hx.1 hx.2 hα
  refine ⟨hi, (setIntegral_mono_on hi hb measurableSet_Ioc fun x hx =>
    scalar_le_near_zero hh hD hx.1 hx.2 hα).trans_eq ?_⟩
  have e1 : ∫ x in Ioc (0 : ℝ) 1, Real.log x = -1 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_log]
    simp
  rw [integral_sub hc hl, integral_const_mul, e1]
  simp

theorem scalar_tail_integrable (hα : 1 < α) (hD : 0 ≤ D) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => h (D * x ^ (-α))) (Ioi c) := by
  have hi : IntegrableOn (fun x : ℝ => D * x ^ (-α)) (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hc).const_mul D
  refine hi.mono' (scalar_measurable hh (by linarith) hD (Ioi_subset_Ioi hc.le) measurableSet_Ioi) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
  have hx0 : (0 : ℝ) < x := hc.trans hx
  rw [Real.norm_of_nonneg (hh.nonneg _)]
  exact hh.le_self _ (by positivity)

theorem scalar_integrable (hα : 1 < α) (hD : 0 ≤ D) :
    IntegrableOn (fun x : ℝ => h (D * x ^ (-α))) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ))]
  exact (scalar_near_zero hh (by linarith) hD).1.union (scalar_tail_integrable hh hα hD one_pos)

theorem envelopeConstant_split (hα : 1 < α) (hD : 0 ≤ D) :
    envelopeConstant h α D = (∫ x in Ioc (0 : ℝ) 1, h (D * x ^ (-α))) +
      ∫ x in Ioi (1 : ℝ), h (D * x ^ (-α)) := by
  unfold envelopeConstant
  rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (scalar_near_zero hh (by linarith) hD).1 (scalar_tail_integrable hh hα hD one_pos),
    Ioc_union_Ioi_eq_Ioi zero_le_one]

/-- The letter sum lies between the integral minus a logarithm and the integral. -/
theorem letter_sum_bounds (hα : 1 < α) (hD : 0 ≤ D) :
    envelopeConstant h α D - (Real.log (D + 2) + α) ≤
        ∑' j : ℕ, h (D * ((j + 1 : ℕ) : ℝ) ^ (-α)) ∧
      ∑' j : ℕ, h (D * ((j + 1 : ℕ) : ℝ) ^ (-α)) ≤ envelopeConstant h α D := by
  have hα0 : 0 ≤ α := by linarith
  have hint := scalar_integrable hh hα hD
  set φ : ℝ → ℝ := fun x => h (D * x ^ (-α)) with hφ
  have hanti : AntitoneOn φ (Ioi 0) := scalar_antitone hh hα0 hD
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => hh.nonneg _
  have hpart (N : ℕ) : ∑ j ∈ Finset.range N, φ ((j + 1 : ℕ) : ℝ) ≤ ∫ x in Ioi (0 : ℝ), φ x := by
    have h1 : IntegrableOn φ (Icc 0 (0 + (N : ℝ))) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact hint.mono_set Ioc_subset_Ioi_self
    have h2 := AntitoneOn.sum_le_integral_of_integrableOn (f := φ) (x₀ := 0) (a := N)
      (hanti.mono Ioc_subset_Ioi_self) h1
    simp only [zero_add] at h2
    refine h2.trans ?_
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
    exact setIntegral_mono_set hint (Eventually.of_forall hφ0) Ioc_subset_Ioi_self.eventuallySubset
  have hsum : Summable fun j : ℕ => φ ((j + 1 : ℕ) : ℝ) :=
    summable_of_sum_range_le (fun _ => hφ0 _) hpart
  refine ⟨?_, hsum.tsum_le_of_sum_range_le hpart⟩
  have h1 := (scalar_near_zero hh hα0 hD).2
  have h2 := AntitoneOn.integral_le_tsum_comp_add (f := φ) 1
    (hanti.mono fun x hx => by
      have : (1 : ℝ) ≤ x := by simpa using hx
      exact mem_Ioi.mpr (by linarith))
    ((summable_nat_add_iff (f := fun j : ℕ => φ (j : ℝ)) 1).mp hsum) fun x _ => hφ0 x
  rw [envelopeConstant_split hh hα hD]
  have h3 : ∫ x in Ioi (1 : ℝ), φ x ≤ ∑' j : ℕ, φ ((j + 1 : ℕ) : ℝ) := by simpa using h2
  linarith

omit hh in
/-- Scaling of the constant in the envelope level. -/
theorem envelopeConstant_scale (h : ℝ → ℝ) {α C t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    envelopeConstant h α (t * C) = t ^ (1 / α) * envelopeConstant h α C := by
  unfold envelopeConstant
  have hb : 0 < t ^ (-(1 / α)) := by positivity
  have h1 := integral_comp_mul_left_Ioi (fun x : ℝ => h (C * x ^ (-α))) 0 hb
  rw [mul_zero] at h1
  have h2 : ∫ x in Ioi (0 : ℝ), h (C * (t ^ (-(1 / α)) * x) ^ (-α)) =
      ∫ x in Ioi (0 : ℝ), h (t * C * x ^ (-α)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) < x := hx
    show h (C * (t ^ (-(1 / α)) * x) ^ (-α)) = h (t * C * x ^ (-α))
    rw [Real.mul_rpow hb.le hx0.le, ← Real.rpow_mul ht.le]
    have : -(1 / α) * -α = 1 := by field_simp
    rw [this, Real.rpow_one]
    congr 1
    ring
  rw [← h2, h1, smul_eq_mul, Real.rpow_neg ht.le, inv_inv]

omit hh in
theorem envelopeConstant_eq_mul (h : ℝ → ℝ) {α C : ℝ} (hα : 0 < α) (hC : 0 < C) :
    envelopeConstant h α C = C ^ (1 / α) * envelopeConstant h α 1 := by
  have := envelopeConstant_scale h (C := 1) hα hC
  rwa [mul_one] at this

omit hh in
theorem integral_rpow_tail {b c : ℝ} (hb : 1 < b) (hc : 0 < c) :
    ∫ x in Ioi c, x ^ (-b) = c ^ (1 - b) / (b - 1) := by
  rw [integral_Ioi_rpow_of_lt (by linarith) hc]
  have h1 : -b + 1 = 1 - b := by ring
  have h2 : (1 : ℝ) - b ≠ 0 := by linarith
  have h3 : b - 1 ≠ 0 := by linarith
  rw [h1, div_eq_div_iff h2 h3]
  ring

theorem envelopeConstant_nonneg (α C : ℝ) : 0 ≤ envelopeConstant h α C :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ => hh.nonneg _

/-- Behaviour of the normalized constant when the exponent is close to one, for a scalar
function with slope `l` at the origin. -/
theorem envelopeConstant_near_one {l : ℝ} (hα : 1 < α) (hα2 : α ≤ 2)
    (hup : ∀ a, 0 ≤ a → h a ≤ l * a) (hlo : ∀ a, 0 ≤ a → a ≤ 1 → l * a - a ^ 2 ≤ h a) :
    |envelopeConstant h α 1 - l / (α - 1)| ≤ 5 := by
  rw [envelopeConstant_split hh hα zero_le_one]
  have h1 := (scalar_near_zero hh (α := α) (D := 1) (by linarith) zero_le_one).2
  have h0 : 0 ≤ ∫ x in Ioc (0 : ℝ) 1, h (1 * x ^ (-α)) :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ => hh.nonneg _
  have hlog : Real.log ((1 : ℝ) + 2) ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 2 by norm_num)
    linarith
  have hti := scalar_tail_integrable hh hα zero_le_one one_pos
  have i1 : IntegrableOn (fun x : ℝ => l * x ^ (-α)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul l
  have i2 : IntegrableOn (fun x : ℝ => x ^ (-(2 * α))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have v1 : ∫ x in Ioi (1 : ℝ), l * x ^ (-α) = l / (α - 1) := by
    rw [integral_const_mul, integral_rpow_tail hα one_pos, Real.one_rpow]; ring
  have v2 : ∫ x in Ioi (1 : ℝ), x ^ (-(2 * α)) ≤ 1 := by
    rw [integral_rpow_tail (by linarith) one_pos, Real.one_rpow, div_le_one (by linarith)]
    linarith
  have u1 : ∫ x in Ioi (1 : ℝ), h (1 * x ^ (-α)) ≤ l / (α - 1) := by
    rw [← v1]
    refine setIntegral_mono_on hti i1 measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) < x := one_pos.trans hx
    rw [one_mul]
    exact hup _ (by positivity)
  have u2 : l / (α - 1) - 1 ≤ ∫ x in Ioi (1 : ℝ), h (1 * x ^ (-α)) := by
    have : l / (α - 1) - ∫ x in Ioi (1 : ℝ), x ^ (-(2 * α)) ≤
        ∫ x in Ioi (1 : ℝ), h (1 * x ^ (-α)) := by
      rw [← v1, ← integral_sub i1 i2]
      refine setIntegral_mono_on (i1.sub i2) hti measurableSet_Ioi fun x hx => ?_
      have hx1 : (1 : ℝ) < x := hx
      have hx0 : (0 : ℝ) < x := one_pos.trans hx1
      have e : x ^ (-(2 * α)) = (x ^ (-α)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
      rw [one_mul, e]
      exact hlo _ (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by linarith))
    linarith
  rw [abs_le]
  constructor <;> linarith

omit hh

theorem scalarRedundancy_le' (a : ℝ) (ha : 0 ≤ a) : scalarRedundancy a ≤ (Real.exp 1)⁻¹ * a :=
  (scalarRedundancy_le ha).trans_eq (by ring)

theorem scalarRedundancy_ge' (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (Real.exp 1)⁻¹ * a - a ^ 2 ≤ scalarRedundancy a :=
  (le_of_eq (by ring)).trans (scalarRedundancy_ge ha ha1)

/-- The redundancy constant is positive. -/
theorem redundancyConstant_pos {α C : ℝ} (hα : 1 < α) (hC : 0 < C) :
    0 < envelopeConstant scalarRedundancy α C := by
  have hα0 : 0 < α := by linarith
  rw [envelopeConstant_eq_mul _ hα0 hC]
  refine mul_pos (by positivity) ?_
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  set a₀ : ℝ := (2 * Real.exp 1)⁻¹ with ha₀
  have ha0 : 0 < a₀ := by positivity
  have ha1 : a₀ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hc0 : 0 < scalarRedundancy a₀ := by
    refine lt_of_lt_of_le ?_ (scalarRedundancy_ge' a₀ ha0.le ha1)
    have : (Real.exp 1)⁻¹ = 2 * a₀ := by rw [ha₀]; field_simp
    rw [this]
    nlinarith
  set X : ℝ := a₀ ^ (-(1 / α)) with hX
  have hX0 : 0 < X := by positivity
  have hint := scalar_integrable scalarGrowth_redundancy hα zero_le_one
  have h1 : ∫ _ in Ioc (0 : ℝ) X, scalarRedundancy a₀ ≤
      ∫ x in Ioc (0 : ℝ) X, scalarRedundancy (1 * x ^ (-α)) := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set Ioc_subset_Ioi_self)
      measurableSet_Ioc fun x hx => scalarRedundancy_mono ?_
    rw [one_mul]
    have : X ^ (-α) = a₀ := by
      rw [hX, ← Real.rpow_mul ha0.le]
      have : -(1 / α) * -α = 1 := by field_simp
      rw [this, Real.rpow_one]
    rw [← this]
    exact Real.rpow_le_rpow_of_nonpos hx.1 hx.2 (by linarith)
  have h2 : ∫ x in Ioc (0 : ℝ) X, scalarRedundancy (1 * x ^ (-α)) ≤
      envelopeConstant scalarRedundancy α 1 :=
    setIntegral_mono_set hint (Eventually.of_forall fun _ => scalarRedundancy_nonneg _)
      Ioc_subset_Ioi_self.eventuallySubset
  refine lt_of_lt_of_le ?_ (h1.trans h2)
  rw [setIntegral_const]
  simp only [Real.volume_real_Ioc_of_le hX0.le, sub_zero, smul_eq_mul]
  positivity

/-- An explicit gap between the two leading constants. -/
theorem constant_gap {α C : ℝ} (hα : 1 < α) (hC : 0 < C) :
    C ^ (1 / α) * 2 ^ (1 / α - 1) / (α - 1) * (1 / 2 - (Real.exp 1)⁻¹) ≤
      envelopeConstant scalarRegret α C - envelopeConstant scalarRedundancy α C := by
  have hα0 : 0 < α := by linarith
  rw [envelopeConstant_eq_mul scalarRegret hα0 hC, envelopeConstant_eq_mul scalarRedundancy hα0 hC,
    ← mul_sub]
  have i1 := scalar_integrable scalarGrowth_regret hα zero_le_one
  have i2 := scalar_integrable scalarGrowth_redundancy hα zero_le_one
  set X : ℝ := 2 ^ (1 / α) with hX
  have hX0 : 0 < X := by positivity
  set l : ℝ := 1 / 2 - (Real.exp 1)⁻¹ with hl
  have hmain : l * (2 ^ (1 / α - 1) / (α - 1)) ≤
      envelopeConstant scalarRegret α 1 - envelopeConstant scalarRedundancy α 1 := by
    unfold envelopeConstant
    rw [← integral_sub i1 i2]
    have v : ∫ x in Ioi X, l * x ^ (-α) = l * (2 ^ (1 / α - 1) / (α - 1)) := by
      rw [integral_const_mul, integral_rpow_tail hα hX0, hX, ← Real.rpow_mul (by norm_num)]
      congr 3
      field_simp
    rw [← v]
    have hsub : Ioi X ⊆ Ioi 0 := Ioi_subset_Ioi hX0.le
    refine le_trans ?_ (setIntegral_mono_set (i1.sub i2) (Eventually.of_forall fun x =>
      sub_nonneg.mpr (scalarRedundancy_le_scalarRegret _)) hsub.eventuallySubset)
    refine setIntegral_mono_on ((integrableOn_Ioi_rpow_of_lt (by linarith) hX0).const_mul l)
      ((i1.sub i2).mono_set hsub) measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) < x := hX0.trans hx
    have hxa : x ^ (-α) ≤ 1 / 2 := by
      have h1 := Real.rpow_le_rpow_of_nonpos hX0 (le_of_lt hx) (show -α ≤ 0 by linarith)
      have h2 : X ^ (-α) = 1 / 2 := by
        rw [hX, ← Real.rpow_mul (by norm_num)]
        have : 1 / α * -α = -1 := by field_simp
        rw [this, Real.rpow_neg_one]; norm_num
      rwa [h2] at h1
    have ha : 0 ≤ x ^ (-α) := by positivity
    simp only [Pi.sub_apply, one_mul]
    have h1 := scalarRegret_ge ha (by linarith)
    have h2 := scalarRedundancy_le' _ ha
    rw [hl]
    nlinarith
  calc _ = C ^ (1 / α) * (l * (2 ^ (1 / α - 1) / (α - 1))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmain (by positivity)

/-- The gap is strictly positive, so the two constants differ for every envelope. -/
theorem redundancyConstant_lt_regretConstant {α C : ℝ} (hα : 1 < α) (hC : 0 < C) :
    envelopeConstant scalarRedundancy α C < envelopeConstant scalarRegret α C := by
  have h := constant_gap hα hC
  have h1 : 0 < α - 1 := by linarith
  have h2 : 0 < 1 / 2 - (Real.exp 1)⁻¹ := by
    have h27 : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have := inv_strictAnti₀ (by norm_num) h27
    linarith
  have h3 : 0 < C ^ (1 / α) * 2 ^ (1 / α - 1) / (α - 1) * (1 / 2 - (Real.exp 1)⁻¹) := by positivity
  linarith

/-- The ratio of the constants tends to `e` when the exponent decreases to one. -/
theorem constant_ratio_tendsto {C : ℝ} (hC : 0 < C) :
    Tendsto (fun α => envelopeConstant scalarRegret α C / envelopeConstant scalarRedundancy α C)
      (𝓝[>] 1) (𝓝 (Real.exp 1)) := by
  have hz : Tendsto (fun α : ℝ => 5 * (α - 1)) (𝓝[>] 1) (𝓝 0) := by
    have : Tendsto (fun α : ℝ => 5 * (α - 1)) (𝓝 1) (𝓝 (5 * (1 - 1))) :=
      (tendsto_id.sub tendsto_const_nhds).const_mul 5
    rw [sub_self, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ α : ℝ in 𝓝[>] 1, 1 < α ∧ α ≤ 2 :=
    (eventually_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (by norm_num)))
  have key (h : ℝ → ℝ) (l : ℝ) (hb : ∀ α, 1 < α → α ≤ 2 →
      |envelopeConstant h α 1 - l / (α - 1)| ≤ 5) :
      Tendsto (fun α => (α - 1) * envelopeConstant h α 1) (𝓝[>] 1) (𝓝 l) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hev.mono fun α hα => ?_) hz
    have h1 : 0 < α - 1 := by linarith [hα.1]
    have e : (α - 1) * envelopeConstant h α 1 - l =
        (α - 1) * (envelopeConstant h α 1 - l / (α - 1)) := by field_simp
    rw [e, norm_mul, Real.norm_of_nonneg h1.le, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb α hα.1 hα.2) h1.le
  have k1 := key scalarRegret 1 fun α h1 h2 => envelopeConstant_near_one scalarGrowth_regret h1 h2
    (fun a ha => by rw [one_mul]; exact scalarRegret_le_self ha)
    (fun a ha ha1 => by rw [one_mul]; exact scalarRegret_ge ha ha1)
  have k2 := key scalarRedundancy (Real.exp 1)⁻¹ fun α h1 h2 =>
    envelopeConstant_near_one scalarGrowth_redundancy h1 h2 scalarRedundancy_le' scalarRedundancy_ge'
  have h3 := k1.div k2 (by positivity)
  rw [one_div, inv_inv] at h3
  refine h3.congr' (hev.mono fun α hα => ?_)
  have h1 : 0 < α - 1 := by linarith [hα.1]
  have hα0 : 0 < α := by linarith [hα.1]
  simp only [Pi.div_apply]
  rw [envelopeConstant_eq_mul scalarRegret hα0 hC, envelopeConstant_eq_mul scalarRedundancy hα0 hC,
    mul_div_mul_left _ _ h1.ne', mul_div_mul_left _ _ (by positivity)]

end InfoTheory.PaperProofs.EnvelopeUniversalRedundancy
