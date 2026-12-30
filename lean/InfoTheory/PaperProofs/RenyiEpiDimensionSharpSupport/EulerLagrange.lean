import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.Defs
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.RadialConv
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.SharpYoung
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.HighDimSharpness
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.Compactness

/-!
# Theorem 1 (`thm:el`) and Proposition 3 (`prop:apriori`)

Proves:
1. `conv_C0_of_LAlpha_LAlphaConj`: for `u ∈ L^α(ℝ^d)` and `v ∈ L^{α'}(ℝ^d)` (`α > 1`),
   `x ↦ ∫ y, u y * v (x - y)` is bounded, continuous, and vanishes at infinity (`C₀(ℝ^d)`).
2. `first_variation_rpow_integral`: right-derivative of `t ↦ ∫ (u + t ψ)^α` at `t = 0⁺`.
3. **Theorem 1 (`thm_el`)**: Every minimizing pair `(f, g)` of `R_β` admits bounded, continuous,
   compactly supported representatives satisfying the coupled Euler–Lagrange equations
   `eq:el-f`--`eq:el-g` pointwise everywhere; if `f, g` agree a.e. with radial nonincreasing
   functions, the continuous representatives are radial nonincreasing and their positive sets
   are nonempty open Euclidean balls centered at the origin.
4. **Proposition 3 (`prop_apriori`)**: Explicit a priori height and support-volume bounds
   for any normalized continuous radial nonincreasing minimizing pair of `R_1`, given any
   upper bound `r ∈ [c_d(α), 1)`.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal Pointwise

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

open InfoTheory InfoTheory.Problems.RenyiEntropyPowerSharp

/-- Reflected function `ǔ(x) = u(-x)`. -/
def reflectFun {d : ℕ} (u : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ := fun x => u (-x)

/-- Two-term Hölder inequality via AM-GM for `u ∈ L^p`, `v ∈ L^q` (`1/p + 1/q = 1`). -/
lemma integral_abs_mul_le_holder {d : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) {u v : (Fin d → ℝ) → ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (hv_meas : AEStronglyMeasurable v volume)
    (hu_p : Integrable (fun x => |u x| ^ p) volume)
    (hv_q : Integrable (fun x => |v x| ^ q) volume) :
    Integrable (fun x => u x * v x) volume ∧
    |∫ x, u x * v x| ≤ (∫ x, |u x| ^ p) ^ (1 / p) * (∫ x, |v x| ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  set U := ∫ x, |u x| ^ p
  set V := ∫ x, |v x| ^ q
  have hU_nn : 0 ≤ U := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) p
  have hV_nn : 0 ≤ V := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) q
  have hdom0 : Integrable (fun x => (1 / p) * |u x| ^ p + (1 / q) * |v x| ^ q) volume :=
    (hu_p.const_mul (1 / p)).add (hv_q.const_mul (1 / q))
  have hint_uv : Integrable (fun x => u x * v x) volume := by
    refine hdom0.mono' (hu_meas.mul hv_meas) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ 1 / p by positivity)
      (show 0 ≤ 1 / q by positivity) (Real.rpow_nonneg (abs_nonneg (u x)) p)
      (Real.rpow_nonneg (abs_nonneg (v x)) q) hpq
    rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
      mul_one_div_cancel hp0.ne', mul_one_div_cancel hq0.ne', Real.rpow_one, Real.rpow_one] at h1
    exact h1
  refine ⟨hint_uv, ?_⟩
  by_cases hzero : U = 0 ∨ V = 0
  · have hae0 : (fun x => u x * v x) =ᵐ[volume] 0 := by
      rcases hzero with hU0 | hV0
      · have hae := (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) p) hu_p).mp hU0
        filter_upwards [hae] with x hx
        change |u x| ^ p = 0 at hx
        rw [abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp0.ne').mp hx), zero_mul]; rfl
      · have hae := (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) q) hv_q).mp hV0
        filter_upwards [hae] with x hx
        change |v x| ^ q = 0 at hx
        rw [abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hq0.ne').mp hx), mul_zero]; rfl
    rw [integral_congr_ae hae0]; simp only [Pi.zero_apply, integral_zero, abs_zero]
    exact mul_nonneg (Real.rpow_nonneg hU_nn _) (Real.rpow_nonneg hV_nn _)
  · push Not at hzero
    have hU_pos : 0 < U := lt_of_le_of_ne hU_nn (Ne.symm hzero.1)
    have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hzero.2)
    set A0 := U ^ (1 / p) * V ^ (1 / q)
    have hA0_pos : 0 < A0 := by positivity
    have hpt : ∀ x, |u x * v x| ≤ A0 * ((1 / p) * (|u x| ^ p / U) + (1 / q) * (|v x| ^ q / V)) := fun x => by
      have h1 := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ 1 / p by positivity)
        (show 0 ≤ 1 / q by positivity) (div_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) p) hU_pos.le)
        (div_nonneg (Real.rpow_nonneg (abs_nonneg (v x)) q) hV_pos.le) hpq
      have h2 := mul_le_mul_of_nonneg_left h1 hA0_pos.le
      refine le_trans (le_of_eq ?_) h2
      rw [abs_mul, Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) p) hU_pos.le,
        Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) q) hV_pos.le,
        ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
        mul_one_div_cancel hp0.ne', mul_one_div_cancel hq0.ne', Real.rpow_one, Real.rpow_one]
      dsimp only [A0]
      field_simp [(Real.rpow_pos_of_pos hU_pos _).ne', (Real.rpow_pos_of_pos hV_pos _).ne']
    have hrhs_int : Integrable (fun x => A0 * ((1 / p) * (|u x| ^ p / U) + (1 / q) * (|v x| ^ q / V))) volume :=
      (((hu_p.div_const U).const_mul (1 / p)).add ((hv_q.div_const V).const_mul (1 / q))).const_mul A0
    calc |∫ x, u x * v x| ≤ ∫ x, |u x * v x| := abs_integral_le_integral_abs
      _ ≤ ∫ x, A0 * ((1 / p) * (|u x| ^ p / U) + (1 / q) * (|v x| ^ q / V)) :=
          integral_mono hint_uv.abs hrhs_int hpt
      _ = A0 * ((1 / p) * (U / U) + (1 / q) * (V / V)) := by
          rw [integral_const_mul, integral_add ((hu_p.div_const U).const_mul _) ((hv_q.div_const V).const_mul _),
            integral_const_mul, integral_const_mul, integral_div, integral_div]
      _ = A0 := by rw [div_self hU_pos.ne', div_self hV_pos.ne', mul_one, mul_one, hpq, mul_one]

/-- Convolution of `u ∈ L^p(ℝ^d)` and `v ∈ L^q(ℝ^d)` (`1/p + 1/q = 1`, `p, q > 1`) is
continuous, bounded, and vanishes at infinity (`C₀(ℝ^d)`). -/
lemma conv_C0_of_Lp_Lq {d : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {u v : (Fin d → ℝ) → ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (hv_meas : AEStronglyMeasurable v volume)
    (hu_p : Integrable (fun x => |u x| ^ p) volume)
    (hv_q : Integrable (fun x => |v x| ^ q) volume) :
    Continuous (fun x : Fin d → ℝ => ∫ y, u y * v (x - y)) ∧
    (∃ B : ℝ, ∀ x : Fin d → ℝ, |∫ y, u y * v (x - y)| ≤ B) ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ x : Fin d → ℝ, R < euclidNorm x →
      |∫ y, u y * v (x - y)| < ε) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  let W : (Fin d → ℝ) → ℝ := fun x => ∫ y, u y * v (x - y)
  have hv_shift : ∀ x : Fin d → ℝ, Integrable (fun y => |v (x - y)| ^ q) volume := fun x =>
    ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb (MeasurableEquiv.subLeft x).measurableEmbedding).mpr hv_q
  have hv_shift_val : ∀ x : Fin d → ℝ, (∫ y, |v (x - y)| ^ q) = ∫ y, |v y| ^ q := fun x =>
    integral_sub_left_eq_self (fun z => |v z| ^ q) volume x
  have hv_shift_meas : ∀ x : Fin d → ℝ, AEStronglyMeasurable (fun y => v (x - y)) volume := fun x =>
    hv_meas.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  -- Boundedness directly from Hölder
  have hbdd : ∀ x : Fin d → ℝ, |W x| ≤ (∫ y, |u y| ^ p) ^ (1 / p) * (∫ y, |v y| ^ q) ^ (1 / q) := fun x => by
    have ⟨_, hle⟩ := integral_abs_mul_le_holder hp hq hpq hu_meas (hv_shift_meas x) hu_p (hv_shift x)
    rwa [hv_shift_val x] at hle
  -- Convert `Integrable (|u|^p)` to `MemLp u (ENNReal.ofReal p) volume`
  have hmemLp_of : ∀ {r : ℝ} (hr : 0 < r) {w : (Fin d → ℝ) → ℝ},
      AEStronglyMeasurable w volume → Integrable (fun x => |w x| ^ r) volume →
      MemLp w (ENNReal.ofReal r) volume := by
    intro r hr w hw_m hw_int
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top hw_m]
    rw [ENNReal.toReal_ofReal hr.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have heq : (∫⁻ x, ‖w x‖ₑ ^ r) = ∫⁻ x, ENNReal.ofReal (|w x| ^ r) := by
      refine lintegral_congr fun x => ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) r)]
    exact ENNReal.ofReal_ne_top
  have heLp_to_int : ∀ {r : ℝ} (hr : 0 < r) {w : (Fin d → ℝ) → ℝ} {δ : ℝ} (hδ : 0 < δ),
      MemLp w (ENNReal.ofReal r) volume → eLpNorm w (ENNReal.ofReal r) volume ≤ ENNReal.ofReal δ →
      Integrable (fun x => |w x| ^ r) volume ∧ (∫ x, |w x| ^ r) ^ (1 / r) ≤ δ := by
    intro r hr w δ hδ hw_lp hle
    have hl : (∫⁻ x, ENNReal.ofReal (|w x| ^ r)) ^ (1 / r) ≤ ENNReal.ofReal δ := by
      have heq : (∫⁻ x, ‖w x‖ₑ ^ r) = ∫⁻ x, ENNReal.ofReal (|w x| ^ r) := by
        refine lintegral_congr fun x => ?_
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
      rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top hw_lp.aestronglyMeasurable,
        ENNReal.toReal_ofReal hr.le, heq] at hle
    have hlt_top : (∫⁻ x, ENNReal.ofReal (|w x| ^ r)) < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hl
      exact not_le_of_gt ENNReal.ofReal_lt_top hl
    have hint : Integrable (fun x => |w x| ^ r) volume := by
      refine ⟨((Real.continuous_rpow_const hr.le).comp continuous_abs).comp_aestronglyMeasurable hw_lp.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have : (∫⁻ x, ‖|w x| ^ r‖ₑ) = ∫⁻ x, ENNReal.ofReal (|w x| ^ r) :=
        lintegral_congr fun x => Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) r)
      rwa [this]
    refine ⟨hint, ?_⟩
    have hint_eq := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg (w x)) r)
    rw [← hint_eq] at hl
    have hnn_int : 0 ≤ ∫ x : Fin d → ℝ, |w x| ^ r :=
      integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg (w x)) r
    have hrpow_eq := ENNReal.ofReal_rpow_of_nonneg hnn_int (show 0 ≤ 1 / r by positivity)
    rw [hrpow_eq] at hl
    exact (ENNReal.ofReal_le_ofReal_iff hδ.le).mp hl
  -- Key approximation: for every `ε > 0`, there exist `u₀, v₀ ∈ C_c(ℝ^d)` such that
  -- `W₀(x) = ∫ y, u₀ y * v₀ (x - y)` is continuous, compactly supported, and `∀ x, |W x - W₀ x| < ε`!
  have happrox : ∀ ε : ℝ, 0 < ε → ∃ W₀ : (Fin d → ℝ) → ℝ,
      Continuous W₀ ∧ HasCompactSupport W₀ ∧ ∀ x : Fin d → ℝ, |W x - W₀ x| < ε := by
    intro ε hε
    have hu_lp := hmemLp_of hp0 hu_meas hu_p
    have hv_lp := hmemLp_of hq0 hv_meas hv_q
    set Nv := (∫ y, |v y| ^ q) ^ (1 / q) + 1
    have hNv_nn : 0 ≤ ∫ y : Fin d → ℝ, |v y| ^ q := integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg (v y)) q
    have hNv_pos : 0 < Nv := by dsimp only [Nv]; linarith [Real.rpow_nonneg hNv_nn (1 / q)]
    set δ₁ := ε / (3 * Nv)
    have hδ₁_pos : 0 < δ₁ := by positivity
    obtain ⟨u₀, hu₀_supp, hu₀_err, hu₀_cont, hu₀_lp⟩ :=
      hu_lp.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofReal_ne_top (ε := ENNReal.ofReal δ₁)
        (ENNReal.ofReal_pos.mpr hδ₁_pos).ne'
    have ⟨hdu_int, hdu_le⟩ := heLp_to_int hp0 hδ₁_pos (hu_lp.sub hu₀_lp) hu₀_err
    have ⟨hu₀_p, _⟩ := heLp_to_int hp0 (show 0 < (eLpNorm u₀ (ENNReal.ofReal p) volume).toReal + 1 by positivity)
      hu₀_lp (by
        calc eLpNorm u₀ (ENNReal.ofReal p) volume
            = ENNReal.ofReal (eLpNorm u₀ (ENNReal.ofReal p) volume).toReal := (ENNReal.ofReal_toReal hu₀_lp.eLpNorm_ne_top).symm
          _ ≤ ENNReal.ofReal ((eLpNorm u₀ (ENNReal.ofReal p) volume).toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith))
    set Nu₀ := (∫ y, |u₀ y| ^ p) ^ (1 / p) + 1
    have hNu₀_nn : 0 ≤ ∫ y : Fin d → ℝ, |u₀ y| ^ p := integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg (u₀ y)) p
    have hNu₀_pos : 0 < Nu₀ := by dsimp only [Nu₀]; linarith [Real.rpow_nonneg hNu₀_nn (1 / p)]
    set δ₂ := ε / (3 * Nu₀)
    have hδ₂_pos : 0 < δ₂ := by positivity
    obtain ⟨v₀, hv₀_supp, hv₀_err, hv₀_cont, hv₀_lp⟩ :=
      hv_lp.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofReal_ne_top (ε := ENNReal.ofReal δ₂)
        (ENNReal.ofReal_pos.mpr hδ₂_pos).ne'
    have ⟨hdv_int, hdv_le⟩ := heLp_to_int hq0 hδ₂_pos (hv_lp.sub hv₀_lp) hv₀_err
    have ⟨hv₀_q, _⟩ := heLp_to_int hq0 (show 0 < (eLpNorm v₀ (ENNReal.ofReal q) volume).toReal + 1 by positivity)
      hv₀_lp (by
        calc eLpNorm v₀ (ENNReal.ofReal q) volume
            = ENNReal.ofReal (eLpNorm v₀ (ENNReal.ofReal q) volume).toReal := (ENNReal.ofReal_toReal hv₀_lp.eLpNorm_ne_top).symm
          _ ≤ ENNReal.ofReal ((eLpNorm v₀ (ENNReal.ofReal q) volume).toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith))
    let W₀ : (Fin d → ℝ) → ℝ := fun x => ∫ y, u₀ y * v₀ (x - y)
    -- `W₀` is continuous (DCT on compact support of `u₀`)
    have hW₀_cont : Continuous W₀ := by
      -- Since `v₀` is continuous with compact support, `|v₀|` is bounded by some `Mv`
      obtain ⟨Mv, hMv⟩ := hv₀_supp.exists_bound_of_continuous hv₀_cont
      have hdom : Integrable (fun y : Fin d → ℝ => |u₀ y| * Mv) volume :=
        (hu₀_cont.integrable_of_hasCompactSupport hu₀_supp).abs.mul_const Mv
      refine continuous_of_dominated (F := fun x y => u₀ y * v₀ (x - y))
        (fun x => (hu₀_cont.mul (hv₀_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
        (fun x => Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hMv (x - y)) (abs_nonneg _))
        hdom (Eventually.of_forall fun y =>
          continuous_const.mul (hv₀_cont.comp (continuous_id.sub continuous_const)))
    -- `W₀` has compact support (`tsupport W₀ ⊆ tsupport u₀ + tsupport v₀`)
    have hW₀_supp : HasCompactSupport W₀ := by
      have hK : IsCompact (tsupport u₀ + tsupport v₀) := IsCompact.add hu₀_supp hv₀_supp
      refine HasCompactSupport.of_support_subset_isCompact hK fun x hx => ?_
      by_contra hnot
      apply hx
      dsimp only [W₀]
      have hzero : ∀ y : Fin d → ℝ, u₀ y * v₀ (x - y) = 0 := fun y => by
        by_cases hy : y ∈ tsupport u₀
        · have hxy : x - y ∉ tsupport v₀ := fun hmem =>
            hnot ⟨y, hy, x - y, hmem, add_sub_cancel y x⟩
          have : v₀ (x - y) = 0 := image_eq_zero_of_notMem_tsupport hxy
          rw [this, mul_zero]
        · have : u₀ y = 0 := image_eq_zero_of_notMem_tsupport hy
          rw [this, zero_mul]
      simp [hzero]
    -- Uniform error bound `|W x - W₀ x| < ε`
    have herr : ∀ x : Fin d → ℝ, |W x - W₀ x| < ε := fun x => by
      have h1 := (integral_abs_mul_le_holder hp hq hpq hu_meas (hv_shift_meas x) hu_p (hv_shift x)).1
      have h2 := (integral_abs_mul_le_holder hp hq hpq hu₀_cont.aestronglyMeasurable (hv_shift_meas x) hu₀_p (hv_shift x)).1
      have hv₀_shift : Integrable (fun y => |v₀ (x - y)| ^ q) volume :=
        ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb (MeasurableEquiv.subLeft x).measurableEmbedding).mpr hv₀_q
      have h3 := (integral_abs_mul_le_holder hp hq hpq hu₀_cont.aestronglyMeasurable
        (hv₀_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable hu₀_p hv₀_shift).1
      have hsplit : W x - W₀ x =
          (∫ y, (u y - u₀ y) * v (x - y)) + (∫ y, u₀ y * (v (x - y) - v₀ (x - y))) := by
        dsimp only [W, W₀]
        have hs1 : (∫ y, (u y - u₀ y) * v (x - y)) = (∫ y, u y * v (x - y)) - ∫ y, u₀ y * v (x - y) := by
          simp_rw [sub_mul]; exact integral_sub h1 h2
        have hs2 : (∫ y, u₀ y * (v (x - y) - v₀ (x - y))) = (∫ y, u₀ y * v (x - y)) - ∫ y, u₀ y * v₀ (x - y) := by
          simp_rw [mul_sub]; exact integral_sub h2 h3
        rw [hs1, hs2]; ring
      have hdv_shift : Integrable (fun y => |v (x - y) - v₀ (x - y)| ^ q) volume :=
        ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb (MeasurableEquiv.subLeft x).measurableEmbedding).mpr hdv_int
      have hdv_shift_val : (∫ y, |v (x - y) - v₀ (x - y)| ^ q) = ∫ y, |v y - v₀ y| ^ q :=
        integral_sub_left_eq_self (fun z => |v z - v₀ z| ^ q) volume x
      have hle1 := (integral_abs_mul_le_holder hp hq hpq (hu_meas.sub hu₀_cont.aestronglyMeasurable)
        (hv_shift_meas x) hdu_int (hv_shift x)).2
      rw [hv_shift_val x] at hle1
      have hle2 := (integral_abs_mul_le_holder hp hq hpq hu₀_cont.aestronglyMeasurable
        ((hv_shift_meas x).sub (hv₀_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        hu₀_p hdv_shift).2
      change |∫ y, u₀ y * (v (x - y) - v₀ (x - y))| ≤
        (∫ y, |u₀ y| ^ p) ^ (1 / p) * (∫ y, |v (x - y) - v₀ (x - y)| ^ q) ^ (1 / q) at hle2
      rw [hdv_shift_val] at hle2
      have hb1 : (∫ y, |u y - u₀ y| ^ p) ^ (1 / p) * (∫ y, |v y| ^ q) ^ (1 / q) ≤ δ₁ * Nv :=
        mul_le_mul hdu_le (by dsimp only [Nv]; linarith) (Real.rpow_nonneg (integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) q) _) hδ₁_pos.le
      have hb2 : (∫ y, |u₀ y| ^ p) ^ (1 / p) * (∫ y, |v y - v₀ y| ^ q) ^ (1 / q) ≤ Nu₀ * δ₂ :=
        mul_le_mul (by dsimp only [Nu₀]; linarith) hdv_le (Real.rpow_nonneg (integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) q) _) hNu₀_pos.le
      have hδ1Nv : δ₁ * Nv = ε / 3 := by dsimp only [δ₁]; field_simp [hNv_pos.ne']
      have hNu0δ2 : Nu₀ * δ₂ = ε / 3 := by dsimp only [δ₂]; field_simp [hNu₀_pos.ne']
      rw [hsplit]
      calc |(∫ y, (u y - u₀ y) * v (x - y)) + ∫ y, u₀ y * (v (x - y) - v₀ (x - y))|
          ≤ |∫ y, (u y - u₀ y) * v (x - y)| + |∫ y, u₀ y * (v (x - y) - v₀ (x - y))| := abs_add_le _ _
        _ ≤ δ₁ * Nv + Nu₀ * δ₂ := add_le_add (hle1.trans hb1) (hle2.trans hb2)
        _ = ε / 3 + ε / 3 := by rw [hδ1Nv, hNu0δ2]
        _ < ε := by linarith
    exact ⟨W₀, hW₀_cont, hW₀_supp, herr⟩
  -- Deduce continuity of `W`, boundedness of `W`, and vanishing at infinity of `W`!
  refine ⟨?_, ⟨(∫ y, |u y| ^ p) ^ (1 / p) * (∫ y, |v y| ^ q) ^ (1 / q), hbdd⟩, ?_⟩
  · rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨W₀, hW₀_cont, _, hW₀_err⟩ := happrox (ε / 3) (by linarith)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hW₀_cont x (ε / 3) (by linarith)
    refine ⟨δ, hδ_pos, fun y hy => ?_⟩
    rw [Real.dist_eq]
    have h1 := hW₀_err y
    have h2 := hW₀_err x
    have h3 : |W₀ y - W₀ x| < ε / 3 := by simpa [Real.dist_eq] using hδ y hy
    have htri : |W y - W x| ≤ |W y - W₀ y| + |W₀ y - W₀ x| + |W x - W₀ x| := by
      have : W y - W x = (W y - W₀ y) + (W₀ y - W₀ x) - (W x - W₀ x) := by ring
      rw [this]
      calc |(W y - W₀ y) + (W₀ y - W₀ x) - (W x - W₀ x)|
          ≤ |(W y - W₀ y) + (W₀ y - W₀ x)| + |W x - W₀ x| := abs_sub _ _
        _ ≤ |W y - W₀ y| + |W₀ y - W₀ x| + |W x - W₀ x| := add_le_add (abs_add_le _ _) le_rfl
    linarith
  · intro ε hε
    obtain ⟨W₀, _, hW₀_supp, hW₀_err⟩ := happrox ε hε
    -- `tsupport W₀` is compact, hence bounded in `euclidNorm`!
    have hcont_norm : Continuous (euclidNorm (d := d)) := by unfold euclidNorm euclidNormSq; fun_prop
    obtain ⟨R0, hR0⟩ := (hW₀_supp.image hcont_norm).isBounded.subset_closedBall 0
    refine ⟨max R0 0 + 1, by linarith [le_max_right R0 0], fun x hx => ?_⟩
    have hnot : x ∉ tsupport W₀ := fun hmem => by
      have h1 := hR0 (mem_image_of_mem euclidNorm hmem)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (euclidNorm_nonneg x)] at h1
      linarith [le_max_left R0 0]
    have hW0_zero : W₀ x = 0 := image_eq_zero_of_notMem_tsupport hnot
    simpa [hW0_zero] using hW₀_err x

/-- Right-derivative of `t ↦ ∫ (u + t ψ)^α` at `t = 0⁺` for `u ≥ 0` in `L^α`, `ψ` in `L^α`,
with `u + t ψ ≥ 0` a.e. for all `t ∈ [0, t₀]`. -/
lemma first_variation_rpow_integral {d : ℕ} {α t₀ : ℝ} (hα : 1 < α) (ht₀ : 0 < t₀)
    {u ψ : (Fin d → ℝ) → ℝ}
    (hu_nn : ∀ x, 0 ≤ u x)
    (hu_meas : AEStronglyMeasurable u volume) (hψ_meas : AEStronglyMeasurable ψ volume)
    (hu_α : Integrable (fun x => (u x) ^ α) volume)
    (hψ_α : Integrable (fun x => |ψ x| ^ α) volume)
    (hadm : ∀ t ∈ Icc 0 t₀, ∀ᵐ x : Fin d → ℝ ∂volume, 0 ≤ u x + t * ψ x) :
    Integrable (fun x => (u x) ^ (α - 1) * ψ x) volume ∧
    HasDerivWithinAt (fun t : ℝ => ∫ x, (u x + t * ψ x) ^ α)
      (α * ∫ x, (u x) ^ (α - 1) * ψ x) (Ici 0) 0 := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  -- Dominator `G(x) = α * (u x + t₀ * |ψ x|)^(α - 1) * |ψ x|` is integrable by Young's inequality!
  have hdom_int : Integrable (fun x => α * (u x + t₀ * |ψ x|) ^ (α - 1) * |ψ x|) volume := by
    -- `a^(α-1) * b ≤ ((α-1)/α) a^α + (1/α) b^α` and `(u + t₀|ψ|)^α ≤ 2^α (u^α + t₀^α |ψ|^α)`!
    have hbound_int : Integrable (fun x =>
        (α - 1) * ((2 : ℝ) ^ α * ((u x) ^ α + t₀ ^ α * |ψ x| ^ α)) + |ψ x| ^ α) volume :=
      (((hu_α.add (hψ_α.const_mul (t₀ ^ α))).const_mul ((2 : ℝ) ^ α)).const_mul (α - 1)).add hψ_α
    have hmeas_G : AEStronglyMeasurable (fun x => α * (u x + t₀ * |ψ x|) ^ (α - 1) * |ψ x|) volume := by
      have hm1 := hu_meas.add ((continuous_abs.comp_aestronglyMeasurable hψ_meas).const_mul t₀)
      exact (((Real.continuous_rpow_const hα1.le).comp_aestronglyMeasurable hm1).const_mul α).mul
        (continuous_abs.comp_aestronglyMeasurable hψ_meas)
    refine hbound_int.mono' hmeas_G (Eventually.of_forall fun x => ?_)
    have ha_nn : 0 ≤ u x + t₀ * |ψ x| := add_nonneg (hu_nn x) (mul_nonneg ht₀.le (abs_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg ha_nn _)) (abs_nonneg _))]
    have h1 := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ (α - 1) / α by positivity)
      (show 0 ≤ 1 / α by positivity) (Real.rpow_nonneg ha_nn α) (Real.rpow_nonneg (abs_nonneg (ψ x)) α)
      (by field_simp [hα0.ne']; ring)
    rw [← Real.rpow_mul ha_nn, ← Real.rpow_mul (abs_nonneg _),
      mul_div_cancel₀ _ hα0.ne', mul_one_div_cancel hα0.ne', Real.rpow_one] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hα0.le
    have hmul_eq : α * ((α - 1) / α * (u x + t₀ * |ψ x|) ^ α + 1 / α * |ψ x| ^ α) =
        (α - 1) * (u x + t₀ * |ψ x|) ^ α + |ψ x| ^ α := by field_simp [hα0.ne']
    rw [hmul_eq, ← mul_assoc] at h2
    refine h2.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hα1.le) le_rfl)
    have hmax : u x + t₀ * |ψ x| ≤ 2 * max (u x) (t₀ * |ψ x|) := by
      linarith [le_max_left (u x) (t₀ * |ψ x|), le_max_right (u x) (t₀ * |ψ x|)]
    calc (u x + t₀ * |ψ x|) ^ α ≤ (2 * max (u x) (t₀ * |ψ x|)) ^ α := Real.rpow_le_rpow ha_nn hmax hα0.le
      _ = (2 : ℝ) ^ α * (max (u x) (t₀ * |ψ x|)) ^ α :=
          Real.mul_rpow (by norm_num) (le_trans (hu_nn x) (le_max_left _ _))
      _ ≤ (2 : ℝ) ^ α * ((u x) ^ α + t₀ ^ α * |ψ x| ^ α) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.mul_rpow ht₀.le (abs_nonneg _)]
          rcases le_total (u x) (t₀ * |ψ x|) with h | h
          · rw [max_eq_right h]; linarith [Real.rpow_nonneg (hu_nn x) α]
          · rw [max_eq_left h]; linarith [Real.rpow_nonneg (mul_nonneg ht₀.le (abs_nonneg (ψ x))) α]
  have hlim_int : Integrable (fun x => (u x) ^ (α - 1) * ψ x) volume := by
    refine (hdom_int.div_const α).mono'
      (((Real.continuous_rpow_const hα1.le).comp_aestronglyMeasurable hu_meas).mul hψ_meas)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hu_nn x) _)]
    have hsimp : α * (u x + t₀ * |ψ x|) ^ (α - 1) * |ψ x| / α = (u x + t₀ * |ψ x|) ^ (α - 1) * |ψ x| := by
      field_simp [hα0.ne']
    rw [hsimp]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (hu_nn x) (by linarith [mul_nonneg ht₀.le (abs_nonneg (ψ x))]) hα1.le) (abs_nonneg _)
  refine ⟨hlim_int, ?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  -- Show `Tendsto (fun t => (∫ (u + tψ)^α - ∫ u^α) / t) (𝓝[>] 0) (𝓝 (α * ∫ u^(α-1) ψ))`
  have hnhds : (𝓝[Ici (0 : ℝ) \ {0}] (0 : ℝ)) = 𝓝[>] (0 : ℝ) := by
    congr 1; ext t; simp [lt_iff_le_and_ne, ne_comm]
  rw [hnhds]
  -- Use sequential characterization or `tendsto_integral_filter_of_dominated_convergence`!
  rw [← integral_const_mul]
  have hrew : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      slope (fun s : ℝ => ∫ x, (u x + s * ψ x) ^ α) 0 t =
      ∫ x, ((u x + t * ψ x) ^ α - (u x) ^ α) / t := by
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    rw [slope_def_field, sub_zero]
    have h0 : (fun x => (u x + 0 * ψ x) ^ α) = fun x => (u x) ^ α := by funext x; simp
    rw [h0]
    have ht_int : Integrable (fun x => (u x + t * ψ x) ^ α) volume := by
      have hdom_t : Integrable (fun x => (2 : ℝ) ^ α * ((u x) ^ α + t₀ ^ α * |ψ x| ^ α)) volume :=
        (hu_α.add (hψ_α.const_mul (t₀ ^ α))).const_mul ((2 : ℝ) ^ α)
      refine hdom_t.mono' ((Real.continuous_rpow_const hα0.le).comp_aestronglyMeasurable
          (hu_meas.add (hψ_meas.const_mul t))) ?_
      filter_upwards [hadm t ⟨ht.1.le, ht.2.le⟩] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx α)]
      have hle : u x + t * ψ x ≤ u x + t₀ * |ψ x| := by
        have h1 : t * ψ x ≤ t * |ψ x| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.1.le
        have h2 : t * |ψ x| ≤ t₀ * |ψ x| := mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg _)
        linarith
      have ha_nn : 0 ≤ u x + t₀ * |ψ x| := add_nonneg (hu_nn x) (mul_nonneg ht₀.le (abs_nonneg _))
      have hmax : u x + t₀ * |ψ x| ≤ 2 * max (u x) (t₀ * |ψ x|) := by
        linarith [le_max_left (u x) (t₀ * |ψ x|), le_max_right (u x) (t₀ * |ψ x|)]
      calc (u x + t * ψ x) ^ α ≤ (u x + t₀ * |ψ x|) ^ α := Real.rpow_le_rpow hx hle hα0.le
        _ ≤ (2 * max (u x) (t₀ * |ψ x|)) ^ α := Real.rpow_le_rpow ha_nn hmax hα0.le
        _ = (2 : ℝ) ^ α * (max (u x) (t₀ * |ψ x|)) ^ α :=
            Real.mul_rpow (by norm_num) (le_trans (hu_nn x) (le_max_left _ _))
        _ ≤ (2 : ℝ) ^ α * ((u x) ^ α + t₀ ^ α * |ψ x| ^ α) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.mul_rpow ht₀.le (abs_nonneg _)]
            rcases le_total (u x) (t₀ * |ψ x|) with h | h
            · rw [max_eq_right h]; linarith [Real.rpow_nonneg (hu_nn x) α]
            · rw [max_eq_left h]; linarith [Real.rpow_nonneg (mul_nonneg ht₀.le (abs_nonneg (ψ x))) α]
    rw [← integral_sub ht_int hu_α, ← integral_div]
  rw [tendsto_congr' hrew]
  -- Apply `tendsto_integral_filter_of_dominated_convergence` on `𝓝[>] 0`!
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => α * (u x + t₀ * |ψ x|) ^ (α - 1) * |ψ x|)
    (Eventually.of_forall fun t =>
      (continuous_id.div_const t).comp_aestronglyMeasurable
        (((Real.continuous_rpow_const hα0.le).comp_aestronglyMeasurable (hu_meas.add (hψ_meas.const_mul t))).sub
          ((Real.continuous_rpow_const hα0.le).comp_aestronglyMeasurable hu_meas)))
    ?_ hdom_int ?_
  · -- Bound on `t ∈ (0, t₀]` via MVT!
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    filter_upwards [hadm t ⟨ht.1.le, ht.2.le⟩] with x hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1]
    set a := u x
    set b := u x + t * ψ x
    -- `|b^α - a^α| ≤ α * (max a b)^(α - 1) * |b - a| ≤ α * (u x + t₀ * |ψ x|)^(α - 1) * (t * |ψ x|)`
    have hdiff_le : |b ^ α - a ^ α| ≤ α * (u x + t₀ * |ψ x|) ^ (α - 1) * (t * |ψ x|) := by
      have hmvt_ab : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p ≤ q →
          q ^ α - p ^ α ≤ α * q ^ (α - 1) * (q - p) := by
        intro p q hp hq hpq
        rcases eq_or_lt_of_le hpq with rfl | hlt
        · simp
        · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => s ^ α)
            (fun s => α * s ^ (α - 1)) hlt (Real.continuous_rpow_const hα0.le).continuousOn
            (fun s hs => Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt hp hs.1).ne'))
          have hsub : q ^ α - p ^ α = α * c ^ (α - 1) * (q - p) := by
            have hne : q - p ≠ 0 := by linarith
            field_simp [hne] at hce; linarith
          rw [hsub]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (le_trans hp hc.1.le) hc.2.le hα1.le) hα0.le) (by linarith)
      have hba : |b - a| = t * |ψ x| := by
        dsimp only [a, b]; rw [add_sub_cancel_left, abs_mul, abs_of_pos ht.1]
      have hmax_le : max a b ≤ u x + t₀ * |ψ x| := by
        refine max_le (by linarith [mul_nonneg ht₀.le (abs_nonneg (ψ x))]) ?_
        dsimp only [b]
        have h1 : t * ψ x ≤ t * |ψ x| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.1.le
        have h2 : t * |ψ x| ≤ t₀ * |ψ x| := mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg _)
        linarith
      rcases le_total a b with hab | hba'
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hu_nn x) hab hα0.le))]
        have h1 := hmvt_ab a b (hu_nn x) hx hab
        have h2 : b - a = t * |ψ x| := by rw [← abs_of_nonneg (sub_nonneg.mpr hab), hba]
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hx ((le_max_right a b).trans hmax_le) hα1.le) hα0.le) (mul_nonneg ht.1.le (abs_nonneg _)))
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx hba' hα0.le))]
        have h1 := hmvt_ab b a hx (hu_nn x) hba'
        have h2 : a - b = t * |ψ x| := by rw [← abs_of_nonneg (sub_nonneg.mpr hba'), abs_sub_comm, hba]
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hu_nn x) ((le_max_left a b).trans hmax_le) hα1.le) hα0.le) (mul_nonneg ht.1.le (abs_nonneg _)))
    rw [div_le_iff₀ ht.1]
    linarith [hdiff_le]
  · -- Pointwise limit as `t → 0⁺` for a.e. `x`!
    filter_upwards [hadm t₀ ⟨ht₀.le, le_rfl⟩] with x hx
    -- Note `u x + t * ψ x = (1 - t/t₀) u x + (t/t₀)(u x + t₀ ψ x) ≥ 0` for all `t ∈ [0, t₀]`!
    rcases eq_or_lt_of_le (hu_nn x) with hu0 | hu_pos
    · -- `u x = 0`: then `t₀ * ψ x ≥ 0`, so `ψ x ≥ 0`, and `((t ψ x)^α - 0) / t = t^(α-1) (ψ x)^α → 0`!
      have hψ_nn : 0 ≤ ψ x := by
        rw [← hu0, zero_add] at hx
        exact nonneg_of_mul_nonneg_right hx ht₀
      rw [← hu0, Real.zero_rpow hα1.ne', zero_mul, mul_zero]
      have hrew_x : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          ((0 + t * ψ x) ^ α - (0 : ℝ) ^ α) / t = t ^ (α - 1) * (ψ x) ^ α := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [zero_add, Real.zero_rpow hα0.ne', sub_zero, Real.mul_rpow ht.le hψ_nn,
          mul_div_right_comm, ← Real.rpow_sub_one ht.ne']
      rw [tendsto_congr' hrew_x]
      have h1 : Tendsto (fun t : ℝ => t ^ (α - 1)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (α - 1))) :=
        ((Real.continuous_rpow_const hα1.le).tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [Real.zero_rpow hα1.ne'] using h1.mul_const ((ψ x) ^ α)
    · -- `u x > 0`: differentiable at `t = 0`!
      have hd_comp : HasDerivAt (fun t : ℝ => (u x + t * ψ x) ^ α) (α * (u x) ^ (α - 1) * ψ x) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => u x + t * ψ x) (ψ x) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const (ψ x) |>.const_add (u x)
        have h2 : HasDerivAt (fun s : ℝ => s ^ α) (α * (u x) ^ (α - 1)) (u x + 0 * ψ x) := by
          have h2' := Real.hasDerivAt_rpow_const (p := α) (x := u x) (Or.inl hu_pos.ne')
          simpa using h2'
        have hcomp : HasDerivAt (fun t : ℝ => (u x + t * ψ x) ^ α) (α * (u x) ^ (α - 1) * ψ x) 0 := by
          simpa [Function.comp_def, mul_assoc] using h2.comp (0 : ℝ) h1
        exact hcomp
      have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hd_comp).mono_left
        (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun t ht => Set.mem_compl_singleton_iff.mpr (Set.mem_Ioi.mp ht).ne'))
      simpa [smul_eq_mul, inv_mul_eq_div, mul_assoc] using hlim

/-- First-variation Euler–Lagrange inequality for the first factor of a minimizer `(f, g)` of `R_β`. -/
lemma el_first_variation_ineq {d : ℕ} (hd : 1 ≤ d) {α β : ℝ} (hα : 1 < α) (hβ : 0 < β)
    {f g : Density d} (hf : HasFiniteRenyiEntropy α f) (hg : HasFiniteRenyiEntropy α g)
    (hmin : ∀ f' g' : Density d, HasFiniteRenyiEntropy α f' → HasFiniteRenyiEntropy α g' →
      repiRatio α β f g ≤ repiRatio α β f' g')
    {φ : (Fin d → ℝ) → ℝ} (hφ_meas : AEStronglyMeasurable φ volume)
    (hφ_int : Integrable φ volume) (hφ_α : Integrable (fun x => |φ x| ^ α) volume)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hφ_nn : ∀ t ∈ Icc 0 t₀, ∀ᵐ x : Fin d → ℝ ∂volume, 0 ≤ f.pdf x + t * φ x)
    (hφ_mass : ∀ t ∈ Icc 0 t₀, 0 < 1 + t * ∫ x, φ x) :
    let H := convDensityD f g
    let U := renyiNormPow α f
    let M := renyiNormPow α H
    let A := renyiPower α f
    let B := renyiPower α g
    let w := A ^ β / (A ^ β + B ^ β)
    0 ≤ ∫ x, φ x * (1 - w + w * (f.pdf x) ^ (α - 1) / U -
      (∫ y, reflectFun g.pdf y * (H.pdf (x - y)) ^ (α - 1)) / M) := by
  intro H U M A B w
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hH_fin : HasFiniteRenyiEntropy α H := (hasFiniteRenyiEntropy_conv hα hf hg).1
  have hU_pos : 0 < U := renyiNormPow_pos hα0 hf
  have hM_pos : 0 < M := renyiNormPow_pos hα0 hH_fin
  have hA_pos : 0 < A := renyiPower_pos α f
  have hB_pos : 0 < B := renyiPower_pos α g
  have hAB_pos : 0 < A ^ β + B ^ β := add_pos (Real.rpow_pos_of_pos hA_pos β) (Real.rpow_pos_of_pos hB_pos β)
  set c := ∫ x, φ x
  set k := 2 * α / ((d : ℝ) * (α - 1))
  have hk_pos : 0 < k := by positivity
  -- Define `ψ = φ * g` and verify `ψ ∈ L^α` via Jensen (`|φ * g|^α ≤ |φ|^α * g`)!
  let ψ : (Fin d → ℝ) → ℝ := fun x => ∫ y, φ y * g.pdf (x - y)
  have hψ_meas : AEStronglyMeasurable ψ volume := by
    have hbase : AEStronglyMeasurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => φ q.2 * g.pdf q.1) (volume.prod volume) :=
      (hφ_meas.comp_snd).mul (g.integrable.aestronglyMeasurable.comp_fst)
    exact (hbase.comp_quasiMeasurePreserving (measurePreserving_shearSub d).quasiMeasurePreserving).integral_prod_right'
  have hψ_α : Integrable (fun x => |ψ x| ^ α) volume := by
    have hbase : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => |φ q.2| ^ α * g.pdf q.1) (volume.prod volume) := by
      simpa [mul_comm] using g.integrable.mul_prod hφ_α
    have hprod : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => |φ q.2| ^ α * g.pdf (q.1 - q.2)) (volume.prod volume) :=
      ((measurePreserving_shearSub d).integrable_comp_emb (shearSubEquiv d).measurableEmbedding).mpr hbase
    have hbase1 : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => |φ q.2| * g.pdf q.1) (volume.prod volume) := by
      simpa [mul_comm] using g.integrable.mul_prod hφ_int.abs
    have hprod1 : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => |φ q.2| * g.pdf (q.1 - q.2)) (volume.prod volume) :=
      ((measurePreserving_shearSub d).integrable_comp_emb (shearSubEquiv d).measurableEmbedding).mpr hbase1
    refine hprod.integral_prod_left.mono'
      (((Real.continuous_rpow_const hα0.le).comp continuous_abs).comp_aestronglyMeasurable hψ_meas) ?_
    filter_upwards [hprod.prod_right_ae, hprod1.prod_right_ae] with x hxα hx1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
    -- Jensen with probability density `y ↦ g.pdf (x - y)`!
    have hgx_int : Integrable (fun y => g.pdf (x - y)) volume :=
      ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb (MeasurableEquiv.subLeft x).measurableEmbedding).mpr g.integrable
    have hgx_one : (∫ y, g.pdf (x - y)) = 1 := by
      rw [integral_sub_left_eq_self g.pdf volume x, g.integral_one]
    set S := ∫ y, |φ y| * g.pdf (x - y)
    have hS_nn : 0 ≤ S := integral_nonneg fun y => mul_nonneg (abs_nonneg _) (g.nonneg _)
    have hψ_le_S : |ψ x| ≤ S := by
      calc |∫ y, φ y * g.pdf (x - y)| ≤ ∫ y, |φ y * g.pdf (x - y)| := abs_integral_le_integral_abs
        _ = S := by dsimp only [S]; refine integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [abs_mul, abs_of_nonneg (g.nonneg _)])
    have hSα : S ^ α ≤ ∫ y, |φ y| ^ α * g.pdf (x - y) := by
      rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
      · rw [← hS0, Real.zero_rpow hα0.ne']
        exact integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) α) (g.nonneg _)
      · have htang : ∀ t : ℝ, 0 ≤ t → S ^ α + α * S ^ (α - 1) * (t - S) ≤ t ^ α := fun t ht => by
          have hy := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ 1 / α by positivity)
            (show 0 ≤ 1 - 1 / α by rw [sub_nonneg]; exact (div_le_one hα0).mpr hα.le)
            (Real.rpow_nonneg (div_nonneg ht hS_pos.le) α) zero_le_one (by ring)
          rw [← Real.rpow_mul (div_nonneg ht hS_pos.le), mul_one_div_cancel hα0.ne',
            Real.rpow_one, Real.one_rpow, mul_one, Real.div_rpow ht hS_pos.le] at hy
          have hmul := mul_le_mul_of_nonneg_left hy (mul_nonneg hα0.le (Real.rpow_pos_of_pos hS_pos α).le)
          have h1 : α * S ^ α * (t / S) = α * S ^ (α - 1) * t := by
            rw [Real.rpow_sub hS_pos, Real.rpow_one]; field_simp [hS_pos.ne']
          have h2 : α * S ^ α * (1 / α * (t ^ α / S ^ α) + (1 - 1 / α) * 1) =
              t ^ α + (α - 1) * S ^ α := by
            field_simp [hα0.ne', (Real.rpow_pos_of_pos hS_pos α).ne']
          have h3 : α * S ^ (α - 1) * S = α * S ^ α := by
            rw [mul_assoc, ← Real.rpow_add_one hS_pos.ne', sub_add_cancel]
          linarith
        have hlin_int : Integrable (fun y => (S ^ α + α * S ^ (α - 1) * (|φ y| - S)) * g.pdf (x - y)) volume := by
          have : (fun y => (S ^ α + α * S ^ (α - 1) * (|φ y| - S)) * g.pdf (x - y)) =
              fun y => (S ^ α - α * S ^ (α - 1) * S) * g.pdf (x - y) + α * S ^ (α - 1) * (|φ y| * g.pdf (x - y)) := by
            funext y; ring
          rw [this]
          exact (hgx_int.const_mul _).add (hx1.const_mul _)
        have hle_int := integral_mono hlin_int hxα fun y =>
          mul_le_mul_of_nonneg_right (htang |φ y| (abs_nonneg _)) (g.nonneg _)
        have hlhs : (∫ y, (S ^ α + α * S ^ (α - 1) * (|φ y| - S)) * g.pdf (x - y)) = S ^ α := by
          have : (fun y => (S ^ α + α * S ^ (α - 1) * (|φ y| - S)) * g.pdf (x - y)) =
              fun y => (S ^ α - α * S ^ (α - 1) * S) * g.pdf (x - y) + α * S ^ (α - 1) * (|φ y| * g.pdf (x - y)) := by
            funext y; ring
          rw [this, integral_add (hgx_int.const_mul _) (hx1.const_mul _),
            integral_const_mul, integral_const_mul, hgx_one]
          ring
        rwa [hlhs] at hle_int
    exact (Real.rpow_le_rpow (abs_nonneg _) hψ_le_S hα0.le).trans hSα
  -- Show `H + t ψ ≥ 0` a.e. on `[0, t₀]`
  have hH_adm : ∀ t ∈ Icc 0 t₀, ∀ᵐ x : Fin d → ℝ ∂volume, 0 ≤ H.pdf x + t * ψ x := by
    intro t ht
    have hbase1 : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => f.pdf q.2 * g.pdf q.1) (volume.prod volume) := by
      simpa [mul_comm] using g.integrable.mul_prod f.integrable
    have hprod1 : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => f.pdf q.2 * g.pdf (q.1 - q.2)) (volume.prod volume) :=
      ((measurePreserving_shearSub d).integrable_comp_emb (shearSubEquiv d).measurableEmbedding).mpr hbase1
    have hbase2 : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => φ q.2 * g.pdf q.1) (volume.prod volume) := by
      simpa [mul_comm] using g.integrable.mul_prod hφ_int
    have hprod2 : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => φ q.2 * g.pdf (q.1 - q.2)) (volume.prod volume) :=
      ((measurePreserving_shearSub d).integrable_comp_emb (shearSubEquiv d).measurableEmbedding).mpr hbase2
    filter_upwards [hprod1.prod_right_ae, hprod2.prod_right_ae] with x h1 h2
    have heq : H.pdf x + t * ψ x = ∫ y, (f.pdf y + t * φ y) * g.pdf (x - y) := by
      change (∫ y, f.pdf y * g.pdf (x - y)) + t * (∫ y, φ y * g.pdf (x - y)) = _
      rw [← integral_const_mul, ← integral_add h1 (h2.const_mul t)]
      refine integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [heq]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hφ_nn t ht] with y hy
    exact mul_nonneg hy (g.nonneg _)
  -- Compute right-derivatives of `F_u(t) = ∫ (f + t φ)^α` and `F_H(t) = ∫ (H + t ψ)^α` at `0⁺`!
  have ⟨hf_var_int, hF_u⟩ := first_variation_rpow_integral hα ht₀ f.nonneg
    f.integrable.aestronglyMeasurable hφ_meas hf hφ_α hφ_nn
  have ⟨hH_var_int, hF_H⟩ := first_variation_rpow_integral hα ht₀ H.nonneg
    H.integrable.aestronglyMeasurable hψ_meas hH_fin hψ_α hH_adm
  -- Define `Φ(t) := (1 / k) * (-(k / α) * log(F_H(t) / (1 + t c)^α) - log(P_β((F_u(t) / (1 + t c)^α)^(-k/α), B)))`
  -- Wait: for `t ∈ [0, t₀]`, `f_t := max (f + t φ) 0 / (1 + t c)` is a valid `Density d` (equal a.e. to `(f + t φ)/(1 + t c)`),
  -- so `repiRatio α β f g ≤ repiRatio α β f_t g`, hence `0 ≤ (1/k) * (log (repiRatio α β f_t g) - log (repiRatio α β f g))`!
  let Fu : ℝ → ℝ := fun t => ∫ x, (f.pdf x + t * φ x) ^ α
  let FH : ℝ → ℝ := fun t => ∫ x, (H.pdf x + t * ψ x) ^ α
  change HasDerivWithinAt Fu (α * ∫ x, (f.pdf x) ^ (α - 1) * φ x) (Ici 0) 0 at hF_u
  change HasDerivWithinAt FH (α * ∫ x, (H.pdf x) ^ (α - 1) * ψ x) (Ici 0) 0 at hF_H
  have hFu0 : Fu 0 = U := by dsimp only [Fu, U, renyiNormPow]; simp
  have hFH0 : FH 0 = M := by dsimp only [FH, M, renyiNormPow]; simp
  let Nu : ℝ → ℝ := fun t => (Fu t / (1 + t * c) ^ α) ^ (-(k / α))
  let NH : ℝ → ℝ := fun t => (FH t / (1 + t * c) ^ α) ^ (-(k / α))
  let G : ℝ → ℝ := fun t => (1 / k) * (Real.log (NH t) - Real.log (powerMean β (Nu t) B))
  have hexp_k : 2 / ((d : ℝ) * (α - 1)) = k / α := by dsimp only [k]; field_simp [hα0.ne']
  have hNu0 : Nu 0 = A := by
    dsimp only [Nu, A]; rw [hFu0, zero_mul, add_zero, Real.one_rpow, div_one, renyiPower_eq_rpow hd hα hf, hexp_k]
  have hNH0 : NH 0 = renyiPower α H := by
    dsimp only [NH]; rw [hFH0, zero_mul, add_zero, Real.one_rpow, div_one, renyiPower_eq_rpow hd hα hH_fin, hexp_k]
  -- Show `G(0) ≤ G(t)` for all `t ∈ [0, t₀]` using `hmin`!
  have hG_min : ∀ t ∈ Icc 0 t₀, G 0 ≤ G t := by
    intro t ht
    have hmt : 0 < 1 + t * c := hφ_mass t ht
    have hae_nn : ∀ᵐ x : Fin d → ℝ ∂volume, 0 ≤ f.pdf x + t * φ x := hφ_nn t ht
    have hft_ae : (fun x => max (f.pdf x + t * φ x) 0 / (1 + t * c)) =ᵐ[volume]
        fun x => (f.pdf x + t * φ x) / (1 + t * c) := by
      filter_upwards [hae_nn] with x hx; rw [max_eq_left hx]
    have hft_int : Integrable (fun x => max (f.pdf x + t * φ x) 0 / (1 + t * c)) volume :=
      ((f.integrable.add (hφ_int.const_mul t)).div_const (1 + t * c)).congr hft_ae.symm
    let ft : Density d := {
      pdf := fun x => max (f.pdf x + t * φ x) 0 / (1 + t * c)
      nonneg := fun x => div_nonneg (le_max_right _ _) hmt.le
      integrable := hft_int
      integral_one := by
        rw [integral_congr_ae hft_ae, integral_div, integral_add f.integrable (hφ_int.const_mul t),
          f.integral_one, integral_const_mul, div_self hmt.ne']
    }
    have hft_fin : HasFiniteRenyiEntropy α ft := by
      have hdom : Integrable (fun x => (2 : ℝ) ^ α * ((f.pdf x) ^ α + t₀ ^ α * |φ x| ^ α) / (1 + t * c) ^ α) volume :=
        (((hf.add (hφ_α.const_mul (t₀ ^ α))).const_mul ((2 : ℝ) ^ α))).div_const _
      refine hdom.mono' ((Real.continuous_rpow_const hα0.le).comp_aestronglyMeasurable ft.integrable.aestronglyMeasurable) ?_
      filter_upwards [hae_nn] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (ft.nonneg x) α)]
      have hfx : ft.pdf x = (f.pdf x + t * φ x) / (1 + t * c) := by
        dsimp only [ft]; rw [max_eq_left hx]
      rw [hfx, Real.div_rpow hx hmt.le α]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hmt α).le
      have hle : f.pdf x + t * φ x ≤ f.pdf x + t₀ * |φ x| := by
        have h1 : t * φ x ≤ t * |φ x| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.1
        have h2 : t * |φ x| ≤ t₀ * |φ x| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
        linarith
      have ha_nn : 0 ≤ f.pdf x + t₀ * |φ x| := add_nonneg (f.nonneg x) (mul_nonneg ht₀.le (abs_nonneg _))
      have hmax : f.pdf x + t₀ * |φ x| ≤ 2 * max (f.pdf x) (t₀ * |φ x|) := by
        linarith [le_max_left (f.pdf x) (t₀ * |φ x|), le_max_right (f.pdf x) (t₀ * |φ x|)]
      calc (f.pdf x + t * φ x) ^ α ≤ (f.pdf x + t₀ * |φ x|) ^ α := Real.rpow_le_rpow hx hle hα0.le
        _ ≤ (2 * max (f.pdf x) (t₀ * |φ x|)) ^ α := Real.rpow_le_rpow ha_nn hmax hα0.le
        _ = (2 : ℝ) ^ α * (max (f.pdf x) (t₀ * |φ x|)) ^ α :=
            Real.mul_rpow (by norm_num) (le_trans (f.nonneg x) (le_max_left _ _))
        _ ≤ (2 : ℝ) ^ α * ((f.pdf x) ^ α + t₀ ^ α * |φ x| ^ α) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.mul_rpow ht₀.le (abs_nonneg _)]
            rcases le_total (f.pdf x) (t₀ * |φ x|) with h | h
            · rw [max_eq_right h]; linarith [Real.rpow_nonneg (f.nonneg x) α]
            · rw [max_eq_left h]; linarith [Real.rpow_nonneg (mul_nonneg ht₀.le (abs_nonneg (φ x))) α]
    have hft_N : renyiPower α ft = Nu t := by
      rw [renyiPower_eq_rpow hd hα hft_fin, hexp_k]
      congr 1
      unfold renyiNormPow
      have hcongr : (fun x => (ft.pdf x) ^ α) =ᵐ[volume] fun x => (f.pdf x + t * φ x) ^ α / (1 + t * c) ^ α := by
        filter_upwards [hae_nn] with x hx
        have hfx : ft.pdf x = (f.pdf x + t * φ x) / (1 + t * c) := by dsimp only [ft]; rw [max_eq_left hx]
        rw [hfx, Real.div_rpow hx hmt.le α]
      rw [integral_congr_ae hcongr, integral_div]
    have hconv_ft_N : renyiPower α (convDensityD ft g) = NH t := by
      have hcf := (hasFiniteRenyiEntropy_conv hα hft_fin hg).1
      rw [renyiPower_eq_rpow hd hα hcf, hexp_k]
      congr 1
      unfold renyiNormPow
      have hbase1 : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => f.pdf q.2 * g.pdf q.1) (volume.prod volume) := by
        simpa [mul_comm] using g.integrable.mul_prod f.integrable
      have hprod1 : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => f.pdf q.2 * g.pdf (q.1 - q.2)) (volume.prod volume) :=
        ((measurePreserving_shearSub d).integrable_comp_emb (shearSubEquiv d).measurableEmbedding).mpr hbase1
      have hbase2 : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => φ q.2 * g.pdf q.1) (volume.prod volume) := by
        simpa [mul_comm] using g.integrable.mul_prod hφ_int
      have hprod2 : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => φ q.2 * g.pdf (q.1 - q.2)) (volume.prod volume) :=
        ((measurePreserving_shearSub d).integrable_comp_emb (shearSubEquiv d).measurableEmbedding).mpr hbase2
      have hcongr : (fun x => ((convDensityD ft g).pdf x) ^ α) =ᵐ[volume]
          fun x => (H.pdf x + t * ψ x) ^ α / (1 + t * c) ^ α := by
        filter_upwards [hprod1.prod_right_ae, hprod2.prod_right_ae, hH_adm t ht] with x h1 h2 hx
        have hpdf : (convDensityD ft g).pdf x = (H.pdf x + t * ψ x) / (1 + t * c) := by
          change (∫ y, ft.pdf y * g.pdf (x - y)) = _
          have hae_y : (fun y => ft.pdf y * g.pdf (x - y)) =ᵐ[volume]
              fun y => (f.pdf y * g.pdf (x - y) + t * (φ y * g.pdf (x - y))) / (1 + t * c) := by
            filter_upwards [hft_ae] with y hy
            have hy' : ft.pdf y = (f.pdf y + t * φ y) / (1 + t * c) := hy
            rw [hy']; ring
          rw [integral_congr_ae hae_y, integral_div, integral_add h1 (h2.const_mul t), integral_const_mul]; rfl
        rw [hpdf, Real.div_rpow hx hmt.le α]
      rw [integral_congr_ae hcongr, integral_div]
    have hle := hmin ft g hft_fin hg
    have hlog_le := Real.log_le_log (div_pos (renyiPower_pos α H) (powerMean_pos hA_pos hB_pos)) hle
    have hG0 : G 0 = (1 / k) * Real.log (repiRatio α β f g) := by
      dsimp only [G]; rw [hNu0, hNH0, repiRatio, Real.log_div (renyiPower_pos α H).ne' (powerMean_pos hA_pos hB_pos).ne']
    have hGt : G t = (1 / k) * Real.log (repiRatio α β ft g) := by
      dsimp only [G]; rw [← hft_N, ← hconv_ft_N, repiRatio,
        Real.log_div (renyiPower_pos α _).ne' (powerMean_pos (renyiPower_pos α ft) hB_pos).ne']
    rw [hG0, hGt]
    exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  -- Compute `HasDerivWithinAt G G' (Ici 0) 0` and deduce `0 ≤ G'`!
  have hd_mass : HasDerivWithinAt (fun t : ℝ => 1 + t * c) c (Ici 0) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add (1 : ℝ)
    simpa using this.hasDerivWithinAt
  have hd_log_mass : HasDerivWithinAt (fun t : ℝ => Real.log (1 + t * c)) c (Ici 0) 0 := by
    have := hd_mass.log (by norm_num)
    simpa using this
  have hd_log_Fu : HasDerivWithinAt (fun t : ℝ => Real.log (Fu t)) ((α * ∫ x, (f.pdf x) ^ (α - 1) * φ x) / U) (Ici 0) 0 := by
    have := hF_u.log (by rw [hFu0]; exact hU_pos.ne')
    rwa [hFu0] at this
  have hd_log_FH : HasDerivWithinAt (fun t : ℝ => Real.log (FH t)) ((α * ∫ x, (H.pdf x) ^ (α - 1) * ψ x) / M) (Ici 0) 0 := by
    have := hF_H.log (by rw [hFH0]; exact hM_pos.ne')
    rwa [hFH0] at this
  -- Rewrite `log (NH t) = k * log (1 + t c) - (k / α) * log (FH t)` near `0⁺`!
  have hd_log_NH : HasDerivWithinAt (fun t : ℝ => Real.log (NH t))
      (k * (c - (∫ x, (H.pdf x) ^ (α - 1) * ψ x) / M)) (Ici 0) 0 := by
    have h_ev : (fun t : ℝ => Real.log (NH t)) =ᶠ[𝓝[Ici 0] 0]
        fun t => k * Real.log (1 + t * c) - (k / α) * Real.log (FH t) := by
      have hFH_pos_ev : ∀ᶠ t in 𝓝[Ici 0] 0, 0 < FH t :=
        hF_H.continuousWithinAt.eventually (Ioi_mem_nhds (by rw [hFH0]; exact hM_pos))
      have hm_ev : ∀ᶠ t in 𝓝[Ici 0] 0, 0 < 1 + t * c :=
        hd_mass.continuousWithinAt.eventually (Ioi_mem_nhds (by norm_num))
      filter_upwards [hFH_pos_ev, hm_ev] with t htH htm
      dsimp only [NH]
      rw [Real.log_rpow (div_pos htH (Real.rpow_pos_of_pos htm α)),
        Real.log_div htH.ne' (Real.rpow_pos_of_pos htm α).ne', Real.log_rpow htm]
      field_simp [hα0.ne']; ring
    have hd1 : HasDerivWithinAt (fun t : ℝ => k * Real.log (1 + t * c) - (k / α) * Real.log (FH t))
        (k * c - (k / α) * ((α * ∫ x, (H.pdf x) ^ (α - 1) * ψ x) / M)) (Ici 0) 0 :=
      (hd_log_mass.const_mul k).sub (hd_log_FH.const_mul (k / α))
    have hval : k * c - (k / α) * ((α * ∫ x, (H.pdf x) ^ (α - 1) * ψ x) / M) =
        k * (c - (∫ x, (H.pdf x) ^ (α - 1) * ψ x) / M) := by field_simp [hα0.ne']
    rw [hval] at hd1
    exact hd1.congr_of_eventuallyEq h_ev (by
      dsimp only [NH]; rw [hFH0, zero_mul, add_zero, Real.one_rpow, div_one, Real.log_one, mul_zero, zero_sub,
        Real.log_rpow hM_pos]; ring)
  have hd_log_Nu : HasDerivWithinAt (fun t : ℝ => Real.log (Nu t))
      (k * (c - (∫ x, (f.pdf x) ^ (α - 1) * φ x) / U)) (Ici 0) 0 := by
    have h_ev : (fun t : ℝ => Real.log (Nu t)) =ᶠ[𝓝[Ici 0] 0]
        fun t => k * Real.log (1 + t * c) - (k / α) * Real.log (Fu t) := by
      have hFu_pos_ev : ∀ᶠ t in 𝓝[Ici 0] 0, 0 < Fu t :=
        hF_u.continuousWithinAt.eventually (Ioi_mem_nhds (by rw [hFu0]; exact hU_pos))
      have hm_ev : ∀ᶠ t in 𝓝[Ici 0] 0, 0 < 1 + t * c :=
        hd_mass.continuousWithinAt.eventually (Ioi_mem_nhds (by norm_num))
      filter_upwards [hFu_pos_ev, hm_ev] with t htU htm
      dsimp only [Nu]
      rw [Real.log_rpow (div_pos htU (Real.rpow_pos_of_pos htm α)),
        Real.log_div htU.ne' (Real.rpow_pos_of_pos htm α).ne', Real.log_rpow htm]
      field_simp [hα0.ne']; ring
    have hd1 : HasDerivWithinAt (fun t : ℝ => k * Real.log (1 + t * c) - (k / α) * Real.log (Fu t))
        (k * c - (k / α) * ((α * ∫ x, (f.pdf x) ^ (α - 1) * φ x) / U)) (Ici 0) 0 :=
      (hd_log_mass.const_mul k).sub (hd_log_Fu.const_mul (k / α))
    have hval : k * c - (k / α) * ((α * ∫ x, (f.pdf x) ^ (α - 1) * φ x) / U) =
        k * (c - (∫ x, (f.pdf x) ^ (α - 1) * φ x) / U) := by field_simp [hα0.ne']
    rw [hval] at hd1
    exact hd1.congr_of_eventuallyEq h_ev (by
      dsimp only [Nu]; rw [hFu0, zero_mul, add_zero, Real.one_rpow, div_one, Real.log_one, mul_zero, zero_sub,
        Real.log_rpow hU_pos]; ring)
  -- Differentiate `log (P_β(Nu t, B)) = (1/β) * log (exp (β * log (Nu t)) + B^β)`!
  have hd_log_P : HasDerivWithinAt (fun t : ℝ => Real.log (powerMean β (Nu t) B))
      (w * (k * (c - (∫ x, (f.pdf x) ^ (α - 1) * φ x) / U))) (Ici 0) 0 := by
    have h_ev : (fun t : ℝ => Real.log (powerMean β (Nu t) B)) =ᶠ[𝓝[Ici 0] 0]
        fun t => (1 / β) * Real.log (Real.exp (β * Real.log (Nu t)) + B ^ β) := by
      have hFu_pos_ev : ∀ᶠ t in 𝓝[Ici 0] 0, 0 < Fu t :=
        hF_u.continuousWithinAt.eventually (Ioi_mem_nhds (by rw [hFu0]; exact hU_pos))
      have hm_ev : ∀ᶠ t in 𝓝[Ici 0] 0, 0 < 1 + t * c :=
        hd_mass.continuousWithinAt.eventually (Ioi_mem_nhds (by norm_num))
      filter_upwards [hFu_pos_ev, hm_ev] with t htU htm
      have hNut_pos : 0 < Nu t := Real.rpow_pos_of_pos (div_pos htU (Real.rpow_pos_of_pos htm α)) _
      unfold powerMean
      rw [Real.log_rpow (add_pos (Real.rpow_pos_of_pos hNut_pos β) (Real.rpow_pos_of_pos hB_pos β)),
        Real.rpow_def_of_pos hNut_pos, mul_comm β]
    have hd_exp := (hd_log_Nu.const_mul β).exp.add_const (B ^ β)
    have hbase_eq : Real.exp (β * Real.log (Nu 0)) + B ^ β = A ^ β + B ^ β := by
      rw [hNu0, mul_comm β, ← Real.rpow_def_of_pos hA_pos]
    have hd_log := (hd_exp.log (by rw [hbase_eq]; exact hAB_pos.ne')).const_mul (1 / β)
    have hval : (1 / β) * (Real.exp (β * Real.log (Nu 0)) * (β * (k * (c - (∫ x, (f.pdf x) ^ (α - 1) * φ x) / U))) /
        (Real.exp (β * Real.log (Nu 0)) + B ^ β)) =
        w * (k * (c - (∫ x, (f.pdf x) ^ (α - 1) * φ x) / U)) := by
      rw [hNu0, mul_comm β (Real.log A), ← Real.rpow_def_of_pos hA_pos]
      dsimp only [w]; field_simp [hβ.ne', hAB_pos.ne']
    rw [hval] at hd_log
    exact hd_log.congr_of_eventuallyEq h_ev (by
      unfold powerMean; rw [hNu0, Real.log_rpow hAB_pos, Real.rpow_def_of_pos hA_pos, mul_comm β])
  -- Combine to get `HasDerivWithinAt G G' (Ici 0) 0` and `0 ≤ G'`!
  have hd_G : HasDerivWithinAt G
      ((c - (∫ x, (H.pdf x) ^ (α - 1) * ψ x) / M) - w * (c - (∫ x, (f.pdf x) ^ (α - 1) * φ x) / U)) (Ici 0) 0 := by
    have h1 := (hd_log_NH.sub hd_log_P).const_mul (1 / k)
    have hval : (1 / k) * (k * (c - (∫ x, (H.pdf x) ^ (α - 1) * ψ x) / M) -
        w * (k * (c - (∫ x, (f.pdf x) ^ (α - 1) * φ x) / U))) =
        (c - (∫ x, (H.pdf x) ^ (α - 1) * ψ x) / M) - w * (c - (∫ x, (f.pdf x) ^ (α - 1) * φ x) / U) := by
      field_simp [hk_pos.ne']
    rwa [hval] at h1
  have hG'_nonneg : 0 ≤ (c - (∫ x, (H.pdf x) ^ (α - 1) * ψ x) / M) -
      w * (c - (∫ x, (f.pdf x) ^ (α - 1) * φ x) / U) := by
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd_G
    have hnhds : (𝓝[Ici (0 : ℝ) \ {0}] (0 : ℝ)) = 𝓝[>] (0 : ℝ) := by
      congr 1; ext t; simp [lt_iff_le_and_ne, ne_comm]
    rw [hnhds] at hslope
    refine ge_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (hG_min t ⟨ht.1.le, ht.2.le⟩)) ht.1.le
  -- Finally, rewrite `∫ H^{α-1} ψ = ∫ φ * (ǧ * H^{α-1})` by Fubini!
  have hfubini : (∫ x, (H.pdf x) ^ (α - 1) * ψ x) =
      ∫ x, φ x * ∫ y, reflectFun g.pdf y * (H.pdf (x - y)) ^ (α - 1) := by
    -- Integrability of `(x, y) ↦ H(x)^{α-1} * φ(y) * g(x - y)` on `ℝ^d × ℝ^d`!
    have hprod_int : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        (H.pdf p.1) ^ (α - 1) * (φ p.2 * g.pdf (p.1 - p.2))) (volume.prod volume) := by
      -- Bound `|H(x)^{α-1} φ(y) g(x-y)| ≤ |φ(y)| * (((α-1)/α) H(x)^α + (1/α) g(x-y)^α)`?
      -- Even better: `|H(x)^{α-1} g(x-y)| ≤ ((α-1)/α) H(x)^α + (1/α) g(x-y)^α`, wait `H(x)^α * |φ(y)|` IS in `L¹(ℝ^d × ℝ^d)` AND `g(x-y)^α * |φ(y)|` IS in `L¹(ℝ^d × ℝ^d)`!
      have hdom1 : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => (H.pdf p.1) ^ α * |φ p.2|) (volume.prod volume) :=
        hH_fin.mul_prod hφ_int.abs
      have hdom2 : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => (g.pdf (p.1 - p.2)) ^ α * |φ p.2|) (volume.prod volume) := by
        have hbase : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => (g.pdf p.1) ^ α * |φ p.2|) (volume.prod volume) :=
          hg.mul_prod hφ_int.abs
        exact ((measurePreserving_shearSub d).integrable_comp_emb (shearSubEquiv d).measurableEmbedding).mpr hbase
      have hmeas_p : AEStronglyMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
          (H.pdf p.1) ^ (α - 1) * (φ p.2 * g.pdf (p.1 - p.2))) (volume.prod volume) := by
        have hmH : AEStronglyMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => (H.pdf p.1) ^ (α - 1)) (volume.prod volume) :=
          ((Real.continuous_rpow_const hα1.le).comp_aestronglyMeasurable H.integrable.aestronglyMeasurable).comp_fst
        have hmφ : AEStronglyMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => φ p.2) (volume.prod volume) :=
          hφ_meas.comp_snd
        have hmg : AEStronglyMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => g.pdf (p.1 - p.2)) (volume.prod volume) := by
          have hg1 : AEStronglyMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => g.pdf p.1) (volume.prod volume) :=
            g.integrable.aestronglyMeasurable.comp_fst
          exact hg1.comp_quasiMeasurePreserving (measurePreserving_shearSub d).quasiMeasurePreserving
        exact hmH.mul (hmφ.mul hmg)
      refine ((hdom1.const_mul ((α - 1) / α)).add (hdom2.const_mul (1 / α))).mono' hmeas_p (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (H.nonneg _) _), abs_of_nonneg (g.nonneg _)]
      have h1 := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ (α - 1) / α by positivity)
        (show 0 ≤ 1 / α by positivity) (Real.rpow_nonneg (H.nonneg p.1) α) (Real.rpow_nonneg (g.nonneg (p.1 - p.2)) α)
        (by field_simp [hα0.ne']; ring)
      rw [← Real.rpow_mul (H.nonneg _), ← Real.rpow_mul (g.nonneg _),
        mul_div_cancel₀ _ hα0.ne', mul_one_div_cancel hα0.ne', Real.rpow_one] at h1
      have hmul := mul_le_mul_of_nonneg_right h1 (abs_nonneg (φ p.2))
      have hL : (H.pdf p.1) ^ (α - 1) * (|φ p.2| * g.pdf (p.1 - p.2)) =
          (H.pdf p.1) ^ (α - 1) * g.pdf (p.1 - p.2) * |φ p.2| := by ring
      have hR : ((α - 1) / α * (H.pdf p.1) ^ α + 1 / α * (g.pdf (p.1 - p.2)) ^ α) * |φ p.2| =
          (α - 1) / α * ((H.pdf p.1) ^ α * |φ p.2|) + 1 / α * ((g.pdf (p.1 - p.2)) ^ α * |φ p.2|) := by ring
      change (H.pdf p.1) ^ (α - 1) * (|φ p.2| * g.pdf (p.1 - p.2)) ≤
          (α - 1) / α * ((H.pdf p.1) ^ α * |φ p.2|) + 1 / α * ((g.pdf (p.1 - p.2)) ^ α * |φ p.2|)
      rw [hL, ← hR]; exact hmul
    have hpull : ∀ x, (H.pdf x) ^ (α - 1) * ψ x = ∫ y, (H.pdf x) ^ (α - 1) * (φ y * g.pdf (x - y)) := fun x =>
      (integral_const_mul _ _).symm
    simp_rw [hpull]
    rw [integral_integral_swap hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hpull2 : (∫ x, (H.pdf x) ^ (α - 1) * (φ y * g.pdf (x - y))) =
        φ y * ∫ x, g.pdf (x - y) * (H.pdf x) ^ (α - 1) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => by ring)
    dsimp only
    rw [hpull2]
    congr 1
    -- Change variable `z = y - x` (so `x = y - z`, `x - y = -z`):
    have hshift := integral_sub_left_eq_self (fun z : Fin d → ℝ => reflectFun g.pdf z * (H.pdf (y - z)) ^ (α - 1)) volume y
    -- Wait: `∫ z, g(-z) H(y - z)^(α-1)` with `x = y - z` gives `∫ x, g(-(y - x)) H(x)^(α-1) = ∫ x, g(x - y) H(x)^(α-1)`!
    have hshift2 := integral_sub_left_eq_self (fun x : Fin d → ℝ => g.pdf (x - y) * (H.pdf x) ^ (α - 1)) volume y
    rw [← hshift2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [reflectFun]
    rw [show y - z - y = -z by abel]
  -- Combine all three terms into a single integral!
  have hconv_int : Integrable (fun x => φ x * (∫ y, reflectFun g.pdf y * (H.pdf (x - y)) ^ (α - 1))) volume := by
    have hα'_pos : 1 < α / (α - 1) := by rw [one_lt_div hα1]; linarith
    have hconj : 1 / α + 1 / (α / (α - 1)) = 1 := by field_simp [hα0.ne', hα1.ne']; ring
    have hg_refl_meas : AEStronglyMeasurable (reflectFun g.pdf) volume :=
      g.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving (Measure.measurePreserving_neg volume).quasiMeasurePreserving
    have hg_refl_α : Integrable (fun x => |reflectFun g.pdf x| ^ α) volume := by
      have h1 : Integrable (fun x => (reflectFun g.pdf x) ^ α) volume :=
        ((Measure.measurePreserving_neg volume).integrable_comp_emb (MeasurableEquiv.neg _).measurableEmbedding).mpr hg
      exact h1.congr (Eventually.of_forall fun x => by dsimp only [Function.comp_apply, reflectFun]; rw [abs_of_nonneg (g.nonneg _)])
    have hH_α' : Integrable (fun x => |(H.pdf x) ^ (α - 1)| ^ (α / (α - 1))) volume :=
      hH_fin.congr (Eventually.of_forall fun x => by
        dsimp only
        rw [abs_of_nonneg (Real.rpow_nonneg (H.nonneg x) _), ← Real.rpow_mul (H.nonneg x),
          mul_div_cancel₀ _ hα1.ne'])
    have ⟨hcont, ⟨B0, hB0⟩, _⟩ := conv_C0_of_Lp_Lq hα hα'_pos hconj hg_refl_meas
      ((Real.continuous_rpow_const hα1.le).comp_aestronglyMeasurable H.integrable.aestronglyMeasurable)
      hg_refl_α hH_α'
    refine (hφ_int.abs.const_mul (max B0 0)).mono' (hφ_meas.mul hcont.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm (max B0 0)]
    exact mul_le_mul_of_nonneg_left ((hB0 x).trans (le_max_left B0 0)) (abs_nonneg _)
  have heq_int : (∫ x, φ x * (1 - w + w * (f.pdf x) ^ (α - 1) / U -
      (∫ y, reflectFun g.pdf y * (H.pdf (x - y)) ^ (α - 1)) / M)) =
      (c - (∫ x, (H.pdf x) ^ (α - 1) * ψ x) / M) - w * (c - (∫ x, (f.pdf x) ^ (α - 1) * φ x) / U) := by
    have hsplit : (fun x => φ x * (1 - w + w * (f.pdf x) ^ (α - 1) / U -
        (∫ y, reflectFun g.pdf y * (H.pdf (x - y)) ^ (α - 1)) / M)) =
        fun x => ((1 - w) * φ x + (w / U) * ((f.pdf x) ^ (α - 1) * φ x)) -
          (1 / M) * (φ x * ∫ y, reflectFun g.pdf y * (H.pdf (x - y)) ^ (α - 1)) := by
      funext x; ring
    have hsplit_int : (∫ x, φ x * (1 - w + w * (f.pdf x) ^ (α - 1) / U -
        (∫ y, reflectFun g.pdf y * (H.pdf (x - y)) ^ (α - 1)) / M)) =
        ∫ x, (((1 - w) * φ x + (w / U) * ((f.pdf x) ^ (α - 1) * φ x)) -
          (1 / M) * (φ x * ∫ y, reflectFun g.pdf y * (H.pdf (x - y)) ^ (α - 1))) := by rw [hsplit]
    have h12 : Integrable (fun x => (1 - w) * φ x + (w / U) * ((f.pdf x) ^ (α - 1) * φ x)) volume :=
      (hφ_int.const_mul (1 - w)).add (hf_var_int.const_mul (w / U))
    rw [hsplit_int, integral_sub h12 (hconv_int.const_mul (1 / M)),
      integral_add (hφ_int.const_mul (1 - w)) (hf_var_int.const_mul (w / U)),
      integral_const_mul, integral_const_mul, integral_const_mul, hfubini]
    dsimp only [c]; ring
  rw [heq_int]
  exact hG'_nonneg

set_option maxHeartbeats 400000 in
/-- From the first-variation inequality `el_first_variation_ineq`, deduce the a.e. Euler–Lagrange
equation `eq:el-f` for the first factor of a minimizer `(f, g)`. -/
lemma el_ae_eq_first {d : ℕ} (hd : 1 ≤ d) {α β : ℝ} (hα : 1 < α) (hβ : 0 < β)
    {f g : Density d} (hf : HasFiniteRenyiEntropy α f) (hg : HasFiniteRenyiEntropy α g)
    (hmin : ∀ f' g' : Density d, HasFiniteRenyiEntropy α f' → HasFiniteRenyiEntropy α g' →
      repiRatio α β f g ≤ repiRatio α β f' g') :
    let H := convDensityD f g
    let U := renyiNormPow α f
    let M := renyiNormPow α H
    let A := renyiPower α f
    let B := renyiPower α g
    let w := A ^ β / (A ^ β + B ^ β)
    ∀ᵐ x : Fin d → ℝ ∂volume,
      (f.pdf x) ^ (α - 1) = (U / w) * max ((∫ y, reflectFun g.pdf y * (H.pdf (x - y)) ^ (α - 1)) / M - (1 - w)) 0 := by
  intro H U M A B w
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hH_fin : HasFiniteRenyiEntropy α H := (hasFiniteRenyiEntropy_conv hα hf hg).1
  have hU_pos : 0 < U := renyiNormPow_pos hα0 hf
  have hM_pos : 0 < M := renyiNormPow_pos hα0 hH_fin
  have hA_pos : 0 < A := renyiPower_pos α f
  have hB_pos : 0 < B := renyiPower_pos α g
  have hAB_pos : 0 < A ^ β + B ^ β := add_pos (Real.rpow_pos_of_pos hA_pos β) (Real.rpow_pos_of_pos hB_pos β)
  have hw_pos : 0 < w := div_pos (Real.rpow_pos_of_pos hA_pos β) hAB_pos
  -- Define the bracket `E x = 1 - w + w * f(x)^(α-1) / U - (ǧ * H^(α-1))(x) / M`
  let W : (Fin d → ℝ) → ℝ := fun x => ∫ y, reflectFun g.pdf y * (H.pdf (x - y)) ^ (α - 1)
  let E : (Fin d → ℝ) → ℝ := fun x => 1 - w + w * (f.pdf x) ^ (α - 1) / U - W x / M
  -- `W` is continuous and bounded by `conv_C0_of_Lp_Lq`!
  have hα'_pos : 1 < α / (α - 1) := by rw [one_lt_div hα1]; linarith
  have hconj : 1 / α + 1 / (α / (α - 1)) = 1 := by field_simp [hα0.ne', hα1.ne']; ring
  have hg_refl_meas : AEStronglyMeasurable (reflectFun g.pdf) volume :=
    g.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving (Measure.measurePreserving_neg volume).quasiMeasurePreserving
  have hg_refl_α : Integrable (fun x => |reflectFun g.pdf x| ^ α) volume :=
    (((Measure.measurePreserving_neg volume).integrable_comp_emb (MeasurableEquiv.neg _).measurableEmbedding).mpr hg).congr
      (Eventually.of_forall fun x => by dsimp only [Function.comp_apply, reflectFun]; rw [abs_of_nonneg (g.nonneg _)])
  have hH_α' : Integrable (fun x => |(H.pdf x) ^ (α - 1)| ^ (α / (α - 1))) volume :=
    hH_fin.congr (Eventually.of_forall fun x => by
      dsimp only
      rw [abs_of_nonneg (Real.rpow_nonneg (H.nonneg x) _), ← Real.rpow_mul (H.nonneg x), mul_div_cancel₀ _ hα1.ne'])
  have ⟨hW_cont, ⟨BW, hBW⟩, _⟩ := conv_C0_of_Lp_Lq hα hα'_pos hconj hg_refl_meas
    ((Real.continuous_rpow_const hα1.le).comp_aestronglyMeasurable H.integrable.aestronglyMeasurable)
    hg_refl_α hH_α'
  have hE_meas : AEStronglyMeasurable E volume :=
    (aestronglyMeasurable_const.add
      ((continuous_id.div_const U).comp_aestronglyMeasurable
        (((Real.continuous_rpow_const hα1.le).comp_aestronglyMeasurable f.integrable.aestronglyMeasurable).const_mul w))).sub
      ((continuous_id.div_const M).comp_aestronglyMeasurable hW_cont.aestronglyMeasurable)
  -- Step 1: `0 ≤ E x` a.e. on `ℝ^d`! Test on `S_n = {x ∈ B(n) | E x < 0}` with `φ = 1_{S_n}`!
  have hE_ge0 : ∀ᵐ x : Fin d → ℝ ∂volume, 0 ≤ E x := by
    -- Suffices to show `volume {x ∈ B(n) | E x < 0} = 0` for every `n : ℕ`!
    have hball_null : ∀ n : ℕ, volume (euclidBall d (n : ℝ) ∩ { x | E x < 0 }) = 0 := by
      intro n
      -- Pick a measurable representative `E₀ =ᵐ E`
      obtain ⟨E₀, hE₀_meas, hE₀_ae⟩ := hE_meas
      let S : Set (Fin d → ℝ) := euclidBall d (n : ℝ) ∩ { x | E₀ x < 0 }
      have hS_meas : MeasurableSet S :=
        (measurableSet_euclidBall d n).inter (measurableSet_lt hE₀_meas.measurable measurable_const)
      have hS_fin : volume S < ⊤ :=
        lt_of_le_of_lt (measure_mono inter_subset_left) (euclidBall_measure_lt_top d (Nat.cast_nonneg n))
      let φ : (Fin d → ℝ) → ℝ := S.indicator (fun _ => 1)
      have hφ_meas : AEStronglyMeasurable φ volume := aestronglyMeasurable_const.indicator hS_meas
      have hφ_int : Integrable φ volume := (integrableOn_const hS_fin.ne).integrable_indicator hS_meas
      have hφ_α : Integrable (fun x => |φ x| ^ α) volume :=
        hφ_int.congr (Eventually.of_forall fun x => by
          dsimp only [φ]; by_cases hx : x ∈ S <;> simp [hx, Real.zero_rpow hα0.ne'])
      have hvar := el_first_variation_ineq hd hα hβ hf hg hmin hφ_meas hφ_int hφ_α zero_lt_one
        (fun t ht => Eventually.of_forall fun x => add_nonneg (f.nonneg x)
          (mul_nonneg ht.1 (by dsimp only [φ]; by_cases hx : x ∈ S <;> simp [hx])))
        (fun t ht => by
          have hnn : 0 ≤ ∫ x, φ x := integral_nonneg fun x => by dsimp only [φ]; by_cases hx : x ∈ S <;> simp [hx]
          nlinarith [ht.1])
      -- `0 ≤ ∫_S E x = ∫_S E₀ x ≤ 0` forces `volume S = 0`!
      have hSE_int : IntegrableOn E₀ S volume := by
        -- `|E₀| ≤ 1 + w + w/U * f^(α-1) + BW/M` on `S`, and `f^(α-1) ∈ L^1(S)` since `f^(α-1) ≤ 1 + f^α`!
        have hdom : IntegrableOn (fun x => |1 - w| + (w / U) * (1 + (f.pdf x) ^ α) + max BW 0 / M) S volume :=
          ((integrableOn_const hS_fin.ne).add
            (((integrableOn_const hS_fin.ne).add hf.integrableOn).const_mul (w / U))).add (integrableOn_const hS_fin.ne)
        refine hdom.mono' hE₀_meas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_of_ae hE₀_ae] with x hx
        rw [← hx, Real.norm_eq_abs]
        have hf_pow_le : (f.pdf x) ^ (α - 1) ≤ 1 + (f.pdf x) ^ α := by
          rcases le_or_gt (f.pdf x) 1 with h1 | h1
          · linarith [Real.rpow_le_one (f.nonneg x) h1 hα1.le, Real.rpow_nonneg (f.nonneg x) α]
          · linarith [Real.rpow_le_rpow_of_exponent_le h1.le (by linarith : α - 1 ≤ α)]
        have h1 : |E x| ≤ |1 - w| + |w * (f.pdf x) ^ (α - 1) / U| + |W x / M| := by
          dsimp only [E]
          calc |1 - w + w * (f.pdf x) ^ (α - 1) / U - W x / M|
              ≤ |1 - w + w * (f.pdf x) ^ (α - 1) / U| + |W x / M| := abs_sub _ _
            _ ≤ |1 - w| + |w * (f.pdf x) ^ (α - 1) / U| + |W x / M| := add_le_add (abs_add_le _ _) le_rfl
        refine h1.trans (add_le_add (add_le_add le_rfl ?_) ?_)
        · rw [abs_of_nonneg (div_nonneg (mul_nonneg hw_pos.le (Real.rpow_nonneg (f.nonneg x) _)) hU_pos.le),
            mul_div_right_comm]
          exact mul_le_mul_of_nonneg_left hf_pow_le (div_nonneg hw_pos.le hU_pos.le)
        · rw [abs_div, abs_of_pos hM_pos]
          exact div_le_div_of_nonneg_right ((hBW x).trans (le_max_left BW 0)) hM_pos.le
      have hint_eq : (∫ x in S, E₀ x) = ∫ x, φ x * E x := by
        rw [← integral_indicator hS_meas]
        refine integral_congr_ae ?_
        filter_upwards [hE₀_ae] with x hx
        dsimp only [φ]
        by_cases hmem : x ∈ S
        · simp [hmem, hx]
        · simp [hmem]
      have hneg_ge : 0 ≤ ∫ x in S, (-E₀ x) := integral_nonneg_of_ae (by
        filter_upwards [ae_restrict_mem hS_meas] with x hx
        have hx2 : E₀ x < 0 := hx.2
        show 0 ≤ -E₀ x; linarith)
      have hneg_le : (∫ x in S, (-E₀ x)) ≤ 0 := by
        rw [integral_neg, neg_nonpos, hint_eq]; exact hvar
      have hneg_zero : (∫ x in S, (-E₀ x)) = 0 := le_antisymm hneg_le hneg_ge
      have hae_zero : (fun x => -E₀ x) =ᵐ[volume.restrict S] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (by
          filter_upwards [ae_restrict_mem hS_meas] with x hx
          have hx2 : E₀ x < 0 := hx.2
          show 0 ≤ -E₀ x; linarith)
          hSE_int.neg).mp hneg_zero
      have hS_vol : volume S = 0 := by
        have hbad : ∀ᵐ x ∂(volume.restrict S), False := by
          filter_upwards [ae_restrict_mem hS_meas, hae_zero] with x hx h0
          have : E₀ x < 0 := hx.2
          change -E₀ x = 0 at h0
          linarith
        simpa [ae_iff, Measure.restrict_apply_univ] using hbad
      refine measure_mono_null (fun x hx => ?_) (measure_union_null hS_vol (ae_iff.mp hE₀_ae))
      by_cases hEq : E x = E₀ x
      · left; exact ⟨hx.1, by have hx2 : E x < 0 := hx.2; show E₀ x < 0; linarith⟩
      · right; exact hEq
    have hunion : { x : Fin d → ℝ | E x < 0 } ⊆ ⋃ n : ℕ, (euclidBall d (n : ℝ) ∩ { x | E x < 0 }) := by
      intro x hx
      refine mem_iUnion.mpr ⟨⌈euclidNorm x⌉₊, ?_, hx⟩
      change euclidNormSq x ≤ ((⌈euclidNorm x⌉₊ : ℝ)) ^ 2
      rw [← euclidNorm_sq]
      exact pow_le_pow_left₀ (euclidNorm_nonneg x) (Nat.le_ceil _) 2
    rw [ae_iff]
    refine measure_mono_null (fun x hx => hunion (lt_of_not_ge hx)) (measure_iUnion_null hball_null)
  -- Step 2: `E x ≤ 0` a.e. on `{f > 0}`! Test on `S_n = {x ∈ B(n) | E₀ x > 0 ∧ 0 < f x}` with
  -- `φ = -(min (f x) n) * 1_{S_n}` (admissible for `t ∈ [0, 1/2]` since `0 ≤ -φ ≤ f` and `∫ |φ| ≤ ∫ f = 1`)!
  have hE_le0_on_pos : ∀ᵐ x : Fin d → ℝ ∂volume, 0 < f.pdf x → E x ≤ 0 := by
    have hball_null : ∀ n : ℕ, volume (euclidBall d (n : ℝ) ∩ { x | 0 < E x ∧ 0 < f.pdf x }) = 0 := by
      intro n
      obtain ⟨E₀, hE₀_meas, hE₀_ae⟩ := hE_meas
      obtain ⟨f₀, hf₀_meas, hf₀_ae⟩ := f.integrable.aestronglyMeasurable
      let S : Set (Fin d → ℝ) := euclidBall d (n : ℝ) ∩ ({ x | 0 < E₀ x } ∩ { x | 0 < f₀ x })
      have hS_meas : MeasurableSet S :=
        (measurableSet_euclidBall d n).inter
          ((measurableSet_lt measurable_const hE₀_meas.measurable).inter
            (measurableSet_lt measurable_const hf₀_meas.measurable))
      have hS_fin : volume S < ⊤ :=
        lt_of_le_of_lt (measure_mono inter_subset_left) (euclidBall_measure_lt_top d (Nat.cast_nonneg n))
      let φ : (Fin d → ℝ) → ℝ := S.indicator (fun x => -f.pdf x)
      have hφ_meas : AEStronglyMeasurable φ volume := f.integrable.aestronglyMeasurable.neg.indicator hS_meas
      have hφ_int : Integrable φ volume := f.integrable.neg.indicator hS_meas
      have hφ_α : Integrable (fun x => |φ x| ^ α) volume :=
        hf.mono' (((Real.continuous_rpow_const hα0.le).comp continuous_abs).comp_aestronglyMeasurable hφ_meas)
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
            dsimp only [φ]
            by_cases hx : x ∈ S
            · simp [hx, abs_of_nonneg (f.nonneg x)]
            · simp [hx, Real.zero_rpow hα0.ne', Real.rpow_nonneg (f.nonneg x) α])
      have hvar := el_first_variation_ineq hd hα hβ hf hg hmin hφ_meas hφ_int hφ_α (by norm_num : (0 : ℝ) < 1 / 2)
        (fun t ht => Eventually.of_forall fun x => by
          dsimp only [φ]; by_cases hx : x ∈ S
          · simp only [Set.indicator_of_mem hx]; nlinarith [f.nonneg x, ht.1, ht.2]
          · simp only [Set.indicator_of_notMem hx, mul_zero, add_zero]; exact f.nonneg x)
        (fun t ht => by
          have hle1 : -(∫ x, φ x) ≤ 1 := by
            rw [← integral_neg]
            calc (∫ x, -φ x) ≤ ∫ x, f.pdf x :=
                  integral_mono hφ_int.neg f.integrable fun x => by
                    dsimp only [φ]; by_cases hx : x ∈ S
                    · simp [hx]
                    · simp [hx, f.nonneg x]
              _ = 1 := f.integral_one
          nlinarith [ht.1, ht.2])
      -- `0 ≤ ∫_S (-f x) * E x` forces `∫_S f x * E x ≤ 0`, while `f x * E x > 0` a.e. on `S`, hence `volume S = 0`!
      have hfE_int : IntegrableOn (fun x => f.pdf x * E x) S volume := by
        have hdom : IntegrableOn (fun x => |1 - w| * f.pdf x + (w / U) * (f.pdf x) ^ α + (max BW 0 / M) * f.pdf x) S volume :=
          ((f.integrable.integrableOn.const_mul |1 - w|).add (hf.integrableOn.const_mul (w / U))).add
            (f.integrable.integrableOn.const_mul (max BW 0 / M))
        refine hdom.mono' (f.integrable.aestronglyMeasurable.mul (hE₀_meas.aestronglyMeasurable.congr hE₀_ae.symm)).restrict (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (f.nonneg x)]
        have h1 : |E x| ≤ |1 - w| + (w / U) * (f.pdf x) ^ (α - 1) + max BW 0 / M := by
          dsimp only [E]
          calc |1 - w + w * (f.pdf x) ^ (α - 1) / U - W x / M|
              ≤ |1 - w + w * (f.pdf x) ^ (α - 1) / U| + |W x / M| := abs_sub _ _
            _ ≤ |1 - w| + |w * (f.pdf x) ^ (α - 1) / U| + |W x / M| := add_le_add (abs_add_le _ _) le_rfl
            _ ≤ |1 - w| + (w / U) * (f.pdf x) ^ (α - 1) + max BW 0 / M := by
                refine add_le_add (add_le_add le_rfl ?_) ?_
                · rw [abs_of_nonneg (div_nonneg (mul_nonneg hw_pos.le (Real.rpow_nonneg (f.nonneg x) _)) hU_pos.le)]
                  linarith [show w * (f.pdf x) ^ (α - 1) / U = (w / U) * (f.pdf x) ^ (α - 1) by ring]
                · rw [abs_div, abs_of_pos hM_pos]
                  exact div_le_div_of_nonneg_right ((hBW x).trans (le_max_left BW 0)) hM_pos.le
        have hmul := mul_le_mul_of_nonneg_left h1 (f.nonneg x)
        refine hmul.trans_eq ?_
        have hfp : f.pdf x * (f.pdf x) ^ (α - 1) = (f.pdf x) ^ α := by
          rcases eq_or_lt_of_le (f.nonneg x) with h0 | hp
          · rw [← h0, zero_mul, Real.zero_rpow hα0.ne']
          · rw [mul_comm, ← Real.rpow_add_one hp.ne', sub_add_cancel]
        calc f.pdf x * (|1 - w| + w / U * (f.pdf x) ^ (α - 1) + max BW 0 / M)
            = |1 - w| * f.pdf x + w / U * (f.pdf x * (f.pdf x) ^ (α - 1)) + max BW 0 / M * f.pdf x := by ring
          _ = |1 - w| * f.pdf x + w / U * (f.pdf x) ^ α + max BW 0 / M * f.pdf x := by rw [hfp]
      have hint_eq : (∫ x in S, f.pdf x * E x) = -(∫ x, φ x * E x) := by
        rw [← integral_neg, ← integral_indicator hS_meas]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only [φ]; by_cases hx : x ∈ S <;> simp [hx]
      have hpos_ae : ∀ᵐ x ∂(volume.restrict S), 0 < f.pdf x * E x := by
        filter_upwards [ae_restrict_mem hS_meas, ae_restrict_of_ae hE₀_ae, ae_restrict_of_ae hf₀_ae] with x hx hEx hfx
        exact mul_pos (hfx.symm ▸ hx.2.2) (hEx.symm ▸ hx.2.1)
      have hge0 : 0 ≤ ∫ x in S, f.pdf x * E x :=
        integral_nonneg_of_ae (by filter_upwards [hpos_ae] with x hx; exact hx.le)
      have hle0 : (∫ x in S, f.pdf x * E x) ≤ 0 := by rw [hint_eq]; linarith
      have hae0 : (fun x => f.pdf x * E x) =ᵐ[volume.restrict S] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (by filter_upwards [hpos_ae] with x hx; exact hx.le) hfE_int).mp
          (le_antisymm hle0 hge0)
      have hS_vol : volume S = 0 := by
        have hbad : ∀ᵐ x ∂(volume.restrict S), False := by
          filter_upwards [hpos_ae, hae0] with x hx h0
          change f.pdf x * E x = 0 at h0; linarith
        simpa [ae_iff, Measure.restrict_apply_univ] using hbad
      refine measure_mono_null (fun x hx => ?_)
        (measure_union_null (measure_union_null hS_vol (ae_iff.mp hE₀_ae)) (ae_iff.mp hf₀_ae))
      by_cases h1 : E x = E₀ x
      · by_cases h2 : f.pdf x = f₀ x
        · left; left; exact ⟨hx.1, by have h21 : 0 < E x := hx.2.1; show 0 < E₀ x; linarith, by have h22 : 0 < f.pdf x := hx.2.2; show 0 < f₀ x; linarith⟩
        · right; exact h2
      · left; right; exact h1
    have hunion : { x : Fin d → ℝ | 0 < E x ∧ 0 < f.pdf x } ⊆
        ⋃ n : ℕ, (euclidBall d (n : ℝ) ∩ { x | 0 < E x ∧ 0 < f.pdf x }) := by
      intro x hx
      refine mem_iUnion.mpr ⟨⌈euclidNorm x⌉₊, ?_, hx⟩
      change euclidNormSq x ≤ ((⌈euclidNorm x⌉₊ : ℝ)) ^ 2
      rw [← euclidNorm_sq]
      exact pow_le_pow_left₀ (euclidNorm_nonneg x) (Nat.le_ceil _) 2
    rw [ae_iff]
    refine measure_mono_null (fun x hx => hunion ?_) (measure_iUnion_null hball_null)
    push Not at hx
    exact ⟨hx.2, hx.1⟩
  -- Step 3: Combine `0 ≤ E x` a.e. and `0 < f x → E x ≤ 0` a.e. into `eq:el-f` a.e.!
  filter_upwards [hE_ge0, hE_le0_on_pos] with x hge hle
  rcases eq_or_lt_of_le (f.nonneg x) with hf0 | hf_pos
  · -- `f x = 0`: `hge` gives `0 ≤ 1 - w - W x / M`, so `max (W x / M - (1 - w)) 0 = 0`!
    rw [← hf0, Real.zero_rpow hα1.ne']
    have hE0 : 0 ≤ 1 - w - W x / M := by
      dsimp only [E] at hge
      rw [← hf0, Real.zero_rpow hα1.ne', mul_zero, zero_div, add_zero] at hge
      exact hge
    rw [max_eq_right (by linarith), mul_zero]
  · -- `f x > 0`: `E x = 0`, so `W x / M - (1 - w) = w * f(x)^(α-1) / U > 0`!
    have hE0 : E x = 0 := le_antisymm (hle hf_pos) hge
    have hpos_rhs : 0 ≤ W x / M - (1 - w) := by
      dsimp only [E] at hE0
      have hterm : 0 ≤ w * (f.pdf x) ^ (α - 1) / U :=
        div_nonneg (mul_nonneg hw_pos.le (Real.rpow_nonneg hf_pos.le _)) hU_pos.le
      linarith
    rw [max_eq_left hpos_rhs]
    dsimp only [E] at hE0
    have heq : W x / M - (1 - w) = w * (f.pdf x) ^ (α - 1) / U := by linarith
    rw [heq]; field_simp [hw_pos.ne', hU_pos.ne']

set_option maxHeartbeats 600000 in
/-- **Theorem 1 (`thm:el`, Coupled Euler–Lagrange System and Continuous Compact Support):**
Every minimizing pair `(f, g)` of `R_β` admits bounded, continuous, compactly supported
representatives `(f̃, g̃)` satisfying the coupled Euler–Lagrange equations `eq:el-f`--`eq:el-g`
pointwise everywhere on `ℝ^d`. Moreover, if `f, g` agree a.e. with radial nonincreasing functions
on `ℝ^d \ {0}`, then `f̃, g̃` are `IsRadialNoninc` everywhere and `{f̃ > 0}`, `{g̃ > 0}` are
nonempty open Euclidean balls centered at the origin. -/
theorem thm_el {d : ℕ} (hd : 1 ≤ d) {α β : ℝ} (hα : 1 < α) (hβ : 0 < β)
    {f g : Density d} (hf : HasFiniteRenyiEntropy α f) (hg : HasFiniteRenyiEntropy α g)
    (hmin : ∀ f' g' : Density d, HasFiniteRenyiEntropy α f' → HasFiniteRenyiEntropy α g' →
      repiRatio α β f g ≤ repiRatio α β f' g') :
    ∃ (f_rep g_rep : Density d),
      f_rep.pdf =ᵐ[volume] f.pdf ∧ g_rep.pdf =ᵐ[volume] g.pdf ∧
      Continuous f_rep.pdf ∧ Continuous g_rep.pdf ∧
      HasCompactSupport f_rep.pdf ∧ HasCompactSupport g_rep.pdf ∧
      (∃ Bf : ℝ, ∀ x, f_rep.pdf x ≤ Bf) ∧ (∃ Bg : ℝ, ∀ x, g_rep.pdf x ≤ Bg) ∧
      HasFiniteRenyiEntropy α f_rep ∧ HasFiniteRenyiEntropy α g_rep ∧
      (let H := convDensityD f_rep g_rep
       let U := renyiNormPow α f_rep
       let V := renyiNormPow α g_rep
       let M := renyiNormPow α H
       let A := renyiPower α f_rep
       let B := renyiPower α g_rep
       let w := A ^ β / (A ^ β + B ^ β)
       (∀ x : Fin d → ℝ, (f_rep.pdf x) ^ (α - 1) =
         (U / w) * max ((∫ y, reflectFun g_rep.pdf y * (H.pdf (x - y)) ^ (α - 1)) / M - (1 - w)) 0) ∧
       (∀ x : Fin d → ℝ, (g_rep.pdf x) ^ (α - 1) =
         (V / (1 - w)) * max ((∫ y, reflectFun f_rep.pdf y * (H.pdf (x - y)) ^ (α - 1)) / M - w) 0)) ∧
      (∀ (f₀ g₀ : (Fin d → ℝ) → ℝ),
        (∀ x, 0 ≤ f₀ x) → (∀ x, 0 ≤ g₀ x) →
        IsRadialNonincPos f₀ → IsRadialNonincPos g₀ →
        f.pdf =ᵐ[volume] f₀ → g.pdf =ᵐ[volume] g₀ →
        IsRadialNoninc f_rep.pdf ∧ IsRadialNoninc g_rep.pdf ∧
        (∃ Rf : ℝ, 0 < Rf ∧ { x : Fin d → ℝ | 0 < f_rep.pdf x } = { x | euclidNorm x < Rf }) ∧
        (∃ Rg : ℝ, 0 < Rg ∧ { x : Fin d → ℝ | 0 < g_rep.pdf x } = { x | euclidNorm x < Rg })) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hα'_pos : 1 < α / (α - 1) := by rw [one_lt_div hα1]; linarith
  have hconj : 1 / α + 1 / (α / (α - 1)) = 1 := by field_simp [hα0.ne', hα1.ne']; ring
  let H := convDensityD f g
  have hH_fin : HasFiniteRenyiEntropy α H := (hasFiniteRenyiEntropy_conv hα hf hg).1
  let U := renyiNormPow α f
  let V := renyiNormPow α g
  let M := renyiNormPow α H
  let A := renyiPower α f
  let B := renyiPower α g
  let w := A ^ β / (A ^ β + B ^ β)
  have hU_pos : 0 < U := renyiNormPow_pos hα0 hf
  have hV_pos : 0 < V := renyiNormPow_pos hα0 hg
  have hM_pos : 0 < M := renyiNormPow_pos hα0 hH_fin
  have hA_pos : 0 < A := renyiPower_pos α f
  have hB_pos : 0 < B := renyiPower_pos α g
  have hAB_pos : 0 < A ^ β + B ^ β := add_pos (Real.rpow_pos_of_pos hA_pos β) (Real.rpow_pos_of_pos hB_pos β)
  have hw_pos : 0 < w := div_pos (Real.rpow_pos_of_pos hA_pos β) hAB_pos
  have h1mw_eq : 1 - w = B ^ β / (A ^ β + B ^ β) := by
    dsimp only [w]; field_simp [hAB_pos.ne']; ring
  have h1mw_pos : 0 < 1 - w := by rw [h1mw_eq]; exact div_pos (Real.rpow_pos_of_pos hB_pos β) hAB_pos
  -- Get both a.e. EL equations (second by symmetry `(g, f)`!)
  have hae_f := el_ae_eq_first hd hα hβ hf hg hmin
  have hmin_swap : ∀ g' f' : Density d, HasFiniteRenyiEntropy α g' → HasFiniteRenyiEntropy α f' →
      repiRatio α β g f ≤ repiRatio α β g' f' := by
    intro g' f' hg' hf'
    have hcomm : ∀ u v : Density d, repiRatio α β u v = repiRatio α β v u := fun u v => by
      unfold repiRatio powerMean
      rw [renyiPower_congr_pdf (convDensityD_comm u v), add_comm]
    rw [hcomm g f, hcomm g' f']
    exact hmin f' g' hf' hg'
  have hae_g_raw := el_ae_eq_first hd hα hβ hg hf hmin_swap
  have hae_g : ∀ᵐ x : Fin d → ℝ ∂volume,
      (g.pdf x) ^ (α - 1) = (V / (1 - w)) * max ((∫ y, reflectFun f.pdf y * (H.pdf (x - y)) ^ (α - 1)) / M - w) 0 := by
    have hH_comm : ∀ z, (convDensityD g f).pdf z = H.pdf z := fun z => convDensityD_comm g f z
    have hM_comm : renyiNormPow α (convDensityD g f) = M := by
      unfold renyiNormPow M; congr 1; funext z; rw [hH_comm]
    have hw_swap : B ^ β / (B ^ β + A ^ β) = 1 - w := by rw [add_comm, h1mw_eq]
    have h1mw_swap : 1 - B ^ β / (B ^ β + A ^ β) = w := by rw [hw_swap]; ring
    filter_upwards [hae_g_raw] with x hx
    rw [hM_comm, hw_swap] at hx
    simp only [sub_sub_cancel] at hx
    simpa only [hH_comm] using hx
  -- Define `Wf = ǧ * H^(α-1)` and `Wg = f̌ * H^(α-1)`, both in `C₀(ℝ^d)`!
  let Wf : (Fin d → ℝ) → ℝ := fun x => ∫ y, reflectFun g.pdf y * (H.pdf (x - y)) ^ (α - 1)
  let Wg : (Fin d → ℝ) → ℝ := fun x => ∫ y, reflectFun f.pdf y * (H.pdf (x - y)) ^ (α - 1)
  have hH_α' : Integrable (fun x => |(H.pdf x) ^ (α - 1)| ^ (α / (α - 1))) volume :=
    hH_fin.congr (Eventually.of_forall fun x => by
      dsimp only
      rw [abs_of_nonneg (Real.rpow_nonneg (H.nonneg x) _), ← Real.rpow_mul (H.nonneg x), mul_div_cancel₀ _ hα1.ne'])
  have hWf_C0 := conv_C0_of_Lp_Lq hα hα'_pos hconj
    (g.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving (Measure.measurePreserving_neg volume).quasiMeasurePreserving)
    ((Real.continuous_rpow_const hα1.le).comp_aestronglyMeasurable H.integrable.aestronglyMeasurable)
    ((((Measure.measurePreserving_neg volume).integrable_comp_emb (MeasurableEquiv.neg _).measurableEmbedding).mpr hg).congr
      (Eventually.of_forall fun x => by dsimp only [Function.comp_apply, reflectFun]; rw [abs_of_nonneg (g.nonneg _)]))
    hH_α'
  have hWg_C0 := conv_C0_of_Lp_Lq hα hα'_pos hconj
    (f.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving (Measure.measurePreserving_neg volume).quasiMeasurePreserving)
    ((Real.continuous_rpow_const hα1.le).comp_aestronglyMeasurable H.integrable.aestronglyMeasurable)
    ((((Measure.measurePreserving_neg volume).integrable_comp_emb (MeasurableEquiv.neg _).measurableEmbedding).mpr hf).congr
      (Eventually.of_forall fun x => by dsimp only [Function.comp_apply, reflectFun]; rw [abs_of_nonneg (f.nonneg _)]))
    hH_α'
  -- Define the continuous compactly supported representatives `f_pdf, g_pdf`!
  let f_pdf : (Fin d → ℝ) → ℝ := fun x => ((U / w) * max (Wf x / M - (1 - w)) 0) ^ (1 / (α - 1))
  let g_pdf : (Fin d → ℝ) → ℝ := fun x => ((V / (1 - w)) * max (Wg x / M - w) 0) ^ (1 / (α - 1))
  have hf_pdf_ae : f_pdf =ᵐ[volume] f.pdf := by
    filter_upwards [hae_f] with x hx
    dsimp only [f_pdf, Wf]; rw [← hx, ← Real.rpow_mul (f.nonneg x), mul_one_div_cancel hα1.ne', Real.rpow_one]
  have hg_pdf_ae : g_pdf =ᵐ[volume] g.pdf := by
    filter_upwards [hae_g] with x hx
    dsimp only [g_pdf, Wg]; rw [← hx, ← Real.rpow_mul (g.nonneg x), mul_one_div_cancel hα1.ne', Real.rpow_one]
  let f_rep : Density d := {
    pdf := f_pdf
    nonneg := fun x => Real.rpow_nonneg (mul_nonneg (div_nonneg hU_pos.le hw_pos.le) (le_max_right _ _)) _
    integrable := f.integrable.congr hf_pdf_ae.symm
    integral_one := by rw [integral_congr_ae hf_pdf_ae, f.integral_one]
  }
  let g_rep : Density d := {
    pdf := g_pdf
    nonneg := fun x => Real.rpow_nonneg (mul_nonneg (div_nonneg hV_pos.le h1mw_pos.le) (le_max_right _ _)) _
    integrable := g.integrable.congr hg_pdf_ae.symm
    integral_one := by rw [integral_congr_ae hg_pdf_ae, g.integral_one]
  }
  have hf_rep_fin : HasFiniteRenyiEntropy α f_rep :=
    hf.congr (by filter_upwards [hf_pdf_ae] with x hx; dsimp only [f_rep]; rw [hx])
  have hg_rep_fin : HasFiniteRenyiEntropy α g_rep :=
    hg.congr (by filter_upwards [hg_pdf_ae] with x hx; dsimp only [g_rep]; rw [hx])
  have hf_cont : Continuous f_rep.pdf :=
    (Real.continuous_rpow_const (by positivity)).comp
      (continuous_const.mul ((hWf_C0.1.div_const M |>.sub continuous_const).max continuous_const))
  have hg_cont : Continuous g_rep.pdf :=
    (Real.continuous_rpow_const (by positivity)).comp
      (continuous_const.mul ((hWg_C0.1.div_const M |>.sub continuous_const).max continuous_const))
  -- Compact support from vanishing at infinity!
  have hsupp_of_C0 : ∀ (Wfun : (Fin d → ℝ) → ℝ) (c0 θ : ℝ), 0 < c0 → 0 < θ →
      (∀ ε > 0, ∃ R > 0, ∀ x : Fin d → ℝ, R < euclidNorm x → |Wfun x| < ε) →
      HasCompactSupport (fun x => (c0 * max (Wfun x / M - θ) 0) ^ (1 / (α - 1))) := by
    intro Wfun c0 θ hc0 hθ hvan
    obtain ⟨R, hR_pos, hR⟩ := hvan (θ * M / 2) (by positivity)
    have hK : IsCompact (euclidBall d R) := by
      have hsub : euclidBall d R ⊆ Metric.closedBall (0 : Fin d → ℝ) R := fun x hx => by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_pos.le]
        intro i
        have hsq : (x i) ^ 2 ≤ R ^ 2 := le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)) hx
        rw [Real.norm_eq_abs]; nlinarith [sq_abs (x i), abs_nonneg (x i)]
      have hcl : IsClosed (euclidBall d R) := by
        have hc : Continuous (euclidNormSq (d := d)) := by unfold euclidNormSq; fun_prop
        exact isClosed_le hc continuous_const
      exact (isCompact_closedBall (0 : Fin d → ℝ) R).of_isClosed_subset hcl hsub
    refine HasCompactSupport.of_support_subset_isCompact hK fun x hx => ?_
    by_contra hnot
    apply hx
    have hgt : R < euclidNorm x := by
      change ¬ (euclidNormSq x ≤ R ^ 2) at hnot; push Not at hnot
      have := Real.sqrt_lt_sqrt (sq_nonneg R) hnot
      rwa [Real.sqrt_sq hR_pos.le] at this
    have hlt := hR x hgt
    have hle0 : Wfun x / M - θ ≤ 0 := by
      have h1 : Wfun x ≤ θ * M / 2 := (le_abs_self _).trans hlt.le
      rw [sub_nonpos, div_le_iff₀ hM_pos]; nlinarith
    dsimp only
    rw [max_eq_right hle0, mul_zero, Real.zero_rpow (by positivity)]
  have hf_supp : HasCompactSupport f_rep.pdf := hsupp_of_C0 Wf (U / w) (1 - w) (div_pos hU_pos hw_pos) h1mw_pos hWf_C0.2.2
  have hg_supp : HasCompactSupport g_rep.pdf := hsupp_of_C0 Wg (V / (1 - w)) w (div_pos hV_pos h1mw_pos) hw_pos hWg_C0.2.2
  obtain ⟨Bf, hBf⟩ := hf_supp.exists_bound_of_continuous hf_cont
  obtain ⟨Bg, hBg⟩ := hg_supp.exists_bound_of_continuous hg_cont
  -- Replacing `(f, g)` by `(f_rep, g_rep)` leaves `H, U, V, M, A, B, w, Wf, Wg` unchanged!
  have hH_rep_eq : ∀ x, (convDensityD f_rep g_rep).pdf x = H.pdf x := fun x => by
    change (∫ y, f_rep.pdf y * g_rep.pdf (x - y)) = ∫ y, f.pdf y * g.pdf (x - y)
    refine integral_congr_ae ?_
    have hg_shift : (fun y => g_rep.pdf (x - y)) =ᵐ[volume] fun y => g.pdf (x - y) :=
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hg_pdf_ae
    filter_upwards [hf_pdf_ae, hg_shift] with y hy1 hy2
    dsimp only [f_rep, g_rep] at hy1 hy2 ⊢; rw [hy1, hy2]
  have hU_eq : renyiNormPow α f_rep = U := integral_congr_ae (by filter_upwards [hf_pdf_ae] with x hx; dsimp only [f_rep]; rw [hx])
  have hV_eq : renyiNormPow α g_rep = V := integral_congr_ae (by filter_upwards [hg_pdf_ae] with x hx; dsimp only [g_rep]; rw [hx])
  have hM_eq : renyiNormPow α (convDensityD f_rep g_rep) = M := by
    unfold renyiNormPow M; congr 1; funext x; rw [hH_rep_eq]
  have hA_eq : renyiPower α f_rep = A := by
    unfold renyiPower renyiEntropyPower renyiDiffEntropy A
    change Real.exp (2 / (d : ℝ) * (1 / (1 - α) * Real.log (renyiNormPow α f_rep))) =
      Real.exp (2 / (d : ℝ) * (1 / (1 - α) * Real.log (renyiNormPow α f)))
    rw [hU_eq]
  have hB_eq : renyiPower α g_rep = B := by
    unfold renyiPower renyiEntropyPower renyiDiffEntropy B
    change Real.exp (2 / (d : ℝ) * (1 / (1 - α) * Real.log (renyiNormPow α g_rep))) =
      Real.exp (2 / (d : ℝ) * (1 / (1 - α) * Real.log (renyiNormPow α g)))
    rw [hV_eq]
  have hWf_eq : ∀ x, (∫ y, reflectFun g_rep.pdf y * ((convDensityD f_rep g_rep).pdf (x - y)) ^ (α - 1)) = Wf x := fun x => by
    simp_rw [hH_rep_eq]
    refine integral_congr_ae ?_
    have h1 : reflectFun g_rep.pdf =ᵐ[volume] reflectFun g.pdf :=
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp hg_pdf_ae
    filter_upwards [h1] with y hy; rw [hy]
  have hWg_eq : ∀ x, (∫ y, reflectFun f_rep.pdf y * ((convDensityD f_rep g_rep).pdf (x - y)) ^ (α - 1)) = Wg x := fun x => by
    simp_rw [hH_rep_eq]
    refine integral_congr_ae ?_
    have h1 : reflectFun f_rep.pdf =ᵐ[volume] reflectFun f.pdf :=
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp hf_pdf_ae
    filter_upwards [h1] with y hy; rw [hy]
  refine ⟨f_rep, g_rep, hf_pdf_ae, hg_pdf_ae, hf_cont, hg_cont, hf_supp, hg_supp,
    ⟨Bf, fun x => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hBf x)⟩,
    ⟨Bg, fun x => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hBg x)⟩,
    hf_rep_fin, hg_rep_fin, ⟨?_, ?_⟩, ?_⟩
  · intro x
    rw [hU_eq, hM_eq, hA_eq, hB_eq, hWf_eq x]
    change (f_pdf x) ^ (α - 1) = _
    dsimp only [f_pdf]
    rw [← Real.rpow_mul (mul_nonneg (div_nonneg hU_pos.le hw_pos.le) (le_max_right _ _)),
      one_div_mul_cancel hα1.ne', Real.rpow_one]
  · intro x
    rw [hV_eq, hM_eq, hA_eq, hB_eq, hWg_eq x]
    change (g_pdf x) ^ (α - 1) = _
    dsimp only [g_pdf]
    rw [← Real.rpow_mul (mul_nonneg (div_nonneg hV_pos.le h1mw_pos.le) (le_max_right _ _)),
      one_div_mul_cancel hα1.ne', Real.rpow_one]
  · -- Radiality preservation + open centered ball positive sets!
    intro f₀ g₀ hf₀_nn hg₀_nn hf₀_rad hg₀_rad hf_eq_f₀ hg_eq_g₀
    -- Helper: from `u_rep =ᵐ u₀` with `u_rep ∈ C_c`, `u_rep ≤ B`, `IsRadialNonincPos u₀`,
    -- construct a bounded compactly supported `u₁` (`IsRadialNoninc u₁`) with `u₁ =ᵐ u_rep`!
    have hmk_rad : ∀ (u_rep : Density d) (u₀ : (Fin d → ℝ) → ℝ) (Bu : ℝ),
        Continuous u_rep.pdf → HasCompactSupport u_rep.pdf → (∀ x, u_rep.pdf x ≤ Bu) →
        (∀ x, 0 ≤ u₀ x) → IsRadialNonincPos u₀ → u_rep.pdf =ᵐ[volume] u₀ →
        ∃ (u₁ : (Fin d → ℝ) → ℝ) (R : ℝ), 0 < R ∧ (∀ x, 0 ≤ u₁ x) ∧ Measurable u₁ ∧
          IsRadialNoninc u₁ ∧ (∀ x, u₁ x ≤ max Bu 0) ∧ (∀ x, R < euclidNorm x → u₁ x = 0) ∧
          u_rep.pdf =ᵐ[volume] u₁ := by
      intro u_rep u₀ Bu hu_cont hu_supp hu_bdd hu₀_nn hu₀_rad hu_ae
      have hcont_norm : Continuous (euclidNorm (d := d)) := by unfold euclidNorm euclidNormSq; fun_prop
      obtain ⟨R0, hR0⟩ := (hu_supp.image hcont_norm).isBounded.subset_closedBall 0
      set R := max R0 0 + 1
      have hR_pos : 0 < R := by dsimp only [R]; linarith [le_max_right R0 0]
      have hu_zero_out : ∀ x, R < euclidNorm x → u_rep.pdf x = 0 := fun x hx => by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have h1 := hR0 (mem_image_of_mem euclidNorm hmem)
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (euclidNorm_nonneg x)] at h1
        dsimp only [R] at hx; linarith [le_max_left R0 0]
      -- Show `u₀ x ≤ max Bu 0` for all `x ≠ 0` and `u₀ x = 0` for `euclidNorm x > R`!
      have hu₀_bdd : ∀ x, 0 < euclidNorm x → u₀ x ≤ max Bu 0 := by
        intro x hx
        -- On the open ball `B(‖x‖)`, `u₀ y ≥ u₀ x` (for `y ≠ 0`), and `u₀ = u_rep ≤ Bu` a.e.!
        by_contra hgt; push Not at hgt
        have hsub : { y : Fin d → ℝ | 0 < euclidNorm y ∧ euclidNorm y ≤ euclidNorm x } ⊆
            { y | u_rep.pdf y ≠ u₀ y } := fun y ⟨hy0, hyx⟩ => by
          intro heq
          have h1 : u₀ x ≤ u₀ y := hu₀_rad y x hy0 hyx
          have h2 : u_rep.pdf y ≤ max Bu 0 := (hu_bdd y).trans (le_max_left Bu 0)
          linarith
        have hvol_pos : 0 < volume { y : Fin d → ℝ | 0 < euclidNorm y ∧ euclidNorm y ≤ euclidNorm x } := by
          have hdiff : euclidBall d (euclidNorm x) \ { y | euclidNorm y = 0 } ⊆
              { y | 0 < euclidNorm y ∧ euclidNorm y ≤ euclidNorm x } := fun y ⟨hy1, hy2⟩ => by
            refine ⟨lt_of_le_of_ne (euclidNorm_nonneg y) (Ne.symm hy2), ?_⟩
            rw [← Real.sqrt_sq hx.le]; exact Real.sqrt_le_sqrt hy1
          have hball_pos : 0 < volume (euclidBall d (euclidNorm x)) := by
            have h1 := euclidBall_volume_scale d hx
            have h2 : 0 < (volume (euclidBall d (euclidNorm x))).toReal := by
              rw [h1]; exact mul_pos (pow_pos hx d) (ballVol_pos d)
            exact ENNReal.toReal_pos_iff.mp h2 |>.1
          have hzero : volume { y : Fin d → ℝ | euclidNorm y = 0 } = 0 := volume_sphere_zero hd 0
          have hsd : volume (euclidBall d (euclidNorm x) \ { y | euclidNorm y = 0 }) =
              volume (euclidBall d (euclidNorm x)) :=
            measure_diff_null hzero
          exact lt_of_lt_of_le (hsd ▸ hball_pos) (measure_mono hdiff)
        have hnull : volume { y | u_rep.pdf y ≠ u₀ y } = 0 := ae_iff.mp hu_ae
        exact hvol_pos.ne' (measure_mono_null hsub hnull)
      have hu₀_zero : ∀ x, R < euclidNorm x → u₀ x = 0 := by
        intro x hx
        by_contra hne
        have hpos : 0 < u₀ x := lt_of_le_of_ne (hu₀_nn x) (Ne.symm hne)
        -- On the open shell `R < ‖y‖ ≤ ‖x‖`, `u₀ y ≥ u₀ x > 0` while `u_rep y = 0`, contradicting `u_rep =ᵐ u₀`!
        have hsub : euclidBall d (euclidNorm x) \ euclidBall d R ⊆ { y | u_rep.pdf y ≠ u₀ y } := fun y ⟨hy1, hy2⟩ => by
          intro heq
          have hyR : R < euclidNorm y := by
            change ¬ (euclidNormSq y ≤ R ^ 2) at hy2; push Not at hy2
            have := Real.sqrt_lt_sqrt (sq_nonneg R) hy2
            rwa [Real.sqrt_sq hR_pos.le] at this
          have hyx : euclidNorm y ≤ euclidNorm x := by
            rw [← Real.sqrt_sq (lt_trans hR_pos hx).le]; exact Real.sqrt_le_sqrt hy1
          have h1 : u₀ x ≤ u₀ y := hu₀_rad y x (lt_trans hR_pos hyR) hyx
          have h0 : u_rep.pdf y = 0 := hu_zero_out y hyR
          linarith
        have hshell_pos : 0 < volume (euclidBall d (euclidNorm x) \ euclidBall d R) := by
          have hsub_b : euclidBall d R ⊆ euclidBall d (euclidNorm x) := fun y hy =>
            le_trans hy (pow_le_pow_left₀ hR_pos.le hx.le 2)
          rw [measure_sdiff hsub_b (measurableSet_euclidBall d R).nullMeasurableSet
            (euclidBall_measure_lt_top d hR_pos.le).ne]
          have hlt : volume (euclidBall d R) < volume (euclidBall d (euclidNorm x)) := by
            rw [← ENNReal.ofReal_toReal (euclidBall_measure_lt_top d hR_pos.le).ne,
              ← ENNReal.ofReal_toReal (euclidBall_measure_lt_top d (lt_trans hR_pos hx).le).ne,
              euclidBall_volume_scale d hR_pos, euclidBall_volume_scale d (lt_trans hR_pos hx)]
            exact ENNReal.ofReal_lt_ofReal_iff (mul_pos (pow_pos (lt_trans hR_pos hx) d) (ballVol_pos d)) |>.mpr
              (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hx hR_pos.le (by omega)) (ballVol_pos d))
          exact tsub_pos_of_lt hlt
        exact hshell_pos.ne' (measure_mono_null hsub (ae_iff.mp hu_ae))
      -- Define `u₁ x = if euclidNorm x = 0 then max Bu 0 else u₀ x` (antitone in `euclidNorm`, hence measurable!)
      let u₁ : (Fin d → ℝ) → ℝ := fun x => if euclidNorm x = 0 then max Bu 0 else u₀ x
      have hu₁_rad : IsRadialNoninc u₁ := fun x y hxy => by
        dsimp only [u₁]
        by_cases hy0 : euclidNorm y = 0 <;> by_cases hx0 : euclidNorm x = 0 <;> simp only [hy0, hx0, ↓reduceIte]
        · exact le_rfl
        · have hx_pos : 0 < euclidNorm x := lt_of_le_of_ne (euclidNorm_nonneg x) (Ne.symm hx0)
          linarith
        · exact hu₀_bdd y (lt_of_le_of_ne (euclidNorm_nonneg y) (Ne.symm hy0))
        · exact hu₀_rad x y (lt_of_le_of_ne (euclidNorm_nonneg x) (Ne.symm hx0)) hxy
      have hu₁_meas : Measurable u₁ := by
        -- Every `IsRadialNoninc` function factors as `φ ∘ euclidNorm` with `φ` antitone on `ℝ`!
        let e0 : Fin d → ℝ := fun i => if i = ⟨0, hd⟩ then 1 else 0
        have he0 : euclidNorm e0 = 1 := by
          unfold euclidNorm euclidNormSq e0
          rw [Finset.sum_eq_single ⟨0, hd⟩]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hre0 : ∀ r : ℝ, 0 ≤ r → euclidNorm (r • e0) = r := fun r hr => by
          unfold euclidNorm euclidNormSq
          have : ∑ i : Fin d, ((r • e0) i) ^ 2 = r ^ 2 * ∑ i : Fin d, (e0 i) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply, smul_eq_mul, mul_pow]
          rw [this, show ∑ i : Fin d, (e0 i) ^ 2 = 1 from by have := congrArg (· ^ 2) he0; rwa [euclidNorm_sq, one_pow] at this,
            mul_one, Real.sqrt_sq hr]
        let φ : ℝ → ℝ := fun r => if r < 0 then max Bu 0 else u₁ (r • e0)
        have hφ_anti : Antitone φ := fun r₁ r₂ h12 => by
          dsimp only [φ]
          by_cases h2 : r₂ < 0 <;> by_cases h1 : r₁ < 0 <;> simp only [h1, h2, ↓reduceIte]
          · exact le_rfl
          · linarith
          · have h0 : u₁ (0 : Fin d → ℝ) = max Bu 0 := by
              dsimp only [u₁]; rw [if_pos (by unfold euclidNorm euclidNormSq; simp)]
            rw [← h0]; exact hu₁_rad 0 (r₂ • e0) (by rw [show euclidNorm (0 : Fin d → ℝ) = 0 by unfold euclidNorm euclidNormSq; simp]; exact euclidNorm_nonneg _)
          · exact hu₁_rad (r₁ • e0) (r₂ • e0) (by rw [hre0 r₁ (not_lt.mp h1), hre0 r₂ (not_lt.mp h2)]; exact h12)
        have heq : u₁ = φ ∘ euclidNorm := by
          funext x; dsimp only [Function.comp_apply, φ]
          rw [if_neg (not_lt.mpr (euclidNorm_nonneg x))]
          exact hu₁_rad.eq_of_norm_eq (hre0 (euclidNorm x) (euclidNorm_nonneg x)).symm
        rw [heq]; exact hφ_anti.measurable.comp (measurable_euclidNorm d)
      have hu₁_ae : u_rep.pdf =ᵐ[volume] u₁ := by
        have hzero_ae : ∀ᵐ x : Fin d → ℝ ∂volume, euclidNorm x ≠ 0 := by
          rw [ae_iff]; simpa using volume_sphere_zero hd 0
        filter_upwards [hu_ae, hzero_ae] with x hx h0
        dsimp only [u₁]; rw [if_neg h0]; exact hx
      refine ⟨u₁, R, hR_pos, fun x => by dsimp only [u₁]; split_ifs; exact le_max_right Bu 0; exact hu₀_nn x,
        hu₁_meas, hu₁_rad, fun x => by dsimp only [u₁]; split_ifs with h0; exact le_rfl; exact hu₀_bdd x (lt_of_le_of_ne (euclidNorm_nonneg x) (Ne.symm h0)),
        fun x hx => by dsimp only [u₁]; rw [if_neg (lt_trans hR_pos hx).ne']; exact hu₀_zero x hx, hu₁_ae⟩
    obtain ⟨f₁, Rf1, hRf1_pos, hf₁_nn, hf₁_meas, hf₁_rad, hf₁_bdd, hf₁_zero, hf₁_ae⟩ :=
      hmk_rad f_rep f₀ Bf hf_cont hf_supp (fun x => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hBf x))
        hf₀_nn hf₀_rad (hf_pdf_ae.trans hf_eq_f₀)
    obtain ⟨g₁, Rg1, hRg1_pos, hg₁_nn, hg₁_meas, hg₁_rad, hg₁_bdd, hg₁_zero, hg₁_ae⟩ :=
      hmk_rad g_rep g₀ Bg hg_cont hg_supp (fun x => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hBg x))
        hg₀_nn hg₀_rad (hg_pdf_ae.trans hg_eq_g₀)
    -- Apply `lem_radial_conv` to `f₁ * g₁ = H`!
    have hH_eq_f1g1 : ∀ x, H.pdf x = ∫ y, f₁ y * g₁ (x - y) := fun x => by
      rw [← hH_rep_eq x]
      change (∫ y, f_rep.pdf y * g_rep.pdf (x - y)) = _
      refine integral_congr_ae ?_
      have hg_sh := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hg₁_ae
      filter_upwards [hf₁_ae, hg_sh] with y hy1 hy2
      have h1' : f_rep.pdf y = f₁ y := hy1
      have h2' : g_rep.pdf (x - y) = g₁ (x - y) := hy2
      rw [h1', h2']
    have hf1g1_int : ∀ x, Integrable (fun y => f₁ y * g₁ (x - y)) volume := fun x => by
      have hdom : Integrable (fun y => (max Bf 0 * max Bg 0) * (euclidBall d Rf1).indicator (fun _ => (1 : ℝ)) y) volume :=
        ((integrableOn_const (euclidBall_measure_lt_top d hRf1_pos.le).ne).integrable_indicator
          (measurableSet_euclidBall d Rf1)).const_mul _
      refine hdom.mono' (hf₁_meas.aestronglyMeasurable.mul
        (hg₁_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf₁_nn y) (hg₁_nn _))]
      by_cases hy : y ∈ euclidBall d Rf1
      · simp only [Set.indicator_of_mem hy, mul_one]
        exact mul_le_mul (hf₁_bdd y) (hg₁_bdd _) (hg₁_nn _) (le_max_right Bf 0)
      · have hy_gt : Rf1 < euclidNorm y := by
          change ¬ (euclidNormSq y ≤ Rf1 ^ 2) at hy; push Not at hy
          have := Real.sqrt_lt_sqrt (sq_nonneg Rf1) hy
          rwa [Real.sqrt_sq hRf1_pos.le] at this
        simp [hy, hf₁_zero y hy_gt]
    have hH_rad : IsRadialNoninc H.pdf := by
      have h1 := lem_radial_conv hd hf₁_nn hg₁_nn hf₁_meas hg₁_meas hf₁_rad hg₁_rad hf1g1_int
      intro x y hxy; rw [hH_eq_f1g1 x, hH_eq_f1g1 y]; exact h1 x y hxy
    have hH_pow_rad : IsRadialNoninc (fun x => (H.pdf x) ^ (α - 1)) := fun x y hxy =>
      Real.rpow_le_rpow (H.nonneg y) (hH_rad x y hxy) hα1.le
    have hH_pow_meas : Measurable (fun x => (H.pdf x) ^ (α - 1)) := by
      -- Since `H = f₁ * g₁` is bounded and `IsRadialNoninc`, `H` is measurable!
      have hH_cont : Continuous H.pdf := by
        have hg_alpha' : Integrable (fun x => |g_rep.pdf x| ^ (α / (α - 1))) volume := by
          obtain ⟨B0, hB0⟩ := hg_supp.exists_bound_of_continuous hg_cont
          refine (g_rep.integrable.const_mul (max B0 0 ^ (α / (α - 1) - 1))).mono'
            (((Real.continuous_rpow_const (by linarith)).comp continuous_abs).comp_aestronglyMeasurable g_rep.integrable.aestronglyMeasurable)
            (Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg (g_rep.nonneg x)]
          have hg_le : g_rep.pdf x ≤ max B0 0 := (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hB0 x : |g_rep.pdf x| ≤ B0).trans (le_max_left _ _))
          rcases eq_or_lt_of_le (g_rep.nonneg x) with h0 | hp
          · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
          · rw [show (g_rep.pdf x) ^ (α / (α - 1)) = (g_rep.pdf x) ^ (α / (α - 1) - 1) * g_rep.pdf x by
              rw [← Real.rpow_add_one hp.ne', sub_add_cancel]]
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le hg_le (by linarith)) hp.le
        have h1 := (conv_C0_of_Lp_Lq hα hα'_pos hconj f_rep.integrable.aestronglyMeasurable
          g_rep.integrable.aestronglyMeasurable
          (hf_rep_fin.congr (Eventually.of_forall fun x => by dsimp only; rw [abs_of_nonneg (f_rep.nonneg x)]))
          hg_alpha').1
        exact h1.congr fun x => hH_rep_eq x
      exact (Real.continuous_rpow_const hα1.le).measurable.comp hH_cont.measurable
    -- Apply `lem_radial_conv` again to `g₁ * H^(α-1) = Wf` and `f₁ * H^(α-1) = Wg`!
    have hWf_eq_g1 : ∀ x, Wf x = ∫ y, g₁ y * (H.pdf (x - y)) ^ (α - 1) := fun x => by
      dsimp only [Wf]
      refine integral_congr_ae ?_
      have h1 : reflectFun g.pdf =ᵐ[volume] g₁ := by
        have hae1 : reflectFun g.pdf =ᵐ[volume] reflectFun g₁ :=
          (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp (hg_pdf_ae.symm.trans hg₁_ae)
        filter_upwards [hae1] with y hy
        rw [hy]; unfold reflectFun
        exact hg₁_rad.eq_of_norm_eq (by unfold euclidNorm euclidNormSq; simp)
      filter_upwards [h1] with y hy; rw [hy]
    have hWg_eq_f1 : ∀ x, Wg x = ∫ y, f₁ y * (H.pdf (x - y)) ^ (α - 1) := fun x => by
      dsimp only [Wg]
      refine integral_congr_ae ?_
      have h1 : reflectFun f.pdf =ᵐ[volume] f₁ := by
        have hae1 : reflectFun f.pdf =ᵐ[volume] reflectFun f₁ :=
          (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp (hf_pdf_ae.symm.trans hf₁_ae)
        filter_upwards [hae1] with y hy
        rw [hy]; unfold reflectFun
        exact hf₁_rad.eq_of_norm_eq (by unfold euclidNorm euclidNormSq; simp)
      filter_upwards [h1] with y hy; rw [hy]
    have hWf_rad : IsRadialNoninc Wf := by
      have h1 := lem_radial_conv hd hg₁_nn (fun x => Real.rpow_nonneg (H.nonneg x) _)
        hg₁_meas hH_pow_meas hg₁_rad hH_pow_rad fun x => by
          have hg1_α : Integrable (fun y => |g₁ y| ^ α) volume :=
            hg_rep_fin.congr (by filter_upwards [hg₁_ae] with y hy; rw [hy, abs_of_nonneg (hg₁_nn y)])
          have hH_sh : Integrable (fun y => |(H.pdf (x - y)) ^ (α - 1)| ^ (α / (α - 1))) volume :=
            ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb (MeasurableEquiv.subLeft x).measurableEmbedding).mpr hH_α'
          exact (integral_abs_mul_le_holder hα hα'_pos hconj hg₁_meas.aestronglyMeasurable
            (hH_pow_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable hg1_α hH_sh).1
      intro x y hxy; rw [hWf_eq_g1 x, hWf_eq_g1 y]; exact h1 x y hxy
    have hWg_rad : IsRadialNoninc Wg := by
      have h1 := lem_radial_conv hd hf₁_nn (fun x => Real.rpow_nonneg (H.nonneg x) _)
        hf₁_meas hH_pow_meas hf₁_rad hH_pow_rad fun x => by
          have hf1_α : Integrable (fun y => |f₁ y| ^ α) volume :=
            hf_rep_fin.congr (by filter_upwards [hf₁_ae] with y hy; rw [hy, abs_of_nonneg (hf₁_nn y)])
          have hH_sh : Integrable (fun y => |(H.pdf (x - y)) ^ (α - 1)| ^ (α / (α - 1))) volume :=
            ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb (MeasurableEquiv.subLeft x).measurableEmbedding).mpr hH_α'
          exact (integral_abs_mul_le_holder hα hα'_pos hconj hf₁_meas.aestronglyMeasurable
            (hH_pow_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable hf1_α hH_sh).1
      intro x y hxy; rw [hWg_eq_f1 x, hWg_eq_f1 y]; exact h1 x y hxy
    have hf_rep_rad : IsRadialNoninc f_rep.pdf := fun x y hxy => by
      change f_pdf y ≤ f_pdf x; dsimp only [f_pdf]
      refine Real.rpow_le_rpow (mul_nonneg (div_nonneg hU_pos.le hw_pos.le) (le_max_right _ _))
        (mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_right
          (div_le_div_of_nonneg_right (hWf_rad x y hxy) hM_pos.le) _)) (div_nonneg hU_pos.le hw_pos.le)) (by positivity)
    have hg_rep_rad : IsRadialNoninc g_rep.pdf := fun x y hxy => by
      change g_pdf y ≤ g_pdf x; dsimp only [g_pdf]
      refine Real.rpow_le_rpow (mul_nonneg (div_nonneg hV_pos.le h1mw_pos.le) (le_max_right _ _))
        (mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_right
          (div_le_div_of_nonneg_right (hWg_rad x y hxy) hM_pos.le) _)) (div_nonneg hV_pos.le h1mw_pos.le)) (by positivity)
    -- Open centered Euclidean balls for `{f_rep > 0}` and `{g_rep > 0}`!
    have hball_pos_set : ∀ (u : Density d), Continuous u.pdf → HasCompactSupport u.pdf → IsRadialNoninc u.pdf →
        ∃ R : ℝ, 0 < R ∧ { x : Fin d → ℝ | 0 < u.pdf x } = { x | euclidNorm x < R } := by
      intro u hu_cont hu_supp hu_rad
      have hex_pos : ∃ x₀ : Fin d → ℝ, 0 < u.pdf x₀ := by
        by_contra hnone; push Not at hnone
        have h0 : ∀ x, u.pdf x = 0 := fun x => le_antisymm (hnone x) (u.nonneg x)
        have : (∫ x, u.pdf x) = 0 := by simp [h0]
        linarith [u.integral_one]
      obtain ⟨x₀, hx₀⟩ := hex_pos
      have hu0_pos : 0 < u.pdf 0 := lt_of_lt_of_le hx₀ (hu_rad 0 x₀ (by
        rw [show euclidNorm (0 : Fin d → ℝ) = 0 by unfold euclidNorm euclidNormSq; simp]; exact euclidNorm_nonneg _))
      -- `S_r = { euclidNorm x | 0 < u.pdf x }` is nonempty and bounded above (compact support)!
      let Sr : Set ℝ := euclidNorm '' { x : Fin d → ℝ | 0 < u.pdf x }
      have hSr_ne : Sr.Nonempty := ⟨euclidNorm x₀, x₀, hx₀, rfl⟩
      have hcont_norm : Continuous (euclidNorm (d := d)) := by unfold euclidNorm euclidNormSq; fun_prop
      obtain ⟨R0, hR0⟩ := (hu_supp.image hcont_norm).isBounded.subset_closedBall 0
      have hSr_bdd : BddAbove Sr := ⟨max R0 0, by
        rintro _ ⟨x, hx, rfl⟩
        have hmem : x ∈ tsupport u.pdf := subset_tsupport _ (ne_of_gt hx)
        have h1 := hR0 (mem_image_of_mem euclidNorm hmem)
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (euclidNorm_nonneg x)] at h1
        exact h1.trans (le_max_left R0 0)⟩
      set R := sSup Sr
      -- Since `u` is continuous and `u 0 > 0`, `u > 0` on a ball around `0`, so `R > 0`!
      have hR_pos : 0 < R := by
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hu_cont.continuousAt (u.pdf 0 / 2) (by linarith)
        let e0 : Fin d → ℝ := fun i => if i = ⟨0, hd⟩ then 1 else 0
        have he0 : euclidNorm e0 = 1 := by
          unfold euclidNorm euclidNormSq e0
          rw [Finset.sum_eq_single ⟨0, hd⟩]; simp; intro b _ hb; simp [hb]; intro h; exact absurd (Finset.mem_univ _) h
        let y : Fin d → ℝ := (δ / 2) • e0
        have hy_dist : dist y 0 < δ := by
          rw [dist_zero_right, pi_norm_lt_iff hδ_pos]
          intro i; change |((δ / 2) • e0) i| < δ
          dsimp only [Pi.smul_apply, smul_eq_mul, e0]
          by_cases hi : i = ⟨0, hd⟩
          · simp only [hi, ↓reduceIte, mul_one, abs_of_pos (show 0 < δ / 2 by linarith)]; linarith
          · simp only [hi, ↓reduceIte, mul_zero, abs_zero]; exact hδ_pos
        have hy_pos : 0 < u.pdf y := by
          have h1 := hδ hy_dist; rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1]
        have hy_norm : euclidNorm y = δ / 2 := by
          unfold euclidNorm euclidNormSq
          have : ∑ i : Fin d, (y i) ^ 2 = (δ / 2) ^ 2 * ∑ i : Fin d, (e0 i) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [y, Pi.smul_apply, smul_eq_mul, mul_pow]
          rw [this, show ∑ i : Fin d, (e0 i) ^ 2 = 1 from by have := congrArg (· ^ 2) he0; rwa [euclidNorm_sq, one_pow] at this,
            mul_one, Real.sqrt_sq (by linarith)]
        have hmem : δ / 2 ∈ Sr := ⟨y, hy_pos, hy_norm⟩
        exact lt_of_lt_of_le (by linarith) (le_csSup hSr_bdd hmem)
      refine ⟨R, hR_pos, Set.ext fun x => ?_⟩
      simp only [mem_setOf_eq]
      constructor
      · intro hx
        -- Openness of `{u > 0}` implies `euclidNorm x < R` strictly!
        have hopen : IsOpen { y : Fin d → ℝ | 0 < u.pdf y } := isOpen_lt continuous_const hu_cont
        obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp hopen x hx
        by_cases hx0_norm : euclidNorm x = 0
        · rw [hx0_norm]; exact hR_pos
        · have hx_norm_pos : 0 < euclidNorm x := lt_of_le_of_ne (euclidNorm_nonneg x) (Ne.symm hx0_norm)
          set c := 1 + ε / (2 * (euclidNorm x + 1))
          have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos hε_pos (show 0 < 2 * (euclidNorm x + 1) by linarith)]
          let y := c • x
          have hy_dist : dist y x < ε := by
            rw [dist_eq_norm, pi_norm_lt_iff hε_pos]
            intro i
            have hxi : |x i| ≤ euclidNorm x := by
              rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
              exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
            have hsub : y i - x i = (ε / (2 * (euclidNorm x + 1))) * x i := by
              change c * x i - x i = _; dsimp only [c]; ring
            rw [Pi.sub_apply, hsub, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
            have hdiv : ε / (2 * (euclidNorm x + 1)) * |x i| ≤ ε / 2 := by
              calc ε / (2 * (euclidNorm x + 1)) * |x i|
                  ≤ ε / (2 * (euclidNorm x + 1)) * (euclidNorm x + 1) :=
                    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                _ = ε / 2 := by field_simp [(show euclidNorm x + 1 ≠ 0 by linarith)]
            linarith
          have hy_pos : 0 < u.pdf y := hε hy_dist
          have hy_norm : euclidNorm y = c * euclidNorm x := by
            unfold euclidNorm euclidNormSq
            have : ∑ i : Fin d, (y i) ^ 2 = c ^ 2 * ∑ i : Fin d, (x i) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [y, Pi.smul_apply, smul_eq_mul, mul_pow]
            rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (by linarith)]
          exact lt_of_lt_of_le (by nlinarith) (le_csSup hSr_bdd ⟨y, hy_pos, hy_norm⟩)
      · intro hx_lt
        obtain ⟨_, ⟨y, hy_pos, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup hSr_ne hx_lt
        exact lt_of_lt_of_le hy_pos (hu_rad x y hy_gt.le)
    exact ⟨hf_rep_rad, hg_rep_rad,
      hball_pos_set f_rep hf_cont hf_supp hf_rep_rad,
      hball_pos_set g_rep hg_cont hg_supp hg_rep_rad⟩

set_option maxHeartbeats 600000 in
/-- **Proposition 3 (`prop:apriori`, Explicit A Priori Support and Height Bounds):**
Given any `r ∈ [c_d(α), 1)`, set `δ = 1 - r`, `D = δ^(-1/k)`, `s = max(1, 1/(α-1))`.
Every bounded, continuous, radially symmetric nonincreasing minimizing pair `(f, g)` of `R_1`
normalized by `N_α(f) + N_α(g) = 1` satisfies
`‖f‖_∞, ‖g‖_∞ ≤ (D^(2α) / δ)^(1/(α-1))` and `vol({f > 0}), vol({g > 0}) ≤ (D^(α-1) / δ)^s`.
Consequently, for any `T, L > 0` with `v_d T^d > (D^(α-1) / δ)^s` and
`L > (D^(2α) / δ)^(1/(α-1))`, both `f` and `g` are supported in `B_2^d(T)` and bounded by `L`. -/
theorem prop_apriori {d : ℕ} (hd : 1 ≤ d) {α r : ℝ} (hα : 1 < α)
    (hr_ge : optLinearConst d α ≤ r) (hr_lt : r < 1)
    {f g : Density d} (hf : HasFiniteRenyiEntropy α f) (hg : HasFiniteRenyiEntropy α g)
    (hf_cont : Continuous f.pdf) (hg_cont : Continuous g.pdf)
    (hf_rad : IsRadialNoninc f.pdf) (hg_rad : IsRadialNoninc g.pdf)
    (hnorm : renyiPower α f + renyiPower α g = 1)
    (hmin : ∀ f' g' : Density d, HasFiniteRenyiEntropy α f' → HasFiniteRenyiEntropy α g' →
      repiRatio α 1 f g ≤ repiRatio α 1 f' g') :
    let k := 2 * α / ((d : ℝ) * (α - 1))
    let δ := 1 - r
    let D := δ ^ (-(1 / k))
    let s := max 1 (1 / (α - 1))
    0 < δ ∧ δ < 1 / 2 ∧ 1 < D ∧
    (∀ x, f.pdf x ≤ (D ^ (2 * α) / δ) ^ (1 / (α - 1))) ∧
    (∀ x, g.pdf x ≤ (D ^ (2 * α) / δ) ^ (1 / (α - 1))) ∧
    (volume { x : Fin d → ℝ | 0 < f.pdf x }).toReal ≤ (D ^ (α - 1) / δ) ^ s ∧
    (volume { x : Fin d → ℝ | 0 < g.pdf x }).toReal ≤ (D ^ (α - 1) / δ) ^ s ∧
    (∀ T L : ℝ, 0 < T → 0 < L → (D ^ (α - 1) / δ) ^ s < ballVol d * T ^ d →
      (D ^ (2 * α) / δ) ^ (1 / (α - 1)) < L →
      (∀ x, f.pdf x ≤ L) ∧ (∀ x, g.pdf x ≤ L) ∧
      (∀ x, T ≤ euclidNorm x → f.pdf x = 0) ∧ (∀ x, T ≤ euclidNorm x → g.pdf x = 0)) := by
  intro k δ D s
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hk_pos : 0 < k := by positivity
  have hexp_k : 2 / ((d : ℝ) * (α - 1)) = k / α := by dsimp only [k]; field_simp [hα0.ne']
  -- Since `c_*(α) ≤ c_d(α) ≤ r < 1` and `1/2 < c_*(α)`, we have `δ = 1 - r ∈ (0, 1/2)` and `D > 1`!
  have hc_star_le_cd : cStar α ≤ optLinearConst d α :=
    le_trans (prop_tensorization hd (le_refl 1) hα).1.1 (prop_tensorization hd (le_refl 1) hα).1.2.1
  have hhalf_lt_cstar : (1 / 2 : ℝ) < cStar α := cStar_gt_half hα
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_lt_half : δ < 1 / 2 := by dsimp only [δ]; linarith
  have hD_gt1 : 1 < D := by
    dsimp only [D]
    rw [Real.rpow_neg hδ_pos.le]
    exact one_lt_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos hδ_pos _, Real.rpow_lt_one hδ_pos.le (by linarith) (by positivity)⟩
  have hD_pos : 0 < D := by linarith
  -- Apply Theorem 1 (`thm_el`) to `(f, g)` at `β = 1`: since `f, g` are continuous, `f_rep = f` and `g_rep = g` everywhere!
  obtain ⟨f_rep, g_rep, hf_ae, hg_ae, hf_rep_cont, hg_rep_cont, _, _, _, _, _, _, ⟨hel_f, hel_g⟩, hrad_res⟩ :=
    thm_el hd hα zero_lt_one hf hg hmin
  have hf_eq : ∀ x, f_rep.pdf x = f.pdf x := fun x =>
    congrFun (hf_rep_cont.ae_eq_iff_eq volume hf_cont |>.mp hf_ae) x
  have hg_eq : ∀ x, g_rep.pdf x = g.pdf x := fun x =>
    congrFun (hg_rep_cont.ae_eq_iff_eq volume hg_cont |>.mp hg_ae) x
  have ⟨_, _, ⟨Rf, hRf_pos, hRf_set⟩, ⟨Rg, hRg_pos, hRg_set⟩⟩ :=
    hrad_res f.pdf g.pdf f.nonneg g.nonneg hf_rad.toPos hg_rad.toPos (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)
  -- Set `H = f * g`, `A = N_α(f)`, `B = N_α(g)`, `U = ∫ f^α`, `V = ∫ g^α`, `M = ∫ H^α`
  let H := convDensityD f g
  have hH_fin : HasFiniteRenyiEntropy α H := (hasFiniteRenyiEntropy_conv hα hf hg).1
  set A := renyiPower α f
  set B := renyiPower α g
  set U := renyiNormPow α f
  set V := renyiNormPow α g
  set M := renyiNormPow α H
  have hA_pos : 0 < A := renyiPower_pos α f
  have hB_pos : 0 < B := renyiPower_pos α g
  have hU_pos : 0 < U := renyiNormPow_pos hα0 hf
  have hV_pos : 0 < V := renyiNormPow_pos hα0 hg
  have hM_pos : 0 < M := renyiNormPow_pos hα0 hH_fin
  -- Show `N_α(H) = R_1(f, g) = c_d(α) ≤ r < 1` and `A, B, N_α(H) ∈ [δ, 1]`!
  have hNH_eq_R1 : renyiPower α H = repiRatio α 1 f g := by
    unfold repiRatio; rw [powerMean_one hA_pos.le hB_pos.le, hnorm, div_one]
  have hR1_eq_cd : repiRatio α 1 f g = optLinearConst d α := by
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨repiRatio α 1 f g, f, g, hf, hg, rfl⟩ ?_
      rintro _ ⟨f', g', hf', hg', rfl⟩; exact hmin f' g' hf' hg'
    · exact csInf_le ⟨1 / 2, by rintro _ ⟨f', g', hf', hg', rfl⟩; exact repiRatio_one_ge_half hd hα hf' hg'⟩
        ⟨f, g, hf, hg, rfl⟩
  have hNH_le_r : renyiPower α H ≤ r := by rw [hNH_eq_R1, hR1_eq_cd]; exact hr_ge
  have hmax_le_NH : max A B ≤ renyiPower α H := renyiPower_conv_ge_max hd hα hf hg
  have hA_ge_δ : δ ≤ A := by linarith [le_max_right A B]
  have hB_ge_δ : δ ≤ B := by linarith [le_max_left A B]
  have hA_le_1 : A ≤ 1 := by linarith
  have hB_le_1 : B ≤ 1 := by linarith
  have hNH_ge_δ : δ ≤ renyiPower α H := by
    have : (1 / 2 : ℝ) ≤ renyiPower α H := by
      rw [hNH_eq_R1]; exact repiRatio_one_ge_half hd hα hf hg
    linarith
  have hNH_le_1 : renyiPower α H ≤ 1 := by linarith
  -- Deduce `1 ≤ U, V, M ≤ D^α`!
  have hbounds_of_N : ∀ u : Density d, HasFiniteRenyiEntropy α u →
      δ ≤ renyiPower α u → renyiPower α u ≤ 1 →
      1 ≤ renyiNormPow α u ∧ renyiNormPow α u ≤ D ^ α := by
    intro u hu hlo hhi
    rw [renyiPower_eq_rpow hd hα hu, hexp_k] at hlo hhi
    have hupos : 0 < renyiNormPow α u := renyiNormPow_pos hα0 hu
    constructor
    · by_contra hlt; push Not at hlt
      have : 1 < (renyiNormPow α u) ^ (-(k / α)) := by
        rw [Real.rpow_neg hupos.le]
        exact one_lt_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos hupos _, Real.rpow_lt_one hupos.le hlt (by positivity)⟩
      linarith
    · have h1 := Real.rpow_le_rpow hδ_pos.le hlo (show 0 ≤ α / k by positivity)
      rw [← Real.rpow_mul hupos.le, show -(k / α) * (α / k) = -(1 : ℝ) by field_simp [hα0.ne', hk_pos.ne'],
        Real.rpow_neg_one] at h1
      have h2 := inv_anti₀ (Real.rpow_pos_of_pos hδ_pos _) h1
      rw [inv_inv] at h2
      refine h2.trans_eq ?_
      dsimp only [D]
      rw [← Real.rpow_mul hδ_pos.le, ← Real.rpow_neg hδ_pos.le]
      congr 1; ring
  have ⟨hU_ge1, hU_le⟩ := hbounds_of_N f hf hA_ge_δ hA_le_1
  have ⟨hV_ge1, hV_le⟩ := hbounds_of_N g hg hB_ge_δ hB_le_1
  have ⟨hM_ge1, hM_le⟩ := hbounds_of_N H hH_fin hNH_ge_δ hNH_le_1
  -- Rewrite EL equations in terms of `(f, g, H, U, V, M, A, B)` (since `β = 1`, `w = A`, `1 - w = B`)!
  have hEL_f : ∀ x, (f.pdf x) ^ (α - 1) =
      (U / A) * max ((∫ y, reflectFun g.pdf y * (H.pdf (x - y)) ^ (α - 1)) / M - B) 0 := fun x => by
    have h1 := hel_f x
    have hA1 : renyiPower α f_rep = A := renyiPower_congr_pdf hf_eq
    have hB1 : renyiPower α g_rep = B := renyiPower_congr_pdf hg_eq
    have hU1 : renyiNormPow α f_rep = U := by unfold renyiNormPow U; congr 1; funext z; rw [hf_eq]
    have hM1 : renyiNormPow α (convDensityD f_rep g_rep) = M := by
      unfold renyiNormPow M H; congr 1; funext z; change (∫ y, f_rep.pdf y * g_rep.pdf (z - y)) ^ α = _
      simp_rw [hf_eq, hg_eq]; rfl
    have hH1 : ∀ z, (convDensityD f_rep g_rep).pdf z = H.pdf z := fun z => by
      change (∫ y, f_rep.pdf y * g_rep.pdf (z - y)) = ∫ y, f.pdf y * g.pdf (z - y); simp_rw [hf_eq, hg_eq]
    have hw1 : A ^ (1 : ℝ) / (A ^ (1 : ℝ) + B ^ (1 : ℝ)) = A := by rw [Real.rpow_one, Real.rpow_one, hnorm, div_one]
    have h1mw1 : 1 - A = B := by linarith
    rw [hf_eq x, hU1, hM1, hA1, hB1, hw1, h1mw1] at h1
    have hint_eq : (∫ y, reflectFun g_rep.pdf y * ((convDensityD f_rep g_rep).pdf (x - y)) ^ (α - 1)) =
        ∫ y, reflectFun g.pdf y * (H.pdf (x - y)) ^ (α - 1) :=
      integral_congr_ae (Eventually.of_forall fun y => by dsimp only [reflectFun]; rw [hg_eq (-y), hH1 (x - y)])
    rwa [hint_eq] at h1
  have hEL_g : ∀ x, (g.pdf x) ^ (α - 1) =
      (V / B) * max ((∫ y, reflectFun f.pdf y * (H.pdf (x - y)) ^ (α - 1)) / M - A) 0 := fun x => by
    have h1 := hel_g x
    have hA1 : renyiPower α f_rep = A := renyiPower_congr_pdf hf_eq
    have hB1 : renyiPower α g_rep = B := renyiPower_congr_pdf hg_eq
    have hV1 : renyiNormPow α g_rep = V := by unfold renyiNormPow V; congr 1; funext z; rw [hg_eq]
    have hM1 : renyiNormPow α (convDensityD f_rep g_rep) = M := by
      unfold renyiNormPow M H; congr 1; funext z; change (∫ y, f_rep.pdf y * g_rep.pdf (z - y)) ^ α = _
      simp_rw [hf_eq, hg_eq]; rfl
    have hH1 : ∀ z, (convDensityD f_rep g_rep).pdf z = H.pdf z := fun z => by
      change (∫ y, f_rep.pdf y * g_rep.pdf (z - y)) = ∫ y, f.pdf y * g.pdf (z - y); simp_rw [hf_eq, hg_eq]
    have hw1 : A ^ (1 : ℝ) / (A ^ (1 : ℝ) + B ^ (1 : ℝ)) = A := by rw [Real.rpow_one, Real.rpow_one, hnorm, div_one]
    have h1mw1 : 1 - A = B := by linarith
    rw [hg_eq x, hV1, hM1, hA1, hB1, hw1, h1mw1] at h1
    have hint_eq : (∫ y, reflectFun f_rep.pdf y * ((convDensityD f_rep g_rep).pdf (x - y)) ^ (α - 1)) =
        ∫ y, reflectFun f.pdf y * (H.pdf (x - y)) ^ (α - 1) :=
      integral_congr_ae (Eventually.of_forall fun y => by dsimp only [reflectFun]; rw [hf_eq (-y), hH1 (x - y)])
    rwa [hint_eq] at h1
  -- Height bound helper for `(u, v, U_u, A_u, B_u)`!
  have hheight : ∀ (u v : Density d) (Uu Au Bu : ℝ),
      HasFiniteRenyiEntropy α v → Uu ≤ D ^ α → renyiNormPow α v ≤ D ^ α →
      δ ≤ Au → 0 < Bu →
      (∀ x, (u.pdf x) ^ (α - 1) = (Uu / Au) * max ((∫ y, reflectFun v.pdf y * (H.pdf (x - y)) ^ (α - 1)) / M - Bu) 0) →
      ∀ x, u.pdf x ≤ (D ^ (2 * α) / δ) ^ (1 / (α - 1)) := by
    intro u v Uu Au Bu hv hUu hVv hAu hBu hEL x
    have hα'_pos : 1 < α / (α - 1) := by rw [one_lt_div hα1]; linarith
    have hconj : 1 / α + 1 / (α / (α - 1)) = 1 := by field_simp [hα0.ne', hα1.ne']; ring
    have hv_refl_α : Integrable (fun y => |reflectFun v.pdf y| ^ α) volume :=
      (((Measure.measurePreserving_neg volume).integrable_comp_emb (MeasurableEquiv.neg _).measurableEmbedding).mpr hv).congr
        (Eventually.of_forall fun y => by dsimp only [Function.comp_apply, reflectFun]; rw [abs_of_nonneg (v.nonneg _)])
    have hH_sh_α' : Integrable (fun y => |(H.pdf (x - y)) ^ (α - 1)| ^ (α / (α - 1))) volume :=
      (((Measure.measurePreserving_sub_left volume x).integrable_comp_emb (MeasurableEquiv.subLeft x).measurableEmbedding).mpr hH_fin).congr
        (Eventually.of_forall fun y => by
          dsimp only [Function.comp_apply]
          rw [abs_of_nonneg (Real.rpow_nonneg (H.nonneg _) _), ← Real.rpow_mul (H.nonneg _), mul_div_cancel₀ _ hα1.ne'])
    have hconv_le : (∫ y, reflectFun v.pdf y * (H.pdf (x - y)) ^ (α - 1)) ≤ D ^ α := by
      have h1 := (integral_abs_mul_le_holder hα hα'_pos hconj
        (v.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving (Measure.measurePreserving_neg volume).quasiMeasurePreserving)
        (((Real.continuous_rpow_const hα1.le).comp_aestronglyMeasurable H.integrable.aestronglyMeasurable).comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
        hv_refl_α hH_sh_α').2
      have hv_val : (∫ y, |reflectFun v.pdf y| ^ α) = renyiNormPow α v := by
        have h2 : (∫ y, |reflectFun v.pdf y| ^ α) = ∫ y, (v.pdf (-y)) ^ α :=
          integral_congr_ae (Eventually.of_forall fun y => by dsimp only [reflectFun]; rw [abs_of_nonneg (v.nonneg _)])
        rw [h2, integral_neg_eq_self (fun z => (v.pdf z) ^ α) volume]; rfl
      have hH_val : (∫ y, |(H.pdf (x - y)) ^ (α - 1)| ^ (α / (α - 1))) = M := by
        have h2 : (∫ y, |(H.pdf (x - y)) ^ (α - 1)| ^ (α / (α - 1))) = ∫ y, (H.pdf (x - y)) ^ α :=
          integral_congr_ae (Eventually.of_forall fun y => by
            dsimp only
            rw [abs_of_nonneg (Real.rpow_nonneg (H.nonneg _) _), ← Real.rpow_mul (H.nonneg _), mul_div_cancel₀ _ hα1.ne'])
        rw [h2, integral_sub_left_eq_self (fun z => (H.pdf z) ^ α) volume x]; rfl
      change |∫ y, reflectFun v.pdf y * (H.pdf (x - y)) ^ (α - 1)| ≤
        (∫ y, |reflectFun v.pdf y| ^ α) ^ (1 / α) * (∫ y, |(H.pdf (x - y)) ^ (α - 1)| ^ (α / (α - 1))) ^ (1 / (α / (α - 1))) at h1
      rw [hv_val, hH_val] at h1
      calc (∫ y, reflectFun v.pdf y * (H.pdf (x - y)) ^ (α - 1))
          ≤ |∫ y, reflectFun v.pdf y * (H.pdf (x - y)) ^ (α - 1)| := le_abs_self _
        _ ≤ (renyiNormPow α v) ^ (1 / α) * M ^ (1 / (α / (α - 1))) := h1
        _ ≤ (D ^ α) ^ (1 / α) * (D ^ α) ^ (1 / (α / (α - 1))) :=
            mul_le_mul (Real.rpow_le_rpow (renyiNormPow_nonneg α v) hVv (by positivity))
              (Real.rpow_le_rpow hM_pos.le hM_le (by positivity))
              (Real.rpow_nonneg hM_pos.le _) (Real.rpow_nonneg (by positivity) _)
        _ = D ^ α := by
            rw [← Real.rpow_add (Real.rpow_pos_of_pos hD_pos α), hconj, Real.rpow_one]
    have hpow_le : (u.pdf x) ^ (α - 1) ≤ D ^ (2 * α) / δ := by
      rw [hEL x]
      have hmax_le : max ((∫ y, reflectFun v.pdf y * (H.pdf (x - y)) ^ (α - 1)) / M - Bu) 0 ≤ D ^ α := by
        refine max_le ?_ (by positivity)
        have hdiv : (∫ y, reflectFun v.pdf y * (H.pdf (x - y)) ^ (α - 1)) / M ≤ D ^ α := by
          rw [div_le_iff₀ hM_pos]; nlinarith [hM_ge1, Real.rpow_pos_of_pos hD_pos α]
        linarith
      calc (Uu / Au) * max ((∫ y, reflectFun v.pdf y * (H.pdf (x - y)) ^ (α - 1)) / M - Bu) 0
          ≤ (D ^ α / δ) * D ^ α :=
            mul_le_mul (div_le_div₀ (by positivity) hUu hδ_pos hAu) hmax_le (le_max_right _ _) (by positivity)
        _ = D ^ (2 * α) / δ := by
            rw [div_mul_eq_mul_div, ← Real.rpow_add hD_pos, show α + α = 2 * α by ring]
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (u.nonneg x) _) hpow_le (show 0 ≤ 1 / (α - 1) by positivity)
    rwa [← Real.rpow_mul (u.nonneg x), mul_one_div_cancel hα1.ne', Real.rpow_one] at h1
  -- Support-volume bound helper via Markov's inequality!
  have hs_ge1 : 1 ≤ s := le_max_left _ _
  have hs_pos : 0 < s := by linarith
  -- Bound `∫ (H(x)^(α-1))^s dx ≤ D^(s * (α - 1))` in both cases `α ≥ 2` and `1 < α < 2`!
  have hH_s_bound : Integrable (fun x => ((H.pdf x) ^ (α - 1)) ^ s) volume ∧
      (∫ x, ((H.pdf x) ^ (α - 1)) ^ s) ≤ D ^ (s * (α - 1)) := by
    by_cases hα2 : 2 ≤ α
    · have hs_eq : s = 1 := max_eq_left ((div_le_one hα1).mpr (by linarith))
      rw [hs_eq, one_mul]
      simp_rw [Real.rpow_one]
      by_cases heq2 : α = 2
      · subst heq2
        norm_num
        refine ⟨H.integrable, ?_⟩
        rw [H.integral_one]; linarith
      · have hα_gt2 : 2 < α := lt_of_le_of_ne hα2 (Ne.symm heq2)
        -- Hölder on `H^(α-1) = H^(1/(α-1)) * (H^α)^((α-2)/(α-1))` with exponents `p = α - 1`, `q = (α - 1)/(α - 2)`!
        have hp_gt1 : 1 < α - 1 := by linarith
        have hq_gt1 : 1 < (α - 1) / (α - 2) := by rw [one_lt_div (by linarith)]; linarith
        have hpq : 1 / (α - 1) + 1 / ((α - 1) / (α - 2)) = 1 := by
          field_simp [hα1.ne', (show α - 2 ≠ 0 by linarith)]; ring
        have hsplit : ∀ x, (H.pdf x) ^ (α - 1) = (H.pdf x) ^ (1 / (α - 1)) * (H.pdf x) ^ (α * ((α - 2) / (α - 1))) := fun x => by
          rcases eq_or_lt_of_le (H.nonneg x) with h0 | hp
          · rw [← h0, Real.zero_rpow hα1.ne', Real.zero_rpow (by positivity), zero_mul]
          · rw [← Real.rpow_add hp]; congr 1; field_simp [hα1.ne']; ring
        have h1_int : Integrable (fun x => |(H.pdf x) ^ (1 / (α - 1))| ^ (α - 1)) volume :=
          H.integrable.congr (Eventually.of_forall fun x => by
            dsimp only
            rw [abs_of_nonneg (Real.rpow_nonneg (H.nonneg x) _), ← Real.rpow_mul (H.nonneg x),
              one_div_mul_cancel hα1.ne', Real.rpow_one])
        have h2_int : Integrable (fun x => |(H.pdf x) ^ (α * ((α - 2) / (α - 1)))| ^ ((α - 1) / (α - 2))) volume :=
          hH_fin.congr (Eventually.of_forall fun x => by
            dsimp only
            rw [abs_of_nonneg (Real.rpow_nonneg (H.nonneg x) _), ← Real.rpow_mul (H.nonneg x),
              show α * ((α - 2) / (α - 1)) * ((α - 1) / (α - 2)) = α by field_simp [hα1.ne', (show α - 2 ≠ 0 by linarith)]])
        have ⟨hint_mul, hle_mul⟩ := integral_abs_mul_le_holder hp_gt1 hq_gt1 hpq
          ((Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable H.integrable.aestronglyMeasurable)
          ((Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable H.integrable.aestronglyMeasurable)
          h1_int h2_int
        have hint_res : Integrable (fun x => (H.pdf x) ^ (α - 1)) volume :=
          hint_mul.congr (Eventually.of_forall fun x => (hsplit x).symm)
        refine ⟨hint_res, ?_⟩
        have h1_val : (∫ x, |(H.pdf x) ^ (1 / (α - 1))| ^ (α - 1)) = 1 := by
          rw [integral_congr_ae (Eventually.of_forall fun x => by
            rw [abs_of_nonneg (Real.rpow_nonneg (H.nonneg x) _), ← Real.rpow_mul (H.nonneg x),
              one_div_mul_cancel hα1.ne', Real.rpow_one]), H.integral_one]
        have h2_val : (∫ x, |(H.pdf x) ^ (α * ((α - 2) / (α - 1)))| ^ ((α - 1) / (α - 2))) = M := by
          rw [integral_congr_ae (Eventually.of_forall fun x => by
            rw [abs_of_nonneg (Real.rpow_nonneg (H.nonneg x) _), ← Real.rpow_mul (H.nonneg x),
              show α * ((α - 2) / (α - 1)) * ((α - 1) / (α - 2)) = α by field_simp [hα1.ne', (show α - 2 ≠ 0 by linarith)]])]; rfl
        rw [h1_val, h2_val, Real.one_rpow, one_mul, one_div_div] at hle_mul
        have hle_M : (∫ x, (H.pdf x) ^ (α - 1)) ≤ M ^ ((α - 2) / (α - 1)) := by
          calc (∫ x, (H.pdf x) ^ (α - 1)) = ∫ x, (H.pdf x) ^ (1 / (α - 1)) * (H.pdf x) ^ (α * ((α - 2) / (α - 1))) :=
                integral_congr_ae (Eventually.of_forall hsplit)
            _ ≤ |∫ x, (H.pdf x) ^ (1 / (α - 1)) * (H.pdf x) ^ (α * ((α - 2) / (α - 1)))| := le_abs_self _
            _ ≤ M ^ ((α - 2) / (α - 1)) := hle_mul
        calc (∫ x, (H.pdf x) ^ (α - 1)) ≤ M ^ ((α - 2) / (α - 1)) := hle_M
          _ ≤ (D ^ α) ^ ((α - 2) / (α - 1)) := Real.rpow_le_rpow hM_pos.le hM_le (by positivity)
          _ = D ^ (α * ((α - 2) / (α - 1))) := (Real.rpow_mul hD_pos.le _ _).symm
          _ ≤ D ^ (α - 1) := by
              refine Real.rpow_le_rpow_of_exponent_le hD_gt1.le ?_
              rw [mul_div_assoc', div_le_iff₀ hα1]; nlinarith
    · push Not at hα2
      have hs_eq : s = 1 / (α - 1) := max_eq_right ((one_le_div hα1).mpr (by linarith))
      rw [hs_eq]
      have heq : (fun x => ((H.pdf x) ^ (α - 1)) ^ (1 / (α - 1))) = H.pdf := by
        funext x; rw [← Real.rpow_mul (H.nonneg x), mul_one_div_cancel hα1.ne', Real.rpow_one]
      rw [heq, one_div_mul_cancel hα1.ne', Real.rpow_one, H.integral_one]
      exact ⟨H.integrable, hD_gt1.le⟩
  have hvol_bound : ∀ (u v : Density d) (Uu Au Bu R : ℝ),
      Continuous u.pdf → 0 < R → { x : Fin d → ℝ | 0 < u.pdf x } = { x | euclidNorm x < R } →
      0 < Uu → 0 < Au → δ ≤ Bu →
      (∀ x, (u.pdf x) ^ (α - 1) = (Uu / Au) * max ((∫ y, reflectFun v.pdf y * (H.pdf (x - y)) ^ (α - 1)) / M - Bu) 0) →
      (volume { x : Fin d → ℝ | 0 < u.pdf x }).toReal ≤ (D ^ (α - 1) / δ) ^ s := by
    intro u v Uu Au Bu R hu_cont hR_pos hR_eq hUu_pos hAu_pos hBu hEL
    -- By Jensen on probability density `v̌`, `((v̌ * H^(α-1))(x))^s ≤ (v̌ * (H^(α-1))^s)(x)`, whose integral is `∫ (H^(α-1))^s ≤ D^(s(α-1))`!
    let Wv : (Fin d → ℝ) → ℝ := fun x => ∫ y, reflectFun v.pdf y * (H.pdf (x - y)) ^ (α - 1)
    have hbase : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => reflectFun v.pdf q.2 * ((H.pdf q.1) ^ (α - 1)) ^ s)
        (volume.prod volume) := by
      have hv_refl : Integrable (reflectFun v.pdf) volume :=
        ((Measure.measurePreserving_neg volume).integrable_comp_emb (MeasurableEquiv.neg _).measurableEmbedding).mpr v.integrable
      simpa [mul_comm] using hH_s_bound.1.mul_prod hv_refl
    have hprod : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => reflectFun v.pdf q.2 * ((H.pdf (q.1 - q.2)) ^ (α - 1)) ^ s)
        (volume.prod volume) :=
      ((measurePreserving_shearSub d).integrable_comp_emb (shearSubEquiv d).measurableEmbedding).mpr hbase
    have hdom_int : Integrable (fun x => ∫ y, reflectFun v.pdf y * ((H.pdf (x - y)) ^ (α - 1)) ^ s) volume :=
      hprod.integral_prod_left
    have hdom_val : (∫ x, ∫ y, reflectFun v.pdf y * ((H.pdf (x - y)) ^ (α - 1)) ^ s) = ∫ x, ((H.pdf x) ^ (α - 1)) ^ s := by
      rw [integral_integral_swap hprod]
      have hinner : ∀ y, (∫ x, reflectFun v.pdf y * ((H.pdf (x - y)) ^ (α - 1)) ^ s) =
          reflectFun v.pdf y * ∫ x, ((H.pdf x) ^ (α - 1)) ^ s := fun y => by
        rw [integral_const_mul]; congr 1
        exact integral_sub_right_eq_self (fun z => ((H.pdf z) ^ (α - 1)) ^ s) y
      simp_rw [hinner, integral_mul_const]
      have hv1 : (∫ y, reflectFun v.pdf y) = 1 := by
        unfold reflectFun; rw [integral_neg_eq_self v.pdf volume, v.integral_one]
      rw [hv1, one_mul]
    -- On `{u > 0}`, `Wv x > M * Bu ≥ δ`, so `δ^s ≤ (Wv x)^s ≤ (v̌ * (H^(α-1))^s)(x)` a.e.!
    have hWv_gt : ∀ x, 0 < u.pdf x → δ ≤ Wv x := fun x hx => by
      have h1 := hEL x
      have hpos : 0 < (u.pdf x) ^ (α - 1) := Real.rpow_pos_of_pos hx _
      rw [h1] at hpos
      have hmax_pos : 0 < max (Wv x / M - Bu) 0 := pos_of_mul_pos_right hpos (div_nonneg hUu_pos.le hAu_pos.le)
      have hsub_pos : 0 < Wv x / M - Bu := by
        rcases le_or_gt (Wv x / M - Bu) 0 with hle | hgt
        · rw [max_eq_right hle] at hmax_pos; exact absurd hmax_pos (lt_irrefl _)
        · exact hgt
      have hWv_ge : M * Bu ≤ Wv x := by
        have hdiv : Bu < Wv x / M := by linarith
        have hmul := (lt_div_iff₀ hM_pos).mp hdiv
        linarith
      nlinarith [hM_ge1, hBu]
    have hpt_jensen : ∀ᵐ x : Fin d → ℝ ∂volume, (Wv x) ^ s ≤ ∫ y, reflectFun v.pdf y * ((H.pdf (x - y)) ^ (α - 1)) ^ s := by
      -- For `s = 1` it's equality; for `s > 1` it's Jensen with probability density `reflectFun v.pdf`!
      rcases eq_or_lt_of_le hs_ge1 with hs1 | hs_gt1
      · refine Eventually.of_forall fun x => ?_
        rw [← hs1]; simp_rw [Real.rpow_one]; exact le_rfl
      · -- Exactly the same 10-line tangent-line Jensen proof as in `Defs.lean`!
        have hv_refl_int : Integrable (reflectFun v.pdf) volume :=
          ((Measure.measurePreserving_neg volume).integrable_comp_emb (MeasurableEquiv.neg _).measurableEmbedding).mpr v.integrable
        have hv_refl_one : (∫ y, reflectFun v.pdf y) = 1 := by
          unfold reflectFun; rw [integral_neg_eq_self v.pdf volume, v.integral_one]
        filter_upwards [hprod.prod_right_ae] with x hx_s
        have hx_1 : Integrable (fun y => reflectFun v.pdf y * (H.pdf (x - y)) ^ (α - 1)) volume := by
          refine (hv_refl_int.add hx_s).mono'
            ((hv_refl_int.aestronglyMeasurable).mul
              (((Real.continuous_rpow_const hα1.le).comp_aestronglyMeasurable H.integrable.aestronglyMeasurable).comp_quasiMeasurePreserving
                (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving))
            (Eventually.of_forall fun y => ?_)
          dsimp only [reflectFun]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (v.nonneg _) (Real.rpow_nonneg (H.nonneg _) _))]
          have hpow : (H.pdf (x - y)) ^ (α - 1) ≤ 1 + ((H.pdf (x - y)) ^ (α - 1)) ^ s := by
            rcases le_or_gt ((H.pdf (x - y)) ^ (α - 1)) 1 with h1 | h1
            · linarith [Real.rpow_nonneg (Real.rpow_nonneg (H.nonneg (x - y)) (α - 1)) s]
            · have h2 := Real.rpow_le_rpow_of_exponent_le h1.le hs_ge1
              rw [Real.rpow_one] at h2; linarith
          have hmul := mul_le_mul_of_nonneg_left hpow (v.nonneg (-y))
          simpa [reflectFun, mul_add] using hmul
        set A0 := Wv x
        have hA0_nn : 0 ≤ A0 := integral_nonneg fun y => mul_nonneg (v.nonneg _) (Real.rpow_nonneg (H.nonneg _) _)
        rcases eq_or_lt_of_le hA0_nn with hA0 | hA0_pos
        · rw [← hA0, Real.zero_rpow hs_pos.ne']
          exact integral_nonneg fun y => mul_nonneg (v.nonneg _) (Real.rpow_nonneg (Real.rpow_nonneg (H.nonneg _) _) s)
        · have htang : ∀ t : ℝ, 0 ≤ t → A0 ^ s + s * A0 ^ (s - 1) * (t - A0) ≤ t ^ s := fun t ht => by
            have hy := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ 1 / s by positivity)
              (show 0 ≤ 1 - 1 / s by rw [sub_nonneg]; exact (div_le_one hs_pos).mpr hs_ge1)
              (Real.rpow_nonneg (div_nonneg ht hA0_pos.le) s) zero_le_one (by ring)
            rw [← Real.rpow_mul (div_nonneg ht hA0_pos.le), mul_one_div_cancel hs_pos.ne',
              Real.rpow_one, Real.one_rpow, mul_one, Real.div_rpow ht hA0_pos.le] at hy
            have hmul := mul_le_mul_of_nonneg_left hy (mul_nonneg hs_pos.le (Real.rpow_pos_of_pos hA0_pos s).le)
            have h1 : s * A0 ^ s * (t / A0) = s * A0 ^ (s - 1) * t := by
              rw [Real.rpow_sub hA0_pos, Real.rpow_one]; field_simp [hA0_pos.ne']
            have h2 : s * A0 ^ s * (1 / s * (t ^ s / A0 ^ s) + (1 - 1 / s) * 1) = t ^ s + (s - 1) * A0 ^ s := by
              field_simp [hs_pos.ne', (Real.rpow_pos_of_pos hA0_pos s).ne']
            have h3 : s * A0 ^ (s - 1) * A0 = s * A0 ^ s := by
              rw [mul_assoc, ← Real.rpow_add_one hA0_pos.ne', sub_add_cancel]
            linarith
          have hlin_int : Integrable (fun y => reflectFun v.pdf y * (A0 ^ s + s * A0 ^ (s - 1) * ((H.pdf (x - y)) ^ (α - 1) - A0))) volume := by
            have : (fun y => reflectFun v.pdf y * (A0 ^ s + s * A0 ^ (s - 1) * ((H.pdf (x - y)) ^ (α - 1) - A0))) =
                fun y => (A0 ^ s - s * A0 ^ (s - 1) * A0) * reflectFun v.pdf y +
                  s * A0 ^ (s - 1) * (reflectFun v.pdf y * (H.pdf (x - y)) ^ (α - 1)) := by funext y; ring
            rw [this]; exact (hv_refl_int.const_mul _).add (hx_1.const_mul _)
          have hle_int := integral_mono hlin_int hx_s fun y =>
            mul_le_mul_of_nonneg_left (htang _ (Real.rpow_nonneg (H.nonneg _) _)) (v.nonneg _)
          have hlhs : (∫ y, reflectFun v.pdf y * (A0 ^ s + s * A0 ^ (s - 1) * ((H.pdf (x - y)) ^ (α - 1) - A0))) = A0 ^ s := by
            have : (fun y => reflectFun v.pdf y * (A0 ^ s + s * A0 ^ (s - 1) * ((H.pdf (x - y)) ^ (α - 1) - A0))) =
                fun y => (A0 ^ s - s * A0 ^ (s - 1) * A0) * reflectFun v.pdf y +
                  s * A0 ^ (s - 1) * (reflectFun v.pdf y * (H.pdf (x - y)) ^ (α - 1)) := by funext y; ring
            rw [this, integral_add (hv_refl_int.const_mul _) (hx_1.const_mul _),
              integral_const_mul, integral_const_mul, hv_refl_one]
            dsimp only [A0, Wv]; ring
          rwa [hlhs] at hle_int
    -- Markov's inequality on `S = {u > 0}`!
    let S := { x : Fin d → ℝ | 0 < u.pdf x }
    have hS_meas : MeasurableSet S := (isOpen_lt continuous_const hu_cont).measurableSet
    have hS_sub : S ⊆ euclidBall d R := fun x hx => by
      have hlt : euclidNorm x < R := by change x ∈ { x | 0 < u.pdf x } at hx; rw [hR_eq] at hx; exact hx
      change euclidNormSq x ≤ R ^ 2; rw [← euclidNorm_sq]
      exact pow_le_pow_left₀ (euclidNorm_nonneg x) hlt.le 2
    have hS_fin : volume S < ⊤ := lt_of_le_of_lt (measure_mono hS_sub) (euclidBall_measure_lt_top d hR_pos.le)
    have hmarkov : (volume S).toReal * δ ^ s ≤ D ^ (s * (α - 1)) := by
      calc (volume S).toReal * δ ^ s
          = ∫ _ in S, δ ^ s := by rw [setIntegral_const, smul_eq_mul, Measure.real]
        _ ≤ ∫ x in S, ∫ y, reflectFun v.pdf y * ((H.pdf (x - y)) ^ (α - 1)) ^ s := by
            refine setIntegral_mono_ae_restrict (integrableOn_const hS_fin.ne) hdom_int.integrableOn ?_
            filter_upwards [ae_restrict_mem hS_meas, ae_restrict_of_ae hpt_jensen] with x hx hj
            exact (Real.rpow_le_rpow hδ_pos.le (hWv_gt x hx) hs_pos.le).trans hj
        _ ≤ ∫ x, ∫ y, reflectFun v.pdf y * ((H.pdf (x - y)) ^ (α - 1)) ^ s :=
            setIntegral_le_integral hdom_int (Eventually.of_forall fun x =>
              integral_nonneg fun y => mul_nonneg (v.nonneg _) (Real.rpow_nonneg (Real.rpow_nonneg (H.nonneg _) _) s))
        _ = ∫ x, ((H.pdf x) ^ (α - 1)) ^ s := hdom_val
        _ ≤ D ^ (s * (α - 1)) := hH_s_bound.2
    rw [Real.div_rpow (Real.rpow_nonneg hD_pos.le (α - 1)) hδ_pos.le, ← Real.rpow_mul hD_pos.le, mul_comm (α - 1) s]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hδ_pos s)).mpr hmarkov
  have hRf_set' : { x : Fin d → ℝ | 0 < f.pdf x } = { x | euclidNorm x < Rf } := by
    rw [← hRf_set]; ext x; simp [hf_eq x]
  have hRg_set' : { x : Fin d → ℝ | 0 < g.pdf x } = { x | euclidNorm x < Rg } := by
    rw [← hRg_set]; ext x; simp [hg_eq x]
  refine ⟨hδ_pos, hδ_lt_half, hD_gt1,
    hheight f g U A B hg hU_le hV_le hA_ge_δ hB_pos hEL_f,
    hheight g f V B A hf hV_le hU_le hB_ge_δ hA_pos hEL_g,
    hvol_bound f g U A B Rf hf_cont hRf_pos hRf_set' hU_pos hA_pos hB_ge_δ hEL_f,
    hvol_bound g f V B A Rg hg_cont hRg_pos hRg_set' hV_pos hB_pos hA_ge_δ hEL_g, ?_⟩
  · intro T L hT_pos hL_pos hT_gt hL_gt
    have hf_L : ∀ x, f.pdf x ≤ L := fun x => (hheight f g U A B hg hU_le hV_le hA_ge_δ hB_pos hEL_f x).trans hL_gt.le
    have hg_L : ∀ x, g.pdf x ≤ L := fun x => (hheight g f V B A hf hV_le hU_le hB_ge_δ hA_pos hEL_g x).trans hL_gt.le
    have hf_supp_T : ∀ x, T ≤ euclidNorm x → f.pdf x = 0 := by
      intro x hx
      have hRf_lt_T : Rf < T := by
        have hvol_f := hvol_bound f g U A B Rf hf_cont hRf_pos hRf_set' hU_pos hA_pos hB_ge_δ hEL_f
        rw [hRf_set'] at hvol_f
        have hopen_vol : (volume { y : Fin d → ℝ | euclidNorm y < Rf }).toReal = Rf ^ d * ballVol d := by
          have heq : euclidBall d Rf \ { y | euclidNorm y = Rf } = { y | euclidNorm y < Rf } := by
            ext y; simp only [mem_diff, mem_setOf_eq]
            constructor
            · rintro ⟨h1, h2⟩
              have hle : euclidNorm y ≤ Rf := by rw [← Real.sqrt_sq hRf_pos.le]; exact Real.sqrt_le_sqrt h1
              exact lt_of_le_of_ne hle h2
            · intro hlt
              exact ⟨by change euclidNormSq y ≤ Rf ^ 2; rw [← euclidNorm_sq]; exact pow_le_pow_left₀ (euclidNorm_nonneg y) hlt.le 2, hlt.ne⟩
          rw [← heq, measure_diff_null (volume_sphere_zero hd Rf), euclidBall_volume_scale d hRf_pos]
        rw [hopen_vol] at hvol_f
        have hpow_lt : Rf ^ d < T ^ d := by nlinarith [ballVol_pos d]
        by_contra hge; push Not at hge
        linarith [pow_le_pow_left₀ hT_pos.le hge d]
      by_contra hne
      have hpos : 0 < f.pdf x := lt_of_le_of_ne (f.nonneg x) (Ne.symm hne)
      have hmem : x ∈ { y : Fin d → ℝ | 0 < f_rep.pdf y } := by rw [mem_setOf_eq, hf_eq x]; exact hpos
      rw [hRf_set, mem_setOf_eq] at hmem
      linarith
    have hg_supp_T : ∀ x, T ≤ euclidNorm x → g.pdf x = 0 := by
      intro x hx
      have hRg_lt_T : Rg < T := by
        have hvol_g := hvol_bound g f V B A Rg hg_cont hRg_pos hRg_set' hV_pos hB_pos hA_ge_δ hEL_g
        rw [hRg_set'] at hvol_g
        have hopen_vol : (volume { y : Fin d → ℝ | euclidNorm y < Rg }).toReal = Rg ^ d * ballVol d := by
          have heq : euclidBall d Rg \ { y | euclidNorm y = Rg } = { y | euclidNorm y < Rg } := by
            ext y; simp only [mem_diff, mem_setOf_eq]
            constructor
            · rintro ⟨h1, h2⟩
              have hle : euclidNorm y ≤ Rg := by rw [← Real.sqrt_sq hRg_pos.le]; exact Real.sqrt_le_sqrt h1
              exact lt_of_le_of_ne hle h2
            · intro hlt
              exact ⟨by change euclidNormSq y ≤ Rg ^ 2; rw [← euclidNorm_sq]; exact pow_le_pow_left₀ (euclidNorm_nonneg y) hlt.le 2, hlt.ne⟩
          rw [← heq, measure_diff_null (volume_sphere_zero hd Rg), euclidBall_volume_scale d hRg_pos]
        rw [hopen_vol] at hvol_g
        have hpow_lt : Rg ^ d < T ^ d := by nlinarith [ballVol_pos d]
        by_contra hge; push Not at hge
        linarith [pow_le_pow_left₀ hT_pos.le hge d]
      by_contra hne
      have hpos : 0 < g.pdf x := lt_of_le_of_ne (g.nonneg x) (Ne.symm hne)
      have hmem : x ∈ { y : Fin d → ℝ | 0 < g_rep.pdf y } := by rw [mem_setOf_eq, hg_eq x]; exact hpos
      rw [hRg_set, mem_setOf_eq] at hmem
      linarith
    exact ⟨hf_L, hg_L, hf_supp_T, hg_supp_T⟩

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp
