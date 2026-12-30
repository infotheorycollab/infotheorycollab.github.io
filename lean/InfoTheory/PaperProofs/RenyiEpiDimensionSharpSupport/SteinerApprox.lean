import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.SteinerSymm
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.HighDimSharpness

/-!
# Approximation of Arbitrary `P_α(ℝ^d)` Densities by Radial Nonincreasing Densities

Proves `exists_radial_le_repiRatio_approx`: for any `d ≥ 1`, `α > 1`, `β > 0`, any
`f, g ∈ P_α(ℝ^d)` (`HasFiniteRenyiEntropy α`), and any `ε > 0`, there exist radially symmetric
nonincreasing densities `f_rad, g_rad ∈ P_α(ℝ^d)` such that
`repiRatio α β f_rad g_rad ≤ repiRatio α β f g + ε`.

This combines:
1. `young_L1_Lalpha_ennreal`: `L¹ * L^α → L^α` Young convolution inequality in `ℝ≥0∞` via Hölder + Tonelli.
2. `exists_goodLip_approx_density`: truncation + `C_c` density + tent-kernel mollification to approximate
   any `u ∈ P_α(ℝ^d)` arbitrarily closely in `L¹ ∩ L^α` by an `IsGoodLip` density.
3. `exists_radial_from_goodLip` (from `SteinerSymm.lean`) to symmetrize the Lipschitz approximants
   without increasing `repiRatio α β`.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

/-! ## Section 1: `L¹ * L^α → L^α` Young Inequality in `ℝ≥0∞` -/

/-- `L¹ * L^α → L^α` Young convolution inequality in `ℝ≥0∞` for `α > 1`:
`∫⁻ z, (∫⁻ y, a y * b (z - y)) ^ α ≤ (∫⁻ y, a y) ^ α * ∫⁻ x, b x ^ α`. -/
lemma young_L1_Lalpha_ennreal {d : ℕ} {α : ℝ} (hα : 1 < α)
    {a b : (Fin d → ℝ) → ℝ≥0∞} (ha : AEMeasurable a volume) (hb : AEMeasurable b volume) :
    (∫⁻ z : Fin d → ℝ, (∫⁻ y : Fin d → ℝ, a y * b (z - y)) ^ α) ≤
      (∫⁻ y : Fin d → ℝ, a y) ^ α * (∫⁻ x : Fin d → ℝ, b x ^ α) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  set q := α / (α - 1)
  have hq0 : 0 < q := by positivity
  have hpq : q.HolderConjugate α := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [q]; rw [one_lt_div hα1]; linarith
    · dsimp only [q]; field_simp [hα0.ne', hα1.ne']; ring
  -- Pointwise for each `z`: apply ENNReal Hölder to `(a y)^(1/q) * ((a y)^(1/α) * b (z - y))`!
  have hpt : ∀ z : Fin d → ℝ,
      (∫⁻ y : Fin d → ℝ, a y * b (z - y)) ^ α ≤
        (∫⁻ y : Fin d → ℝ, a y) ^ (α - 1) * ∫⁻ y : Fin d → ℝ, a y * b (z - y) ^ α := by
    intro z
    have hsplit : ∀ y : Fin d → ℝ,
        a y * b (z - y) = (a y) ^ (1 / q) * ((a y) ^ (1 / α) * b (z - y)) := fun y => by
      have h1 : 1 / q + 1 / α = 1 := by
        have := hpq.inv_add_inv_eq_one; simp only [one_div]; linarith
      have h2 : (a y) ^ (1 / q) * (a y) ^ (1 / α) = a y := by
        rw [← ENNReal.rpow_add_of_nonneg (x := a y) (1 / q) (1 / α) (by positivity) (by positivity), h1, ENNReal.rpow_one]
      rw [← mul_assoc, h2]
    simp_rw [hsplit]
    have hbm_z : AEMeasurable (fun y : Fin d → ℝ => b (z - y)) volume := by
      have hmp : MeasurePreserving (fun y : Fin d → ℝ => z - y) volume volume :=
        Measure.measurePreserving_sub_left volume z
      exact hb.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
      (ha.pow_const (1 / q)) ((ha.pow_const (1 / α)).mul hbm_z)
    simp only [Pi.mul_apply] at hhol
    have h1 : (∫⁻ y : Fin d → ℝ, ((a y) ^ (1 / q)) ^ q) = ∫⁻ y : Fin d → ℝ, a y := by
      refine lintegral_congr fun y => ?_
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    have h2 : (∫⁻ y : Fin d → ℝ, ((a y) ^ (1 / α) * b (z - y)) ^ α) =
        ∫⁻ y : Fin d → ℝ, a y * b (z - y) ^ α := by
      refine lintegral_congr fun y => ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hα0.ne', ENNReal.rpow_one]
    rw [h1, h2] at hhol
    have hpow := ENNReal.rpow_le_rpow hhol hα0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hα0.ne', ENNReal.rpow_one] at hpow
    have hexp : 1 / q * α = α - 1 := by dsimp only [q]; field_simp [hα0.ne', hα1.ne']
    rw [hexp] at hpow
    exact hpow
  -- Handle `∫⁻ a = ⊤` trivially:
  by_cases ha_top : (∫⁻ y : Fin d → ℝ, a y) = ⊤
  · rw [ha_top, ENNReal.top_rpow_of_pos hα0]
    by_cases hb0 : (∫⁻ x : Fin d → ℝ, b x ^ α) = 0
    · have hbae : (fun x => b x ^ α) =ᵐ[volume] 0 := (lintegral_eq_zero_iff' (hb.pow_const α)).mp hb0
      have hb0_ae : b =ᵐ[volume] 0 := hbae.mono fun x hx => by
        dsimp only [Pi.zero_apply] at hx ⊢
        by_contra hne
        exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hne) hα0.le).ne' hx
      have hLHS0 : (∫⁻ z : Fin d → ℝ, (∫⁻ y : Fin d → ℝ, a y * b (z - y)) ^ α) = 0 := by
        have hnull_b : volume { x : Fin d → ℝ | b x ≠ 0 } = 0 := ae_iff.mp hb0_ae
        have hzero : ∀ z : Fin d → ℝ, (∫⁻ y : Fin d → ℝ, a y * b (z - y)) ^ α = 0 := fun z => by
          have hsub_null : volume { y : Fin d → ℝ | b (z - y) ≠ 0 } = 0 := by
            have hpre : { y : Fin d → ℝ | b (z - y) ≠ 0 } = (fun y => z - y) ⁻¹' { x : Fin d → ℝ | b x ≠ 0 } := rfl
            rw [hpre]
            exact (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.preimage_null hnull_b
          have hsub_ae : ∀ᵐ y ∂volume, b (z - y) = 0 := by
            rw [ae_iff]; exact hsub_null
          have hmul0 : (fun y : Fin d → ℝ => a y * b (z - y)) =ᵐ[volume] fun _ => 0 :=
            hsub_ae.mono fun y hy => by simp [hy]
          rw [lintegral_congr_ae hmul0, lintegral_zero, ENNReal.zero_rpow_of_pos hα0]
        exact (lintegral_congr hzero).trans lintegral_zero
      rw [hLHS0]; exact bot_le
    · rw [ENNReal.top_mul hb0]; exact le_top
  -- Now `∫⁻ a < ⊤`, so `(∫⁻ a)^(α - 1) ≠ ⊤`!
  have hpow_ne_top : (∫⁻ y : Fin d → ℝ, a y) ^ (α - 1) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg hα1.le ha_top).ne
  -- Replace `a, b` by measurable representatives `a', b'` to use `lintegral_lintegral_swap` cleanly!
  let a' := ha.mk a
  let b' := hb.mk b
  have ha'm : Measurable a' := ha.measurable_mk
  have hb'm : Measurable b' := hb.measurable_mk
  have ha'eq : a =ᵐ[volume] a' := ha.ae_eq_mk
  have hb'eq : b =ᵐ[volume] b' := hb.ae_eq_mk
  have hint_eq : ∀ z : Fin d → ℝ, (∫⁻ y : Fin d → ℝ, a y * b (z - y) ^ α) =
      ∫⁻ y : Fin d → ℝ, a' y * b' (z - y) ^ α := fun z => by
    have hb_z : (fun y : Fin d → ℝ => b (z - y)) =ᵐ[volume] fun y => b' (z - y) :=
      MeasureTheory.QuasiMeasurePreserving.ae_eq_comp
        (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving hb'eq
    exact lintegral_congr_ae ((ha'eq.and hb_z).mono fun y ⟨h1, h2⟩ => by dsimp only at h2 ⊢; rw [h1, h2])
  calc (∫⁻ z : Fin d → ℝ, (∫⁻ y : Fin d → ℝ, a y * b (z - y)) ^ α)
      ≤ ∫⁻ z : Fin d → ℝ, (∫⁻ y : Fin d → ℝ, a y) ^ (α - 1) * ∫⁻ y : Fin d → ℝ, a y * b (z - y) ^ α :=
        lintegral_mono hpt
    _ = (∫⁻ y : Fin d → ℝ, a y) ^ (α - 1) * ∫⁻ z : Fin d → ℝ, ∫⁻ y : Fin d → ℝ, a y * b (z - y) ^ α :=
        lintegral_const_mul' _ _ hpow_ne_top
    _ = (∫⁻ y : Fin d → ℝ, a y) ^ (α - 1) * ∫⁻ z : Fin d → ℝ, ∫⁻ y : Fin d → ℝ, a' y * b' (z - y) ^ α := by
        congr 1; exact lintegral_congr hint_eq
    _ = (∫⁻ y : Fin d → ℝ, a y) ^ (α - 1) * ∫⁻ y : Fin d → ℝ, ∫⁻ z : Fin d → ℝ, a' y * b' (z - y) ^ α := by
        congr 1
        exact MeasureTheory.lintegral_lintegral_swap
          ((ha'm.comp measurable_snd).mul ((hb'm.comp (measurable_fst.sub measurable_snd)).pow_const α)).aemeasurable
    _ = (∫⁻ y : Fin d → ℝ, a y) ^ (α - 1) * ∫⁻ y : Fin d → ℝ, a' y * ∫⁻ x : Fin d → ℝ, b' x ^ α := by
        congr 1; refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul (a' y) (show Measurable fun z : Fin d → ℝ => b' (z - y) ^ α from
          (hb'm.comp (measurable_id.sub measurable_const)).pow_const α)]
        congr 1
        exact lintegral_sub_right_eq_self (fun x => b' x ^ α) y
    _ = (∫⁻ y : Fin d → ℝ, a y) ^ (α - 1) * ((∫⁻ y : Fin d → ℝ, a' y) * ∫⁻ x : Fin d → ℝ, b' x ^ α) := by
        congr 1; exact lintegral_mul_const _ ha'm
    _ = (∫⁻ y : Fin d → ℝ, a y) ^ α * ∫⁻ x : Fin d → ℝ, b x ^ α := by
        have ha_eq : (∫⁻ y : Fin d → ℝ, a' y) = ∫⁻ y : Fin d → ℝ, a y := (lintegral_congr_ae ha'eq).symm
        have hb_eq : (∫⁻ x : Fin d → ℝ, b' x ^ α) = ∫⁻ x : Fin d → ℝ, b x ^ α :=
          (lintegral_congr_ae (hb'eq.mono fun x hx => by rw [hx])).symm
        rw [ha_eq, hb_eq, ← mul_assoc]
        congr 1
        have h1 : (∫⁻ y : Fin d → ℝ, a y) ^ (α - 1) * (∫⁻ y : Fin d → ℝ, a y) ^ (1 : ℝ) =
            (∫⁻ y : Fin d → ℝ, a y) ^ ((α - 1) + 1) :=
          (ENNReal.rpow_add_of_nonneg (x := ∫⁻ y : Fin d → ℝ, a y) (α - 1) 1 hα1.le zero_le_one).symm
        rw [ENNReal.rpow_one] at h1
        rw [h1]; congr 1; ring

/-! ## Section 2: Approximating Any `u ∈ P_α(ℝ^d)` by an `IsGoodLip` Density -/

/-- Tent kernel `φ_δ(x) = c_δ * max 0 (δ - euclidNorm x)` normalized to integral `1` on `ℝ^d`. -/
private lemma exists_tent_kernel {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ (φ : (Fin d → ℝ) → ℝ) (L_φ : ℝ),
      0 < L_φ ∧
      Continuous φ ∧
      (∀ x, 0 ≤ φ x) ∧
      (∀ x, δ < euclidNorm x → φ x = 0) ∧
      (∀ x y, |φ x - φ y| ≤ L_φ * euclidNorm (x - y)) ∧
      Integrable φ volume ∧
      (∫ x : Fin d → ℝ, φ x) = 1 := by
  let raw : (Fin d → ℝ) → ℝ := fun x => max 0 (δ - euclidNorm x)
  have hnorm_cont : Continuous (euclidNorm : (Fin d → ℝ) → ℝ) := by unfold euclidNorm euclidNormSq; fun_prop
  have hraw_cont : Continuous raw := continuous_const.max (continuous_const.sub hnorm_cont)
  have hraw_nn : ∀ x, 0 ≤ raw x := fun x => le_max_left _ _
  have hraw_le : ∀ x, raw x ≤ δ := fun x => max_le hδ.le (by linarith [euclidNorm_nonneg x])
  have hraw_supp : ∀ x, δ < euclidNorm x → raw x = 0 := fun x hx => max_eq_left (by linarith)
  have hraw_lip : ∀ x y, |raw x - raw y| ≤ 1 * euclidNorm (x - y) := fun x y => by
    rw [one_mul]
    have h1 : |euclidNorm x - euclidNorm y| ≤ euclidNorm (x - y) := by
      have htri1 := euclidNorm_add_le (x - y) y
      rw [sub_add_cancel] at htri1
      have htri2 := euclidNorm_add_le (y - x) x
      rw [sub_add_cancel] at htri2
      have hneg : euclidNorm (y - x) = euclidNorm (x - y) := by
        unfold euclidNorm euclidNormSq
        congr 1; refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
      rw [hneg] at htri2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |max 0 (δ - euclidNorm x) - max 0 (δ - euclidNorm y)| ≤ |(δ - euclidNorm x) - (δ - euclidNorm y)| := by
      rw [max_comm 0 (δ - euclidNorm x), max_comm 0 (δ - euclidNorm y)]
      exact abs_max_sub_max_le_abs (δ - euclidNorm x) (δ - euclidNorm y) 0
    have h3 : |(δ - euclidNorm x) - (δ - euclidNorm y)| = |euclidNorm x - euclidNorm y| := by
      rw [show (δ - euclidNorm x) - (δ - euclidNorm y) = -(euclidNorm x - euclidNorm y) by ring, abs_neg]
    linarith
  have hraw_int : Integrable raw volume :=
    integrable_of_bddSupp hδ.le hδ.le ⟨hraw_cont.measurable, hraw_nn, hraw_le, hraw_supp⟩
  have hI_pos : 0 < ∫ x : Fin d → ℝ, raw x := by
    by_contra hle; push Not at hle
    have h0 : (∫ x : Fin d → ℝ, raw x) = 0 := le_antisymm hle (integral_nonneg hraw_nn)
    have hae := (integral_eq_zero_iff_of_nonneg hraw_nn hraw_int).mp h0
    have hnull : volume { x : Fin d → ℝ | raw x ≠ 0 } = 0 := ae_iff.mp hae
    let box : Set (Fin d → ℝ) := Set.univ.pi fun _ => Ioo (-(δ / (2 * (d + 1)))) (δ / (2 * (d + 1)))
    have hbox_open : IsOpen box := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    have hbox_ne : box.Nonempty := ⟨0, fun _ _ => ⟨by
      have : (0 : ℝ) < δ / (2 * (d + 1)) := by positivity
      simp only [Pi.zero_apply]; linarith, by simp only [Pi.zero_apply]; positivity⟩⟩
    have hbox_sub : box ⊆ { x : Fin d → ℝ | raw x ≠ 0 } := fun x hx => by
      have hsq : euclidNormSq x < (δ / 2) ^ 2 := by
        unfold euclidNormSq
        have h1 : (∑ i : Fin d, (x i) ^ 2) ≤ ∑ _i : Fin d, (δ / (2 * (d + 1))) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi := hx i (Set.mem_univ i)
          have habs : |x i| < δ / (2 * (d + 1)) := abs_lt.mpr hi
          rw [← sq_abs]; exact (pow_lt_pow_left₀ habs (abs_nonneg _) (by norm_num)).le
        have h2 : (∑ _i : Fin d, (δ / (2 * (d + 1))) ^ 2) = (d : ℝ) * (δ / (2 * (d + 1))) ^ 2 := by simp
        have h3 : (d : ℝ) * (δ / (2 * (d + 1))) ^ 2 < ((d : ℝ) + 1) ^ 2 * (δ / (2 * (d + 1))) ^ 2 := by
          have hd_lt : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by nlinarith
          exact mul_lt_mul_of_pos_right hd_lt (by positivity)
        have h4 : ((d : ℝ) + 1) ^ 2 * (δ / (2 * (d + 1))) ^ 2 = (δ / 2) ^ 2 := by
          field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]
        linarith
      have hnorm : euclidNorm x < δ / 2 := by
        unfold euclidNorm
        calc Real.sqrt (euclidNormSq x) < Real.sqrt ((δ / 2) ^ 2) := Real.sqrt_lt_sqrt (euclidNormSq_nonneg _) hsq
          _ = δ / 2 := Real.sqrt_sq (by positivity)
      have hpos : 0 < raw x := lt_of_lt_of_le (by linarith) (le_max_right 0 (δ - euclidNorm x))
      exact hpos.ne'
    exact (hbox_open.measure_pos volume hbox_ne).ne' (measure_mono_null hbox_sub hnull)
  set I := ∫ x : Fin d → ℝ, raw x
  let φ : (Fin d → ℝ) → ℝ := fun x => I⁻¹ * raw x
  refine ⟨φ, I⁻¹, inv_pos.mpr hI_pos, continuous_const.mul hraw_cont,
    fun x => mul_nonneg (inv_nonneg.mpr hI_pos.le) (hraw_nn x),
    fun x hx => by dsimp only [φ]; rw [hraw_supp x hx, mul_zero],
    fun x y => by
      dsimp only [φ]
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hI_pos)]
      have := hraw_lip x y; rw [one_mul] at this
      exact mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hI_pos.le),
    hraw_int.const_mul I⁻¹,
    by dsimp only [φ]; rw [integral_const_mul, inv_mul_cancel₀ hI_pos.ne']⟩

set_option maxHeartbeats 800000 in
/-- Any density `u ∈ P_α(ℝ^d)` (`α > 1`) can be approximated arbitrarily closely in `L¹ ∩ L^α`
by a bounded compactly supported Euclidean-Lipschitz density `u_lip`! -/
lemma exists_goodLip_approx_density {d : ℕ} {α : ℝ} (hα : 1 < α)
    (u : Density d) (hu : HasFiniteRenyiEntropy α u) {η : ℝ} (hη : 0 < η) :
    ∃ (L M R : ℝ) (u_lip : Density d),
      0 ≤ L ∧ 0 < M ∧ 0 < R ∧
      IsGoodLip L M R u_lip.pdf ∧
      HasFiniteRenyiEntropy α u_lip ∧
      (∫ x : Fin d → ℝ, |u_lip.pdf x - u.pdf x|) < η ∧
      (∫ x : Fin d → ℝ, |u_lip.pdf x - u.pdf x| ^ α) < η := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  -- Measurable nonnegative representative `u0 =ᵐ u.pdf`:
  let u0 : (Fin d → ℝ) → ℝ := fun x => max 0 (u.integrable.aestronglyMeasurable.mk u.pdf x)
  have hu0_m : Measurable u0 := measurable_const.max u.integrable.aestronglyMeasurable.measurable_mk
  have hu0_nn : ∀ x, 0 ≤ u0 x := fun x => le_max_left _ _
  have hu0_ae : u0 =ᵐ[volume] u.pdf :=
    u.integrable.aestronglyMeasurable.ae_eq_mk.symm.mono fun x hx => by
      dsimp only [u0]; rw [hx, max_eq_right (u.nonneg x)]
  have hu0_int1 : Integrable u0 volume := u.integrable.congr hu0_ae.symm
  have hu0_intα : Integrable (fun x => (u0 x) ^ α) volume :=
    hu.congr (hu0_ae.symm.mono fun x hx => by dsimp only; rw [hx])
  have hu0_one : (∫ x : Fin d → ℝ, u0 x) = 1 := (integral_congr_ae hu0_ae).trans u.integral_one
  set Ku := ∫ x : Fin d → ℝ, (u0 x) ^ α
  have hKu_nn : 0 ≤ Ku := integral_nonneg fun x => Real.rpow_nonneg (hu0_nn x) α
  -- Helper: `(a + b)^α ≤ 2^α * (a^α + b^α)` for `a, b ≥ 0, α > 0`:
  have hrpow_add : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (a + b) ^ α ≤ 2 ^ α * (a ^ α + b ^ α) := fun {a b} ha hb => by
    have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
    calc (a + b) ^ α ≤ (2 * max a b) ^ α := Real.rpow_le_rpow (add_nonneg ha hb) h1 hα0.le
      _ = 2 ^ α * (max a b) ^ α := Real.mul_rpow (by norm_num) (le_max_of_le_left ha)
      _ ≤ 2 ^ α * (a ^ α + b ^ α) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) α)
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha α]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb α]
  -- Pick a small per-stage tolerance `ε > 0` so that after 3 stages + renormalization we stay `< η`!
  set Cα : ℝ := 2 ^ (4 * α + 4) * (1 + Ku + 1)
  have hCα_pos : 0 < Cα := by positivity
  set ε := min (min (η / (16 * Cα)) (1 / 16)) (min ((η / (16 * Cα)) ^ (1 / α)) 1)
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    refine lt_min (lt_min (by positivity) (by norm_num)) (lt_min (Real.rpow_pos_of_pos (by positivity) _) zero_lt_one)
  have hε_le1 : ε ≤ 1 / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_le_η : 16 * Cα * ε ≤ η := by
    have h1 : ε ≤ η / (16 * Cα) := (min_le_left _ _).trans (min_le_left _ _)
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 16 * Cα)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  have hεα_le_η : 16 * Cα * ε ^ α ≤ η := by
    have h1 : ε ≤ (η / (16 * Cα)) ^ (1 / α) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : ε ^ α ≤ η / (16 * Cα) := by
      have := Real.rpow_le_rpow hε_pos.le h1 hα0.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one] at this
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 16 * Cα)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  -- Step 1: Truncation `u_N(x) = if euclidNorm x ≤ N then min (u0 x) N else 0`.
  let trunc : ℕ → (Fin d → ℝ) → ℝ := fun N x =>
    if euclidNorm x ≤ (N : ℝ) then min (u0 x) (N : ℝ) else 0
  have hnorm_m : Measurable (euclidNorm : (Fin d → ℝ) → ℝ) := by unfold euclidNorm euclidNormSq; fun_prop
  have htrunc_m : ∀ N, Measurable (trunc N) := fun N =>
    Measurable.ite (measurableSet_le hnorm_m measurable_const) (hu0_m.min measurable_const) measurable_const
  have htrunc_nn : ∀ N x, 0 ≤ trunc N x := fun N x => by
    dsimp only [trunc]; split_ifs
    · exact le_min (hu0_nn x) (Nat.cast_nonneg N)
    · exact le_rfl
  have htrunc_le_u : ∀ N x, trunc N x ≤ u0 x := fun N x => by
    dsimp only [trunc]; split_ifs
    · exact min_le_left _ _
    · exact hu0_nn x
  have htrunc_tend : ∀ x, Tendsto (fun N : ℕ => trunc N x) atTop (𝓝 (u0 x)) := fun x => by
    obtain ⟨N0, hN0⟩ := exists_nat_gt (max (euclidNorm x) (u0 x))
    refine tendsto_atTop_of_eventually_const (i₀ := N0) fun N hN => ?_
    have hN_gt : max (euclidNorm x) (u0 x) < (N : ℝ) := lt_of_lt_of_le hN0 (Nat.cast_le.mpr hN)
    dsimp only [trunc]
    rw [if_pos (le_trans (le_max_left _ _) hN_gt.le), min_eq_left (le_trans (le_max_right _ _) hN_gt.le)]
  have htrunc_L1 : Tendsto (fun N : ℕ => ∫ x : Fin d → ℝ, |trunc N x - u0 x|) atTop (𝓝 0) := by
    have h0 : (∫ _x : Fin d → ℝ, (0 : ℝ)) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence u0
      (fun N => (continuous_abs.measurable.comp ((htrunc_m N).sub hu0_m)).aestronglyMeasurable) hu0_int1
      (fun N => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => by
        have h := ((htrunc_tend x).sub (tendsto_const_nhds (x := u0 x))).abs
        simpa [sub_self] using h)
    rw [Real.norm_eq_abs, abs_abs, abs_of_nonpos (sub_nonpos.mpr (htrunc_le_u N x))]
    linarith [htrunc_nn N x]
  have htrunc_Lα : Tendsto (fun N : ℕ => ∫ x : Fin d → ℝ, |trunc N x - u0 x| ^ α) atTop (𝓝 0) := by
    have h0 : (∫ _x : Fin d → ℝ, (0 : ℝ)) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun x => (u0 x) ^ α)
      (fun N => ((continuous_abs.measurable.comp ((htrunc_m N).sub hu0_m)).pow_const α).aestronglyMeasurable) hu0_intα
      (fun N => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => by
        have h1 : Tendsto (fun N : ℕ => |trunc N x - u0 x|) atTop (𝓝 0) := by
          have h := ((htrunc_tend x).sub (tendsto_const_nhds (x := u0 x))).abs
          simpa [sub_self] using h
        have h2 := h1.rpow_const (p := α) (Or.inr hα0.le)
        simpa [Real.zero_rpow hα0.ne'] using h2)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hα0.le
    rw [abs_of_nonpos (sub_nonpos.mpr (htrunc_le_u N x))]; linarith [htrunc_nn N x]
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp htrunc_L1) ε hε_pos
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp htrunc_Lα) (ε ^ α) (Real.rpow_pos_of_pos hε_pos α)
  set N := max (max N1 N2) 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have h1_L1 : (∫ x : Fin d → ℝ, |trunc N x - u0 x|) < ε := by
    have := hN1 N (le_trans (le_max_left _ _) (le_max_left _ _))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at this
  have h1_Lα : (∫ x : Fin d → ℝ, |trunc N x - u0 x| ^ α) < ε ^ α := by
    have := hN2 N (le_trans (le_max_right _ _) (le_max_left _ _))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) α)] at this
  -- Step 2: Approximate `trunc N` in `L^α` by `v ∈ C_c`, then clamp to `[0, N]` and multiply by cutoff `χ_N`!
  set R0 : ℝ := (N : ℝ)
  have hR0_pos : 0 < R0 := hN_pos
  have htrunc_bdd : IsBddSupp R0 R0 (trunc N) := {
    meas := htrunc_m N
    nonneg := htrunc_nn N
    le_bound := fun x => by
      dsimp only [trunc, R0]; split_ifs
      · exact min_le_right _ _
      · exact hR0_pos.le
    supp := fun x hx => by dsimp only [trunc, R0]; rw [if_neg (not_le.mpr hx)] }
  have htrunc_memLp : MemLp (trunc N) (ENNReal.ofReal α) volume := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top
      (htrunc_m N).aestronglyMeasurable]
    rw [ENNReal.toReal_ofReal hα0.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hint : Integrable (fun x => (trunc N x) ^ α) volume :=
      integrable_of_bddSupp (Real.rpow_nonneg hR0_pos.le α) hR0_pos.le {
        meas := (htrunc_m N).pow_const α
        nonneg := fun x => Real.rpow_nonneg (htrunc_nn N x) α
        le_bound := fun x => Real.rpow_le_rpow (htrunc_nn N x) (htrunc_bdd.le_bound x) hα0.le
        supp := fun x hx => by rw [htrunc_bdd.supp x hx, Real.zero_rpow hα0.ne'] }
    have heq : (∫⁻ x, ‖trunc N x‖ₑ ^ α) = ∫⁻ x, ENNReal.ofReal ((trunc N x) ^ α) := by
      refine lintegral_congr fun x => ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (htrunc_nn N x), ENNReal.ofReal_rpow_of_nonneg (htrunc_nn N x) hα0.le]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => Real.rpow_nonneg (htrunc_nn N x) α)]
    exact ENNReal.ofReal_ne_top
  -- Volume of `cube1 = [- (R0 + 1), R0 + 1]^d` for Hölder `L^1 ≤ vol^(1 - 1/α) L^α`:
  let cube1 : Set (Fin d → ℝ) := Set.univ.pi fun _ => Icc (-(R0 + 1)) (R0 + 1)
  have hcube1_m : MeasurableSet cube1 := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcube1_fin : volume cube1 < ⊤ := by
    rw [volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  set V1 := max (volume cube1).toReal 1
  have hV1_pos : 0 < V1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set ε_cc := ε / V1
  have hεcc_pos : 0 < ε_cc := by positivity
  obtain ⟨v, _hv_cs, hv_dist, hv_cont, _hv_mem⟩ :=
    htrunc_memLp.exists_hasCompactSupport_integral_rpow_sub_le hα0 (Real.rpow_pos_of_pos hεcc_pos α)
  -- Clamp `v` to `[0, R0]` and multiply by continuous cutoff `χ(x) = max 0 (min 1 (R0 + 1 - euclidNorm x))`!
  let χ : (Fin d → ℝ) → ℝ := fun x => max 0 (min 1 (R0 + 1 - euclidNorm x))
  let w : (Fin d → ℝ) → ℝ := fun x => max 0 (min R0 (v x)) * χ x
  have hnorm_cont : Continuous (euclidNorm : (Fin d → ℝ) → ℝ) := by unfold euclidNorm euclidNormSq; fun_prop
  have hχ_cont : Continuous χ :=
    continuous_const.max (continuous_const.min (continuous_const.sub hnorm_cont))
  have hχ_nn : ∀ x, 0 ≤ χ x := fun x => le_max_left _ _
  have hχ_le1 : ∀ x, χ x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  have hw_cont : Continuous w := (continuous_const.max (continuous_const.min hv_cont)).mul hχ_cont
  have hw_bdd : IsBddSupp R0 (R0 + 1) w := {
    meas := hw_cont.measurable
    nonneg := fun x => mul_nonneg (le_max_left _ _) (hχ_nn x)
    le_bound := fun x => by
      have h1 : max 0 (min R0 (v x)) ≤ R0 := max_le hR0_pos.le (min_le_left _ _)
      calc max 0 (min R0 (v x)) * χ x ≤ R0 * 1 := mul_le_mul h1 (hχ_le1 x) (hχ_nn x) hR0_pos.le
        _ = R0 := mul_one _
    supp := fun x hx => by
      dsimp only [w, χ]
      have hmin : min 1 (R0 + 1 - euclidNorm x) ≤ 0 := (min_le_right _ _).trans (by linarith)
      rw [max_eq_left hmin, mul_zero] }
  -- Pointwise: `|w x - trunc N x| ≤ |trunc N x - v x|`!
  have hw_closer : ∀ x, |w x - trunc N x| ≤ |trunc N x - v x| := fun x => by
    by_cases hx : euclidNorm x ≤ R0
    · have hχ1 : χ x = 1 := by
        dsimp only [χ]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      have hw_eq : w x = max 0 (min R0 (v x)) := by dsimp only [w]; rw [hχ1, mul_one]
      rw [hw_eq]
      have ht0 : 0 ≤ trunc N x := htrunc_nn N x
      have htR : trunc N x ≤ R0 := htrunc_bdd.le_bound x
      by_cases hv0 : v x ≤ 0
      · have hmin : min R0 (v x) ≤ 0 := (min_le_right _ _).trans hv0
        rw [max_eq_left hmin, zero_sub, abs_neg, abs_of_nonneg ht0, abs_of_nonneg (by linarith)]; linarith
      · push Not at hv0
        by_cases hvR : R0 ≤ v x
        · rw [min_eq_left hvR, max_eq_right hR0_pos.le, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
        · push Not at hvR
          rw [min_eq_right hvR.le, max_eq_right hv0.le, abs_sub_comm]
    · push Not at hx
      have ht0 : trunc N x = 0 := htrunc_bdd.supp x hx
      rw [ht0, sub_zero, zero_sub, abs_neg, abs_of_nonneg (hw_bdd.nonneg x)]
      have h1 : max 0 (min R0 (v x)) ≤ |v x| := by
        refine max_le (abs_nonneg _) ((min_le_right _ _).trans (le_abs_self _))
      calc max 0 (min R0 (v x)) * χ x ≤ |v x| * 1 := mul_le_mul h1 (hχ_le1 x) (hχ_nn x) (abs_nonneg _)
        _ = |v x| := mul_one _
  have hw_Lα : (∫ x : Fin d → ℝ, |w x - trunc N x| ^ α) ≤ ε_cc ^ α := by
    have hint_diff : Integrable (fun x : Fin d → ℝ => |w x - trunc N x| ^ α) volume :=
      integrable_of_bddSupp (Real.rpow_nonneg (by linarith : 0 ≤ R0 + R0) α) (by linarith : 0 ≤ R0 + 1) {
        meas := ((continuous_abs.measurable.comp (hw_bdd.meas.sub (htrunc_m N))).pow_const α)
        nonneg := fun x => Real.rpow_nonneg (abs_nonneg _) α
        le_bound := fun x => Real.rpow_le_rpow (abs_nonneg _) (by
          show |w x - trunc N x| ≤ R0 + R0
          rw [abs_le]; constructor <;> linarith [hw_bdd.nonneg x, hw_bdd.le_bound x, htrunc_nn N x, htrunc_bdd.le_bound x]) hα0.le
        supp := fun x hx => by
          rw [hw_bdd.supp x hx, htrunc_bdd.supp x (by linarith), sub_self, abs_zero, Real.zero_rpow hα0.ne'] }
    have hint_v : Integrable (fun x : Fin d → ℝ => ‖trunc N x - v x‖ ^ α) volume := by
      have hsub_lp := htrunc_memLp.sub _hv_mem
      have h1 := hsub_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top
      simpa [ENNReal.toReal_ofReal hα0.le] using h1
    refine (integral_mono hint_diff hint_v fun x => ?_).trans hv_dist
    rw [Real.norm_eq_abs]; exact Real.rpow_le_rpow (abs_nonneg _) (hw_closer x) hα0.le
  have hw_L1 : (∫ x : Fin d → ℝ, |w x - trunc N x|) ≤ ε := by
    -- By Jensen/Hölder on `cube1`: `∫_{cube1} |w - trunc N| ≤ (vol cube1)^(1 - 1/α) * (∫ |w - trunc N|^α)^(1/α) ≤ V1 * ε_cc = ε`!
    -- Even simpler: pointwise `|w x - trunc N x| ≤ ε_cc * 1_{cube1} + |w x - trunc N x|^α / ε_cc^(α - 1)`!
    -- Wait: Young's inequality `a * b ≤ a^α / α + b^q / q` with `a = |w - trunc N| / ε_cc` and `b = 1` gives:
    -- `|w - trunc N| / ε_cc ≤ |w - trunc N|^α / (α * ε_cc^α) + (1 - 1/α)` on `cube1`!
    -- Multiply by `ε_cc` and integrate over `cube1`:
    -- `∫ |w - trunc N| ≤ (∫ |w - trunc N|^α) / (α * ε_cc^(α-1)) + (1 - 1/α) * ε_cc * vol(cube1)`
    -- `≤ ε_cc / α + (1 - 1/α) * ε_cc * V1 ≤ ε_cc * V1 = ε` (since `V1 ≥ 1`)!!
    -- ZERO Hölder API needed — just 1-line scalar Young `x ≤ x^α / α + (1 - 1/α)`!
    have hscalar : ∀ t : ℝ, 0 ≤ t → t ≤ t ^ α / α + (1 - 1 / α) := fun t ht => by
      have hpq : α.HolderConjugate (α / (α - 1)) := by
        rw [Real.holderConjugate_iff]
        refine ⟨hα, ?_⟩; field_simp [hα0.ne', hα1.ne']; ring
      have hy := Real.young_inequality_of_nonneg ht zero_le_one hpq
      have h1 : 1 ^ (α / (α - 1)) / (α / (α - 1)) = 1 - 1 / α := by
        rw [Real.one_rpow]; field_simp [hα0.ne', hα1.ne']
      linarith [show t * 1 = t from mul_one t]
    have hpt : ∀ x : Fin d → ℝ, |w x - trunc N x| ≤
        |w x - trunc N x| ^ α / (α * ε_cc ^ (α - 1)) + (1 - 1 / α) * ε_cc * cube1.indicator (fun _ => (1 : ℝ)) x := by
      intro x
      by_cases hx : x ∈ cube1
      · rw [Set.indicator_of_mem hx, mul_one]
        have hs := hscalar (|w x - trunc N x| / ε_cc) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hs hεcc_pos.le
        have hL : ε_cc * (|w x - trunc N x| / ε_cc) = |w x - trunc N x| := mul_div_cancel₀ _ hεcc_pos.ne'
        have hR : ε_cc * ((|w x - trunc N x| / ε_cc) ^ α / α) = |w x - trunc N x| ^ α / (α * ε_cc ^ (α - 1)) := by
          rw [Real.div_rpow (abs_nonneg _) hεcc_pos.le]
          have hpow : ε_cc ^ α = ε_cc * ε_cc ^ (α - 1) := by
            rw [← Real.rpow_one_add' hεcc_pos.le (by linarith)]; ring_nf
          rw [hpow]
          have h1 : ε_cc ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hεcc_pos _).ne'
          field_simp [hεcc_pos.ne', hα0.ne', h1]
        linarith
      · rw [Set.indicator_of_notMem hx, mul_zero, add_zero]
        have hx_gt : R0 + 1 < euclidNorm x := by
          rw [Set.mem_univ_pi] at hx; push Not at hx; obtain ⟨i, hi⟩ := hx
          have habs : R0 + 1 < |x i| := by
            rw [Set.mem_Icc] at hi; push Not at hi
            by_cases h1 : -(R0 + 1) ≤ x i
            · exact lt_of_lt_of_le (hi h1) (le_abs_self _)
            · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
          have hle : |x i| ≤ euclidNorm x := by
            unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
            unfold euclidNormSq; exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
          linarith
        rw [hw_bdd.supp x hx_gt, htrunc_bdd.supp x (by linarith), sub_self, abs_zero, Real.zero_rpow hα0.ne', zero_div]
    have hint1 : Integrable (fun x : Fin d → ℝ => |w x - trunc N x|) volume :=
      integrable_of_bddSupp (by linarith : 0 ≤ R0 + R0) (by linarith : 0 ≤ R0 + 1) {
        meas := continuous_abs.measurable.comp (hw_bdd.meas.sub (htrunc_m N))
        nonneg := fun x => abs_nonneg _
        le_bound := fun x => by
          have := abs_sub (w x) (trunc N x)
          rw [abs_of_nonneg (hw_bdd.nonneg x), abs_of_nonneg (htrunc_nn N x)] at this
          linarith [hw_bdd.le_bound x, htrunc_bdd.le_bound x]
        supp := fun x hx => by rw [hw_bdd.supp x hx, htrunc_bdd.supp x (by linarith), sub_self, abs_zero] }
    have hint2 : Integrable (fun x : Fin d → ℝ => |w x - trunc N x| ^ α / (α * ε_cc ^ (α - 1))) volume :=
      (integrable_of_bddSupp (Real.rpow_nonneg (by linarith : 0 ≤ R0 + R0) α) (by linarith : 0 ≤ R0 + 1) {
        meas := (continuous_abs.measurable.comp (hw_bdd.meas.sub (htrunc_m N))).pow_const α
        nonneg := fun x => Real.rpow_nonneg (abs_nonneg _) α
        le_bound := fun x => Real.rpow_le_rpow (abs_nonneg _) (by
          show |w x - trunc N x| ≤ R0 + R0
          rw [abs_le]; constructor <;> linarith [hw_bdd.nonneg x, hw_bdd.le_bound x, htrunc_nn N x, htrunc_bdd.le_bound x]) hα0.le
        supp := fun x hx => by
          change |w x - trunc N x| ^ α = 0
          rw [hw_bdd.supp x hx, htrunc_bdd.supp x (by linarith), sub_self, abs_zero, Real.zero_rpow hα0.ne'] }).div_const _
    have hint3 : Integrable (fun x : Fin d → ℝ => (1 - 1 / α) * ε_cc * cube1.indicator (fun _ => (1 : ℝ)) x) volume :=
      ((integrableOn_const (C := (1 : ℝ)) (s := cube1) (hs := hcube1_fin.ne)).integrable_indicator hcube1_m).const_mul _
    have hle : (∫ x : Fin d → ℝ, |w x - trunc N x|) ≤
        ∫ x : Fin d → ℝ, (|w x - trunc N x| ^ α / (α * ε_cc ^ (α - 1)) +
          (1 - 1 / α) * ε_cc * cube1.indicator (fun _ => (1 : ℝ)) x) :=
      integral_mono hint1 (hint2.add hint3) hpt
    rw [integral_add hint2 hint3, integral_div, integral_const_mul, integral_indicator hcube1_m,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hle
    have hterm1 : (∫ x, |w x - trunc N x| ^ α) / (α * ε_cc ^ (α - 1)) ≤ ε_cc / α := by
      have hden : 0 < α * ε_cc ^ (α - 1) := mul_pos hα0 (Real.rpow_pos_of_pos hεcc_pos _)
      calc (∫ x, |w x - trunc N x| ^ α) / (α * ε_cc ^ (α - 1))
          ≤ ε_cc ^ α / (α * ε_cc ^ (α - 1)) := div_le_div_of_nonneg_right hw_Lα hden.le
        _ = ε_cc / α := by
          have hpow : ε_cc ^ α = ε_cc * ε_cc ^ (α - 1) := by
            rw [← Real.rpow_one_add' hεcc_pos.le (by linarith)]; ring_nf
          rw [hpow]; field_simp [hα0.ne', (Real.rpow_pos_of_pos hεcc_pos (α - 1)).ne']
    have hV1_ge : (volume cube1).toReal ≤ V1 := le_max_left _ _
    have hV1_ge1 : 1 ≤ V1 := le_max_right _ _
    have h1a_nn : 0 ≤ 1 - 1 / α := by
      have : 1 / α < 1 := (div_lt_one hα0).mpr hα; linarith
    have hterm2 : (1 - 1 / α) * ε_cc * (volume cube1).toReal ≤ (1 - 1 / α) * ε := by
      have : ε_cc * (volume cube1).toReal ≤ ε := by
        dsimp only [ε_cc]; rw [div_mul_eq_mul_div, div_le_iff₀ hV1_pos]; nlinarith
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this h1a_nn
    have hterm1' : ε_cc / α ≤ (1 / α) * ε := by
      have : ε_cc ≤ ε := by dsimp only [ε_cc]; exact div_le_self hε_pos.le hV1_ge1
      have : ε_cc / α ≤ ε / α := div_le_div_of_nonneg_right this hα0.le
      linarith [show (1 / α) * ε = ε / α by ring]
    linarith
  have hw_Lα' : (∫ x : Fin d → ℝ, |w x - trunc N x| ^ α) ≤ ε ^ α := by
    have hεcc_le : ε_cc ≤ ε := div_le_self hε_pos.le (le_max_right _ _)
    exact hw_Lα.trans (Real.rpow_le_rpow hεcc_pos.le hεcc_le hα0.le)
  -- Step 3: Tent-kernel mollification `w_δ(x) = ∫ y, w (x - y) * φ_δ y`!
  -- Since `w` is continuous with compact support in `cube1`, `w` is uniformly continuous!
  have hw_cs : HasCompactSupport w := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun _ => isCompact_Icc (a := -(R0 + 1)) (b := R0 + 1)) ?_
    intro x hx
    by_contra hnot
    have hx_gt : R0 + 1 < euclidNorm x := by
      rw [Set.mem_univ_pi] at hnot; push Not at hnot; obtain ⟨i, hi⟩ := hnot
      have habs : R0 + 1 < |x i| := by
        rw [Set.mem_Icc] at hi; push Not at hi
        by_cases h1 : -(R0 + 1) ≤ x i
        · exact lt_of_lt_of_le (hi h1) (le_abs_self _)
        · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
      have hle : |x i| ≤ euclidNorm x := by
        unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
        unfold euclidNormSq; exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      linarith
    exact hx (hw_bdd.supp x hx_gt)
  have hw_uc : UniformContinuous w := hw_cs.uniformContinuous_of_continuous hw_cont
  -- Volume of `cube2 = [-(R0 + 2), R0 + 2]^d`:
  let cube2 : Set (Fin d → ℝ) := Set.univ.pi fun _ => Icc (-(R0 + 2)) (R0 + 2)
  have hcube2_m : MeasurableSet cube2 := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcube2_fin : volume cube2 < ⊤ := by
    rw [volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  set V2 := max (volume cube2).toReal 1
  have hV2_pos : 0 < V2 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set ε_moll := min (ε / V2) (ε / V2 ^ (1 / α))
  have hεmoll_pos : 0 < ε_moll := lt_min (by positivity) (by positivity)
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.uniformContinuous_iff.mp hw_uc ε_moll hεmoll_pos
  set δ := min (δ0 / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hδ0_pos) zero_lt_one
  obtain ⟨φ, L_φ, hLφ_pos, hφ_cont, hφ_nn, hφ_supp, hφ_lip, hφ_int, hφ_one⟩ := exists_tent_kernel (d := d) hδ_pos
  let w_δ : (Fin d → ℝ) → ℝ := fun x => ∫ y : Fin d → ℝ, w (x - y) * φ y
  have hw_int : Integrable w volume := integrable_of_bddSupp hR0_pos.le (by linarith) hw_bdd
  -- `w_δ` is `IsGoodLip (L_φ * ∫ w) R0 (R0 + 2)`!
  have hwδ_eq_conv : ∀ x, w_δ x = ∫ z : Fin d → ℝ, w z * φ (x - z) := fun x => by
    dsimp only [w_δ]
    have h1 := integral_sub_left_eq_self (fun y => w y * φ (x - y)) volume x
    simpa [sub_sub_cancel] using h1
  have hwδ_lip : ∀ x y, |w_δ x - w_δ y| ≤ (L_φ * ∫ z, w z) * euclidNorm (x - y) := fun x y => by
    rw [hwδ_eq_conv x, hwδ_eq_conv y]
    -- Clean bound `φ z ≤ φ 0 + L_φ * δ` (works for ALL `d` including `d = 0`!):
    have hφ_le : ∀ z, φ z ≤ φ 0 + L_φ * δ := fun z => by
      by_cases hz : δ < euclidNorm z
      · rw [hφ_supp z hz]; linarith [hφ_nn 0, mul_nonneg hLφ_pos.le hδ_pos.le]
      · push Not at hz
        have h1 := hφ_lip z 0
        rw [sub_zero] at h1
        have h2 : φ z - φ 0 ≤ L_φ * δ := (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hz hLφ_pos.le))
        linarith
    have hint_x : Integrable (fun z => w z * φ (x - z)) volume :=
      (hw_int.const_mul (φ 0 + L_φ * δ)).mono'
        (hw_bdd.meas.mul (hφ_cont.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_bdd.nonneg z) (hφ_nn _))]
          calc w z * φ (x - z) ≤ w z * (φ 0 + L_φ * δ) := mul_le_mul_of_nonneg_left (hφ_le _) (hw_bdd.nonneg z)
            _ = (φ 0 + L_φ * δ) * w z := by ring)
    have hint_y : Integrable (fun z => w z * φ (y - z)) volume :=
      (hw_int.const_mul (φ 0 + L_φ * δ)).mono'
        (hw_bdd.meas.mul (hφ_cont.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_bdd.nonneg z) (hφ_nn _))]
          calc w z * φ (y - z) ≤ w z * (φ 0 + L_φ * δ) := mul_le_mul_of_nonneg_left (hφ_le _) (hw_bdd.nonneg z)
            _ = (φ 0 + L_φ * δ) * w z := by ring)
    rw [← integral_sub hint_x hint_y]
    calc |∫ z, (w z * φ (x - z) - w z * φ (y - z))|
        ≤ ∫ z, |w z * φ (x - z) - w z * φ (y - z)| := abs_integral_le_integral_abs
      _ ≤ ∫ z, (L_φ * euclidNorm (x - y)) * w z := by
          refine integral_mono (hint_x.sub hint_y).abs (hw_int.const_mul _) fun z => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hw_bdd.nonneg z)]
          have h1 := hφ_lip (x - z) (y - z)
          rw [show (x - z) - (y - z) = x - y by abel] at h1
          calc w z * |φ (x - z) - φ (y - z)| ≤ w z * (L_φ * euclidNorm (x - y)) :=
                mul_le_mul_of_nonneg_left h1 (hw_bdd.nonneg z)
            _ = (L_φ * euclidNorm (x - y)) * w z := by ring
      _ = (L_φ * ∫ z, w z) * euclidNorm (x - y) := by rw [integral_const_mul]; ring
  have hwδ_good : IsGoodLip (L_φ * ∫ z, w z) R0 (R0 + 2) w_δ := {
    meas := (continuous_of_euclidLip (mul_nonneg hLφ_pos.le (integral_nonneg hw_bdd.nonneg)) hwδ_lip).measurable
    nonneg := fun x => integral_nonneg fun y => mul_nonneg (hw_bdd.nonneg _) (hφ_nn y)
    le_bound := fun x => by
      have hle : (∫ y, w (x - y) * φ y) ≤ ∫ y, R0 * φ y :=
        integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg (hw_bdd.nonneg _) (hφ_nn y))
          (hφ_int.const_mul R0) (Eventually.of_forall fun y => mul_le_mul_of_nonneg_right (hw_bdd.le_bound _) (hφ_nn y))
      rw [integral_const_mul, hφ_one, mul_one] at hle; exact hle
    supp := fun x hx => by
      have hzero : ∀ y, w (x - y) * φ y = 0 := fun y => by
        by_cases hy : δ < euclidNorm y
        · rw [hφ_supp y hy, mul_zero]
        · push Not at hy
          have hxy : R0 + 1 < euclidNorm (x - y) := by
            have htri := euclidNorm_add_le (x - y) y
            rw [sub_add_cancel] at htri
            have hδ1 : δ ≤ 1 := min_le_right _ _
            linarith
          rw [hw_bdd.supp (x - y) hxy, zero_mul]
      simp [w_δ, hzero]
    lip := hwδ_lip }
  -- Uniform bound `|w_δ x - w x| ≤ ε_moll` for all `x`!
  have hwδ_unif : ∀ x, |w_δ x - w x| ≤ ε_moll := fun x => by
    have h1 : w x = ∫ y, w x * φ y := by rw [integral_const_mul, hφ_one, mul_one]
    have hint1 : Integrable (fun y => w (x - y) * φ y) volume :=
      (hφ_int.const_mul R0).mono'
        ((hw_bdd.meas.comp (measurable_const.sub measurable_id)).mul hφ_cont.measurable).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_bdd.nonneg _) (hφ_nn y))]
          exact mul_le_mul_of_nonneg_right (hw_bdd.le_bound _) (hφ_nn y))
    have hint2 : Integrable (fun y => w x * φ y) volume := hφ_int.const_mul (w x)
    rw [h1]; dsimp only [w_δ]
    rw [← integral_sub hint1 hint2]
    calc |∫ y, (w (x - y) * φ y - w x * φ y)|
        ≤ ∫ y, |w (x - y) * φ y - w x * φ y| := abs_integral_le_integral_abs
      _ ≤ ∫ y, ε_moll * φ y := by
          refine integral_mono (hint1.sub hint2).abs (hφ_int.const_mul ε_moll) fun y => ?_
          rw [← sub_mul, abs_mul, abs_of_nonneg (hφ_nn y)]
          by_cases hy : δ < euclidNorm y
          · rw [hφ_supp y hy, mul_zero, mul_zero]
          · push Not at hy
            have hd : dist (x - y) x < δ0 := by
              rw [dist_pi_lt_iff hδ0_pos]
              intro i
              rw [Pi.sub_apply, Real.dist_eq, sub_sub_cancel_left, abs_neg]
              have hle : |y i| ≤ euclidNorm y := by
                unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
                unfold euclidNormSq; exact Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
              have hδ_half : δ ≤ δ0 / 2 := min_le_left _ _
              linarith
            have hdiff := hδ0 hd
            rw [Real.dist_eq] at hdiff
            exact mul_le_mul_of_nonneg_right hdiff.le (hφ_nn y)
      _ = ε_moll := by rw [integral_const_mul, hφ_one, mul_one]
  -- `L¹` and `L^α` error between `w_δ` and `w`:
  have hwδ_L1 : (∫ x : Fin d → ℝ, |w_δ x - w x|) ≤ ε := by
    have hle : (∫ x : Fin d → ℝ, |w_δ x - w x|) ≤ ∫ x : Fin d → ℝ, ε_moll * cube2.indicator (fun _ => (1 : ℝ)) x := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        (((integrableOn_const (C := (1 : ℝ)) (s := cube2) (hs := hcube2_fin.ne)).integrable_indicator hcube2_m).const_mul ε_moll)
        (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ cube2
      · dsimp only; rw [Set.indicator_of_mem hx, mul_one]; exact hwδ_unif x
      · dsimp only; rw [Set.indicator_of_notMem hx, mul_zero]
        have hx_gt : R0 + 2 < euclidNorm x := by
          rw [Set.mem_univ_pi] at hx; push Not at hx; obtain ⟨i, hi⟩ := hx
          have habs : R0 + 2 < |x i| := by
            rw [Set.mem_Icc] at hi; push Not at hi
            by_cases h1 : -(R0 + 2) ≤ x i
            · exact lt_of_lt_of_le (hi h1) (le_abs_self _)
            · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
          have hle : |x i| ≤ euclidNorm x := by
            unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
            unfold euclidNormSq; exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
          linarith
        rw [hwδ_good.supp x hx_gt, hw_bdd.supp x (by linarith), sub_self, abs_zero]
    rw [integral_const_mul, integral_indicator hcube2_m, setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hle
    have h1 : ε_moll ≤ ε / V2 := min_le_left _ _
    have h2 : (volume cube2).toReal ≤ V2 := le_max_left _ _
    calc _ ≤ ε_moll * (volume cube2).toReal := hle
      _ ≤ (ε / V2) * V2 := mul_le_mul h1 h2 ENNReal.toReal_nonneg (by positivity)
      _ = ε := div_mul_cancel₀ ε hV2_pos.ne'
  have hwδ_Lα : (∫ x : Fin d → ℝ, |w_δ x - w x| ^ α) ≤ ε ^ α := by
    have hle : (∫ x : Fin d → ℝ, |w_δ x - w x| ^ α) ≤ ∫ x : Fin d → ℝ, ε_moll ^ α * cube2.indicator (fun _ => (1 : ℝ)) x := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) α)
        (((integrableOn_const (C := (1 : ℝ)) (s := cube2) (hs := hcube2_fin.ne)).integrable_indicator hcube2_m).const_mul (ε_moll ^ α))
        (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ cube2
      · dsimp only; rw [Set.indicator_of_mem hx, mul_one]; exact Real.rpow_le_rpow (abs_nonneg _) (hwδ_unif x) hα0.le
      · dsimp only; rw [Set.indicator_of_notMem hx, mul_zero]
        have hx_gt : R0 + 2 < euclidNorm x := by
          rw [Set.mem_univ_pi] at hx; push Not at hx; obtain ⟨i, hi⟩ := hx
          have habs : R0 + 2 < |x i| := by
            rw [Set.mem_Icc] at hi; push Not at hi
            by_cases h1 : -(R0 + 2) ≤ x i
            · exact lt_of_lt_of_le (hi h1) (le_abs_self _)
            · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
          have hle : |x i| ≤ euclidNorm x := by
            unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
            unfold euclidNormSq; exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
          linarith
        rw [hwδ_good.supp x hx_gt, hw_bdd.supp x (by linarith), sub_self, abs_zero, Real.zero_rpow hα0.ne']
    rw [integral_const_mul, integral_indicator hcube2_m, setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hle
    have h1 : ε_moll ^ α ≤ ε ^ α / V2 := by
      have hm : ε_moll ≤ ε / V2 ^ (1 / α) := min_le_right _ _
      have hp := Real.rpow_le_rpow hεmoll_pos.le hm hα0.le
      rw [Real.div_rpow hε_pos.le (Real.rpow_nonneg hV2_pos.le _), ← Real.rpow_mul hV2_pos.le,
        one_div_mul_cancel hα0.ne', Real.rpow_one] at hp
      exact hp
    have h2 : (volume cube2).toReal ≤ V2 := le_max_left _ _
    calc _ ≤ ε_moll ^ α * (volume cube2).toReal := hle
      _ ≤ (ε ^ α / V2) * V2 := mul_le_mul h1 h2 ENNReal.toReal_nonneg (by positivity)
      _ = ε ^ α := div_mul_cancel₀ _ hV2_pos.ne'
  -- Combine the 3 stages: `‖w_δ - u0‖_1 ≤ 3 ε` and `∫ |w_δ - u0|^α ≤ 4^α * 3 * ε^α`!
  have hwδ_int : Integrable w_δ volume := integrable_of_bddSupp hR0_pos.le (by linarith) hwδ_good.toIsBddSupp
  have hcomb_L1 : (∫ x : Fin d → ℝ, |w_δ x - u0 x|) ≤ 3 * ε := by
    have h1 : Integrable (fun x => |w_δ x - w x|) volume := (hwδ_int.sub hw_int).abs
    have h2 : Integrable (fun x => |w x - trunc N x|) volume :=
      (hw_int.sub (integrable_of_bddSupp hR0_pos.le hR0_pos.le htrunc_bdd)).abs
    have h3 : Integrable (fun x => |trunc N x - u0 x|) volume :=
      ((integrable_of_bddSupp hR0_pos.le hR0_pos.le htrunc_bdd).sub hu0_int1).abs
    have h12 : Integrable (fun x => |w_δ x - w x| + |w x - trunc N x|) volume := h1.add h2
    have hle : (∫ x : Fin d → ℝ, |w_δ x - u0 x|) ≤
        ∫ x : Fin d → ℝ, ((|w_δ x - w x| + |w x - trunc N x|) + |trunc N x - u0 x|) :=
      integral_mono (hwδ_int.sub hu0_int1).abs (h12.add h3) fun x => by
        dsimp only [Pi.sub_apply, Pi.add_apply]
        have heq : w_δ x - u0 x = (w_δ x - w x) + (w x - trunc N x) + (trunc N x - u0 x) := by ring
        rw [heq]; linarith [abs_add_le ((w_δ x - w x) + (w x - trunc N x)) (trunc N x - u0 x),
          abs_add_le (w_δ x - w x) (w x - trunc N x)]
    rw [integral_add h12 h3, integral_add h1 h2] at hle
    linarith
  have hcomb_Lα : (∫ x : Fin d → ℝ, |w_δ x - u0 x| ^ α) ≤ 4 ^ α * (3 * ε ^ α) := by
    have hpow_int : ∀ (a b : (Fin d → ℝ) → ℝ),
        Integrable (fun x => (a x) ^ α) volume → Integrable (fun x => (b x) ^ α) volume →
        Measurable a → Measurable b → (∀ x, 0 ≤ a x) → (∀ x, 0 ≤ b x) →
        Integrable (fun x => |a x - b x| ^ α) volume := fun a b ha hb ham hbm hann hbnn => by
      refine ((ha.add hb).const_mul (2 ^ α)).mono' ((continuous_abs.measurable.comp (ham.sub hbm)).pow_const α).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
      have h1 : |a x - b x| ≤ a x + b x := by
        have := abs_sub (a x) (b x); rwa [abs_of_nonneg (hann x), abs_of_nonneg (hbnn x)] at this
      exact (Real.rpow_le_rpow (abs_nonneg _) h1 hα0.le).trans (hrpow_add (hann x) (hbnn x))
    have ht_intα : Integrable (fun x => (trunc N x) ^ α) volume :=
      integrable_of_bddSupp (Real.rpow_nonneg hR0_pos.le α) hR0_pos.le {
        meas := (htrunc_m N).pow_const α, nonneg := fun x => Real.rpow_nonneg (htrunc_nn N x) α
        le_bound := fun x => Real.rpow_le_rpow (htrunc_nn N x) (htrunc_bdd.le_bound x) hα0.le
        supp := fun x hx => by rw [htrunc_bdd.supp x hx, Real.zero_rpow hα0.ne'] }
    have hw_intα : Integrable (fun x => (w x) ^ α) volume :=
      integrable_of_bddSupp (Real.rpow_nonneg hR0_pos.le α) (by linarith : 0 ≤ R0 + 1) {
        meas := hw_bdd.meas.pow_const α, nonneg := fun x => Real.rpow_nonneg (hw_bdd.nonneg x) α
        le_bound := fun x => Real.rpow_le_rpow (hw_bdd.nonneg x) (hw_bdd.le_bound x) hα0.le
        supp := fun x hx => by rw [hw_bdd.supp x hx, Real.zero_rpow hα0.ne'] }
    have hwδ_intα : Integrable (fun x => (w_δ x) ^ α) volume :=
      integrable_of_bddSupp (Real.rpow_nonneg hR0_pos.le α) (by linarith : 0 ≤ R0 + 2) {
        meas := hwδ_good.meas.pow_const α, nonneg := fun x => Real.rpow_nonneg (hwδ_good.nonneg x) α
        le_bound := fun x => Real.rpow_le_rpow (hwδ_good.nonneg x) (hwδ_good.le_bound x) hα0.le
        supp := fun x hx => by rw [hwδ_good.supp x hx, Real.zero_rpow hα0.ne'] }
    have h1 := hpow_int w_δ w hwδ_intα hw_intα hwδ_good.meas hw_bdd.meas hwδ_good.nonneg hw_bdd.nonneg
    have h2 := hpow_int w (trunc N) hw_intα ht_intα hw_bdd.meas (htrunc_m N) hw_bdd.nonneg (htrunc_nn N)
    have h3 := hpow_int (trunc N) u0 ht_intα hu0_intα (htrunc_m N) hu0_m (htrunc_nn N) hu0_nn
    have h4 := hpow_int w_δ u0 hwδ_intα hu0_intα hwδ_good.meas hu0_m hwδ_good.nonneg hu0_nn
    have h12 : Integrable (fun x => |w_δ x - w x| ^ α + |w x - trunc N x| ^ α) volume := h1.add h2
    have hle : (∫ x : Fin d → ℝ, |w_δ x - u0 x| ^ α) ≤
        ∫ x : Fin d → ℝ, 4 ^ α * ((|w_δ x - w x| ^ α + |w x - trunc N x| ^ α) + |trunc N x - u0 x| ^ α) :=
      integral_mono h4 ((h12.add h3).const_mul (4 ^ α)) fun x => by
        dsimp only [Pi.add_apply]
        have htri : |w_δ x - u0 x| ≤ (|w_δ x - w x| + |w x - trunc N x|) + |trunc N x - u0 x| := by
          have heq : w_δ x - u0 x = (w_δ x - w x) + (w x - trunc N x) + (trunc N x - u0 x) := by ring
          rw [heq]; linarith [abs_add_le ((w_δ x - w x) + (w x - trunc N x)) (trunc N x - u0 x),
            abs_add_le (w_δ x - w x) (w x - trunc N x)]
        have hstep1 := (Real.rpow_le_rpow (abs_nonneg _) htri hα0.le).trans
          (hrpow_add (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
        have hstep2 := hrpow_add (abs_nonneg (w_δ x - w x)) (abs_nonneg (w x - trunc N x))
        have h4eq : (2 : ℝ) ^ α * 2 ^ α = 4 ^ α := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        have h2le4 : (2 : ℝ) ^ α ≤ 4 ^ α := Real.rpow_le_rpow (by norm_num) (by norm_num) hα0.le
        have h2nn : (0 : ℝ) ≤ 2 ^ α := Real.rpow_nonneg (by norm_num) α
        have h4nn : (0 : ℝ) ≤ 4 ^ α := Real.rpow_nonneg (by norm_num) α
        have hA : 2 ^ α * (|w_δ x - w x| + |w x - trunc N x|) ^ α ≤
            4 ^ α * (|w_δ x - w x| ^ α + |w x - trunc N x| ^ α) := by
          calc 2 ^ α * (|w_δ x - w x| + |w x - trunc N x|) ^ α
              ≤ 2 ^ α * (2 ^ α * (|w_δ x - w x| ^ α + |w x - trunc N x| ^ α)) := mul_le_mul_of_nonneg_left hstep2 h2nn
            _ = (2 ^ α * 2 ^ α) * (|w_δ x - w x| ^ α + |w x - trunc N x| ^ α) := by ring
            _ = 4 ^ α * (|w_δ x - w x| ^ α + |w x - trunc N x| ^ α) := by rw [h4eq]
        have hB : 2 ^ α * |trunc N x - u0 x| ^ α ≤ 4 ^ α * |trunc N x - u0 x| ^ α :=
          mul_le_mul_of_nonneg_right h2le4 (Real.rpow_nonneg (abs_nonneg _) α)
        linarith
    rw [integral_const_mul, integral_add h12 h3, integral_add h1 h2] at hle
    have h4nn : 0 ≤ (4 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) α
    nlinarith
  -- Step 4: Renormalize `u_lip := w_δ / Z` where `Z = ∫ w_δ ∈ [1 - 3ε, 1 + 3ε] ⊆ [1/2, 2]`!
  set Z := ∫ x : Fin d → ℝ, w_δ x
  have hZ_close : |Z - 1| ≤ 3 * ε := by
    rw [← hu0_one]; dsimp only [Z]
    rw [← integral_sub hwδ_int hu0_int1]
    exact abs_integral_le_integral_abs.trans hcomb_L1
  have hZ_ge : 1 / 2 ≤ Z := by linarith [(abs_le.mp hZ_close).1]
  have hZ_pos : 0 < Z := by linarith
  let u_lip : Density d := {
    pdf := fun x => Z⁻¹ * w_δ x
    nonneg := fun x => mul_nonneg (inv_nonneg.mpr hZ_pos.le) (hwδ_good.nonneg x)
    integrable := hwδ_int.const_mul Z⁻¹
    integral_one := by rw [integral_const_mul, inv_mul_cancel₀ hZ_pos.ne'] }
  have hulip_good : IsGoodLip (Z⁻¹ * (L_φ * ∫ z, w z)) (Z⁻¹ * R0) (R0 + 2) u_lip.pdf := {
    meas := measurable_const.mul hwδ_good.meas
    nonneg := u_lip.nonneg
    le_bound := fun x => mul_le_mul_of_nonneg_left (hwδ_good.le_bound x) (inv_nonneg.mpr hZ_pos.le)
    supp := fun x hx => by dsimp only [u_lip]; rw [hwδ_good.supp x hx, mul_zero]
    lip := fun x y => by
      dsimp only [u_lip]; rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hZ_pos), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hwδ_good.lip x y) (inv_nonneg.mpr hZ_pos.le) }
  have hulip_fin : HasFiniteRenyiEntropy α u_lip :=
    integrable_of_bddSupp (Real.rpow_nonneg (by positivity : 0 ≤ Z⁻¹ * R0) α) (by linarith : 0 ≤ R0 + 2) {
      meas := hulip_good.meas.pow_const α
      nonneg := fun x => Real.rpow_nonneg (u_lip.nonneg x) α
      le_bound := fun x => Real.rpow_le_rpow (u_lip.nonneg x) (hulip_good.le_bound x) hα0.le
      supp := fun x hx => by rw [hulip_good.supp x hx, Real.zero_rpow hα0.ne'] }
  -- Bound `∫ |u_lip - u|` and `∫ |u_lip - u|^α` by `< η`!
  have hinv_diff : |Z⁻¹ - 1| ≤ 6 * ε := by
    have h1 : Z⁻¹ - 1 = (1 - Z) / Z := by field_simp [hZ_pos.ne']
    rw [h1, abs_div, abs_of_pos hZ_pos, abs_sub_comm]
    rw [div_le_iff₀ hZ_pos]; nlinarith [abs_nonneg (Z - 1)]
  have hfin_L1 : (∫ x : Fin d → ℝ, |u_lip.pdf x - u.pdf x|) < η := by
    have heq_ae : (fun x => |u_lip.pdf x - u.pdf x|) =ᵐ[volume] fun x => |Z⁻¹ * w_δ x - u0 x| :=
      hu0_ae.symm.mono fun x hx => by dsimp only [u_lip]; rw [hx]
    rw [integral_congr_ae heq_ae]
    have ha_int : Integrable (fun x => Z⁻¹ * |w_δ x - u0 x|) volume := (hwδ_int.sub hu0_int1).abs.const_mul Z⁻¹
    have hb_int : Integrable (fun x => |Z⁻¹ - 1| * u0 x) volume := hu0_int1.const_mul |Z⁻¹ - 1|
    have hle : (∫ x : Fin d → ℝ, |Z⁻¹ * w_δ x - u0 x|) ≤
        ∫ x : Fin d → ℝ, (Z⁻¹ * |w_δ x - u0 x| + |Z⁻¹ - 1| * u0 x) :=
      integral_mono ((hwδ_int.const_mul Z⁻¹).sub hu0_int1).abs (ha_int.add hb_int) fun x => by
        dsimp only [Pi.sub_apply, Pi.add_apply]
        have hrew : Z⁻¹ * w_δ x - u0 x = Z⁻¹ * (w_δ x - u0 x) + (Z⁻¹ - 1) * u0 x := by ring
        rw [hrew]
        calc |Z⁻¹ * (w_δ x - u0 x) + (Z⁻¹ - 1) * u0 x|
            ≤ |Z⁻¹ * (w_δ x - u0 x)| + |(Z⁻¹ - 1) * u0 x| := abs_add_le _ _
          _ = Z⁻¹ * |w_δ x - u0 x| + |Z⁻¹ - 1| * u0 x := by
              rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hZ_pos), abs_of_nonneg (hu0_nn x)]
    rw [integral_add ha_int hb_int, integral_const_mul, integral_const_mul, hu0_one, mul_one] at hle
    have hZinv_le2 : Z⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀' hZ_pos]; linarith
    have hbound : Z⁻¹ * (∫ x, |w_δ x - u0 x|) + |Z⁻¹ - 1| ≤ 12 * ε := by
      have h1 : Z⁻¹ * (∫ x, |w_δ x - u0 x|) ≤ 2 * (3 * ε) :=
        mul_le_mul hZinv_le2 hcomb_L1 (integral_nonneg fun _ => abs_nonneg _) (by norm_num)
      linarith
    have h12_lt : 12 * ε < η := by
      have hC1 : 1 ≤ Cα := by
        dsimp only [Cα]
        have h2p : (1 : ℝ) ≤ 2 ^ (4 * α + 4) := Real.one_le_rpow (by norm_num) (by linarith)
        nlinarith
      nlinarith
    linarith
  have hfin_Lα : (∫ x : Fin d → ℝ, |u_lip.pdf x - u.pdf x| ^ α) < η := by
    have heq_ae : (fun x => |u_lip.pdf x - u.pdf x| ^ α) =ᵐ[volume] fun x => |Z⁻¹ * w_δ x - u0 x| ^ α :=
      hu0_ae.symm.mono fun x hx => by dsimp only [u_lip]; rw [hx]
    rw [integral_congr_ae heq_ae]
    have hpow_int : Integrable (fun x => |w_δ x - u0 x| ^ α) volume := by
      have hwδ_intα : Integrable (fun x => (w_δ x) ^ α) volume :=
        integrable_of_bddSupp (Real.rpow_nonneg hR0_pos.le α) (by linarith : 0 ≤ R0 + 2) {
          meas := hwδ_good.meas.pow_const α, nonneg := fun x => Real.rpow_nonneg (hwδ_good.nonneg x) α
          le_bound := fun x => Real.rpow_le_rpow (hwδ_good.nonneg x) (hwδ_good.le_bound x) hα0.le
          supp := fun x hx => by rw [hwδ_good.supp x hx, Real.zero_rpow hα0.ne'] }
      refine ((hwδ_intα.add hu0_intα).const_mul (2 ^ α)).mono'
        ((continuous_abs.measurable.comp (hwδ_good.meas.sub hu0_m)).pow_const α).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
      have h1 : |w_δ x - u0 x| ≤ w_δ x + u0 x := by
        have := abs_sub (w_δ x) (u0 x); rwa [abs_of_nonneg (hwδ_good.nonneg x), abs_of_nonneg (hu0_nn x)] at this
      exact (Real.rpow_le_rpow (abs_nonneg _) h1 hα0.le).trans (hrpow_add (hwδ_good.nonneg x) (hu0_nn x))
    have hpt : ∀ x, |Z⁻¹ * w_δ x - u0 x| ^ α ≤
        2 ^ α * (Z⁻¹ ^ α * |w_δ x - u0 x| ^ α + |Z⁻¹ - 1| ^ α * (u0 x) ^ α) := fun x => by
      have hrew : Z⁻¹ * w_δ x - u0 x = Z⁻¹ * (w_δ x - u0 x) + (Z⁻¹ - 1) * u0 x := by ring
      have h1 : |Z⁻¹ * w_δ x - u0 x| ≤ Z⁻¹ * |w_δ x - u0 x| + |Z⁻¹ - 1| * u0 x := by
        rw [hrew]
        calc |Z⁻¹ * (w_δ x - u0 x) + (Z⁻¹ - 1) * u0 x|
            ≤ |Z⁻¹ * (w_δ x - u0 x)| + |(Z⁻¹ - 1) * u0 x| := abs_add_le _ _
          _ = Z⁻¹ * |w_δ x - u0 x| + |Z⁻¹ - 1| * u0 x := by
              rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hZ_pos), abs_of_nonneg (hu0_nn x)]
      have h2 := (Real.rpow_le_rpow (abs_nonneg _) h1 hα0.le).trans
        (hrpow_add (mul_nonneg (inv_nonneg.mpr hZ_pos.le) (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (hu0_nn x)))
      rwa [Real.mul_rpow (inv_nonneg.mpr hZ_pos.le) (abs_nonneg _), Real.mul_rpow (abs_nonneg _) (hu0_nn x)] at h2
    have ha_int : Integrable (fun x => Z⁻¹ ^ α * |w_δ x - u0 x| ^ α) volume := hpow_int.const_mul (Z⁻¹ ^ α)
    have hb_int : Integrable (fun x => |Z⁻¹ - 1| ^ α * (u0 x) ^ α) volume := hu0_intα.const_mul (|Z⁻¹ - 1| ^ α)
    have hle : (∫ x : Fin d → ℝ, |Z⁻¹ * w_δ x - u0 x| ^ α) ≤
        ∫ x : Fin d → ℝ, 2 ^ α * (Z⁻¹ ^ α * |w_δ x - u0 x| ^ α + |Z⁻¹ - 1| ^ α * (u0 x) ^ α) :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) α)
        ((ha_int.add hb_int).const_mul (2 ^ α)) (Eventually.of_forall hpt)
    rw [integral_const_mul, integral_add ha_int hb_int, integral_const_mul, integral_const_mul] at hle
    have hZinv_le2 : Z⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀' hZ_pos]; linarith
    have hZinv_pow : Z⁻¹ ^ α ≤ 2 ^ α := Real.rpow_le_rpow (inv_nonneg.mpr hZ_pos.le) hZinv_le2 hα0.le
    have hdiff_pow : |Z⁻¹ - 1| ^ α ≤ 8 ^ α * ε ^ α := by
      calc |Z⁻¹ - 1| ^ α ≤ (6 * ε) ^ α := Real.rpow_le_rpow (abs_nonneg _) hinv_diff hα0.le
        _ = 6 ^ α * ε ^ α := Real.mul_rpow (by norm_num) hε_pos.le
        _ ≤ 8 ^ α * ε ^ α := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num) (by norm_num) hα0.le) (Real.rpow_nonneg hε_pos.le α)
    have h2_4_le : (2 : ℝ) ^ α * (2 ^ α * (4 ^ α * 3)) ≤ 3 * 2 ^ (4 * α) := by
      have h4eq : (4 : ℝ) ^ α = 2 ^ (2 * α) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      rw [h4eq]
      have hprod : (2 : ℝ) ^ α * (2 ^ α * 2 ^ (2 * α)) = 2 ^ (4 * α) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (4 * α)]
    have h2_8_le : (2 : ℝ) ^ α * 8 ^ α = 2 ^ (4 * α) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hterm1 : Z⁻¹ ^ α * (∫ x, |w_δ x - u0 x| ^ α) ≤ 2 ^ α * (4 ^ α * (3 * ε ^ α)) :=
      mul_le_mul hZinv_pow hcomb_Lα (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) α) (Real.rpow_nonneg (by norm_num) α)
    have hterm2 : |Z⁻¹ - 1| ^ α * Ku ≤ 8 ^ α * ε ^ α * Ku :=
      mul_le_mul_of_nonneg_right hdiff_pow hKu_nn
    have h2a_nn : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) α
    have h24a_nn : 0 ≤ (2 : ℝ) ^ (4 * α) := Real.rpow_nonneg (by norm_num) (4 * α)
    have h4a_le_C : 2 ^ (4 * α) * (3 + Ku) ≤ Cα := by
      dsimp only [Cα]
      have h16 : (2 : ℝ) ^ (4 * α + 4) = 16 * 2 ^ (4 * α) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num]; ring
      rw [h16]; nlinarith
    have hsum_le : 2 ^ α * (Z⁻¹ ^ α * (∫ x, |w_δ x - u0 x| ^ α) + |Z⁻¹ - 1| ^ α * Ku) ≤ Cα * ε ^ α := by
      have h1 : 2 ^ α * (Z⁻¹ ^ α * (∫ x, |w_δ x - u0 x| ^ α) + |Z⁻¹ - 1| ^ α * Ku) ≤
          2 ^ α * (2 ^ α * (4 ^ α * (3 * ε ^ α)) + 8 ^ α * ε ^ α * Ku) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) h2a_nn
      have h2 : 2 ^ α * (2 ^ α * (4 ^ α * (3 * ε ^ α)) + 8 ^ α * ε ^ α * Ku) =
          (2 ^ α * (2 ^ α * (4 ^ α * 3)) + (2 ^ α * 8 ^ α) * Ku) * ε ^ α := by ring
      rw [h2, h2_8_le] at h1
      have h3 : (2 ^ α * (2 ^ α * (4 ^ α * 3)) + 2 ^ (4 * α) * Ku) * ε ^ α ≤
          (2 ^ (4 * α) * (3 + Ku)) * ε ^ α :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hε_pos.le α)
      have h4 : (2 ^ (4 * α) * (3 + Ku)) * ε ^ α ≤ Cα * ε ^ α :=
        mul_le_mul_of_nonneg_right h4a_le_C (Real.rpow_nonneg hε_pos.le α)
      linarith
    have hCα_eps_lt : Cα * ε ^ α < η := by
      have hpos : 0 < Cα * ε ^ α := mul_pos hCα_pos (Real.rpow_pos_of_pos hε_pos α)
      linarith [hεα_le_η]
    linarith
  exact ⟨Z⁻¹ * (L_φ * ∫ z, w z), Z⁻¹ * R0, R0 + 2, u_lip,
    mul_nonneg (inv_nonneg.mpr hZ_pos.le) (mul_nonneg hLφ_pos.le (integral_nonneg hw_bdd.nonneg)),
    mul_pos (inv_pos.mpr hZ_pos) hR0_pos, by linarith,
    hulip_good, hulip_fin, hfin_L1, hfin_Lα⟩

/-! ## Section 3: Radial Reduction of `repiRatio α β` for Arbitrary `f, g ∈ P_α(ℝ^d)` -/

set_option maxHeartbeats 800000 in
/-- For any `d ≥ 1`, `α > 1`, `β > 0`, any `f, g ∈ P_α(ℝ^d)`, and any `ε > 0`, there exist
radially symmetric nonincreasing densities `f_rad, g_rad ∈ P_α(ℝ^d)` with
`repiRatio α β f_rad g_rad ≤ repiRatio α β f g + ε`! -/
theorem exists_radial_le_repiRatio_approx {d : ℕ} (hd : 1 ≤ d) {α β : ℝ}
    (hα : 1 < α) (hβ : 0 < β) {f g : Density d}
    (hf : HasFiniteRenyiEntropy α f) (hg : HasFiniteRenyiEntropy α g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f_rad g_rad : Density d,
      IsRadialNoninc f_rad.pdf ∧ IsRadialNoninc g_rad.pdf ∧
      HasFiniteRenyiEntropy α f_rad ∧ HasFiniteRenyiEntropy α g_rad ∧
      repiRatio α β f_rad g_rad ≤ repiRatio α β f g + ε := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  -- `repiRatio α β` is a continuous function of `(I_f, I_g, I_fg) = (∫ f^α, ∫ g^α, ∫ (f*g)^α)` on `(0, ∞)^3`!
  set pExp : ℝ := -2 / ((d : ℝ) * (α - 1))
  let F : ℝ × ℝ × ℝ → ℝ := fun t =>
    t.2.2 ^ pExp / powerMean β (t.1 ^ pExp) (t.2.1 ^ pExp)
  set If0 := renyiNormPow α f
  set Ig0 := renyiNormPow α g
  set Ifg0 := renyiNormPow α (convDensityD f g)
  have hIf0_pos : 0 < If0 := renyiNormPow_pos hα0 hf
  have hIg0_pos : 0 < Ig0 := renyiNormPow_pos hα0 hg
  have hfg_fin := (hasFiniteRenyiEntropy_conv hα hf hg).1
  have hIfg0_pos : 0 < Ifg0 := renyiNormPow_pos hα0 hfg_fin
  have hF_eq : ∀ (u v : Density d),
      HasFiniteRenyiEntropy α u → HasFiniteRenyiEntropy α v →
      repiRatio α β u v = F (renyiNormPow α u, renyiNormPow α v, renyiNormPow α (convDensityD u v)) := by
    intro u v hu hv
    have huv := (hasFiniteRenyiEntropy_conv hα hu hv).1
    unfold repiRatio; dsimp only [F, pExp]
    rw [renyiPower_eq_rpow hd hα hu, renyiPower_eq_rpow hd hα hv, renyiPower_eq_rpow hd hα huv]
    have hexp : -(2 / ((d : ℝ) * (α - 1))) = -2 / ((d : ℝ) * (α - 1)) := by ring
    rw [hexp]
  have hF_cont : ContinuousAt F (If0, Ig0, Ifg0) := by
    have h1 : ContinuousAt (fun t : ℝ × ℝ × ℝ => t.1 ^ pExp) (If0, Ig0, Ifg0) :=
      (continuous_fst.continuousAt).rpow_const (Or.inl hIf0_pos.ne')
    have h2 : ContinuousAt (fun t : ℝ × ℝ × ℝ => t.2.1 ^ pExp) (If0, Ig0, Ifg0) :=
      ((continuous_fst.comp continuous_snd).continuousAt).rpow_const (Or.inl hIg0_pos.ne')
    have h3 : ContinuousAt (fun t : ℝ × ℝ × ℝ => t.2.2 ^ pExp) (If0, Ig0, Ifg0) :=
      ((continuous_snd.comp continuous_snd).continuousAt).rpow_const (Or.inl hIfg0_pos.ne')
    have hpm : ContinuousAt (fun t : ℝ × ℝ × ℝ => powerMean β (t.1 ^ pExp) (t.2.1 ^ pExp)) (If0, Ig0, Ifg0) := by
      unfold powerMean
      have h1p : ContinuousAt (fun t : ℝ × ℝ × ℝ => (t.1 ^ pExp) ^ β) (If0, Ig0, Ifg0) :=
        h1.rpow_const (Or.inl (Real.rpow_pos_of_pos hIf0_pos _).ne')
      have h2p : ContinuousAt (fun t : ℝ × ℝ × ℝ => (t.2.1 ^ pExp) ^ β) (If0, Ig0, Ifg0) :=
        h2.rpow_const (Or.inl (Real.rpow_pos_of_pos hIg0_pos _).ne')
      have hsum_pos : 0 < (If0 ^ pExp) ^ β + (Ig0 ^ pExp) ^ β :=
        add_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hIf0_pos _) _)
                (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hIg0_pos _) _)
      exact (h1p.add h2p).rpow_const (Or.inl hsum_pos.ne')
    have hden_pos : 0 < powerMean β (If0 ^ pExp) (Ig0 ^ pExp) :=
      powerMean_pos (Real.rpow_pos_of_pos hIf0_pos _) (Real.rpow_pos_of_pos hIg0_pos _)
    exact h3.div hpm hden_pos.ne'
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hF_cont ε hε
  -- By continuity of `t ↦ t^α` at `If0^(1/α)`, `Ig0^(1/α)`, `Ifg0^(1/α)`, pick `τ > 0` so that
  -- `|a - x^(1/α)| < τ ⇒ |a^α - x| < δ` for `x ∈ {If0, Ig0, Ifg0}`!
  have hpow_cont : ∀ x : ℝ, 0 < x → ∃ τ > 0, ∀ a : ℝ, 0 ≤ a → |a - x ^ (1 / α)| < τ → |a ^ α - x| < δ := by
    intro x hx
    have hc : ContinuousAt (fun a : ℝ => a ^ α) (x ^ (1 / α)) :=
      continuousAt_id.rpow_const (Or.inl (Real.rpow_pos_of_pos hx _).ne')
    obtain ⟨τ, hτ_pos, hτ⟩ := Metric.continuousAt_iff.mp hc δ hδ_pos
    refine ⟨τ, hτ_pos, fun a _ ha => ?_⟩
    have h1 := hτ (by simpa [Real.dist_eq] using ha)
    rw [Real.dist_eq, ← Real.rpow_mul hx.le, one_div_mul_cancel hα0.ne', Real.rpow_one] at h1
    exact h1
  obtain ⟨τ1, hτ1_pos, hτ1⟩ := hpow_cont If0 hIf0_pos
  obtain ⟨τ2, hτ2_pos, hτ2⟩ := hpow_cont Ig0 hIg0_pos
  obtain ⟨τ3, hτ3_pos, hτ3⟩ := hpow_cont Ifg0 hIfg0_pos
  set τ := min (min τ1 τ2) τ3
  have hτ_pos : 0 < τ := lt_min (lt_min hτ1_pos hτ2_pos) hτ3_pos
  -- Pick `η > 0` small enough that if `‖u_lip - u‖_1 < η` and `(∫ |u_lip - u|^α)^(1/α) < η` for `u ∈ {f, g}`,
  -- then `|‖f_lip‖_α - ‖f‖_α| < τ`, `|‖g_lip‖_α - ‖g‖_α| < τ`, and `|‖f_lip * g_lip‖_α - ‖f * g‖_α| < τ`!
  set M_f := If0 ^ (1 / α) + 1
  set M_g := Ig0 ^ (1 / α) + 1
  have hMf_pos : 0 < M_f := by positivity
  have hMg_pos : 0 < M_g := by positivity
  set s_tol := min (min (τ / (2 * (M_f + M_g + 2))) (1 / 2)) (τ / 2)
  have hs_pos : 0 < s_tol := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  set η := min s_tol (s_tol ^ α)
  have hη_pos : 0 < η := lt_min hs_pos (Real.rpow_pos_of_pos hs_pos α)
  obtain ⟨Lf, Mf, Rf, f_lip, hLf, hMf, hRf, hf_good, hf_lip_fin, hf_L1, hf_Lα⟩ :=
    exists_goodLip_approx_density hα f hf hη_pos
  obtain ⟨Lg, Mg, Rg, g_lip, hLg, hMg, hRg, hg_good, hg_lip_fin, hg_L1, hg_Lα⟩ :=
    exists_goodLip_approx_density hα g hg hη_pos
  -- Helper: `L^α` triangle inequality `|(∫ u^α)^(1/α) - (∫ v^α)^(1/α)| ≤ (∫ |u - v|^α)^(1/α)`!
  have hLp_tri : ∀ (u v : (Fin d → ℝ) → ℝ),
      AEStronglyMeasurable u volume → AEStronglyMeasurable v volume →
      (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ v x) →
      Integrable (fun x => (u x) ^ α) volume → Integrable (fun x => (v x) ^ α) volume →
      |(∫ x, (u x) ^ α) ^ (1 / α) - (∫ x, (v x) ^ α) ^ (1 / α)| ≤ (∫ x, |u x - v x| ^ α) ^ (1 / α) := by
    intro u v hum hvm hunn hvnn huint hvint
    have hnorm_eq : ∀ (w : (Fin d → ℝ) → ℝ), AEStronglyMeasurable w volume →
        Integrable (fun x => |w x| ^ α) volume →
        (eLpNorm w (ENNReal.ofReal α) volume).toReal = (∫ x, |w x| ^ α) ^ (1 / α) := fun w hwm hwint => by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top hwm,
        ENNReal.toReal_ofReal hα0.le]
      have heq : (∫⁻ x, ‖w x‖ₑ ^ α) = ∫⁻ x, ENNReal.ofReal (|w x| ^ α) :=
        lintegral_congr fun x => by rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα0.le]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hwint (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) α),
        ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) α) (by positivity),
        ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) α) _)]
    have hdiff_int : Integrable (fun x => |u x - v x| ^ α) volume := by
      refine ((huint.add hvint).const_mul (2 ^ α)).mono'
        ((hum.sub hvm).norm.aemeasurable.pow_const α).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
      have h1 : |u x - v x| ≤ u x + v x := by
        have := abs_sub (u x) (v x); rwa [abs_of_nonneg (hunn x), abs_of_nonneg (hvnn x)] at this
      have h2 : u x + v x ≤ 2 * max (u x) (v x) := by linarith [le_max_left (u x) (v x), le_max_right (u x) (v x)]
      calc |u x - v x| ^ α ≤ (2 * max (u x) (v x)) ^ α := Real.rpow_le_rpow (abs_nonneg _) (h1.trans h2) hα0.le
        _ = 2 ^ α * (max (u x) (v x)) ^ α := Real.mul_rpow (by norm_num) (le_max_of_le_left (hunn x))
        _ ≤ 2 ^ α * ((u x) ^ α + (v x) ^ α) := mul_le_mul_of_nonneg_left (by
            rcases le_total (u x) (v x) with h | h
            · rw [max_eq_right h]; linarith [Real.rpow_nonneg (hunn x) α]
            · rw [max_eq_left h]; linarith [Real.rpow_nonneg (hvnn x) α]) (Real.rpow_nonneg (by norm_num) α)
    have huint_abs : Integrable (fun x => |u x| ^ α) volume := by
      simpa [abs_of_nonneg (hunn _)] using huint
    have hvint_abs : Integrable (fun x => |v x| ^ α) volume := by
      simpa [abs_of_nonneg (hvnn _)] using hvint
    have hu_fin : eLpNorm u (ENNReal.ofReal α) volume ≠ ⊤ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top hum,
        ENNReal.toReal_ofReal hα0.le]
      have heq : (∫⁻ x, ‖u x‖ₑ ^ α) = ∫⁻ x, ENNReal.ofReal (|u x| ^ α) :=
        lintegral_congr fun x => by rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα0.le]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal huint_abs (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) α)]
      exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne
    have hv_fin : eLpNorm v (ENNReal.ofReal α) volume ≠ ⊤ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top hvm,
        ENNReal.toReal_ofReal hα0.le]
      have heq : (∫⁻ x, ‖v x‖ₑ ^ α) = ∫⁻ x, ENNReal.ofReal (|v x| ^ α) :=
        lintegral_congr fun x => by rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα0.le]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hvint_abs (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) α)]
      exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne
    have hdiff_fin : eLpNorm (u - v) (ENNReal.ofReal α) volume ≠ ⊤ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top (hum.sub hvm),
        ENNReal.toReal_ofReal hα0.le]
      have heq : (∫⁻ x, ‖(u - v) x‖ₑ ^ α) = ∫⁻ x, ENNReal.ofReal (|u x - v x| ^ α) :=
        lintegral_congr fun x => by rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα0.le]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hdiff_int (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) α)]
      exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne
    have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal α := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hα.le
    have htri1 : eLpNorm u (ENNReal.ofReal α) volume ≤
        eLpNorm v (ENNReal.ofReal α) volume + eLpNorm (u - v) (ENNReal.ofReal α) volume := by
      have heq : u = v + (u - v) := by funext x; simp
      conv_lhs => rw [heq]
      exact eLpNorm_add_le (f := v) (g := u - v) h1le
    have htri2 : eLpNorm v (ENNReal.ofReal α) volume ≤
        eLpNorm u (ENNReal.ofReal α) volume + eLpNorm (u - v) (ENNReal.ofReal α) volume := by
      have heq : v = u + (v - u) := by funext x; simp
      have hneg : eLpNorm (v - u) (ENNReal.ofReal α) volume = eLpNorm (u - v) (ENNReal.ofReal α) volume := by
        rw [show v - u = -(u - v) by funext x; simp, eLpNorm_neg]
      rw [← hneg]
      conv_lhs => rw [heq]
      exact eLpNorm_add_le (f := u) (g := v - u) h1le
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hv_fin, hdiff_fin⟩) htri1
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu_fin, hdiff_fin⟩) htri2
    rw [ENNReal.toReal_add hv_fin hdiff_fin] at h1
    rw [ENNReal.toReal_add hu_fin hdiff_fin] at h2
    rw [hnorm_eq u hum huint_abs, hnorm_eq v hvm hvint_abs, hnorm_eq (u - v) (hum.sub hvm) hdiff_int] at h1 h2
    simp only [abs_of_nonneg (hunn _), abs_of_nonneg (hvnn _), Pi.sub_apply] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Helper: `L^α` bound on `‖f_lip * g_lip - f * g‖_α` via `young_L1_Lalpha_ennreal`!
  have hconv_diff : (∫ z : Fin d → ℝ, |(convDensityD f_lip g_lip).pdf z - (convDensityD f g).pdf z| ^ α) ^ (1 / α) ≤
      (∫ x, |f_lip.pdf x - f.pdf x|) * (renyiNormPow α g_lip) ^ (1 / α) +
      (∫ x, |g_lip.pdf x - g.pdf x|) * (renyiNormPow α f) ^ (1 / α) := by
    let a1 : (Fin d → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal |f_lip.pdf x - f.pdf x|
    let b1 : (Fin d → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (g_lip.pdf x)
    let a2 : (Fin d → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal |g_lip.pdf x - g.pdf x|
    let b2 : (Fin d → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (f.pdf x)
    have ha1_m : AEMeasurable a1 volume := (hf_good.meas.aestronglyMeasurable.sub f.integrable.aestronglyMeasurable).norm.aemeasurable.ennreal_ofReal
    have hb1_m : AEMeasurable b1 volume := hg_good.meas.ennreal_ofReal.aemeasurable
    have ha2_m : AEMeasurable a2 volume := (hg_good.meas.aestronglyMeasurable.sub g.integrable.aestronglyMeasurable).norm.aemeasurable.ennreal_ofReal
    have hb2_m : AEMeasurable b2 volume := f.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hy1 := young_L1_Lalpha_ennreal hα ha1_m hb1_m
    have hy2 := young_L1_Lalpha_ennreal hα ha2_m hb2_m
    -- A.e. in `z`, `y ↦ f.pdf y * g.pdf (z - y)` and `y ↦ f_lip.pdf y * g_lip.pdf (z - y)` are integrable!
    have hprod_int : ∀ (u v : Density d), ∀ᵐ z ∂volume, Integrable (fun y : Fin d → ℝ => u.pdf y * v.pdf (z - y)) volume := by
      intro u v
      have hbase : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => u.pdf p.2 * v.pdf p.1) (volume.prod volume) := by
        simpa [mul_comm] using v.integrable.mul_prod u.integrable
      have hI : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => u.pdf p.2 * v.pdf (p.1 - p.2)) (volume.prod volume) :=
        ((measurePreserving_shearSub d).integrable_comp_emb (shearSubEquiv d).measurableEmbedding).mpr hbase
      exact hI.prod_right_ae
    have hae_fg := hprod_int f g
    have hae_lip := hprod_int f_lip g_lip
    -- A.e. in `z`: `ENNReal.ofReal |(f_lip*g_lip) z - (f*g) z| ≤ (∫⁻ y, a1 y * b1 (z - y)) + (∫⁻ y, a2 y * b2 (z - y))`!
    have hpt_ae : ∀ᵐ z ∂volume,
        ENNReal.ofReal |(convDensityD f_lip g_lip).pdf z - (convDensityD f g).pdf z| ≤
          (∫⁻ y : Fin d → ℝ, a1 y * b1 (z - y)) + (∫⁻ y : Fin d → ℝ, a2 y * b2 (z - y)) := by
      filter_upwards [hae_fg, hae_lip] with z hfg_z hlip_z
      change ENNReal.ofReal |(∫ y, f_lip.pdf y * g_lip.pdf (z - y)) - ∫ y, f.pdf y * g.pdf (z - y)| ≤ _
      rw [← integral_sub hlip_z hfg_z]
      have h1 : ENNReal.ofReal |∫ y, (f_lip.pdf y * g_lip.pdf (z - y) - f.pdf y * g.pdf (z - y))| ≤
          ∫⁻ y, ENNReal.ofReal |f_lip.pdf y * g_lip.pdf (z - y) - f.pdf y * g.pdf (z - y)| := by
        calc ENNReal.ofReal |∫ y, (f_lip.pdf y * g_lip.pdf (z - y) - f.pdf y * g.pdf (z - y))|
            ≤ ENNReal.ofReal (∫ y, |f_lip.pdf y * g_lip.pdf (z - y) - f.pdf y * g.pdf (z - y)|) :=
              ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
          _ = ∫⁻ y, ENNReal.ofReal |f_lip.pdf y * g_lip.pdf (z - y) - f.pdf y * g.pdf (z - y)| :=
              ofReal_integral_eq_lintegral_ofReal (hlip_z.sub hfg_z).abs (Eventually.of_forall fun _ => abs_nonneg _)
      have h2 : ∀ y : Fin d → ℝ,
          ENNReal.ofReal |f_lip.pdf y * g_lip.pdf (z - y) - f.pdf y * g.pdf (z - y)| ≤
            a1 y * b1 (z - y) + a2 (z - y) * b2 y := fun y => by
        have htri : |f_lip.pdf y * g_lip.pdf (z - y) - f.pdf y * g.pdf (z - y)| ≤
            |f_lip.pdf y - f.pdf y| * g_lip.pdf (z - y) + |g_lip.pdf (z - y) - g.pdf (z - y)| * f.pdf y := by
          have heq : f_lip.pdf y * g_lip.pdf (z - y) - f.pdf y * g.pdf (z - y) =
              (f_lip.pdf y - f.pdf y) * g_lip.pdf (z - y) + (g_lip.pdf (z - y) - g.pdf (z - y)) * f.pdf y := by ring
          rw [heq]
          calc |(f_lip.pdf y - f.pdf y) * g_lip.pdf (z - y) + (g_lip.pdf (z - y) - g.pdf (z - y)) * f.pdf y|
              ≤ |(f_lip.pdf y - f.pdf y) * g_lip.pdf (z - y)| + |(g_lip.pdf (z - y) - g.pdf (z - y)) * f.pdf y| :=
                abs_add_le _ _
            _ = |f_lip.pdf y - f.pdf y| * g_lip.pdf (z - y) + |g_lip.pdf (z - y) - g.pdf (z - y)| * f.pdf y := by
                rw [abs_mul, abs_mul, abs_of_nonneg (g_lip.nonneg _), abs_of_nonneg (f.nonneg _)]
        calc ENNReal.ofReal |f_lip.pdf y * g_lip.pdf (z - y) - f.pdf y * g.pdf (z - y)|
            ≤ ENNReal.ofReal (|f_lip.pdf y - f.pdf y| * g_lip.pdf (z - y) + |g_lip.pdf (z - y) - g.pdf (z - y)| * f.pdf y) :=
              ENNReal.ofReal_le_ofReal htri
          _ = a1 y * b1 (z - y) + a2 (z - y) * b2 y := by
              rw [ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (g_lip.nonneg _)) (mul_nonneg (abs_nonneg _) (f.nonneg _)),
                ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _)]
      have h3 : (∫⁻ y, a2 (z - y) * b2 y) = ∫⁻ y, a2 y * b2 (z - y) := by
        have hmp := Measure.measurePreserving_sub_left volume z
        have heq := hmp.lintegral_comp_emb (MeasurableEquiv.subLeft z).measurableEmbedding (fun y => a2 y * b2 (z - y))
        simpa [sub_sub_cancel] using heq
      calc ENNReal.ofReal |∫ y, (f_lip.pdf y * g_lip.pdf (z - y) - f.pdf y * g.pdf (z - y))|
          ≤ ∫⁻ y, (a1 y * b1 (z - y) + a2 (z - y) * b2 y) := h1.trans (lintegral_mono h2)
        _ = (∫⁻ y, a1 y * b1 (z - y)) + ∫⁻ y, a2 (z - y) * b2 y := by
            refine lintegral_add_left' ?_ _
            exact ha1_m.mul (hb1_m.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving)
        _ = (∫⁻ y, a1 y * b1 (z - y)) + ∫⁻ y, a2 y * b2 (z - y) := by rw [h3]
    -- Apply Minkowski in `L^α(ℝ^d, ℝ≥0∞)` (`ENNReal.lintegral_Lp_add_le`) + `hy1`, `hy2`!
    let G1 : (Fin d → ℝ) → ℝ≥0∞ := fun z => ∫⁻ y : Fin d → ℝ, a1 y * b1 (z - y)
    let G2 : (Fin d → ℝ) → ℝ≥0∞ := fun z => ∫⁻ y : Fin d → ℝ, a2 y * b2 (z - y)
    have hG1_m : AEMeasurable G1 volume := by
      let a1' := ha1_m.mk a1
      let b1' := hb1_m.mk b1
      have hG1_eq : G1 = fun z => ∫⁻ y, a1' y * b1' (z - y) := by
        funext z
        have hb_z : (fun y => b1 (z - y)) =ᵐ[volume] fun y => b1' (z - y) :=
          MeasureTheory.QuasiMeasurePreserving.ae_eq_comp (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving hb1_m.ae_eq_mk
        exact lintegral_congr_ae ((ha1_m.ae_eq_mk.and hb_z).mono fun y ⟨h1, h2⟩ => by dsimp only at h2 ⊢; rw [h1, h2])
      rw [hG1_eq]
      exact ((ha1_m.measurable_mk.comp measurable_snd).mul (hb1_m.measurable_mk.comp (measurable_fst.sub measurable_snd))).lintegral_prod_right'.aemeasurable
    have hG2_m : AEMeasurable G2 volume := by
      let a2' := ha2_m.mk a2
      let b2' := hb2_m.mk b2
      have hG2_eq : G2 = fun z => ∫⁻ y, a2' y * b2' (z - y) := by
        funext z
        have hb_z : (fun y => b2 (z - y)) =ᵐ[volume] fun y => b2' (z - y) :=
          MeasureTheory.QuasiMeasurePreserving.ae_eq_comp (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving hb2_m.ae_eq_mk
        exact lintegral_congr_ae ((ha2_m.ae_eq_mk.and hb_z).mono fun y ⟨h1, h2⟩ => by dsimp only at h2 ⊢; rw [h1, h2])
      rw [hG2_eq]
      exact ((ha2_m.measurable_mk.comp measurable_snd).mul (hb2_m.measurable_mk.comp (measurable_fst.sub measurable_snd))).lintegral_prod_right'.aemeasurable
    have hmink := ENNReal.lintegral_Lp_add_le hG1_m hG2_m hα.le
    have hLHS_le : (∫⁻ z, (ENNReal.ofReal |(convDensityD f_lip g_lip).pdf z - (convDensityD f g).pdf z|) ^ α) ^ (1 / α) ≤
        (∫⁻ z, G1 z ^ α) ^ (1 / α) + (∫⁻ z, G2 z ^ α) ^ (1 / α) := by
      calc (∫⁻ z, (ENNReal.ofReal |(convDensityD f_lip g_lip).pdf z - (convDensityD f g).pdf z|) ^ α) ^ (1 / α)
          ≤ (∫⁻ z, (G1 z + G2 z) ^ α) ^ (1 / α) :=
            ENNReal.rpow_le_rpow (lintegral_mono_ae (hpt_ae.mono fun z hz => ENNReal.rpow_le_rpow hz hα0.le)) (by positivity)
        _ ≤ _ := hmink
    -- Evaluate `(∫⁻ G1^α)^(1/α) ≤ ENNReal.ofReal (‖f_lip - f‖_1 * ‖g_lip‖_α)` and similarly for `G2`:
    have hG1_le : (∫⁻ z, G1 z ^ α) ^ (1 / α) ≤
        ENNReal.ofReal ((∫ x, |f_lip.pdf x - f.pdf x|) * (renyiNormPow α g_lip) ^ (1 / α)) := by
      have ha1_val : (∫⁻ y, a1 y) = ENNReal.ofReal (∫ x, |f_lip.pdf x - f.pdf x|) :=
        (ofReal_integral_eq_lintegral_ofReal (f_lip.integrable.sub f.integrable).abs (Eventually.of_forall fun _ => abs_nonneg _)).symm
      have hb1_val : (∫⁻ x, b1 x ^ α) = ENNReal.ofReal (renyiNormPow α g_lip) := by
        have heq : (fun x => b1 x ^ α) = fun x => ENNReal.ofReal ((g_lip.pdf x) ^ α) := by
          funext x; exact ENNReal.ofReal_rpow_of_nonneg (g_lip.nonneg x) hα0.le
        rw [heq]
        exact (ofReal_integral_eq_lintegral_ofReal hg_lip_fin (Eventually.of_forall fun x => Real.rpow_nonneg (g_lip.nonneg x) α)).symm
      calc (∫⁻ z, G1 z ^ α) ^ (1 / α)
          ≤ ((∫⁻ y, a1 y) ^ α * ∫⁻ x, b1 x ^ α) ^ (1 / α) := ENNReal.rpow_le_rpow hy1 (by positivity)
        _ = (∫⁻ y, a1 y) * (∫⁻ x, b1 x ^ α) ^ (1 / α) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hα0.ne', ENNReal.rpow_one]
        _ = ENNReal.ofReal ((∫ x, |f_lip.pdf x - f.pdf x|) * (renyiNormPow α g_lip) ^ (1 / α)) := by
            rw [ha1_val, hb1_val, ENNReal.ofReal_mul (integral_nonneg fun _ => abs_nonneg _),
              ENNReal.ofReal_rpow_of_nonneg (renyiNormPow_nonneg α g_lip) (by positivity)]
    have hG2_le : (∫⁻ z, G2 z ^ α) ^ (1 / α) ≤
        ENNReal.ofReal ((∫ x, |g_lip.pdf x - g.pdf x|) * (renyiNormPow α f) ^ (1 / α)) := by
      have ha2_val : (∫⁻ y, a2 y) = ENNReal.ofReal (∫ x, |g_lip.pdf x - g.pdf x|) :=
        (ofReal_integral_eq_lintegral_ofReal (g_lip.integrable.sub g.integrable).abs (Eventually.of_forall fun _ => abs_nonneg _)).symm
      have hb2_val : (∫⁻ x, b2 x ^ α) = ENNReal.ofReal (renyiNormPow α f) := by
        have heq : (fun x => b2 x ^ α) = fun x => ENNReal.ofReal ((f.pdf x) ^ α) := by
          funext x; exact ENNReal.ofReal_rpow_of_nonneg (f.nonneg x) hα0.le
        rw [heq]
        exact (ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun x => Real.rpow_nonneg (f.nonneg x) α)).symm
      calc (∫⁻ z, G2 z ^ α) ^ (1 / α)
          ≤ ((∫⁻ y, a2 y) ^ α * ∫⁻ x, b2 x ^ α) ^ (1 / α) := ENNReal.rpow_le_rpow hy2 (by positivity)
        _ = (∫⁻ y, a2 y) * (∫⁻ x, b2 x ^ α) ^ (1 / α) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hα0.ne', ENNReal.rpow_one]
        _ = ENNReal.ofReal ((∫ x, |g_lip.pdf x - g.pdf x|) * (renyiNormPow α f) ^ (1 / α)) := by
            rw [ha2_val, hb2_val, ENNReal.ofReal_mul (integral_nonneg fun _ => abs_nonneg _),
              ENNReal.ofReal_rpow_of_nonneg (renyiNormPow_nonneg α f) (by positivity)]
    have hcomb_enn : (∫⁻ z, (ENNReal.ofReal |(convDensityD f_lip g_lip).pdf z - (convDensityD f g).pdf z|) ^ α) ^ (1 / α) ≤
        ENNReal.ofReal ((∫ x, |f_lip.pdf x - f.pdf x|) * (renyiNormPow α g_lip) ^ (1 / α) +
                        (∫ x, |g_lip.pdf x - g.pdf x|) * (renyiNormPow α f) ^ (1 / α)) := by
      rw [ENNReal.ofReal_add (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (Real.rpow_nonneg (renyiNormPow_nonneg α g_lip) _))
        (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (Real.rpow_nonneg (renyiNormPow_nonneg α f) _))]
      exact hLHS_le.trans (add_le_add hG1_le hG2_le)
    -- Convert back to `ℝ`!
    have hfg_lip_fin := (hasFiniteRenyiEntropy_conv hα hf_lip_fin hg_lip_fin).1
    have hdiff_conv_int : Integrable (fun z => |(convDensityD f_lip g_lip).pdf z - (convDensityD f g).pdf z| ^ α) volume := by
      refine ((hfg_lip_fin.add hfg_fin).const_mul (2 ^ α)).mono'
        (((convDensityD f_lip g_lip).integrable.aestronglyMeasurable.sub (convDensityD f g).integrable.aestronglyMeasurable).norm.aemeasurable.pow_const α).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
      have h1 : |(convDensityD f_lip g_lip).pdf z - (convDensityD f g).pdf z| ≤
          (convDensityD f_lip g_lip).pdf z + (convDensityD f g).pdf z := by
        have := abs_sub ((convDensityD f_lip g_lip).pdf z) ((convDensityD f g).pdf z)
        rwa [abs_of_nonneg ((convDensityD f_lip g_lip).nonneg z), abs_of_nonneg ((convDensityD f g).nonneg z)] at this
      have h2 : (convDensityD f_lip g_lip).pdf z + (convDensityD f g).pdf z ≤
          2 * max ((convDensityD f_lip g_lip).pdf z) ((convDensityD f g).pdf z) := by
        linarith [le_max_left ((convDensityD f_lip g_lip).pdf z) ((convDensityD f g).pdf z),
                  le_max_right ((convDensityD f_lip g_lip).pdf z) ((convDensityD f g).pdf z)]
      calc _ ≤ (2 * max ((convDensityD f_lip g_lip).pdf z) ((convDensityD f g).pdf z)) ^ α :=
            Real.rpow_le_rpow (abs_nonneg _) (h1.trans h2) hα0.le
        _ = 2 ^ α * (max _ _) ^ α := Real.mul_rpow (by norm_num) (le_max_of_le_left ((convDensityD f_lip g_lip).nonneg z))
        _ ≤ 2 ^ α * (((convDensityD f_lip g_lip).pdf z) ^ α + ((convDensityD f g).pdf z) ^ α) :=
            mul_le_mul_of_nonneg_left (by
              rcases le_total ((convDensityD f_lip g_lip).pdf z) ((convDensityD f g).pdf z) with h | h
              · rw [max_eq_right h]; linarith [Real.rpow_nonneg ((convDensityD f_lip g_lip).nonneg z) α]
              · rw [max_eq_left h]; linarith [Real.rpow_nonneg ((convDensityD f g).nonneg z) α])
              (Real.rpow_nonneg (by norm_num) α)
    have hLHS_eq : (∫⁻ z, (ENNReal.ofReal |(convDensityD f_lip g_lip).pdf z - (convDensityD f g).pdf z|) ^ α) ^ (1 / α) =
        ENNReal.ofReal ((∫ z, |(convDensityD f_lip g_lip).pdf z - (convDensityD f g).pdf z| ^ α) ^ (1 / α)) := by
      have heq : (fun z => (ENNReal.ofReal |(convDensityD f_lip g_lip).pdf z - (convDensityD f g).pdf z|) ^ α) =
          fun z => ENNReal.ofReal (|(convDensityD f_lip g_lip).pdf z - (convDensityD f g).pdf z| ^ α) := by
        funext z; exact ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα0.le
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hdiff_conv_int (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) α),
        ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) α) (by positivity)]
    rw [hLHS_eq] at hcomb_enn
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
      (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (g_lip.nonneg x) α) _))
      (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (f.nonneg x) α) _)))).mp hcomb_enn
  -- Now verify `|If_lip - If0| < δ`, `|Ig_lip - Ig0| < δ`, `|Ifg_lip - Ifg0| < δ`!
  have hη_le_s : η ≤ s_tol := min_le_left _ _
  have hη_le_sα : η ≤ s_tol ^ α := min_le_right _ _
  have hf_Lα_root : (∫ x, |f_lip.pdf x - f.pdf x| ^ α) ^ (1 / α) < s_tol := by
    have h1 := Real.rpow_lt_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) α)
      (lt_of_lt_of_le hf_Lα hη_le_sα) (by positivity : 0 < 1 / α)
    rwa [← Real.rpow_mul hs_pos.le, mul_one_div_cancel hα0.ne', Real.rpow_one] at h1
  have hg_Lα_root : (∫ x, |g_lip.pdf x - g.pdf x| ^ α) ^ (1 / α) < s_tol := by
    have h1 := Real.rpow_lt_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) α)
      (lt_of_lt_of_le hg_Lα hη_le_sα) (by positivity : 0 < 1 / α)
    rwa [← Real.rpow_mul hs_pos.le, mul_one_div_cancel hα0.ne', Real.rpow_one] at h1
  have hs_le_τ : s_tol ≤ τ / 2 := min_le_right _ _
  have hs_le_half : s_tol ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hs_le_div : s_tol ≤ τ / (2 * (M_f + M_g + 2)) := (min_le_left _ _).trans (min_le_left _ _)
  have hdist_f_root : |(renyiNormPow α f_lip) ^ (1 / α) - If0 ^ (1 / α)| < τ1 := by
    have h1 := hLp_tri f_lip.pdf f.pdf f_lip.integrable.aestronglyMeasurable f.integrable.aestronglyMeasurable
      f_lip.nonneg f.nonneg hf_lip_fin hf
    have hτ1_le : τ ≤ τ1 := (min_le_left _ _).trans (min_le_left _ _)
    change |(∫ x, f_lip.pdf x ^ α) ^ (1 / α) - (∫ x, f.pdf x ^ α) ^ (1 / α)| < τ1
    linarith
  have hdist_g_root : |(renyiNormPow α g_lip) ^ (1 / α) - Ig0 ^ (1 / α)| < τ2 := by
    have h1 := hLp_tri g_lip.pdf g.pdf g_lip.integrable.aestronglyMeasurable g.integrable.aestronglyMeasurable
      g_lip.nonneg g.nonneg hg_lip_fin hg
    have hτ2_le : τ ≤ τ2 := (min_le_left _ _).trans (min_le_right _ _)
    change |(∫ x, g_lip.pdf x ^ α) ^ (1 / α) - (∫ x, g.pdf x ^ α) ^ (1 / α)| < τ2
    linarith
  have hglip_le_Mg : (renyiNormPow α g_lip) ^ (1 / α) ≤ M_g := by
    have h1 := hLp_tri g_lip.pdf g.pdf g_lip.integrable.aestronglyMeasurable g.integrable.aestronglyMeasurable
      g_lip.nonneg g.nonneg hg_lip_fin hg
    dsimp only [M_g, Ig0, renyiNormPow]; linarith [(abs_le.mp h1).2]
  have hdist_fg_root : |(renyiNormPow α (convDensityD f_lip g_lip)) ^ (1 / α) - Ifg0 ^ (1 / α)| < τ3 := by
    have hfg_lip_fin := (hasFiniteRenyiEntropy_conv hα hf_lip_fin hg_lip_fin).1
    have h1 := hLp_tri (convDensityD f_lip g_lip).pdf (convDensityD f g).pdf
      (convDensityD f_lip g_lip).integrable.aestronglyMeasurable (convDensityD f g).integrable.aestronglyMeasurable
      (convDensityD f_lip g_lip).nonneg (convDensityD f g).nonneg hfg_lip_fin hfg_fin
    have h2 : (∫ x, |f_lip.pdf x - f.pdf x|) * (renyiNormPow α g_lip) ^ (1 / α) ≤ s_tol * M_g :=
      mul_le_mul (hf_L1.le.trans hη_le_s) hglip_le_Mg
        (Real.rpow_nonneg (renyiNormPow_nonneg α g_lip) _) hs_pos.le
    have h3 : (∫ x, |g_lip.pdf x - g.pdf x|) * If0 ^ (1 / α) ≤ s_tol * M_f :=
      mul_le_mul (hg_L1.le.trans hη_le_s) (by dsimp only [M_f]; linarith)
        (Real.rpow_nonneg hIf0_pos.le _) hs_pos.le
    have h4 : s_tol * (M_f + M_g) < τ := by
      have hmul := mul_le_mul_of_nonneg_right hs_le_div (show 0 ≤ M_f + M_g + 2 by positivity)
      have heq : τ / (2 * (M_f + M_g + 2)) * (M_f + M_g + 2) = τ / 2 := by
        field_simp [show (M_f + M_g + 2 : ℝ) ≠ 0 by positivity]
      rw [heq] at hmul
      nlinarith
    have hτ3_le : τ ≤ τ3 := min_le_right _ _
    change |(∫ z, (convDensityD f_lip g_lip).pdf z ^ α) ^ (1 / α) - (∫ z, (convDensityD f g).pdf z ^ α) ^ (1 / α)| < τ3
    linarith [hconv_diff]
  have hdist_f : |renyiNormPow α f_lip - If0| < δ := by
    have h := hτ1 ((renyiNormPow α f_lip) ^ (1 / α)) (Real.rpow_nonneg (renyiNormPow_pos hα0 hf_lip_fin).le _) hdist_f_root
    rwa [← Real.rpow_mul (renyiNormPow_pos hα0 hf_lip_fin).le, one_div_mul_cancel hα0.ne', Real.rpow_one] at h
  have hdist_g : |renyiNormPow α g_lip - Ig0| < δ := by
    have h := hτ2 ((renyiNormPow α g_lip) ^ (1 / α)) (Real.rpow_nonneg (renyiNormPow_pos hα0 hg_lip_fin).le _) hdist_g_root
    rwa [← Real.rpow_mul (renyiNormPow_pos hα0 hg_lip_fin).le, one_div_mul_cancel hα0.ne', Real.rpow_one] at h
  have hdist_fg : |renyiNormPow α (convDensityD f_lip g_lip) - Ifg0| < δ := by
    have hfg_lip_fin := (hasFiniteRenyiEntropy_conv hα hf_lip_fin hg_lip_fin).1
    have h := hτ3 ((renyiNormPow α (convDensityD f_lip g_lip)) ^ (1 / α))
      (Real.rpow_nonneg (renyiNormPow_pos hα0 hfg_lip_fin).le _) hdist_fg_root
    rwa [← Real.rpow_mul (renyiNormPow_pos hα0 hfg_lip_fin).le, one_div_mul_cancel hα0.ne', Real.rpow_one] at h
  have hlip_ratio_le : repiRatio α β f_lip g_lip ≤ repiRatio α β f g + ε := by
    have hd_prod : dist (renyiNormPow α f_lip, renyiNormPow α g_lip, renyiNormPow α (convDensityD f_lip g_lip))
        (If0, Ig0, Ifg0) < δ := by
      simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
      exact ⟨hdist_f, hdist_g, hdist_fg⟩
    have hF_close := hδ hd_prod
    rw [Real.dist_eq, ← hF_eq f_lip g_lip hf_lip_fin hg_lip_fin, ← hF_eq f g hf hg] at hF_close
    linarith [(abs_lt.mp hF_close).2]
  -- Now apply `exists_radial_from_goodLip` to `(f_lip, g_lip)` with common `(L, M, R)`!
  set L := max Lf Lg
  set M := max Mf Mg
  set R := max Rf Rg
  have hf_common : IsGoodLip L M R f_lip.pdf := {
    meas := hf_good.meas, nonneg := hf_good.nonneg
    le_bound := fun x => (hf_good.le_bound x).trans (le_max_left _ _)
    supp := fun x hx => hf_good.supp x (lt_of_le_of_lt (le_max_left _ _) hx)
    lip := fun x y => (hf_good.lip x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (euclidNorm_nonneg _)) }
  have hg_common : IsGoodLip L M R g_lip.pdf := {
    meas := hg_good.meas, nonneg := hg_good.nonneg
    le_bound := fun x => (hg_good.le_bound x).trans (le_max_right _ _)
    supp := fun x hx => hg_good.supp x (lt_of_le_of_lt (le_max_right _ _) hx)
    lip := fun x y => (hg_good.lip x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (euclidNorm_nonneg _)) }
  obtain ⟨fr, gr, hfr_good, hgr_good, hfr_rad, hgr_rad, hfr_int1, hgr_int1, hfr_intα, hgr_intα, hconv_ge⟩ :=
    exists_radial_from_goodLip hd (le_max_of_le_left hLf) (le_max_of_le_left hMf.le)
      (lt_of_lt_of_le hRf (le_max_left _ _)) hα hf_common hg_common
  let f_rad : Density d := {
    pdf := fr, nonneg := hfr_good.nonneg
    integrable := integrable_of_bddSupp (le_max_of_le_left hMf.le) (lt_of_lt_of_le hRf (le_max_left _ _)).le hfr_good.toIsBddSupp
    integral_one := hfr_int1.trans f_lip.integral_one }
  let g_rad : Density d := {
    pdf := gr, nonneg := hgr_good.nonneg
    integrable := integrable_of_bddSupp (le_max_of_le_left hMf.le) (lt_of_lt_of_le hRf (le_max_left _ _)).le hgr_good.toIsBddSupp
    integral_one := hgr_int1.trans g_lip.integral_one }
  have hfr_fin : HasFiniteRenyiEntropy α f_rad :=
    integrable_of_bddSupp (Real.rpow_nonneg (le_max_of_le_left hMf.le) α) (lt_of_lt_of_le hRf (le_max_left _ _)).le {
      meas := hfr_good.meas.pow_const α
      nonneg := fun x => Real.rpow_nonneg (hfr_good.nonneg x) α
      le_bound := fun x => Real.rpow_le_rpow (hfr_good.nonneg x) (hfr_good.le_bound x) hα0.le
      supp := fun x hx => by dsimp only [f_rad]; rw [hfr_good.supp x hx, Real.zero_rpow hα0.ne'] }
  have hgr_fin : HasFiniteRenyiEntropy α g_rad :=
    integrable_of_bddSupp (Real.rpow_nonneg (le_max_of_le_left hMf.le) α) (lt_of_lt_of_le hRf (le_max_left _ _)).le {
      meas := hgr_good.meas.pow_const α
      nonneg := fun x => Real.rpow_nonneg (hgr_good.nonneg x) α
      le_bound := fun x => Real.rpow_le_rpow (hgr_good.nonneg x) (hgr_good.le_bound x) hα0.le
      supp := fun x hx => by dsimp only [g_rad]; rw [hgr_good.supp x hx, Real.zero_rpow hα0.ne'] }
  have hratio_le : repiRatio α β f_rad g_rad ≤ repiRatio α β f_lip g_lip := by
    have hfg_lip_fin := (hasFiniteRenyiEntropy_conv hα hf_lip_fin hg_lip_fin).1
    have hfg_rad_fin := (hasFiniteRenyiEntropy_conv hα hfr_fin hgr_fin).1
    rw [hF_eq f_rad g_rad hfr_fin hgr_fin, hF_eq f_lip g_lip hf_lip_fin hg_lip_fin]
    dsimp only [F, pExp]
    have hIf_eq : renyiNormPow α f_rad = renyiNormPow α f_lip := hfr_intα
    have hIg_eq : renyiNormPow α g_rad = renyiNormPow α g_lip := hgr_intα
    rw [hIf_eq, hIg_eq]
    refine div_le_div_of_nonneg_right ?_ (powerMean_pos (Real.rpow_pos_of_pos (renyiNormPow_pos hα0 hf_lip_fin) _)
      (Real.rpow_pos_of_pos (renyiNormPow_pos hα0 hg_lip_fin) _)).le
    have hfg_lip_pos : 0 < renyiNormPow α (convDensityD f_lip g_lip) :=
      renyiNormPow_pos hα0 hfg_lip_fin
    have hp_neg : -2 / ((d : ℝ) * (α - 1)) ≤ 0 := by
      have : (0 : ℝ) < (d : ℝ) * (α - 1) := mul_pos hd_pos hα1
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) this.le
    exact Real.rpow_le_rpow_of_nonpos hfg_lip_pos hconv_ge hp_neg
  exact ⟨f_rad, g_rad, hfr_rad, hgr_rad, hfr_fin, hgr_fin, hratio_le.trans hlip_ratio_le⟩

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp
