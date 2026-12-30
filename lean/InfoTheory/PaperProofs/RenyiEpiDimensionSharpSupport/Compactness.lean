import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Rat
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.Defs
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.RadialConv
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.HighDimSharpness

/-!
# Lemma 2 (`lem:compactness`): Two-Factor Radial Compactness and Mass/Norm Restoration

Proves:
1. Uniform radial envelope `u(x) ≤ min((v_d r^d)⁻¹, D (v_d r^d)^{-1/α})` for radial nonincreasing
   densities with `‖u‖_α ≤ D`.
2. Dyadic-shell integrability `Ψ ∈ L^p(ℝ^d)` for every `p ∈ (1, α)` (no polar coordinates needed).
3. Helly's selection theorem for uniformly bounded radial nonincreasing sequences on `ℝ^d \ {0}`
   with a.e. convergence outside a countable union of spheres.
4. Ordinary Young's inequality `‖u * v‖_α ≤ ‖u‖_p ‖v‖_p` for `p = 2α / (α + 1)`.
5. Scheffé's lemma and the elementary inequality `|s - t|^α ≤ |s^α - t^α|` for `s, t ≥ 0, α > 1`.
6. **Lemma 2 (`lem_compactness`)**: Two-factor radial compactness, mass/norm restoration
   inequality with both strictness criteria, and strong `L¹ ∩ L^α` convergence in the equality case.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

open InfoTheory InfoTheory.Problems.RenyiEntropyPowerSharp

/-- Radially symmetric and nonincreasing on `ℝ^d \ {0}` (allows unboundedness at the origin). -/
def IsRadialNonincPos {d : ℕ} (u : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x y : Fin d → ℝ, 0 < euclidNorm x → euclidNorm x ≤ euclidNorm y → u y ≤ u x

lemma IsRadialNoninc.toPos {d : ℕ} {u : (Fin d → ℝ) → ℝ} (hu : IsRadialNoninc u) :
    IsRadialNonincPos u := fun x y _ hxy => hu x y hxy

/-- Pointwise radial envelope `Ψ(x) = min((v_d r^d)⁻¹, D (v_d r^d)^{-1/α})` for `r = ‖x‖₂ > 0`. -/
noncomputable def radialEnvelope (d : ℕ) (α D : ℝ) (x : Fin d → ℝ) : ℝ :=
  if euclidNorm x = 0 then 0
  else min ((ballVol d * (euclidNorm x) ^ d)⁻¹)
           (D * (ballVol d * (euclidNorm x) ^ d) ^ (-(1 / α)))

lemma radialEnvelope_nonneg (d : ℕ) (α : ℝ) {D : ℝ} (hD : 0 ≤ D) (x : Fin d → ℝ) :
    0 ≤ radialEnvelope d α D x := by
  unfold radialEnvelope
  split_ifs with h0
  · exact le_rfl
  · have hpos : 0 < euclidNorm x := lt_of_le_of_ne (euclidNorm_nonneg x) (Ne.symm h0)
    have hvol : 0 < ballVol d := ballVol_pos d
    exact le_min (by positivity) (mul_nonneg hD (Real.rpow_nonneg (by positivity) _))

lemma measurable_euclidNorm (d : ℕ) : Measurable (euclidNorm (d := d)) := by
  unfold euclidNorm euclidNormSq
  fun_prop

lemma measurable_radialEnvelope (d : ℕ) (α D : ℝ) : Measurable (radialEnvelope d α D) := by
  unfold radialEnvelope
  refine Measurable.ite (measurableSet_eq_fun (measurable_euclidNorm d) measurable_const) measurable_const ?_
  have h1 : Measurable (fun x : Fin d → ℝ => ballVol d * (euclidNorm x) ^ d) :=
    measurable_const.mul ((measurable_euclidNorm d).pow_const d)
  exact h1.inv.min (measurable_const.mul (h1.pow_const (-(1 / α))))

/-- **Envelope bound (`eq:radial-envelope`)**: every nonnegative radially symmetric nonincreasing
density `u` with `‖u‖_α ≤ D` satisfies `u(x) ≤ Ψ(x)` for all `x ≠ 0`. -/
lemma radial_envelope_bound {d : ℕ} {α D : ℝ} (hα : 1 < α) (hD : 0 < D)
    {u : Density d} (hu_rad : IsRadialNoninc u.pdf) (hu_fin : HasFiniteRenyiEntropy α u)
    (hu_norm : renyiNormPow α u ≤ D ^ α) {x : Fin d → ℝ} (hx : 0 < euclidNorm x) :
    u.pdf x ≤ radialEnvelope d α D x := by
  set r := euclidNorm x
  have hr_pos : 0 < r := hx
  have hvol_pos : 0 < ballVol d * r ^ d := mul_pos (ballVol_pos d) (pow_pos hr_pos d)
  have hball_meas : MeasurableSet (euclidBall d r) := measurableSet_euclidBall d r
  have hball_fin : volume (euclidBall d r) < ⊤ := euclidBall_measure_lt_top d hr_pos.le
  have hball_vol : (volume (euclidBall d r)).toReal = ballVol d * r ^ d := by
    rw [euclidBall_volume_scale d hr_pos, mul_comm]
  have hball_norm : ∀ y ∈ euclidBall d r, euclidNorm y ≤ r := fun y hy => by
    rw [← Real.sqrt_sq hr_pos.le]; exact Real.sqrt_le_sqrt hy
  have h1 : u.pdf x ≤ (ballVol d * r ^ d)⁻¹ := by
    have hle : (∫ _ in euclidBall d r, u.pdf x) ≤ ∫ y in euclidBall d r, u.pdf y :=
      setIntegral_mono_on (integrableOn_const (hs := hball_fin.ne)) u.integrable.integrableOn
        hball_meas fun y hy => hu_rad y x (hball_norm y hy)
    rw [setIntegral_const, smul_eq_mul, Measure.real, hball_vol] at hle
    have hle1 : (∫ y in euclidBall d r, u.pdf y) ≤ 1 := by
      calc (∫ y in euclidBall d r, u.pdf y) ≤ ∫ y, u.pdf y :=
            setIntegral_le_integral u.integrable (Eventually.of_forall u.nonneg)
        _ = 1 := u.integral_one
    have hmul : ballVol d * r ^ d * u.pdf x ≤ 1 := hle.trans hle1
    rw [inv_eq_one_div, le_div_iff₀ hvol_pos]; linarith
  have h2 : u.pdf x ≤ D * (ballVol d * r ^ d) ^ (-(1 / α)) := by
    have hα0 : 0 < α := by linarith
    have hle : (∫ _ in euclidBall d r, (u.pdf x) ^ α) ≤ ∫ y in euclidBall d r, (u.pdf y) ^ α :=
      setIntegral_mono_on (integrableOn_const (hs := hball_fin.ne)) hu_fin.integrableOn
        hball_meas fun y hy => Real.rpow_le_rpow (u.nonneg x) (hu_rad y x (hball_norm y hy)) hα0.le
    rw [setIntegral_const, smul_eq_mul, Measure.real, hball_vol] at hle
    have hleD : (∫ y in euclidBall d r, (u.pdf y) ^ α) ≤ D ^ α := by
      calc (∫ y in euclidBall d r, (u.pdf y) ^ α) ≤ ∫ y, (u.pdf y) ^ α :=
            setIntegral_le_integral hu_fin (Eventually.of_forall fun y => Real.rpow_nonneg (u.nonneg y) α)
        _ = renyiNormPow α u := rfl
        _ ≤ D ^ α := hu_norm
    have hpow : (u.pdf x) ^ α ≤ (D * (ballVol d * r ^ d) ^ (-(1 / α))) ^ α := by
      rw [Real.mul_rpow hD.le (Real.rpow_nonneg hvol_pos.le _),
        ← Real.rpow_mul hvol_pos.le, neg_mul, one_div_mul_cancel hα0.ne', Real.rpow_neg_one]
      rw [le_mul_inv_iff₀ hvol_pos]
      linarith
    have hbase_nn : 0 ≤ D * (ballVol d * r ^ d) ^ (-(1 / α)) :=
      mul_nonneg hD.le (Real.rpow_nonneg hvol_pos.le _)
    have h1a : 0 < 1 / α := div_pos zero_lt_one hα0
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (u.nonneg x) α) hpow h1a.le
    rwa [← Real.rpow_mul (u.nonneg x), ← Real.rpow_mul hbase_nn,
      mul_one_div_cancel hα0.ne', Real.rpow_one, Real.rpow_one] at h
  unfold radialEnvelope
  rw [if_neg hr_pos.ne']
  exact le_min h1 h2

/-- Dyadic-shell integrability: `Ψ^p ∈ L¹(ℝ^d)` for every `p ∈ (1, α)`. -/
lemma integrable_radialEnvelope_rpow {d : ℕ} (hd : 1 ≤ d) {α D p : ℝ}
    (hα : 1 < α) (hD : 0 < D) (hp1 : 1 < p) (hpα : p < α) :
    Integrable (fun x : Fin d → ℝ => (radialEnvelope d α D x) ^ p) volume := by
  have hp0 : 0 < p := by linarith
  have hα0 : 0 < α := by linarith
  have hvol_pos : 0 < ballVol d := ballVol_pos d
  have hmeas : AEStronglyMeasurable (fun x : Fin d → ℝ => (radialEnvelope d α D x) ^ p) volume :=
    ((measurable_radialEnvelope d α D).pow_const p).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  -- Decompose into dyadic shells `S k = {x | 2^k < ‖x‖ ≤ 2^(k+1)}` for `k : ℤ`
  let S : ℤ → Set (Fin d → ℝ) := fun k =>
    { x | (2 : ℝ) ^ k < euclidNorm x ∧ euclidNorm x ≤ (2 : ℝ) ^ (k + 1) }
  have hS_meas : ∀ k : ℤ, MeasurableSet (S k) := fun k =>
    (measurableSet_lt measurable_const (measurable_euclidNorm d)).inter
      (measurableSet_le (measurable_euclidNorm d) measurable_const)
  have hcover : (Set.univ : Set (Fin d → ℝ)) ⊆ { x | euclidNorm x = 0 } ∪ ⋃ k : ℤ, S k := by
    intro x _
    by_cases h0 : euclidNorm x = 0
    · exact Or.inl h0
    · right
      have hpos : 0 < euclidNorm x := lt_of_le_of_ne (euclidNorm_nonneg x) (Ne.symm h0)
      set k : ℤ := ⌈Real.logb 2 (euclidNorm x)⌉ - 1
      refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
      · have hlt : (k : ℝ) < Real.logb 2 (euclidNorm x) := by
          dsimp only [k]; push_cast
          have h := Int.ceil_lt_add_one (Real.logb 2 (euclidNorm x))
          linarith
        rw [← Real.rpow_intCast]
        calc (2 : ℝ) ^ (k : ℝ) < (2 : ℝ) ^ (Real.logb 2 (euclidNorm x)) :=
              Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
          _ = euclidNorm x := Real.rpow_logb (by norm_num) (by norm_num) hpos
      · have hle : Real.logb 2 (euclidNorm x) ≤ ((k + 1 : ℤ) : ℝ) := by
          dsimp only [k]; push_cast; simp only [sub_add_cancel]
          exact Int.le_ceil _
        rw [← Real.rpow_intCast]
        calc euclidNorm x = (2 : ℝ) ^ (Real.logb 2 (euclidNorm x)) :=
              (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
          _ ≤ (2 : ℝ) ^ ((k + 1 : ℤ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
  have hzero_vol : volume { x : Fin d → ℝ | euclidNorm x = 0 } = 0 := volume_sphere_zero hd 0
  have hle_sum : (∫⁻ x : Fin d → ℝ, ‖(radialEnvelope d α D x) ^ p‖ₑ) ≤
      ∑' k : ℤ, ∫⁻ x in S k, ‖(radialEnvelope d α D x) ^ p‖ₑ := by
    calc (∫⁻ x : Fin d → ℝ, ‖(radialEnvelope d α D x) ^ p‖ₑ)
        = ∫⁻ x in Set.univ, ‖(radialEnvelope d α D x) ^ p‖ₑ := by rw [setLIntegral_univ]
      _ ≤ ∫⁻ x in ({ x | euclidNorm x = 0 } ∪ ⋃ k : ℤ, S k), ‖(radialEnvelope d α D x) ^ p‖ₑ :=
          lintegral_mono_set hcover
      _ ≤ (∫⁻ x in { x | euclidNorm x = 0 }, ‖(radialEnvelope d α D x) ^ p‖ₑ) +
          (∫⁻ x in ⋃ k : ℤ, S k, ‖(radialEnvelope d α D x) ^ p‖ₑ) :=
          lintegral_union_le _ _ _
      _ = ∫⁻ x in ⋃ k : ℤ, S k, ‖(radialEnvelope d α D x) ^ p‖ₑ := by
          rw [setLIntegral_measure_zero _ _ hzero_vol, zero_add]
      _ ≤ ∑' k : ℤ, ∫⁻ x in S k, ‖(radialEnvelope d α D x) ^ p‖ₑ := lintegral_iUnion_le S _
  refine lt_of_le_of_lt hle_sum ?_
  -- Bound each shell integral by a real `c k` and show `Summable c`
  have hshell_bound : ∀ k : ℤ,
      (∫⁻ x in S k, ‖(radialEnvelope d α D x) ^ p‖ₑ) ≤
        ENNReal.ofReal (if 0 ≤ k then
            (ballVol d) ^ (1 - p) * (2 : ℝ) ^ d * ((2 : ℝ) ^ (-((d : ℝ) * (p - 1)))) ^ k.toNat
          else
            D ^ p * (ballVol d) ^ (1 - p / α) * (2 : ℝ) ^ d *
              ((2 : ℝ) ^ (-((d : ℝ) * (1 - p / α)))) ^ (-k).toNat) := by
    intro k
    have hvol_Sk : volume (S k) ≤ ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ d * ballVol d) := by
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
      have hsub : S k ⊆ euclidBall d ((2 : ℝ) ^ (k + 1)) := fun x hx => by
        change euclidNormSq x ≤ ((2 : ℝ) ^ (k + 1)) ^ 2
        rw [← euclidNorm_sq]
        exact pow_le_pow_left₀ (euclidNorm_nonneg x) hx.2 2
      calc volume (S k) ≤ volume (euclidBall d ((2 : ℝ) ^ (k + 1))) := measure_mono hsub
        _ = ENNReal.ofReal ((volume (euclidBall d ((2 : ℝ) ^ (k + 1)))).toReal) :=
            (ENNReal.ofReal_toReal (euclidBall_measure_lt_top d hpos2.le).ne).symm
        _ = ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ d * ballVol d) := by
            rw [euclidBall_volume_scale d hpos2]
    split_ifs with hk
    · -- `k ≥ 0`: use `(ballVol d * r^d)⁻¹`
      set m : ℕ := k.toNat
      have hkm : (m : ℤ) = k := Int.toNat_of_nonneg hk
      have hpt : ∀ x ∈ S k, ‖(radialEnvelope d α D x) ^ p‖ₑ ≤
          ENNReal.ofReal (((ballVol d * ((2 : ℝ) ^ k) ^ d)⁻¹) ^ p) := by
        intro x hx
        have hpos_x : 0 < euclidNorm x := lt_trans (by positivity) hx.1
        have hnn : 0 ≤ (radialEnvelope d α D x) ^ p :=
          Real.rpow_nonneg (radialEnvelope_nonneg d α hD.le x) p
        rw [Real.enorm_eq_ofReal hnn]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (radialEnvelope_nonneg d α hD.le x) ?_ hp0.le)
        unfold radialEnvelope
        rw [if_neg hpos_x.ne']
        refine (min_le_left _ _).trans ?_
        exact inv_anti₀ (mul_pos hvol_pos (pow_pos (by positivity) d))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx.1.le d) hvol_pos.le)
      calc (∫⁻ x in S k, ‖(radialEnvelope d α D x) ^ p‖ₑ)
          ≤ ∫⁻ _ in S k, ENNReal.ofReal (((ballVol d * ((2 : ℝ) ^ k) ^ d)⁻¹) ^ p) :=
            setLIntegral_mono_ae' (hS_meas k) (Eventually.of_forall hpt)
        _ = ENNReal.ofReal (((ballVol d * ((2 : ℝ) ^ k) ^ d)⁻¹) ^ p) * volume (S k) :=
            setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (((ballVol d * ((2 : ℝ) ^ k) ^ d)⁻¹) ^ p) *
            ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ d * ballVol d) := by gcongr
        _ = ENNReal.ofReal (((ballVol d * ((2 : ℝ) ^ k) ^ d)⁻¹) ^ p * (((2 : ℝ) ^ (k + 1)) ^ d * ballVol d)) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ = ENNReal.ofReal ((ballVol d) ^ (1 - p) * (2 : ℝ) ^ d * ((2 : ℝ) ^ (-((d : ℝ) * (p - 1)))) ^ m) := by
            congr 1
            have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ m := by rw [← hkm, zpow_natCast]
            have h2k1 : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ m * 2 := by
              rw [zpow_add_one₀ (by norm_num), h2k]
            rw [h2k, h2k1, mul_pow,
              Real.inv_rpow (by positivity), Real.mul_rpow hvol_pos.le (by positivity), mul_inv,
              ← Real.rpow_neg hvol_pos.le, ← Real.rpow_natCast ((2 : ℝ) ^ m) d,
              ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-((d : ℝ) * (p - 1)))) m,
              ← Real.rpow_mul (by norm_num)]
            have hrew : (ballVol d) ^ (-p) * ((2 : ℝ) ^ (-((m : ℝ) * ((d : ℝ) * p)))) *
                (((2 : ℝ) ^ ((m : ℝ) * (d : ℝ)) * (2 : ℝ) ^ d) * ballVol d) =
                ((ballVol d) ^ (-p) * (ballVol d) ^ (1 : ℝ)) * (2 : ℝ) ^ d *
                  ((2 : ℝ) ^ (-((m : ℝ) * ((d : ℝ) * p))) * (2 : ℝ) ^ ((m : ℝ) * (d : ℝ))) := by
              rw [Real.rpow_one]; ring
            rw [hrew, ← Real.rpow_add hvol_pos, ← Real.rpow_add (by norm_num), ← Real.rpow_mul (by norm_num)]
            rw [show -p + 1 = 1 - p by ring,
              show -((m : ℝ) * ((d : ℝ) * p)) + (m : ℝ) * (d : ℝ) = -((d : ℝ) * (p - 1)) * (m : ℝ) by ring]
    · -- `k < 0`: use `D * (ballVol d * r^d)^{-1/α}`
      push Not at hk
      set m : ℕ := (-k).toNat
      have hkm : (m : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      have hpt : ∀ x ∈ S k, ‖(radialEnvelope d α D x) ^ p‖ₑ ≤
          ENNReal.ofReal ((D * (ballVol d * ((2 : ℝ) ^ k) ^ d) ^ (-(1 / α))) ^ p) := by
        intro x hx
        have hpos_x : 0 < euclidNorm x := lt_trans (by positivity) hx.1
        have hnn : 0 ≤ (radialEnvelope d α D x) ^ p :=
          Real.rpow_nonneg (radialEnvelope_nonneg d α hD.le x) p
        rw [Real.enorm_eq_ofReal hnn]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (radialEnvelope_nonneg d α hD.le x) ?_ hp0.le)
        unfold radialEnvelope
        rw [if_neg hpos_x.ne']
        refine (min_le_right _ _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hD.le
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hvol_pos (pow_pos (by positivity) d)) _)
          (Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx.1.le d) hvol_pos.le)
            (by positivity))
      calc (∫⁻ x in S k, ‖(radialEnvelope d α D x) ^ p‖ₑ)
          ≤ ∫⁻ _ in S k, ENNReal.ofReal ((D * (ballVol d * ((2 : ℝ) ^ k) ^ d) ^ (-(1 / α))) ^ p) :=
            setLIntegral_mono_ae' (hS_meas k) (Eventually.of_forall hpt)
        _ = ENNReal.ofReal ((D * (ballVol d * ((2 : ℝ) ^ k) ^ d) ^ (-(1 / α))) ^ p) * volume (S k) :=
            setLIntegral_const _ _
        _ ≤ ENNReal.ofReal ((D * (ballVol d * ((2 : ℝ) ^ k) ^ d) ^ (-(1 / α))) ^ p) *
            ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ d * ballVol d) := by gcongr
        _ = ENNReal.ofReal ((D * (ballVol d * ((2 : ℝ) ^ k) ^ d) ^ (-(1 / α))) ^ p *
              (((2 : ℝ) ^ (k + 1)) ^ d * ballVol d)) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ = ENNReal.ofReal (D ^ p * (ballVol d) ^ (1 - p / α) * (2 : ℝ) ^ d *
              ((2 : ℝ) ^ (-((d : ℝ) * (1 - p / α)))) ^ m) := by
            congr 1
            have hk_eq : k = -(m : ℤ) := by omega
            have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (-(m : ℝ)) := by
              rw [hk_eq, zpow_neg, zpow_natCast, Real.rpow_neg (by norm_num), Real.rpow_natCast]
            have h2k1 : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (-(m : ℝ)) * 2 := by
              rw [zpow_add_one₀ (by norm_num), h2k]
            rw [h2k, h2k1, mul_pow,
              Real.mul_rpow hD.le (Real.rpow_nonneg (by positivity) _),
              ← Real.rpow_mul (by positivity),
              Real.mul_rpow hvol_pos.le (by positivity),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-(m : ℝ))) d,
              ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-((d : ℝ) * (1 - p / α)))) m,
              ← Real.rpow_mul (by norm_num)]
            have hrew : D ^ p * ((ballVol d) ^ (-(1 / α) * p) * (2 : ℝ) ^ (-(m : ℝ) * ((d : ℝ) * (-(1 / α) * p)))) *
                (((2 : ℝ) ^ (-(m : ℝ) * (d : ℝ)) * (2 : ℝ) ^ d) * ballVol d) =
                D ^ p * ((ballVol d) ^ (-(1 / α) * p) * (ballVol d) ^ (1 : ℝ)) * (2 : ℝ) ^ d *
                  ((2 : ℝ) ^ (-(m : ℝ) * ((d : ℝ) * (-(1 / α) * p))) * (2 : ℝ) ^ (-(m : ℝ) * (d : ℝ))) := by
              rw [Real.rpow_one]; ring
            rw [hrew, ← Real.rpow_add hvol_pos, ← Real.rpow_add (by norm_num), ← Real.rpow_mul (by norm_num)]
            rw [show -(1 / α) * p + 1 = 1 - p / α by ring,
              show -(m : ℝ) * ((d : ℝ) * (-(1 / α) * p)) + -(m : ℝ) * (d : ℝ) = -((d : ℝ) * (1 - p / α)) * (m : ℝ) by ring]
  -- Now bound `∑' k : ℤ` by splitting into `k ≥ 0` and `k < 0` geometric series!
  let c : ℤ → ℝ := fun k =>
    if 0 ≤ k then
      (ballVol d) ^ (1 - p) * (2 : ℝ) ^ d * ((2 : ℝ) ^ (-((d : ℝ) * (p - 1)))) ^ k.toNat
    else
      D ^ p * (ballVol d) ^ (1 - p / α) * (2 : ℝ) ^ d *
        ((2 : ℝ) ^ (-((d : ℝ) * (1 - p / α)))) ^ (-k).toNat
  have hc_nn : ∀ k : ℤ, 0 ≤ c k := fun k => by
    dsimp only [c]; split_ifs <;> positivity
  have hsum_c : Summable c := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · have hr : (2 : ℝ) ^ (-((d : ℝ) * (p - 1))) < 1 := by
        refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
        nlinarith
      have hgeom : Summable (fun n : ℕ =>
          (ballVol d) ^ (1 - p) * (2 : ℝ) ^ d * ((2 : ℝ) ^ (-((d : ℝ) * (p - 1)))) ^ n) :=
        (summable_geometric_of_lt_one (by positivity) hr).mul_left _
      refine hgeom.congr fun n => ?_
      dsimp only [c]
      rw [if_pos (Int.natCast_nonneg n), Int.toNat_natCast]
    · have hr : (2 : ℝ) ^ (-((d : ℝ) * (1 - p / α))) < 1 := by
        refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
        have hpa : p / α < 1 := (div_lt_one hα0).mpr hpα
        nlinarith
      have hgeom : Summable (fun n : ℕ =>
          D ^ p * (ballVol d) ^ (1 - p / α) * (2 : ℝ) ^ d *
            ((2 : ℝ) ^ (-((d : ℝ) * (1 - p / α)))) ^ n) :=
        (summable_geometric_of_lt_one (by positivity) hr).mul_left _
      refine (summable_nat_add_iff 1).mp ?_
      refine ((summable_nat_add_iff 1).mpr hgeom).congr fun n => ?_
      dsimp only [c]
      have hneg : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
      rw [if_neg hneg, neg_neg, Int.toNat_natCast]
  calc (∑' k : ℤ, ∫⁻ x in S k, ‖(radialEnvelope d α D x) ^ p‖ₑ)
      ≤ ∑' k : ℤ, ENNReal.ofReal (c k) := ENNReal.tsum_le_tsum hshell_bound
    _ = ENNReal.ofReal (∑' k : ℤ, c k) := (ENNReal.ofReal_tsum_of_nonneg hc_nn hsum_c).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- An antitone function on `(0, ∞)` has at most countably many discontinuity points. -/
lemma countable_not_continuousAt_antitone_pos {ψ : ℝ → ℝ}
    (hψ : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ r₂ → ψ r₂ ≤ ψ r₁) :
    { r : ℝ | 0 < r ∧ ¬ ContinuousAt ψ r }.Countable := by
  -- For each discontinuity point `r > 0`, `lim_{s ↑ r} ψ(s) > lim_{s ↓ r} ψ(s)`, so there is a
  -- rational `q` strictly between the right and left limits; distinct `r` get distinct `q`!
  let L : ℝ → ℝ := fun r => sInf (ψ '' Ioo 0 r)
  let R : ℝ → ℝ := fun r => sSup (ψ '' Ioi r)
  have hRL : ∀ r > 0, R r ≤ L r := by
    intro r hr
    refine csSup_le ⟨ψ (r + 1), r + 1, show r < r + 1 by linarith, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    refine le_csInf ⟨ψ (r / 2), r / 2, ⟨by linarith, by linarith⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hψ t s ht.1 (le_trans ht.2.le (le_of_lt hs))
  have hcont_of_eq : ∀ r > 0, R r = L r → ContinuousAt ψ r := by
    intro r hr hEq
    have hψ_le_L : ψ r ≤ L r :=
      le_csInf ⟨ψ (r / 2), r / 2, ⟨by linarith, by linarith⟩, rfl⟩ fun _ ⟨t, ht, hy⟩ =>
        hy ▸ hψ t r ht.1 ht.2.le
    have hR_le_ψ : R r ≤ ψ r :=
      csSup_le ⟨ψ (r + 1), r + 1, show r < r + 1 by linarith, rfl⟩ fun _ ⟨s, hs, hy⟩ =>
        hy ▸ hψ r s hr (le_of_lt hs)
    have hψ_eq_L : ψ r = L r := le_antisymm hψ_le_L (hEq ▸ hR_le_ψ)
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hLt : ∃ y ∈ ψ '' Ioo 0 r, y < L r + ε :=
      exists_lt_of_csInf_lt ⟨ψ (r / 2), r / 2, ⟨by linarith, by linarith⟩, rfl⟩ (by linarith)
    obtain ⟨_, ⟨t, ht, rfl⟩, ht_lt⟩ := hLt
    have hRs : ∃ y ∈ ψ '' Ioi r, R r - ε < y :=
      exists_lt_of_lt_csSup ⟨ψ (r + 1), r + 1, show r < r + 1 by linarith, rfl⟩ (by linarith)
    obtain ⟨_, ⟨s, hs, rfl⟩, hs_gt⟩ := hRs
    have hs_gt_r : r < s := hs
    refine ⟨min (r - t) (s - r), lt_min (by linarith [ht.2]) (by linarith [hs_gt_r]), fun x hx => ?_⟩
    rw [Real.dist_eq] at hx ⊢
    have hxt : t < x := by linarith [(abs_lt.mp hx).1, min_le_left (r - t) (s - r)]
    have hxs : x < s := by linarith [(abs_lt.mp hx).2, min_le_right (r - t) (s - r)]
    have hψ_hi : ψ x ≤ ψ t := hψ t x ht.1 hxt.le
    have hψ_lo : ψ s ≤ ψ x := hψ x s (lt_trans ht.1 hxt) hxs.le
    rw [abs_lt]
    constructor <;> linarith [hψ_eq_L, hEq]
  have hstrict : ∀ r ∈ { r : ℝ | 0 < r ∧ ¬ ContinuousAt ψ r }, R r < L r := fun r ⟨hr, hnc⟩ =>
    lt_of_le_of_ne (hRL r hr) fun heq => hnc (hcont_of_eq r hr heq)
  have hex_q : ∀ r : { r : ℝ | 0 < r ∧ ¬ ContinuousAt ψ r }, ∃ q : ℚ, R r.1 < (q : ℝ) ∧ (q : ℝ) < L r.1 :=
    fun r => exists_rat_btwn (hstrict r.1 r.2)
  choose q hq_lo hq_hi using hex_q
  have hq_inj : Function.Injective q := by
    intro r₁ r₂ hEq
    by_contra hne
    have hne_val : r₁.1 ≠ r₂.1 := fun h => hne (Subtype.ext h)
    wlog hlt : r₁.1 < r₂.1 generalizing r₁ r₂
    · exact this hEq.symm (Ne.symm hne) hne_val.symm (lt_of_le_of_ne (not_lt.mp hlt) hne_val.symm)
    set mid := (r₁.1 + r₂.1) / 2
    have hmid_pos : 0 < mid := by dsimp only [mid]; linarith [r₁.2.1]
    have hmid_gt : r₁.1 < mid := by dsimp only [mid]; linarith
    have hmid_lt : mid < r₂.1 := by dsimp only [mid]; linarith
    have hL2 : L r₂.1 ≤ ψ mid :=
      csInf_le ⟨ψ r₂.1, fun _ ⟨t, ht, hy⟩ => hy ▸ hψ t r₂.1 ht.1 ht.2.le⟩
        ⟨mid, ⟨hmid_pos, hmid_lt⟩, rfl⟩
    have hR1 : ψ mid ≤ R r₁.1 :=
      le_csSup ⟨ψ r₁.1, fun _ ⟨s, hs, hy⟩ => hy ▸ hψ r₁.1 s r₁.2.1 (le_of_lt hs)⟩
        ⟨mid, hmid_gt, rfl⟩
    have h1 := hq_lo r₁
    have h2 := hq_hi r₂
    rw [hEq] at h1
    linarith
  exact Set.countable_coe_iff.mp (hq_inj.countable)

/-- Helly's selection theorem for a single sequence of uniformly bounded nonincreasing functions
on `(0, ∞)`: extracts a strictly increasing subsequence converging pointwise outside a countable
set of radii to a nonnegative antitone function on `(0, ∞)`. -/
lemma helly_selection_pos {M : ℝ → ℝ}
    (φ : ℕ → ℝ → ℝ)
    (hφ_nn : ∀ j r, 0 < r → 0 ≤ φ j r)
    (hφ_le : ∀ j r, 0 < r → φ j r ≤ M r)
    (hφ_anti : ∀ j r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → φ j r₂ ≤ φ j r₁) :
    ∃ (σ : ℕ → ℕ) (ψ : ℝ → ℝ),
      StrictMono σ ∧
      (∀ r > 0, 0 ≤ ψ r) ∧
      (∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → ψ r₂ ≤ ψ r₁) ∧
      (∃ D : Set ℝ, D.Countable ∧ ∀ r > 0, r ∉ D → Tendsto (fun j => φ (σ j) r) atTop (𝓝 (ψ r))) := by
  haveI : Nonempty { x : ℚ // 0 < x } := ⟨⟨1, by norm_num⟩⟩
  obtain ⟨q, hq_surj⟩ := exists_surjective_nat { x : ℚ // 0 < x }
  -- Inductively build nested subsequences converging at `q 0, ..., q k`
  have hstep : ∀ (k : ℕ) (τ : ℕ → ℕ), StrictMono τ →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ L : ℝ,
        Tendsto (fun j => φ (τ (ρ j)) (q k).1) atTop (𝓝 L) := by
    intro k τ _
    have hmem : ∀ j, φ (τ j) (q k).1 ∈ Icc 0 (M (q k).1) := fun j =>
      ⟨hφ_nn _ _ (Rat.cast_pos.mpr (q k).2), hφ_le _ _ (Rat.cast_pos.mpr (q k).2)⟩
    obtain ⟨L, _, ρ, hρ_mono, hρ_lim⟩ := isCompact_Icc.tendsto_subseq hmem
    exact ⟨ρ, hρ_mono, L, hρ_lim⟩
  -- Build a chain `chain : ℕ → (ℕ → ℕ)` with `chain (k+1) = chain k ∘ ρ_k`
  let nextFn : ℕ → { τ : ℕ → ℕ // StrictMono τ } → { τ : ℕ → ℕ // StrictMono τ } := fun k p =>
    let ρ := Classical.choose (hstep k p.1 p.2)
    ⟨p.1 ∘ ρ, p.2.comp (Classical.choose_spec (hstep k p.1 p.2)).1⟩
  let chain : ℕ → { τ : ℕ → ℕ // StrictMono τ } := fun k =>
    Nat.rec ⟨id, strictMono_id⟩ (fun n ih => nextFn n ih) k
  have hchain_conv : ∀ k : ℕ, ∃ L : ℝ, Tendsto (fun j => φ ((chain (k + 1)).1 j) (q k).1) atTop (𝓝 L) :=
    fun k => (Classical.choose_spec (hstep k (chain k).1 (chain k).2)).2
  have hchain_sub : ∀ k m : ℕ, k ≤ m → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (chain m).1 = (chain k).1 ∘ ρ := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ m _ ih =>
      obtain ⟨ρ1, hρ1_mono, hρ1_eq⟩ := ih
      let ρ2 := Classical.choose (hstep m (chain m).1 (chain m).2)
      have hρ2_mono : StrictMono ρ2 := (Classical.choose_spec (hstep m (chain m).1 (chain m).2)).1
      refine ⟨ρ1 ∘ ρ2, hρ1_mono.comp hρ2_mono, ?_⟩
      change (chain m).1 ∘ ρ2 = (chain k).1 ∘ (ρ1 ∘ ρ2)
      rw [hρ1_eq]; rfl
  -- Diagonal subsequence `σ j = (chain (j + 1)).1 j`
  let σ : ℕ → ℕ := fun j => (chain (j + 1)).1 j
  have hσ_mono : StrictMono σ := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    obtain ⟨ρ, hρ_mono, hρ_eq⟩ := hchain_sub (j + 1) (j + 2) (by omega)
    dsimp only [σ]
    rw [hρ_eq]; simp only [Function.comp_apply]
    exact (chain (j + 1)).2 (lt_of_lt_of_le (Nat.lt_succ_self j) (hρ_mono.id_le (j + 1)))
  -- `σ` converges at every positive rational `q k`!
  have hσ_conv_rat : ∀ x : { x : ℚ // 0 < x }, ∃ L : ℝ,
      Tendsto (fun j => φ (σ j) (x.1 : ℝ)) atTop (𝓝 L) := by
    intro x
    obtain ⟨k, rfl⟩ := hq_surj x
    obtain ⟨L, hL⟩ := hchain_conv k
    refine ⟨L, ?_⟩
    -- For `j ≥ k`, `σ j = (chain (j + 1)).1 j` is a value `(chain (k + 1)).1 (idx j)` with `idx j ≥ j`!
    rw [Metric.tendsto_atTop] at hL ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hL ε hε
    refine ⟨max N k, fun j hj => ?_⟩
    have hkj : k + 1 ≤ j + 1 := by omega
    obtain ⟨ρ, hρ_mono, hρ_eq⟩ := hchain_sub (k + 1) (j + 1) hkj
    dsimp only [σ]
    rw [hρ_eq]; simp only [Function.comp_apply]
    exact hN (ρ j) (le_trans (le_trans (le_max_left N k) hj) (hρ_mono.id_le j))
  -- Define `Lrat x` for `x : {x : ℚ // 0 < x}`
  let Lrat : { x : ℚ // 0 < x } → ℝ := fun x => Classical.choose (hσ_conv_rat x)
  have hLrat_lim : ∀ x, Tendsto (fun j => φ (σ j) (x.1 : ℝ)) atTop (𝓝 (Lrat x)) :=
    fun x => Classical.choose_spec (hσ_conv_rat x)
  have hLrat_nn : ∀ x, 0 ≤ Lrat x := fun x =>
    ge_of_tendsto (hLrat_lim x) (Eventually.of_forall fun j => hφ_nn _ _ (Rat.cast_pos.mpr x.2))
  have hLrat_le : ∀ x, Lrat x ≤ M (x.1 : ℝ) := fun x =>
    le_of_tendsto (hLrat_lim x) (Eventually.of_forall fun j => hφ_le _ _ (Rat.cast_pos.mpr x.2))
  have hLrat_anti : ∀ x y : { x : ℚ // 0 < x }, x.1 ≤ y.1 → Lrat y ≤ Lrat x := fun x y hxy =>
    le_of_tendsto_of_tendsto (hLrat_lim y) (hLrat_lim x)
      (Eventually.of_forall fun j =>
        hφ_anti _ _ _ (Rat.cast_pos.mpr x.2) (Rat.cast_le.mpr hxy))
  -- Define `ψ r = sInf { Lrat x | (x.1 : ℝ) < r }` for `r > 0`
  let ψ : ℝ → ℝ := fun r =>
    if 0 < r then sInf { y : ℝ | ∃ x : { x : ℚ // 0 < x }, (x.1 : ℝ) < r ∧ y = Lrat x } else 0
  have hset_ne : ∀ r > 0, { y : ℝ | ∃ x : { x : ℚ // 0 < x }, (x.1 : ℝ) < r ∧ y = Lrat x }.Nonempty := by
    intro r hr
    obtain ⟨q0, hq0_pos, hq0_lt⟩ := exists_rat_btwn hr
    exact ⟨Lrat ⟨q0, by exact_mod_cast hq0_pos⟩, ⟨q0, by exact_mod_cast hq0_pos⟩, hq0_lt, rfl⟩
  have hset_bdd : ∀ r > 0, BddBelow { y : ℝ | ∃ x : { x : ℚ // 0 < x }, (x.1 : ℝ) < r ∧ y = Lrat x } :=
    fun _ _ => ⟨0, fun _ ⟨x, _, hy⟩ => hy ▸ hLrat_nn x⟩
  have hψ_nn : ∀ r > 0, 0 ≤ ψ r := fun r hr => by
    dsimp only [ψ]; rw [if_pos hr]
    exact le_csInf (hset_ne r hr) fun _ ⟨x, _, hy⟩ => hy ▸ hLrat_nn x
  have hψ_anti : ∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → ψ r₂ ≤ ψ r₁ := fun r₁ r₂ hr₁ h12 => by
    have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ h12
    dsimp only [ψ]; rw [if_pos hr₁, if_pos hr₂]
    exact csInf_le_csInf (hset_bdd r₂ hr₂) (hset_ne r₁ hr₁) fun _ ⟨x, hx, hy⟩ =>
      ⟨x, lt_of_lt_of_le hx h12, hy⟩
  have hψ_conv : ∀ r > 0, ContinuousAt ψ r → Tendsto (fun j => φ (σ j) r) atTop (𝓝 (ψ r)) := by
    intro r hr hcont
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by linarith)
    -- Pick rationals `q₁ ∈ (max (r/2) (r - δ), r)` and `q₂ ∈ (r, r + δ)`
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show max (r / 2) (r - δ) < r from max_lt (by linarith) (by linarith))
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show r < r + δ by linarith)
    have hq₁_pos : 0 < q₁ := by
      have : (0 : ℝ) < (q₁ : ℝ) := lt_of_le_of_lt (le_trans (by linarith) (le_max_left _ _)) hq₁_lo
      exact_mod_cast this
    have hq₂_pos : 0 < q₂ := by
      have : (0 : ℝ) < (q₂ : ℝ) := lt_trans hr hq₂_lo
      exact_mod_cast this
    let x₁ : { x : ℚ // 0 < x } := ⟨q₁, hq₁_pos⟩
    let x₂ : { x : ℚ // 0 < x } := ⟨q₂, hq₂_pos⟩
    -- Notice: `ψ r ≤ Lrat x₁` (since `q₁ < r`), and `Lrat x₂ ≤ ψ ((r + q₂) / 2)`? Wait: `q₁ < r < q₂`
    -- More directly: for any `q₃ ∈ (q₂, r + δ)`, `ψ q₃ ≤ Lrat x₂ ≤ ψ r`? Wait:
    -- `ψ r ≤ Lrat x₁` directly by `csInf_le`, and for `r' ∈ (r - δ, q₁)` we have `Lrat x₁ ≤ ψ r'`!
    -- Let's pick `q₁ ∈ (r - δ/2, r)` and `q₀ ∈ (max 0 (r - δ), q₁)`: then `Lrat x₁ ≤ ψ q₀`? Wait:
    -- `ψ q₁ = sInf { Lrat x | x < q₁ } ≥ Lrat x₁`! Because `x < q₁ → Lrat x₁ ≤ Lrat x`!
    -- YES!! For ANY positive rational `x`, `Lrat x ≤ ψ x`!
    -- And for `q₂ > r`, picking `q₃ ∈ (q₂, r + δ)` gives `ψ q₃ ≤ Lrat x₂`!
    obtain ⟨q₃, hq₃_lo, hq₃_hi⟩ := exists_rat_btwn (show (q₂ : ℝ) < r + δ from hq₂_hi)
    have hq₃_pos : (0 : ℝ) < (q₃ : ℝ) := lt_trans (lt_trans hr hq₂_lo) hq₃_lo
    have hL1_le_ψ1 : Lrat x₁ ≤ ψ (q₁ : ℝ) := by
      dsimp only [ψ]; rw [if_pos (Rat.cast_pos.mpr hq₁_pos)]
      exact le_csInf (hset_ne _ (Rat.cast_pos.mpr hq₁_pos)) fun _ ⟨x, hx, hy⟩ =>
        hy ▸ hLrat_anti x x₁ (Rat.cast_le.mp hx.le)
    have hψ3_le_L2 : ψ (q₃ : ℝ) ≤ Lrat x₂ := by
      dsimp only [ψ]; rw [if_pos hq₃_pos]
      exact csInf_le (hset_bdd _ hq₃_pos) ⟨x₂, hq₃_lo, rfl⟩
    have hψ1_close : |ψ (q₁ : ℝ) - ψ r| < ε / 2 := by
      have hd1 : dist (q₁ : ℝ) r < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right (r / 2) (r - δ)], by linarith⟩
      simpa [Real.dist_eq] using hδ hd1
    have hψ3_close : |ψ (q₃ : ℝ) - ψ r| < ε / 2 := by
      have hd3 : dist (q₃ : ℝ) r < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      simpa [Real.dist_eq] using hδ hd3
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hLrat_lim x₁)) (ε / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hLrat_lim x₂)) (ε / 2) (by linarith)
    refine ⟨max N₁ N₂, fun j hj => ?_⟩
    have h1 := hN₁ j (le_trans (le_max_left _ _) hj)
    have h2 := hN₂ j (le_trans (le_max_right _ _) hj)
    rw [Real.dist_eq] at h1 h2 ⊢
    have hmono_hi : φ (σ j) r ≤ φ (σ j) (q₁ : ℝ) := hφ_anti _ _ _ (Rat.cast_pos.mpr hq₁_pos) hq₁_hi.le
    have hmono_lo : φ (σ j) (q₂ : ℝ) ≤ φ (σ j) r := hφ_anti _ _ _ hr hq₂_lo.le
    rw [abs_lt] at h1 h2 hψ1_close hψ3_close ⊢
    constructor <;> linarith
  exact ⟨σ, ψ, hσ_mono, hψ_nn, hψ_anti,
    { r : ℝ | 0 < r ∧ ¬ ContinuousAt ψ r }, countable_not_continuousAt_antitone_pos hψ_anti,
    fun r hr hnot => hψ_conv r hr (by simp only [mem_setOf_eq, not_and, not_not] at hnot; exact hnot hr)⟩

/-- Elementary inequality `|s - t|^α ≤ |s^α - t^α|` for `s, t ≥ 0` and `α > 1`. -/
lemma abs_sub_rpow_le_abs_rpow_sub {α : ℝ} (hα : 1 < α) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |s - t| ^ α ≤ |s ^ α - t ^ α| := by
  have hα0 : 0 < α := by linarith
  wlog hle : t ≤ s generalizing s t
  · rw [abs_sub_comm s t, abs_sub_comm (s ^ α) (t ^ α)]
    exact this ht hs (le_of_not_ge hle)
  rw [abs_of_nonneg (sub_nonneg.mpr hle),
    abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ht hle hα0.le))]
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have ht0 : t = 0 := le_antisymm hle ht
    subst ht0; simp [Real.zero_rpow hα0.ne']
  · -- `(s - t)^α + t^α ≤ s^α`: divide by `s^α` and use `u^α ≤ u` for `u ∈ [0, 1]`!
    set u := t / s
    have hu0 : 0 ≤ u := div_nonneg ht hs_pos.le
    have hu1 : u ≤ 1 := (div_le_one hs_pos).mpr hle
    have h1mu0 : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    have h1mu1 : 1 - u ≤ 1 := by linarith
    have hpow_le : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → w ^ α ≤ w := fun w hw0 hw1 => by
      rcases eq_or_lt_of_le hw0 with rfl | hw_pos
      · rw [Real.zero_rpow hα0.ne']
      · calc w ^ α ≤ w ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hw_pos hw1 hα.le
          _ = w := Real.rpow_one w
    have hsum : (1 - u) ^ α + u ^ α ≤ 1 := by
      linarith [hpow_le (1 - u) h1mu0 h1mu1, hpow_le u hu0 hu1]
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hs_pos.le α)
    rw [one_mul, add_mul, ← Real.mul_rpow h1mu0 hs_pos.le, ← Real.mul_rpow hu0 hs_pos.le] at hmul
    have h1 : (1 - u) * s = s - t := by dsimp only [u]; field_simp [hs_pos.ne']
    have h2 : u * s = t := div_mul_cancel₀ t hs_pos.ne'
    rw [h1, h2] at hmul
    linarith

/-- **Scheffé's lemma**: if `f_j ≥ 0`, `f ≥ 0`, `f_j, f ∈ L¹`, `f_j → f` a.e., and `∫ f_j → ∫ f`,
then `∫ |f_j - f| → 0`. -/
lemma scheffe_L1_of_ae_tendsto {d : ℕ} {f_seq : ℕ → (Fin d → ℝ) → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf_nn : ∀ j x, 0 ≤ f_seq j x) (hlim_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∀ j, Integrable (f_seq j) volume) (hlim_int : Integrable f volume)
    (hae : ∀ᵐ x : Fin d → ℝ ∂volume, Tendsto (fun j => f_seq j x) atTop (𝓝 (f x)))
    (hint : Tendsto (fun j => ∫ x, f_seq j x) atTop (𝓝 (∫ x, f x))) :
    Tendsto (fun j => ∫ x, |f_seq j x - f x|) atTop (𝓝 0) := by
  -- Use `|f_j - f| = (f_j - f) + 2 * max (f - f_j) 0` and DCT on `0 ≤ max (f - f_j) 0 ≤ f`!
  have hpos_tendsto : Tendsto (fun j => ∫ x, max (f x - f_seq j x) 0) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Fin d → ℝ, (0 : ℝ) := by simp
    conv_rhs => rw [h0]
    refine tendsto_integral_of_dominated_convergence f
      (fun j => (continuous_id.max continuous_const).comp_aestronglyMeasurable
        (hlim_int.aestronglyMeasurable.sub (hf_int j).aestronglyMeasurable))
      hlim_int
      (fun j => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (f x - f_seq j x) 0)]
        exact max_le (by linarith [hf_nn j x]) (hlim_nn x))
      ?_
    filter_upwards [hae] with x hx
    have hsub : Tendsto (fun j => max (f x - f_seq j x) 0) atTop (𝓝 (max (f x - f x) 0)) :=
      (tendsto_const_nhds.sub hx).max tendsto_const_nhds
    simpa using hsub
  have heq : ∀ j, (∫ x, |f_seq j x - f x|) =
      ((∫ x, f_seq j x) - (∫ x, f x)) + 2 * ∫ x, max (f x - f_seq j x) 0 := fun j => by
    have hpt : ∀ x, |f_seq j x - f x| = (f_seq j x - f x) + 2 * max (f x - f_seq j x) 0 := fun x => by
      rcases le_total (f x) (f_seq j x) with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
      · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    have hmax_int : Integrable (fun x => max (f x - f_seq j x) 0) volume :=
      hlim_int.mono' ((continuous_id.max continuous_const).comp_aestronglyMeasurable
        (hlim_int.aestronglyMeasurable.sub (hf_int j).aestronglyMeasurable))
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (f x - f_seq j x) 0)]
          exact max_le (by linarith [hf_nn j x]) (hlim_nn x))
    have hsub_int : Integrable (fun x => f_seq j x - f x) volume := (hf_int j).sub hlim_int
    simp_rw [hpt]
    rw [integral_add hsub_int (hmax_int.const_mul 2),
      integral_sub (hf_int j) hlim_int, integral_const_mul]
  simp_rw [heq]
  have h1 : Tendsto (fun j => (∫ x, f_seq j x) - ∫ x, f x) atTop (𝓝 ((∫ x, f x) - ∫ x, f x)) :=
    hint.sub tendsto_const_nhds
  simpa using h1.add (hpos_tendsto.const_mul 2)

/-- Ordinary Young's inequality for `p = 2α / (α + 1)` (`1/p + 1/p = 1 + 1/α`):
for measurable `u, v` with `|u|^p, |v|^p ∈ L¹(ℝ^d)`,
`∫ |u * v|^α ≤ (∫ |u|^p)^(α/p) * (∫ |v|^p)^(α/p)`. -/
lemma young_conv_LAlpha_le_Lp {d : ℕ} {α : ℝ} (hα : 1 < α)
    {u v : (Fin d → ℝ) → ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (hv_meas : AEStronglyMeasurable v volume)
    (hu_p : Integrable (fun x => |u x| ^ (2 * α / (α + 1))) volume)
    (hv_p : Integrable (fun x => |v x| ^ (2 * α / (α + 1))) volume) :
    Integrable (fun x => |∫ y, u y * v (x - y)| ^ α) volume ∧
    (∫ x, |∫ y, u y * v (x - y)| ^ α) ≤
      (∫ x, |u x| ^ (2 * α / (α + 1))) ^ ((α + 1) / 2) *
      (∫ x, |v x| ^ (2 * α / (α + 1))) ^ ((α + 1) / 2) := by
  set p := 2 * α / (α + 1)
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hp_pos : 0 < p := by positivity
  have hp1 : 1 < p := by
    dsimp only [p]; rw [one_lt_div (by linarith)]; linarith
  have hpα : p < α := by
    dsimp only [p]; rw [div_lt_iff₀ (by linarith)]; nlinarith
  set q := p / (α - p) -- wait: we want 3-way Hölder with exponents `α, p', p'` where `1/α + 1/p' + 1/p' = 1`!
  -- Check: `1/p' = 1 - 1/p = 1 - (α+1)/(2α) = (α-1)/(2α)`, so `1/α + 2 * (α-1)/(2α) = 1/α + (α-1)/α = 1`!
  -- Write `|u(y)| |v(x-y)| = (|u(y)|^p |v(x-y)|^p)^(1/α) * (|u(y)|^p)^(1/p') * (|v(x-y)|^p)^(1/p')`!
  -- Check exponent of `|u(y)|`: `p/α + p/p' = p/α + p(1 - 1/p) = p/α + p - 1 = 2/(α+1) + 2α/(α+1) - 1 = 1`! YES!!
  set θ := (α - 1) / (2 * α) -- `= 1/p' > 0`, and `1/α + θ + θ = 1`!
  have hθ_pos : 0 < θ := by positivity
  have hsum1 : 1 / α + θ + θ = 1 := by dsimp only [θ]; field_simp [hα0.ne']; ring
  -- Define `F(x) = ∫ |u(y)|^p * |v(x - y)|^p dy`, `U = ∫ |u|^p`, `V = ∫ |v|^p`
  set U := ∫ y, |u y| ^ p
  set V := ∫ y, |v y| ^ p
  have hU_nn : 0 ≤ U := integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) p
  have hV_nn : 0 ≤ V := integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) p
  have hbase : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => |u q.2| ^ p * |v q.1| ^ p)
      (volume.prod volume) := by
    simpa [mul_comm] using hv_p.mul_prod hu_p
  have hprod : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => |u q.2| ^ p * |v (q.1 - q.2)| ^ p)
      (volume.prod volume) :=
    ((measurePreserving_shearSub d).integrable_comp_emb (shearSubEquiv d).measurableEmbedding).mpr hbase
  have hF_int : Integrable (fun x : Fin d → ℝ => ∫ y, |u y| ^ p * |v (x - y)| ^ p) volume :=
    hprod.integral_prod_left
  have hF_val : (∫ x, ∫ y, |u y| ^ p * |v (x - y)| ^ p) = U * V := by
    rw [integral_integral_swap hprod]
    have hinner : ∀ y : Fin d → ℝ, (∫ x, |u y| ^ p * |v (x - y)| ^ p) = |u y| ^ p * V := fun y => by
      rw [integral_const_mul]; congr 1
      exact integral_sub_right_eq_self (fun z => |v z| ^ p) y
    simp_rw [hinner, integral_mul_const]; rfl
  -- Pointwise a.e. bound: `|∫ u(y) v(x - y) dy|^α ≤ (∫ |u(y)|^p |v(x - y)|^p dy) * U^(α*θ) * V^(α*θ)`!
  -- Wait: `α * θ = (α - 1)/2`, so `U * V * U^((α-1)/2) * V^((α-1)/2) = U^((α+1)/2) * V^((α+1)/2)`!
  have hpt : ∀ᵐ x : Fin d → ℝ ∂volume,
      |∫ y, u y * v (x - y)| ^ α ≤ (∫ y, |u y| ^ p * |v (x - y)| ^ p) * U ^ (α * θ) * V ^ (α * θ) := by
    filter_upwards [hprod.prod_right_ae] with x hx_int
    set Fx := ∫ y, |u y| ^ p * |v (x - y)| ^ p
    have hFx_nn : 0 ≤ Fx := integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) p)
    have hvy_int : Integrable (fun y => |v (x - y)| ^ p) volume :=
      ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
        (MeasurableEquiv.subLeft x).measurableEmbedding).mpr hv_p
    have hvy_val : (∫ y, |v (x - y)| ^ p) = V :=
      integral_sub_left_eq_self (fun z => |v z| ^ p) volume x
    -- Handle zero cases `U = 0` or `V = 0` or `Fx = 0`
    by_cases hzero : Fx = 0 ∨ U = 0 ∨ V = 0
    · have hae_zero : (fun y => u y * v (x - y)) =ᵐ[volume] 0 := by
        rcases hzero with hFx0 | hU0 | hV0
        · have hae := (integral_eq_zero_iff_of_nonneg
            (fun y => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) p))
            hx_int).mp hFx0
          filter_upwards [hae] with y hy
          change |u y| ^ p * |v (x - y)| ^ p = 0 at hy
          rcases mul_eq_zero.mp hy with h1 | h2
          · rw [abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp_pos.ne').mp h1), zero_mul]; rfl
          · rw [abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp_pos.ne').mp h2), mul_zero]; rfl
        · have hae := (integral_eq_zero_iff_of_nonneg (fun y => Real.rpow_nonneg (abs_nonneg _) p) hu_p).mp hU0
          filter_upwards [hae] with y hy
          change |u y| ^ p = 0 at hy
          rw [abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp_pos.ne').mp hy), zero_mul]; rfl
        · have hV0' : (∫ y, |v (x - y)| ^ p) = 0 := by rw [hvy_val, hV0]
          have hae := (integral_eq_zero_iff_of_nonneg (fun y => Real.rpow_nonneg (abs_nonneg _) p) hvy_int).mp hV0'
          filter_upwards [hae] with y hy
          change |v (x - y)| ^ p = 0 at hy
          rw [abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp_pos.ne').mp hy), mul_zero]; rfl
      rw [integral_congr_ae hae_zero]
      simp only [Pi.zero_apply, integral_zero, abs_zero, Real.zero_rpow hα0.ne']
      exact mul_nonneg (mul_nonneg hFx_nn (Real.rpow_nonneg hU_nn _)) (Real.rpow_nonneg hV_nn _)
    · push Not at hzero
      obtain ⟨hFx_ne, hU_ne, hV_ne⟩ := hzero
      have hFx_pos : 0 < Fx := lt_of_le_of_ne hFx_nn (Ne.symm hFx_ne)
      have hU_pos : 0 < U := lt_of_le_of_ne hU_nn (Ne.symm hU_ne)
      have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV_ne)
      -- 3-way AM-GM pointwise: `A^(1/α) * B^θ * C^θ ≤ (1/α)*A + θ*B + θ*C`!
      set A0 := Fx ^ (1 / α) * U ^ θ * V ^ θ
      have hA0_pos : 0 < A0 := by positivity
      have h3amgm : ∀ y : Fin d → ℝ,
          |u y * v (x - y)| ≤ A0 * ((1 / α) * (|u y| ^ p * |v (x - y)| ^ p / Fx) +
            θ * (|u y| ^ p / U) + θ * (|v (x - y)| ^ p / V)) := fun y => by
        have h1 := Real.geom_mean_le_arith_mean3_weighted
          (show (0 : ℝ) ≤ 1 / α by positivity) hθ_pos.le hθ_pos.le
          (show (0 : ℝ) ≤ |u y| ^ p * |v (x - y)| ^ p / Fx by positivity)
          (show (0 : ℝ) ≤ |u y| ^ p / U by positivity)
          (show (0 : ℝ) ≤ |v (x - y)| ^ p / V by positivity) hsum1
        have hmul := mul_le_mul_of_nonneg_left h1 hA0_pos.le
        refine le_trans (le_of_eq ?_) hmul
        -- Simplify LHS = `|u y * v (x - y)|`!
        rw [abs_mul, Real.div_rpow (by positivity) hFx_pos.le,
          Real.div_rpow (by positivity) hU_pos.le, Real.div_rpow (by positivity) hV_pos.le,
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
          ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
        have hexp : p * (1 / α) + p * θ = 1 := by
          dsimp only [p, θ]; field_simp [hα0.ne', (show α + 1 ≠ 0 by linarith)]; ring
        dsimp only [A0]
        calc |u y| * |v (x - y)|
            = |u y| ^ (1 : ℝ) * |v (x - y)| ^ (1 : ℝ) := by rw [Real.rpow_one, Real.rpow_one]
          _ = |u y| ^ (p * (1 / α) + p * θ) * |v (x - y)| ^ (p * (1 / α) + p * θ) := by rw [hexp]
          _ = (|u y| ^ (p * (1 / α)) * |u y| ^ (p * θ)) * (|v (x - y)| ^ (p * (1 / α)) * |v (x - y)| ^ (p * θ)) := by
              rw [Real.rpow_add' (abs_nonneg _) (by linarith), Real.rpow_add' (abs_nonneg _) (by linarith)]
          _ = Fx ^ (1 / α) * U ^ θ * V ^ θ *
              (|u y| ^ (p * (1 / α)) * |v (x - y)| ^ (p * (1 / α)) / Fx ^ (1 / α) *
                (|u y| ^ (p * θ) / U ^ θ) * (|v (x - y)| ^ (p * θ) / V ^ θ)) := by
              field_simp [(Real.rpow_pos_of_pos hFx_pos _).ne',
                (Real.rpow_pos_of_pos hU_pos _).ne', (Real.rpow_pos_of_pos hV_pos _).ne']
      have hrhs_int : Integrable (fun y => A0 * ((1 / α) * (|u y| ^ p * |v (x - y)| ^ p / Fx) +
            θ * (|u y| ^ p / U) + θ * (|v (x - y)| ^ p / V))) volume :=
        (((hx_int.div_const Fx).const_mul (1 / α)).add ((hu_p.div_const U).const_mul θ)
          |>.add ((hvy_int.div_const V).const_mul θ)).const_mul A0
      have hint_uv : Integrable (fun y => u y * v (x - y)) volume :=
        hrhs_int.mono' (hu_meas.mul (hv_meas.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving))
          (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact h3amgm y)
      have hle_int : |∫ y, u y * v (x - y)| ≤ A0 := by
        calc |∫ y, u y * v (x - y)|
            ≤ ∫ y, |u y * v (x - y)| := abs_integral_le_integral_abs
          _ ≤ ∫ y, A0 * ((1 / α) * (|u y| ^ p * |v (x - y)| ^ p / Fx) +
                θ * (|u y| ^ p / U) + θ * (|v (x - y)| ^ p / V)) :=
              integral_mono hint_uv.abs hrhs_int h3amgm
          _ = A0 * ((1 / α) * (Fx / Fx) + θ * (U / U) + θ * (V / V)) := by
              have hA1 : Integrable (fun y => (1 / α) * (|u y| ^ p * |v (x - y)| ^ p / Fx)) volume :=
                (hx_int.div_const Fx).const_mul (1 / α)
              have hA2 : Integrable (fun y => θ * (|u y| ^ p / U)) volume :=
                (hu_p.div_const U).const_mul θ
              have hA12 : Integrable (fun y => (1 / α) * (|u y| ^ p * |v (x - y)| ^ p / Fx) + θ * (|u y| ^ p / U)) volume :=
                hA1.add hA2
              have hA3 : Integrable (fun y => θ * (|v (x - y)| ^ p / V)) volume :=
                (hvy_int.div_const V).const_mul θ
              rw [integral_const_mul, integral_add hA12 hA3, integral_add hA1 hA2,
                integral_const_mul, integral_const_mul, integral_const_mul,
                integral_div, integral_div, integral_div, hvy_val]
          _ = A0 := by
              rw [div_self hFx_pos.ne', div_self hU_pos.ne', div_self hV_pos.ne']
              have : (1 / α) * 1 + θ * 1 + θ * 1 = 1 := by linarith
              rw [this, mul_one]
      have hpow := Real.rpow_le_rpow (abs_nonneg _) hle_int hα0.le
      refine hpow.trans_eq ?_
      dsimp only [A0]
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hFx_pos.le _) (Real.rpow_nonneg hU_pos.le _))
          (Real.rpow_nonneg hV_pos.le _),
        Real.mul_rpow (Real.rpow_nonneg hFx_pos.le _) (Real.rpow_nonneg hU_pos.le _),
        ← Real.rpow_mul hFx_pos.le, ← Real.rpow_mul hU_pos.le, ← Real.rpow_mul hV_pos.le,
        one_div_mul_cancel hα0.ne', Real.rpow_one, mul_comm θ α]
  -- Now integrate `hpt` over `x`!
  have hdom_int : Integrable (fun x : Fin d → ℝ => (∫ y, |u y| ^ p * |v (x - y)| ^ p) * U ^ (α * θ) * V ^ (α * θ)) volume :=
    (hF_int.mul_const _).mul_const _
  have hconv_meas : AEStronglyMeasurable (fun x : Fin d → ℝ => |∫ y, u y * v (x - y)| ^ α) volume := by
    have hm1 : AEStronglyMeasurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => u q.2 * v (q.1 - q.2))
        (volume.prod volume) := by
      have hbase_m : AEStronglyMeasurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => u q.2 * v q.1)
          (volume.prod volume) :=
        (hu_meas.comp_snd).mul (hv_meas.comp_fst)
      exact hbase_m.comp_quasiMeasurePreserving (measurePreserving_shearSub d).quasiMeasurePreserving
    exact ((Real.continuous_rpow_const hα0.le).comp continuous_abs).comp_aestronglyMeasurable
      hm1.integral_prod_right'
  have hint_res : Integrable (fun x => |∫ y, u y * v (x - y)| ^ α) volume :=
    hdom_int.mono' hconv_meas (by
      filter_upwards [hpt] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
      exact hx)
  refine ⟨hint_res, ?_⟩
  calc (∫ x, |∫ y, u y * v (x - y)| ^ α)
      ≤ ∫ x, (∫ y, |u y| ^ p * |v (x - y)| ^ p) * U ^ (α * θ) * V ^ (α * θ) :=
        integral_mono_ae hint_res hdom_int hpt
    _ = (U * V) * U ^ (α * θ) * V ^ (α * θ) := by
        rw [integral_mul_const, integral_mul_const, hF_val]
    _ = U ^ ((α + 1) / 2) * V ^ ((α + 1) / 2) := by
        have hexp : 1 + α * θ = (α + 1) / 2 := by dsimp only [θ]; field_simp [hα0.ne']; ring
        have h1 : ∀ z : ℝ, 0 ≤ z → z * z ^ (α * θ) = z ^ ((α + 1) / 2) := fun z hz => by
          rcases eq_or_lt_of_le hz with rfl | hz_pos
          · rw [zero_mul, Real.zero_rpow (by linarith)]
          · rw [← Real.rpow_one_add' hz_pos.le (by linarith [hexp]), hexp]
        calc (U * V) * U ^ (α * θ) * V ^ (α * θ)
            = (U * U ^ (α * θ)) * (V * V ^ (α * θ)) := by ring
          _ = U ^ ((α + 1) / 2) * V ^ ((α + 1) / 2) := by rw [h1 U hU_nn, h1 V hV_nn]

/-- Continuity of `u ↦ ∫ u^α` under strong `L^α` convergence of nonnegative uniformly `L^α`-bounded
functions. -/
lemma tendsto_rpow_integral_of_LAlpha_sub_tendsto_zero {d : ℕ} {α M : ℝ} (hα : 1 < α) (hM : 0 < M)
    {u_seq : ℕ → (Fin d → ℝ) → ℝ} {v : (Fin d → ℝ) → ℝ}
    (hu_nn : ∀ j x, 0 ≤ u_seq j x) (hv_nn : ∀ x, 0 ≤ v x)
    (hu_meas : ∀ j, AEStronglyMeasurable (u_seq j) volume) (hv_meas : AEStronglyMeasurable v volume)
    (hu_α : ∀ j, Integrable (fun x => (u_seq j x) ^ α) volume)
    (hv_α : Integrable (fun x => (v x) ^ α) volume)
    (hu_bound : ∀ j, (∫ x, (u_seq j x) ^ α) ≤ M)
    (hsub_lim : Tendsto (fun j => ∫ x, |u_seq j x - v x| ^ α) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, (u_seq j x) ^ α) atTop (𝓝 (∫ x, (v x) ^ α)) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  set C1 := (2 : ℝ) ^ α * (M + ∫ x, (v x) ^ α)
  have hC1_pos : 0 < C1 := by
    have hv_nn_int : 0 ≤ ∫ x, (v x) ^ α := integral_nonneg fun x => Real.rpow_nonneg (hv_nn x) α
    exact mul_pos (by positivity) (by linarith)
  have hmvt : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |a ^ α - b ^ α| ≤ α * (a + b) ^ (α - 1) * |a - b| := by
    intro a b ha hb
    wlog hle : b ≤ a generalizing a b
    · rw [abs_sub_comm (a ^ α) (b ^ α), add_comm a b, abs_sub_comm a b]
      exact this b a hb ha (le_of_not_ge hle)
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have hderiv : ∀ t ∈ Ioo b a, HasDerivAt (fun x : ℝ => x ^ α) (α * t ^ (α - 1)) t := fun t ht =>
        Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt hb ht.1).ne')
      have hcont : ContinuousOn (fun x : ℝ => x ^ α) (Icc b a) :=
        (Real.continuous_rpow_const hα0.le).continuousOn
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ α) (fun t => α * t ^ (α - 1))
        hlt hcont hderiv
      have hc_nn : 0 ≤ c := le_trans hb hc.1.le
      have hsub : a ^ α - b ^ α = α * c ^ (α - 1) * (a - b) := by
        have hne : a - b ≠ 0 := by linarith
        field_simp [hne] at hce; linarith
      rw [hsub, abs_of_nonneg (mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hc_nn _)) (by linarith)),
        abs_of_nonneg (by linarith)]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hα0.le) (by linarith)
      exact Real.rpow_le_rpow hc_nn (by linarith [hc.2, hb]) hα1.le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) (by
    have h1 : Tendsto (fun j => (∫ x, |u_seq j x - v x| ^ α) ^ (1 / α)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) ^ α⁻¹ = 0 := Real.zero_rpow (inv_ne_zero hα0.ne')
      simpa [h0] using hsub_lim.rpow_const (p := 1 / α) (Or.inr (by positivity))
    simpa using h1.const_mul (α * C1 ^ ((α - 1) / α)))
  rw [Real.norm_eq_abs]
  set u := u_seq j
  set Δ := ∫ x, |u x - v x| ^ α
  have hΔ_nn : 0 ≤ Δ := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) α
  have hdiff_int : Integrable (fun x => |u x - v x| ^ α) volume := by
    refine (((hu_α j).add hv_α).const_mul ((2 : ℝ) ^ α)).mono'
      (((Real.continuous_rpow_const hα0.le).comp continuous_abs).comp_aestronglyMeasurable ((hu_meas j).sub hv_meas))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
    have habs : |u x - v x| ≤ 2 * max (u x) (v x) := by
      rw [abs_le]; constructor <;> linarith [hu_nn j x, hv_nn x, le_max_left (u x) (v x), le_max_right (u x) (v x)]
    calc |u x - v x| ^ α ≤ (2 * max (u x) (v x)) ^ α := Real.rpow_le_rpow (abs_nonneg _) habs hα0.le
      _ = (2 : ℝ) ^ α * (max (u x) (v x)) ^ α := Real.mul_rpow (by norm_num) (le_trans (hu_nn j x) (le_max_left _ _))
      _ ≤ (2 : ℝ) ^ α * ((u x) ^ α + (v x) ^ α) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total (u x) (v x) with h | h
          · rw [max_eq_right h]; linarith [Real.rpow_nonneg (hu_nn j x) α]
          · rw [max_eq_left h]; linarith [Real.rpow_nonneg (hv_nn x) α]
  have hsum_pt : ∀ x, (u x + v x) ^ α ≤ (2 : ℝ) ^ α * ((u x) ^ α + (v x) ^ α) := fun x => by
    have h1 : u x + v x ≤ 2 * max (u x) (v x) := by linarith [le_max_left (u x) (v x), le_max_right (u x) (v x)]
    calc (u x + v x) ^ α ≤ (2 * max (u x) (v x)) ^ α := Real.rpow_le_rpow (add_nonneg (hu_nn j x) (hv_nn x)) h1 hα0.le
      _ = (2 : ℝ) ^ α * (max (u x) (v x)) ^ α := Real.mul_rpow (by norm_num) (le_trans (hu_nn j x) (le_max_left _ _))
      _ ≤ (2 : ℝ) ^ α * ((u x) ^ α + (v x) ^ α) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total (u x) (v x) with h | h
          · rw [max_eq_right h]; linarith [Real.rpow_nonneg (hu_nn j x) α]
          · rw [max_eq_left h]; linarith [Real.rpow_nonneg (hv_nn x) α]
  have hsum_int : Integrable (fun x => (u x + v x) ^ α) volume :=
    (((hu_α j).add hv_α).const_mul ((2 : ℝ) ^ α)).mono'
      ((Real.continuous_rpow_const hα0.le).comp_aestronglyMeasurable ((hu_meas j).add hv_meas))
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (add_nonneg (hu_nn j x) (hv_nn x)) α)]
        exact hsum_pt x)
  have hS_le : (∫ x, (u x + v x) ^ α) ≤ C1 := by
    calc (∫ x, (u x + v x) ^ α) ≤ ∫ x, (2 : ℝ) ^ α * ((u x) ^ α + (v x) ^ α) :=
          integral_mono hsum_int (((hu_α j).add hv_α).const_mul _) hsum_pt
      _ = (2 : ℝ) ^ α * ((∫ x, (u x) ^ α) + ∫ x, (v x) ^ α) := by
          rw [integral_const_mul, integral_add (hu_α j) hv_α]
      _ ≤ C1 := mul_le_mul_of_nonneg_left (add_le_add (hu_bound j) le_rfl) (by positivity)
  rcases eq_or_lt_of_le hΔ_nn with hΔ0 | hΔ_pos
  · have hae0 := (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) α) hdiff_int).mp hΔ0.symm
    have heq_ae : (fun x => (u x) ^ α) =ᵐ[volume] (fun x => (v x) ^ α) := by
      filter_upwards [hae0] with x hx
      change |u x - v x| ^ α = 0 at hx
      rw [sub_eq_zero.mp (abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hα0.ne').mp hx))]
    rw [integral_congr_ae heq_ae, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hC1_pos.le _)) (Real.rpow_nonneg hΔ_nn _)
  · have hamgm : ∀ x, |(u x) ^ α - (v x) ^ α| ≤
        α * C1 ^ ((α - 1) / α) * Δ ^ (1 / α) *
          (((α - 1) / α) * ((u x + v x) ^ α / C1) + (1 / α) * (|u x - v x| ^ α / Δ)) := fun x => by
      have h1 := Real.geom_mean_le_arith_mean2_weighted
        (w₁ := (α - 1) / α) (w₂ := 1 / α)
        (show 0 ≤ (α - 1) / α by positivity) (show 0 ≤ 1 / α by positivity)
        (div_nonneg (Real.rpow_nonneg (add_nonneg (hu_nn j x) (hv_nn x)) α) hC1_pos.le)
        (div_nonneg (Real.rpow_nonneg (abs_nonneg (u x - v x)) α) hΔ_pos.le)
        (by field_simp [hα0.ne']; ring)
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hC1_pos.le ((α - 1) / α))) (Real.rpow_nonneg hΔ_pos.le (1 / α)))
      refine (hmvt (u x) (v x) (hu_nn j x) (hv_nn x)).trans (le_trans (le_of_eq ?_) h2)
      rw [Real.div_rpow (Real.rpow_nonneg (add_nonneg (hu_nn j x) (hv_nn x)) α) hC1_pos.le,
        Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) α) hΔ_pos.le,
        ← Real.rpow_mul (add_nonneg (hu_nn j x) (hv_nn x)), ← Real.rpow_mul (abs_nonneg _),
        mul_div_cancel₀ _ hα0.ne', mul_one_div_cancel hα0.ne', Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hC1_pos _).ne', (Real.rpow_pos_of_pos hΔ_pos _).ne']; ring
    have hrhs_int : Integrable (fun x => α * C1 ^ ((α - 1) / α) * Δ ^ (1 / α) *
        (((α - 1) / α) * ((u x + v x) ^ α / C1) + (1 / α) * (|u x - v x| ^ α / Δ))) volume :=
      (((hsum_int.div_const C1).const_mul _).add ((hdiff_int.div_const Δ).const_mul _)).const_mul _
    calc |(∫ x, (u x) ^ α) - ∫ x, (v x) ^ α|
        = |∫ x, ((u x) ^ α - (v x) ^ α)| := by rw [← integral_sub (hu_α j) hv_α]
      _ ≤ ∫ x, |(u x) ^ α - (v x) ^ α| := abs_integral_le_integral_abs
      _ ≤ ∫ x, α * C1 ^ ((α - 1) / α) * Δ ^ (1 / α) *
            (((α - 1) / α) * ((u x + v x) ^ α / C1) + (1 / α) * (|u x - v x| ^ α / Δ)) :=
          integral_mono ((hu_α j).sub hv_α).abs hrhs_int hamgm
      _ = α * C1 ^ ((α - 1) / α) * Δ ^ (1 / α) *
            (((α - 1) / α) * ((∫ x, (u x + v x) ^ α) / C1) + (1 / α) * (Δ / Δ)) := by
          rw [integral_const_mul, integral_add ((hsum_int.div_const C1).const_mul _) ((hdiff_int.div_const Δ).const_mul _),
            integral_const_mul, integral_const_mul, integral_div, integral_div]
      _ ≤ α * C1 ^ ((α - 1) / α) * Δ ^ (1 / α) * (((α - 1) / α) * 1 + (1 / α) * 1) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ (by rw [div_self hΔ_pos.ne'])) (by positivity)
          exact mul_le_mul_of_nonneg_left ((div_le_one hC1_pos).mpr hS_le) (by positivity)
      _ = α * C1 ^ ((α - 1) / α) * Δ ^ α⁻¹ := by
          have : ((α - 1) / α) * 1 + (1 / α) * 1 = 1 := by field_simp [hα0.ne']; ring
          rw [this, mul_one, one_div]

set_option maxHeartbeats 400000 in
/-- **Lemma 2 (`lem:compactness`, Two-Factor Radial Compactness and Mass/Norm Restoration):**
Given radially symmetric nonincreasing pairs `(f_j, g_j)` in `P_α(ℝ^d)` with `A_j + B_j = 1`,
`A_j → A > 0`, `B_j → B > 0`, `β_j → β ∈ (0, ∞)`, and `R_{β_j}(f_j, g_j) → L ∈ (0, ∞)`,
there exist a strictly increasing subsequence `σ` and radially symmetric nonincreasing nonnegative
`f, g ∈ L¹(ℝ^d) ∩ L^α(ℝ^d)` with positive masses `m = ∫ f ∈ (0, 1]`, `n = ∫ g ∈ (0, 1]` satisfying
all three parts of Lemma 2 (strong `L^p` convergence for `p ∈ (1, α)`, strong `L^α` convergence of
convolutions, the restoration inequality `eq:restoration` with both strictness criteria, and strong
`L¹ ∩ L^α` convergence when `R_β(f̃, g̃) ≥ L`). -/
theorem lem_compactness {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 1 < α)
    (f_seq g_seq : ℕ → Density d)
    (hf_rad : ∀ j, IsRadialNoninc (f_seq j).pdf)
    (hg_rad : ∀ j, IsRadialNoninc (g_seq j).pdf)
    (hf_fin : ∀ j, HasFiniteRenyiEntropy α (f_seq j))
    (hg_fin : ∀ j, HasFiniteRenyiEntropy α (g_seq j))
    (hnorm : ∀ j, renyiPower α (f_seq j) + renyiPower α (g_seq j) = 1)
    {A B β L : ℝ} (hA : 0 < A) (hB : 0 < B) (hβ : 0 < β) (hL : 0 < L)
    (β_seq : ℕ → ℝ) (hβ_pos : ∀ j, 0 < β_seq j)
    (hA_lim : Tendsto (fun j => renyiPower α (f_seq j)) atTop (𝓝 A))
    (hB_lim : Tendsto (fun j => renyiPower α (g_seq j)) atTop (𝓝 B))
    (hβ_lim : Tendsto β_seq atTop (𝓝 β))
    (hL_lim : Tendsto (fun j => repiRatio α (β_seq j) (f_seq j) (g_seq j)) atTop (𝓝 L)) :
    ∃ (σ : ℕ → ℕ) (f g : (Fin d → ℝ) → ℝ) (f_tilde g_tilde : Density d),
      StrictMono σ ∧
      IsRadialNonincPos f ∧ IsRadialNonincPos g ∧
      (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧
      Integrable f volume ∧ Integrable g volume ∧
      Integrable (fun x => (f x) ^ α) volume ∧ Integrable (fun x => (g x) ^ α) volume ∧
      0 < ∫ x, f x ∧ (∫ x, f x) ≤ 1 ∧
      0 < ∫ x, g x ∧ (∫ x, g x) ≤ 1 ∧
      (∀ x, f_tilde.pdf x = f x / ∫ y, f y) ∧
      (∀ x, g_tilde.pdf x = g x / ∫ y, g y) ∧
      HasFiniteRenyiEntropy α f_tilde ∧ HasFiniteRenyiEntropy α g_tilde ∧
      -- Part 1: a.e. convergence, strong `L^p` convergence for `p ∈ (1, α)`, strong `L^α` conv convergence
      (∀ᵐ x : Fin d → ℝ ∂volume, Tendsto (fun j => (f_seq (σ j)).pdf x) atTop (𝓝 (f x))) ∧
      (∀ᵐ x : Fin d → ℝ ∂volume, Tendsto (fun j => (g_seq (σ j)).pdf x) atTop (𝓝 (g x))) ∧
      (∀ p : ℝ, 1 < p → p < α →
        Tendsto (fun j => ∫ x, |(f_seq (σ j)).pdf x - f x| ^ p) atTop (𝓝 0) ∧
        Tendsto (fun j => ∫ x, |(g_seq (σ j)).pdf x - g x| ^ p) atTop (𝓝 0)) ∧
      Tendsto (fun j => ∫ x, |(convDensityD (f_seq (σ j)) (g_seq (σ j))).pdf x - ∫ y, f y * g (x - y)| ^ α)
        atTop (𝓝 0) ∧
      -- Part 2: restoration inequality `eq:restoration` + strictness
      (let k := 2 * α / ((d : ℝ) * (α - 1))
       let m := ∫ x, f x
       let n := ∫ x, g x
       let Q := L * powerMean β A B
       repiRatio α β f_tilde g_tilde ≤ (m * n) ^ k * Q / powerMean β (m ^ k * A) (n ^ k * B) ∧
       (m * n) ^ k * Q / powerMean β (m ^ k * A) (n ^ k * B) = Q / powerMean β (A / n ^ k) (B / m ^ k) ∧
       Q / powerMean β (A / n ^ k) (B / m ^ k) ≤ L ∧
       ((∫ x, (f x) ^ α) ^ (1 / α) < A ^ (-(1 / k)) ∨ (∫ x, (g x) ^ α) ^ (1 / α) < B ^ (-(1 / k)) →
         repiRatio α β f_tilde g_tilde < (m * n) ^ k * Q / powerMean β (m ^ k * A) (n ^ k * B)) ∧
       (m < 1 ∨ n < 1 → Q / powerMean β (A / n ^ k) (B / m ^ k) < L)) ∧
      -- Part 3: equality case gives `m = n = 1`, `R_β(f̃, g̃) = L`, strong `L¹ ∩ L^α` convergence
      (L ≤ repiRatio α β f_tilde g_tilde →
        (∫ x, f x) = 1 ∧ (∫ x, g x) = 1 ∧ repiRatio α β f_tilde g_tilde = L ∧
        Tendsto (fun j => ∫ x, |(f_seq (σ j)).pdf x - f x|) atTop (𝓝 0) ∧
        Tendsto (fun j => ∫ x, |(g_seq (σ j)).pdf x - g x|) atTop (𝓝 0) ∧
        Tendsto (fun j => ∫ x, |(f_seq (σ j)).pdf x - f x| ^ α) atTop (𝓝 0) ∧
        Tendsto (fun j => ∫ x, |(g_seq (σ j)).pdf x - g x| ^ α) atTop (𝓝 0)) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set k : ℝ := 2 * α / ((d : ℝ) * (α - 1))
  have hk_pos : 0 < k := by positivity
  -- Pass to a tail `j ≥ J0` where `A_j ≥ A/2` and `B_j ≥ B/2`, giving uniform `L^α` bound `D`!
  have hA_ev : ∀ᶠ j in atTop, A / 2 < renyiPower α (f_seq j) :=
    (tendsto_order.mp hA_lim).1 (A / 2) (by linarith)
  have hB_ev : ∀ᶠ j in atTop, B / 2 < renyiPower α (g_seq j) :=
    (tendsto_order.mp hB_lim).1 (B / 2) (by linarith)
  obtain ⟨J0, hJ0⟩ := eventually_atTop.mp (hA_ev.and hB_ev)
  set c_min := min (A / 2) (B / 2)
  have hc_min_pos : 0 < c_min := lt_min (by linarith) (by linarith)
  set D := c_min ^ (-(1 / k))
  have hD_pos : 0 < D := Real.rpow_pos_of_pos hc_min_pos _
  have hD_bound : ∀ j, J0 ≤ j →
      renyiNormPow α (f_seq j) ≤ D ^ α ∧ renyiNormPow α (g_seq j) ≤ D ^ α := by
    intro j hj
    have hnorm_of_power : ∀ u : Density d, HasFiniteRenyiEntropy α u → c_min ≤ renyiPower α u →
        renyiNormPow α u ≤ D ^ α := by
      intro u hu hcu
      rw [renyiPower_eq_rpow hd hα hu] at hcu
      have hupos : 0 < renyiNormPow α u := renyiNormPow_pos hα0 hu
      have hexp : 2 / ((d : ℝ) * (α - 1)) = k / α := by dsimp only [k]; field_simp [hα0.ne']
      rw [hexp] at hcu
      -- `c_min ≤ (renyiNormPow α u)^(-k/α)` implies `renyiNormPow α u ≤ c_min^(-α/k) = D^α`!
      have h1 := Real.rpow_le_rpow hc_min_pos.le hcu (show 0 ≤ α / k by positivity)
      rw [← Real.rpow_mul hupos.le, show -(k / α) * (α / k) = -(1 : ℝ) by field_simp [hα0.ne', hk_pos.ne'],
        Real.rpow_neg_one] at h1
      have h2 := inv_anti₀ (Real.rpow_pos_of_pos hc_min_pos _) h1
      rw [inv_inv] at h2
      refine h2.trans_eq ?_
      dsimp only [D]
      rw [← Real.rpow_mul hc_min_pos.le, ← Real.rpow_neg hc_min_pos.le]
      congr 1; ring
    exact ⟨hnorm_of_power _ (hf_fin j) (le_trans (min_le_left _ _) (hJ0 j hj).1.le),
      hnorm_of_power _ (hg_fin j) (le_trans (min_le_right _ _) (hJ0 j hj).2.le)⟩
  -- Apply Helly's selection twice: first to `f_seq (J0 + j)`, then to `g_seq` along that subsequence!
  let e0 : Fin d → ℝ := fun i => if i = ⟨0, hd⟩ then 1 else 0
  have he0_norm : euclidNorm e0 = 1 := by
    unfold euclidNorm euclidNormSq e0
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hre0_norm : ∀ r : ℝ, 0 < r → euclidNorm (r • e0) = r := fun r hr => by
    unfold euclidNorm euclidNormSq
    have : ∑ i : Fin d, ((r • e0) i) ^ 2 = r ^ 2 * ∑ i : Fin d, (e0 i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [this, show ∑ i : Fin d, (e0 i) ^ 2 = 1 from by have := congrArg (· ^ 2) he0_norm; rwa [euclidNorm_sq, one_pow] at this,
      mul_one, Real.sqrt_sq hr.le]
  let M : ℝ → ℝ := fun r => (ballVol d * r ^ d)⁻¹
  have hrad_le_M : ∀ (u : Density d) (hu_rad : IsRadialNoninc u.pdf) (hu_fin : HasFiniteRenyiEntropy α u)
      (hu_D : renyiNormPow α u ≤ D ^ α) (r : ℝ), 0 < r → u.pdf (r • e0) ≤ M r := by
    intro u hu_rad hu_fin hu_D r hr
    have h1 := radial_envelope_bound hα hD_pos hu_rad hu_fin hu_D (x := r • e0) (by rw [hre0_norm r hr]; exact hr)
    unfold radialEnvelope at h1
    rw [hre0_norm r hr, if_neg hr.ne'] at h1
    exact h1.trans (min_le_left _ _)
  obtain ⟨σ₁, ψ_f, hσ₁_mono, hψf_nn, hψf_anti, D_f, hDf_cnt, hψf_conv⟩ :=
    helly_selection_pos (M := M) (fun j r => (f_seq (J0 + j)).pdf (r • e0))
      (fun j r _ => (f_seq (J0 + j)).nonneg _)
      (fun j r hr => hrad_le_M _ (hf_rad _) (hf_fin _) (hD_bound _ (Nat.le_add_right J0 j)).1 r hr)
      (fun j r₁ r₂ hr₁ h12 => hf_rad _ (r₁ • e0) (r₂ • e0)
        (by rw [hre0_norm r₁ hr₁, hre0_norm r₂ (lt_of_lt_of_le hr₁ h12)]; exact h12))
  obtain ⟨σ₂, ψ_g, hσ₂_mono, hψg_nn, hψg_anti, D_g, hDg_cnt, hψg_conv⟩ :=
    helly_selection_pos (M := M) (fun j r => (g_seq (J0 + σ₁ j)).pdf (r • e0))
      (fun j r _ => (g_seq (J0 + σ₁ j)).nonneg _)
      (fun j r hr => hrad_le_M _ (hg_rad _) (hg_fin _) (hD_bound _ (Nat.le_add_right J0 _)).2 r hr)
      (fun j r₁ r₂ hr₁ h12 => hg_rad _ (r₁ • e0) (r₂ • e0)
        (by rw [hre0_norm r₁ hr₁, hre0_norm r₂ (lt_of_lt_of_le hr₁ h12)]; exact h12))
  -- Combined subsequence `σ j = J0 + σ₁ (σ₂ j)`
  let σ : ℕ → ℕ := fun j => J0 + σ₁ (σ₂ j)
  have hσ_mono : StrictMono σ := fun a b hab => Nat.add_lt_add_left (hσ₁_mono (hσ₂_mono hab)) J0
  have hσ_ge : ∀ j, J0 ≤ σ j := fun j => Nat.le_add_right J0 _
  -- Define limit functions `f x = if euclidNorm x = 0 then 0 else ψ_f (euclidNorm x)` and similarly `g`
  let f : (Fin d → ℝ) → ℝ := fun x => if euclidNorm x = 0 then 0 else ψ_f (euclidNorm x)
  let g : (Fin d → ℝ) → ℝ := fun x => if euclidNorm x = 0 then 0 else ψ_g (euclidNorm x)
  have hf_nn : ∀ x, 0 ≤ f x := fun x => by
    dsimp only [f]; split_ifs with h0
    · exact le_rfl
    · exact hψf_nn _ (lt_of_le_of_ne (euclidNorm_nonneg x) (Ne.symm h0))
  have hg_nn : ∀ x, 0 ≤ g x := fun x => by
    dsimp only [g]; split_ifs with h0
    · exact le_rfl
    · exact hψg_nn _ (lt_of_le_of_ne (euclidNorm_nonneg x) (Ne.symm h0))
  have hf_rad_lim : IsRadialNonincPos f := fun x y hx hxy => by
    have hy : 0 < euclidNorm y := lt_of_lt_of_le hx hxy
    dsimp only [f]; rw [if_neg hx.ne', if_neg hy.ne']; exact hψf_anti _ _ hx hxy
  have hg_rad_lim : IsRadialNonincPos g := fun x y hx hxy => by
    have hy : 0 < euclidNorm y := lt_of_lt_of_le hx hxy
    dsimp only [g]; rw [if_neg hx.ne', if_neg hy.ne']; exact hψg_anti _ _ hx hxy
  -- Show a.e. convergence `f_seq (σ j) → f` and `g_seq (σ j) → g`
  have hnull_of_cnt : ∀ Dset : Set ℝ, Dset.Countable →
      volume { x : Fin d → ℝ | euclidNorm x ∈ Dset } = 0 := fun Dset hcnt => by
    have heq : { x : Fin d → ℝ | euclidNorm x ∈ Dset } = ⋃ r ∈ Dset, { x : Fin d → ℝ | euclidNorm x = r } := by
      ext x; simp
    rw [heq]
    exact (measure_biUnion_null_iff hcnt).mpr fun r _ => volume_sphere_zero hd r
  have hae_f : ∀ᵐ x : Fin d → ℝ ∂volume, Tendsto (fun j => (f_seq (σ j)).pdf x) atTop (𝓝 (f x)) := by
    have hzero : volume ({ x : Fin d → ℝ | euclidNorm x = 0 } ∪ { x : Fin d → ℝ | euclidNorm x ∈ D_f }) = 0 :=
      measure_union_null (volume_sphere_zero hd 0) (hnull_of_cnt D_f hDf_cnt)
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hzero
    by_contra hnot
    simp only [mem_union, mem_setOf_eq, not_or] at hnot
    have hr_pos : 0 < euclidNorm x := lt_of_le_of_ne (euclidNorm_nonneg x) (Ne.symm hnot.1)
    have heq_f : ∀ j, (f_seq (σ j)).pdf x = (f_seq (J0 + σ₁ (σ₂ j))).pdf ((euclidNorm x) • e0) := fun j =>
      (hf_rad (σ j)).eq_of_norm_eq (by rw [hre0_norm _ hr_pos])
    have hlim := (hψf_conv (euclidNorm x) hr_pos hnot.2).comp hσ₂_mono.tendsto_atTop
    have hfx : f x = ψ_f (euclidNorm x) := by dsimp only [f]; rw [if_neg hr_pos.ne']
    exact hx (by simpa only [heq_f, hfx, Function.comp_def] using hlim)
  have hae_g : ∀ᵐ x : Fin d → ℝ ∂volume, Tendsto (fun j => (g_seq (σ j)).pdf x) atTop (𝓝 (g x)) := by
    have hzero : volume ({ x : Fin d → ℝ | euclidNorm x = 0 } ∪ { x : Fin d → ℝ | euclidNorm x ∈ D_g }) = 0 :=
      measure_union_null (volume_sphere_zero hd 0) (hnull_of_cnt D_g hDg_cnt)
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hzero
    by_contra hnot
    simp only [mem_union, mem_setOf_eq, not_or] at hnot
    have hr_pos : 0 < euclidNorm x := lt_of_le_of_ne (euclidNorm_nonneg x) (Ne.symm hnot.1)
    have heq_g : ∀ j, (g_seq (σ j)).pdf x = (g_seq (J0 + σ₁ (σ₂ j))).pdf ((euclidNorm x) • e0) := fun j =>
      (hg_rad (σ j)).eq_of_norm_eq (by rw [hre0_norm _ hr_pos])
    have hlim := hψg_conv (euclidNorm x) hr_pos hnot.2
    have hgx : g x = ψ_g (euclidNorm x) := by dsimp only [g]; rw [if_neg hr_pos.ne']
    exact hx (by simpa only [heq_g, hgx] using hlim)
  -- Measurability of `f, g` as a.e. limits
  have hf_meas : AEStronglyMeasurable f volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (f_seq (σ j)).integrable.aestronglyMeasurable) hae_f
  have hg_meas : AEStronglyMeasurable g volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (g_seq (σ j)).integrable.aestronglyMeasurable) hae_g
  -- Envelope bounds a.e. for `f_seq (σ j), g_seq (σ j), f, g`
  have hzero_ae : ∀ᵐ x : Fin d → ℝ ∂volume, 0 < euclidNorm x := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) (volume_sphere_zero hd 0)
    simp only [mem_setOf_eq, not_lt] at hx ⊢
    exact le_antisymm hx (euclidNorm_nonneg x)
  have hf_env : ∀ j, ∀ᵐ x : Fin d → ℝ ∂volume, (f_seq (σ j)).pdf x ≤ radialEnvelope d α D x := fun j => by
    filter_upwards [hzero_ae] with x hx
    exact radial_envelope_bound hα hD_pos (hf_rad _) (hf_fin _) (hD_bound _ (hσ_ge j)).1 hx
  have hg_env : ∀ j, ∀ᵐ x : Fin d → ℝ ∂volume, (g_seq (σ j)).pdf x ≤ radialEnvelope d α D x := fun j => by
    filter_upwards [hzero_ae] with x hx
    exact radial_envelope_bound hα hD_pos (hg_rad _) (hg_fin _) (hD_bound _ (hσ_ge j)).2 hx
  have hf_lim_env : ∀ᵐ x : Fin d → ℝ ∂volume, f x ≤ radialEnvelope d α D x := by
    filter_upwards [hzero_ae, hae_f] with x hx hlim
    exact le_of_tendsto hlim (Eventually.of_forall fun j =>
      radial_envelope_bound hα hD_pos (hf_rad _) (hf_fin _) (hD_bound _ (hσ_ge j)).1 hx)
  have hg_lim_env : ∀ᵐ x : Fin d → ℝ ∂volume, g x ≤ radialEnvelope d α D x := by
    filter_upwards [hzero_ae, hae_g] with x hx hlim
    exact le_of_tendsto hlim (Eventually.of_forall fun j =>
      radial_envelope_bound hα hD_pos (hg_rad _) (hg_fin _) (hD_bound _ (hσ_ge j)).2 hx)
  -- Strong `L^p` convergence for all `p ∈ (1, α)` via DCT with `2^p * Ψ^p`!
  have hLp_conv : ∀ p : ℝ, 1 < p → p < α →
      Tendsto (fun j => ∫ x, |(f_seq (σ j)).pdf x - f x| ^ p) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ x, |(g_seq (σ j)).pdf x - g x| ^ p) atTop (𝓝 0) := by
    intro p hp1 hpα
    have hp0 : 0 < p := by linarith
    have hΨp := integrable_radialEnvelope_rpow hd hα hD_pos hp1 hpα
    have hdom := hΨp.const_mul ((2 : ℝ) ^ p)
    have hgo : ∀ (u_seq : ℕ → Density d) (u : (Fin d → ℝ) → ℝ),
        (∀ x, 0 ≤ u x) → AEStronglyMeasurable u volume →
        (∀ᵐ x, Tendsto (fun j => (u_seq (σ j)).pdf x) atTop (𝓝 (u x))) →
        (∀ j, ∀ᵐ x, (u_seq (σ j)).pdf x ≤ radialEnvelope d α D x) →
        (∀ᵐ x, u x ≤ radialEnvelope d α D x) →
        Tendsto (fun j => ∫ x, |(u_seq (σ j)).pdf x - u x| ^ p) atTop (𝓝 0) := by
      intro u_seq u hu_nn hu_meas hae_u hu_env hu_lim_env
      have h0 : (0 : ℝ) = ∫ _ : Fin d → ℝ, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun x => (2 : ℝ) ^ p * (radialEnvelope d α D x) ^ p)
        (fun j => ((Real.continuous_rpow_const hp0.le).comp continuous_abs).comp_aestronglyMeasurable
          ((u_seq (σ j)).integrable.aestronglyMeasurable.sub hu_meas))
        hdom (fun j => ?_) ?_
      · filter_upwards [hu_env j, hu_lim_env] with x h1 h2
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
        have habs : |(u_seq (σ j)).pdf x - u x| ≤ 2 * radialEnvelope d α D x := by
          rw [abs_le]
          constructor <;> linarith [(u_seq (σ j)).nonneg x, hu_nn x, radialEnvelope_nonneg d α hD_pos.le x]
        calc |(u_seq (σ j)).pdf x - u x| ^ p
            ≤ (2 * radialEnvelope d α D x) ^ p := Real.rpow_le_rpow (abs_nonneg _) habs hp0.le
          _ = (2 : ℝ) ^ p * (radialEnvelope d α D x) ^ p :=
              Real.mul_rpow (by norm_num) (radialEnvelope_nonneg d α hD_pos.le x)
      · filter_upwards [hae_u] with x hx
        have h1 : Tendsto (fun j => |(u_seq (σ j)).pdf x - u x| ^ p) atTop (𝓝 (|u x - u x| ^ p)) :=
          ((hx.sub tendsto_const_nhds).abs).rpow_const (Or.inr hp0.le)
        simpa [Real.zero_rpow hp0.ne'] using h1
    exact ⟨hgo f_seq f hf_nn hf_meas hae_f hf_env hf_lim_env,
      hgo g_seq g hg_nn hg_meas hae_g hg_env hg_lim_env⟩
  -- Strong `L^α` convergence of convolutions `f_j * g_j → f * g` using `p0 = 2α/(α+1) ∈ (1, α)`!
  set p0 := 2 * α / (α + 1)
  have hp0_1 : 1 < p0 := by dsimp only [p0]; rw [one_lt_div (by linarith)]; linarith
  have hp0_α : p0 < α := by dsimp only [p0]; rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hp0_pos : 0 < p0 := by linarith
  have hΨp0 := integrable_radialEnvelope_rpow hd hα hD_pos hp0_1 hp0_α
  have hLp_of_env : ∀ (u : (Fin d → ℝ) → ℝ), (∀ x, 0 ≤ u x) → AEStronglyMeasurable u volume →
      (∀ᵐ x, u x ≤ radialEnvelope d α D x) → Integrable (fun x => |u x| ^ p0) volume := by
    intro u hu_nn hu_meas hu_env
    refine hΨp0.mono' (((Real.continuous_rpow_const hp0_pos.le).comp continuous_abs).comp_aestronglyMeasurable hu_meas) ?_
    filter_upwards [hu_env] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p0), abs_of_nonneg (hu_nn x)]
    exact Real.rpow_le_rpow (hu_nn x) hx hp0_pos.le
  have hfp0 : Integrable (fun x => |f x| ^ p0) volume := hLp_of_env f hf_nn hf_meas hf_lim_env
  have hgp0 : Integrable (fun x => |g x| ^ p0) volume := hLp_of_env g hg_nn hg_meas hg_lim_env
  have hfjp0 : ∀ j, Integrable (fun x => |(f_seq (σ j)).pdf x| ^ p0) volume := fun j =>
    hLp_of_env _ (f_seq (σ j)).nonneg (f_seq (σ j)).integrable.aestronglyMeasurable (hf_env j)
  have hgjp0 : ∀ j, Integrable (fun x => |(g_seq (σ j)).pdf x| ^ p0) volume := fun j =>
    hLp_of_env _ (g_seq (σ j)).nonneg (g_seq (σ j)).integrable.aestronglyMeasurable (hg_env j)
  have hconv_Lα : Tendsto (fun j => ∫ x, |(convDensityD (f_seq (σ j)) (g_seq (σ j))).pdf x -
      ∫ y, f y * g (x - y)| ^ α) atTop (𝓝 0) := by
    have ⟨hf_p0_lim, hg_p0_lim⟩ := hLp_conv p0 hp0_1 hp0_α
    -- Bound `|(f_j * g_j)(x) - (f * g)(x)|^α ≤ 2^α (|((f_j - f) * g_j)(x)|^α + |(f * (g_j - g))(x)|^α)`!
    have hC_Ψ := ∫ x, (radialEnvelope d α D x) ^ p0
    have hgj_le_C : ∀ j, (∫ x, |(g_seq (σ j)).pdf x| ^ p0) ≤ ∫ x, (radialEnvelope d α D x) ^ p0 := fun j =>
      integral_mono_ae (hgjp0 j) hΨp0 (by
        filter_upwards [hg_env j] with x hx
        rw [abs_of_nonneg ((g_seq (σ j)).nonneg x)]
        exact Real.rpow_le_rpow ((g_seq (σ j)).nonneg x) hx hp0_pos.le)
    have hstep_bound : ∀ j,
        (∫ x, |(convDensityD (f_seq (σ j)) (g_seq (σ j))).pdf x - ∫ y, f y * g (x - y)| ^ α) ≤
        (2 : ℝ) ^ α *
          ((∫ x, |(f_seq (σ j)).pdf x - f x| ^ p0) ^ ((α + 1) / 2) *
            (∫ x, (radialEnvelope d α D x) ^ p0) ^ ((α + 1) / 2) +
           (∫ x, |f x| ^ p0) ^ ((α + 1) / 2) *
            (∫ x, |(g_seq (σ j)).pdf x - g x| ^ p0) ^ ((α + 1) / 2)) := by
      intro j
      have hdf_p0 : Integrable (fun x => |(f_seq (σ j)).pdf x - f x| ^ p0) volume := by
        refine (hΨp0.const_mul ((2 : ℝ) ^ p0)).mono'
          (((Real.continuous_rpow_const hp0_pos.le).comp continuous_abs).comp_aestronglyMeasurable
            ((f_seq (σ j)).integrable.aestronglyMeasurable.sub hf_meas)) ?_
        filter_upwards [hf_env j, hf_lim_env] with x h1 h2
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p0)]
        have habs : |(f_seq (σ j)).pdf x - f x| ≤ 2 * radialEnvelope d α D x := by
          rw [abs_le]; constructor <;> linarith [(f_seq (σ j)).nonneg x, hf_nn x, radialEnvelope_nonneg d α hD_pos.le x]
        calc |(f_seq (σ j)).pdf x - f x| ^ p0 ≤ (2 * radialEnvelope d α D x) ^ p0 :=
              Real.rpow_le_rpow (abs_nonneg _) habs hp0_pos.le
          _ = (2 : ℝ) ^ p0 * (radialEnvelope d α D x) ^ p0 :=
              Real.mul_rpow (by norm_num) (radialEnvelope_nonneg d α hD_pos.le x)
      have hdg_p0 : Integrable (fun x => |(g_seq (σ j)).pdf x - g x| ^ p0) volume := by
        refine (hΨp0.const_mul ((2 : ℝ) ^ p0)).mono'
          (((Real.continuous_rpow_const hp0_pos.le).comp continuous_abs).comp_aestronglyMeasurable
            ((g_seq (σ j)).integrable.aestronglyMeasurable.sub hg_meas)) ?_
        filter_upwards [hg_env j, hg_lim_env] with x h1 h2
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p0)]
        have habs : |(g_seq (σ j)).pdf x - g x| ≤ 2 * radialEnvelope d α D x := by
          rw [abs_le]; constructor <;> linarith [(g_seq (σ j)).nonneg x, hg_nn x, radialEnvelope_nonneg d α hD_pos.le x]
        calc |(g_seq (σ j)).pdf x - g x| ^ p0 ≤ (2 * radialEnvelope d α D x) ^ p0 :=
              Real.rpow_le_rpow (abs_nonneg _) habs hp0_pos.le
          _ = (2 : ℝ) ^ p0 * (radialEnvelope d α D x) ^ p0 :=
              Real.mul_rpow (by norm_num) (radialEnvelope_nonneg d α hD_pos.le x)
      have ⟨hY1_int, hY1_le⟩ := young_conv_LAlpha_le_Lp hα
        ((f_seq (σ j)).integrable.aestronglyMeasurable.sub hf_meas)
        (g_seq (σ j)).integrable.aestronglyMeasurable hdf_p0 (hgjp0 j)
      have ⟨hY2_int, hY2_le⟩ := young_conv_LAlpha_le_Lp hα
        hf_meas ((g_seq (σ j)).integrable.aestronglyMeasurable.sub hg_meas) hfp0 hdg_p0
      -- Show a.e. `|(f_j * g_j)(x) - (f * g)(x)| ≤ |((f_j - f) * g_j)(x)| + |(f * (g_j - g))(x)|`
      -- (because `f_j(y) g_j(x-y)`, `f(y) g_j(x-y)`, `f(y) g(x-y)` are all integrable in `y` for a.e. `x`!)
      have hprod_int : ∀ (u v : (Fin d → ℝ) → ℝ),
          AEStronglyMeasurable u volume → AEStronglyMeasurable v volume →
          Integrable (fun x => |u x| ^ p0) volume → Integrable (fun x => |v x| ^ p0) volume →
          ∀ᵐ x : Fin d → ℝ ∂volume, Integrable (fun y => u y * v (x - y)) volume := by
        intro u v hu hv hup hvp
        have hbase : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => |u q.2| ^ p0 * |v q.1| ^ p0)
            (volume.prod volume) := by simpa [mul_comm] using hvp.mul_prod hup
        have hpr : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => |u q.2| ^ p0 * |v (q.1 - q.2)| ^ p0)
            (volume.prod volume) :=
          ((measurePreserving_shearSub d).integrable_comp_emb (shearSubEquiv d).measurableEmbedding).mpr hbase
        filter_upwards [hpr.prod_right_ae] with x hx
        have hvy : Integrable (fun y => |v (x - y)| ^ p0) volume :=
          ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb (MeasurableEquiv.subLeft x).measurableEmbedding).mpr hvp
        set θ := (α - 1) / (2 * α)
        have hθ_pos : 0 < θ := by positivity
        have hsum1 : 1 / α + θ + θ = 1 := by dsimp only [θ]; field_simp [hα0.ne']; ring
        have hexp : p0 * (1 / α) + p0 * θ = 1 := by
          dsimp only [p0, θ]; field_simp [hα0.ne', (show α + 1 ≠ 0 by linarith)]; ring
        refine (((hx.const_mul (1 / α)).add (hup.const_mul θ)).add (hvy.const_mul θ)).mono'
          (hu.mul (hv.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving))
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := Real.geom_mean_le_arith_mean3_weighted (by positivity) hθ_pos.le hθ_pos.le
          (show (0 : ℝ) ≤ |u y| ^ p0 * |v (x - y)| ^ p0 by positivity)
          (show (0 : ℝ) ≤ |u y| ^ p0 by positivity) (show (0 : ℝ) ≤ |v (x - y)| ^ p0 by positivity) hsum1
        refine le_trans (le_of_eq ?_) h1
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
          ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
        calc |u y| * |v (x - y)|
            = |u y| ^ (p0 * (1 / α) + p0 * θ) * |v (x - y)| ^ (p0 * (1 / α) + p0 * θ) := by
              rw [hexp, Real.rpow_one, Real.rpow_one]
          _ = |u y| ^ (p0 * (1 / α)) * |v (x - y)| ^ (p0 * (1 / α)) * |u y| ^ (p0 * θ) * |v (x - y)| ^ (p0 * θ) := by
              rw [Real.rpow_add' (abs_nonneg _) (by linarith), Real.rpow_add' (abs_nonneg _) (by linarith)]; ring
      have hae_split : ∀ᵐ x : Fin d → ℝ ∂volume,
          |(convDensityD (f_seq (σ j)) (g_seq (σ j))).pdf x - ∫ y, f y * g (x - y)| ^ α ≤
          (2 : ℝ) ^ α * (|∫ y, ((f_seq (σ j)).pdf y - f y) * (g_seq (σ j)).pdf (x - y)| ^ α +
            |∫ y, f y * ((g_seq (σ j)).pdf (x - y) - g (x - y))| ^ α) := by
        filter_upwards [hprod_int _ _ (f_seq (σ j)).integrable.aestronglyMeasurable (g_seq (σ j)).integrable.aestronglyMeasurable (hfjp0 j) (hgjp0 j),
          hprod_int _ _ hf_meas (g_seq (σ j)).integrable.aestronglyMeasurable hfp0 (hgjp0 j),
          hprod_int _ _ hf_meas hg_meas hfp0 hgp0] with x h1 h2 h3
        have hdiff : (convDensityD (f_seq (σ j)) (g_seq (σ j))).pdf x - ∫ y, f y * g (x - y) =
            (∫ y, ((f_seq (σ j)).pdf y - f y) * (g_seq (σ j)).pdf (x - y)) +
            (∫ y, f y * ((g_seq (σ j)).pdf (x - y) - g (x - y))) := by
          change (∫ y, (f_seq (σ j)).pdf y * (g_seq (σ j)).pdf (x - y)) - (∫ y, f y * g (x - y)) = _
          have hs1 : (∫ y, ((f_seq (σ j)).pdf y - f y) * (g_seq (σ j)).pdf (x - y)) =
              (∫ y, (f_seq (σ j)).pdf y * (g_seq (σ j)).pdf (x - y)) - ∫ y, f y * (g_seq (σ j)).pdf (x - y) := by
            simp_rw [sub_mul]; exact integral_sub h1 h2
          have hs2 : (∫ y, f y * ((g_seq (σ j)).pdf (x - y) - g (x - y))) =
              (∫ y, f y * (g_seq (σ j)).pdf (x - y)) - ∫ y, f y * g (x - y) := by
            simp_rw [mul_sub]; exact integral_sub h2 h3
          rw [hs1, hs2]; ring
        rw [hdiff]
        set a := |∫ y, ((f_seq (σ j)).pdf y - f y) * (g_seq (σ j)).pdf (x - y)|
        set b := |∫ y, f y * ((g_seq (σ j)).pdf (x - y) - g (x - y))|
        have hab : |((∫ y, ((f_seq (σ j)).pdf y - f y) * (g_seq (σ j)).pdf (x - y)) +
            (∫ y, f y * ((g_seq (σ j)).pdf (x - y) - g (x - y))))| ≤ a + b := abs_add_le _ _
        calc |((∫ y, ((f_seq (σ j)).pdf y - f y) * (g_seq (σ j)).pdf (x - y)) +
                (∫ y, f y * ((g_seq (σ j)).pdf (x - y) - g (x - y))))| ^ α
            ≤ (a + b) ^ α := Real.rpow_le_rpow (abs_nonneg _) hab hα0.le
          _ ≤ (2 * max a b) ^ α := Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (abs_nonneg _))
              (by linarith [le_max_left a b, le_max_right a b]) hα0.le
          _ = (2 : ℝ) ^ α * (max a b) ^ α := Real.mul_rpow (by norm_num) (le_trans (abs_nonneg _) (le_max_left a b))
          _ ≤ (2 : ℝ) ^ α * (a ^ α + b ^ α) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases le_total a b with h | h
              · rw [max_eq_right h]; linarith [Real.rpow_nonneg (show 0 ≤ a from abs_nonneg _) α]
              · rw [max_eq_left h]; linarith [Real.rpow_nonneg (show 0 ≤ b from abs_nonneg _) α]
      have hdom := (hY1_int.add hY2_int).const_mul ((2 : ℝ) ^ α)
      have hmeas_fg : AEStronglyMeasurable (fun x => ∫ y, f y * g (x - y)) volume := by
        have hbase_m : AEStronglyMeasurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => f q.2 * g q.1)
            (volume.prod volume) := (hf_meas.comp_snd).mul (hg_meas.comp_fst)
        exact (hbase_m.comp_quasiMeasurePreserving (measurePreserving_shearSub d).quasiMeasurePreserving).integral_prod_right'
      have h_int : Integrable (fun x => |(convDensityD (f_seq (σ j)) (g_seq (σ j))).pdf x - ∫ y, f y * g (x - y)| ^ α) volume :=
        hdom.mono' (((Real.continuous_rpow_const hα0.le).comp continuous_abs).comp_aestronglyMeasurable
          ((convDensityD (f_seq (σ j)) (g_seq (σ j))).integrable.aestronglyMeasurable.sub hmeas_fg))
          (by
            filter_upwards [hae_split] with x hx
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
            exact hx)
      calc (∫ x, |(convDensityD (f_seq (σ j)) (g_seq (σ j))).pdf x - ∫ y, f y * g (x - y)| ^ α)
          ≤ ∫ x, (2 : ℝ) ^ α * (|∫ y, ((f_seq (σ j)).pdf y - f y) * (g_seq (σ j)).pdf (x - y)| ^ α +
              |∫ y, f y * ((g_seq (σ j)).pdf (x - y) - g (x - y))| ^ α) :=
            integral_mono_ae h_int hdom hae_split
        _ = (2 : ℝ) ^ α * ((∫ x, |∫ y, ((f_seq (σ j)).pdf y - f y) * (g_seq (σ j)).pdf (x - y)| ^ α) +
              (∫ x, |∫ y, f y * ((g_seq (σ j)).pdf (x - y) - g (x - y))| ^ α)) := by
            have hY1' : Integrable (fun x => |∫ y, ((f_seq (σ j)).pdf y - f y) * (g_seq (σ j)).pdf (x - y)| ^ α) volume := hY1_int
            have hY2' : Integrable (fun x => |∫ y, f y * ((g_seq (σ j)).pdf (x - y) - g (x - y))| ^ α) volume := hY2_int
            rw [integral_const_mul, integral_add hY1' hY2']
        _ ≤ (2 : ℝ) ^ α *
              ((∫ x, |(f_seq (σ j)).pdf x - f x| ^ p0) ^ ((α + 1) / 2) *
                (∫ x, (radialEnvelope d α D x) ^ p0) ^ ((α + 1) / 2) +
               (∫ x, |f x| ^ p0) ^ ((α + 1) / 2) *
                (∫ x, |(g_seq (σ j)).pdf x - g x| ^ p0) ^ ((α + 1) / 2)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ hY2_le) (by positivity)
            exact hY1_le.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) p0)
                (hgj_le_C j) (by linarith))
              (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) p0) _))
    refine squeeze_zero (fun j => integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) α) hstep_bound ?_
    have h1 : Tendsto (fun j => (∫ x, |(f_seq (σ j)).pdf x - f x| ^ p0) ^ ((α + 1) / 2)) atTop (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : (α + 1) / 2 ≠ 0)] using
        hf_p0_lim.rpow_const (p := (α + 1) / 2) (Or.inr (by linarith))
    have h2 : Tendsto (fun j => (∫ x, |(g_seq (σ j)).pdf x - g x| ^ p0) ^ ((α + 1) / 2)) atTop (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : (α + 1) / 2 ≠ 0)] using
        hg_p0_lim.rpow_const (p := (α + 1) / 2) (Or.inr (by linarith))
    simpa using ((h1.mul_const _).add (h2.const_mul _)).const_mul ((2 : ℝ) ^ α)
  -- Fatou's lemma for `f, g ∈ L¹ ∩ L^α` with `m, n ≤ 1` and `‖f‖_α ≤ A^(-1/k)`, `‖g‖_α ≤ B^(-1/k)`!
  have hfatou : ∀ (u_seq : ℕ → (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → ℝ) (C : ℝ),
      (∀ j x, 0 ≤ u_seq j x) → (∀ x, 0 ≤ u x) →
      (∀ j, Integrable (u_seq j) volume) → AEStronglyMeasurable u volume →
      (∀ᵐ x, Tendsto (fun j => u_seq j x) atTop (𝓝 (u x))) →
      Tendsto (fun j => ∫ x, u_seq j x) atTop (𝓝 C) →
      Integrable u volume ∧ (∫ x, u x) ≤ C := by
    intro u_seq u C hu_nn hlim_nn hu_int hlim_meas hae hlim_int
    have hle_lint : (∫⁻ x, ENNReal.ofReal (u x)) ≤ ENNReal.ofReal C := by
      have hae_liminf : ∀ᵐ x, ENNReal.ofReal (u x) = liminf (fun j => ENNReal.ofReal (u_seq j x)) atTop := by
        filter_upwards [hae] with x hx
        exact ((ENNReal.continuous_ofReal.tendsto (u x)).comp hx).liminf_eq.symm
      calc (∫⁻ x, ENNReal.ofReal (u x))
          = ∫⁻ x, liminf (fun j => ENNReal.ofReal (u_seq j x)) atTop := lintegral_congr_ae hae_liminf
        _ ≤ liminf (fun j => ∫⁻ x, ENNReal.ofReal (u_seq j x)) atTop :=
            lintegral_liminf_le' fun j => ENNReal.continuous_ofReal.measurable.comp_aemeasurable
              (hu_int j).aestronglyMeasurable.aemeasurable
        _ = liminf (fun j => ENNReal.ofReal (∫ x, u_seq j x)) atTop := by
            congr 1; funext j
            exact (ofReal_integral_eq_lintegral_ofReal (hu_int j) (Eventually.of_forall (hu_nn j))).symm
        _ = ENNReal.ofReal C := ((ENNReal.continuous_ofReal.tendsto C).comp hlim_int).liminf_eq
    have hu_int_lim : Integrable u volume := by
      refine ⟨hlim_meas, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      have heq : (∫⁻ x, ‖u x‖ₑ) = ∫⁻ x, ENNReal.ofReal (u x) := by
        refine lintegral_congr fun x => Real.enorm_eq_ofReal (hlim_nn x)
      rw [heq]
      exact lt_of_le_of_lt hle_lint ENNReal.ofReal_lt_top
    have hle_real : (∫ x, u x) ≤ C := by
      have hC_nn : 0 ≤ C := ge_of_tendsto hlim_int (Eventually.of_forall fun j => integral_nonneg (hu_nn j))
      rw [← ENNReal.ofReal_le_ofReal_iff hC_nn,
        ofReal_integral_eq_lintegral_ofReal hu_int_lim (Eventually.of_forall hlim_nn)]
      exact hle_lint
    exact ⟨hu_int_lim, hle_real⟩
  have ⟨hf_int, hm_le1⟩ := hfatou (fun j => (f_seq (σ j)).pdf) f 1
    (fun j => (f_seq (σ j)).nonneg) hf_nn (fun j => (f_seq (σ j)).integrable) hf_meas hae_f
    (by simp_rw [(f_seq _).integral_one]; exact tendsto_const_nhds)
  have ⟨hg_int, hn_le1⟩ := hfatou (fun j => (g_seq (σ j)).pdf) g 1
    (fun j => (g_seq (σ j)).nonneg) hg_nn (fun j => (g_seq (σ j)).integrable) hg_meas hae_g
    (by simp_rw [(g_seq _).integral_one]; exact tendsto_const_nhds)
  have hnormPow_lim : ∀ (u_seq : ℕ → Density d) (X : ℝ), 0 < X →
      (∀ j, HasFiniteRenyiEntropy α (u_seq j)) →
      Tendsto (fun j => renyiPower α (u_seq j)) atTop (𝓝 X) →
      Tendsto (fun j => renyiNormPow α (u_seq (σ j))) atTop (𝓝 (X ^ (-(α / k)))) := by
    intro u_seq X hX hu_fin hX_lim
    have heq : ∀ j, renyiNormPow α (u_seq (σ j)) = (renyiPower α (u_seq (σ j))) ^ (-(α / k)) := fun j => by
      rw [renyiPower_eq_rpow hd hα (hu_fin (σ j)), ← Real.rpow_mul (renyiNormPow_pos hα0 (hu_fin (σ j))).le]
      have : -(2 / ((d : ℝ) * (α - 1))) * -(α / k) = 1 := by dsimp only [k]; field_simp [hα0.ne', hα1.ne', hd_pos.ne']
      rw [this, Real.rpow_one]
    simp_rw [heq]
    exact (hX_lim.comp hσ_mono.tendsto_atTop).rpow_const (Or.inl hX.ne')
  have hae_fα : ∀ᵐ x, Tendsto (fun j => ((f_seq (σ j)).pdf x) ^ α) atTop (𝓝 ((f x) ^ α)) := by
    filter_upwards [hae_f] with x hx; exact hx.rpow_const (Or.inr hα0.le)
  have hae_gα : ∀ᵐ x, Tendsto (fun j => ((g_seq (σ j)).pdf x) ^ α) atTop (𝓝 ((g x) ^ α)) := by
    filter_upwards [hae_g] with x hx; exact hx.rpow_const (Or.inr hα0.le)
  have ⟨hfα_int, hfα_le⟩ := hfatou (fun j x => ((f_seq (σ j)).pdf x) ^ α) (fun x => (f x) ^ α) (A ^ (-(α / k)))
    (fun j x => Real.rpow_nonneg ((f_seq (σ j)).nonneg x) α) (fun x => Real.rpow_nonneg (hf_nn x) α)
    (fun j => hf_fin (σ j)) ((Real.continuous_rpow_const hα0.le).comp_aestronglyMeasurable hf_meas) hae_fα (hnormPow_lim f_seq A hA hf_fin hA_lim)
  have ⟨hgα_int, hgα_le⟩ := hfatou (fun j x => ((g_seq (σ j)).pdf x) ^ α) (fun x => (g x) ^ α) (B ^ (-(α / k)))
    (fun j x => Real.rpow_nonneg ((g_seq (σ j)).nonneg x) α) (fun x => Real.rpow_nonneg (hg_nn x) α)
    (fun j => hg_fin (σ j)) ((Real.continuous_rpow_const hα0.le).comp_aestronglyMeasurable hg_meas) hae_gα (hnormPow_lim g_seq B hB hg_fin hB_lim)
  -- Show `Q := L * P_β(A, B) > 0` and `∫ (f * g)^α = Q^(-α/k) > 0`, hence `m > 0` and `n > 0`!
  set Q := L * powerMean β A B
  have hQ_pos : 0 < Q := mul_pos hL (powerMean_pos hA hB)
  have hP_lim : Tendsto (fun j => powerMean (β_seq (σ j)) (renyiPower α (f_seq (σ j))) (renyiPower α (g_seq (σ j))))
      atTop (𝓝 (powerMean β A B)) := by
    unfold powerMean
    have h1 := ((hA_lim.comp hσ_mono.tendsto_atTop).rpow (hβ_lim.comp hσ_mono.tendsto_atTop) (Or.inl hA.ne')).add
      ((hB_lim.comp hσ_mono.tendsto_atTop).rpow (hβ_lim.comp hσ_mono.tendsto_atTop) (Or.inl hB.ne'))
    have hpos : 0 < A ^ β + B ^ β := add_pos (Real.rpow_pos_of_pos hA β) (Real.rpow_pos_of_pos hB β)
    have hinv : Tendsto (fun j => 1 / β_seq (σ j)) atTop (𝓝 (1 / β)) :=
      tendsto_const_nhds.div (hβ_lim.comp hσ_mono.tendsto_atTop) hβ.ne'
    exact h1.rpow hinv (Or.inl hpos.ne')
  have hNfg_lim : Tendsto (fun j => renyiPower α (convDensityD (f_seq (σ j)) (g_seq (σ j)))) atTop (𝓝 Q) := by
    have heq : ∀ j, renyiPower α (convDensityD (f_seq (σ j)) (g_seq (σ j))) =
        repiRatio α (β_seq (σ j)) (f_seq (σ j)) (g_seq (σ j)) *
          powerMean (β_seq (σ j)) (renyiPower α (f_seq (σ j))) (renyiPower α (g_seq (σ j))) := fun j => by
      unfold repiRatio
      rw [div_mul_cancel₀ _ (powerMean_pos (renyiPower_pos α _) (renyiPower_pos α _)).ne']
    simp_rw [heq]
    exact (hL_lim.comp hσ_mono.tendsto_atTop).mul hP_lim
  have hfg_normPow_lim : Tendsto (fun j => renyiNormPow α (convDensityD (f_seq (σ j)) (g_seq (σ j))))
      atTop (𝓝 (Q ^ (-(α / k)))) := by
    have heq : ∀ j, renyiNormPow α (convDensityD (f_seq (σ j)) (g_seq (σ j))) =
        (renyiPower α (convDensityD (f_seq (σ j)) (g_seq (σ j)))) ^ (-(α / k)) := fun j => by
      have hconv_fin := (hasFiniteRenyiEntropy_conv hα (hf_fin (σ j)) (hg_fin (σ j))).1
      rw [renyiPower_eq_rpow hd hα hconv_fin, ← Real.rpow_mul (renyiNormPow_pos hα0 hconv_fin).le]
      have : -(2 / ((d : ℝ) * (α - 1))) * -(α / k) = 1 := by
        dsimp only [k]; field_simp [hα0.ne', hα1.ne', hd_pos.ne']
      rw [this, Real.rpow_one]
    simp_rw [heq]
    exact hNfg_lim.rpow_const (Or.inl hQ_pos.ne')
  -- Show `∫ (f * g)^α = Q^(-α/k)` from `hconv_Lα` via `tendsto_rpow_integral_of_LAlpha_sub_tendsto_zero`!
  set fg : (Fin d → ℝ) → ℝ := fun x => ∫ y, f y * g (x - y)
  have hfg_nn : ∀ x, 0 ≤ fg x := fun x => integral_nonneg fun y => mul_nonneg (hf_nn y) (hg_nn (x - y))
  have hfg_meas : AEStronglyMeasurable fg volume := by
    have hbase_m : AEStronglyMeasurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => f q.2 * g q.1)
        (volume.prod volume) := (hf_meas.comp_snd).mul (hg_meas.comp_fst)
    exact (hbase_m.comp_quasiMeasurePreserving (measurePreserving_shearSub d).quasiMeasurePreserving).integral_prod_right'
  have hfg_α_int : Integrable (fun x => (fg x) ^ α) volume := by
    have ⟨hY, _⟩ := young_conv_LAlpha_le_Lp hα hf_meas hg_meas hfp0 hgp0
    exact hY.congr (Eventually.of_forall fun x => by
      change |fg x| ^ α = (fg x) ^ α
      rw [abs_of_nonneg (hfg_nn x)])
  have hfg_norm_eq : (∫ x, (fg x) ^ α) = Q ^ (-(α / k)) := by
    have hlim_fg := tendsto_rpow_integral_of_LAlpha_sub_tendsto_zero hα (Real.rpow_pos_of_pos hD_pos α)
      (fun j => (convDensityD (f_seq (σ j)) (g_seq (σ j))).nonneg) hfg_nn
      (fun j => (convDensityD (f_seq (σ j)) (g_seq (σ j))).integrable.aestronglyMeasurable) hfg_meas
      (fun j => (hasFiniteRenyiEntropy_conv hα (hf_fin (σ j)) (hg_fin (σ j))).1) hfg_α_int
      (fun j => (hasFiniteRenyiEntropy_conv hα (hf_fin (σ j)) (hg_fin (σ j))).2.trans
        ((min_le_left _ _).trans (hD_bound _ (hσ_ge j)).1))
      hconv_Lα
    exact tendsto_nhds_unique hlim_fg hfg_normPow_lim
  -- Deduce `m := ∫ f > 0` and `n := ∫ g > 0` (since `∫ (f * g)^α = Q^(-α/k) > 0`)
  set m := ∫ x, f x
  set n := ∫ x, g x
  have hm_nn : 0 ≤ m := integral_nonneg hf_nn
  have hn_nn : 0 ≤ n := integral_nonneg hg_nn
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := le_antisymm (not_lt.mp hm0) hm_nn
    have hf0 : f =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hm_eq
    have hfg0 : ∀ x, fg x = 0 := fun x => by
      dsimp only [fg]
      have : (fun y => f y * g (x - y)) =ᵐ[volume] 0 := by
        filter_upwards [hf0] with y hy; simp [hy]
      rw [integral_congr_ae this]; simp only [Pi.zero_apply, integral_zero]
    have h0 : (∫ x, (fg x) ^ α) = 0 := by simp [hfg0, Real.zero_rpow hα0.ne']
    rw [hfg_norm_eq] at h0
    linarith [Real.rpow_pos_of_pos hQ_pos (-(α / k))]
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := le_antisymm (not_lt.mp hn0) hn_nn
    have hg0 : g =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp hn_eq
    have hfg0 : ∀ x, fg x = 0 := fun x => by
      dsimp only [fg]
      have hg0_shift : (fun y => g (x - y)) =ᵐ[volume] 0 :=
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hg0
      have : (fun y => f y * g (x - y)) =ᵐ[volume] 0 := by
        filter_upwards [hg0_shift] with y hy; simp [hy]
      rw [integral_congr_ae this]; simp only [Pi.zero_apply, integral_zero]
    have h0 : (∫ x, (fg x) ^ α) = 0 := by simp [hfg0, Real.zero_rpow hα0.ne']
    rw [hfg_norm_eq] at h0
    linarith [Real.rpow_pos_of_pos hQ_pos (-(α / k))]
  -- Construct renormalized densities `f_tilde = f / m` and `g_tilde = g / n`
  let f_tilde : Density d := {
    pdf := fun x => f x / m
    nonneg := fun x => div_nonneg (hf_nn x) hm_pos.le
    integrable := hf_int.div_const m
    integral_one := by rw [integral_div, div_self hm_pos.ne']
  }
  let g_tilde : Density d := {
    pdf := fun x => g x / n
    nonneg := fun x => div_nonneg (hg_nn x) hn_pos.le
    integrable := hg_int.div_const n
    integral_one := by rw [integral_div, div_self hn_pos.ne']
  }
  have hft_fin : HasFiniteRenyiEntropy α f_tilde := by
    have heq : (fun x => (f_tilde.pdf x) ^ α) = fun x => (f x) ^ α / m ^ α := by
      funext x; exact Real.div_rpow (hf_nn x) hm_pos.le α
    change Integrable (fun x => (f_tilde.pdf x) ^ α) volume
    rw [heq]; exact hfα_int.div_const (m ^ α)
  have hgt_fin : HasFiniteRenyiEntropy α g_tilde := by
    have heq : (fun x => (g_tilde.pdf x) ^ α) = fun x => (g x) ^ α / n ^ α := by
      funext x; exact Real.div_rpow (hg_nn x) hn_pos.le α
    change Integrable (fun x => (g_tilde.pdf x) ^ α) volume
    rw [heq]; exact hgα_int.div_const (n ^ α)
  -- Compute `N_α(f_tilde)`, `N_α(g_tilde)`, `N_α(f_tilde * g_tilde)`!
  have hft_normPow : renyiNormPow α f_tilde = (∫ x, (f x) ^ α) / m ^ α := by
    unfold renyiNormPow
    have heq : (fun x => (f_tilde.pdf x) ^ α) = fun x => (f x) ^ α / m ^ α := by
      funext x; exact Real.div_rpow (hf_nn x) hm_pos.le α
    rw [heq, integral_div]
  have hgt_normPow : renyiNormPow α g_tilde = (∫ x, (g x) ^ α) / n ^ α := by
    unfold renyiNormPow
    have heq : (fun x => (g_tilde.pdf x) ^ α) = fun x => (g x) ^ α / n ^ α := by
      funext x; exact Real.div_rpow (hg_nn x) hn_pos.le α
    rw [heq, integral_div]
  have hfα_pos : 0 < ∫ x, (f x) ^ α := by
    have h1 := renyiNormPow_pos hα0 hft_fin
    rw [hft_normPow, div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hm_pos α)] at h1
    exact h1
  have hgα_pos : 0 < ∫ x, (g x) ^ α := by
    have h1 := renyiNormPow_pos hα0 hgt_fin
    rw [hgt_normPow, div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hn_pos α)] at h1
    exact h1
  have hexp_k : 2 / ((d : ℝ) * (α - 1)) = k / α := by dsimp only [k]; field_simp [hα0.ne']
  have hN_ft_eq : renyiPower α f_tilde = m ^ k * ((∫ x, (f x) ^ α) ^ (1 / α)) ^ (-k) := by
    rw [renyiPower_eq_rpow hd hα hft_fin, hft_normPow, hexp_k,
      Real.div_rpow hfα_pos.le (Real.rpow_pos_of_pos hm_pos α).le,
      ← Real.rpow_mul hm_pos.le, show α * -(k / α) = -k by field_simp [hα0.ne'],
      Real.rpow_neg hm_pos.le, div_inv_eq_mul, mul_comm,
      ← Real.rpow_mul hfα_pos.le]
    congr 2; ring
  have hN_gt_eq : renyiPower α g_tilde = n ^ k * ((∫ x, (g x) ^ α) ^ (1 / α)) ^ (-k) := by
    rw [renyiPower_eq_rpow hd hα hgt_fin, hgt_normPow, hexp_k,
      Real.div_rpow hgα_pos.le (Real.rpow_pos_of_pos hn_pos α).le,
      ← Real.rpow_mul hn_pos.le, show α * -(k / α) = -k by field_simp [hα0.ne'],
      Real.rpow_neg hn_pos.le, div_inv_eq_mul, mul_comm,
      ← Real.rpow_mul hgα_pos.le]
    congr 2; ring
  have hN_ft_ge : m ^ k * A ≤ renyiPower α f_tilde := by
    rw [hN_ft_eq]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hm_pos.le k)
    have h1 : (∫ x, (f x) ^ α) ^ (1 / α) ≤ A ^ (-(1 / k)) := by
      have h := Real.rpow_le_rpow hfα_pos.le hfα_le (show 0 ≤ 1 / α by positivity)
      refine h.trans_eq ?_
      rw [← Real.rpow_mul hA.le]; congr 1; field_simp [hα0.ne']
    rw [Real.rpow_neg (Real.rpow_pos_of_pos hfα_pos _).le]
    have h2 := inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hfα_pos _) k)
      (Real.rpow_le_rpow (Real.rpow_pos_of_pos hfα_pos _).le h1 hk_pos.le)
    refine le_trans (le_of_eq ?_) h2
    rw [← Real.rpow_mul hA.le, neg_mul, one_div_mul_cancel hk_pos.ne', Real.rpow_neg_one, inv_inv]
  have hN_gt_ge : n ^ k * B ≤ renyiPower α g_tilde := by
    rw [hN_gt_eq]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn_pos.le k)
    have h1 : (∫ x, (g x) ^ α) ^ (1 / α) ≤ B ^ (-(1 / k)) := by
      have h := Real.rpow_le_rpow hgα_pos.le hgα_le (show 0 ≤ 1 / α by positivity)
      refine h.trans_eq ?_
      rw [← Real.rpow_mul hB.le]; congr 1; field_simp [hα0.ne']
    rw [Real.rpow_neg (Real.rpow_pos_of_pos hgα_pos _).le]
    have h2 := inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hgα_pos _) k)
      (Real.rpow_le_rpow (Real.rpow_pos_of_pos hgα_pos _).le h1 hk_pos.le)
    refine le_trans (le_of_eq ?_) h2
    rw [← Real.rpow_mul hB.le, neg_mul, one_div_mul_cancel hk_pos.ne', Real.rpow_neg_one, inv_inv]
  have hconv_tilde_pdf : ∀ x, (convDensityD f_tilde g_tilde).pdf x = fg x / (m * n) := fun x => by
    change (∫ y, (f y / m) * (g (x - y) / n)) = (∫ y, f y * g (x - y)) / (m * n)
    have : (fun y => (f y / m) * (g (x - y) / n)) = fun y => (f y * g (x - y)) / (m * n) := by
      funext y; ring
    rw [this, integral_div]
  have hN_conv_tilde : renyiPower α (convDensityD f_tilde g_tilde) = (m * n) ^ k * Q := by
    have hconv_fin := (hasFiniteRenyiEntropy_conv hα hft_fin hgt_fin).1
    rw [renyiPower_eq_rpow hd hα hconv_fin, hexp_k]
    have hnp : renyiNormPow α (convDensityD f_tilde g_tilde) = Q ^ (-(α / k)) / (m * n) ^ α := by
      unfold renyiNormPow
      have heq : (fun x => ((convDensityD f_tilde g_tilde).pdf x) ^ α) = fun x => (fg x) ^ α / (m * n) ^ α := by
        funext x; rw [hconv_tilde_pdf x, Real.div_rpow (hfg_nn x) (mul_pos hm_pos hn_pos).le α]
      rw [heq, integral_div, hfg_norm_eq]
    rw [hnp, Real.div_rpow (Real.rpow_pos_of_pos hQ_pos _).le (Real.rpow_pos_of_pos (mul_pos hm_pos hn_pos) α).le,
      ← Real.rpow_mul hQ_pos.le, ← Real.rpow_mul (mul_pos hm_pos hn_pos).le,
      show -(α / k) * -(k / α) = 1 by field_simp [hα0.ne', hk_pos.ne'],
      show α * -(k / α) = -k by field_simp [hα0.ne'],
      Real.rpow_one, Real.rpow_neg (mul_pos hm_pos hn_pos).le, div_inv_eq_mul, mul_comm]
  -- Helper: `powerMean β` is strictly increasing in each positive argument!
  have hP_strict_mono : ∀ {a₁ a₂ b₁ b₂ : ℝ}, 0 < a₁ → 0 < b₁ → a₁ ≤ a₂ → b₁ ≤ b₂ →
      (a₁ < a₂ ∨ b₁ < b₂) → powerMean β a₁ b₁ < powerMean β a₂ b₂ := by
    intro a₁ a₂ b₁ b₂ ha₁ hb₁ ha hb hstrict
    unfold powerMean
    refine Real.rpow_lt_rpow (add_pos (Real.rpow_pos_of_pos ha₁ β) (Real.rpow_pos_of_pos hb₁ β)).le ?_ (by positivity)
    rcases hstrict with ha_lt | hb_lt
    · exact add_lt_add_of_lt_of_le (Real.rpow_lt_rpow ha₁.le ha_lt hβ) (Real.rpow_le_rpow hb₁.le hb hβ.le)
    · exact add_lt_add_of_le_of_lt (Real.rpow_le_rpow ha₁.le ha hβ.le) (Real.rpow_lt_rpow hb₁.le hb_lt hβ)
  have hP_mono : ∀ {a₁ a₂ b₁ b₂ : ℝ}, 0 < a₁ → 0 < b₁ → a₁ ≤ a₂ → b₁ ≤ b₂ →
      powerMean β a₁ b₁ ≤ powerMean β a₂ b₂ := by
    intro a₁ a₂ b₁ b₂ ha₁ hb₁ ha hb
    unfold powerMean
    exact Real.rpow_le_rpow (add_pos (Real.rpow_pos_of_pos ha₁ β) (Real.rpow_pos_of_pos hb₁ β)).le
      (add_le_add (Real.rpow_le_rpow ha₁.le ha hβ.le) (Real.rpow_le_rpow hb₁.le hb hβ.le)) (by positivity)
  -- Part 2 restoration inequalities!
  have hmk_pos : 0 < m ^ k := Real.rpow_pos_of_pos hm_pos k
  have hnk_pos : 0 < n ^ k := Real.rpow_pos_of_pos hn_pos k
  have hmnk_pos : 0 < (m * n) ^ k := Real.rpow_pos_of_pos (mul_pos hm_pos hn_pos) k
  have hrest_eq : (m * n) ^ k * Q / powerMean β (m ^ k * A) (n ^ k * B) =
      Q / powerMean β (A / n ^ k) (B / m ^ k) := by
    have hmul := powerMean_mul_left hβ.ne' hmnk_pos (div_pos hA hnk_pos) (div_pos hB hmk_pos)
    have h1 : (m * n) ^ k * (A / n ^ k) = m ^ k * A := by
      rw [Real.mul_rpow hm_pos.le hn_pos.le]; field_simp [hnk_pos.ne']
    have h2 : (m * n) ^ k * (B / m ^ k) = n ^ k * B := by
      rw [Real.mul_rpow hm_pos.le hn_pos.le]; field_simp [hmk_pos.ne']
    rw [h1, h2] at hmul
    rw [hmul, mul_div_mul_left _ _ hmnk_pos.ne']
  have hrest_1 : repiRatio α β f_tilde g_tilde ≤ (m * n) ^ k * Q / powerMean β (m ^ k * A) (n ^ k * B) := by
    unfold repiRatio; rw [hN_conv_tilde]
    exact div_le_div_of_nonneg_left (mul_pos hmnk_pos hQ_pos).le
      (powerMean_pos (mul_pos hmk_pos hA) (mul_pos hnk_pos hB))
      (hP_mono (mul_pos hmk_pos hA) (mul_pos hnk_pos hB) hN_ft_ge hN_gt_ge)
  have hA_le_An : A ≤ A / n ^ k := by
    rw [le_div_iff₀ hnk_pos]
    have hnk_le1 : n ^ k ≤ 1 := Real.rpow_le_one hn_pos.le hn_le1 hk_pos.le
    nlinarith
  have hB_le_Bm : B ≤ B / m ^ k := by
    rw [le_div_iff₀ hmk_pos]
    have hmk_le1 : m ^ k ≤ 1 := Real.rpow_le_one hm_pos.le hm_le1 hk_pos.le
    nlinarith
  have hrest_2 : Q / powerMean β (A / n ^ k) (B / m ^ k) ≤ L := by
    have hL_eq : L = Q / powerMean β A B := by
      dsimp only [Q]; rw [mul_div_cancel_right₀ _ (powerMean_pos hA hB).ne']
    rw [hL_eq]
    exact div_le_div_of_nonneg_left hQ_pos.le (powerMean_pos hA hB) (hP_mono hA hB hA_le_An hB_le_Bm)
  have hstrict_1 : ((∫ x, (f x) ^ α) ^ (1 / α) < A ^ (-(1 / k)) ∨ (∫ x, (g x) ^ α) ^ (1 / α) < B ^ (-(1 / k))) →
      repiRatio α β f_tilde g_tilde < (m * n) ^ k * Q / powerMean β (m ^ k * A) (n ^ k * B) := by
    intro hstr
    unfold repiRatio; rw [hN_conv_tilde]
    refine div_lt_div_of_pos_left (mul_pos hmnk_pos hQ_pos)
      (powerMean_pos (mul_pos hmk_pos hA) (mul_pos hnk_pos hB)) ?_
    refine hP_strict_mono (mul_pos hmk_pos hA) (mul_pos hnk_pos hB) hN_ft_ge hN_gt_ge ?_
    rcases hstr with hf_lt | hg_lt
    · left; rw [hN_ft_eq]
      refine mul_lt_mul_of_pos_left ?_ hmk_pos
      rw [Real.rpow_neg (Real.rpow_pos_of_pos hfα_pos _).le]
      have h2 := inv_strictAnti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hfα_pos _) k)
        (Real.rpow_lt_rpow (Real.rpow_pos_of_pos hfα_pos _).le hf_lt hk_pos)
      refine lt_of_eq_of_lt ?_ h2
      rw [← Real.rpow_mul hA.le, neg_mul, one_div_mul_cancel hk_pos.ne', Real.rpow_neg_one, inv_inv]
    · right; rw [hN_gt_eq]
      refine mul_lt_mul_of_pos_left ?_ hnk_pos
      rw [Real.rpow_neg (Real.rpow_pos_of_pos hgα_pos _).le]
      have h2 := inv_strictAnti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hgα_pos _) k)
        (Real.rpow_lt_rpow (Real.rpow_pos_of_pos hgα_pos _).le hg_lt hk_pos)
      refine lt_of_eq_of_lt ?_ h2
      rw [← Real.rpow_mul hB.le, neg_mul, one_div_mul_cancel hk_pos.ne', Real.rpow_neg_one, inv_inv]
  have hstrict_2 : (m < 1 ∨ n < 1) → Q / powerMean β (A / n ^ k) (B / m ^ k) < L := by
    intro hstr
    have hL_eq : L = Q / powerMean β A B := by
      dsimp only [Q]; rw [mul_div_cancel_right₀ _ (powerMean_pos hA hB).ne']
    rw [hL_eq]
    refine div_lt_div_of_pos_left hQ_pos (powerMean_pos hA hB) (hP_strict_mono hA hB hA_le_An hB_le_Bm ?_)
    rcases hstr with hm_lt | hn_lt
    · right; rw [lt_div_iff₀ hmk_pos]
      have hmk_lt1 : m ^ k < 1 := Real.rpow_lt_one hm_pos.le hm_lt hk_pos
      nlinarith only [hB, hmk_lt1]
    · left; rw [lt_div_iff₀ hnk_pos]
      have hnk_lt1 : n ^ k < 1 := Real.rpow_lt_one hn_pos.le hn_lt hk_pos
      nlinarith only [hA, hnk_lt1]
  -- Package all 3 parts!
  refine ⟨σ, f, g, f_tilde, g_tilde, hσ_mono, hf_rad_lim, hg_rad_lim, hf_nn, hg_nn,
    hf_int, hg_int, hfα_int, hgα_int, hm_pos, hm_le1, hn_pos, hn_le1,
    fun _ => rfl, fun _ => rfl, hft_fin, hgt_fin, hae_f, hae_g, hLp_conv, hconv_Lα,
    ⟨hrest_1, hrest_eq, hrest_2, hstrict_1, hstrict_2⟩, ?_⟩
  -- Part 3: equality case `L ≤ repiRatio α β f_tilde g_tilde`
  intro hge
  have hR_eq : repiRatio α β f_tilde g_tilde = L := le_antisymm (hrest_1.trans (hrest_eq.le.trans hrest_2)) hge
  have hm_eq1 : m = 1 := by
    by_contra hne
    have hlt : m < 1 := lt_of_le_of_ne hm_le1 hne
    have := hrest_1.trans_lt (hrest_eq.le.trans_lt (hstrict_2 (Or.inl hlt)))
    linarith
  have hn_eq1 : n = 1 := by
    by_contra hne
    have hlt : n < 1 := lt_of_le_of_ne hn_le1 hne
    have := hrest_1.trans_lt (hrest_eq.le.trans_lt (hstrict_2 (Or.inr hlt)))
    linarith
  have hfα_eq : (∫ x, (f x) ^ α) = A ^ (-(α / k)) := by
    by_contra hne
    have hlt : (∫ x, (f x) ^ α) < A ^ (-(α / k)) := lt_of_le_of_ne hfα_le hne
    have hlt' : (∫ x, (f x) ^ α) ^ (1 / α) < A ^ (-(1 / k)) := by
      have h := Real.rpow_lt_rpow hfα_pos.le hlt (show 0 < 1 / α by positivity)
      refine h.trans_eq ?_
      rw [← Real.rpow_mul hA.le]; congr 1; field_simp [hα0.ne']
    have := (hstrict_1 (Or.inl hlt')).trans_le (hrest_eq.le.trans hrest_2)
    linarith
  have hgα_eq : (∫ x, (g x) ^ α) = B ^ (-(α / k)) := by
    by_contra hne
    have hlt : (∫ x, (g x) ^ α) < B ^ (-(α / k)) := lt_of_le_of_ne hgα_le hne
    have hlt' : (∫ x, (g x) ^ α) ^ (1 / α) < B ^ (-(1 / k)) := by
      have h := Real.rpow_lt_rpow hgα_pos.le hlt (show 0 < 1 / α by positivity)
      refine h.trans_eq ?_
      rw [← Real.rpow_mul hB.le]; congr 1; field_simp [hα0.ne']
    have := (hstrict_1 (Or.inr hlt')).trans_le (hrest_eq.le.trans hrest_2)
    linarith
  have hf_L1 : Tendsto (fun j => ∫ x, |(f_seq (σ j)).pdf x - f x|) atTop (𝓝 0) :=
    scheffe_L1_of_ae_tendsto (fun j => (f_seq (σ j)).nonneg) hf_nn (fun j => (f_seq (σ j)).integrable)
      hf_int hae_f (by simp_rw [(f_seq _).integral_one]; rw [show (∫ x, f x) = 1 from hm_eq1]; exact tendsto_const_nhds)
  have hg_L1 : Tendsto (fun j => ∫ x, |(g_seq (σ j)).pdf x - g x|) atTop (𝓝 0) :=
    scheffe_L1_of_ae_tendsto (fun j => (g_seq (σ j)).nonneg) hg_nn (fun j => (g_seq (σ j)).integrable)
      hg_int hae_g (by simp_rw [(g_seq _).integral_one]; rw [show (∫ x, g x) = 1 from hn_eq1]; exact tendsto_const_nhds)
  have hfα_L1 : Tendsto (fun j => ∫ x, |((f_seq (σ j)).pdf x) ^ α - (f x) ^ α|) atTop (𝓝 0) :=
    scheffe_L1_of_ae_tendsto (fun j x => Real.rpow_nonneg ((f_seq (σ j)).nonneg x) α)
      (fun x => Real.rpow_nonneg (hf_nn x) α) (fun j => hf_fin (σ j)) hfα_int hae_fα
      (by rw [hfα_eq]; exact hnormPow_lim f_seq A hA hf_fin hA_lim)
  have hgα_L1 : Tendsto (fun j => ∫ x, |((g_seq (σ j)).pdf x) ^ α - (g x) ^ α|) atTop (𝓝 0) :=
    scheffe_L1_of_ae_tendsto (fun j x => Real.rpow_nonneg ((g_seq (σ j)).nonneg x) α)
      (fun x => Real.rpow_nonneg (hg_nn x) α) (fun j => hg_fin (σ j)) hgα_int hae_gα
      (by rw [hgα_eq]; exact hnormPow_lim g_seq B hB hg_fin hB_lim)
  have hf_Lα : Tendsto (fun j => ∫ x, |(f_seq (σ j)).pdf x - f x| ^ α) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) α) (fun j => ?_) hfα_L1
    have hdom := ((hf_fin (σ j)).sub hfα_int).abs
    have hsub_int : Integrable (fun x => |(f_seq (σ j)).pdf x - f x| ^ α) volume :=
      hdom.mono' (((Real.continuous_rpow_const hα0.le).comp continuous_abs).comp_aestronglyMeasurable
          ((f_seq (σ j)).integrable.aestronglyMeasurable.sub hf_meas))
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
          exact abs_sub_rpow_le_abs_rpow_sub hα ((f_seq (σ j)).nonneg x) (hf_nn x))
    exact integral_mono hsub_int hdom fun x => abs_sub_rpow_le_abs_rpow_sub hα ((f_seq (σ j)).nonneg x) (hf_nn x)
  have hg_Lα : Tendsto (fun j => ∫ x, |(g_seq (σ j)).pdf x - g x| ^ α) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) α) (fun j => ?_) hgα_L1
    have hdom := ((hg_fin (σ j)).sub hgα_int).abs
    have hsub_int : Integrable (fun x => |(g_seq (σ j)).pdf x - g x| ^ α) volume :=
      hdom.mono' (((Real.continuous_rpow_const hα0.le).comp continuous_abs).comp_aestronglyMeasurable
          ((g_seq (σ j)).integrable.aestronglyMeasurable.sub hg_meas))
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
          exact abs_sub_rpow_le_abs_rpow_sub hα ((g_seq (σ j)).nonneg x) (hg_nn x))
    exact integral_mono hsub_int hdom fun x => abs_sub_rpow_le_abs_rpow_sub hα ((g_seq (σ j)).nonneg x) (hg_nn x)
  exact ⟨hm_eq1, hn_eq1, hR_eq, hf_L1, hg_L1, hf_Lα, hg_Lα⟩

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp

