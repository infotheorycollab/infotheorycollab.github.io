import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.Defs
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.ScalarLi
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.SharpYoung
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# High-Dimensional Sharpness (Theorem 5(1) and Corollary 1)

1. `euclidBall d r` and `ballVol d`: closed Euclidean `ℓ²` ball in `Fin d → ℝ` and unit ball volume `v_d`.
2. `ballVol_ratio_ge_half`: elementary bound `v_d / v_{d+1} ≥ 1/2` (via `B_2^{d+1} ⊆ [-1, 1] × B_2^d`).
3. `ballDensity d r`: uniform probability density on `r B_2^d` with `N_α(Unif(r B_2^d)) = r^2 v_d^{2/d}`.
4. `thm_sharp_highd_unequal_balls` (**Theorem 5(1)**): for every `α > 1` and `r ∈ (0, 1]` (`t = r^2`),
   `repiRatio α 1 (ballDensity (d + 2) 1) (ballDensity (d + 2) r) → cRS α (r ^ 2)` as `d → ∞`.
5. `cor_highd_limits` (**Corollary 1**):
   `inf_{d ≥ 1} c_d(α) = lim_{d → ∞} c_d(α) = c_*(α)` and
   `sup_{d ≥ 1} β_d(α) = lim_{d → ∞} β_d(α) = β_L(α)`.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

open InfoTheory InfoTheory.Problems.RenyiEntropyPowerSharp

/-! ## Section 1: Euclidean balls, volumes, and uniform ball densities -/

/-- Closed Euclidean ball `B_2^d(r) = {x : Fin d → ℝ | ∑ i, (x i)^2 ≤ r^2}`. -/
def euclidBall (d : ℕ) (r : ℝ) : Set (Fin d → ℝ) :=
  { x : Fin d → ℝ | euclidNormSq x ≤ r ^ 2 }

lemma measurableSet_euclidBall (d : ℕ) (r : ℝ) : MeasurableSet (euclidBall d r) := by
  have hcont : Continuous (fun x : Fin d → ℝ => euclidNormSq x) := by
    unfold euclidNormSq; fun_prop
  exact isClosed_le hcont continuous_const |>.measurableSet

lemma euclidBall_subset_cube (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    euclidBall d r ⊆ Set.univ.pi fun _ : Fin d => Icc (-r) r := by
  intro x hx i _
  have hi : (x i) ^ 2 ≤ r ^ 2 :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans hx
  have habs : |x i| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr]
    exact Real.sqrt_le_sqrt hi
  exact abs_le.mp habs

lemma euclidBall_measure_lt_top (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Fin d → ℝ)) (euclidBall d r) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (euclidBall_subset_cube d hr)) ?_
  change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) (Set.univ.pi fun _ => Icc (-r) r) < ⊤
  rw [Measure.pi_pi]
  exact ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top

lemma euclidBall_measure_pos (d : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < (volume : Measure (Fin d → ℝ)) (euclidBall d r) := by
  -- Contains the cube `[-r / √(d + 1), r / √(d + 1)]^d`!
  set s := r / Real.sqrt ((d : ℝ) + 1)
  have hs : 0 < s := div_pos hr (Real.sqrt_pos.mpr (by positivity))
  have hsub : (Set.univ.pi fun _ : Fin d => Icc (-s) s) ⊆ euclidBall d r := by
    intro x hx
    show ∑ i : Fin d, (x i) ^ 2 ≤ r ^ 2
    have hterm : ∀ i : Fin d, (x i) ^ 2 ≤ s ^ 2 := fun i => by
      have habs : |x i| ≤ s := abs_le.mpr (hx i trivial)
      nlinarith [sq_abs (x i), abs_nonneg (x i)]
    calc ∑ i : Fin d, (x i) ^ 2 ≤ ∑ _i : Fin d, s ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = (d : ℝ) * s ^ 2 := by simp
      _ = (d : ℝ) / ((d : ℝ) + 1) * r ^ 2 := by
          dsimp only [s]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ 1 * r ^ 2 := by
          gcongr; exact (div_le_one (by positivity)).mpr (by linarith)
      _ = r ^ 2 := one_mul _
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  change 0 < (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) (Set.univ.pi fun _ => Icc (-s) s)
  rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro _ _
  rw [Real.volume_Icc]
  exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'

/-- Volume `v_d = vol(B_2^d)` of the unit Euclidean ball in `ℝ^d`. -/
noncomputable def ballVol (d : ℕ) : ℝ :=
  ((volume : Measure (Fin d → ℝ)) (euclidBall d 1)).toReal

lemma ballVol_pos (d : ℕ) : 0 < ballVol d :=
  ENNReal.toReal_pos (euclidBall_measure_pos d zero_lt_one).ne'
    (euclidBall_measure_lt_top d zero_le_one).ne

lemma euclidBall_volume_scale (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ((volume : Measure (Fin d → ℝ)) (euclidBall d r)).toReal = r ^ d * ballVol d := by
  have hpre : euclidBall d r = (fun x : Fin d → ℝ => r⁻¹ • x) ⁻¹' (euclidBall d 1) := by
    ext x
    simp only [euclidBall, Set.mem_setOf_eq, Set.mem_preimage, euclidNormSq, Pi.smul_apply,
      smul_eq_mul, mul_pow, ← Finset.mul_sum, one_pow]
    rw [inv_pow, ← div_eq_inv_mul, div_le_one (sq_pos_of_pos hr)]
  rw [hpre]
  have hvol := Measure.addHaar_preimage_smul (volume : Measure (Fin d → ℝ)) (inv_ne_zero hr.ne') (euclidBall d 1)
  rw [Module.finrank_fin_fun ℝ, inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hr.le d)] at hvol
  rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le d)]
  rfl

/-- Elementary volume ratio bound `v_d / v_{d+1} ≥ 1/2` (from `B_2^{d+1} ⊆ [-1, 1] × B_2^d`). -/
lemma ballVol_ratio_ge_half (d : ℕ) : (1 / 2 : ℝ) ≤ ballVol d / ballVol (d + 1) := by
  let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have hsub : e '' (euclidBall (d + 1) 1) ⊆ Icc (-1 : ℝ) 1 ×ˢ euclidBall d 1 := by
    rintro ⟨t, y⟩ ⟨x, hx, hxy⟩
    have ht_eq : t = x 0 := (congrArg Prod.fst hxy).symm
    have hy_eq : y = Fin.tail x := (congrArg Prod.snd hxy).symm
    have hx_split : (x 0) ^ 2 + euclidNormSq (Fin.tail x) = euclidNormSq x := by
      unfold euclidNormSq
      rw [Fin.sum_univ_succ]
      rfl
    have hx' : euclidNormSq x ≤ 1 := by simpa [euclidBall] using hx
    have hnorm : (x 0) ^ 2 + euclidNormSq (Fin.tail x) ≤ 1 := by linarith [hx', hx_split]
    have ht : t ∈ Icc (-1 : ℝ) 1 := by
      have hsq : (x 0) ^ 2 ≤ 1 := by linarith [euclidNormSq_nonneg (Fin.tail x)]
      have habs : |x 0| ≤ 1 := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hsq
      exact abs_le.mp (ht_eq ▸ habs)
    have hy : y ∈ euclidBall d 1 := by
      show euclidNormSq y ≤ 1 ^ 2
      rw [hy_eq, one_pow]; linarith [sq_nonneg (x 0)]
    exact ⟨ht, hy⟩
  have hle_enn : volume (euclidBall (d + 1) 1) ≤ ENNReal.ofReal 2 * volume (euclidBall d 1) := by
    have h1 : volume (euclidBall (d + 1) 1) = (volume.prod volume) (e '' (euclidBall (d + 1) 1)) := by
      rw [← hmp.measure_preimage (e.measurableEmbedding.measurableSet_image.mpr (measurableSet_euclidBall (d + 1) 1)).nullMeasurableSet,
        e.preimage_image]
    rw [h1]
    refine (measure_mono hsub).trans_eq ?_
    rw [Measure.prod_prod, Real.volume_Icc]
    norm_num
  have hle_real : ballVol (d + 1) ≤ 2 * ballVol d := by
    unfold ballVol
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (euclidBall_measure_lt_top d zero_le_one).ne) hle_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h
  rw [div_le_div_iff₀ (by norm_num) (ballVol_pos (d + 1))]
  linarith

/-- Uniform probability density on the closed Euclidean ball `r B_2^d`. -/
noncomputable def ballDensity (d : ℕ) (r : ℝ) (hr : 0 < r) : Density d where
  pdf := (euclidBall d r).indicator (fun _ => (r ^ d * ballVol d)⁻¹)
  nonneg x := by
    by_cases hx : x ∈ euclidBall d r
    · rw [Set.indicator_of_mem hx]; exact inv_nonneg.mpr (mul_nonneg (pow_nonneg hr.le d) (ballVol_pos d).le)
    · rw [Set.indicator_of_notMem hx]
  integrable :=
    (integrableOn_const (euclidBall_measure_lt_top d hr.le).ne).integrable_indicator
      (measurableSet_euclidBall d r)
  integral_one := by
    rw [integral_indicator (measurableSet_euclidBall d r), setIntegral_const, smul_eq_mul,
      Measure.real, euclidBall_volume_scale d hr]
    exact mul_inv_cancel₀ (mul_pos (pow_pos hr d) (ballVol_pos d)).ne'

lemma hasFiniteRenyiEntropy_ballDensity (d : ℕ) {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    HasFiniteRenyiEntropy α (ballDensity d r hr) := by
  have heq : (fun x : Fin d → ℝ => ((ballDensity d r hr).pdf x) ^ α) =
      (euclidBall d r).indicator (fun _ => ((r ^ d * ballVol d)⁻¹) ^ α) := by
    funext x
    by_cases hx : x ∈ euclidBall d r
    · simp [ballDensity, Set.indicator_of_mem hx]
    · simp [ballDensity, Set.indicator_of_notMem hx, Real.zero_rpow hα.ne']
  unfold HasFiniteRenyiEntropy; rw [heq]
  exact (integrableOn_const (euclidBall_measure_lt_top d hr.le).ne).integrable_indicator
    (measurableSet_euclidBall d r)

lemma renyiPower_ballDensity {d : ℕ} (hd : 1 ≤ d) {r α : ℝ} (hr : 0 < r) (hα : 1 < α) :
    renyiPower α (ballDensity d r hr) = r ^ 2 * (ballVol d) ^ (2 / (d : ℝ)) := by
  have hα0 : 0 < α := by linarith
  have hfin := hasFiniteRenyiEntropy_ballDensity d hr hα0
  rw [renyiPower_eq_rpow hd hα hfin]
  have hnorm : renyiNormPow α (ballDensity d r hr) = (r ^ d * ballVol d) ^ (1 - α) := by
    unfold renyiNormPow
    have heq : (fun x : Fin d → ℝ => ((ballDensity d r hr).pdf x) ^ α) =
        (euclidBall d r).indicator (fun _ => ((r ^ d * ballVol d)⁻¹) ^ α) := by
      funext x
      by_cases hx : x ∈ euclidBall d r
      · simp [ballDensity, Set.indicator_of_mem hx]
      · simp [ballDensity, Set.indicator_of_notMem hx, Real.zero_rpow hα0.ne']
    rw [heq, integral_indicator (measurableSet_euclidBall d r), setIntegral_const, smul_eq_mul,
      Measure.real, euclidBall_volume_scale d hr]
    set V := r ^ d * ballVol d
    have hV : 0 < V := mul_pos (pow_pos hr d) (ballVol_pos d)
    rw [Real.inv_rpow hV.le, ← Real.rpow_neg hV.le, ← Real.rpow_one_add' hV.le (by linarith)]
    · ring_nf
  rw [hnorm, ← Real.rpow_mul (mul_pos (pow_pos hr d) (ballVol_pos d)).le]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα1 : α - 1 ≠ 0 := by linarith
  have hexp : (1 - α) * -(2 / ((d : ℝ) * (α - 1))) = 2 / (d : ℝ) := by
    field_simp [hd0, hα1]; ring
  rw [hexp, Real.mul_rpow (pow_nonneg hr.le d) (ballVol_pos d).le,
    ← Real.rpow_natCast r d, ← Real.rpow_mul hr.le]
  have hd_mul : (d : ℝ) * (2 / (d : ℝ)) = 2 := by field_simp [hd0]
  rw [hd_mul, Real.rpow_two]

/-! ## Section 2: Rotation invariance and slab lower bound for ball convolution -/

/-- Orthogonal invariance of `convDensityD (ballDensity d 1) (ballDensity d r)`:
`(f * g)(x)` depends only on `euclidNorm x`, and equals `(f * g)(R e_0)` where `R = euclidNorm x`.
Proved via an explicit Householder reflection across `(e_0 - x)^⊥`. -/
lemma ballDensity_conv_eq_e0 {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) (x : Fin d → ℝ) :
    (convDensityD (ballDensity d 1 zero_lt_one) (ballDensity d r hr)).pdf x =
      (convDensityD (ballDensity d 1 zero_lt_one) (ballDensity d r hr)).pdf
        (fun i : Fin d => if i = ⟨0, hd⟩ then euclidNorm x else 0) := by
  let e0 : Fin d → ℝ := fun i => if i = ⟨0, hd⟩ then euclidNorm x else 0
  by_cases hxeq : x = e0
  · conv_lhs => rw [hxeq]
  -- Householder reflection `Φ(y) = y - (2 ⟨y, v⟩ / ‖v‖^2) • v` where `v = e0 - x ≠ 0`!
  let v : Fin d → ℝ := e0 - x
  have hv_sq_pos : 0 < euclidNormSq v := by
    have hne : ∃ i : Fin d, v i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hxeq (funext fun i => by have := hall i; dsimp only [v] at this; simp at this; linarith)
    obtain ⟨i, hi⟩ := hne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))
  have he0_sq : euclidNormSq e0 = euclidNormSq x := by
    unfold euclidNormSq
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp [e0, euclidNorm_sq]; rfl
    · intro b _ hb; simp [e0, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  let dot : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun a b => ∑ i : Fin d, a i * b i
  let Φ_lin : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun y => y - (2 * dot y v / euclidNormSq v) • v
      map_add' := fun y1 y2 => by
        funext i
        have hdot : dot (y1 + y2) v = dot y1 v + dot y2 v := by
          dsimp only [dot]; rw [← Finset.sum_add_distrib]; congr 1; funext j; simp [add_mul]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdot]; ring
      map_smul' := fun c y => by
        funext i
        have hdot : dot (c • y) v = c * dot y v := by
          dsimp only [dot]; rw [Finset.mul_sum]; congr 1; funext j; simp [mul_assoc]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hdot]; ring }
  have hΦ_inv : Φ_lin.comp Φ_lin = LinearMap.id := by
    refine LinearMap.ext fun y => funext fun i => ?_
    have hdot_v : dot v v = euclidNormSq v := by
      dsimp only [dot, euclidNormSq]; congr 1; funext j; ring
    have hdot_Φ : dot (Φ_lin y) v = -dot y v := by
      dsimp only [dot, Φ_lin, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : ∀ j, (y j - (2 * (∑ k, y k * v k) / euclidNormSq v) * v j) * v j =
          y j * v j - (2 * (∑ k, y k * v k) / euclidNormSq v) * (v j * v j) := fun j => by ring
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change dot y v - (2 * dot y v / euclidNormSq v) * dot v v = -dot y v
      rw [hdot_v]; field_simp [hv_sq_pos.ne']; ring
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    change (Φ_lin y) i - (2 * dot (Φ_lin y) v / euclidNormSq v) * v i = y i
    rw [hdot_Φ]
    change (y i - (2 * dot y v / euclidNormSq v) * v i) - (2 * -dot y v / euclidNormSq v) * v i = y i
    ring
  have hΦ_norm : ∀ y : Fin d → ℝ, euclidNormSq (Φ_lin y) = euclidNormSq y := fun y => by
    unfold euclidNormSq
    have h1 : ∀ i : Fin d, (Φ_lin y i) ^ 2 =
        (y i) ^ 2 - 2 * (2 * dot y v / euclidNormSq v) * (y i * v i) +
          (2 * dot y v / euclidNormSq v) ^ 2 * (v i) ^ 2 := fun i => by
      change (y i - (2 * dot y v / euclidNormSq v) * v i) ^ 2 = _; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change euclidNormSq y - 2 * (2 * dot y v / euclidNormSq v) * dot y v +
      (2 * dot y v / euclidNormSq v) ^ 2 * euclidNormSq v = euclidNormSq y
    field_simp [hv_sq_pos.ne']; ring
  have hΦ_e0 : Φ_lin e0 = x := by
    have hdot_e0 : 2 * dot e0 v = euclidNormSq v := by
      have hv_exp : euclidNormSq v = euclidNormSq e0 - 2 * dot e0 x + euclidNormSq x := by
        unfold euclidNormSq; dsimp only [dot, v]
        have h1 : ∀ i, (e0 i - x i) ^ 2 = (e0 i) ^ 2 - 2 * (e0 i * x i) + (x i) ^ 2 := fun i => by ring
        simp_rw [Pi.sub_apply, h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hd_exp : dot e0 v = euclidNormSq e0 - dot e0 x := by
        dsimp only [dot, v]; unfold euclidNormSq
        have h1 : ∀ i, e0 i * (e0 i - x i) = (e0 i) ^ 2 - e0 i * x i := fun i => by ring
        simp_rw [Pi.sub_apply, h1, Finset.sum_sub_distrib]
      linarith
    funext i
    change e0 i - (2 * dot e0 v / euclidNormSq v) * (e0 i - x i) = x i
    rw [hdot_e0, div_self hv_sq_pos.ne', one_mul]; ring
  have hΦ_det : |LinearMap.det Φ_lin| = 1 := by
    have h1 := congrArg LinearMap.det hΦ_inv
    rw [LinearMap.det_comp, LinearMap.det_id] at h1
    rcases sq_eq_one_iff.mp (show (LinearMap.det Φ_lin) ^ 2 = 1 by linarith [sq (LinearMap.det Φ_lin)]) with h | h <;>
      simp [h]
  let Φ : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofLinearMap Φ_lin Φ_lin hΦ_inv hΦ_inv
  let Φm : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) := Φ.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hΦ_mp : MeasurePreserving Φm volume volume := by
    refine ⟨Φm.measurable, ?_⟩
    change Measure.map Φ_lin volume = volume
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (f := Φ_lin)
      (by intro h0; rw [h0, abs_zero] at hΦ_det; norm_num at hΦ_det)]
    simp [hΦ_det]
  change (∫ y : Fin d → ℝ, (ballDensity d 1 zero_lt_one).pdf y * (ballDensity d r hr).pdf (x - y)) =
    ∫ y : Fin d → ℝ, (ballDensity d 1 zero_lt_one).pdf y * (ballDensity d r hr).pdf (e0 - y)
  rw [← hΦ_mp.integral_comp' (f := Φm)
    (g := fun y => (ballDensity d 1 zero_lt_one).pdf y * (ballDensity d r hr).pdf (x - y))]
  congr 1; funext y
  have hΦm_eq : Φm y = Φ y := rfl
  rw [hΦm_eq]
  have hmem1 : Φ y ∈ euclidBall d 1 ↔ y ∈ euclidBall d 1 := by
    simp only [euclidBall, Set.mem_setOf_eq]; exact hΦ_norm y ▸ Iff.rfl
  have hmem2 : x - Φ y ∈ euclidBall d r ↔ e0 - y ∈ euclidBall d r := by
    have hsub : x - Φ y = Φ (e0 - y) := by rw [map_sub]; exact congrArg (· - Φ y) hΦ_e0.symm
    rw [hsub]; simp only [euclidBall, Set.mem_setOf_eq]; exact hΦ_norm (e0 - y) ▸ Iff.rfl
  classical
  simp only [ballDensity, Set.indicator]
  rw [if_congr hmem1 rfl rfl, if_congr hmem2 rfl rfl]

/-- Elementary slab lower bound on the convolution `(f * g)(R e_0)` of two uniform balls
of radii `1` and `r ∈ (0, 1]` at distance `R ∈ (√(1 - r^2), 1 + r)`.
Let `d_1 = (R^2 + 1 - r^2) / (2 R)`, `h^2 = 1 - d_1^2 > 0`, and `δ ∈ (0, min (1 - d_1) (R + r - d_1))`.
Integrating over `y_0 ∈ [d_1, d_1 + δ]` and `‖y'‖_2 ≤ h_-` (where `h_-^2 = 1 - (d_1 + δ)^2`)
lies inside `B_2^{d+1} ∩ (R e_0 + r B_2^{d+1})`! -/
lemma ballDensity_conv_slab_lower {d : ℕ} {r R δ hminus : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hR_pos : 0 < R) (_hR_lt : R < 1 + r)
    (hR_gt : 1 - r ^ 2 < R ^ 2) (hδ_pos : 0 < δ)
    (_hd1_add : (R ^ 2 + 1 - r ^ 2) / (2 * R) + δ < 1)
    (hh_pos : 0 < hminus)
    (hh_le : hminus ^ 2 ≤ 1 - ((R ^ 2 + 1 - r ^ 2) / (2 * R) + δ) ^ 2) :
    (ballVol (d + 1) * (r ^ (d + 1) * ballVol (d + 1)))⁻¹ * (δ * (hminus ^ d * ballVol d)) ≤
      (convDensityD (ballDensity (d + 1) 1 zero_lt_one) (ballDensity (d + 1) r hr)).pdf
        (fun i : Fin (d + 1) => if i = 0 then R else 0) := by
  set d1 := (R ^ 2 + 1 - r ^ 2) / (2 * R)
  have hd1_pos : 0 < d1 := div_pos (by nlinarith [hR_gt, hr1, hr]) (by linarith)
  -- Check that for every `t ∈ [d1, d1 + δ]` and `y' ∈ B_2^d(hminus)`,
  -- `(t, y') ∈ B_2^{d+1}(1)` AND `(R - t, -y') ∈ B_2^{d+1}(r)`!
  let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
  let e0 : Fin (d + 1) → ℝ := fun i => if i = 0 then R else 0
  let S : Set (ℝ × (Fin d → ℝ)) := Icc d1 (d1 + δ) ×ˢ euclidBall d hminus
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod (measurableSet_euclidBall d hminus)
  have hS_fin : (volume.prod volume) S < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      (euclidBall_measure_lt_top d hh_pos.le)
  have hS_sub : ∀ p ∈ S, e.symm p ∈ euclidBall (d + 1) 1 ∧ e0 - e.symm p ∈ euclidBall (d + 1) r := by
    rintro ⟨t, y'⟩ ⟨⟨ht1, ht2⟩, hy'⟩
    have hnorm_p : euclidNormSq (e.symm (t, y')) = t ^ 2 + euclidNormSq y' := by
      unfold euclidNormSq
      rw [Fin.sum_univ_succ]
      simp [e, MeasurableEquiv.piFinSuccAbove]
    have hnorm_sub : euclidNormSq (e0 - e.symm (t, y')) = (R - t) ^ 2 + euclidNormSq y' := by
      unfold euclidNormSq
      rw [Fin.sum_univ_succ]
      simp [e, e0, MeasurableEquiv.piFinSuccAbove]
    have h1 : t ^ 2 + euclidNormSq y' ≤ 1 := by
      have ht_sq : t ^ 2 ≤ (d1 + δ) ^ 2 := by nlinarith
      have hy'_le : euclidNormSq y' ≤ hminus ^ 2 := hy'
      linarith [hy'_le, hh_le, ht_sq]
    -- Key radical-hyperplane inequality: for `t ≥ d1`, `(R - t)^2 - r^2 ≤ t^2 - 1`!
    -- Because `(R - t)^2 - r^2 - (t^2 - 1) = R^2 + 1 - r^2 - 2 R t = 2 R (d1 - t) ≤ 0`!
    have hrad : (R - t) ^ 2 - r ^ 2 ≤ t ^ 2 - 1 := by
      have hdiff : (R - t) ^ 2 - r ^ 2 - (t ^ 2 - 1) = 2 * R * (d1 - t) := by
        dsimp only [d1]; field_simp [hR_pos.ne']; ring
      nlinarith
    exact ⟨by show euclidNormSq (e.symm (t, y')) ≤ 1 ^ 2; rw [hnorm_p, one_pow]; exact h1,
           by show euclidNormSq (e0 - e.symm (t, y')) ≤ r ^ 2; rw [hnorm_sub]; linarith⟩
  -- Now integrate over `S` via `e.symm`!
  change _ ≤ ∫ y : Fin (d + 1) → ℝ, (ballDensity (d + 1) 1 zero_lt_one).pdf y * (ballDensity (d + 1) r hr).pdf (e0 - y)
  rw [← hmp.integral_comp' (f := e.symm)
    (g := fun y => (ballDensity (d + 1) 1 zero_lt_one).pdf y * (ballDensity (d + 1) r hr).pdf (e0 - y))]
  set c := (ballVol (d + 1) * (r ^ (d + 1) * ballVol (d + 1)))⁻¹
  have hc_nn : 0 ≤ c := by
    dsimp only [c]; exact inv_nonneg.mpr (mul_nonneg (ballVol_pos _).le (mul_nonneg (pow_nonneg hr.le _) (ballVol_pos _).le))
  have hint_prod : Integrable (fun p : ℝ × (Fin d → ℝ) =>
      (ballDensity (d + 1) 1 zero_lt_one).pdf (e.symm p) * (ballDensity (d + 1) r hr).pdf (e0 - e.symm p))
      (volume.prod volume) := by
    have hdom : Integrable (fun y : Fin (d + 1) → ℝ =>
        (ballDensity (d + 1) 1 zero_lt_one).pdf y * (r ^ (d + 1) * ballVol (d + 1))⁻¹) volume :=
      (ballDensity (d + 1) 1 zero_lt_one).integrable.mul_const _
    have hint_y : Integrable (fun y : Fin (d + 1) → ℝ =>
        (ballDensity (d + 1) 1 zero_lt_one).pdf y * (ballDensity (d + 1) r hr).pdf (e0 - y)) volume := by
      refine hdom.mono' ?_ (Eventually.of_forall fun y => ?_)
      · exact (ballDensity (d + 1) 1 zero_lt_one).integrable.aestronglyMeasurable.mul
          ((ballDensity (d + 1) r hr).integrable.aestronglyMeasurable.comp_quasiMeasurePreserving
            ((measurePreserving_add_left (volume : Measure (Fin (d + 1) → ℝ)) e0).comp
              (Measure.measurePreserving_neg (volume : Measure (Fin (d + 1) → ℝ)))).quasiMeasurePreserving |>.congr
            (Eventually.of_forall fun y => by simp [sub_eq_add_neg]))
      · rw [Real.norm_of_nonneg (mul_nonneg ((ballDensity _ _ _).nonneg y) ((ballDensity _ _ _).nonneg _))]
        refine mul_le_mul_of_nonneg_left ?_ ((ballDensity _ _ _).nonneg y)
        change (euclidBall (d + 1) r).indicator (fun _ => (r ^ (d + 1) * ballVol (d + 1))⁻¹) (e0 - y) ≤ _
        by_cases hmem : e0 - y ∈ euclidBall (d + 1) r
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]; exact inv_nonneg.mpr (mul_nonneg (pow_nonneg hr.le _) (ballVol_pos _).le)
    exact (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_y
  have hS_vol : ((volume.prod volume) S).toReal = δ * (hminus ^ d * ballVol d) := by
    dsimp only [S]
    rw [Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), show d1 + δ - d1 = δ by ring,
      euclidBall_volume_scale d hh_pos]
  calc c * (δ * (hminus ^ d * ballVol d))
      = ∫ _ in S, c ∂(volume.prod volume) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, hS_vol, mul_comm]
    _ ≤ ∫ p in S, (ballDensity (d + 1) 1 zero_lt_one).pdf (e.symm p) *
          (ballDensity (d + 1) r hr).pdf (e0 - e.symm p) ∂(volume.prod volume) := by
        refine setIntegral_mono_on (integrableOn_const hS_fin.ne) hint_prod.integrableOn hS_meas ?_
        intro p hp
        obtain ⟨h1, h2⟩ := hS_sub p hp
        simp only [ballDensity, Set.indicator_of_mem h1, Set.indicator_of_mem h2, one_pow, one_mul,
          c, mul_inv]
        exact le_rfl
    _ ≤ ∫ p : ℝ × (Fin d → ℝ), (ballDensity (d + 1) 1 zero_lt_one).pdf (e.symm p) *
          (ballDensity (d + 1) r hr).pdf (e0 - e.symm p) ∂(volume.prod volume) :=
        setIntegral_le_integral hint_prod (Eventually.of_forall fun p =>
          mul_nonneg ((ballDensity _ _ _).nonneg _) ((ballDensity _ _ _).nonneg _))

/-! ## Section 3: Theorem 5(1) — High-dimensional sharpness of `c_RS(α, t)` for unequal balls -/

/-- **Theorem 5(1) (Unequal Euclidean Balls):**
For every `α > 1` and `r ∈ (0, 1]` (with ratio `t = r^2 ∈ (0, 1]`), the linear R-EPI ratio
of `X ~ Unif(B_2^d)` and `Y ~ Unif(r B_2^d)` converges to `c_RS(α, r^2)` as `d → ∞`. -/
theorem thm_sharp_highd_unequal_balls {α r : ℝ} (hα : 1 < α) (hr : 0 < r) (hr1 : r ≤ 1) :
    Tendsto (fun d : ℕ => repiRatio α 1 (ballDensity (d + 2) 1 zero_lt_one) (ballDensity (d + 2) r hr))
      atTop (𝓝 (cRS α (r ^ 2))) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  set t := r ^ 2
  have ht0 : 0 < t := sq_pos_of_pos hr
  have ht1 : t ≤ 1 := by nlinarith
  -- Lower bound for every `d`: `cRS α t ≤ repiRatio α 1 (ballDensity (d + 2) 1) (ballDensity (d + 2) r)`!
  have hlow : ∀ d : ℕ, cRS α t ≤
      repiRatio α 1 (ballDensity (d + 2) 1 zero_lt_one) (ballDensity (d + 2) r hr) := fun d => by
    have hf := hasFiniteRenyiEntropy_ballDensity (d + 2) zero_lt_one hα0
    have hg := hasFiniteRenyiEntropy_ballDensity (d + 2) hr hα0
    have hrs := (prop_young_holder_ram_sason (by omega : 1 ≤ d + 2) hα hf hg).2
    have hNf := renyiPower_ballDensity (by omega : 1 ≤ d + 2) zero_lt_one hα
    have hNg := renyiPower_ballDensity (by omega : 1 ≤ d + 2) hr hα
    have hrat : min (renyiPower α (ballDensity (d + 2) 1 zero_lt_one)) (renyiPower α (ballDensity (d + 2) r hr)) /
        max (renyiPower α (ballDensity (d + 2) 1 zero_lt_one)) (renyiPower α (ballDensity (d + 2) r hr)) = t := by
      rw [hNf, hNg, one_pow, one_mul]
      have hv : 0 < (ballVol (d + 2)) ^ (2 / ((d + 2 : ℕ) : ℝ)) := Real.rpow_pos_of_pos (ballVol_pos _) _
      have hle : r ^ 2 * (ballVol (d + 2)) ^ (2 / ((d + 2 : ℕ) : ℝ)) ≤ (ballVol (d + 2)) ^ (2 / ((d + 2 : ℕ) : ℝ)) := by
        nlinarith [ht1]
      rw [min_eq_right hle, max_eq_left hle, mul_div_cancel_right₀ _ hv.ne']
    rwa [hrat] at hrs
  -- Upper bound: show for every `ε > 0`, eventually `repiRatio ≤ cRS α t + ε`!
  -- Using `tendsto_order`, since `cRS α t ≤ repiRatio` always, it suffices to show
  -- `∀ b > cRS α t, ∀ᶠ d in atTop, repiRatio ... < b`!
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun d => lt_of_lt_of_le ha (hlow d),
    fun b hb => ?_⟩
  -- Let `u* = radicalOptU α t ∈ (1 - t, (1 + r)^2)` and `R* = √(u*) ∈ (√(1 - t), 1 + r)`.
  obtain ⟨_, hu_gt, hu_lt⟩ := radicalOptU_spec hα ht0 ht1
  set ustar := radicalOptU α t
  have hustar_pos : 0 < ustar := by linarith
  set Rstar := Real.sqrt ustar
  have hRstar_pos : 0 < Rstar := Real.sqrt_pos.mpr hustar_pos
  have hRstar_sq : Rstar ^ 2 = ustar := Real.sq_sqrt hustar_pos.le
  have hRstar_lt : Rstar < 1 + r := by
    have hsq : Real.sqrt t = r := Real.sqrt_sq hr.le
    have h1 : ustar < (1 + r) ^ 2 := hsq ▸ hu_lt
    exact (Real.sqrt_lt' (by linarith only [hr])).mpr h1
  set Pstar := 4 * t * ustar - (ustar - (1 - t)) ^ 2
  have hPstar_pos : 0 < Pstar := by
    have hfac : Pstar = ((1 + r) ^ 2 - ustar) * (ustar - (1 - r) ^ 2) := by
      dsimp only [Pstar, t]; ring
    have hsq : Real.sqrt t = r := Real.sqrt_sq hr.le
    have h1 : ustar < (1 + r) ^ 2 := hsq ▸ hu_lt
    have h2 : (1 - r) ^ 2 ≤ 1 - t := by
      dsimp only [t]; nlinarith only [hr, hr1]
    rw [hfac]; exact mul_pos (by linarith only [h1]) (by linarith only [hu_gt, h2])
  set Mstar := Rstar * (Real.sqrt (Pstar / (4 * ustar)) / r) ^ α
  have hMstar_pos : 0 < Mstar := by positivity
  have hMstar_val : Mstar ^ (-(2 / (α - 1))) / (1 + t) = cRS α t := by
    rw [cRS_eq_at_radicalOptLam hα ht0 ht1, ← (radical_hyperplane_bijection hα ht0 ht1).2.2]
    congr 1
    have hM2 : Mstar ^ 2 = (4 * t) ^ (-α) * ustar ^ (1 - α) * Pstar ^ α := by
      dsimp only [Mstar]
      have hsq_in : (Real.sqrt (Pstar / (4 * ustar)) / r) ^ 2 = Pstar / ((4 * t) * ustar) := by
        rw [div_pow, Real.sq_sqrt (div_nonneg hPstar_pos.le (by positivity))]
        dsimp only [t]; ring
      rw [mul_pow, hRstar_sq, ← Real.rpow_two ((Real.sqrt (Pstar / (4 * ustar)) / r) ^ α),
        ← Real.rpow_mul (by positivity), mul_comm α 2, Real.rpow_mul (by positivity),
        Real.rpow_two, hsq_in,
        Real.div_rpow hPstar_pos.le (by positivity),
        Real.mul_rpow (by positivity) hustar_pos.le,
        Real.rpow_neg (by positivity), Real.rpow_sub hustar_pos, Real.rpow_one]
      have h4t_ne : (4 * t) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      have hu_ne : ustar ^ α ≠ 0 := (Real.rpow_pos_of_pos hustar_pos _).ne'
      field_simp [h4t_ne, hu_ne]
    rw [show -(2 / (α - 1)) = 2 * -(1 / (α - 1)) by ring, Real.rpow_mul hMstar_pos.le,
      Real.rpow_two, hM2]
  have hcont_M : ContinuousAt (fun M : ℝ => M ^ (-(2 / (α - 1))) / (1 + t)) Mstar :=
    (Real.continuousAt_rpow_const Mstar _ (Or.inl hMstar_pos.ne')).div_const (1 + t)
  have hlt_b : (fun M : ℝ => M ^ (-(2 / (α - 1))) / (1 + t)) Mstar < b := by
    dsimp only; rw [hMstar_val]; exact hb
  obtain ⟨εM, hεM_pos, hεM_spec⟩ := Metric.continuousAt_iff.mp hcont_M (b - cRS α t) (by linarith only [hb])
  set M0 := max (Mstar / 2) (Mstar - εM / 2)
  have hM0_pos : 0 < M0 := lt_of_lt_of_le (by linarith only [hMstar_pos]) (le_max_left _ _)
  have hM0_lt : M0 < Mstar := max_lt (by linarith only [hMstar_pos]) (by linarith only [hεM_pos])
  have hM0_val : M0 ^ (-(2 / (α - 1))) / (1 + t) < b := by
    have hdist : dist M0 Mstar < εM := by
      rw [Real.dist_eq, abs_of_neg (by linarith only [hM0_lt]), neg_sub]
      have hmr : Mstar - εM / 2 ≤ M0 := le_max_right _ _
      linarith only [hmr, hεM_pos]
    have h1 := hεM_spec hdist
    rw [hMstar_val, Real.dist_eq] at h1
    linarith only [(abs_lt.mp h1).2]
  -- Choose `η > 0` and `δ > 0` small enough that on `[Rstar - η, Rstar + η]`,
  -- `1 - t < (Rstar - η)^2`, `Rstar + η < 1 + r`, `d1(R) + δ < 1`, and
  -- `(Rstar - η) * (h_-(R) / r)^α > M1` where `M0 < M1 < Mstar`!
  set M1 := (M0 + Mstar) / 2
  have hM0_lt_M1 : M0 < M1 := by dsimp only [M1]; linarith only [hM0_lt]
  have hM1_lt_Mstar : M1 < Mstar := by dsimp only [M1]; linarith only [hM0_lt]
  -- Define `d1(R) = (R^2 + 1 - t) / (2 R)`. At `Rstar`, `1 - d1(Rstar)^2 = Pstar / (4 ustar) > 0`.
  have hd1_star_lt1 : (Rstar ^ 2 + 1 - t) / (2 * Rstar) < 1 := by
    rw [div_lt_one (by linarith), hRstar_sq]
    have h1 : 0 < (1 - Rstar) ^ 2 + t := by positivity
    nlinarith [hRstar_sq, ht0, hr1, hRstar_lt]
  have hh_star_eq : 1 - ((Rstar ^ 2 + 1 - t) / (2 * Rstar)) ^ 2 = Pstar / (4 * ustar) := by
    dsimp only [Pstar]
    rw [← hRstar_sq]
    field_simp [hRstar_pos.ne']
    ring
  -- By continuity of `(R, δ) ↦ (R - η) * (√(1 - (d1(R) + δ)^2) / r)^α` at `(Rstar, 0)`,
  -- there exist `η > 0` and `δ > 0` such that for all `R ∈ [Rstar - η, Rstar + η]`:
  -- (i) `1 - t < R^2`, `0 < R`, `R < 1 + r`,
  -- (ii) `d1(R) + δ < 1`, `hminus > 0` with `hminus^2 = inf_{R} (1 - (d1(R) + δ)^2)` — even simpler,
  --      pick a SINGLE constant `hminus > 0` with `hminus^2 < 1 - (d1(R) + δ)^2` for all `R ∈ [Rstar - η, Rstar + η]`
  --      and `(Rstar - η) * (hminus / r)^α > M1`!
  set hstar := Real.sqrt (Pstar / (4 * ustar))
  have hhstar_pos : 0 < hstar := Real.sqrt_pos.mpr (div_pos hPstar_pos (by positivity))
  have hhstar_sq : hstar ^ 2 = Pstar / (4 * ustar) := Real.sq_sqrt (div_nonneg hPstar_pos.le (by positivity))
  -- Choose `θ ∈ (0, 1)` close enough to `1` so `(θ * Rstar) * ((θ * hstar) / r)^α > M1`!
  have hcont_θ : ContinuousAt (fun θ : ℝ => (θ * Rstar) * ((θ * hstar) / r) ^ α) 1 := by
    have h1 : ContinuousAt (fun θ : ℝ => θ * Rstar) 1 := continuousAt_id.mul continuousAt_const
    have h2 : ContinuousAt (fun θ : ℝ => (θ * hstar) / r) 1 := (continuousAt_id.mul continuousAt_const).div_const r
    have h2_ne : (1 * hstar) / r ≠ 0 := (div_pos (by linarith only [hhstar_pos]) hr).ne'
    have h3 : ContinuousAt (fun x : ℝ => x ^ α) ((1 * hstar) / r) :=
      Real.continuousAt_rpow_const ((1 * hstar) / r) α (Or.inl h2_ne)
    exact h1.mul (ContinuousAt.comp (g := fun x : ℝ => x ^ α) (f := fun θ : ℝ => (θ * hstar) / r) h3 h2)
  have hθ_at1 : ((1 : ℝ) * Rstar) * (((1 : ℝ) * hstar) / r) ^ α = Mstar := by
    simp only [one_mul]; rfl
  obtain ⟨εθ, hεθ_pos, hεθ_spec⟩ := Metric.continuousAt_iff.mp hcont_θ (Mstar - M1) (by linarith)
  set θ := max (1 / 2) (1 - εθ / 2)
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hθ_lt1 : θ < 1 := max_lt (by norm_num) (by linarith)
  have hθ_gt_M1 : M1 < (θ * Rstar) * ((θ * hstar) / r) ^ α := by
    have hdist : dist θ 1 < εθ := by
      rw [Real.dist_eq, abs_of_neg (by linarith), neg_sub]
      linarith [le_max_right (1 / 2 : ℝ) (1 - εθ / 2)]
    have h1 := hεθ_spec hdist
    rw [hθ_at1, Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).1]
  set hminus := θ * hstar
  have hhminus_pos : 0 < hminus := mul_pos hθ_pos hhstar_pos
  have hhminus_sq_lt : hminus ^ 2 < 1 - ((Rstar ^ 2 + 1 - t) / (2 * Rstar)) ^ 2 := by
    rw [hh_star_eq, ← hhstar_sq]; dsimp only [hminus]
    have hθsq : θ ^ 2 < 1 := by nlinarith only [hθ_pos, hθ_lt1]
    nlinarith only [sq_pos_of_pos hhstar_pos, hθsq]
  -- Continuity of `(R, δ) ↦ 1 - ((R^2 + 1 - t)/(2 R) + δ)^2` at `(Rstar, 0)` gives `η, δ > 0`!
  let F : ℝ × ℝ → ℝ := fun p => 1 - ((p.1 ^ 2 + 1 - t) / (2 * p.1) + p.2) ^ 2
  have hF_cont : ContinuousAt F (Rstar, 0) := by
    have hd1_c : ContinuousAt (fun p : ℝ × ℝ => (p.1 ^ 2 + 1 - t) / (2 * p.1)) (Rstar, 0) :=
      (((continuousAt_fst.pow 2).add continuousAt_const).sub continuousAt_const).div
        (continuousAt_const.mul continuousAt_fst) (mul_pos (by norm_num : (0 : ℝ) < 2) hRstar_pos).ne'
    exact continuousAt_const.sub ((hd1_c.add continuousAt_snd).pow 2)
  have hF_val : hminus ^ 2 < F (Rstar, 0) := by simpa [F] using hhminus_sq_lt
  obtain ⟨ρ1, hρ1_pos, hρ1_spec⟩ := Metric.continuousAt_iff.mp hF_cont (F (Rstar, 0) - hminus ^ 2) (by linarith only [hF_val])
  -- Also continuity of `(R, δ) ↦ (R^2 + 1 - t)/(2 R) + δ < 1` at `(Rstar, 0)`
  let G : ℝ × ℝ → ℝ := fun p => (p.1 ^ 2 + 1 - t) / (2 * p.1) + p.2
  have hG_cont : ContinuousAt G (Rstar, 0) :=
    ((((continuousAt_fst.pow 2).add continuousAt_const).sub continuousAt_const).div
      (continuousAt_const.mul continuousAt_fst) (mul_pos (by norm_num : (0 : ℝ) < 2) hRstar_pos).ne').add continuousAt_snd
  have hG_val : G (Rstar, 0) < 1 := by simpa [G] using hd1_star_lt1
  obtain ⟨ρ2, hρ2_pos, hρ2_spec⟩ := Metric.continuousAt_iff.mp hG_cont (1 - G (Rstar, 0)) (by linarith only [hG_val])
  have hRstar_gt_sqrt : Real.sqrt (1 - t) < Rstar := by
    rw [Real.sqrt_lt_sqrt_iff (by linarith)]; linarith only [hu_gt]
  have hη_exists : ∃ η : ℝ, 0 < η ∧ η < ρ1 ∧ η < ρ2 ∧ η ≤ (1 - θ) * Rstar ∧
      η ≤ (1 + r - Rstar) / 2 ∧ η ≤ (Rstar - Real.sqrt (1 - t)) / 2 := by
    refine ⟨min (min (ρ1 / 2) (ρ2 / 2))
      (min ((1 - θ) * Rstar) (min ((1 + r - Rstar) / 2) ((Rstar - Real.sqrt (1 - t)) / 2))),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (by linarith only [hρ1_pos]) (by linarith only [hρ2_pos]))
        (lt_min (mul_pos (by linarith only [hθ_lt1]) hRstar_pos)
          (lt_min (by linarith only [hRstar_lt]) (by linarith only [hRstar_gt_sqrt])))
    · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith only [hρ1_pos])
    · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith only [hρ2_pos])
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨η, hη_pos, hη1, hη2, hη_θ, hη_hi, hη_lo⟩ := hη_exists
  set δ := η
  have hδ_pos : 0 < δ := hη_pos
  have hRlow_ge : θ * Rstar ≤ Rstar - η := by linarith only [hη_θ]
  have hRlow_pos : 0 < Rstar - η := lt_of_lt_of_le (mul_pos hθ_pos hRstar_pos) hRlow_ge
  have hRhigh_lt : Rstar + η < 1 + r := by linarith only [hη_hi, hRstar_lt]
  have hRlow_gt_sqrt : Real.sqrt (1 - t) < Rstar - η := by linarith only [hη_lo, hRstar_gt_sqrt]
  -- Uniform lower bound on `(f * g)(x)` for ALL `x` in the shell `Rstar - η ≤ euclidNorm x ≤ Rstar + η`!
  have hshell_lb : ∀ (d : ℕ) (x : Fin (d + 2) → ℝ),
      Rstar - η ≤ euclidNorm x → euclidNorm x ≤ Rstar + η →
      (ballVol (d + 2) * (r ^ (d + 2) * ballVol (d + 2)))⁻¹ * (δ * (hminus ^ (d + 1) * ballVol (d + 1))) ≤
        (convDensityD (ballDensity (d + 2) 1 zero_lt_one) (ballDensity (d + 2) r hr)).pdf x := by
    intro d x hx1 hx2
    rw [ballDensity_conv_eq_e0 (by omega : 1 ≤ d + 2) hr x]
    set R := euclidNorm x
    have hR_pos : 0 < R := lt_of_lt_of_le hRlow_pos hx1
    have hR_lt : R < 1 + r := lt_of_le_of_lt hx2 hRhigh_lt
    have hR_gt : 1 - r ^ 2 < R ^ 2 := by
      have hsq : Real.sqrt (1 - t) < R := lt_of_lt_of_le hRlow_gt_sqrt hx1
      have hrt := Real.sq_sqrt (show 0 ≤ 1 - t by linarith only [ht1])
      nlinarith only [hsq, hrt, Real.sqrt_nonneg (1 - t)]
    have hdist_R : dist (R, δ) (Rstar, 0) < min ρ1 ρ2 := by
      rw [Prod.dist_eq, max_lt_iff]
      have h1 : dist R Rstar ≤ η := by
        rw [Real.dist_eq, abs_le]; constructor <;> linarith only [hx1, hx2]
      have h2 : dist δ 0 = η := by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact ⟨lt_of_le_of_lt h1 (lt_min hη1 hη2), h2.symm ▸ lt_min hη1 hη2⟩
    have hd1_add : (R ^ 2 + 1 - r ^ 2) / (2 * R) + δ < 1 := by
      have h := hρ2_spec (lt_of_lt_of_le hdist_R (min_le_right _ _))
      rw [Real.dist_eq] at h
      have : G (R, δ) < 1 := by linarith only [(abs_lt.mp h).2]
      exact this
    have hh_le : hminus ^ 2 ≤ 1 - ((R ^ 2 + 1 - r ^ 2) / (2 * R) + δ) ^ 2 := by
      have h := hρ1_spec (lt_of_lt_of_le hdist_R (min_le_left _ _))
      rw [Real.dist_eq] at h
      have : hminus ^ 2 < F (R, δ) := by linarith only [(abs_lt.mp h).1]
      exact this.le
    exact ballDensity_conv_slab_lower (d := d + 1) hr hr1 hR_pos hR_lt hR_gt hδ_pos hd1_add hhminus_pos hh_le
  -- Now integrate `(f * g)^α` over the spherical shell `euclidBall (d+2) (Rstar + η) \ euclidBall (d+2) (Rstar - η)`!
  -- This gives an explicit lower bound on `(v_{d+2}^{α-1} ∫ (f * g)^α)^{1/(d+2)}` that tends to
  -- `(Rstar + η) * (hminus / r)^α > (θ * Rstar) * (hminus / r)^α > M1 > M0`!
  -- WAIT: Notice `(Rstar + η)^d - (Rstar - η)^d ≥ (1/2) (Rstar + η)^d` for large `d`, and `Rstar + η > θ * Rstar`!
  have hM1_lt_shell : M1 < (Rstar + η) * (hminus / r) ^ α := by
    have h1 : θ * Rstar < Rstar + η := by linarith [hRlow_ge, hη_pos]
    exact lt_trans hθ_gt_M1 (mul_lt_mul_of_pos_right h1 (by positivity))
  -- Lower bound on `repiRatio` via shell integral:
  have hratio_ub : ∀ᶠ d : ℕ in atTop,
      repiRatio α 1 (ballDensity (d + 2) 1 zero_lt_one) (ballDensity (d + 2) r hr) < b := by
    -- Let `A(d) = (v_{d+2}^{α-1} ∫ (f * g)^α)^{1/(d+2)}`.
    -- We have `repiRatio = A(d)^{-2/(α-1)} / (1 + t)`, so it suffices to show `A(d) > M0` eventually!
    -- Show `A(d) ≥ (1/2)^{1/(d+2)} * ((δ / (2 hminus)) ^ α)^{1/(d+2)} * (Rstar + η) * (hminus / r)^α` eventually!
    have hratio_lt1 : (Rstar - η) / (Rstar + η) < 1 :=
      (div_lt_one (by linarith)).mpr (by linarith)
    have hpow_zero : Tendsto (fun d : ℕ => ((Rstar - η) / (Rstar + η)) ^ (d + 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hRlow_pos.le (by linarith)) hratio_lt1).comp
        (tendsto_add_atTop_nat 2)
    have hshell_half : ∀ᶠ d : ℕ in atTop,
        (1 / 2 : ℝ) * (Rstar + η) ^ (d + 2) ≤ (Rstar + η) ^ (d + 2) - (Rstar - η) ^ (d + 2) := by
      filter_upwards [(tendsto_order.mp hpow_zero).2 (1 / 2 : ℝ) (by norm_num)] with d hd
      have hpos : 0 < (Rstar + η) ^ (d + 2) := pow_pos (by linarith) _
      have h1 : (Rstar - η) ^ (d + 2) / (Rstar + η) ^ (d + 2) < 1 / 2 := by
        rw [← div_pow]; exact hd
      have h2 : (Rstar - η) ^ (d + 2) < (1 / 2 : ℝ) * (Rstar + η) ^ (d + 2) :=
        (div_lt_iff₀ hpos).mp h1
      linarith
    set C0 := (1 / 2 : ℝ) * (δ / (2 * hminus)) ^ α
    have hC0_pos : 0 < C0 := by positivity
    have hC0_lim : Tendsto (fun d : ℕ => C0 ^ (1 / ((d + 2 : ℕ) : ℝ)) * ((Rstar + η) * (hminus / r) ^ α))
        atTop (𝓝 ((Rstar + η) * (hminus / r) ^ α)) := by
      have hexp0 : Tendsto (fun d : ℕ => (1 : ℝ) / ((d + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 2))
      have h1 : Tendsto (fun d : ℕ => C0 ^ (1 / ((d + 2 : ℕ) : ℝ))) atTop (𝓝 1) := by
        have hc := (Real.continuousAt_const_rpow (a := C0) (b := (0 : ℝ)) hC0_pos.ne').tendsto.comp hexp0
        simpa [Function.comp_def, Real.rpow_zero] using hc
      simpa [one_mul] using h1.mul_const ((Rstar + η) * (hminus / r) ^ α)
    have hC0_gt_M0 : ∀ᶠ d : ℕ in atTop,
        M0 < C0 ^ (1 / ((d + 2 : ℕ) : ℝ)) * ((Rstar + η) * (hminus / r) ^ α) :=
      (tendsto_order.mp hC0_lim).1 M0 (lt_trans hM0_lt_M1 hM1_lt_shell)
    filter_upwards [hshell_half, hC0_gt_M0] with d hd_shell hd_M0
    set N := d + 2
    have hN1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    let f := ballDensity N 1 zero_lt_one
    let g := ballDensity N r hr
    have hf := hasFiniteRenyiEntropy_ballDensity N zero_lt_one hα0
    have hg := hasFiniteRenyiEntropy_ballDensity N hr hα0
    have hfg := (hasFiniteRenyiEntropy_conv hα hf hg).1
    -- Shell `Shell = euclidBall N (Rstar + η) \ euclidBall N (Rstar - η)`
    let Shell : Set (Fin N → ℝ) := euclidBall N (Rstar + η) \ euclidBall N (Rstar - η)
    have hShell_meas : MeasurableSet Shell :=
      (measurableSet_euclidBall N _).diff (measurableSet_euclidBall N _)
    have hShell_sub : euclidBall N (Rstar - η) ⊆ euclidBall N (Rstar + η) := by
      intro x hx
      show euclidNormSq x ≤ (Rstar + η) ^ 2
      have hsq_le : (Rstar - η) ^ 2 ≤ (Rstar + η) ^ 2 := by nlinarith only [hRstar_pos, hη_pos]
      exact hx.trans hsq_le
    have hRhigh_pos : 0 < Rstar + η := by linarith only [hRstar_pos, hη_pos]
    have hShell_fin : volume Shell < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset) (euclidBall_measure_lt_top N hRhigh_pos.le)
    have hShell_vol : (volume Shell).toReal = ((Rstar + η) ^ N - (Rstar - η) ^ N) * ballVol N := by
      rw [measure_sdiff hShell_sub (measurableSet_euclidBall N _).nullMeasurableSet
          (euclidBall_measure_lt_top N hRlow_pos.le).ne,
        ENNReal.toReal_sub_of_le (measure_mono hShell_sub) (euclidBall_measure_lt_top N hRhigh_pos.le).ne,
        euclidBall_volume_scale N hRhigh_pos, euclidBall_volume_scale N hRlow_pos]
      ring
    -- Constant lower bound `L` on `(f * g)(x)` on `Shell`
    set L := (ballVol N * (r ^ N * ballVol N))⁻¹ * (δ * (hminus ^ (d + 1) * ballVol (d + 1)))
    have hL_pos : 0 < L := by
      dsimp only [L]
      exact mul_pos (inv_pos.mpr (mul_pos (ballVol_pos N) (mul_pos (pow_pos hr N) (ballVol_pos N))))
        (mul_pos hδ_pos (mul_pos (pow_pos hhminus_pos _) (ballVol_pos _)))
    have hI_lb : L ^ α * (volume Shell).toReal ≤ renyiNormPow α (convDensityD f g) := by
      calc L ^ α * (volume Shell).toReal
          = ∫ _ in Shell, L ^ α := by rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
        _ ≤ ∫ x in Shell, ((convDensityD f g).pdf x) ^ α := by
            refine setIntegral_mono_on (integrableOn_const hShell_fin.ne) hfg.integrableOn hShell_meas ?_
            intro x hx
            have hx1 : Rstar - η ≤ euclidNorm x := by
              have hnot : ¬ (euclidNormSq x ≤ (Rstar - η) ^ 2) := hx.2
              push Not at hnot
              have := Real.sqrt_lt_sqrt (sq_nonneg (Rstar - η)) hnot
              rw [Real.sqrt_sq hRlow_pos.le] at this
              exact this.le
            have hx2 : euclidNorm x ≤ Rstar + η := by
              have hle : euclidNormSq x ≤ (Rstar + η) ^ 2 := hx.1
              have := Real.sqrt_le_sqrt hle
              rwa [Real.sqrt_sq hRhigh_pos.le] at this
            exact Real.rpow_le_rpow hL_pos.le (hshell_lb d x hx1 hx2) hα0.le
        _ ≤ renyiNormPow α (convDensityD f g) :=
            setIntegral_le_integral hfg (Eventually.of_forall fun x => Real.rpow_nonneg ((convDensityD f g).nonneg x) α)
    -- Lower bound `ballVol N ^ (α - 1) * renyiNormPow α (convDensityD f g)`!
    have hL_simp : (ballVol N) ^ (α - 1) * (L ^ α * (volume Shell).toReal) ≥
        C0 * ((Rstar + η) * (hminus / r) ^ α) ^ N := by
      have hrat_v : (1 / 2 : ℝ) ≤ ballVol (d + 1) / ballVol N := ballVol_ratio_ge_half (d + 1)
      have hL_ge : (δ / (2 * hminus)) * (hminus / r) ^ N * (ballVol N)⁻¹ ≤ L := by
        dsimp only [L]
        have hv_ne : ballVol N ≠ 0 := (ballVol_pos N).ne'
        have hr_ne : r ^ N ≠ 0 := (pow_pos hr N).ne'
        have hh_ne : hminus ≠ 0 := hhminus_pos.ne'
        have hpow_h : hminus ^ (d + 1) = hminus ^ N / hminus := by
          change hminus ^ (d + 1) = hminus ^ (d + 1 + 1) / hminus
          rw [pow_succ hminus (d + 1), mul_div_cancel_right₀ _ hh_ne]
        rw [hpow_h, div_pow]
        have h1 : (δ / (2 * hminus)) * (hminus ^ N / r ^ N) * (ballVol N)⁻¹ =
            (ballVol N * (r ^ N * ballVol N))⁻¹ * (δ * ((hminus ^ N / hminus) * ((1 / 2 : ℝ) * ballVol N))) := by
          field_simp [hv_ne, hr_ne, hh_ne]
        rw [h1]
        have hbv : (1 / 2 : ℝ) * ballVol N ≤ ballVol (d + 1) := (le_div_iff₀ (ballVol_pos N)).mp hrat_v
        have hcoeff_nn : 0 ≤ (ballVol N * (r ^ N * ballVol N))⁻¹ * (δ * (hminus ^ N / hminus)) := by
          exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (ballVol_pos N).le (mul_nonneg (pow_nonneg hr.le N) (ballVol_pos N).le)))
            (mul_nonneg hδ_pos.le (div_nonneg (pow_nonneg hhminus_pos.le N) hhminus_pos.le))
        calc (ballVol N * (r ^ N * ballVol N))⁻¹ * (δ * ((hminus ^ N / hminus) * ((1 / 2 : ℝ) * ballVol N)))
            = ((ballVol N * (r ^ N * ballVol N))⁻¹ * (δ * (hminus ^ N / hminus))) * ((1 / 2 : ℝ) * ballVol N) := by ring
          _ ≤ ((ballVol N * (r ^ N * ballVol N))⁻¹ * (δ * (hminus ^ N / hminus))) * ballVol (d + 1) :=
              mul_le_mul_of_nonneg_left hbv hcoeff_nn
          _ = (ballVol N * (r ^ N * ballVol N))⁻¹ * (δ * ((hminus ^ N / hminus) * ballVol (d + 1))) := by ring
      have hmr_nn : 0 ≤ hminus / r := div_nonneg hhminus_pos.le hr.le
      have hdh_nn : 0 ≤ δ / (2 * hminus) := div_nonneg hδ_pos.le (mul_nonneg (by norm_num) hhminus_pos.le)
      have hLα_ge : ((δ / (2 * hminus)) * (hminus / r) ^ N * (ballVol N)⁻¹) ^ α ≤ L ^ α :=
        Real.rpow_le_rpow (mul_nonneg (mul_nonneg hdh_nn (pow_nonneg hmr_nn N)) (inv_nonneg.mpr (ballVol_pos N).le)) hL_ge hα0.le
      rw [hShell_vol]
      have hV_ge : (1 / 2 : ℝ) * (Rstar + η) ^ N * ballVol N ≤ ((Rstar + η) ^ N - (Rstar - η) ^ N) * ballVol N :=
        mul_le_mul_of_nonneg_right hd_shell (ballVol_pos N).le
      have hprod := mul_le_mul hLα_ge hV_ge
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hRhigh_pos.le N)) (ballVol_pos N).le)
        (Real.rpow_nonneg hL_pos.le α)
      have hprod2 := mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg (ballVol_pos N).le (α - 1))
      refine le_trans (le_of_eq ?_) hprod2
      rw [Real.mul_rpow (mul_nonneg hdh_nn (pow_nonneg hmr_nn N)) (inv_nonneg.mpr (ballVol_pos N).le),
        Real.mul_rpow hdh_nn (pow_nonneg hmr_nn N),
        Real.inv_rpow (ballVol_pos N).le, ← Real.rpow_natCast (hminus / r) N,
        ← Real.rpow_mul hmr_nn, mul_comm (N : ℝ) α,
        Real.rpow_mul hmr_nn, Real.rpow_natCast,
        mul_pow]
      have hbv_cancel : (ballVol N) ^ (α - 1) * ((ballVol N) ^ α)⁻¹ * ballVol N = 1 := by
        have hpos := ballVol_pos N
        rw [show (ballVol N) ^ (α - 1) * ((ballVol N) ^ α)⁻¹ * ballVol N =
          ((ballVol N) ^ (α - 1) * ballVol N) / (ballVol N) ^ α by ring,
          ← Real.rpow_add_one hpos.ne', sub_add_cancel, div_self (Real.rpow_pos_of_pos hpos α).ne']
      dsimp only [C0]
      calc (1 / 2 : ℝ) * (δ / (2 * hminus)) ^ α * ((Rstar + η) ^ N * ((hminus / r) ^ α) ^ N)
          = (1 / 2 : ℝ) * (δ / (2 * hminus)) ^ α * ((Rstar + η) ^ N * ((hminus / r) ^ α) ^ N) *
              ((ballVol N) ^ (α - 1) * ((ballVol N) ^ α)⁻¹ * ballVol N) := by rw [hbv_cancel, mul_one]
        _ = (ballVol N) ^ (α - 1) * ((δ / (2 * hminus)) ^ α * ((hminus / r) ^ α) ^ N * ((ballVol N) ^ α)⁻¹ *
              (1 / 2 * (Rstar + η) ^ N * ballVol N)) := by ring
    -- Take `1 / N`-th power and compare with `M0`!
    set I := (ballVol N) ^ (α - 1) * renyiNormPow α (convDensityD f g)
    have hI_pos : 0 < I := mul_pos (Real.rpow_pos_of_pos (ballVol_pos N) _) (renyiNormPow_pos hα0 hfg)
    have hI_ge : C0 * ((Rstar + η) * (hminus / r) ^ α) ^ N ≤ I :=
      hL_simp.trans (mul_le_mul_of_nonneg_left hI_lb (Real.rpow_nonneg (ballVol_pos N).le (α - 1)))
    have hA_gt_M0 : M0 < I ^ (1 / (N : ℝ)) := by
      refine lt_of_lt_of_le hd_M0 ?_
      have h1 := Real.rpow_le_rpow (by positivity) hI_ge (show 0 ≤ 1 / (N : ℝ) by positivity)
      refine le_trans ?_ h1
      rw [Real.mul_rpow hC0_pos.le (pow_nonneg (by positivity) N),
        ← Real.rpow_natCast _ N, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hNpos.ne', Real.rpow_one]
    -- Finally, `repiRatio α 1 f g = (I ^ (1 / N)) ^ (-(2 / (α - 1))) / (1 + t) < M0 ^ (-(2 / (α - 1))) / (1 + t) < b`!
    have hrepi_eq : repiRatio α 1 f g = (I ^ (1 / (N : ℝ))) ^ (-(2 / (α - 1))) / (1 + t) := by
      unfold repiRatio
      rw [powerMean_one (renyiPower_pos α f).le (renyiPower_pos α g).le,
        renyiPower_eq_rpow hN1 hα hfg,
        renyiPower_ballDensity hN1 zero_lt_one hα,
        renyiPower_ballDensity hN1 hr hα, one_pow, one_mul]
      set vpow := (ballVol N) ^ (2 / (N : ℝ))
      have hvpow_pos : 0 < vpow := Real.rpow_pos_of_pos (ballVol_pos N) _
      rw [show vpow + r ^ 2 * vpow = (1 + t) * vpow by dsimp only [t]; ring,
        ← div_div, div_right_comm]
      congr 1
      -- Show `renyiNormPow α (convDensityD f g) ^ (-(2 / (N * (α - 1)))) / vpow = (I ^ (1 / N)) ^ (-(2 / (α - 1)))`!
      rw [← Real.rpow_mul hI_pos.le]
      have hexp_I : 1 / (N : ℝ) * -(2 / (α - 1)) = -(2 / ((N : ℝ) * (α - 1))) := by
        field_simp [hNpos.ne', hα1.ne']
      rw [hexp_I]
      dsimp only [I]
      rw [Real.mul_rpow (Real.rpow_pos_of_pos (ballVol_pos N) _).le (renyiNormPow_pos hα0 hfg).le,
        ← Real.rpow_mul (ballVol_pos N).le]
      have hexp_v : (α - 1) * -(2 / ((N : ℝ) * (α - 1))) = -(2 / (N : ℝ)) := by
        field_simp [hNpos.ne', hα1.ne']
      rw [hexp_v, Real.rpow_neg (ballVol_pos N).le, inv_mul_eq_div]
    rw [hrepi_eq]
    have hpow_lt : (I ^ (1 / (N : ℝ))) ^ (-(2 / (α - 1))) < M0 ^ (-(2 / (α - 1))) := by
      rw [Real.rpow_neg (Real.rpow_pos_of_pos hI_pos _).le, Real.rpow_neg hM0_pos.le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hM0_pos _)
        (Real.rpow_lt_rpow hM0_pos.le hA_gt_M0 (by positivity))
    exact (div_lt_div_iff_of_pos_right (by linarith)).mpr hpow_lt |>.trans hM0_val
  exact hratio_ub

/-! ## Section 4: Corollary 1 (High-dimensional limits of `c_d(α)` and `β_d(α)`) -/

/-- **Corollary 1 (Part 1 — Limit and infimum of `c_d(α)`):**
For every `α > 1`, `lim_{d → ∞} c_d(α) = c_*(α)` and `inf_{d ≥ 1} c_d(α) = c_*(α)`. -/
theorem cor_highd_limits_linear {α : ℝ} (hα : 1 < α) :
    Tendsto (fun d : ℕ => optLinearConst (d + 1) α) atTop (𝓝 (cStar α)) ∧
    sInf { y : ℝ | ∃ d : ℕ, 1 ≤ d ∧ y = optLinearConst d α } = cStar α := by
  have hα0 : 0 < α := by linarith
  have hlow : ∀ d : ℕ, 1 ≤ d → cStar α ≤ optLinearConst d α := fun d hd => by
    have h := (prop_tensorization hd le_rfl hα).1.1
    simpa using h
  have hub_ball : ∀ d : ℕ,
      optLinearConst (d + 2) α ≤
        repiRatio α 1 (ballDensity (d + 2) 1 zero_lt_one) (ballDensity (d + 2) 1 zero_lt_one) := fun d => by
    refine csInf_le ⟨1 / 2, fun y hy => by
      rcases hy with ⟨f, g, hf, hg, rfl⟩
      exact repiRatio_one_ge_half (by omega) hα hf hg⟩ ?_
    exact ⟨ballDensity (d + 2) 1 zero_lt_one, ballDensity (d + 2) 1 zero_lt_one,
      hasFiniteRenyiEntropy_ballDensity _ zero_lt_one hα0,
      hasFiniteRenyiEntropy_ballDensity _ zero_lt_one hα0, rfl⟩
  have hball_lim : Tendsto (fun d : ℕ =>
      repiRatio α 1 (ballDensity (d + 2) 1 zero_lt_one) (ballDensity (d + 2) 1 zero_lt_one))
      atTop (𝓝 (cStar α)) := by
    have h := thm_sharp_highd_unequal_balls hα zero_lt_one le_rfl
    rwa [one_pow, (cRS_strictAnti_and_limits hα).2.1] at h
  have hlim2 : Tendsto (fun d : ℕ => optLinearConst (d + 2) α) atTop (𝓝 (cStar α)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hball_lim
      (fun d => hlow (d + 2) (by omega)) hub_ball
  have hlim : Tendsto (fun d : ℕ => optLinearConst (d + 1) α) atTop (𝓝 (cStar α)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hlim2
  have hinf : sInf { y : ℝ | ∃ d : ℕ, 1 ≤ d ∧ y = optLinearConst d α } = cStar α := by
    refine le_antisymm ?_ (le_csInf ⟨optLinearConst 1 α, 1, le_rfl, rfl⟩ ?_)
    · refine ge_of_tendsto hlim (Eventually.of_forall fun d => ?_)
      exact csInf_le ⟨cStar α, fun y hy => by rcases hy with ⟨m, hm, rfl⟩; exact hlow m hm⟩
        ⟨d + 1, by omega, rfl⟩
    · rintro y ⟨m, hm, rfl⟩; exact hlow m hm
  exact ⟨hlim, hinf⟩

/-- **Corollary 1 (Part 2 — Limit and supremum of `β_d(α)`):**
For every `α > 1`, `lim_{d → ∞} β_d(α) = β_L(α)` and `sup_{d ≥ 1} β_d(α) = β_L(α)`. -/
theorem cor_highd_limits_power {α : ℝ} (hα : 1 < α) :
    Tendsto (fun d : ℕ => optPowerExp (d + 1) α) atTop (𝓝 (betaL α)) ∧
    sSup { y : ℝ | ∃ d : ℕ, 1 ≤ d ∧ y = optPowerExp d α } = betaL α := by
  have hα0 : 0 < α := by linarith
  have hβL_gt1 : 1 < betaL α := betaL_gt_one hα
  have h2c_gt1 : 1 < 2 * cStar α := by
    have h := cStar_gt_half hα; linarith
  have hub : ∀ d : ℕ, 1 ≤ d → optPowerExp d α ≤ betaL α := fun d hd => by
    have h := (prop_tensorization hd le_rfl hα).2.2.2
    simpa using h
  -- For any `d ≥ 1` and any valid `β` in dimension `d`, testing on `X, Y ~ Unif(B_2^d)` gives
  -- `ln 2 / ln(2 R_1(X, Y)) ≤ β`, hence `ln 2 / ln(2 R_1(X, Y)) ≤ optPowerExp d α`!
  have hlb_ball : ∀ d : ℕ,
      Real.log 2 / Real.log (2 * repiRatio α 1 (ballDensity (d + 2) 1 zero_lt_one)
        (ballDensity (d + 2) 1 zero_lt_one)) ≤ optPowerExp (d + 2) α := fun d => by
    let f := ballDensity (d + 2) 1 zero_lt_one
    have hf := hasFiniteRenyiEntropy_ballDensity (d + 2) zero_lt_one hα0
    set R1 := repiRatio α 1 f f
    have hR1_gt_half : 1 / 2 < R1 := by
      have h1 := (prop_young_holder_ram_sason (by omega : 1 ≤ d + 2) hα hf hf)
      have h2 := cStar_gt_half hα
      linarith [h1.1, h1.2]
    have h2R1_gt1 : 1 < 2 * R1 := by linarith
    have hlog_pos : 0 < Real.log (2 * R1) := Real.log_pos h2R1_gt1
    refine le_csInf ⟨betaL α, by linarith, fun u v hu hv =>
        prop_young_holder_li_power (by omega) hα hu hv⟩ ?_
    rintro β ⟨hβ, hvalid⟩
    have h1 := hvalid f f hf hf
    -- `repiRatio α β f f = N_α(f * f) / (2^{1/β} N_α(f)) = (2 R1) / 2^{1/β} ≥ 1`!
    have hNpos : 0 < renyiPower α f := renyiPower_pos α f
    have h2R1_eq : 2 * R1 = renyiPower α (convDensityD f f) / renyiPower α f := by
      dsimp only [R1]; unfold repiRatio
      rw [powerMean_one hNpos.le hNpos.le, show renyiPower α f + renyiPower α f = 2 * renyiPower α f by ring]
      field_simp [hNpos.ne']
    have hpm : powerMean β (renyiPower α f) (renyiPower α f) = (2 : ℝ) ^ (1 / β) * renyiPower α f := by
      unfold powerMean
      rw [show (renyiPower α f) ^ β + (renyiPower α f) ^ β = 2 * (renyiPower α f) ^ β by ring,
        Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos hNpos β).le,
        ← Real.rpow_mul hNpos.le, mul_one_div_cancel hβ.ne', Real.rpow_one]
    unfold repiRatio at h1
    rw [hpm, one_le_div (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hNpos)] at h1
    have h2pow_le : (2 : ℝ) ^ (1 / β) ≤ 2 * R1 := by
      rw [h2R1_eq, le_div_iff₀ hNpos]; exact h1
    have hlog_le := (Real.log_le_log_iff (Real.rpow_pos_of_pos (by norm_num) _) (by linarith)).mpr h2pow_le
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_le
    rw [div_le_iff₀ hlog_pos]
    have hmul := mul_le_mul_of_nonneg_left hlog_le hβ.le
    have hcancel : β * (1 / β * Real.log 2) = Real.log 2 := by field_simp [hβ.ne']
    linarith [hcancel]
  have hball_lim : Tendsto (fun d : ℕ =>
      repiRatio α 1 (ballDensity (d + 2) 1 zero_lt_one) (ballDensity (d + 2) 1 zero_lt_one))
      atTop (𝓝 (cStar α)) := by
    have h := thm_sharp_highd_unequal_balls hα zero_lt_one le_rfl
    rwa [one_pow, (cRS_strictAnti_and_limits hα).2.1] at h
  have hlb_lim : Tendsto (fun d : ℕ =>
      Real.log 2 / Real.log (2 * repiRatio α 1 (ballDensity (d + 2) 1 zero_lt_one)
        (ballDensity (d + 2) 1 zero_lt_one))) atTop (𝓝 (betaL α)) := by
    unfold betaL
    have h2lim : Tendsto (fun d : ℕ => 2 * repiRatio α 1 (ballDensity (d + 2) 1 zero_lt_one)
        (ballDensity (d + 2) 1 zero_lt_one)) atTop (𝓝 (2 * cStar α)) :=
      tendsto_const_nhds.mul hball_lim
    have hlog_lim : Tendsto (fun d : ℕ => Real.log (2 * repiRatio α 1 (ballDensity (d + 2) 1 zero_lt_one)
        (ballDensity (d + 2) 1 zero_lt_one))) atTop (𝓝 (Real.log (2 * cStar α))) :=
      (Real.continuousAt_log (by linarith)).tendsto.comp h2lim
    exact tendsto_const_nhds.div hlog_lim (Real.log_pos h2c_gt1).ne'
  have hlim2 : Tendsto (fun d : ℕ => optPowerExp (d + 2) α) atTop (𝓝 (betaL α)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlb_lim tendsto_const_nhds
      hlb_ball (fun d => hub (d + 2) (by omega))
  have hlim : Tendsto (fun d : ℕ => optPowerExp (d + 1) α) atTop (𝓝 (betaL α)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hlim2
  have hsup : sSup { y : ℝ | ∃ d : ℕ, 1 ≤ d ∧ y = optPowerExp d α } = betaL α := by
    refine le_antisymm (csSup_le ⟨optPowerExp 1 α, 1, le_rfl, rfl⟩ ?_) ?_
    · rintro y ⟨m, hm, rfl⟩; exact hub m hm
    · refine le_of_tendsto hlim (Eventually.of_forall fun d => ?_)
      exact le_csSup ⟨betaL α, fun y hy => by rcases hy with ⟨m, hm, rfl⟩; exact hub m hm⟩
        ⟨d + 1, by omega, rfl⟩
  exact ⟨hlim, hsup⟩

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp
