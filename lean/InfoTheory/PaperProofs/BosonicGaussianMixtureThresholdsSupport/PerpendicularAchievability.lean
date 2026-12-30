import InfoTheory.PaperProofs.BosonicGaussianMixtureThresholdsSupport.IntertwiningConverse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Theorem 2: unified matching perpendicular-squeezing achievability across
all three canonical phase-insensitive bosonic Gaussian channels via exact
difference-of-squares Schur-complement factorizations as v ↓ 0, plus the
large-d coherent-information positivity step. -/

namespace InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds

open Filter Matrix
open scoped Topology

noncomputable section

/-- Binary entropy in bits: h₂(u) = -(u ln u + (1 - u) ln(1 - u)) / ln 2. -/
def binaryEntropy (u : ℝ) : ℝ :=
  -(u * Real.log u + (1 - u) * Real.log (1 - u)) / Real.log 2

/-- Output symplectic eigenvalue w(v) = √((α v + β)(α/v + β)). -/
def sympEig (α β v : ℝ) : ℝ :=
  Real.sqrt ((α * v + β) * (α / v + β))

/-- Bob's q-entry β(v) = (1 + ell)(b + b') - ell(1/b + 1/b') at s = 1/2 (eq. 19). -/
def bobBeta (α β v : ℝ) : ℝ :=
  let b := α * v + β
  let b' := α / v + β
  let l := ell (sympEig α β v) (1 / 2)
  (1 + l) * (b + b') - l * (1 / b + 1 / b')

/-- Auxiliary: sympEig α β v > 1 whenever α > 0, β > 0, α + β > 1, v > 0. -/
theorem one_lt_sympEig {α β v : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsum : 1 < α + β) (hv : 0 < v) :
    1 < sympEig α β v := by
  unfold sympEig
  have hprod : (α * v + β) * (α / v + β) = α ^ 2 + β ^ 2 + α * β * (v + 1 / v) := by
    field_simp [hv.ne']; ring
  have hamgm : 2 ≤ v + 1 / v := by
    have hsq : 0 ≤ (v - 1) ^ 2 / v := div_nonneg (sq_nonneg _) hv.le
    have heq : v + 1 / v - 2 = (v - 1) ^ 2 / v := by field_simp [hv.ne']; ring
    linarith
  have hαβ : 0 < α * β := mul_pos hα hβ
  have hge : (α + β) ^ 2 ≤ (α * v + β) * (α / v + β) := by
    rw [hprod]; have := mul_le_mul_of_nonneg_left hamgm hαβ.le; linarith
  exact lt_of_lt_of_le hsum (by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ α + β)]
    exact Real.sqrt_le_sqrt hge)

/-- Exact v ↓ 0 expansion of ell(w(v), 1/2): (ell(w(v), 1/2) - 1) / v → 1 / (2 α β). -/
theorem ell_half_expansion {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsum : 1 < α + β) :
    Tendsto (fun v => (ell (sympEig α β v) (1 / 2) - 1) / v) (𝓝[>] 0) (𝓝 (1 / (2 * α * β))) := by
  let g1 : ℝ → ℝ := fun v => Real.sqrt ((α * v + β) * (α + β * v) - v)
  let g2 : ℝ → ℝ := fun v => Real.sqrt ((α * v + β) * (α + β * v))
  have hlim1 : Tendsto g1 (𝓝[>] 0) (𝓝 (Real.sqrt (α * β))) := by
    have hc : ContinuousAt g1 0 := by
      dsimp [g1]
      exact Real.continuous_sqrt.continuousAt.comp
        ((((continuousAt_const.mul continuousAt_id).add continuousAt_const).mul
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).sub continuousAt_id)
    have h0 : g1 0 = Real.sqrt (α * β) := by dsimp [g1]; ring_nf
    simpa [h0] using hc.continuousWithinAt.tendsto
  have hlim2 : Tendsto g2 (𝓝[>] 0) (𝓝 (Real.sqrt (α * β))) := by
    have hc : ContinuousAt g2 0 := by
      dsimp [g2]
      exact Real.continuous_sqrt.continuousAt.comp
        (((continuousAt_const.mul continuousAt_id).add continuousAt_const).mul
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id)))
    have h0 : g2 0 = Real.sqrt (α * β) := by dsimp [g2]; ring_nf
    simpa [h0] using hc.continuousWithinAt.tendsto
  have hden_lim : Tendsto (fun v => g1 v * (g2 v + g1 v)) (𝓝[>] 0)
      (𝓝 (Real.sqrt (α * β) * (Real.sqrt (α * β) + Real.sqrt (α * β)))) :=
    hlim1.mul (hlim2.add hlim1)
  have hsq : Real.sqrt (α * β) * (Real.sqrt (α * β) + Real.sqrt (α * β)) = 2 * α * β := by
    have h := Real.mul_self_sqrt (mul_pos hα hβ).le
    nlinarith only [h]
  rw [hsq] at hden_lim
  have hinv_lim : Tendsto (fun v => 1 / (g1 v * (g2 v + g1 v))) (𝓝[>] 0) (𝓝 (1 / (2 * α * β))) :=
    tendsto_const_nhds.div hden_lim (by positivity)
  refine hinv_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv0 : 0 < v := hv
  have hw1 : 1 < sympEig α β v := one_lt_sympEig hα hβ hsum hv0
  rw [ell_half hw1]
  have hprod_eq : v * ((α * v + β) * (α / v + β)) = (α * v + β) * (α + β * v) := by
    field_simp [hv0.ne']
  have hprod_sub : v * ((α * v + β) * (α / v + β) - 1) = (α * v + β) * (α + β * v) - v := by
    field_simp [hv0.ne']
  have hw2 : sympEig α β v ^ 2 = (α * v + β) * (α / v + β) :=
    Real.sq_sqrt (by positivity)
  have hvg2 : g2 v = Real.sqrt v * sympEig α β v := by
    dsimp [g2, sympEig]
    rw [← hprod_eq, Real.sqrt_mul hv0.le]
  have hvg1 : g1 v = Real.sqrt v * Real.sqrt (sympEig α β v ^ 2 - 1) := by
    dsimp [g1]
    rw [hw2, ← hprod_sub, Real.sqrt_mul hv0.le]
  have hr1 : 0 < Real.sqrt (sympEig α β v ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hr2 : 0 < sympEig α β v + Real.sqrt (sympEig α β v ^ 2 - 1) := by linarith
  have hsv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv0.le
  have hsqw : Real.sqrt (sympEig α β v ^ 2 - 1) ^ 2 = sympEig α β v ^ 2 - 1 :=
    Real.sq_sqrt (by nlinarith)
  rw [hvg1, hvg2]
  have hden_eq : Real.sqrt v * Real.sqrt (sympEig α β v ^ 2 - 1) *
      (Real.sqrt v * sympEig α β v + Real.sqrt v * Real.sqrt (sympEig α β v ^ 2 - 1)) =
      v * Real.sqrt (sympEig α β v ^ 2 - 1) *
        (sympEig α β v + Real.sqrt (sympEig α β v ^ 2 - 1)) := by
    calc _ = Real.sqrt v ^ 2 * Real.sqrt (sympEig α β v ^ 2 - 1) *
              (sympEig α β v + Real.sqrt (sympEig α β v ^ 2 - 1)) := by ring
      _ = _ := by rw [hsv]
  rw [hden_eq]
  field_simp [hv0.ne', hr1.ne', hr2.ne']
  nlinarith only [hsqw]

/-- Exact v ↓ 0 expansion of ell(w(v), 1/2): ell(w(v), 1/2) → 1. -/
theorem ell_half_tendsto_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsum : 1 < α + β) :
    Tendsto (fun v => ell (sympEig α β v) (1 / 2)) (𝓝[>] 0) (𝓝 1) := by
  have hid : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) :=
    (continuousWithinAt_id (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
  have h := (ell_half_expansion hα hβ hsum).mul hid
  simp only [mul_zero] at h
  have h1 := h.add (tendsto_const_nhds (x := (1 : ℝ)))
  simp only [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv0 : (v : ℝ) ≠ 0 := (Set.mem_Ioi.mp hv).ne'
  field_simp [hv0]
  ring

/-- Bob's q-entry expansion (eq. 19): β(v) - 2α/v → 4β - 1/(2β) as v ↓ 0. -/
theorem bobBeta_limit {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsum : 1 < α + β) :
    Tendsto (fun v => bobBeta α β v - 2 * α / v) (𝓝[>] 0) (𝓝 (4 * β - 1 / (2 * β))) := by
  have hl1 := ell_half_tendsto_one hα hβ hsum
  have hl_exp := ell_half_expansion hα hβ hsum
  -- Rewrite bobBeta α β v - 2α/v cleanly:
  -- (1 + l)(α v + β + α/v + β) - l(1/(α v + β) + 1/(α/v + β)) - 2α/v
  -- = α * ((l - 1)/v) + (1 + l)*(α v + 2 β) - l/(α v + β) - l * v / (α + β v)
  have hterm1 : Tendsto (fun v => α * ((ell (sympEig α β v) (1 / 2) - 1) / v))
      (𝓝[>] 0) (𝓝 (α * (1 / (2 * α * β)))) := tendsto_const_nhds.mul hl_exp
  have hterm2 : Tendsto (fun v => (1 + ell (sympEig α β v) (1 / 2)) * (α * v + 2 * β))
      (𝓝[>] 0) (𝓝 ((1 + 1) * (α * 0 + 2 * β))) :=
    (tendsto_const_nhds.add hl1).mul
      ((tendsto_const_nhds.mul (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto).add
        tendsto_const_nhds)
  have hterm3 : Tendsto (fun v => ell (sympEig α β v) (1 / 2) / (α * v + β))
      (𝓝[>] 0) (𝓝 (1 / (α * 0 + β))) :=
    hl1.div ((tendsto_const_nhds.mul (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto).add
      tendsto_const_nhds) (by linarith)
  have hterm4 : Tendsto (fun v => ell (sympEig α β v) (1 / 2) * v / (α + β * v))
      (𝓝[>] 0) (𝓝 (1 * 0 / (α + β * 0))) :=
    (hl1.mul (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto).div
      (tendsto_const_nhds.add
        (tendsto_const_nhds.mul (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto))
      (by linarith)
  have hcomb := ((hterm1.add hterm2).sub hterm3).sub hterm4
  have hval : α * (1 / (2 * α * β)) + (1 + 1) * (α * 0 + 2 * β) - 1 / (α * 0 + β) -
      1 * 0 / (α + β * 0) = 4 * β - 1 / (2 * β) := by
    field_simp [hα.ne', hβ.ne']; ring
  rw [hval] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv0 : 0 < v := hv
  unfold bobBeta
  dsimp only
  have hden : α + β * v ≠ 0 := by positivity
  have hden2 : α / v + β ≠ 0 := by positivity
  have hrew : 1 / (α / v + β) = v / (α + β * v) := by field_simp [hv0.ne', hden, hden2]
  rw [hrew]
  field_simp [hv0.ne', hden, (show α * v + β ≠ 0 by positivity)]
  ring

/-! ### Channel 1: Thermal amplifier perpendicular-squeezing achievability (eq. 20) -/

/-- Eve's 2×2 q-block M_E(v) for perpendicular squeezing on the thermal amplifier. -/
def ampME (G ν v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let l := ell (sympEig G ((G - 1) * ν) v) (1 / 2)
  (1 + l) • (ampX G ν v + ampX G ν (1 / v)) - l • ((ampP G ν v)⁻¹ + (ampP G ν (1 / v))⁻¹)

/-- Eve's Schur complement S_E(v) = M_{E,11} - M_{E,12}² / M_{E,22} for the amplifier. -/
def ampSE (G ν v : ℝ) : ℝ :=
  ampME G ν v 0 0 - (ampME G ν v 0 1) ^ 2 / ampME G ν v 1 1

/-- Exact v ↓ 0 Schur-complement limit for the thermal amplifier (eq. 20). -/
theorem schur_amp_limit {G ν : ℝ} (hG : 1 < G) (hν : 1 < ν) :
    Tendsto (fun v => ampSE G ν v - ((G - 1) / G) * bobBeta G ((G - 1) * ν) v) (𝓝[>] 0)
      (𝓝 (((4 * (G - 1) * ν ^ 2 + (4 * G - 1) * ν + 1) *
            (4 * ν * (G - (G - 1) * ν) - (ν + 1))) / (G * ν * (3 * ν ^ 2 - 1)))) := by
  set k := G - 1
  have hk : 0 < k := sub_pos.mpr hG
  have hG0 : 0 < G := by linarith
  have hν0 : 0 < ν := by linarith
  have hsum : 1 < G + k * ν := by nlinarith
  have hl1 := ell_half_tendsto_one hG0 (mul_pos hk hν0) hsum
  have hl_exp := ell_half_expansion hG0 (mul_pos hk hν0) hsum
  have hbob := bobBeta_limit hG0 (mul_pos hk hν0) hsum
  have hGsq : Real.sqrt G ^ 2 = G := Real.sq_sqrt hG0.le
  have hνsq : Real.sqrt (ν ^ 2 - 1) ^ 2 = ν ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hdet_eq : ∀ v > 0, (ampP G ν v).det = k * ν / v + G := fun v _ => by
    rw [Matrix.det_fin_two]
    simp only [ampP, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
    set sG := Real.sqrt G
    set sν := Real.sqrt (ν ^ 2 - 1)
    calc ((G - 1) / v + G * ν) * ν - -(sG * sν) * -(sG * sν)
        = ((G - 1) / v + G * ν) * ν - sG ^ 2 * sν ^ 2 := by ring
      _ = ((G - 1) / v + G * ν) * ν - G * (ν ^ 2 - 1) := by rw [hGsq, hνsq]
      _ = k * ν / v + G := by dsimp [k]; ring
  -- Limits of the three entries M11 - 2k/v, M12, M22 as v ↓ 0:
  have hM11 : Tendsto (fun v => ampME G ν v 0 0 - 2 * k / v) (𝓝[>] 0)
      (𝓝 (4 * G * ν - ν / G + 1 / (2 * G * ν))) := by
    have ht1 : Tendsto (fun v => k * ((ell (sympEig G (k * ν) v) (1 / 2) - 1) / v))
        (𝓝[>] 0) (𝓝 (k * (1 / (2 * G * (k * ν))))) := tendsto_const_nhds.mul hl_exp
    have ht2 : Tendsto (fun v => (1 + ell (sympEig G (k * ν) v) (1 / 2)) * (k * v + 2 * G * ν))
        (𝓝[>] 0) (𝓝 ((1 + 1) * (k * 0 + 2 * G * ν))) :=
      (tendsto_const_nhds.add hl1).mul
        ((tendsto_const_nhds.mul (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto).add
          tendsto_const_nhds)
    have ht3 : Tendsto (fun v => ell (sympEig G (k * ν) v) (1 / 2) * (ν * v / (k * ν + G * v)))
        (𝓝[>] 0) (𝓝 (1 * (ν * 0 / (k * ν + G * 0)))) :=
      hl1.mul ((tendsto_const_nhds.mul (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto).div
        (tendsto_const_nhds.add (tendsto_const_nhds.mul
          (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto)) (by positivity))
    have ht4 : Tendsto (fun v => ell (sympEig G (k * ν) v) (1 / 2) * (ν / (k * ν * v + G)))
        (𝓝[>] 0) (𝓝 (1 * (ν / (k * ν * 0 + G)))) :=
      hl1.mul (tendsto_const_nhds.div
        ((tendsto_const_nhds.mul (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto).add
          tendsto_const_nhds) (by positivity))
    have hcomb := ((ht1.add ht2).sub ht3).sub ht4
    have hval : k * (1 / (2 * G * (k * ν))) + (1 + 1) * (k * 0 + 2 * G * ν) -
        1 * (ν * 0 / (k * ν + G * 0)) - 1 * (ν / (k * ν * 0 + G)) =
        4 * G * ν - ν / G + 1 / (2 * G * ν) := by
      field_simp [hk.ne', hG0.ne', hν0.ne']; ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv0 : 0 < v := hv
    unfold ampME
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    rw [hdet_eq v hv0, hdet_eq (1 / v) (div_pos one_pos hv0)]
    simp only [ampX, ampP, Matrix.of_apply, Matrix.cons_val_zero]
    dsimp [k]
    field_simp [hv0.ne', (show (G - 1) * ν + G * v ≠ 0 by positivity),
      (show (G - 1) * ν / v + G ≠ 0 by positivity),
      (show (G - 1) * ν / (1 / v) + G ≠ 0 by positivity),
      (show (G - 1) * ν * v + G ≠ 0 by positivity)]
    ring
  have hM12 : Tendsto (fun v => ampME G ν v 0 1) (𝓝[>] 0)
      (𝓝 ((4 * G - 1) * Real.sqrt (ν ^ 2 - 1) / Real.sqrt G)) := by
    let z := Real.sqrt (ν ^ 2 - 1)
    have ht1 : Tendsto (fun v => (1 + ell (sympEig G (k * ν) v) (1 / 2)) * (2 * Real.sqrt G * z))
        (𝓝[>] 0) (𝓝 ((1 + 1) * (2 * Real.sqrt G * z))) :=
      (tendsto_const_nhds.add hl1).mul tendsto_const_nhds
    have ht2 : Tendsto (fun v => ell (sympEig G (k * ν) v) (1 / 2) *
        (Real.sqrt G * z * v / (k * ν + G * v))) (𝓝[>] 0)
        (𝓝 (1 * (Real.sqrt G * z * 0 / (k * ν + G * 0)))) :=
      hl1.mul ((tendsto_const_nhds.mul (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto).div
        (tendsto_const_nhds.add (tendsto_const_nhds.mul
          (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto)) (by positivity))
    have ht3 : Tendsto (fun v => ell (sympEig G (k * ν) v) (1 / 2) *
        (Real.sqrt G * z / (k * ν * v + G))) (𝓝[>] 0)
        (𝓝 (1 * (Real.sqrt G * z / (k * ν * 0 + G)))) :=
      hl1.mul (tendsto_const_nhds.div
        ((tendsto_const_nhds.mul (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto).add
          tendsto_const_nhds) (by positivity))
    have hcomb := (ht1.sub ht2).sub ht3
    have hval : (1 + 1) * (2 * Real.sqrt G * z) -
        1 * (Real.sqrt G * z * 0 / (k * ν + G * 0)) -
        1 * (Real.sqrt G * z / (k * ν * 0 + G)) =
        (4 * G - 1) * z / Real.sqrt G := by
      have hGne : Real.sqrt G ≠ 0 := (Real.sqrt_pos.mpr hG0).ne'
      field_simp [hG0.ne', hGne]
      ring_nf; rw [hGsq]; ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv0 : 0 < v := hv
    unfold ampME
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    rw [hdet_eq v hv0, hdet_eq (1 / v) (div_pos one_pos hv0)]
    simp only [ampX, ampP, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.head_fin_const, neg_neg]
    have h1 : (k * ν / v + G)⁻¹ * (Real.sqrt G * z) = Real.sqrt G * z * v / (k * ν + G * v) := by
      field_simp [hv0.ne', (show k * ν + G * v ≠ 0 by positivity)]
    have h2 : (k * ν / (1 / v) + G)⁻¹ * (Real.sqrt G * z) = Real.sqrt G * z / (k * ν * v + G) := by
      field_simp [hv0.ne', (show k * ν * v + G ≠ 0 by positivity)]
    dsimp [z] at h1 h2 ⊢
    rw [h1, h2]
    ring
  have hM22 : Tendsto (fun v => ampME G ν v 1 1) (𝓝[>] 0) (𝓝 (3 * ν - 1 / ν)) := by
    have ht1 : Tendsto (fun v => (1 + ell (sympEig G (k * ν) v) (1 / 2)) * (2 * ν))
        (𝓝[>] 0) (𝓝 ((1 + 1) * (2 * ν))) :=
      (tendsto_const_nhds.add hl1).mul tendsto_const_nhds
    have ht2 : Tendsto (fun v => ell (sympEig G (k * ν) v) (1 / 2) *
        ((k + G * ν * v) / (k * ν + G * v))) (𝓝[>] 0)
        (𝓝 (1 * ((k + G * ν * 0) / (k * ν + G * 0)))) :=
      hl1.mul ((tendsto_const_nhds.add (tendsto_const_nhds.mul
        (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto)).div
        (tendsto_const_nhds.add (tendsto_const_nhds.mul
          (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto)) (by positivity))
    have ht3 : Tendsto (fun v => ell (sympEig G (k * ν) v) (1 / 2) *
        ((k * v + G * ν) / (k * ν * v + G))) (𝓝[>] 0)
        (𝓝 (1 * ((k * 0 + G * ν) / (k * ν * 0 + G)))) :=
      hl1.mul (((tendsto_const_nhds.mul
        (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto).add tendsto_const_nhds).div
        ((tendsto_const_nhds.mul (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto).add
          tendsto_const_nhds) (by positivity))
    have hcomb := (ht1.sub ht2).sub ht3
    have hval : (1 + 1) * (2 * ν) - 1 * ((k + G * ν * 0) / (k * ν + G * 0)) -
        1 * ((k * 0 + G * ν) / (k * ν * 0 + G)) = 3 * ν - 1 / ν := by
      field_simp [hk.ne', hG0.ne', hν0.ne']; ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv0 : 0 < v := hv
    unfold ampME
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    rw [hdet_eq v hv0, hdet_eq (1 / v) (div_pos one_pos hv0)]
    simp only [ampX, ampP, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.head_fin_const]
    have h1 : (k * ν / v + G)⁻¹ * ((G - 1) / v + G * ν) = (k + G * ν * v) / (k * ν + G * v) := by
      dsimp [k]; field_simp [hv0.ne', (show k * ν + G * v ≠ 0 by positivity)]
    have h2 : (k * ν / (1 / v) + G)⁻¹ * ((G - 1) / (1 / v) + G * ν) =
        (k * v + G * ν) / (k * ν * v + G) := by
      dsimp [k]; field_simp [hv0.ne', (show k * ν * v + G ≠ 0 by positivity)]
    rw [h1, h2]
    ring
  -- Combine: S_E(v) - (k/G) β(v) = (M11 - 2k/v) - M12²/M22 - (k/G)(β(v) - 2G/v)
  have hM22_ne : 3 * ν - 1 / ν ≠ 0 := by
    have : 0 < 3 * ν - 1 / ν := by
      rw [sub_pos, div_lt_iff₀ hν0]; nlinarith
    exact this.ne'
  have hlim := (hM11.sub ((hM12.pow 2).div hM22 hM22_ne)).sub
    ((tendsto_const_nhds (x := k / G)).mul hbob)
  have hval : (4 * G * ν - ν / G + 1 / (2 * G * ν)) -
      ((4 * G - 1) * Real.sqrt (ν ^ 2 - 1) / Real.sqrt G) ^ 2 / (3 * ν - 1 / ν) -
      k / G * (4 * (k * ν) - 1 / (2 * (k * ν))) =
      (4 * k * ν ^ 2 + (4 * G - 1) * ν + 1) * (4 * ν * (G - k * ν) - (ν + 1)) /
        (G * ν * (3 * ν ^ 2 - 1)) := by
    set D := 3 * ν ^ 2 - 1
    have hD : D ≠ 0 := by dsimp [D]; nlinarith
    have hmid : ((4 * G - 1) * Real.sqrt (ν ^ 2 - 1) / Real.sqrt G) ^ 2 / (3 * ν - 1 / ν) =
        (4 * G - 1) ^ 2 * ν * (ν ^ 2 - 1) / (G * D) := by
      rw [div_pow, mul_pow, hGsq, hνsq, div_eq_div_iff hM22_ne (mul_ne_zero hG0.ne' hD)]
      field_simp [hG0.ne', hν0.ne']
      dsimp [D]; ring
    change _ = _ / (G * ν * D)
    rw [hmid]
    dsimp [k]
    field_simp [hG0.ne', (sub_pos.mpr hG).ne', hν0.ne', hD]
    dsimp [D]; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv0 : (v : ℝ) ≠ 0 := (Set.mem_Ioi.mp hv).ne'
  unfold ampSE
  dsimp [k]
  field_simp [hv0, hG0.ne']
  ring

/-- Theorem 2(ii): strictly below x_*^{amp}(G), perpendicular squeezing satisfies
D_B(1/2) > D_E(1/2) for all sufficiently small v > 0. -/
theorem theorem2_amplifier_exponent_gap {G ν : ℝ} (hG : 1 < G) (hν : 1 < ν)
    (hx : (G - 1) * (ν - 1) / 2 < amplifierThreshold (G - 1)) :
    ∃ v₀ > 0, ∀ v, 0 < v → v < v₀ →
      ((G - 1) / G) * bobBeta G ((G - 1) * ν) v < ampSE G ν v := by
  have hk : 0 < G - 1 := sub_pos.mpr hG
  have hiff := amplifierThreshold_iff hk (show 0 ≤ (G - 1) * (ν - 1) / 2 by positivity)
  have harg : 1 + 2 * ((G - 1) * (ν - 1) / 2) / (G - 1) = ν := by field_simp [hk.ne']; ring
  rw [harg] at hiff
  have hstrict : ν + 1 < 4 * ν * (G - (G - 1) * ν) := by
    by_contra hle; push_neg at hle
    have hle' : 4 * ν * (G - 1 + 1 - (G - 1) * ν) ≤ ν + 1 := by linarith
    have := hiff.mpr hle'
    linarith
  have hlim_pos : 0 < (4 * (G - 1) * ν ^ 2 + (4 * G - 1) * ν + 1) *
      (4 * ν * (G - (G - 1) * ν) - (ν + 1)) / (G * ν * (3 * ν ^ 2 - 1)) := by
    have h1 : 0 < 4 * (G - 1) * ν ^ 2 + (4 * G - 1) * ν + 1 := by nlinarith
    have h2 : 0 < 4 * ν * (G - (G - 1) * ν) - (ν + 1) := by linarith
    have h3 : 0 < G * ν * (3 * ν ^ 2 - 1) := by nlinarith
    exact div_pos (mul_pos h1 h2) h3
  have hev := Metric.mem_nhdsWithin_iff.mp ((schur_amp_limit hG hν).eventually (eventually_gt_nhds hlim_pos))
  rcases hev with ⟨v₀, hv₀, h⟩
  refine ⟨v₀, hv₀, fun v hv0 hvv₀ => ?_⟩
  have hmem : v ∈ Metric.ball (0 : ℝ) v₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hv0]; exact hvv₀
  have hpos : 0 < ampSE G ν v - (G - 1) / G * bobBeta G ((G - 1) * ν) v := h ⟨hmem, hv0⟩
  linarith

/-! ### Channel 2: Additive Gaussian noise perpendicular-squeezing achievability (eq. 21) -/

/-- Eve's rotated 2×2 q-block U M_E(v) Uᵀ for perpendicular squeezing on N_σ. -/
def addRotME (σ v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let l := ell (sympEig 1 (2 * σ ^ 2) v) (1 / 2)
  let RX1 := !![2 * σ ^ 2 * v + σ ^ 4 + 1, σ ^ 2; σ ^ 2, 1]
  let RX2 := !![2 * σ ^ 2 / v + σ ^ 4 + 1, σ ^ 2; σ ^ 2, 1]
  let RP1 := !![(1 : ℝ), σ ^ 2; σ ^ 2, 2 * σ ^ 2 / v + σ ^ 4 + 1]
  let RP2 := !![(1 : ℝ), σ ^ 2; σ ^ 2, 2 * σ ^ 2 * v + σ ^ 4 + 1]
  (1 + l) • (RX1 + RX2) - l • (RP1⁻¹ + RP2⁻¹)

/-- Normalized Schur complement S_E(v) for N_σ (eq. 21). -/
def addSE (σ v : ℝ) : ℝ :=
  (addRotME σ v 0 0 - (addRotME σ v 0 1) ^ 2 / addRotME σ v 1 1) / (2 * σ ^ 2)

/-- Exact v ↓ 0 Schur-complement limit for additive Gaussian noise (eq. 21). -/
theorem schur_add_limit {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun v => addSE σ v - bobBeta 1 (2 * σ ^ 2) v) (𝓝[>] 0)
      (𝓝 (((3 + 8 * σ ^ 2) * (3 - 8 * σ ^ 2)) / (6 * σ ^ 2))) := by
  have hsum : 1 < 1 + 2 * σ ^ 2 := by nlinarith
  have hl1 := ell_half_tendsto_one one_pos (by positivity : 0 < 2 * σ ^ 2) hsum
  have hl_exp := ell_half_expansion one_pos (by positivity : 0 < 2 * σ ^ 2) hsum
  have hbob := bobBeta_limit one_pos (by positivity : 0 < 2 * σ ^ 2) hsum
  have hid : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) :=
    (continuousWithinAt_id (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
  have hdetRP : ∀ y : ℝ, (!![(1 : ℝ), σ ^ 2; σ ^ 2, 2 * σ ^ 2 * y + σ ^ 4 + 1]).det =
      2 * σ ^ 2 * y + 1 := fun y => by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
    ring
  have hM11 : Tendsto (fun v => addRotME σ v 0 0 - 4 * σ ^ 2 / v) (𝓝[>] 0)
      (𝓝 (3 * σ ^ 4 + 5 / 2)) := by
    have ht1 := (tendsto_const_nhds (x := 2 * σ ^ 2)).mul hl_exp
    have ht2 := ((tendsto_const_nhds (x := (1 : ℝ))).add hl1).mul
      (((tendsto_const_nhds (x := 2 * σ ^ 2)).mul hid).add (tendsto_const_nhds (x := 2 * σ ^ 4 + 2)))
    have ht3 := hl1.mul (((tendsto_const_nhds (x := 2 * σ ^ 2)).add
      ((tendsto_const_nhds (x := σ ^ 4 + 1)).mul hid)).div
      ((tendsto_const_nhds (x := 2 * σ ^ 2)).add hid) (by positivity))
    have ht4 := hl1.mul ((((tendsto_const_nhds (x := 2 * σ ^ 2)).mul hid).add
      (tendsto_const_nhds (x := σ ^ 4 + 1))).div
      (((tendsto_const_nhds (x := 2 * σ ^ 2)).mul hid).add (tendsto_const_nhds (x := (1 : ℝ))))
      (by norm_num))
    have hcomb := ((ht1.add ht2).sub ht3).sub ht4
    have hval : 2 * σ ^ 2 * (1 / (2 * 1 * (2 * σ ^ 2))) +
        (1 + 1) * (2 * σ ^ 2 * 0 + (2 * σ ^ 4 + 2)) -
        1 * ((2 * σ ^ 2 + (σ ^ 4 + 1) * 0) / (2 * σ ^ 2 + 0)) -
        1 * ((2 * σ ^ 2 * 0 + (σ ^ 4 + 1)) / (2 * σ ^ 2 * 0 + 1)) = 3 * σ ^ 4 + 5 / 2 := by
      field_simp [hσ.ne']; ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv0 : 0 < v := hv
    unfold addRotME
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    have hd1 : (!![(1 : ℝ), σ ^ 2; σ ^ 2, 2 * σ ^ 2 / v + σ ^ 4 + 1]).det = 2 * σ ^ 2 / v + 1 := by
      simpa [div_eq_mul_inv] using hdetRP (1 / v)
    have hd2 : (!![(1 : ℝ), σ ^ 2; σ ^ 2, 2 * σ ^ 2 * v + σ ^ 4 + 1]).det = 2 * σ ^ 2 * v + 1 :=
      hdetRP v
    rw [hd1, hd2]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.head_fin_const, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply]
    have hinv : (2 * σ ^ 2 / v + 1)⁻¹ = v / (2 * σ ^ 2 + v) := by
      field_simp [hv0.ne', (show 2 * σ ^ 2 + v ≠ 0 by positivity)]
    rw [hinv]
    field_simp [hv0.ne', (show 2 * σ ^ 2 + v ≠ 0 by positivity),
      (show 2 * σ ^ 2 * v + 1 ≠ 0 by positivity)]
    ring
  have hM12 : Tendsto (fun v => addRotME σ v 0 1) (𝓝[>] 0) (𝓝 (5 * σ ^ 2)) := by
    have ht1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hl1).mul (tendsto_const_nhds (x := 2 * σ ^ 2))
    have ht2 := hl1.mul (((tendsto_const_nhds (x := σ ^ 2)).mul hid).div
      ((tendsto_const_nhds (x := 2 * σ ^ 2)).add hid) (by positivity))
    have ht3 := hl1.mul ((tendsto_const_nhds (x := σ ^ 2)).div
      (((tendsto_const_nhds (x := 2 * σ ^ 2)).mul hid).add (tendsto_const_nhds (x := (1 : ℝ))))
      (by norm_num))
    have hcomb := (ht1.add ht2).add ht3
    have hval : (1 + 1) * (2 * σ ^ 2) + 1 * (σ ^ 2 * 0 / (2 * σ ^ 2 + 0)) +
        1 * (σ ^ 2 / (2 * σ ^ 2 * 0 + 1)) = 5 * σ ^ 2 := by ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv0 : 0 < v := hv
    unfold addRotME
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    have hd1 : (!![(1 : ℝ), σ ^ 2; σ ^ 2, 2 * σ ^ 2 / v + σ ^ 4 + 1]).det = 2 * σ ^ 2 / v + 1 := by
      simpa [div_eq_mul_inv] using hdetRP (1 / v)
    have hd2 : (!![(1 : ℝ), σ ^ 2; σ ^ 2, 2 * σ ^ 2 * v + σ ^ 4 + 1]).det = 2 * σ ^ 2 * v + 1 :=
      hdetRP v
    rw [hd1, hd2]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.head_fin_const, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply]
    have hinv : (2 * σ ^ 2 / v + 1)⁻¹ = v / (2 * σ ^ 2 + v) := by
      field_simp [hv0.ne', (show 2 * σ ^ 2 + v ≠ 0 by positivity)]
    rw [hinv]
    field_simp [hv0.ne', (show 2 * σ ^ 2 + v ≠ 0 by positivity),
      (show 2 * σ ^ 2 * v + 1 ≠ 0 by positivity)]
    ring
  have hM22 : Tendsto (fun v => addRotME σ v 1 1) (𝓝[>] 0) (𝓝 3) := by
    have ht1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hl1).mul (tendsto_const_nhds (x := (2 : ℝ)))
    have ht2 := hl1.mul (hid.div ((tendsto_const_nhds (x := 2 * σ ^ 2)).add hid) (by positivity))
    have ht3 := hl1.mul ((tendsto_const_nhds (x := (1 : ℝ))).div
      (((tendsto_const_nhds (x := 2 * σ ^ 2)).mul hid).add (tendsto_const_nhds (x := (1 : ℝ))))
      (by norm_num))
    have hcomb := (ht1.sub ht2).sub ht3
    have hval : (1 + 1) * (2 : ℝ) - 1 * (0 / (2 * σ ^ 2 + 0)) - 1 * (1 / (2 * σ ^ 2 * 0 + 1)) = 3 := by
      ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv0 : 0 < v := hv
    unfold addRotME
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    have hd1 : (!![(1 : ℝ), σ ^ 2; σ ^ 2, 2 * σ ^ 2 / v + σ ^ 4 + 1]).det = 2 * σ ^ 2 / v + 1 := by
      simpa [div_eq_mul_inv] using hdetRP (1 / v)
    have hd2 : (!![(1 : ℝ), σ ^ 2; σ ^ 2, 2 * σ ^ 2 * v + σ ^ 4 + 1]).det = 2 * σ ^ 2 * v + 1 :=
      hdetRP v
    rw [hd1, hd2]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.head_fin_const, mul_one, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply]
    have hinv : (2 * σ ^ 2 / v + 1)⁻¹ = v / (2 * σ ^ 2 + v) := by
      field_simp [hv0.ne', (show 2 * σ ^ 2 + v ≠ 0 by positivity)]
    rw [hinv]
    field_simp [hv0.ne', (show 2 * σ ^ 2 + v ≠ 0 by positivity),
      (show 2 * σ ^ 2 * v + 1 ≠ 0 by positivity)]
    ring
  have hlim := ((hM11.sub ((hM12.pow 2).div hM22 (by norm_num))).div_const (2 * σ ^ 2)).sub hbob
  have hval : ((3 * σ ^ 4 + 5 / 2) - (5 * σ ^ 2) ^ 2 / 3) / (2 * σ ^ 2) -
      (4 * (2 * σ ^ 2) - 1 / (2 * (2 * σ ^ 2))) =
      (3 + 8 * σ ^ 2) * (3 - 8 * σ ^ 2) / (6 * σ ^ 2) := by
    field_simp [hσ.ne']; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv0 : (v : ℝ) ≠ 0 := (Set.mem_Ioi.mp hv).ne'
  unfold addSE
  simp only [Pi.div_apply]
  field_simp [hv0, hσ.ne']
  ring

/-- Theorem 2(iii): for 0 < σ² < 3/8, perpendicular squeezing satisfies D_B(1/2) > D_E(1/2)
for all sufficiently small v > 0. -/
theorem theorem2_additive_exponent_gap {σ : ℝ} (hσ : 0 < σ) (hσ2 : σ ^ 2 < 3 / 8) :
    ∃ v₀ > 0, ∀ v, 0 < v → v < v₀ →
      bobBeta 1 (2 * σ ^ 2) v < addSE σ v := by
  have hlim_pos : 0 < (3 + 8 * σ ^ 2) * (3 - 8 * σ ^ 2) / (6 * σ ^ 2) := by
    have h1 : 0 < 3 + 8 * σ ^ 2 := by positivity
    have h2 : 0 < 3 - 8 * σ ^ 2 := by linarith
    exact div_pos (mul_pos h1 h2) (by positivity)
  have hev := Metric.mem_nhdsWithin_iff.mp ((schur_add_limit hσ).eventually (eventually_gt_nhds hlim_pos))
  rcases hev with ⟨v₀, hv₀, h⟩
  refine ⟨v₀, hv₀, fun v hv0 hvv₀ => ?_⟩
  have hmem : v ∈ Metric.ball (0 : ℝ) v₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hv0]; exact hvv₀
  have hpos : 0 < addSE σ v - bobBeta 1 (2 * σ ^ 2) v := h ⟨hmem, hv0⟩
  linarith

/-! ### Channel 3: Thermal attenuator perpendicular-squeezing achievability (eq. 22) -/

/-- Eve's 2×2 q-block M_E(v) for perpendicular squeezing on the thermal attenuator. -/
def attME (η ν v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let l := ell (sympEig η ((1 - η) * ν) v) (1 / 2)
  (1 + l) • (attX η ν v + attX η ν (1 / v)) - l • ((attP η ν v)⁻¹ + (attP η ν (1 / v))⁻¹)

/-- Eve's Schur complement S_E(v) for the thermal attenuator. -/
def attSE (η ν v : ℝ) : ℝ :=
  attME η ν v 0 0 - (attME η ν v 0 1) ^ 2 / attME η ν v 1 1

/-- Exact v ↓ 0 Schur-complement limit for the thermal attenuator (eq. 22). -/
theorem schur_att_limit {η ν : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hν : 1 < ν) :
    Tendsto (fun v => attSE η ν v - ((1 - η) / η) * bobBeta η ((1 - η) * ν) v) (𝓝[>] 0)
      (𝓝 (((4 * (1 - η) * ν ^ 2 + (4 * η - 1) * ν - 1) *
            (4 * ν * (η - (1 - η) * ν) - (ν - 1))) / (η * ν * (3 * ν ^ 2 - 1)))) := by
  set τ := 1 - η
  have hτ : 0 < τ := sub_pos.mpr hη1
  have hν0 : 0 < ν := by linarith
  have hsum : 1 < η + τ * ν := by dsimp [τ]; nlinarith
  have hl1 := ell_half_tendsto_one hη0 (mul_pos hτ hν0) hsum
  have hl_exp := ell_half_expansion hη0 (mul_pos hτ hν0) hsum
  have hbob := bobBeta_limit hη0 (mul_pos hτ hν0) hsum
  have hηsq : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη0.le
  have hνsq : Real.sqrt (ν ^ 2 - 1) ^ 2 = ν ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hdet_eq : ∀ v > 0, (attP η ν v).det = τ * ν / v + η := fun v _ => by
    rw [Matrix.det_fin_two]
    simp only [attP, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
    set sη := Real.sqrt η
    set sν := Real.sqrt (ν ^ 2 - 1)
    calc ((1 - η) / v + η * ν) * ν - -(sη * sν) * -(sη * sν)
        = ((1 - η) / v + η * ν) * ν - sη ^ 2 * sν ^ 2 := by ring
      _ = ((1 - η) / v + η * ν) * ν - η * (ν ^ 2 - 1) := by rw [hηsq, hνsq]
      _ = τ * ν / v + η := by dsimp [τ]; ring
  have hM11 : Tendsto (fun v => attME η ν v 0 0 - 2 * τ / v) (𝓝[>] 0)
      (𝓝 (4 * η * ν - ν / η + 1 / (2 * η * ν))) := by
    have ht1 : Tendsto (fun v => τ * ((ell (sympEig η (τ * ν) v) (1 / 2) - 1) / v))
        (𝓝[>] 0) (𝓝 (τ * (1 / (2 * η * (τ * ν))))) := tendsto_const_nhds.mul hl_exp
    have ht2 : Tendsto (fun v => (1 + ell (sympEig η (τ * ν) v) (1 / 2)) * (τ * v + 2 * η * ν))
        (𝓝[>] 0) (𝓝 ((1 + 1) * (τ * 0 + 2 * η * ν))) :=
      (tendsto_const_nhds.add hl1).mul
        ((tendsto_const_nhds.mul (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto).add
          tendsto_const_nhds)
    have ht3 : Tendsto (fun v => ell (sympEig η (τ * ν) v) (1 / 2) * (ν * v / (τ * ν + η * v)))
        (𝓝[>] 0) (𝓝 (1 * (ν * 0 / (τ * ν + η * 0)))) :=
      hl1.mul ((tendsto_const_nhds.mul (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto).div
        (tendsto_const_nhds.add (tendsto_const_nhds.mul
          (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto)) (by positivity))
    have ht4 : Tendsto (fun v => ell (sympEig η (τ * ν) v) (1 / 2) * (ν / (τ * ν * v + η)))
        (𝓝[>] 0) (𝓝 (1 * (ν / (τ * ν * 0 + η)))) :=
      hl1.mul (tendsto_const_nhds.div
        ((tendsto_const_nhds.mul (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto).add
          tendsto_const_nhds) (by positivity))
    have hcomb := ((ht1.add ht2).sub ht3).sub ht4
    have hval : τ * (1 / (2 * η * (τ * ν))) + (1 + 1) * (τ * 0 + 2 * η * ν) -
        1 * (ν * 0 / (τ * ν + η * 0)) - 1 * (ν / (τ * ν * 0 + η)) =
        4 * η * ν - ν / η + 1 / (2 * η * ν) := by
      field_simp [hτ.ne', hη0.ne', hν0.ne']; ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv0 : 0 < v := hv
    unfold attME
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    rw [hdet_eq v hv0, hdet_eq (1 / v) (div_pos one_pos hv0)]
    simp only [attX, attP, Matrix.of_apply, Matrix.cons_val_zero]
    dsimp [τ]
    field_simp [hv0.ne', (show (1 - η) * ν + η * v ≠ 0 by positivity),
      (show (1 - η) * ν / v + η ≠ 0 by positivity),
      (show (1 - η) * ν / (1 / v) + η ≠ 0 by positivity),
      (show (1 - η) * ν * v + η ≠ 0 by positivity)]
    ring
  have hM12 : Tendsto (fun v => attME η ν v 0 1) (𝓝[>] 0)
      (𝓝 ((4 * η - 1) * Real.sqrt (ν ^ 2 - 1) / Real.sqrt η)) := by
    let z := Real.sqrt (ν ^ 2 - 1)
    have ht1 : Tendsto (fun v => (1 + ell (sympEig η (τ * ν) v) (1 / 2)) * (2 * Real.sqrt η * z))
        (𝓝[>] 0) (𝓝 ((1 + 1) * (2 * Real.sqrt η * z))) :=
      (tendsto_const_nhds.add hl1).mul tendsto_const_nhds
    have ht2 : Tendsto (fun v => ell (sympEig η (τ * ν) v) (1 / 2) *
        (Real.sqrt η * z * v / (τ * ν + η * v))) (𝓝[>] 0)
        (𝓝 (1 * (Real.sqrt η * z * 0 / (τ * ν + η * 0)))) :=
      hl1.mul ((tendsto_const_nhds.mul (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto).div
        (tendsto_const_nhds.add (tendsto_const_nhds.mul
          (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto)) (by positivity))
    have ht3 : Tendsto (fun v => ell (sympEig η (τ * ν) v) (1 / 2) *
        (Real.sqrt η * z / (τ * ν * v + η))) (𝓝[>] 0)
        (𝓝 (1 * (Real.sqrt η * z / (τ * ν * 0 + η)))) :=
      hl1.mul (tendsto_const_nhds.div
        ((tendsto_const_nhds.mul (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto).add
          tendsto_const_nhds) (by positivity))
    have hcomb := (ht1.sub ht2).sub ht3
    have hval : (1 + 1) * (2 * Real.sqrt η * z) -
        1 * (Real.sqrt η * z * 0 / (τ * ν + η * 0)) -
        1 * (Real.sqrt η * z / (τ * ν * 0 + η)) =
        (4 * η - 1) * z / Real.sqrt η := by
      have hηne : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη0).ne'
      field_simp [hη0.ne', hηne]
      ring_nf; rw [hηsq]; ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv0 : 0 < v := hv
    unfold attME
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    rw [hdet_eq v hv0, hdet_eq (1 / v) (div_pos one_pos hv0)]
    simp only [attX, attP, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.head_fin_const, neg_neg]
    have h1 : (τ * ν / v + η)⁻¹ * (Real.sqrt η * z) = Real.sqrt η * z * v / (τ * ν + η * v) := by
      field_simp [hv0.ne', (show τ * ν + η * v ≠ 0 by positivity)]
    have h2 : (τ * ν / (1 / v) + η)⁻¹ * (Real.sqrt η * z) = Real.sqrt η * z / (τ * ν * v + η) := by
      field_simp [hv0.ne', (show τ * ν * v + η ≠ 0 by positivity)]
    dsimp [z] at h1 h2 ⊢
    rw [h1, h2]
    ring
  have hM22 : Tendsto (fun v => attME η ν v 1 1) (𝓝[>] 0) (𝓝 (3 * ν - 1 / ν)) := by
    have ht1 : Tendsto (fun v => (1 + ell (sympEig η (τ * ν) v) (1 / 2)) * (2 * ν))
        (𝓝[>] 0) (𝓝 ((1 + 1) * (2 * ν))) :=
      (tendsto_const_nhds.add hl1).mul tendsto_const_nhds
    have ht2 : Tendsto (fun v => ell (sympEig η (τ * ν) v) (1 / 2) *
        ((τ + η * ν * v) / (τ * ν + η * v))) (𝓝[>] 0)
        (𝓝 (1 * ((τ + η * ν * 0) / (τ * ν + η * 0)))) :=
      hl1.mul ((tendsto_const_nhds.add (tendsto_const_nhds.mul
        (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto)).div
        (tendsto_const_nhds.add (tendsto_const_nhds.mul
          (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto)) (by positivity))
    have ht3 : Tendsto (fun v => ell (sympEig η (τ * ν) v) (1 / 2) *
        ((τ * v + η * ν) / (τ * ν * v + η))) (𝓝[>] 0)
        (𝓝 (1 * ((τ * 0 + η * ν) / (τ * ν * 0 + η)))) :=
      hl1.mul (((tendsto_const_nhds.mul
        (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto).add tendsto_const_nhds).div
        ((tendsto_const_nhds.mul (continuousWithinAt_id (s := Set.Ioi 0) (x := 0)).tendsto).add
          tendsto_const_nhds) (by positivity))
    have hcomb := (ht1.sub ht2).sub ht3
    have hval : (1 + 1) * (2 * ν) - 1 * ((τ + η * ν * 0) / (τ * ν + η * 0)) -
        1 * ((τ * 0 + η * ν) / (τ * ν * 0 + η)) = 3 * ν - 1 / ν := by
      field_simp [hτ.ne', hη0.ne', hν0.ne']; ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv0 : 0 < v := hv
    unfold attME
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    rw [hdet_eq v hv0, hdet_eq (1 / v) (div_pos one_pos hv0)]
    simp only [attX, attP, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.head_fin_const]
    have h1 : (τ * ν / v + η)⁻¹ * ((1 - η) / v + η * ν) = (τ + η * ν * v) / (τ * ν + η * v) := by
      dsimp [τ]; field_simp [hv0.ne', (show τ * ν + η * v ≠ 0 by positivity)]
    have h2 : (τ * ν / (1 / v) + η)⁻¹ * ((1 - η) / (1 / v) + η * ν) =
        (τ * v + η * ν) / (τ * ν * v + η) := by
      dsimp [τ]; field_simp [hv0.ne', (show τ * ν * v + η ≠ 0 by positivity)]
    rw [h1, h2]
    ring
  have hM22_ne : 3 * ν - 1 / ν ≠ 0 := by
    have : 0 < 3 * ν - 1 / ν := by rw [sub_pos, div_lt_iff₀ hν0]; nlinarith
    exact this.ne'
  have hlim := (hM11.sub ((hM12.pow 2).div hM22 hM22_ne)).sub
    ((tendsto_const_nhds (x := τ / η)).mul hbob)
  have hval : (4 * η * ν - ν / η + 1 / (2 * η * ν)) -
      ((4 * η - 1) * Real.sqrt (ν ^ 2 - 1) / Real.sqrt η) ^ 2 / (3 * ν - 1 / ν) -
      τ / η * (4 * (τ * ν) - 1 / (2 * (τ * ν))) =
      (4 * τ * ν ^ 2 + (4 * η - 1) * ν - 1) * (4 * ν * (η - τ * ν) - (ν - 1)) /
        (η * ν * (3 * ν ^ 2 - 1)) := by
    set D := 3 * ν ^ 2 - 1
    have hD : D ≠ 0 := by dsimp [D]; nlinarith
    have hmid : ((4 * η - 1) * Real.sqrt (ν ^ 2 - 1) / Real.sqrt η) ^ 2 / (3 * ν - 1 / ν) =
        (4 * η - 1) ^ 2 * ν * (ν ^ 2 - 1) / (η * D) := by
      rw [div_pow, mul_pow, hηsq, hνsq, div_eq_div_iff hM22_ne (mul_ne_zero hη0.ne' hD)]
      field_simp [hη0.ne', hν0.ne']
      dsimp [D]; ring
    change _ = _ / (η * ν * D)
    rw [hmid]
    dsimp [τ]
    field_simp [hη0.ne', (sub_pos.mpr hη1).ne', hν0.ne', hD]
    dsimp [D]; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv0 : (v : ℝ) ≠ 0 := (Set.mem_Ioi.mp hv).ne'
  unfold attSE
  dsimp [τ]
  field_simp [hv0, hη0.ne']
  ring

/-- Theorem 2(i): for a_*(ν) < η < 1, perpendicular squeezing satisfies D_B(1/2) > D_E(1/2)
for all sufficiently small v > 0. -/
theorem theorem2_attenuator_exponent_gap {η ν : ℝ} (hη1 : η < 1) (hν : 1 < ν)
    (hη_gt : attenuatorThreshold ν < η) :
    ∃ v₀ > 0, ∀ v, 0 < v → v < v₀ →
      ((1 - η) / η) * bobBeta η ((1 - η) * ν) v < attSE η ν v := by
  have hη0 : 0 < η := by
    have h0 : 0 < attenuatorThreshold ν := by
      unfold attenuatorThreshold attenuatorBaseline; positivity
    linarith
  have hhalf : 1 / 2 < η := by
    have h0 : 1 / 2 < attenuatorBaseline ν := by
      unfold attenuatorBaseline
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have h1 : attenuatorBaseline ν < attenuatorThreshold ν := by
      unfold attenuatorThreshold; linarith [show 0 < (ν - 1) / (4 * ν * (ν + 1)) by positivity]
    linarith
  have hfactor1 : 0 < 4 * (1 - η) * ν ^ 2 + (4 * η - 1) * ν - 1 := by nlinarith
  have hfactor2 : 0 < 4 * ν * (η - (1 - η) * ν) - (ν - 1) := by
    unfold attenuatorThreshold attenuatorBaseline at hη_gt
    have hden : 0 < 4 * ν * (ν + 1) := by positivity
    have hmul := mul_lt_mul_of_pos_right hη_gt hden
    have hlhs : (ν / (ν + 1) + (ν - 1) / (4 * ν * (ν + 1))) * (4 * ν * (ν + 1)) =
        4 * ν ^ 2 + ν - 1 := by field_simp [(show ν + 1 ≠ 0 by linarith), (show ν ≠ 0 by linarith)]; ring
    linarith
  have hlim_pos : 0 < (4 * (1 - η) * ν ^ 2 + (4 * η - 1) * ν - 1) *
      (4 * ν * (η - (1 - η) * ν) - (ν - 1)) / (η * ν * (3 * ν ^ 2 - 1)) := by
    have h3 : 0 < η * ν * (3 * ν ^ 2 - 1) := by nlinarith
    exact div_pos (mul_pos hfactor1 hfactor2) h3
  have hev := Metric.mem_nhdsWithin_iff.mp ((schur_att_limit hη0 hη1 hν).eventually (eventually_gt_nhds hlim_pos))
  rcases hev with ⟨v₀, hv₀, h⟩
  refine ⟨v₀, hv₀, fun v hv0 hvv₀ => ?_⟩
  have hmem : v ∈ Metric.ball (0 : ℝ) v₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hv0]; exact hvv₀
  have hpos : 0 < attSE η ν v - (1 - η) / η * bobBeta η ((1 - η) * ν) v := h ⟨hmem, hv0⟩
  linarith

/-! ### Step 2: From D_B(1/2) > D_E(1/2) to I_c > 0 at large d -/

/-- Upper bound on binary entropy: h₂(u) ≤ u * (1 - ln u) / ln 2 for u ∈ (0, 1). -/
theorem binaryEntropy_le {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    binaryEntropy u ≤ u * (1 - Real.log u) / Real.log 2 := by
  unfold binaryEntropy
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  -- -(1 - u) ln(1 - u) ≤ u because ln(1 - u) ≥ -u / (1 - u), i.e. ln(1/(1-u)) ≤ 1/(1-u) - 1 = u/(1-u)
  have hlog_inv : Real.log ((1 - u)⁻¹) ≤ (1 - u)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at hlog_inv
  have hmul := mul_le_mul_of_nonneg_left hlog_inv h1u.le
  have hrew : (1 - u) * ((1 - u)⁻¹ - 1) = u := by field_simp [h1u.ne']; ring
  have hbound : -(1 - u) * Real.log (1 - u) ≤ u := by linarith
  exact div_le_div_of_nonneg_right (by linarith) hlog2.le

/-- Monotonicity of u ↦ u(1 - ln u) on (0, 1]. -/
theorem mul_one_sub_log_mono {u v : ℝ} (hu0 : 0 < u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    u * (1 - Real.log u) ≤ v * (1 - Real.log v) := by
  let f : ℝ → ℝ := fun x => x * (1 - Real.log x)
  have hf_d : ∀ x > 0, HasDerivAt f (-Real.log x) x := fun x hx => by
    have h1 : HasDerivAt (fun y => 1 - Real.log y) (-x⁻¹) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (Real.hasDerivAt_log hx.ne')
    have h2 := (hasDerivAt_id' x).fun_mul h1
    convert h2 using 1
    field_simp [hx.ne']; ring
  have hmono : MonotoneOn f (Set.Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
      (fun x hx => (hf_d x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hf_d x (interior_subset hx).1).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ioc] at hx
    rw [(hf_d x hx.1).deriv]
    exact neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
  exact hmono ⟨hu0, huv.trans hv1⟩ ⟨hu0.trans_le huv, hv1⟩ huv

/-- Step 2 of Theorem 2: if α_B > α_E > 0, Bob's conditional entropy satisfies
H(X|B) ≤ h₂(e_B) with e_B ≤ (1/2) e^{-α_B d²}, and Eve's conditional entropy satisfies
H(X|E) ≥ e_E / ln 2 with e_E ≥ (1/8) F_E e^{-α_E d² - C₁ d - C₀}, then
I_c = H(X|E) - H(X|B) > 0 for all sufficiently large d. -/
theorem theorem2_large_d_positive
    {α_B α_E F_E C₀ C₁ : ℝ}
    (hαE : 0 < α_E) (hgap : α_E < α_B) (hFE : 0 < F_E) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (HB HE eB eE : ℝ → ℝ)
    (heB_pos : ∀ d > 0, 0 < eB d)
    (heB_ub : ∀ d > 0, eB d ≤ (1 / 2) * Real.exp (-α_B * d ^ 2))
    (hHB : ∀ d > 0, HB d ≤ binaryEntropy (eB d))
    (heE_lb : ∀ d > 0, (1 / 8) * F_E * Real.exp (-α_E * d ^ 2 - C₁ * d - C₀) ≤ eE d)
    (hHE : ∀ d > 0, eE d / Real.log 2 ≤ HE d) :
    ∃ d₀ > 0, ∀ d ≥ d₀, 0 < HE d - HB d := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hαB : 0 < α_B := hαE.trans hgap
  set Δ := α_B - α_E
  have hΔ : 0 < Δ := sub_pos.mpr hgap
  have hlim : Tendsto (fun d : ℝ =>
      (1 + Real.log 2 + α_B * d ^ 2) * Real.exp (-(Δ * d ^ 2 - C₁ * d - C₀))) atTop (𝓝 0) := by
    have hpoly : Tendsto (fun d : ℝ =>
        (1 + Real.log 2 + α_B * d ^ 2) * Real.exp (-(Δ / 2) * d ^ 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun d : ℝ => d ^ 2) atTop atTop :=
        (Filter.Tendsto.atTop_mul_atTop₀ tendsto_id tendsto_id).congr (fun x => (sq x).symm)
      have h0 : Tendsto (fun d : ℝ => Real.exp (-(Δ / 2) * d ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity : 0 < Δ / 2)) hsq)
      have h2 : Tendsto (fun d : ℝ => d ^ 2 * Real.exp (-(Δ / 2) * d ^ 2)) atTop (𝓝 0) := by
        have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (Filter.Tendsto.const_mul_atTop (by positivity : 0 < Δ / 2) hsq)
        have h' := h.const_mul (2 / Δ)
        simp only [mul_zero] at h'
        refine h'.congr fun d => ?_
        simp only [Function.comp_apply, pow_one]
        have heq : -(Δ / 2 * d ^ 2) = -(Δ / 2) * d ^ 2 := by ring
        rw [heq]; field_simp [hΔ.ne']
      have hcomb := (h0.const_mul (1 + Real.log 2)).add (h2.const_mul α_B)
      simp only [mul_zero, add_zero] at hcomb
      refine hcomb.congr fun d => ?_; ring
    refine squeeze_zero' (Eventually.of_forall fun d => ?_) ?_ hpoly
    · exact mul_nonneg (by positivity) (Real.exp_pos _).le
    · filter_upwards [eventually_gt_atTop (max (4 * C₁ / Δ + 1) (Real.sqrt (4 * C₀ / Δ) + 1))] with d hd
      have hd1 : 4 * C₁ / Δ + 1 < d := lt_of_le_of_lt (le_max_left _ _) hd
      have hd2 : Real.sqrt (4 * C₀ / Δ) + 1 < d := lt_of_le_of_lt (le_max_right _ _) hd
      have hd0 : 0 < d := by linarith [Real.sqrt_nonneg (4 * C₀ / Δ)]
      have h1 : C₁ * d ≤ (Δ / 4) * d ^ 2 := by
        have h' : 4 * C₁ ≤ Δ * d := by
          have := (div_lt_iff₀ hΔ).mp (by linarith : 4 * C₁ / Δ < d)
          linarith
        nlinarith
      have h2 : C₀ ≤ (Δ / 4) * d ^ 2 := by
        have hsq : Real.sqrt (4 * C₀ / Δ) ^ 2 = 4 * C₀ / Δ := Real.sq_sqrt (by positivity)
        have hd_gt : Real.sqrt (4 * C₀ / Δ) < d := by linarith
        have hdsq : 4 * C₀ / Δ < d ^ 2 := by
          rw [← hsq]; exact pow_lt_pow_left₀ hd_gt (Real.sqrt_nonneg _) (by norm_num)
        have := (div_lt_iff₀ hΔ).mp hdsq
        linarith
      have hexp : -(Δ * d ^ 2 - C₁ * d - C₀) ≤ -(Δ / 2) * d ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
  have hev := hlim.eventually (eventually_lt_nhds (show 0 < F_E / 4 by positivity))
  rcases Filter.eventually_atTop.mp hev with ⟨M, hM⟩
  refine ⟨max M 1, by positivity, fun d hd => ?_⟩
  have hd0 : 0 < d := lt_of_lt_of_le one_pos (le_trans (le_max_right M 1) hd)
  have hlt : (1 + Real.log 2 + α_B * d ^ 2) * Real.exp (-(Δ * d ^ 2 - C₁ * d - C₀)) < F_E / 4 :=
    hM d (le_trans (le_max_left M 1) hd)
  have heB0 : 0 < eB d := heB_pos d hd0
  have hub_le : (1 / 2) * Real.exp (-α_B * d ^ 2) ≤ 1 := by
    have : Real.exp (-α_B * d ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have heB1 : eB d < 1 := lt_of_le_of_lt (heB_ub d hd0) (by
    have : Real.exp (-α_B * d ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith)
  have hHB_ub : HB d ≤ (1 / 2) * Real.exp (-α_B * d ^ 2) * (1 + Real.log 2 + α_B * d ^ 2) / Real.log 2 := by
    calc HB d ≤ binaryEntropy (eB d) := hHB d hd0
      _ ≤ eB d * (1 - Real.log (eB d)) / Real.log 2 := binaryEntropy_le heB0 heB1
      _ ≤ ((1 / 2) * Real.exp (-α_B * d ^ 2)) *
            (1 - Real.log ((1 / 2) * Real.exp (-α_B * d ^ 2))) / Real.log 2 :=
          div_le_div_of_nonneg_right
            (mul_one_sub_log_mono heB0 (heB_ub d hd0) hub_le) hlog2.le
      _ = (1 / 2) * Real.exp (-α_B * d ^ 2) * (1 + Real.log 2 + α_B * d ^ 2) / Real.log 2 := by
          rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp,
            one_div, Real.log_inv]
          ring
  have hHE_lb : (1 / 8) * F_E * Real.exp (-α_E * d ^ 2 - C₁ * d - C₀) / Real.log 2 ≤ HE d :=
    (div_le_div_of_nonneg_right (heE_lb d hd0) hlog2.le).trans (hHE d hd0)
  have hstrict : (1 / 2) * Real.exp (-α_B * d ^ 2) * (1 + Real.log 2 + α_B * d ^ 2) <
      (1 / 8) * F_E * Real.exp (-α_E * d ^ 2 - C₁ * d - C₀) := by
    have hpos_exp : 0 < Real.exp (-α_E * d ^ 2 - C₁ * d - C₀) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right hlt hpos_exp
    have hexp_eq : Real.exp (-(Δ * d ^ 2 - C₁ * d - C₀)) * Real.exp (-α_E * d ^ 2 - C₁ * d - C₀) =
        Real.exp (-α_B * d ^ 2) := by
      rw [← Real.exp_add]; congr 1; dsimp [Δ]; ring
    rw [mul_assoc, hexp_eq] at hmul
    linarith
  have hstrict' := div_lt_div_of_pos_right hstrict hlog2
  linarith

end
end InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds
