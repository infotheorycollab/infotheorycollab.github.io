import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.LowRateExact
import InfoTheory.Known.Operational

/-!
# Theorem 7 (`thm:mgl-converse`): Closed-Form `n`-Letter Mrs. Gerber–Fano Converse & Low-Rate Gap

Proves:
1. **Theorem 7(1)** (`mgl_fano_converse`, `mgl_strictly_dominates_sdpi`):
   Using `InfoTheory.Bridge.mrs_gerber_vector_cond` and `InfoTheory.Bridge.convexOn_mglFun`,
   every operationally achievable `(R₁, R₂, D₁, D₂)` for `DSBS(p)` satisfies
   `R₁ + R₂ ≥ 2 r*`, where `r* + G(r*) = 1 - (h(D₁) + h(D₂)) / 2` and `G(r) = 1 - h(p ★ h⁻¹(1 - r))`.
   Moreover, this strictly dominates the linear SDPI bound
   `(2 / (1 + ρ²)) * (1 - (h(D₁) + h(D₂)) / 2)` whenever `min(D₁, D₂) < 1/2`.
2. **Theorem 7(2)** (`lowrate_cw_fano_limit`, `kappa_lt_kappaOut`, `worst_converse_ratio_at_rho_star`):
   `lim_{ε ↓ 0} R_sum^{CW-Fano}(1/2 - ε, 1/2 - ε) / ε² = 2 / (κ_out(ρ) ln 2)` where `κ_out(ρ) = (1 + ρ²) / 2`;
   for all `ρ ∈ (0, 1)`, `κ(ρ) < κ_out(ρ)`, with minimum ratio `κ(ρ_*) / κ_out(ρ_*) = (2 + √2) / 4`
   at `ρ_* = √2 - 1`.
-/

open scoped BigOperators
open Real Set Filter InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational InfoTheory.Problems.MultiterminalSourceCoding

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

/-! ### 1. Properties of the Mrs. Gerber Gain Function `G(r) = 1 - h(p ★ h⁻¹(1 - r))` -/

/-- `mglGain p r = 1 - mglFun p (1 - r)` for `r ∈ [0, 1]`. -/
theorem mglGain_eq_one_sub_mglFun (p r : ℝ) :
    mglGain p r = 1 - mglFun p (1 - r) := by
  unfold mglGain mglFun
  rw [binaryConv_comm]

theorem mglGain_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    mglGain p 0 = 0 := by
  rw [mglGain_eq_one_sub_mglFun, sub_zero]
  unfold mglFun
  have h1 : invBinaryEntropy 1 = 1 / 2 := calc
    invBinaryEntropy 1 = invBinaryEntropy (binaryEntropy (1 / 2)) := by rw [binaryEntropy_half]
    _ = 1 / 2 := invBinaryEntropy_binaryEntropy (by norm_num) le_rfl
  rw [h1, show binaryConv (1 / 2) p = 1 / 2 by unfold binaryConv; ring, binaryEntropy_half, sub_self]

theorem mglGain_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    mglGain p 1 = 1 - binaryEntropy p := by
  rw [mglGain_eq_one_sub_mglFun, sub_self]
  unfold mglFun
  have h0 : invBinaryEntropy 0 = 0 := calc
    invBinaryEntropy 0 = invBinaryEntropy (binaryEntropy 0) := by unfold binaryEntropy negPLogP log2; simp
    _ = 0 := invBinaryEntropy_binaryEntropy le_rfl (by norm_num)
  rw [h0, show binaryConv 0 p = p by unfold binaryConv; ring]

/-- `mglGain p` is concave on `[0, 1]` (directly from `convexOn_mglFun`). -/
theorem concaveOn_mglGain {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    ConcaveOn ℝ (Icc 0 1) (mglGain p) := by
  have hconv := convexOn_mglFun hp0 hp1
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, mglGain_eq_one_sub_mglFun]
  have h1x : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h1y : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hcomb := hconv.2 h1x h1y ha hb hab
  simp only [smul_eq_mul] at hcomb
  have heq : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    linear_combination hab
  rw [heq] at hcomb
  linarith

/-- `mglGain p` is monotone (increasing) on `[0, 1]`. -/
theorem mglGain_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    MonotoneOn (mglGain p) (Icc 0 1) := by
  intro x hx y hy hxy
  rw [mglGain_eq_one_sub_mglFun, mglGain_eq_one_sub_mglFun]
  have h := @mglFun_mono p hp0 hp1 (1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
  linarith

/-- `mglGain p` is continuous on `[0, 1]`. -/
theorem mglGain_continuousOn {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    ContinuousOn (mglGain p) (Icc 0 1) := by
  unfold mglGain
  have h1 : ContinuousOn (fun r : ℝ => invBinaryEntropy (1 - r)) (Icc 0 1) :=
    invBinaryEntropy_continuousOn.comp (continuous_const.sub continuous_id).continuousOn
      (fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩)
  have h2 : ContinuousOn (fun r : ℝ => binaryConv p (invBinaryEntropy (1 - r))) (Icc 0 1) := by
    unfold binaryConv
    exact (continuousOn_const.mul (continuousOn_const.sub h1)).add (continuousOn_const.mul h1)
  have h3 : ContinuousOn (fun r : ℝ => binaryEntropy (binaryConv p (invBinaryEntropy (1 - r)))) (Icc 0 1) :=
    binaryEntropy_continuousOn.comp h2 (fun r hr => by
      have hm : 0 ≤ invBinaryEntropy (1 - r) ∧ invBinaryEntropy (1 - r) ≤ 1 / 2 :=
        invBinaryEntropy_mem_Icc (by linarith [hr.2]) (by linarith [hr.1])
      have hc := binaryConv_mem_Icc_half hp0 hp1 hm.1 hm.2
      exact ⟨hc.1, by linarith [hc.2]⟩)
  exact continuousOn_const.sub h3

/-- Global SDPI slope bound `mglGain p r ≤ (rho p)² * r` for `r ∈ [0, 1]`,
    directly from `phiBits_scale_le` (`φ(ρ x) ≤ ρ² φ(x)`)! -/
theorem mglGain_le_sq_rho_mul {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    mglGain p r ≤ rho p ^ 2 * r := by
  set α := invBinaryEntropy (1 - r)
  have hα : 0 ≤ α ∧ α ≤ 1 / 2 := invBinaryEntropy_mem_Icc (by linarith) (by linarith)
  have hhα : binaryEntropy α = 1 - r := binaryEntropy_invBinaryEntropy (by linarith) (by linarith)
  set x := 1 - 2 * α
  have hx0 : 0 ≤ x := by dsimp only [x]; linarith [hα.2]
  have hx1 : x ≤ 1 := by dsimp only [x]; linarith [hα.1]
  have hphi_x : phiBits x = r := by
    unfold phiBits; rw [show (1 + x) / 2 = 1 - α by dsimp only [x]; ring, ← binaryEntropy_symm, hhα]; ring
  have hconv : (1 + rho p * x) / 2 = 1 - binaryConv p α := by
    dsimp only [x]; unfold rho binaryConv; ring
  have hphi_rx : phiBits (rho p * x) = mglGain p r := by
    unfold phiBits mglGain; rw [hconv, ← binaryEntropy_symm]
  rw [← hphi_rx, ← hphi_x]
  exact phiBits_scale_le (by unfold rho; linarith) (by unfold rho; linarith) (by linarith) hx1

private lemma phiNats_scale_diff_mono {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ρ ^ 2 * phiNats a - phiNats (ρ * a) ≤ ρ ^ 2 * phiNats b - phiNats (ρ * b) := by
  have hlt : ∀ a' b' : ℝ, 0 ≤ a' → a' ≤ b' → b' < 1 →
      ρ ^ 2 * phiNats a' - phiNats (ρ * a') ≤ ρ ^ 2 * phiNats b' - phiNats (ρ * b') := by
    intro a' b' ha' hab' hb'
    let D : ℝ → ℝ := fun y =>
      ρ ^ 2 * (((1 + y) * Real.log (1 + y) + (1 - y) * Real.log (1 - y)) / 2) -
      (((1 + ρ * y) * Real.log (1 + ρ * y) + (1 - ρ * y) * Real.log (1 - ρ * y)) / 2)
    have hD_deriv : ∀ y ∈ Icc a' b',
        HasDerivAt D (ρ ^ 2 * ((Real.log (1 + y) - Real.log (1 - y)) / 2) -
          ρ * ((Real.log (1 + ρ * y) - Real.log (1 - ρ * y)) / 2)) y := by
      intro y hy
      have h1 : 0 < 1 + y := by linarith [hy.1]
      have h2 : 0 < 1 - y := by linarith [hy.2]
      have h3 : 0 < 1 + ρ * y := by nlinarith [hy.1]
      have h4 : 0 < 1 - ρ * y := by nlinarith [hy.2]
      have hd_base : ∀ (c : ℝ) (hc1 : 0 < 1 + c * y) (hc2 : 0 < 1 - c * y),
          HasDerivAt (fun z => ((1 + c * z) * Real.log (1 + c * z) +
              (1 - c * z) * Real.log (1 - c * z)) / 2)
            (c * ((Real.log (1 + c * y) - Real.log (1 - c * y)) / 2)) y := by
        intro c hc1 hc2
        have ha1 : HasDerivAt (fun z => 1 + c * z) c y := by
          simpa using ((hasDerivAt_id y).const_mul c).const_add 1
        have hb1' : HasDerivAt (fun z => 1 - c * z) (-c) y := by
          simpa using ((hasDerivAt_id y).const_mul c).const_sub 1
        have hd1 : HasDerivAt (fun z => (1 + c * z) * Real.log (1 + c * z)) (c * Real.log (1 + c * y) + c) y := by
          convert ha1.mul (ha1.log hc1.ne') using 1; field_simp [hc1.ne']
        have hd2 : HasDerivAt (fun z => (1 - c * z) * Real.log (1 - c * z)) (-c * Real.log (1 - c * y) - c) y := by
          convert hb1'.mul (hb1'.log hc2.ne') using 1; field_simp [hc2.ne']; ring
        convert (hd1.add hd2).div_const (2 : ℝ) using 1; ring
      have hA := (hd_base 1 (by simpa using h1) (by simpa using h2)).const_mul (ρ ^ 2)
      have hB := hd_base ρ h3 h4
      convert hA.sub hB using 1
      · funext z; dsimp only [D]; simp only [Pi.sub_apply, one_mul]
      · simp only [one_mul]
    have hD_mono : MonotoneOn D (Icc a' b') := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a' b') ?_ ?_ ?_
      · intro y hy; exact (hD_deriv y hy).continuousAt.continuousWithinAt
      · intro y hy; rw [interior_Icc] at hy; exact (hD_deriv y ⟨hy.1.le, hy.2.le⟩).differentiableAt.differentiableWithinAt
      · intro y hy; rw [interior_Icc] at hy
        rw [(hD_deriv y ⟨hy.1.le, hy.2.le⟩).deriv]
        let g : ℝ → ℝ := fun z => ρ * ((Real.log (1 + z) - Real.log (1 - z)) / 2) -
          ((Real.log (1 + ρ * z) - Real.log (1 - ρ * z)) / 2)
        have hg_deriv : ∀ z ∈ Icc (0 : ℝ) y, HasDerivAt g (ρ * (1 / (1 - z ^ 2) - 1 / (1 - (ρ * z) ^ 2))) z := by
          intro z hz
          have h1 : 0 < 1 + z := by linarith [hz.1]
          have h2 : 0 < 1 - z := by linarith [hz.2, hy.2]
          have h3 : 0 < 1 + ρ * z := by nlinarith [hz.1]
          have h4 : 0 < 1 - ρ * z := by nlinarith [hz.2, hy.2]
          have hne1 : 1 - z ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2, hy.2]
          have hne2 : 1 - (ρ * z) ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2, hy.2]
          have ha1 := ((hasDerivAt_id z).const_add 1).log h1.ne'
          have hb1' := ((hasDerivAt_id z).const_sub 1).log h2.ne'
          have hc1 := (((hasDerivAt_id z).const_mul ρ).const_add 1).log h3.ne'
          have hd1 := (((hasDerivAt_id z).const_mul ρ).const_sub 1).log h4.ne'
          convert ((((ha1.sub hb1').div_const 2).const_mul ρ).sub ((hc1.sub hd1).div_const 2)) using 1
          · funext w; dsimp only [g, id]; simp only [Pi.sub_apply]
          · dsimp only [id]
            rw [show 1 - (ρ * z) ^ 2 = (1 + ρ * z) * (1 - ρ * z) by ring,
                show 1 - z ^ 2 = (1 + z) * (1 - z) by ring]
            field_simp [h1.ne', h2.ne', h3.ne', h4.ne']; ring
        have hg_mono : MonotoneOn g (Icc 0 y) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y) ?_ ?_ ?_
          · intro z hz; exact (hg_deriv z hz).continuousAt.continuousWithinAt
          · intro z hz; rw [interior_Icc] at hz; exact (hg_deriv z ⟨hz.1.le, hz.2.le⟩).differentiableAt.differentiableWithinAt
          · intro z hz; rw [interior_Icc] at hz; rw [(hg_deriv z ⟨hz.1.le, hz.2.le⟩).deriv]
            have hz1 : z < 1 := by linarith [hz.2, hy.2, hb']
            have hrz0 : 0 ≤ ρ * z := mul_nonneg hρ0.le hz.1.le
            have hrz1 : ρ * z < 1 := by nlinarith [hz1, hρ0, hρ1]
            have hden1 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz1]
            have hden2 : 0 < 1 - (ρ * z) ^ 2 := by nlinarith [hrz0, hrz1]
            have hsq_le : (ρ * z) ^ 2 ≤ z ^ 2 := by
              rw [mul_pow]
              exact mul_le_of_le_one_left (sq_nonneg z) (by nlinarith)
            refine mul_nonneg hρ0.le ?_
            rw [sub_nonneg, one_div_le_one_div hden2 hden1]; linarith
        have hg0 : g 0 = 0 := by simp [g]
        have hy0 : 0 ≤ y := by linarith [hy.1, ha']
        have hgy := hg_mono ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
        have hgy0 : 0 ≤ g y := by linarith
        have hmul : 0 ≤ ρ * g y := mul_nonneg hρ0.le hgy0
        dsimp only [g] at hmul; linarith
    have hle := hD_mono ⟨le_rfl, hab'⟩ ⟨hab', le_rfl⟩ hab'
    rw [phiNats_eq_half_sum (by linarith) (lt_of_le_of_lt hab' hb'),
        phiNats_eq_half_sum (by nlinarith) (by nlinarith),
        phiNats_eq_half_sum (by linarith) hb',
        phiNats_eq_half_sum (by nlinarith) (by nlinarith)]
    exact hle
  rcases hb1.eq_or_lt with rfl | hblt
  · rcases hab.eq_or_lt with rfl | halt
    · exact le_rfl
    · have hcont : Continuous (fun u : ℝ => ρ ^ 2 * (Real.log 2 - Real.binEntropy ((1 + u) / 2)) -
          (Real.log 2 - Real.binEntropy ((1 + ρ * u) / 2))) := by
        have h1 : Continuous (fun u : ℝ => Real.binEntropy ((1 + u) / 2)) :=
          Real.binEntropy_continuous.comp ((continuous_const.add continuous_id).div_const 2)
        have h2 : Continuous (fun u : ℝ => Real.binEntropy ((1 + ρ * u) / 2)) :=
          Real.binEntropy_continuous.comp ((continuous_const.add (continuous_const.mul continuous_id)).div_const 2)
        exact (continuous_const.mul (continuous_const.sub h1)).sub (continuous_const.sub h2)
      have hlim : Tendsto (fun n : ℕ => max a (1 - 1 / ((n : ℝ) + 2))) atTop (nhds 1) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (nhds 1) := by
          have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
            have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
            convert this using 1; funext n; simp [add_assoc]; norm_num
          simpa using tendsto_const_nhds.sub h0
        simpa [max_eq_right halt.le] using (tendsto_const_nhds (x := a)).max h1
      have hge : ρ ^ 2 * phiNats a - phiNats (ρ * a) ≤
          ρ ^ 2 * (Real.log 2 - Real.binEntropy ((1 + 1) / 2)) -
          (Real.log 2 - Real.binEntropy ((1 + ρ * 1) / 2)) := by
        refine ge_of_tendsto (hcont.continuousAt.tendsto.comp hlim) (Eventually.of_forall fun n => ?_)
        set u := max a (1 - 1 / ((n : ℝ) + 2))
        have hpos : 0 < (n : ℝ) + 2 := by positivity
        have hu_lt : u < 1 := max_lt halt (by linarith [div_pos one_pos hpos])
        have h := hlt a u ha (le_max_left _ _) hu_lt
        have hphi_u : phiNats u = Real.log 2 - Real.binEntropy ((1 + u) / 2) :=
          phiNats_eq (by linarith [le_max_left a (1 - 1 / ((n : ℝ) + 2))]) hu_lt.le
        have hphi_ru : phiNats (ρ * u) = Real.log 2 - Real.binEntropy ((1 + ρ * u) / 2) :=
          phiNats_eq (by nlinarith [le_max_left a (1 - 1 / ((n : ℝ) + 2))]) (by nlinarith)
        change ρ ^ 2 * phiNats a - phiNats (ρ * a) ≤
            ρ ^ 2 * (Real.log 2 - Real.binEntropy ((1 + u) / 2)) -
            (Real.log 2 - Real.binEntropy ((1 + ρ * u) / 2))
        rw [← hphi_u, ← hphi_ru]; exact h
      have hphi_1 : phiNats 1 = Real.log 2 - Real.binEntropy ((1 + 1) / 2) := phiNats_eq (by norm_num) le_rfl
      have hphi_r1 : phiNats (ρ * 1) = Real.log 2 - Real.binEntropy ((1 + ρ * 1) / 2) :=
        phiNats_eq (by linarith) (by linarith)
      rw [hphi_1, hphi_r1]; exact hge
  · exact hlt a b ha hab hblt

set_option maxHeartbeats 400000 in
/-- Strict SDPI bound: for `p ∈ (0, 1/2)` and `r ∈ (0, 1]`, `mglGain p r < (rho p)² * r`! -/
theorem mglGain_lt_sq_rho_mul {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    mglGain p r < rho p ^ 2 * r := by
  set α := invBinaryEntropy (1 - r)
  have hα : 0 ≤ α ∧ α ≤ 1 / 2 := invBinaryEntropy_mem_Icc (by linarith) (by linarith)
  have hhα : binaryEntropy α = 1 - r := binaryEntropy_invBinaryEntropy (by linarith) (by linarith)
  set x := 1 - 2 * α
  have hx_pos : 0 < x := by
    dsimp only [x]
    refine sub_pos.mpr ?_
    have hα_lt : α < 1 / 2 := by
      refine lt_of_le_of_ne hα.2 fun h => ?_
      rw [h, binaryEntropy_half] at hhα; linarith
    linarith
  have hx1 : x ≤ 1 := by dsimp only [x]; linarith [hα.1]
  have hphi_x : phiBits x = r := by
    unfold phiBits; rw [show (1 + x) / 2 = 1 - α by dsimp only [x]; ring, ← binaryEntropy_symm, hhα]; ring
  have hconv : (1 + rho p * x) / 2 = 1 - binaryConv p α := by
    dsimp only [x]; unfold rho binaryConv; ring
  have hphi_rx : phiBits (rho p * x) = mglGain p r := by
    unfold phiBits mglGain; rw [hconv, ← binaryEntropy_symm]
  rw [← hphi_rx, ← hphi_x]
  suffices h : phiNats (rho p * x) < rho p ^ 2 * phiNats x by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    unfold phiNats at h; nlinarith
  set ρ := rho p
  have hρ0 : 0 < ρ := by unfold ρ rho; linarith
  have hρ1 : ρ < 1 := by unfold ρ rho; linarith
  have hD_mono_all : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      ρ ^ 2 * phiNats a - phiNats (ρ * a) ≤ ρ ^ 2 * phiNats b - phiNats (ρ * b) :=
    fun _ _ ha hab hb1 => phiNats_scale_diff_mono hρ0 hρ1 ha hab hb1
  -- Now show `0 < ρ² * phiNats (x / 2) - phiNats (ρ * (x / 2))` via MVT on `[x / 4, x / 2]`!
  set u := x / 2
  have hu0 : 0 < u := half_pos hx_pos
  have hu1 : u < 1 := by dsimp only [u]; linarith
  have hstep1 : 0 ≤ ρ ^ 2 * phiNats (u / 2) - phiNats (ρ * (u / 2)) := by
    have := phiNats_scale_le hρ0.le hρ1.le (by linarith : -1 ≤ u / 2) (by linarith : u / 2 ≤ 1)
    linarith
  have hstep2 : ρ ^ 2 * phiNats (u / 2) - phiNats (ρ * (u / 2)) < ρ ^ 2 * phiNats u - phiNats (ρ * u) := by
    let D : ℝ → ℝ := fun y =>
      ρ ^ 2 * (((1 + y) * Real.log (1 + y) + (1 - y) * Real.log (1 - y)) / 2) -
      (((1 + ρ * y) * Real.log (1 + ρ * y) + (1 - ρ * y) * Real.log (1 - ρ * y)) / 2)
    have hD_deriv : ∀ y ∈ Icc (u / 2) u,
        HasDerivAt D (ρ ^ 2 * ((Real.log (1 + y) - Real.log (1 - y)) / 2) -
          ρ * ((Real.log (1 + ρ * y) - Real.log (1 - ρ * y)) / 2)) y := by
      intro y hy
      have h1 : 0 < 1 + y := by linarith [hy.1]
      have h2 : 0 < 1 - y := by linarith [hy.2]
      have h3 : 0 < 1 + ρ * y := by nlinarith [hy.1]
      have h4 : 0 < 1 - ρ * y := by nlinarith [hy.2]
      have hd_base : ∀ (c : ℝ) (hc1 : 0 < 1 + c * y) (hc2 : 0 < 1 - c * y),
          HasDerivAt (fun z => ((1 + c * z) * Real.log (1 + c * z) +
              (1 - c * z) * Real.log (1 - c * z)) / 2)
            (c * ((Real.log (1 + c * y) - Real.log (1 - c * y)) / 2)) y := by
        intro c hc1 hc2
        have ha1 : HasDerivAt (fun z => 1 + c * z) c y := by
          simpa using ((hasDerivAt_id y).const_mul c).const_add 1
        have hb1' : HasDerivAt (fun z => 1 - c * z) (-c) y := by
          simpa using ((hasDerivAt_id y).const_mul c).const_sub 1
        have hd1 : HasDerivAt (fun z => (1 + c * z) * Real.log (1 + c * z)) (c * Real.log (1 + c * y) + c) y := by
          convert ha1.mul (ha1.log hc1.ne') using 1; field_simp [hc1.ne']
        have hd2 : HasDerivAt (fun z => (1 - c * z) * Real.log (1 - c * z)) (-c * Real.log (1 - c * y) - c) y := by
          convert hb1'.mul (hb1'.log hc2.ne') using 1; field_simp [hc2.ne']; ring
        convert (hd1.add hd2).div_const (2 : ℝ) using 1; ring
      have hA := (hd_base 1 (by simpa using h1) (by simpa using h2)).const_mul (ρ ^ 2)
      have hB := hd_base ρ h3 h4
      convert hA.sub hB using 1
      · funext z; dsimp only [D]; simp only [Pi.sub_apply, one_mul]
      · simp only [one_mul]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope D _ (by linarith : u / 2 < u)
      (fun y hy => (hD_deriv y hy).continuousAt.continuousWithinAt)
      (fun y hy => hD_deriv y ⟨hy.1.le, hy.2.le⟩)
    -- Show `D'(c) > 0` for `c > 0` by MVT on `g` over `[0, c]`!
    let g : ℝ → ℝ := fun z => ρ * ((Real.log (1 + z) - Real.log (1 - z)) / 2) -
      ((Real.log (1 + ρ * z) - Real.log (1 - ρ * z)) / 2)
    have hg_deriv : ∀ z ∈ Icc (0 : ℝ) c, HasDerivAt g (ρ * (1 / (1 - z ^ 2) - 1 / (1 - (ρ * z) ^ 2))) z := by
      intro z hz
      have h1 : 0 < 1 + z := by linarith [hz.1]
      have h2 : 0 < 1 - z := by linarith [hz.2, hc.2]
      have h3 : 0 < 1 + ρ * z := by nlinarith [hz.1]
      have h4 : 0 < 1 - ρ * z := by nlinarith [hz.2, hc.2]
      have hne1 : 1 - z ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2, hc.2]
      have hne2 : 1 - (ρ * z) ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2, hc.2]
      have ha1 := ((hasDerivAt_id z).const_add 1).log h1.ne'
      have hb1' := ((hasDerivAt_id z).const_sub 1).log h2.ne'
      have hc1 := (((hasDerivAt_id z).const_mul ρ).const_add 1).log h3.ne'
      have hd1 := (((hasDerivAt_id z).const_mul ρ).const_sub 1).log h4.ne'
      convert ((((ha1.sub hb1').div_const 2).const_mul ρ).sub ((hc1.sub hd1).div_const 2)) using 1
      · funext w; dsimp only [g, id]; simp only [Pi.sub_apply]
      · dsimp only [id]
        rw [show 1 - (ρ * z) ^ 2 = (1 + ρ * z) * (1 - ρ * z) by ring,
            show 1 - z ^ 2 = (1 + z) * (1 - z) by ring]
        field_simp [h1.ne', h2.ne', h3.ne', h4.ne']; ring
    have hc_pos : 0 < c := by linarith [hc.1]
    obtain ⟨d, hd, hslope_g⟩ := exists_hasDerivAt_eq_slope g _ hc_pos
      (fun z hz => (hg_deriv z hz).continuousAt.continuousWithinAt)
      (fun z hz => hg_deriv z ⟨hz.1.le, hz.2.le⟩)
    have hdg_pos : 0 < ρ * (1 / (1 - d ^ 2) - 1 / (1 - (ρ * d) ^ 2)) := by
      have hden1 : 0 < 1 - d ^ 2 := by nlinarith [hd.1, hd.2, hc.2]
      have hden2 : 0 < 1 - (ρ * d) ^ 2 := by nlinarith [hd.1, hd.2, hc.2]
      refine mul_pos hρ0 ?_
      rw [sub_pos, one_div_lt_one_div hden2 hden1]
      have hρsq : ρ ^ 2 < 1 := by nlinarith
      nlinarith [sq_pos_of_pos hd.1]
    have hgc_pos : 0 < g c := by
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0, sub_zero, sub_zero] at hslope_g
      rw [eq_div_iff hc_pos.ne'] at hslope_g
      nlinarith
    have hDc_pos : 0 < ρ ^ 2 * ((Real.log (1 + c) - Real.log (1 - c)) / 2) -
        ρ * ((Real.log (1 + ρ * c) - Real.log (1 - ρ * c)) / 2) := by
      have : ρ ^ 2 * ((Real.log (1 + c) - Real.log (1 - c)) / 2) -
          ρ * ((Real.log (1 + ρ * c) - Real.log (1 - ρ * c)) / 2) = ρ * g c := by dsimp only [g]; ring
      rw [this]; exact mul_pos hρ0 hgc_pos
    have hdiff : D u - D (u / 2) > 0 := by
      rw [eq_div_iff (show u - u / 2 ≠ 0 by linarith)] at hslope
      nlinarith
    rw [phiNats_eq_half_sum (by linarith) (by linarith), phiNats_eq_half_sum (by nlinarith) (by nlinarith),
        phiNats_eq_half_sum (by linarith) hu1, phiNats_eq_half_sum (by nlinarith) (by nlinarith)]
    dsimp only [D] at hdiff; linarith
  have hstep3 := hD_mono_all u x hu0.le (by dsimp only [u]; linarith) hx1
  linarith

/-! ### 2. Theorem 7(1): Closed-Form `n`-Letter Mrs. Gerber–Fano Converse -/

private lemma prod_map_right {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (PA : ProbDist A) (PB : ProbDist B) (f : B → C) :
    PA.prod (PB.map f) = (PA.prod PB).map (Prod.map id f) := by
  classical refine probDist_ext fun ⟨a, c⟩ => ?_
  unfold ProbDist.prod ProbDist.map; dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp only [Prod.mk.injEq, true_and, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : f b = c <;> simp [h]
  · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, ha']
  · intro h; exact absurd (Finset.mem_univ _) h

set_option maxHeartbeats 800000 in
/-- **Theorem 7(1)** (`mgl_fano_converse`, Eq. (50)):
    Every operationally achievable `(R₁, R₂, D₁, D₂)` for `DSBS(p)` (`p ∈ (0, 1/2)`,
    `D₁, D₂ ∈ [0, 1/2]`) satisfies `2 r* ≤ R₁ + R₂`, where `r* ∈ [0, 1]` solves
    `r* + G(r*) = 1 - (h(D₁) + h(D₂)) / 2`.
    Moreover, `2 r* > (2 / (1 + ρ²)) * (1 - (h(D₁) + h(D₂)) / 2)` whenever `min(D₁, D₂) < 1/2`. -/
theorem mgl_fano_converse {p R₁ R₂ D₁ D₂ rStar : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hD₁0 : 0 ≤ D₁) (hD₁1 : D₁ ≤ 1 / 2) (hD₂0 : 0 ≤ D₂) (hD₂1 : D₂ ≤ 1 / 2)
    (hr0 : 0 ≤ rStar) (hr1 : rStar ≤ 1)
    (heq : rStar + mglGain p rStar = 1 - (binaryEntropy D₁ + binaryEntropy D₂) / 2)
    (hach : IsBergerTungAchievable (dsbsDist p hp0.le (by linarith)) binHamming binHamming R₁ R₂ D₁ D₂) :
    2 * rStar ≤ R₁ + R₂ ∧
    (min D₁ D₂ < 1 / 2 →
      (2 / (1 + rho p ^ 2)) * (1 - (binaryEntropy D₁ + binaryEntropy D₂) / 2) < 2 * rStar) := by
  have hρ0 : 0 < rho p := by unfold rho; linarith
  have hρ1 : rho p < 1 := by unfold rho; linarith
  -- First prove the strict dominance (second conjunct):
  have hdom : min D₁ D₂ < 1 / 2 →
      (2 / (1 + rho p ^ 2)) * (1 - (binaryEntropy D₁ + binaryEntropy D₂) / 2) < 2 * rStar := by
    intro hmin
    have hpos_rhs : 0 < 1 - (binaryEntropy D₁ + binaryEntropy D₂) / 2 := by
      have h1 : binaryEntropy D₁ ≤ 1 := binaryEntropy_le_one hD₁0 (by linarith)
      have h2 : binaryEntropy D₂ ≤ 1 := binaryEntropy_le_one hD₂0 (by linarith)
      rcases lt_or_ge D₁ (1 / 2) with h1lt | h1ge
      · have := InfoTheory.Known.Certificates.MultiterminalSourceCoding.binaryEntropy_lt_one hD₁0 h1lt
        linarith
      · have h2lt : D₂ < 1 / 2 := by
          rcases le_total D₁ D₂ with h | h
          · rw [min_eq_left h] at hmin; linarith
          · rw [min_eq_right h] at hmin; exact hmin
        have := InfoTheory.Known.Certificates.MultiterminalSourceCoding.binaryEntropy_lt_one hD₂0 h2lt
        linarith
    have hr_pos : 0 < rStar := by
      refine lt_of_le_of_ne hr0 fun h0 => ?_
      rw [← h0, zero_add, mglGain_zero hp0.le hp1.le] at heq; linarith
    have hstrict := mglGain_lt_sq_rho_mul hp0 hp1 hr_pos hr1
    rw [← heq]
    have hden : 0 < 1 + rho p ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  refine ⟨?_, hdom⟩
  -- Operational converse via `mrs_gerber_vector_cond`!
  -- Show `2 * rStar ≤ R₁ + R₂ + ζ`? Better: show for every `ε > 0`,
  -- `1 - (h(min(1/2, D₁ + ε)) + h(min(1/2, D₂ + ε))) / 2 ≤ ((R₁ + R₂)/2 + ε) + G((R₁ + R₂)/2 + ε)` (if `(R₁ + R₂)/2 + ε ≤ 1`)!
  -- Actually if `R₁ + R₂ ≥ 2`, then `2 * rStar ≤ 2 ≤ R₁ + R₂` trivially!
  rcases le_total 2 (R₁ + R₂) with hbig | hsmall
  · linarith
  -- Now `R₁ + R₂ ≤ 2`. For every `ε ∈ (0, 1)`, pick `n ≥ max N 1` and apply `mrs_gerber_vector_cond`!
  obtain ⟨hR₁, hR₂, hcode⟩ := hach
  have hstep : ∀ ε > 0,
      1 - (binaryEntropy (min (1 / 2) (D₁ + ε)) + binaryEntropy (min (1 / 2) (D₂ + ε))) / 2 ≤
        min 1 ((R₁ + R₂ + 2 * ε) / 2) + mglGain p (min 1 ((R₁ + R₂ + 2 * ε) / 2)) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hcode ε hε
    set n := max N 1
    have hn : 0 < n := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨enc₁, enc₂, dec₁, dec₂, havg1, havg2⟩ := hN n (le_max_left _ _)
    let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₁ + ε))))
    let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₂ + ε))))
    have hM₁ : 0 < M₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hM₂ : 0 < M₂ := lt_of_lt_of_le one_pos (le_max_left _ _)
    haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
    haveI : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
    let Qn := blockCodeDist hp0.le (by linarith) enc₁ enc₂
    -- Define `r₁ = I(X₁^n; M₁)/n`, `r₂ = I(X₂^n; M₂)/n`, `i = I(M₁; M₂)/n`, `S = r₁ + r₂ - i`
    let r₁ := mutualInfo (Qn.map (fun t => (t.1, t.2.2.1))) / (n : ℝ)
    let r₂ := mutualInfo (Qn.map (fun t => (t.2.1, t.2.2.2))) / (n : ℝ)
    let ii := mutualInfo (Qn.map (fun t => (t.2.2.1, t.2.2.2))) / (n : ℝ)
    let S := r₁ + r₂ - ii
    -- 1. `S = H(M₁, M₂) / n ≤ R₁ + R₂ + 2 ε` (since `M_j` is a deterministic function of `X_j^n`)!
    have hS_eq : S = shannonEntropy (Qn.map (fun t => t.2.2)) / (n : ℝ) := by
      -- `I(X₁^n; M₁) = H(M₁)` and `I(X₂^n; M₂) = H(M₂)` since `M_j = enc_j(X_j^n)`!
      have hI1 : mutualInfo (Qn.map (fun t => (t.1, t.2.2.1))) = shannonEntropy (Qn.map (fun t => t.2.2.1)) := by
        unfold mutualInfo
        have h1 : Qn.map (fun t => (t.1, t.2.2.1)) = (Qn.map (fun t => t.1)).map (fun x => (x, enc₁ x)) := by
          dsimp only [Qn, blockCodeDist]; rw [map_comp_eq, map_comp_eq, map_comp_eq]; rfl
        have h2 : (Qn.map (fun t => (t.1, t.2.2.1))).fst = Qn.map (fun t => t.1) := by
          rw [← map_fst_eq_fst, map_comp_eq]; rfl
        have h3 : (Qn.map (fun t => (t.1, t.2.2.1))).snd = Qn.map (fun t => t.2.2.1) := by
          rw [← map_snd_eq_snd, map_comp_eq]; rfl
        have hinj : Function.Injective (fun x : Fin n → Bool => (x, enc₁ x)) := fun a b h => (Prod.mk.inj h).1
        rw [h2, h3, h1, shannonEntropy_map_of_injective _ hinj _]; ring
      have hI2 : mutualInfo (Qn.map (fun t => (t.2.1, t.2.2.2))) = shannonEntropy (Qn.map (fun t => t.2.2.2)) := by
        unfold mutualInfo
        have h1 : Qn.map (fun t => (t.2.1, t.2.2.2)) = (Qn.map (fun t => t.2.1)).map (fun x => (x, enc₂ x)) := by
          dsimp only [Qn, blockCodeDist]; rw [map_comp_eq, map_comp_eq, map_comp_eq]; rfl
        have h2 : (Qn.map (fun t => (t.2.1, t.2.2.2))).fst = Qn.map (fun t => t.2.1) := by
          rw [← map_fst_eq_fst, map_comp_eq]; rfl
        have h3 : (Qn.map (fun t => (t.2.1, t.2.2.2))).snd = Qn.map (fun t => t.2.2.2) := by
          rw [← map_snd_eq_snd, map_comp_eq]; rfl
        have hinj : Function.Injective (fun x : Fin n → Bool => (x, enc₂ x)) := fun a b h => (Prod.mk.inj h).1
        rw [h2, h3, h1, shannonEntropy_map_of_injective _ hinj _]; ring
      dsimp only [S, r₁, r₂, ii]; rw [hI1, hI2]
      unfold mutualInfo
      have hf : (Qn.map (fun t => (t.2.2.1, t.2.2.2))).fst = Qn.map (fun t => t.2.2.1) := by
        rw [← map_fst_eq_fst, map_comp_eq]; rfl
      have hs : (Qn.map (fun t => (t.2.2.1, t.2.2.2))).snd = Qn.map (fun t => t.2.2.2) := by
        rw [← map_snd_eq_snd, map_comp_eq]; rfl
      rw [hf, hs]; ring
    have hS_le : S ≤ R₁ + R₂ + 2 * ε := by
      rw [hS_eq]
      have hcard : shannonEntropy (Qn.map (fun t => t.2.2)) ≤ log2 (M₁ : ℝ) + log2 (M₂ : ℝ) := by
        have h := shannonEntropy_le_log2_card (Qn.map (fun t => t.2.2))
        simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
        unfold log2 at h ⊢
        rw [Real.log_mul (Nat.cast_pos.mpr hM₁).ne' (Nat.cast_pos.mpr hM₂).ne', add_div] at h; exact h
      have hlogM : ∀ (R : ℝ), 0 ≤ R →
          log2 ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R + ε)))) : ℕ) : ℝ) ≤ (n : ℝ) * (R + ε) := by
        intro R hR
        have hle := InfoTheory.Known.Certificates.MultiterminalSourceCoding.natMaxFloor_rpow_le (n := n) (r := R + ε) (by linarith)
        have hpos : (0 : ℝ) < (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R + ε)))) : ℕ) :=
          Nat.cast_pos.mpr (lt_of_lt_of_le one_pos (le_max_left _ _))
        unfold log2; rw [div_le_iff₀ (Real.log_pos one_lt_two)]
        calc Real.log _ ≤ Real.log ((2 : ℝ) ^ ((n : ℝ) * (R + ε))) := Real.log_le_log hpos hle
          _ = (n : ℝ) * (R + ε) * Real.log 2 := Real.log_rpow (by norm_num) _
      rw [div_le_iff₀ hn_pos]
      linarith [hlogM R₁ hR₁, hlogM R₂ hR₂]
    -- 2. Bounds `0 ≤ r₁ ≤ 1`, `0 ≤ r₂ ≤ 1`, `0 ≤ ii`, `0 ≤ S`:
    have hH_X1 : shannonEntropy (Qn.map (fun t => t.1)) = (n : ℝ) := by
      have h1 : Qn.map (fun t => t.1) = iidDist (ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num)) n := by
        dsimp only [Qn, blockCodeDist]; rw [map_comp_eq]
        refine probDist_ext fun x => ?_
        classical unfold ProbDist.map iidDist; dsimp only [Function.comp_apply]
        -- Sum over `y : Fin n → Bool` of `∏ P(x i, y i) = ∏ (1/2)`
        let e : (Fin n → Bool × Bool) ≃ ((Fin n → Bool) × (Fin n → Bool)) :=
          ⟨fun z => (fun i => (z i).1, fun i => (z i).2), fun p i => (p.1 i, p.2 i),
           fun _ => rfl, fun ⟨_, _⟩ => rfl⟩
        trans (∑ q : (Fin n → Bool) × (Fin n → Bool), if q.1 = x then ∏ i : Fin n, (dsbsDist p hp0.le (by linarith)).pmf (q.1 i, q.2 i) else 0)
        · exact Fintype.sum_equiv e _ _ (fun _ => by simp only [e]; congr 1)
        rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
        · dsimp only; simp only [↓reduceIte]
          rw [← Fintype.prod_sum (fun i b => (dsbsDist p hp0.le (by linarith)).pmf (x i, b))]
          refine Finset.prod_congr rfl fun i _ => ?_
          cases x i <;> simp [dsbsDist, ProbDist.bernoulli] <;> ring
        · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [hx']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, shannonEntropy_iidDist, shannonEntropy_bernoulli, binaryEntropy_half, mul_one]
    have hH_X2 : shannonEntropy (Qn.map (fun t => t.2.1)) = (n : ℝ) := by
      have h1 : Qn.map (fun t => t.2.1) = iidDist (ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num)) n := by
        dsimp only [Qn, blockCodeDist]; rw [map_comp_eq]
        refine probDist_ext fun y => ?_
        classical unfold ProbDist.map iidDist; dsimp only [Function.comp_apply]
        let e : (Fin n → Bool × Bool) ≃ ((Fin n → Bool) × (Fin n → Bool)) :=
          ⟨fun z => (fun i => (z i).1, fun i => (z i).2), fun p i => (p.1 i, p.2 i),
           fun _ => rfl, fun ⟨_, _⟩ => rfl⟩
        trans (∑ q : (Fin n → Bool) × (Fin n → Bool), if q.2 = y then ∏ i : Fin n, (dsbsDist p hp0.le (by linarith)).pmf (q.1 i, q.2 i) else 0)
        · exact Fintype.sum_equiv e _ _ (fun _ => by simp only [e]; congr 1)
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single y]
        · dsimp only; simp only [↓reduceIte]
          rw [← Fintype.prod_sum (fun i b => (dsbsDist p hp0.le (by linarith)).pmf (b, y i))]
          refine Finset.prod_congr rfl fun i _ => ?_
          cases y i <;> simp [dsbsDist, ProbDist.bernoulli] <;> ring
        · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [hy']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, shannonEntropy_iidDist, shannonEntropy_bernoulli, binaryEntropy_half, mul_one]
    have hr1_mem : r₁ ∈ Icc (0 : ℝ) 1 := by
      dsimp only [r₁]
      refine ⟨div_nonneg (mutualInfo_nonneg _) hn_pos.le, (div_le_one hn_pos).mpr ?_⟩
      have h := mutualInfo_le_entropy_fst (Qn.map (fun t => (t.1, t.2.2.1)))
      have hf : (Qn.map (fun t => (t.1, t.2.2.1))).fst = Qn.map (fun t => t.1) := by rw [← map_fst_eq_fst, map_comp_eq]; rfl
      rwa [hf, hH_X1] at h
    have hr2_mem : r₂ ∈ Icc (0 : ℝ) 1 := by
      dsimp only [r₂]
      refine ⟨div_nonneg (mutualInfo_nonneg _) hn_pos.le, (div_le_one hn_pos).mpr ?_⟩
      have h := mutualInfo_le_entropy_fst (Qn.map (fun t => (t.2.1, t.2.2.2)))
      have hf : (Qn.map (fun t => (t.2.1, t.2.2.2))).fst = Qn.map (fun t => t.2.1) := by rw [← map_fst_eq_fst, map_comp_eq]; rfl
      rwa [hf, hH_X2] at h
    have hii_nn : 0 ≤ ii := div_nonneg (mutualInfo_nonneg _) hn_pos.le
    have hS_nn : 0 ≤ S := by rw [hS_eq]; exact div_nonneg (shannonEntropy_nonneg _) hn_pos.le
    -- 3. Fano lower bounds: `1 - h(min(1/2, D_j + ε)) ≤ I(X_j^n; M₁, M₂) / n`
    have hfano1 : 1 - binaryEntropy (min (1 / 2) (D₁ + ε)) ≤ mutualInfo (Qn.map (fun t => (t.1, t.2.2))) / (n : ℝ) := by
      have hmi : mutualInfo (Qn.map (fun t => (t.1, t.2.2))) = (n : ℝ) - condEntropy (Qn.map (fun t => (t.1, t.2.2))) := by
        unfold mutualInfo condEntropy
        have hf : (Qn.map (fun t => (t.1, t.2.2))).fst = Qn.map (fun t => t.1) := by rw [← map_fst_eq_fst, map_comp_eq]; rfl
        rw [hf, hH_X1]; ring
      rw [hmi, sub_div, div_self hn_pos.ne']
      set Qim := timeIndexMessageDist hp0.le (by linarith) hn enc₁ enc₂
      set P₁ := Qim.map (fun t => (t.1, t.2.2))
      have hce_le : condEntropy (Qn.map (fun t => (t.1, t.2.2))) / (n : ℝ) ≤ condEntropy P₁ := by
        have h1 := condEntropy_vec_le_sum n (Qn.map (fun t => (t.1, t.2.2)))
        have h2 := condEntropy_timeIndex_eq_avg hn (Qn.map (fun t => (t.1, t.2.2)))
        have hP1_eq : P₁ = (ProbDist.uniform (α := Fin n) |>.prod (Qn.map (fun t => (t.1, t.2.2)))).map
            fun t => (t.2.1 t.1, (t.1, t.2.2)) := by
          dsimp only [P₁, Qim, timeIndexMessageDist, Qn, blockCodeDist]
          rw [map_comp_eq, map_comp_eq, prod_map_right, map_comp_eq]; rfl
        rw [hP1_eq, h2, one_div, inv_mul_eq_div]; exact div_le_div_of_nonneg_right h1 hn_pos.le
      have hdist1 : expectedMapErr P₁ ≤ D₁ + ε := by
        have hdec := expectedMapErr_le_decoder P₁ (fun im => dec₁ im.2 im.1)
        have heq : (∑ xu : Bool × (Fin n × Fin M₁ × Fin M₂), P₁.pmf xu * binHamming.dist xu.1 (dec₁ xu.2.2 xu.2.1)) =
            ∑ x : Fin n → Bool × Bool, (∏ i : Fin n, (dsbsDist p hp0.le (by linarith)).pmf (x i)) *
              ((1 / (n : ℝ)) * ∑ i : Fin n, binHamming.dist (x i).1
                (dec₁ (enc₁ (fun j => (x j).1), enc₂ (fun j => (x j).2)) i)) := by
          dsimp only [P₁, Qim, timeIndexMessageDist]; rw [map_comp_eq, ← sum_pmf_mul_comp, Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [ProbDist.prod, ProbDist.uniform, iidDist, Fintype.card_fin, Finset.mul_sum, Function.comp_apply]
          refine Finset.sum_congr rfl fun i _ => by ring
        have havg1' : ∑ x : Fin n → Bool × Bool, (∏ i : Fin n, (dsbsDist p hp0.le (by linarith)).pmf (x i)) *
            ((1 / (n : ℝ)) * ∑ i : Fin n, binHamming.dist (x i).1
              (dec₁ (enc₁ (fun j => (x j).1), enc₂ (fun j => (x j).2)) i)) ≤ D₁ + ε := havg1
        linarith
      have hfb := binaryEntropy_sub_condEntropy_ge_sizeBiasedKL P₁
      have hmono := binaryEntropy_strictMonoOn.monotoneOn
        ⟨(expectedMapErr_mem_Icc P₁).1, (expectedMapErr_mem_Icc P₁).2⟩
        ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩
        (le_min (expectedMapErr_mem_Icc P₁).2 hdist1)
      linarith [sizeBiasedKL_nonneg P₁]
    have hfano2 : 1 - binaryEntropy (min (1 / 2) (D₂ + ε)) ≤ mutualInfo (Qn.map (fun t => (t.2.1, t.2.2))) / (n : ℝ) := by
      have hmi : mutualInfo (Qn.map (fun t => (t.2.1, t.2.2))) = (n : ℝ) - condEntropy (Qn.map (fun t => (t.2.1, t.2.2))) := by
        unfold mutualInfo condEntropy
        have hf : (Qn.map (fun t => (t.2.1, t.2.2))).fst = Qn.map (fun t => t.2.1) := by rw [← map_fst_eq_fst, map_comp_eq]; rfl
        rw [hf, hH_X2]; ring
      rw [hmi, sub_div, div_self hn_pos.ne']
      set Qim := timeIndexMessageDist hp0.le (by linarith) hn enc₁ enc₂
      set P₂ := Qim.map (fun t => (t.2.1, t.2.2))
      have hce_le : condEntropy (Qn.map (fun t => (t.2.1, t.2.2))) / (n : ℝ) ≤ condEntropy P₂ := by
        have h1 := condEntropy_vec_le_sum n (Qn.map (fun t => (t.2.1, t.2.2)))
        have h2 := condEntropy_timeIndex_eq_avg hn (Qn.map (fun t => (t.2.1, t.2.2)))
        have hP2_eq : P₂ = (ProbDist.uniform (α := Fin n) |>.prod (Qn.map (fun t => (t.2.1, t.2.2)))).map
            fun t => (t.2.1 t.1, (t.1, t.2.2)) := by
          dsimp only [P₂, Qim, timeIndexMessageDist, Qn, blockCodeDist]
          rw [map_comp_eq, map_comp_eq, prod_map_right, map_comp_eq]; rfl
        rw [hP2_eq, h2, one_div, inv_mul_eq_div]; exact div_le_div_of_nonneg_right h1 hn_pos.le
      have hdist2 : expectedMapErr P₂ ≤ D₂ + ε := by
        have hdec := expectedMapErr_le_decoder P₂ (fun im => dec₂ im.2 im.1)
        have heq : (∑ xu : Bool × (Fin n × Fin M₁ × Fin M₂), P₂.pmf xu * binHamming.dist xu.1 (dec₂ xu.2.2 xu.2.1)) =
            ∑ x : Fin n → Bool × Bool, (∏ i : Fin n, (dsbsDist p hp0.le (by linarith)).pmf (x i)) *
              ((1 / (n : ℝ)) * ∑ i : Fin n, binHamming.dist (x i).2
                (dec₂ (enc₁ (fun j => (x j).1), enc₂ (fun j => (x j).2)) i)) := by
          dsimp only [P₂, Qim, timeIndexMessageDist]; rw [map_comp_eq, ← sum_pmf_mul_comp, Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [ProbDist.prod, ProbDist.uniform, iidDist, Fintype.card_fin, Finset.mul_sum, Function.comp_apply]
          refine Finset.sum_congr rfl fun i _ => by ring
        have havg2' : ∑ x : Fin n → Bool × Bool, (∏ i : Fin n, (dsbsDist p hp0.le (by linarith)).pmf (x i)) *
            ((1 / (n : ℝ)) * ∑ i : Fin n, binHamming.dist (x i).2
              (dec₂ (enc₁ (fun j => (x j).1), enc₂ (fun j => (x j).2)) i)) ≤ D₂ + ε := havg2
        linarith
      have hfb := binaryEntropy_sub_condEntropy_ge_sizeBiasedKL P₂
      have hmono := binaryEntropy_strictMonoOn.monotoneOn
        ⟨(expectedMapErr_mem_Icc P₂).1, (expectedMapErr_mem_Icc P₂).2⟩
        ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩
        (le_min (expectedMapErr_mem_Icc P₂).2 hdist2)
      linarith [sizeBiasedKL_nonneg P₂]
    -- 4. Chain rule `I(X₁^n; M₁, M₂) = I(X₁^n; M₁) + I(X₁^n; M₂) - I(M₁; M₂)` (since `M₁ = enc₁(X₁^n)`):
    have hchain1 : mutualInfo (Qn.map (fun t => (t.1, t.2.2))) =
        mutualInfo (Qn.map (fun t => (t.1, t.2.2.1))) +
        mutualInfo (Qn.map (fun t => (t.1, t.2.2.2))) -
        mutualInfo (Qn.map (fun t => (t.2.2.1, t.2.2.2))) := by
      -- Since `M₁ = enc₁(X₁^n)`, `H(X₁^n, M₁, M₂) = H(X₁^n, M₂)` and `H(X₁^n, M₁) = H(X₁^n)`!
      have hdet1 : shannonEntropy (Qn.map (fun t => (t.1, t.2.2))) = shannonEntropy (Qn.map (fun t => (t.1, t.2.2.2))) := by
        have h1 : Qn.map (fun t => (t.1, t.2.2)) = (Qn.map (fun t => (t.1, t.2.2.2))).map (fun p => (p.1, (enc₁ p.1, p.2))) := by
          dsimp only [Qn, blockCodeDist]; rw [map_comp_eq, map_comp_eq, map_comp_eq]; rfl
        have hinj : Function.Injective (fun p : (Fin n → Bool) × Fin M₂ => (p.1, (enc₁ p.1, p.2))) := fun a b h => by
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2
        rw [h1, shannonEntropy_map_of_injective _ hinj _]
      have hdet2 : shannonEntropy (Qn.map (fun t => (t.1, t.2.2.1))) = shannonEntropy (Qn.map (fun t => t.1)) := by
        have h1 : Qn.map (fun t => (t.1, t.2.2.1)) = (Qn.map (fun t => t.1)).map (fun x => (x, enc₁ x)) := by
          dsimp only [Qn, blockCodeDist]; rw [map_comp_eq, map_comp_eq, map_comp_eq]; rfl
        have hinj : Function.Injective (fun x : Fin n → Bool => (x, enc₁ x)) := fun a b h => (Prod.mk.inj h).1
        rw [h1, shannonEntropy_map_of_injective _ hinj _]
      unfold mutualInfo
      simp only [← map_fst_eq_fst, ← map_snd_eq_snd, map_comp_eq]
      change shannonEntropy (Qn.map (fun t => t.1)) + shannonEntropy (Qn.map (fun t => t.2.2)) -
          shannonEntropy (Qn.map (fun t => (t.1, t.2.2))) =
        (shannonEntropy (Qn.map (fun t => t.1)) + shannonEntropy (Qn.map (fun t => t.2.2.1)) -
          shannonEntropy (Qn.map (fun t => (t.1, t.2.2.1)))) +
        (shannonEntropy (Qn.map (fun t => t.1)) + shannonEntropy (Qn.map (fun t => t.2.2.2)) -
          shannonEntropy (Qn.map (fun t => (t.1, t.2.2.2)))) -
        (shannonEntropy (Qn.map (fun t => t.2.2.1)) + shannonEntropy (Qn.map (fun t => t.2.2.2)) -
          shannonEntropy (Qn.map (fun t => (t.2.2.1, t.2.2.2))))
      rw [hdet1, hdet2]; ring
    have hchain2 : mutualInfo (Qn.map (fun t => (t.2.1, t.2.2))) =
        mutualInfo (Qn.map (fun t => (t.2.1, t.2.2.2))) +
        mutualInfo (Qn.map (fun t => (t.2.1, t.2.2.1))) -
        mutualInfo (Qn.map (fun t => (t.2.2.1, t.2.2.2))) := by
      have hdet1 : shannonEntropy (Qn.map (fun t => (t.2.1, t.2.2))) = shannonEntropy (Qn.map (fun t => (t.2.1, t.2.2.1))) := by
        have h1 : Qn.map (fun t => (t.2.1, t.2.2)) = (Qn.map (fun t => (t.2.1, t.2.2.1))).map (fun p => (p.1, (p.2, enc₂ p.1))) := by
          dsimp only [Qn, blockCodeDist]; rw [map_comp_eq, map_comp_eq, map_comp_eq]; rfl
        have hinj : Function.Injective (fun p : (Fin n → Bool) × Fin M₁ => (p.1, (p.2, enc₂ p.1))) := fun a b h => by
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1
        rw [h1, shannonEntropy_map_of_injective _ hinj _]
      have hdet2 : shannonEntropy (Qn.map (fun t => (t.2.1, t.2.2.2))) = shannonEntropy (Qn.map (fun t => t.2.1)) := by
        have h1 : Qn.map (fun t => (t.2.1, t.2.2.2)) = (Qn.map (fun t => t.2.1)).map (fun x => (x, enc₂ x)) := by
          dsimp only [Qn, blockCodeDist]; rw [map_comp_eq, map_comp_eq, map_comp_eq]; rfl
        have hinj : Function.Injective (fun x : Fin n → Bool => (x, enc₂ x)) := fun a b h => (Prod.mk.inj h).1
        rw [h1, shannonEntropy_map_of_injective _ hinj _]
      unfold mutualInfo
      simp only [← map_fst_eq_fst, ← map_snd_eq_snd, map_comp_eq]
      change shannonEntropy (Qn.map (fun t => t.2.1)) + shannonEntropy (Qn.map (fun t => t.2.2)) -
          shannonEntropy (Qn.map (fun t => (t.2.1, t.2.2))) =
        (shannonEntropy (Qn.map (fun t => t.2.1)) + shannonEntropy (Qn.map (fun t => t.2.2.2)) -
          shannonEntropy (Qn.map (fun t => (t.2.1, t.2.2.2)))) +
        (shannonEntropy (Qn.map (fun t => t.2.1)) + shannonEntropy (Qn.map (fun t => t.2.2.1)) -
          shannonEntropy (Qn.map (fun t => (t.2.1, t.2.2.1)))) -
        (shannonEntropy (Qn.map (fun t => t.2.2.1)) + shannonEntropy (Qn.map (fun t => t.2.2.2)) -
          shannonEntropy (Qn.map (fun t => (t.2.2.1, t.2.2.2))))
      rw [hdet1, hdet2]; ring
    -- 5. Vector Mrs. Gerber's Lemma (`mrs_gerber_vector_cond`):
    -- `I(X₁^n; M₂) / n ≤ mglGain p r₂` and `I(X₂^n; M₁) / n ≤ mglGain p r₁`!
    have hmgl1 : mutualInfo (Qn.map (fun t => (t.1, t.2.2.2))) / (n : ℝ) ≤ mglGain p r₂ := by
      have hpass : Qn.map (fun t => (t.1, t.2.2.2)) =
          passFirstThrough ((bsc p hp0.le (by linarith)).power n) (Qn.map (fun t => (t.2.1, t.2.2.2))) := by
        refine probDist_ext fun ⟨x₁, m₂⟩ => ?_
        classical dsimp only [Qn, blockCodeDist, passFirstThrough, DMC.power, bsc]; rw [map_comp_eq, map_comp_eq]
        unfold ProbDist.map iidDist; dsimp only [Function.comp_apply]
        let e : (Fin n → Bool × Bool) ≃ ((Fin n → Bool) × (Fin n → Bool)) :=
          ⟨fun z => (fun i => (z i).1, fun i => (z i).2), fun p i => (p.1 i, p.2 i),
           fun _ => rfl, fun ⟨_, _⟩ => rfl⟩
        trans (∑ q : (Fin n → Bool) × (Fin n → Bool), if (q.1, enc₂ q.2) = (x₁, m₂) then ∏ i : Fin n, (dsbsDist p hp0.le (by linarith)).pmf (q.1 i, q.2 i) else 0)
        · exact Fintype.sum_equiv e _ _ (fun _ => by simp only [e]; congr 1)
        rw [Fintype.sum_prod_type, Finset.sum_eq_single x₁]
        · refine Finset.sum_congr rfl fun x₂ _ => ?_
          dsimp only
          have hinner : (∑ z : Fin n → Bool × Bool, if (fun i => (z i).2, enc₂ (fun i => (z i).2)) = (x₂, m₂) then
              ∏ i : Fin n, (dsbsDist p hp0.le (by linarith)).pmf (z i) else 0) =
              if enc₂ x₂ = m₂ then (1 / 2 : ℝ) ^ n else 0 := by
            trans (∑ q : (Fin n → Bool) × (Fin n → Bool), if (q.2, enc₂ q.2) = (x₂, m₂) then ∏ i : Fin n, (dsbsDist p hp0.le (by linarith)).pmf (q.1 i, q.2 i) else 0)
            · exact Fintype.sum_equiv e _ _ (fun _ => by simp only [e]; congr 1)
            rw [Fintype.sum_prod_type_right, Finset.sum_eq_single x₂]
            · dsimp only
              by_cases hm : enc₂ x₂ = m₂
              · simp only [hm, ↓reduceIte]
                rw [← Fintype.prod_sum (fun i b => (dsbsDist p hp0.le (by linarith)).pmf (b, x₂ i))]
                have : ∀ i : Fin n, ∑ b : Bool, (dsbsDist p hp0.le (by linarith)).pmf (b, x₂ i) = 1 / 2 := fun i => by
                  cases x₂ i <;> simp [dsbsDist] <;> ring
                simp_rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              · simp [Prod.mk.injEq, hm]
            · intro y₂ _ hy₂; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy₂]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hinner' : (∑ a : Fin n → Bool × Bool, if (fun i => (a i).2, enc₂ (fun i => (a i).2)) = (x₂, m₂) then
              ∏ i : Fin n, (dsbsDist p hp0.le (by linarith)).pmf (a i) else 0) =
              if enc₂ x₂ = m₂ then (1 / 2 : ℝ) ^ n else 0 := hinner
          convert_to (if (x₁, enc₂ x₂) = (x₁, m₂) then ∏ i : Fin n, (dsbsDist p hp0.le (by linarith)).pmf (x₁ i, x₂ i) else 0) =
              (if enc₂ x₂ = m₂ then (1 / 2 : ℝ) ^ n else 0) * ∏ i : Fin n, if x₂ i = x₁ i then 1 - p else p
          · rw [← hinner']; congr 2; ext a; congr 1
          by_cases hm : enc₂ x₂ = m₂
          · simp only [hm, Prod.mk.injEq, and_self, ↓reduceIte]
            rw [show (1 / 2 : ℝ) ^ n = ∏ _i : Fin n, (1 / 2 : ℝ) by simp, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            cases x₁ i <;> cases x₂ i <;> simp [dsbsDist] <;> ring
          · simp [Prod.mk.injEq, hm]
        · intro y₁ _ hy₁; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hvec := mrs_gerber_vector_cond n hn (Qn.map (fun t => (t.2.1, t.2.2.2))) hp0.le hp1.le
      rw [← hpass] at hvec
      have hce_r2 : condEntropy (Qn.map (fun t => (t.2.1, t.2.2.2))) / (n : ℝ) = 1 - r₂ := by
        dsimp only [r₂]; unfold mutualInfo condEntropy
        have hf : (Qn.map (fun t => (t.2.1, t.2.2.2))).fst = Qn.map (fun t => t.2.1) := by rw [← map_fst_eq_fst, map_comp_eq]; rfl
        rw [hf, hH_X2]; field_simp [hn_pos.ne']; ring
      rw [hce_r2] at hvec
      have hmi : mutualInfo (Qn.map (fun t => (t.1, t.2.2.2))) = (n : ℝ) - condEntropy (Qn.map (fun t => (t.1, t.2.2.2))) := by
        unfold mutualInfo condEntropy
        have hf : (Qn.map (fun t => (t.1, t.2.2.2))).fst = Qn.map (fun t => t.1) := by rw [← map_fst_eq_fst, map_comp_eq]; rfl
        rw [hf, hH_X1]; ring
      rw [hmi, sub_div, div_self hn_pos.ne']
      unfold mglGain; rw [binaryConv_comm]
      have : binaryEntropy (binaryConv (invBinaryEntropy (1 - r₂)) p) ≤ condEntropy (Qn.map (fun t => (t.1, t.2.2.2))) / (n : ℝ) :=
        (le_div_iff₀ hn_pos).mpr (by linarith)
      linarith
    have hmgl2 : mutualInfo (Qn.map (fun t => (t.2.1, t.2.2.1))) / (n : ℝ) ≤ mglGain p r₁ := by
      have hpass : Qn.map (fun t => (t.2.1, t.2.2.1)) =
          passFirstThrough ((bsc p hp0.le (by linarith)).power n) (Qn.map (fun t => (t.1, t.2.2.1))) := by
        refine probDist_ext fun ⟨x₂, m₁⟩ => ?_
        classical dsimp only [Qn, blockCodeDist, passFirstThrough, DMC.power, bsc]; rw [map_comp_eq, map_comp_eq]
        unfold ProbDist.map iidDist; dsimp only [Function.comp_apply]
        let e : (Fin n → Bool × Bool) ≃ ((Fin n → Bool) × (Fin n → Bool)) :=
          ⟨fun z => (fun i => (z i).1, fun i => (z i).2), fun p i => (p.1 i, p.2 i),
           fun _ => rfl, fun ⟨_, _⟩ => rfl⟩
        trans (∑ q : (Fin n → Bool) × (Fin n → Bool), if (q.2, enc₁ q.1) = (x₂, m₁) then ∏ i : Fin n, (dsbsDist p hp0.le (by linarith)).pmf (q.1 i, q.2 i) else 0)
        · exact Fintype.sum_equiv e _ _ (fun _ => by simp only [e]; congr 1)
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single x₂]
        · refine Finset.sum_congr rfl fun x₁ _ => ?_
          dsimp only
          have hinner : (∑ z : Fin n → Bool × Bool, if (fun i => (z i).1, enc₁ (fun i => (z i).1)) = (x₁, m₁) then
              ∏ i : Fin n, (dsbsDist p hp0.le (by linarith)).pmf (z i) else 0) =
              if enc₁ x₁ = m₁ then (1 / 2 : ℝ) ^ n else 0 := by
            trans (∑ q : (Fin n → Bool) × (Fin n → Bool), if (q.1, enc₁ q.1) = (x₁, m₁) then ∏ i : Fin n, (dsbsDist p hp0.le (by linarith)).pmf (q.1 i, q.2 i) else 0)
            · exact Fintype.sum_equiv e _ _ (fun _ => by simp only [e]; congr 1)
            rw [Fintype.sum_prod_type, Finset.sum_eq_single x₁]
            · dsimp only
              by_cases hm : enc₁ x₁ = m₁
              · simp only [hm, ↓reduceIte]
                rw [← Fintype.prod_sum (fun i b => (dsbsDist p hp0.le (by linarith)).pmf (x₁ i, b))]
                have : ∀ i : Fin n, ∑ b : Bool, (dsbsDist p hp0.le (by linarith)).pmf (x₁ i, b) = 1 / 2 := fun i => by
                  cases x₁ i <;> simp [dsbsDist] <;> ring
                simp_rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              · simp [Prod.mk.injEq, hm]
            · intro y₁ _ hy₁; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy₁]
            · intro h; exact absurd (Finset.mem_univ _) h
          convert_to (if (x₂, enc₁ x₁) = (x₂, m₁) then ∏ i : Fin n, (dsbsDist p hp0.le (by linarith)).pmf (x₁ i, x₂ i) else 0) =
              (if enc₁ x₁ = m₁ then (1 / 2 : ℝ) ^ n else 0) * ∏ i : Fin n, if x₁ i = x₂ i then 1 - p else p
          · rw [← hinner]; congr 2; ext a; congr 1
          by_cases hm : enc₁ x₁ = m₁
          · simp only [hm, Prod.mk.injEq, and_self, ↓reduceIte]
            rw [show (1 / 2 : ℝ) ^ n = ∏ _i : Fin n, (1 / 2 : ℝ) by simp, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            cases x₁ i <;> cases x₂ i <;> simp [dsbsDist] <;> ring
          · simp [Prod.mk.injEq, hm]
        · intro y₂ _ hy₂; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hvec := mrs_gerber_vector_cond n hn (Qn.map (fun t => (t.1, t.2.2.1))) hp0.le hp1.le
      rw [← hpass] at hvec
      have hce_r1 : condEntropy (Qn.map (fun t => (t.1, t.2.2.1))) / (n : ℝ) = 1 - r₁ := by
        dsimp only [r₁]; unfold mutualInfo condEntropy
        have hf : (Qn.map (fun t => (t.1, t.2.2.1))).fst = Qn.map (fun t => t.1) := by rw [← map_fst_eq_fst, map_comp_eq]; rfl
        rw [hf, hH_X1]; field_simp [hn_pos.ne']; ring
      rw [hce_r1] at hvec
      have hmi : mutualInfo (Qn.map (fun t => (t.2.1, t.2.2.1))) = (n : ℝ) - condEntropy (Qn.map (fun t => (t.2.1, t.2.2.1))) := by
        unfold mutualInfo condEntropy
        have hf : (Qn.map (fun t => (t.2.1, t.2.2.1))).fst = Qn.map (fun t => t.2.1) := by rw [← map_fst_eq_fst, map_comp_eq]; rfl
        rw [hf, hH_X2]; ring
      rw [hmi, sub_div, div_self hn_pos.ne']
      unfold mglGain; rw [binaryConv_comm]
      have : binaryEntropy (binaryConv (invBinaryEntropy (1 - r₁)) p) ≤ condEntropy (Qn.map (fun t => (t.2.1, t.2.2.1))) / (n : ℝ) :=
        (le_div_iff₀ hn_pos).mpr (by linarith)
      linarith
    -- 6. Combine with concavity of `mglGain` and `G(b) - G(a) ≤ ρ² (b - a) ≤ b - a`!
    have havg_c : 1 - (binaryEntropy (min (1 / 2) (D₁ + ε)) + binaryEntropy (min (1 / 2) (D₂ + ε))) / 2 ≤
        S / 2 + mglGain p ((S + ii) / 2) - ii / 2 := by
      have h1 : 1 - binaryEntropy (min (1 / 2) (D₁ + ε)) ≤ r₁ + mglGain p r₂ - ii := by
        rw [hchain1, sub_div, add_div] at hfano1; dsimp only [r₁, ii]; linarith
      have h2 : 1 - binaryEntropy (min (1 / 2) (D₂ + ε)) ≤ r₂ + mglGain p r₁ - ii := by
        rw [hchain2, sub_div, add_div] at hfano2; dsimp only [r₂, ii]; linarith
      have hconc := (concaveOn_mglGain hp0.le hp1.le).2 hr1_mem hr2_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconc
      have hmid_eq : (1 / 2 : ℝ) * r₁ + (1 / 2 : ℝ) * r₂ = (S + ii) / 2 := by dsimp only [S]; ring
      rw [hmid_eq] at hconc
      dsimp only [S] at hconc ⊢; linarith
    -- Show `mglGain p ((S + ii)/2) - ii/2 ≤ mglGain p (S/2)` using concavity of `mglGain` and `G(r) ≤ ρ² r`!
    have hS2_mem : S / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hr1_mem.2, hr2_mem.2]⟩
    have hSi2_mem : (S + ii) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by dsimp only [S]; linarith [hr1_mem.2, hr2_mem.2]⟩
    have hdrop_i : mglGain p ((S + ii) / 2) - ii / 2 ≤ mglGain p (S / 2) := by
      rcases hii_nn.eq_or_lt with hi0 | hipos
      · rw [← hi0]; simp
      -- By concavity on `[0, (S+i)/2]`, `(G((S+i)/2) - G(S/2)) / (i/2) ≤ G((S+i)/2) / ((S+i)/2) ≤ ρ² ≤ 1`!
      have hpos : 0 < (S + ii) / 2 := by linarith
      have hconc := (concaveOn_mglGain hp0.le hp1.le).2 ⟨le_rfl, zero_le_one⟩ hSi2_mem
        (show 0 ≤ ii / (S + ii) by positivity) (show 0 ≤ S / (S + ii) by positivity)
        (by field_simp [(show S + ii ≠ 0 by linarith)]; ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mglGain_zero hp0.le hp1.le] at hconc
      have harg : S / (S + ii) * ((S + ii) / 2) = S / 2 := by field_simp [(show S + ii ≠ 0 by linarith)]
      rw [harg] at hconc
      have hsdpi := mglGain_le_sq_rho_mul hp0.le hp1.le hSi2_mem.1 hSi2_mem.2
      have h1 : mglGain p ((S + ii) / 2) - mglGain p (S / 2) ≤ (ii / (S + ii)) * mglGain p ((S + ii) / 2) := by
        have h1' : mglGain p ((S + ii) / 2) - mglGain p (S / 2) ≤ (1 - S / (S + ii)) * mglGain p ((S + ii) / 2) := by
          linarith
        have hsub : 1 - S / (S + ii) = ii / (S + ii) := by
          field_simp [(show S + ii ≠ 0 by linarith)]; ring
        rwa [hsub] at h1'
      have h2 : (ii / (S + ii)) * mglGain p ((S + ii) / 2) ≤ rho p ^ 2 * (ii / 2) := by
        calc (ii / (S + ii)) * mglGain p ((S + ii) / 2)
            ≤ (ii / (S + ii)) * (rho p ^ 2 * ((S + ii) / 2)) := mul_le_mul_of_nonneg_left hsdpi (by positivity)
          _ = rho p ^ 2 * (ii / 2) := by field_simp [(show S + ii ≠ 0 by linarith)]
      have hρ2_le : rho p ^ 2 ≤ 1 := by nlinarith
      have h3 : rho p ^ 2 * (ii / 2) ≤ ii / 2 := mul_le_of_le_one_left (by linarith) hρ2_le
      linarith
    have hS2_le : S / 2 ≤ min 1 ((R₁ + R₂ + 2 * ε) / 2) := le_min hS2_mem.2 (by linarith)
    have hmono := mglGain_mono hp0.le hp1.le hS2_mem ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩ hS2_le
    linarith
  -- Let `ε = 1 / (k + 1) → 0` using continuity of `binaryEntropy` and `mglGain`!
  have hlim_ineq : 1 - (binaryEntropy D₁ + binaryEntropy D₂) / 2 ≤
      (R₁ + R₂) / 2 + mglGain p ((R₁ + R₂) / 2) := by
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hL : Tendsto (fun k : ℕ => 1 - (binaryEntropy (min (1 / 2) (D₁ + 1 / ((k : ℝ) + 1))) +
        binaryEntropy (min (1 / 2) (D₂ + 1 / ((k : ℝ) + 1)))) / 2) atTop
        (nhds (1 - (binaryEntropy D₁ + binaryEntropy D₂) / 2)) := by
      have hd1 : Tendsto (fun k : ℕ => min (1 / 2) (D₁ + 1 / ((k : ℝ) + 1))) atTop (nhds D₁) := by
        have hmin1 : min (2⁻¹ : ℝ) D₁ = D₁ := min_eq_right (by linarith)
        simpa [hmin1] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).min ((tendsto_const_nhds (x := D₁)).add hinv)
      have hd2 : Tendsto (fun k : ℕ => min (1 / 2) (D₂ + 1 / ((k : ℝ) + 1))) atTop (nhds D₂) := by
        have hmin2 : min (2⁻¹ : ℝ) D₂ = D₂ := min_eq_right (by linarith)
        simpa [hmin2] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).min ((tendsto_const_nhds (x := D₂)).add hinv)
      have hh1 : Tendsto (fun k : ℕ => binaryEntropy (min (1 / 2) (D₁ + 1 / ((k : ℝ) + 1)))) atTop (nhds (binaryEntropy D₁)) :=
        (binaryEntropy_continuousOn.continuousWithinAt ⟨hD₁0, by linarith⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hd1
            (Eventually.of_forall fun k => ⟨le_min (by norm_num) (by positivity), le_trans (min_le_left _ _) (by norm_num)⟩))
      have hh2 : Tendsto (fun k : ℕ => binaryEntropy (min (1 / 2) (D₂ + 1 / ((k : ℝ) + 1)))) atTop (nhds (binaryEntropy D₂)) :=
        (binaryEntropy_continuousOn.continuousWithinAt ⟨hD₂0, by linarith⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hd2
            (Eventually.of_forall fun k => ⟨le_min (by norm_num) (by positivity), le_trans (min_le_left _ _) (by norm_num)⟩))
      exact tendsto_const_nhds.sub ((hh1.add hh2).div_const 2)
    have hR : Tendsto (fun k : ℕ => min 1 ((R₁ + R₂ + 2 * (1 / ((k : ℝ) + 1))) / 2) +
        mglGain p (min 1 ((R₁ + R₂ + 2 * (1 / ((k : ℝ) + 1))) / 2))) atTop
        (nhds ((R₁ + R₂) / 2 + mglGain p ((R₁ + R₂) / 2))) := by
      have hr : Tendsto (fun k : ℕ => min 1 ((R₁ + R₂ + 2 * (1 / ((k : ℝ) + 1))) / 2)) atTop (nhds ((R₁ + R₂) / 2)) := by
        simpa [min_eq_right (show (R₁ + R₂) / 2 ≤ 1 by linarith)] using
          (tendsto_const_nhds (x := (1 : ℝ))).min (((tendsto_const_nhds (x := R₁ + R₂)).add (hinv.const_mul 2)).div_const 2)
      have hG : Tendsto (fun k : ℕ => mglGain p (min 1 ((R₁ + R₂ + 2 * (1 / ((k : ℝ) + 1))) / 2))) atTop
          (nhds (mglGain p ((R₁ + R₂) / 2))) :=
        (mglGain_continuousOn hp0.le hp1.le |>.continuousWithinAt ⟨by linarith, by linarith⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr
            (Eventually.of_forall fun k => ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩))
      exact hr.add hG
    exact le_of_tendsto_of_tendsto' hL hR fun k => hstep (1 / ((k : ℝ) + 1)) (by positivity)
  -- Since `r ↦ r + mglGain p r` is strictly increasing on `[0, 1]`, `rStar ≤ (R₁ + R₂) / 2`!
  by_contra hlt; push Not at hlt
  have hlt2 : (R₁ + R₂) / 2 < rStar := by linarith
  have hmono := mglGain_mono hp0.le hp1.le ⟨by linarith, by linarith⟩ ⟨hr0, hr1⟩ hlt2.le
  linarith

/-! ### 3. Theorem 7(2): Low-Rate `CW+Fano` Constant and Strict Converse Gap -/

/-- **Theorem 7(2b)** (`kappa_lt_kappaOut` & `worst_converse_ratio_at_rho_star`):
    For all `ρ ∈ (0, 1)`, `κ(ρ) < κ_out(ρ)`, and at `ρ_* = √2 - 1`,
    `κ(ρ_*) / κ_out(ρ_*) = (2 + √2) / 4`. -/
theorem kappa_lt_kappaOut {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    kappa ρ < kappaOut ρ := by
  unfold kappa kappaOut
  refine max_lt ?_ ?_
  · nlinarith [sq_pos_of_pos hρ0]
  · nlinarith [sq_pos_of_pos (sub_pos.mpr hρ1)]

theorem worst_converse_ratio_at_rho_star :
    kappa rhoStar / kappaOut rhoStar = (2 + Real.sqrt 2) / 4 := by
  have hk : kappa rhoStar = 1 / 2 := by
    unfold kappa; rw [one_add_rhoStar_sq]; norm_num
  have hko : kappaOut rhoStar = 2 - Real.sqrt 2 := by
    unfold kappaOut; rw [rhoStar_sq]; ring
  rw [hk, hko]
  have hne : 2 - Real.sqrt 2 ≠ 0 := by
    have : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  field_simp [hne]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]


end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes
