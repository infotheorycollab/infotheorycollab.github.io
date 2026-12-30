import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AdaptiveAchievable
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorInverse

/-! Step 2 (eq. `keyless-ach`): uniform `O(w^(-1/2))` deterministic keyless achievability
in the compact-shift TV/MD regimes and the shrinking-shift TV regime. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

set_option maxHeartbeats 800000 in
/-- Unified adaptive-cutoff positive-part achievability given a uniform log-scale bound `Llog`. -/
theorem keyless_adaptive_posPart.{u, v} {Y : Type u} {Z : Type v} [Fintype Y] [Fintype Z]
    (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw_pos : ∀ z, 0 < W.trans false z)
    (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (hDE : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hVb : 0 < binaryVariance B) (hVw : 0 < binaryVariance W)
    {ε smax lmax Llog : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hsmax : 0 < smax) (hlmax : 0 < lmax) (hLlog : 0 ≤ Llog) :
    let Q₀ := dmcRow W false
    let Q₁ := dmcRow W true
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := binaryVariance B
    let b := Real.sqrt V * gaussQinv (1 - ε)
    let χ := chiSqDivergence Q₁ Q₀
    ∃ C > 0, ∃ L > 0, ∃ W₀ N₀ : ℕ, 1 ≤ W₀ ∧ 1 ≤ N₀ ∧
      ∀ {n w : ℕ}, N₀ ≤ n → W₀ ≤ w →
        let s := (w : ℝ) * Real.sqrt χ / Real.sqrt n
        s ≤ smax →
        ∀ (hs : ∀ z, |referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) z| ≤ 1 / 2),
          let N := iidDist Q₀ n
          let G := iidDist (referenceMarginal Q₀ (fun _ : Unit => Q₁) hw_pos n (fun _ => w) hs) n
          let r := floorSelf b (binaryVariance W) w
          ∀ {lam : ℝ}, 0 < lam → lam ≤ lmax →
            (∑ z, G.pmf z * |Real.log (adaptiveScale w r (G.pmf z / N.pmf z) lam)| ≤ Llog) →
            ∃ m : ℕ, |Real.log m - binaryRate D V ε w| ≤ L ∧
              KeylessMeasure B W ε n (fun R =>
                ∑ z, max (lam * N.pmf z - R.pmf z) 0 ≤
                  (∑ z, max (lam * N.pmf z - r * G.pmf z) 0) + C / Real.sqrt w) m := by
  intro Q₀ Q₁ D V b χ
  have hχ : 0 < χ := chi_pos_of_ne Q₁ Q₀ hw_pos hne
  let C₀ := smax / Real.sqrt χ
  have hC₀ : 0 < C₀ := div_pos hsmax (Real.sqrt_pos.mpr hχ)
  letI : Nonempty Z := by
    by_contra h
    have he : IsEmpty Z := not_nonempty_iff.mp h
    have h0 : (∑ z : Z, Q₀.pmf z) = 0 := Finset.sum_eq_zero fun z _ => (he.false z).elim
    linarith [Q₀.sum_one]
  let qmin := Finset.univ.inf' Finset.univ_nonempty (fun z : Z => Q₀.pmf z)
  have hqmin_pos : 0 < qmin := by
    obtain ⟨z₀, _, hz₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun z : Z => Q₀.pmf z)
    rw [show qmin = Q₀.pmf z₀ from hz₀]
    exact hw_pos z₀
  have hqmin_le (z : Z) : qmin ≤ Q₀.pmf z := Finset.inf'_le _ (Finset.mem_univ z)
  -- ML reliability from `shellML_reliability`
  obtain ⟨cML, hcML, AML, hAML, WML, hML⟩ := shellML_reliability petrov_berryEsseen_finite.{u}
    B hb hD hε hε' hC₀
  -- Typical-set unit-interval bound
  have hW_act : 0 < finiteVariance Q₁ (activeLogScore Q₀ Q₁) := by
    rw [activeLogScore_eq_activeScore]; exact hVw
  obtain ⟨η₀, hη₀, Cunit, hCunit, hunit⟩ := typical_unit_interval_bound Q₀ Q₁ hw_pos hW_act hC₀
  -- Fixed-cutoff total mass approximation
  let L₀ := |Real.log cML| + 2
  obtain ⟨Cmass, hCmass, hmass⟩ := fixedCutoffTotalMass_approx W hw_pos hVw hVb hDE (L := L₀)
    (by unfold L₀; positivity)
  -- Large-`w` threshold ensuring `M₀` is big enough that `AML / √M₀ ≤ 1/2` and `(2*lmax*AML + 2) / √M₀ ≤ 1 / √w`
  let Kml := max (2 * AML) (2 * lmax * AML + 2)
  have hKml : 0 < Kml := lt_max_of_lt_left (by positivity)
  let W_exp_real := (4 / D) * (|Real.log cML| + 2 * Real.log (2 * Kml + 2) + b ^ 2 / (2 * D) + 4 / D + 4)
  obtain ⟨W_exp, hW_exp⟩ := exists_nat_ge (max 1 W_exp_real)
  obtain ⟨N_half, hN_half⟩ := exists_nat_ge (max 1 ((2 * C₀) ^ 2))
  let W₀ := max 1 (max WML W_exp)
  let N₀ := max 1 N_half
  -- Constants for each error term
  let Chist := 2 * (Fintype.card Z : ℝ) / Real.sqrt qmin * Real.sqrt 2 * C₀
  let Cshell := 2 * χ * Real.exp (2 * χ * C₀ ^ 2) * C₀ ^ 2
  let C2 := 2 / (1 - Real.exp (-1)) * Cunit
  let Catyp := lmax * (Fintype.card Z : ℝ) / η₀ ^ 2 * C₀
  let Ctot := Chist + Cmass + Cshell + Cunit * (1 + Llog) + (Real.sqrt C2 + C2) + Catyp + 1
  have hC2 : 0 < C2 := by
    have : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    unfold C2; positivity
  refine ⟨Ctot, by unfold Ctot Chist Cshell Catyp; positivity,
    |Real.log (4 / cML)| + 1, by positivity, W₀, N₀, le_max_left _ _, le_max_left _ _, ?_⟩
  intro n w hn hw s hsmax_le hs N G r lam hlam hlam_le hlog_int
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hw1 : 1 ≤ w := (le_max_left _ _).trans hw
  have hn_pos : 0 < n := hn1
  have hw_pos' : 0 < w := hw1
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hw' : (0 : ℝ) < w := Nat.cast_pos.mpr hw_pos'
  have hwC : (w : ℝ) ≤ C₀ * Real.sqrt n := by
    unfold C₀
    have h1 : (w : ℝ) * Real.sqrt χ ≤ smax * Real.sqrt n :=
      (div_le_iff₀ (Real.sqrt_pos.mpr hn')).mp hsmax_le
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hχ)]
    exact h1
  have hw2 : 2 * (w : ℝ) ≤ n := by
    have h1 : (2 * C₀) ^ 2 ≤ (n : ℝ) := (le_max_right _ _).trans (hN_half.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
    have h2 : 2 * C₀ ≤ Real.sqrt n := by
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at this
    calc
      2 * (w : ℝ) ≤ 2 * (C₀ * Real.sqrt n) := by linarith
      _ = (2 * C₀) * Real.sqrt n := by ring
      _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      _ = (n : ℝ) := Real.mul_self_sqrt hn'.le
  have hwn : w ≤ n := by
    exact_mod_cast (show (w : ℝ) ≤ n by linarith)
  -- Apply `hML`
  obtain ⟨hM4, hfail_le, hsurv_log⟩ := hML w ((le_max_left _ _).trans ((le_max_right _ _).trans hw)) n hwC
  let M₀ := ⌊cML * Real.exp (binaryRate D V ε w)⌋₊
  have hM₀_pos : 0 < M₀ := by have h4 : 4 ≤ M₀ := hM4; omega
  have hM₀' : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀_pos
  -- Bound `|log M₀ - binaryRate D V ε w| ≤ L₀`
  have hm0_approx : |Real.log M₀ - binaryRate D V ε w| ≤ L₀ := by
    have hfl : (M₀ : ℝ) ≤ cML * Real.exp (binaryRate D V ε w) := Nat.floor_le (by positivity)
    have hlt : cML * Real.exp (binaryRate D V ε w) < (M₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2M : cML * Real.exp (binaryRate D V ε w) ≤ 2 * (M₀ : ℝ) := by
      have h4 : (4 : ℝ) ≤ M₀ := by exact_mod_cast hM4
      linarith
    have hlog1 : Real.log M₀ ≤ Real.log cML + binaryRate D V ε w := by
      have := Real.log_le_log hM₀' hfl
      rwa [Real.log_mul hcML.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    have hlog2 : Real.log cML + binaryRate D V ε w ≤ Real.log 2 + Real.log M₀ := by
      have := Real.log_le_log (mul_pos hcML (Real.exp_pos _)) h2M
      rwa [Real.log_mul hcML.ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_mul two_ne_zero hM₀'.ne'] at this
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    rw [abs_le]
    unfold L₀
    constructor <;> linarith [neg_abs_le (Real.log cML), le_abs_self (Real.log cML)]
  -- Bound `Kml * √w ≤ √M₀` so `AML / √M₀ ≤ 1/2` and `(2*lmax*AML + 2) / √M₀ ≤ 1 / √w`
  have hM0_big : Kml * Real.sqrt w ≤ Real.sqrt M₀ := by
    have hw_ge : W_exp_real ≤ (w : ℝ) :=
      (le_max_right _ _).trans (hW_exp.trans (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hw))))
    have hrate_lo : D * (w : ℝ) / 2 - b ^ 2 / (2 * D) ≤ binaryRate D V ε w :=
      (floor_rate_bounds hD hVb (Nat.one_le_cast.mpr hw1)).1
    have hlogM_lo : 2 * Real.log (2 * Kml + 2) + Real.log w ≤ Real.log M₀ := by
      have h1 : Real.log M₀ ≥ binaryRate D V ε w - |Real.log cML| - 2 := by
        linarith [(abs_le.mp hm0_approx).1]
      have hlogw : Real.log w ≤ D * (w : ℝ) / 4 + 4 / D := by
        have hpos : 0 < D * (w : ℝ) / 4 := by positivity
        have h := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div (by positivity) (by norm_num), Real.log_mul hD.ne' hw'.ne'] at h
        have h2 : -Real.log (D / 4) ≤ 4 / D := by
          rw [← Real.log_inv, inv_div]
          linarith [Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 4) hD)]
        rw [Real.log_div hD.ne' (by norm_num)] at h2
        linarith
      -- Actually even simpler: `Real.log w ≤ D * w / 4` isn't needed if we just note `Real.log w ≤ w`? Wait `D` could be `< 4`!
      -- Use `D * w / 4 ≥ |log cML| + 2 * log (2 * Kml + 2) + b^2 / (2 * D) + 4` from `hw_ge`!
      have hDw4 : |Real.log cML| + 2 * Real.log (2 * Kml + 2) + b ^ 2 / (2 * D) + 4 / D + 4 ≤ D * (w : ℝ) / 4 := by
        unfold W_exp_real at hw_ge
        have hmul := mul_le_mul_of_nonneg_left hw_ge (show 0 ≤ D / 4 by positivity)
        have heq : (D / 4) * (4 / D * (|Real.log cML| + 2 * Real.log (2 * Kml + 2) + b ^ 2 / (2 * D) + 4 / D + 4)) =
            |Real.log cML| + 2 * Real.log (2 * Kml + 2) + b ^ 2 / (2 * D) + 4 / D + 4 := by
          have hD' : 0 < D := hD
          field_simp [hD'.ne']
        linarith
      linarith
    have hexp_le : (Kml * Real.sqrt w) ^ 2 ≤ (M₀ : ℝ) := by
      have h1 : (Kml * Real.sqrt w) ^ 2 = Kml ^ 2 * (w : ℝ) := by rw [mul_pow, Real.sq_sqrt hw'.le]
      rw [h1]
      have h2 : Real.log (Kml ^ 2 * (w : ℝ)) ≤ Real.log M₀ := by
        rw [Real.log_mul (pow_pos hKml 2).ne' hw'.ne', Real.log_pow]
        have h3 : Real.log Kml ≤ Real.log (2 * Kml + 2) := Real.log_le_log hKml (by linarith)
        push_cast; linarith
      exact (Real.log_le_log_iff (by positivity) hM₀').mp h2
    exact (Real.le_sqrt (by positivity) hM₀'.le).mpr hexp_le
  -- Bound `L0 = ∑ z, |fixedCutoffMass z - r * G.pmf z| ≤ (Chist + Cmass + Cshell) / √w`
  have hl0_err :
      ∑ z, |fixedCutoffMass Q₀ Q₁ w (Real.log M₀) z - r * G.pmf z| ≤
      (Chist + Cmass + Cshell) / Real.sqrt w := by
    let F := binaryShell Q₀ Q₁ hwn
    let p₀ := fixedCutoffTotalMass Q₀ Q₁ w (Real.log M₀)
    have htri :
        (∑ z, |fixedCutoffMass Q₀ Q₁ w (Real.log M₀) z - r * G.pmf z|) ≤
        (∑ z, |fixedCutoffMass Q₀ Q₁ w (Real.log M₀) z - p₀ * F.pmf z|) +
        |p₀ - r| + (∑ z, |F.pmf z - G.pmf z|) := by
      have hpt (z : Fin n → Z) :
          |fixedCutoffMass Q₀ Q₁ w (Real.log M₀) z - r * G.pmf z| ≤
          |fixedCutoffMass Q₀ Q₁ w (Real.log M₀) z - p₀ * F.pmf z| +
          |p₀ - r| * F.pmf z + |F.pmf z - G.pmf z| := by
        have hr1 : r ≤ 1 := (multiTesting_range _).2.le
        have hr0 : 0 ≤ r := (multiTesting_range _).1.le
        have h1 := abs_sub_le (fixedCutoffMass Q₀ Q₁ w (Real.log M₀) z) (p₀ * F.pmf z) (r * G.pmf z)
        have h2 := abs_sub_le (p₀ * F.pmf z) (r * F.pmf z) (r * G.pmf z)
        rw [← sub_mul, abs_mul, abs_of_nonneg (F.nonneg z), ← mul_sub, abs_mul, abs_of_nonneg hr0] at h2
        have h3 : r * |F.pmf z - G.pmf z| ≤ |F.pmf z - G.pmf z| := mul_le_of_le_one_left (abs_nonneg _) hr1
        linarith
      calc
        _ ≤ ∑ z, (|fixedCutoffMass Q₀ Q₁ w (Real.log M₀) z - p₀ * F.pmf z| +
              |p₀ - r| * F.pmf z + |F.pmf z - G.pmf z|) := Finset.sum_le_sum fun z _ => hpt z
        _ = (∑ z, |fixedCutoffMass Q₀ Q₁ w (Real.log M₀) z - p₀ * F.pmf z|) +
            |p₀ - r| * (∑ z, F.pmf z) + (∑ z, |F.pmf z - G.pmf z|) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = _ := by rw [F.sum_one, mul_one]
    -- Piece 1: histogram transfer
    have hhist := fixedCutoff_l1_shell_le Q₀ Q₁ hw_pos qmin hqmin_pos hqmin_le hwn (Real.log M₀)
    have hhist_le : (2 * (Fintype.card Z : ℝ) / Real.sqrt qmin) *
        Real.sqrt ((w : ℝ) / ((n - w + 1 : ℕ) : ℝ)) ≤ Chist / Real.sqrt w := by
      have hden : (n : ℝ) / 2 ≤ ((n - w + 1 : ℕ) : ℝ) := by
        have : (n - w : ℝ) ≤ ((n - w + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_sub hwn]; linarith
        linarith
      have hfrac : (w : ℝ) / ((n - w + 1 : ℕ) : ℝ) ≤ 2 * C₀ ^ 2 / (w : ℝ) := by
        have h1 : (w : ℝ) / ((n - w + 1 : ℕ) : ℝ) ≤ (w : ℝ) / ((n : ℝ) / 2) :=
          div_le_div_of_nonneg_left hw'.le (half_pos hn') hden
        have h2 : (w : ℝ) ^ 2 ≤ C₀ ^ 2 * (n : ℝ) := by
          have := pow_le_pow_left₀ hw'.le hwC 2
          rwa [mul_pow, Real.sq_sqrt hn'.le] at this
        refine h1.trans ?_
        rw [div_div_eq_mul_div, div_le_div_iff₀ hn' hw']
        nlinarith
      have hsqrt_le : Real.sqrt ((w : ℝ) / ((n - w + 1 : ℕ) : ℝ)) ≤ Real.sqrt 2 * C₀ / Real.sqrt w := by
        calc
          _ ≤ Real.sqrt (2 * C₀ ^ 2 / (w : ℝ)) := Real.sqrt_le_sqrt hfrac
          _ = Real.sqrt 2 * C₀ / Real.sqrt w := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hC₀.le]
      calc
        _ ≤ (2 * (Fintype.card Z : ℝ) / Real.sqrt qmin) * (Real.sqrt 2 * C₀ / Real.sqrt w) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = Chist / Real.sqrt w := by unfold Chist; ring
    -- Piece 2: total mass `|p₀ - r| ≤ Cmass / √w`
    have hmass_le : |p₀ - r| ≤ Cmass / Real.sqrt w := hmass hw1 (Real.log M₀) hm0_approx
    -- Piece 3: `∑ z, |F.pmf z - G.pmf z| ≤ Cshell / √w`
    have hshell_le : (∑ z, |F.pmf z - G.pmf z|) ≤ Cshell / Real.sqrt w := by
      have hl2 := binary_shell_l2 Q₀ Q₁ hw_pos hn_pos hwn hwC hs
      have htv : (∑ z, |F.pmf z - G.pmf z|) = 2 * finiteTV F.pmf G.pmf := by unfold finiteTV; ring
      rw [htv]
      have hd_le : nullNorm N (fun x => F.pmf x / N.pmf x - G.pmf x / N.pmf x) ≤
          2 * χ * Real.exp (2 * χ * C₀ ^ 2) * ((w : ℝ) / n) := by
        have hsq := hl2.1
        have hrhs : (4 * χ ^ 2 * Real.exp (4 * χ * C₀ ^ 2)) * ((w : ℝ) / n) ^ 2 =
            (2 * χ * Real.exp (2 * χ * C₀ ^ 2) * ((w : ℝ) / n)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul]; ring_nf
        rw [hrhs] at hsq
        have hnn : 0 ≤ 2 * χ * Real.exp (2 * χ * C₀ ^ 2) * ((w : ℝ) / n) := by positivity
        exact le_of_abs_le (abs_le_of_sq_le_sq hsq hnn)
      have hwn_le : (w : ℝ) / n ≤ C₀ ^ 2 / Real.sqrt w := by
        have h1 : (w : ℝ) / n ≤ C₀ / Real.sqrt n := by
          rw [div_le_div_iff₀ hn' (Real.sqrt_pos.mpr hn')]
          calc
            (w : ℝ) * Real.sqrt n ≤ (C₀ * Real.sqrt n) * Real.sqrt n :=
              mul_le_mul_of_nonneg_right hwC (Real.sqrt_nonneg _)
            _ = C₀ * (n : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hn'.le]
        have h2 : 1 / Real.sqrt n ≤ C₀ / Real.sqrt w := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn') (Real.sqrt_pos.mpr hw'), one_mul]
          have h3 : (w : ℝ) ≤ C₀ ^ 2 * (n : ℝ) := by
            have hsq := pow_le_pow_left₀ hw'.le hwC 2
            rw [mul_pow, Real.sq_sqrt hn'.le] at hsq
            have hw_sq : (w : ℝ) ≤ (w : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ w by exact_mod_cast hw1]
            exact hw_sq.trans hsq
          have h4 := Real.sqrt_le_sqrt h3
          rwa [Real.sqrt_mul (sq_nonneg C₀), Real.sqrt_sq hC₀.le] at h4
        calc
          (w : ℝ) / n ≤ C₀ * (1 / Real.sqrt n) := by linarith [show C₀ * (1 / Real.sqrt n) = C₀ / Real.sqrt n by ring]
          _ ≤ C₀ * (C₀ / Real.sqrt w) := mul_le_mul_of_nonneg_left h2 hC₀.le
          _ = C₀ ^ 2 / Real.sqrt w := by ring
      calc
        2 * finiteTV F.pmf G.pmf ≤ nullNorm N (fun x => F.pmf x / N.pmf x - G.pmf x / N.pmf x) := by
          linarith [hl2.2.2]
        _ ≤ 2 * χ * Real.exp (2 * χ * C₀ ^ 2) * ((w : ℝ) / n) := hd_le
        _ ≤ 2 * χ * Real.exp (2 * χ * C₀ ^ 2) * (C₀ ^ 2 / Real.sqrt w) :=
          mul_le_mul_of_nonneg_left hwn_le (by positivity)
        _ = Cshell / Real.sqrt w := by unfold Cshell; ring
    have hsum_div : (Chist + Cmass + Cshell) / Real.sqrt w =
        Chist / Real.sqrt w + Cmass / Real.sqrt w + Cshell / Real.sqrt w := by ring
    linarith [htri, hhist, hhist_le, hmass_le, hshell_le, hsum_div]
  -- Atypical null mass `N(Tᶜ) ≤ |Z| / (n * η₀²) ≤ (|Z| * C₀ / η₀²) / √w`
  have hbad_err : eventMass N (typicalOutputs Q₀ η₀ n)ᶜ ≤ ((Fintype.card Z : ℝ) / η₀ ^ 2 * C₀) / Real.sqrt w := by
    have h1 := typicalOutputs_compl_mass_le Q₀ Q₀ hη₀
      (fun a => by rw [sub_self, abs_zero]; exact (half_pos hη₀).le) hn_pos
    refine h1.trans ?_
    have hwn_le : 1 / (n : ℝ) ≤ C₀ / Real.sqrt w := by
      rw [div_le_div_iff₀ hn' (Real.sqrt_pos.mpr hw'), one_mul]
      have hsq : Real.sqrt w ≤ (w : ℝ) := Real.sqrt_le_iff.mpr ⟨hw'.le, by nlinarith [show (1 : ℝ) ≤ w by exact_mod_cast hw1]⟩
      have hnr : Real.sqrt n ≤ (n : ℝ) := Real.sqrt_le_iff.mpr ⟨hn'.le, by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1]⟩
      exact hsq.trans (hwC.trans (mul_le_mul_of_nonneg_left hnr hC₀.le))
    calc
      (Fintype.card Z : ℝ) / ((n : ℝ) * η₀ ^ 2)
          = ((Fintype.card Z : ℝ) / η₀ ^ 2) * (1 / (n : ℝ)) := by ring
      _ ≤ ((Fintype.card Z : ℝ) / η₀ ^ 2) * (C₀ / Real.sqrt w) :=
          mul_le_mul_of_nonneg_left hwn_le (by positivity)
      _ = ((Fintype.card Z : ℝ) / η₀ ^ 2 * C₀) / Real.sqrt w := by ring
  -- Invoke `expected_posPart_le_adaptive`
  have hr_pos : 0 < r := (multiTesting_range _).1
  have hexp := expected_posPart_le_adaptive W hw_pos hw1 hwn hM₀_pos hs (typicalOutputs Q₀ η₀ n)
    hr_pos hlam hCunit hLlog (by unfold Chist Cshell; positivity) (by positivity)
    (fun z hz u => hunit hw_pos' hwn hwC hw2 hs z hz u) hlog_int hl0_err hbad_err
  -- Invoke `keyless_select_prune_posPart`
  have hfail_half : shellMLFailure B ε n w M₀ ≤ 1 / 2 := by
    refine hfail_le.trans ?_
    have h1 : 2 * AML ≤ Real.sqrt M₀ := by
      have h2 : 2 * AML ≤ Kml := le_max_left _ _
      have h3 : (1 : ℝ) ≤ Real.sqrt w := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hw1)
      nlinarith [hM0_big]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hM₀')]
    linarith
  have htarget_nn : 0 ≤ (∑ z, max (lam * N.pmf z - r * G.pmf z) 0) +
      (Chist + Cmass + Cshell) / Real.sqrt w + Cunit * (1 + Llog) / Real.sqrt w +
      (Real.sqrt C2 + C2) / Real.sqrt w + lam * (((Fintype.card Z : ℝ) / η₀ ^ 2 * C₀) / Real.sqrt w) := by
    have h1 : 0 ≤ ∑ z, max (lam * N.pmf z - r * G.pmf z) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    have h2 : 0 ≤ (Chist + Cmass + Cshell) / Real.sqrt w := by unfold Chist Cshell; positivity
    have h3 : 0 ≤ Cunit * (1 + Llog) / Real.sqrt w := by positivity
    have h4 : 0 ≤ (Real.sqrt C2 + C2) / Real.sqrt w := by positivity
    have h5 : 0 ≤ lam * (((Fintype.card Z : ℝ) / η₀ ^ 2 * C₀) / Real.sqrt w) := by positivity
    linarith
  obtain ⟨m, hm_lo, hm_hi, hcode⟩ := keyless_select_prune_posPart B W hM₀_pos hwn hlam htarget_nn
    hfail_half hexp
  refine ⟨m, ?_, ?_⟩
  · have hlog := hsurv_log m hm_lo hm_hi
    linarith [le_abs_self (Real.log (4 / cML))]
  · obtain ⟨hmp, enc, dec, herr, hcov⟩ := hcode
    refine ⟨hmp, enc, dec, herr, ?_⟩
    refine hcov.trans ?_
    have hml_err : 2 * lam * shellMLFailure B ε n w M₀ + 2 / Real.sqrt M₀ ≤ 1 / Real.sqrt w := by
      have h1 : 2 * lam * shellMLFailure B ε n w M₀ ≤ 2 * lmax * AML / Real.sqrt M₀ := by
        have hm := mul_le_mul hlam_le hfail_le (by unfold shellMLFailure; positivity) hlmax.le
        have heq : 2 * (lmax * (AML / Real.sqrt M₀)) = 2 * lmax * AML / Real.sqrt M₀ := by ring
        linarith
      have h2 : (2 * lmax * AML + 2) / Real.sqrt M₀ ≤ 1 / Real.sqrt w := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hM₀') (Real.sqrt_pos.mpr hw'), one_mul]
        exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)).trans hM0_big
      rw [add_div] at h2
      linarith
    have hlam_bad : lam * (((Fintype.card Z : ℝ) / η₀ ^ 2 * C₀) / Real.sqrt w) ≤ Catyp / Real.sqrt w := by
      unfold Catyp
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have hnn : 0 ≤ (Fintype.card Z : ℝ) / η₀ ^ 2 * C₀ := by positivity
      have hm := mul_le_mul_of_nonneg_right hlam_le hnn
      have heq : lmax * ((Fintype.card Z : ℝ) / η₀ ^ 2 * C₀) = lmax * (Fintype.card Z : ℝ) / η₀ ^ 2 * C₀ := by ring
      linarith
    have htot_eq : Ctot / Real.sqrt w =
        (Chist + Cmass + Cshell) / Real.sqrt w + Cunit * (1 + Llog) / Real.sqrt w +
        (Real.sqrt C2 + C2) / Real.sqrt w + Catyp / Real.sqrt w + 1 / Real.sqrt w := by
      unfold Ctot; ring
    linarith

/-- Step 2 (TV, compact shift `s ∈ [smin, smax]`): deterministic keyless code with
`|log m - binaryRate D V ε w| ≤ L` and `TV(R, N) ≤ floorTVH s (floorSelf b W w) + C / √w`. -/
theorem keyless_adaptive_tv_compact.{u, v} {Y : Type u} {Z : Type v} [Fintype Y] [Fintype Z]
    (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw_pos : ∀ z, 0 < W.trans false z)
    (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (hDE : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hVb : 0 < binaryVariance B) (hVw : 0 < binaryVariance W)
    {ε smin smax : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hsmin : 0 < smin) (hsmax : smin ≤ smax) :
    let Q₀ := dmcRow W false
    let Q₁ := dmcRow W true
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := binaryVariance B
    let b := Real.sqrt V * gaussQinv (1 - ε)
    let χ := chiSqDivergence Q₁ Q₀
    ∃ C > 0, ∃ L > 0, ∃ W₀ N₀ : ℕ, 1 ≤ W₀ ∧ 1 ≤ N₀ ∧
      ∀ {n w : ℕ}, N₀ ≤ n → W₀ ≤ w →
        let s := (w : ℝ) * Real.sqrt χ / Real.sqrt n
        smin ≤ s → s ≤ smax →
        ∃ m : ℕ, |Real.log m - binaryRate D V ε w| ≤ L ∧
          KeylessMeasure B W ε n (fun R =>
            finiteTV R.pmf (iidDist Q₀ n).pmf ≤
              floorTVH s (floorSelf b (binaryVariance W) w) + C / Real.sqrt w) m := by
  intro Q₀ Q₁ D V b χ
  have hχ : 0 < χ := chi_pos_of_ne Q₁ Q₀ hw_pos hne
  have hsmax_pos : 0 < smax := hsmin.trans_le hsmax
  let a := stdNormalCDF (b / Real.sqrt (binaryVariance W))
  have ha0 : 0 < a := (multiTesting_range _).1
  have ha1 : a ≤ 1 := (multiTesting_range _).2.le
  obtain ⟨Cref, hCref, Nref, hNref, href⟩ := reference_posPart_tv_uniform Q₀ Q₁ hw_pos hne hsmax_pos ha0 ha1
  obtain ⟨Clog, hClog, Nlog, hNlog, hlog⟩ := adaptiveLog_compact_uniform Q₀ Q₁ hw_pos hne
    hsmin hsmax ha0 ha1 zero_lt_one le_rfl
  obtain ⟨Cpos, hCpos, L, hL, Wpos, Npos, hWpos, hNpos, hpos⟩ := keyless_adaptive_posPart B W hb hw_pos
    hne hD hDE hVb hVw hε hε' hsmax_pos zero_lt_one hClog.le
  let C₀ := smax / Real.sqrt χ
  refine ⟨Cpos + Cref * C₀, by positivity, L, hL, Wpos, max Npos (max Nref Nlog), hWpos,
    hNpos.trans (le_max_left _ _), ?_⟩
  intro n w hn hw s hs1 hs2
  have hn_pos_n : Npos ≤ n := (le_max_left _ _).trans hn
  have hn_ref : Nref ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_log : Nlog ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hw1 : 1 ≤ w := hWpos.trans hw
  have hr_ge : a ≤ floorSelf b (binaryVariance W) w := by
    unfold floorSelf a
    have hlog_nn : 0 ≤ Real.log w := Real.log_nonneg (Nat.one_le_cast.mpr hw1)
    have hle : b / Real.sqrt (binaryVariance W) ≤ (b + Real.log w / (2 * Real.sqrt w)) / Real.sqrt (binaryVariance W) :=
      div_le_div_of_nonneg_right (by linarith [div_nonneg hlog_nn (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt w)])
        (Real.sqrt_nonneg _)
    have hmono : Monotone stdNormalCDF := monotone_of_deriv_nonneg
      (fun x => (hasDerivAt_stdNormalCDF x).differentiableAt)
      (fun x => by rw [(hasDerivAt_stdNormalCDF x).deriv]; exact (stdNormalPDF_pos x).le)
    exact hmono hle
  have hr_le : floorSelf b (binaryVariance W) w ≤ 1 := (multiTesting_range _).2.le
  obtain ⟨hs, href_le⟩ := href n hn_ref w hw1 hs2
  have hlog_le := hlog n hn_log w hw1 hs1 hs2 hs (floorSelf b (binaryVariance W) w) 1 hr_ge hr_le le_rfl le_rfl
  obtain ⟨m, hm_log, hcode⟩ := hpos hn_pos_n hw hs2 hs zero_lt_one le_rfl hlog_le
  refine ⟨m, hm_log, ?_⟩
  obtain ⟨hmp, enc, dec, herr, hcov⟩ := hcode
  haveI : Nonempty (Fin m) := ⟨⟨0, hmp⟩⟩
  refine ⟨hmp, enc, dec, herr, ?_⟩
  dsimp only
  rw [finiteTV_eq_null_shortfall]
  have href_w := href_le (floorSelf b (binaryVariance W) w) hr_ge hr_le
  have h1 : Cref / Real.sqrt n ≤ Cref * C₀ / Real.sqrt w := by
    have hwn_le : (w : ℝ) ≤ C₀ * Real.sqrt n := by
      unfold C₀
      have := (div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hNref.trans_le hn_ref)))).mp hs2
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hχ)]; exact this
    have hsq : Real.sqrt w ≤ C₀ * Real.sqrt n := by
      have : Real.sqrt w ≤ (w : ℝ) := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg w,
        by nlinarith [show (1 : ℝ) ≤ w by exact_mod_cast hw1]⟩
      exact this.trans hwn_le
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hNref.trans_le hn_ref)))
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hw1))]
    nlinarith [hCref]
  simp only [one_mul] at hcov
  have hsum_div : (Cpos + Cref * C₀) / Real.sqrt w = Cpos / Real.sqrt w + Cref * C₀ / Real.sqrt w := by ring
  linarith [hcov, href_w, h1, hsum_div]

/-- Step 2 (TV, shrinking shift `s ≤ s₀` and `s² log w ≤ B`): deterministic keyless code with
`|log m - binaryRate D V ε w| ≤ L` and `TV(R, N) ≤ floorTVH s (floorSelf b W w) + C / √w`. -/
theorem keyless_adaptive_tv_shrinking.{u, v} {Y : Type u} {Z : Type v} [Fintype Y] [Fintype Z]
    (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw_pos : ∀ z, 0 < W.trans false z)
    (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (hDE : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hVb : 0 < binaryVariance B) (hVw : 0 < binaryVariance W)
    {ε Bcap : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hBcap : 0 < Bcap) :
    let Q₀ := dmcRow W false
    let Q₁ := dmcRow W true
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := binaryVariance B
    let b := Real.sqrt V * gaussQinv (1 - ε)
    let χ := chiSqDivergence Q₁ Q₀
    ∃ s₀ > 0, ∃ C > 0, ∃ L > 0, ∃ W₀ N₀ : ℕ, 1 ≤ W₀ ∧ 1 ≤ N₀ ∧
      ∀ {n w : ℕ}, N₀ ≤ n → W₀ ≤ w →
        let s := (w : ℝ) * Real.sqrt χ / Real.sqrt n
        s ≤ s₀ → s ^ 2 * Real.log w ≤ Bcap →
        ∃ m : ℕ, |Real.log m - binaryRate D V ε w| ≤ L ∧
          KeylessMeasure B W ε n (fun R =>
            finiteTV R.pmf (iidDist Q₀ n).pmf ≤
              floorTVH s (floorSelf b (binaryVariance W) w) + C / Real.sqrt w) m := by
  intro Q₀ Q₁ D V b χ
  have hχ : 0 < χ := chi_pos_of_ne Q₁ Q₀ hw_pos hne
  let a := stdNormalCDF (b / Real.sqrt (binaryVariance W))
  have ha0 : 0 < a := (multiTesting_range _).1
  have ha1 : a < 1 := (multiTesting_range _).2
  obtain ⟨s₀, hs₀, Clog, hClog, hlog⟩ := adaptiveLog_shrinking_tv_uniform Q₀ Q₁ hw_pos hne ha0 ha1 hBcap
  obtain ⟨Cref, hCref, Nref, hNref, href⟩ := reference_posPart_tv_uniform Q₀ Q₁ hw_pos hne hs₀ ha0 ha1.le
  obtain ⟨Cpos, hCpos, L, hL, Wpos, Npos, hWpos, hNpos, hpos⟩ := keyless_adaptive_posPart B W hb hw_pos
    hne hD hDE hVb hVw hε hε' hs₀ zero_lt_one hClog.le
  -- Choose `W_self` large enough that `floorSelf b VW w ≤ (1 + a) / 2`
  have hlim_self : Tendsto (fun w : ℕ => floorSelf b (binaryVariance W) w) atTop (𝓝 a) := by
    have harg : Tendsto (fun w : ℕ => (b + Real.log w / (2 * Real.sqrt w)) / Real.sqrt (binaryVariance W))
        atTop (𝓝 (b / Real.sqrt (binaryVariance W))) := by
      have hlog_div : Tendsto (fun w : ℕ => Real.log w / (2 * Real.sqrt w)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
          (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
        have h2 := (h1.comp tendsto_natCast_atTop_atTop).div_const 2
        rw [zero_div] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with w _
        dsimp only [Function.comp_apply]
        rw [Real.sqrt_eq_rpow]
        ring
      have hsum : Tendsto (fun w : ℕ => b + Real.log w / (2 * Real.sqrt w)) atTop (𝓝 (b + 0)) :=
        tendsto_const_nhds.add hlog_div
      simpa using hsum.div_const (Real.sqrt (binaryVariance W))
    exact ((hasDerivAt_stdNormalCDF _).continuousAt.tendsto).comp harg
  obtain ⟨Wself, hWself⟩ := eventually_atTop.mp (hlim_self.eventually (eventually_le_nhds (by linarith : a < (1 + a) / 2)))
  let C₀ := s₀ / Real.sqrt χ
  refine ⟨s₀, hs₀, Cpos + Cref * C₀, by positivity, L, hL, max Wpos Wself, max Npos Nref,
    hWpos.trans (le_max_left _ _), hNpos.trans (le_max_left _ _), ?_⟩
  intro n w hn hw s hs_le hslog
  have hn_pos_n : Npos ≤ n := (le_max_left _ _).trans hn
  have hn_ref : Nref ≤ n := (le_max_right _ _).trans hn
  have hw_pos_w : Wpos ≤ w := (le_max_left _ _).trans hw
  have hw_self : Wself ≤ w := (le_max_right _ _).trans hw
  have hw1 : 1 ≤ w := hWpos.trans hw_pos_w
  have hr_ge : a ≤ floorSelf b (binaryVariance W) w := by
    unfold floorSelf a
    have hlog_nn : 0 ≤ Real.log w := Real.log_nonneg (Nat.one_le_cast.mpr hw1)
    have hle : b / Real.sqrt (binaryVariance W) ≤ (b + Real.log w / (2 * Real.sqrt w)) / Real.sqrt (binaryVariance W) :=
      div_le_div_of_nonneg_right (by linarith [div_nonneg hlog_nn (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt w)])
        (Real.sqrt_nonneg _)
    have hmono : Monotone stdNormalCDF := monotone_of_deriv_nonneg
      (fun x => (hasDerivAt_stdNormalCDF x).differentiableAt)
      (fun x => by rw [(hasDerivAt_stdNormalCDF x).deriv]; exact (stdNormalPDF_pos x).le)
    exact hmono hle
  have hr_le_half : floorSelf b (binaryVariance W) w ≤ (1 + a) / 2 := hWself w hw_self
  have hr_le : floorSelf b (binaryVariance W) w ≤ 1 := (multiTesting_range _).2.le
  obtain ⟨hs, href_le⟩ := href n hn_ref w hw1 hs_le
  have hlog_le := hlog (hNref.trans_le hn_ref) hw1 hs_le hslog hs (floorSelf b (binaryVariance W) w) hr_ge hr_le_half
  obtain ⟨m, hm_log, hcode⟩ := hpos hn_pos_n hw_pos_w hs_le hs zero_lt_one le_rfl hlog_le
  refine ⟨m, hm_log, ?_⟩
  obtain ⟨hmp, enc, dec, herr, hcov⟩ := hcode
  haveI : Nonempty (Fin m) := ⟨⟨0, hmp⟩⟩
  refine ⟨hmp, enc, dec, herr, ?_⟩
  dsimp only
  rw [finiteTV_eq_null_shortfall]
  have href_w := href_le (floorSelf b (binaryVariance W) w) hr_ge hr_le
  have h1 : Cref / Real.sqrt n ≤ Cref * C₀ / Real.sqrt w := by
    have hwn_le : (w : ℝ) ≤ C₀ * Real.sqrt n := by
      unfold C₀
      have := (div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hNref.trans_le hn_ref)))).mp hs_le
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hχ)]; exact this
    have hsq : Real.sqrt w ≤ C₀ * Real.sqrt n := by
      have : Real.sqrt w ≤ (w : ℝ) := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg w,
        by nlinarith [show (1 : ℝ) ≤ w by exact_mod_cast hw1]⟩
      exact this.trans hwn_le
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hNref.trans_le hn_ref)))
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hw1))]
    nlinarith [hCref]
  simp only [one_mul] at hcov
  have hsum_div : (Cpos + Cref * C₀) / Real.sqrt w = Cpos / Real.sqrt w + Cref * C₀ / Real.sqrt w := by ring
  linarith [hcov, href_w, h1, hsum_div]

/-- Step 2 (MD, compact shift `s ∈ [smin, smax]`, both randomized and deterministic):
deterministic keyless code with `|log m - binaryRate D V ε w| ≤ L` and
`1 - α - (floorMDH α s (floorSelf b W w) + C / √w) ≤ testingBeta r α N R`. -/
theorem keyless_adaptive_md_compact.{u, v} {Y : Type u} {Z : Type v} [Fintype Y] [Fintype Z]
    (rand : Bool) (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw_pos : ∀ z, 0 < W.trans false z)
    (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (hDE : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hVb : 0 < binaryVariance B) (hVw : 0 < binaryVariance W)
    {ε α smin smax : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hα : 0 < α) (hα' : α < 1)
    (hsmin : 0 < smin) (hsmax : smin ≤ smax) :
    let Q₀ := dmcRow W false
    let Q₁ := dmcRow W true
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := binaryVariance B
    let b := Real.sqrt V * gaussQinv (1 - ε)
    let χ := chiSqDivergence Q₁ Q₀
    ∃ C > 0, ∃ L > 0, ∃ W₀ N₀ : ℕ, 1 ≤ W₀ ∧ 1 ≤ N₀ ∧
      ∀ {n w : ℕ}, N₀ ≤ n → W₀ ≤ w →
        let s := (w : ℝ) * Real.sqrt χ / Real.sqrt n
        smin ≤ s → s ≤ smax →
        ∃ m : ℕ, |Real.log m - binaryRate D V ε w| ≤ L ∧
          KeylessMeasure B W ε n (fun R =>
            1 - α - (floorMDH α s (floorSelf b (binaryVariance W) w) + C / Real.sqrt w) ≤
              testingBeta rand α (iidDist Q₀ n) R) m := by
  intro Q₀ Q₁ D V b χ
  have hχ : 0 < χ := chi_pos_of_ne Q₁ Q₀ hw_pos hne
  have hsmax_pos : 0 < smax := hsmin.trans_le hsmax
  let a := stdNormalCDF (b / Real.sqrt (binaryVariance W))
  have ha0 : 0 < a := (multiTesting_range _).1
  have ha1 : a ≤ 1 := (multiTesting_range _).2.le
  let t := gaussQinv α
  let lmin := a * Real.exp (-|t| * smax - smax ^ 2 / 2)
  let lmax := Real.exp (|t| * smax)
  have hlmin : 0 < lmin := by unfold lmin; positivity
  have hlmax : lmin ≤ lmax := by
    unfold lmin lmax
    calc
      a * Real.exp (-|t| * smax - smax ^ 2 / 2)
          ≤ 1 * Real.exp (|t| * smax) := by
            apply mul_le_mul ha1 (Real.exp_le_exp.mpr _) (Real.exp_pos _).le zero_le_one
            have : 0 ≤ |t| * smax := by positivity
            nlinarith [sq_nonneg smax]
      _ = Real.exp (|t| * smax) := one_mul _
  obtain ⟨Cref, hCref, Nref, hNref, href⟩ := reference_posPart_md_uniform Q₀ Q₁ hw_pos hne hα hα' hsmax_pos
  obtain ⟨Clog, hClog, Nlog, hNlog, hlog⟩ := adaptiveLog_compact_uniform Q₀ Q₁ hw_pos hne
    hsmin hsmax ha0 ha1 hlmin hlmax
  obtain ⟨Cpos, hCpos, L, hL, Wpos, Npos, hWpos, hNpos, hpos⟩ := keyless_adaptive_posPart B W hb hw_pos
    hne hD hDE hVb hVw hε hε' hsmax_pos (hlmin.trans_le hlmax) hClog.le
  let C₀ := smax / Real.sqrt χ
  refine ⟨Cpos + Cref * C₀, by positivity, L, hL, Wpos, max Npos (max Nref Nlog), hWpos,
    hNpos.trans (le_max_left _ _), ?_⟩
  intro n w hn hw s hs1 hs2
  have hn_pos_n : Npos ≤ n := (le_max_left _ _).trans hn
  have hn_ref : Nref ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_log : Nlog ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hw1 : 1 ≤ w := hWpos.trans hw
  let r := floorSelf b (binaryVariance W) w
  have hr_ge : a ≤ r := by
    unfold r floorSelf a
    have hlog_nn : 0 ≤ Real.log w := Real.log_nonneg (Nat.one_le_cast.mpr hw1)
    have hle : b / Real.sqrt (binaryVariance W) ≤ (b + Real.log w / (2 * Real.sqrt w)) / Real.sqrt (binaryVariance W) :=
      div_le_div_of_nonneg_right (by linarith [div_nonneg hlog_nn (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt w)])
        (Real.sqrt_nonneg _)
    have hmono : Monotone stdNormalCDF := monotone_of_deriv_nonneg
      (fun x => (hasDerivAt_stdNormalCDF x).differentiableAt)
      (fun x => by rw [(hasDerivAt_stdNormalCDF x).deriv]; exact (stdNormalPDF_pos x).le)
    exact hmono hle
  have hr_le : r ≤ 1 := (multiTesting_range _).2.le
  have hr_pos : 0 < r := ha0.trans_le hr_ge
  let lam := r * Real.exp (s * t - s ^ 2 / 2)
  have hs_pos : 0 < s := hsmin.trans_le hs1
  have hlam_ge : lmin ≤ lam := by
    unfold lmin lam
    apply mul_le_mul hr_ge (Real.exp_le_exp.mpr _) (Real.exp_pos _).le hr_pos.le
    have h1 : -|t| * s ≤ s * t := by nlinarith [neg_abs_le t]
    have h2 : -|t| * smax ≤ -|t| * s := by nlinarith [abs_nonneg t]
    have h3 : s ^ 2 ≤ smax ^ 2 := pow_le_pow_left₀ hs_pos.le hs2 2
    linarith
  have hlam_le : lam ≤ lmax := by
    unfold lam lmax
    calc
      r * Real.exp (s * t - s ^ 2 / 2) ≤ 1 * Real.exp (|t| * smax) := by
        apply mul_le_mul hr_le (Real.exp_le_exp.mpr _) (Real.exp_pos _).le zero_le_one
        have h1 : s * t ≤ |t| * s := by nlinarith [le_abs_self t]
        have h2 : |t| * s ≤ |t| * smax := mul_le_mul_of_nonneg_left hs2 (abs_nonneg t)
        linarith [sq_nonneg s]
      _ = Real.exp (|t| * smax) := one_mul _
  obtain ⟨hs, href_le⟩ := href n hn_ref w hw1 hs2
  have hlog_le := hlog n hn_log w hw1 hs1 hs2 hs r lam hr_ge hr_le hlam_ge hlam_le
  obtain ⟨m, hm_log, hcode⟩ := hpos hn_pos_n hw hs2 hs (hlmin.trans_le hlam_ge) hlam_le hlog_le
  refine ⟨m, hm_log, ?_⟩
  obtain ⟨hmp, enc, dec, herr, hcov⟩ := hcode
  haveI : Nonempty (Fin m) := ⟨⟨0, hmp⟩⟩
  refine ⟨hmp, enc, dec, herr, ?_⟩
  have hbeta := testingBeta_ge_of_posPart rand (codebookWardenLaw W ProbDist.uniform enc)
    (iidDist Q₀ n) hα.le (hlmin.trans_le hlam_ge).le
  have href_w := href_le r hr_pos hr_le
  have h1 : Cref / Real.sqrt n ≤ Cref * C₀ / Real.sqrt w := by
    have hwn_le : (w : ℝ) ≤ C₀ * Real.sqrt n := by
      unfold C₀
      have := (div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hNref.trans_le hn_ref)))).mp hs2
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hχ)]; exact this
    have hsq : Real.sqrt w ≤ C₀ * Real.sqrt n := by
      have : Real.sqrt w ≤ (w : ℝ) := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg w,
        by nlinarith [show (1 : ℝ) ≤ w by exact_mod_cast hw1]⟩
      exact this.trans hwn_le
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hNref.trans_le hn_ref)))
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hw1))]
    nlinarith [hCref]
  have hsum_div : (Cpos + Cref * C₀) / Real.sqrt w = Cpos / Real.sqrt w + Cref * C₀ / Real.sqrt w := by ring
  linarith [hbeta, hcov, href_w, h1, hsum_div]

end

open Lean in
run_cmd do
  for decl in [``keyless_adaptive_posPart, ``keyless_adaptive_tv_compact,
      ``keyless_adaptive_tv_shrinking, ``keyless_adaptive_md_compact] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
