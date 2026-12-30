import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianShift
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.ConePairEnergy
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Finite-block Gaussian power comparison with the original AWGN code model. -/

open Finset Filter MeasureTheory Set
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory InfoTheory.Known.GaussianChannel InfoTheory.Problems.AwgnReliabilityLowRate

/-- A uniform Euclidean displacement bound gives the same Hölder comparison for
average block error as for a single measurable error event. -/
theorem awgn_avg_error_shift_holder {n M : ℕ} (hM : 1 ≤ M) {C D : AwgnCode n M}
    (hdec : C.decoder = D.decoder) {V a : ℝ} (ha : 1 < a)
    (hV : ∀ i, sqDist (C.encoder i) (D.encoder i) ≤ V) :
    (awgnAvgErrorProb D 1).toReal ≤ Real.exp ((a - 1) * V / 2) *
      (awgnAvgErrorProb C 1).toReal ^ (1 / Real.conjExponent a) := by
  let b := 1 / Real.conjExponent a
  let H := Real.exp ((a - 1) * V / 2)
  let w := (M : ℝ)⁻¹
  let p (i : Fin M) := (awgnErrorProb C 1 i).toReal
  let q (i : Fin M) := (awgnErrorProb D 1 i).toReal
  have hconj := Real.HolderConjugate.conjExponent ha
  have hb0 : 0 ≤ b := one_div_nonneg.mpr hconj.right_pos.le
  have hb1 : b ≤ 1 := (div_le_one hconj.right_pos).mpr hconj.symm.lt.le
  have hpoint (i : Fin M) : q i ≤ H * p i ^ b := by
    let δ := C.encoder i - D.encoder i
    let B : Set (Fin n → ℝ) := {y | D.decoder (D.encoder i + y) ≠ i}
    have hB : MeasurableSet B :=
      ((D.measurable_decoder.comp (measurable_const_add (D.encoder i)))
        (measurableSet_singleton i)).compl
    have hCball : awgnBlockLaw n 1 δ B = awgnErrorProb C 1 i := by
      rw [awgnBlockLaw_eq_map, Measure.map_apply (measurable_const_add _) hB]
      unfold awgnErrorProb
      congr 1
      ext y
      have hshift : D.encoder i + (δ + y) = C.encoder i + y := by dsimp [δ]; abel
      simp [B, hshift, hdec]
    have hDball : awgnRefLaw n 1 B = awgnErrorProb D 1 i := rfl
    have h := gaussian_shift_event_holder δ hB ha
    rw [hCball, hDball] at h
    have hf : awgnErrorProb C 1 i ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (awgnErrorProb_le_one C 1 i)
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hb0 hf)) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ← ENNReal.toReal_rpow] at hreal
    refine hreal.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity))
    have hsum : (∑ j, δ j ^ 2) ≤ V := hV i
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by linarith)) (by norm_num)
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hsumw : ∑ _ : Fin M, w = 1 := by
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    simp [w, hM0]
  have hjensen : (∑ i : Fin M, w * p i ^ b) ≤ (∑ i : Fin M, w * p i) ^ b := by
    simpa only [smul_eq_mul] using (Real.concaveOn_rpow hb0 hb1).le_map_sum
      (t := Finset.univ) (w := fun _ : Fin M => w) (p := p)
      (fun _ _ => hw0) hsumw (fun _ _ => ENNReal.toReal_nonneg)
  rw [awgnAvgErrorProb_toReal D, awgnAvgErrorProb_toReal C, one_div, mul_sum, mul_sum]
  change (∑ i, w * q i) ≤ H * (∑ i, w * p i) ^ b
  calc
    (∑ i, w * q i) ≤ ∑ i, w * (H * p i ^ b) :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpoint i) hw0)
    _ = H * ∑ i, w * p i ^ b := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ H * (∑ i, w * p i) ^ b := mul_le_mul_of_nonneg_left hjensen (Real.exp_pos _).le

/-- The square root of the negative log of the optimum block error has an exact
finite-block Lipschitz bound in the square root of the power. -/
theorem awgnMinError_sqrt_neg_log_power {n M : ℕ} (hM : 2 ≤ M) {P₁ P₂ : ℝ}
    (hP₁ : 0 < P₁) (hP : P₁ ≤ P₂) :
    Real.sqrt (-Real.log (awgnMinError n M P₂).toReal) ≤
      Real.sqrt (-Real.log (awgnMinError n M P₁).toReal) +
        Real.sqrt ((n : ℝ) * (Real.sqrt P₂ - Real.sqrt P₁) ^ 2 / 2) := by
  have hP₂ := hP₁.trans_le hP
  let V := (n : ℝ) * (Real.sqrt P₂ - Real.sqrt P₁) ^ 2
  have hV : 0 ≤ V := by dsimp [V]; positivity
  let p₁ := awgnMinError n M P₁
  let p₂ := awgnMinError n M P₂
  have h₁one : p₁ ≤ 1 := awgnMinError_le_one_local hP₁.le (by omega)
  have h₂one : p₂ ≤ 1 := awgnMinError_le_one_local hP₂.le (by omega)
  have h₁fin := ne_top_of_le_ne_top ENNReal.one_ne_top h₁one
  have h₂fin := ne_top_of_le_ne_top ENNReal.one_ne_top h₂one
  have hp₁ : 0 < p₁.toReal := by
    have h := ENNReal.toReal_mono h₁fin
      (InfoTheory.PaperProofs.AwgnReliabilityFinite.awgnMinError_ge (n := n) (P := P₁) hM)
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    exact (by positivity : 0 < (1 / 2 : ℝ) * Real.exp (-(4 * ((n : ℝ) * P₁) + 2))).trans_le h
  let A := -Real.log p₁.toReal
  have hA : 0 ≤ A := by
    dsimp [A]
    exact neg_nonneg.mpr (Real.log_nonpos (ENNReal.toReal_nonneg) (by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top h₁one))
  let Bmax := (Real.sqrt A + Real.sqrt (V / 2)) ^ 2
  have hmin : ENNReal.ofReal (Real.exp (-Bmax)) ≤ p₂ := by
    apply le_sInf
    rintro _ ⟨C, hC, rfl⟩
    let c := Real.sqrt P₁ / Real.sqrt P₂
    have hcden : (Real.sqrt P₂) ≠ 0 := (Real.sqrt_pos.mpr hP₂).ne'
    let D : AwgnCode n M :=
      { encoder := fun i j => c * C.encoder i j
        decoder := C.decoder
        measurable_decoder := C.measurable_decoder }
    have hcP : c ^ 2 * P₂ = P₁ := by
      dsimp [c]
      rw [div_pow, Real.sq_sqrt hP₁.le, Real.sq_sqrt hP₂.le]
      field_simp [hP₂.ne']
    have hD : D.SatisfiesPower P₁ := by
      intro i
      change (∑ j, (c * C.encoder i j) ^ 2) ≤ (n : ℝ) * P₁
      simp only [mul_pow, ← mul_sum]
      calc
        c ^ 2 * ∑ j, (C.encoder i j) ^ 2 ≤ c ^ 2 * ((n : ℝ) * P₂) :=
          mul_le_mul_of_nonneg_left (hC i) (sq_nonneg c)
        _ = _ := by rw [mul_left_comm, hcP]
    have hΔ : (1 - c) ^ 2 * P₂ = (Real.sqrt P₂ - Real.sqrt P₁) ^ 2 := by
      have h : (1 - c) * Real.sqrt P₂ = Real.sqrt P₂ - Real.sqrt P₁ := by
        dsimp [c]
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hcden]
      calc
        (1 - c) ^ 2 * P₂ = (1 - c) ^ 2 * (Real.sqrt P₂) ^ 2 := by rw [Real.sq_sqrt hP₂.le]
        _ = ((1 - c) * Real.sqrt P₂) ^ 2 := by rw [mul_pow]
        _ = (Real.sqrt P₂ - Real.sqrt P₁) ^ 2 := by rw [h]
    have hVcode (i : Fin M) : sqDist (C.encoder i) (D.encoder i) ≤ V := by
      unfold sqDist
      have hcoord (j : Fin n) : C.encoder i j - D.encoder i j = (1 - c) * C.encoder i j := by
        dsimp [D]; ring
      simp_rw [hcoord, mul_pow, ← mul_sum]
      calc
        (1 - c) ^ 2 * ∑ j, (C.encoder i j) ^ 2 ≤ (1 - c) ^ 2 * ((n : ℝ) * P₂) :=
          mul_le_mul_of_nonneg_left (hC i) (sq_nonneg (1 - c))
        _ = V := by rw [mul_left_comm, hΔ]
    let pc := (awgnAvgErrorProb C 1).toReal
    have hpc : 0 < pc := by
      have h := InfoTheory.PaperProofs.AwgnReliabilityFinite.avgErrorProb_ge hM C hC
      exact (by positivity : 0 < (1 / 2 : ℝ) * Real.exp (-(4 * ((n : ℝ) * P₂) + 2))).trans_le h
    have hpc1 : pc ≤ 1 := by
      dsimp only [pc]
      rw [awgnAvgErrorProb_toReal]
      have hs : ∑ i : Fin M, (awgnErrorProb C 1 i).toReal ≤ ∑ _i : Fin M, (1 : ℝ) :=
        sum_le_sum fun i _ => by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top (awgnErrorProb_le_one C 1 i)
      have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      calc
        (1 / (M : ℝ)) * ∑ i, (awgnErrorProb C 1 i).toReal ≤
            (1 / (M : ℝ)) * ∑ _i : Fin M, (1 : ℝ) := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 1 := by simp [hMpos.ne']
    let B := -Real.log pc
    have hB0 : 0 ≤ B := neg_nonneg.mpr (Real.log_nonpos hpc.le hpc1)
    have halpha (t : ℝ) (ht : 0 < t) : B ≤ (1 + 1 / t) * A + (1 + t) * (V / 2) := by
      let a := 1 + t
      have ha : 1 < a := by dsimp [a]; linarith
      have ha0 : 0 < a := by linarith
      have hpD : p₁.toReal ≤ (awgnAvgErrorProb D 1).toReal :=
        ENNReal.toReal_mono (awgnAvgErrorProb_ne_top (by omega) D 1) (sInf_le ⟨D, hD, rfl⟩)
      have hq := hpD.trans (awgn_avg_error_shift_holder (by omega : 1 ≤ M)
        (C := C) (D := D) rfl ha hVcode)
      have hlog := Real.log_le_log hp₁ hq
      change Real.log p₁.toReal ≤ Real.log (Real.exp ((a - 1) * V / 2) *
        pc ^ (1 / Real.conjExponent a)) at hlog
      rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hpc _).ne', Real.log_exp,
        Real.log_rpow hpc] at hlog
      have hconj : 1 / Real.conjExponent a = t / a := by
        dsimp [Real.conjExponent, a]
        ring_nf
        field_simp [ht.ne', ha0.ne'] <;> ring
      rw [hconj] at hlog
      calc
        B ≤ (A + t * (V / 2)) / (t / a) := by
          apply (le_div_iff₀ (div_pos ht ha0)).2
          dsimp [A, B, a] at hlog ⊢
          nlinarith
        _ = _ := by dsimp [a]; field_simp [ht.ne']; ring
    have hroot := sqrt_le_add_sqrt_of_holder_log hA (by positivity : 0 ≤ V / 2) halpha
    have hB : B ≤ Bmax := by
      rw [← Real.sq_sqrt hB0]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
    have hlow : Real.exp (-Bmax) ≤ pc := by
      rw [← Real.exp_log hpc]
      exact Real.exp_le_exp.mpr (by dsimp [B] at hB; linarith)
    exact (ENNReal.ofReal_le_iff_le_toReal (awgnAvgErrorProb_ne_top (by omega) C 1)).2 hlow
  have hreal := ENNReal.toReal_mono h₂fin hmin
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  have hlog := Real.log_le_log (Real.exp_pos _) hreal
  rw [Real.log_exp] at hlog
  change Real.sqrt (-Real.log p₂.toReal) ≤ Real.sqrt A + Real.sqrt (V / 2)
  calc
    Real.sqrt (-Real.log p₂.toReal) ≤ Real.sqrt Bmax := Real.sqrt_le_sqrt (by linarith)
    _ = _ := Real.sqrt_sq (by positivity)


/-- At the exact ceiling message count, the finite-block reliability exponent
increases with power and its square root is `1 / √2`-Lipschitz in the square root
of power. -/
theorem Fn_sqrt_power_comparison {n : ℕ} {R P₁ P₂ : ℝ}
    (hn : 1 ≤ n) (hR : 0 < R) (hP₁ : 0 < P₁) (hP : P₁ ≤ P₂) :
    0 ≤ Fn n R P₁ ∧ Fn n R P₁ ≤ Fn n R P₂ ∧
      Real.sqrt (Fn n R P₂) - Real.sqrt (Fn n R P₁) ≤
        (Real.sqrt P₂ - Real.sqrt P₁) / Real.sqrt 2 := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hM : 2 ≤ Mn n R :=
    InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp hn hR
  have hFirstFinite : awgnMinError n (Mn n R) P₁ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (awgnMinError_le_one_local hP₁.le (by omega))
  have hRealOrder := ENNReal.toReal_mono hFirstFinite
    (InfoTheory.PaperProofs.AwgnReliabilityFinite.awgnMinError_anti (n := n) (M := Mn n R) hP)
  have hSecondFinite : awgnMinError n (Mn n R) P₂ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (awgnMinError_le_one_local (hP₁.le.trans hP) (by omega))
  have hSecondPositive : 0 < (awgnMinError n (Mn n R) P₂).toReal := by
    have hBound := ENNReal.toReal_mono hSecondFinite
      (InfoTheory.PaperProofs.AwgnReliabilityFinite.awgnMinError_ge (n := n) (P := P₂) hM)
    rw [ENNReal.toReal_ofReal (by positivity)] at hBound
    exact (by positivity : 0 < (1 / 2 : ℝ) * Real.exp (-(4 * ((n : ℝ) * P₂) + 2))).trans_le hBound
  have hMono : Fn n R P₁ ≤ Fn n R P₂ := by
    unfold Fn
    exact mul_le_mul_of_nonpos_left (Real.log_le_log hSecondPositive hRealOrder)
      (neg_nonpos.mpr (by positivity))
  have hSqrt (P : ℝ) : Real.sqrt (Fn n R P) =
      Real.sqrt (-Real.log (awgnMinError n (Mn n R) P).toReal) / Real.sqrt n := by
    unfold Fn
    rw [neg_mul, ← mul_neg, Real.sqrt_mul (by positivity : 0 ≤ 1 / (n : ℝ)),
      Real.sqrt_div (by norm_num : 0 ≤ (1 : ℝ)), Real.sqrt_one, one_div_mul_eq_div]
  have hScale : Real.sqrt ((n : ℝ) * (Real.sqrt P₂ - Real.sqrt P₁) ^ 2 / 2) =
      Real.sqrt n * ((Real.sqrt P₂ - Real.sqrt P₁) / Real.sqrt 2) := by
    rw [mul_div_assoc, Real.sqrt_mul hn_pos.le, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (sub_nonneg.mpr (Real.sqrt_le_sqrt hP))]
  refine ⟨Fn_nonneg hn hR hP₁, hMono, ?_⟩
  have hShift := awgnMinError_sqrt_neg_log_power (n := n) hM hP₁ hP
  rw [hScale] at hShift
  rw [hSqrt P₂, hSqrt P₁, ← sub_div]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)).2
  rw [mul_comm _ (Real.sqrt n)]
  linarith only [hShift]

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
