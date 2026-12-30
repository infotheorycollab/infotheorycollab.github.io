import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ChristoffelDarbouxCertificate
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.DelsarteRateBounds
import Lean.Util.CollectAxioms

/-! # Passage from the finite Christoffel–Darboux certificate to the LP exponent -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter Set
open scoped Topology

private lemma cd_floor_degrees {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1 / 2) :
    ∀ᶠ n : ℕ in atTop,
      let t := ⌊τ * (n : ℝ)⌋₊
      1 ≤ t ∧ 2 * t + 1 ≤ n := by
  have hGap : 0 < 1 - 2 * τ := by linarith
  filter_upwards [(tendsto_nat_floor_mul_atTop τ hτ₀).eventually (eventually_ge_atTop (1 : ℕ)),
    eventually_ge_atTop ⌈1 / (1 - 2 * τ)⌉₊] with n hSmall hn
  have hMargin : 1 ≤ (n : ℝ) * (1 - 2 * τ) := (div_le_iff₀ hGap).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
  have hFloor : (⌊τ * (n : ℝ)⌋₊ : ℝ) ≤ τ * (n : ℝ) := Nat.floor_le (by positivity)
  refine ⟨hSmall, ?_⟩
  exact_mod_cast (show (2 : ℝ) * (⌊τ * (n : ℝ)⌋₊ : ℝ) + 1 ≤ n by linarith)

private lemma cd_diagonal_eventually_small {τ R C : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1 / 2)
    (hC : 0 < C) (hRate : h2 τ < R) :
    ∀ᶠ n : ℕ in atTop, 2 * (C * (n.choose ⌊τ * (n : ℝ)⌋₊ : ℝ)) ≤ Mn n R := by
  have hDiag := tendsto_log2_choose_floor hτ₀.le (by linarith : τ ≤ 1)
  have hMargin : Tendsto (fun n : ℕ =>
      log2 (2 * C) / (n : ℝ) + log2 (n.choose ⌊τ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ))
      atTop (𝓝 (h2 τ)) := by
    simpa only [zero_add] using (tendsto_const_div_atTop_nhds_zero_nat (log2 (2 * C))).add hDiag
  filter_upwards [hMargin.eventually (Iio_mem_nhds hRate), cd_floor_degrees hτ₀ hτ₁,
    eventually_gt_atTop (0 : ℕ)] with n hLog hDegrees hn
  let t := ⌊τ * (n : ℝ)⌋₊
  have ht : t ≤ n := by have := hDegrees.2; omega
  have hChoose : 0 < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogDiag : log2 (2 * (C * (n.choose t : ℝ))) < (n : ℝ) * R := by
    change log2 (2 * C) / (n : ℝ) + log2 (n.choose t : ℝ) / (n : ℝ) < R at hLog
    rw [← add_div] at hLog
    rw [← mul_assoc, log2_mul (by positivity) hChoose.ne']
    simpa only [mul_comm R (n : ℝ)] using (div_lt_iff₀ hn').mp hLog
  apply le_trans _ (Nat.le_ceil _)
  by_contra! h
  have hPow := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) h.le
  rw [log2_rpow (by norm_num), log2_two, mul_one] at hPow
  exact (not_lt_of_ge hPow) hLogDiag

private theorem cd_intermediate_exponent {z R τ τ' : ℝ}
    (hz₀ : 0 < z) (hz₁ : z < 1) (hR₀ : 0 < R) (hR₁ : R < 1)
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1 / 2) (hτ'₀ : 0 < τ') (hτ' : τ' < τ)
    (hCut : τ' < tau1 z) (hRate : h2 τ < R) :
    FD_plus z R ≤ Gz z (1 / 2 - Real.sqrt (τ' * (1 - τ'))) - R - h2 τ -
      2 * τ * log2 (Real.sqrt (τ' / (1 - τ'))) - log2 (1 - τ') := by
  let r := Real.sqrt (τ' / (1 - τ'))
  let δ := 1 / 2 - Real.sqrt (τ' * (1 - τ'))
  let t (n : ℕ) := ⌊τ * (n : ℝ)⌋₊
  have hτ'₁ := hτ'.trans hτ₁
  obtain ⟨hr₀, hr₁, hδ, _, _, hRatio⟩ := cauchy_circle_r_identities hτ'₀ hτ'₁ hz₀ hz₁
  have hBase := (hRatio hCut).le
  change δ = 1 / 2 - r / (1 + r ^ 2) at hδ
  have hGap : 1 / 2 - Real.sqrt (τ * (1 - τ)) < δ := by
    have hProduct : τ' * (1 - τ') < τ * (1 - τ) := by
      nlinarith only [mul_pos (sub_pos.mpr hτ') (show 0 < 1 - τ - τ' by linarith)]
    have hSquare := Real.sqrt_lt_sqrt (mul_nonneg hτ'₀.le (by linarith)) hProduct
    dsimp only [δ]
    linarith
  have hBracket := krawtchouk_tridiagonal_root_bracket hτ₀ hτ₁ hGap
  obtain ⟨c, hc, hLinear⟩ := eventually_krawtchouk_smallestRoot_linear hτ₀ hτ₁
  let d (n : ℕ) : ℝ := (2 / c) * (n.choose (t n) : ℝ)
  let B (n : ℕ) : ℝ := christoffelDarbouxCutoffEnvelope r z δ n (t n)
  have hDiagonalSmall := cd_diagonal_eventually_small (C := 2 / c) hτ₀ hτ₁
    (div_pos (by norm_num) hc) hRate
  have hFinite : ∀ᶠ n : ℕ in atTop,
      0 < B n ∧ 2 * d n ≤ (Mn n R : ℝ) ∧ ∀ {A : Fin (n + 1) → ℝ},
        DelsarteFeasible n (Mn n R : ℝ) A →
          (Mn n R : ℝ) ≤ d n + 2 * B n * delsarteEnergy z A := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), cd_floor_degrees hτ₀ hτ₁, hLinear, hBracket,
      hDiagonalSmall] with n hn hDeg hLin hBracketN hDiag
    change 1 ≤ t n ∧ 2 * t n + 1 ≤ n at hDeg
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hRoot₀ : 0 < krawtchoukSmallestRoot n (t n) := (mul_pos hc hn').trans_le hLin
    have hRoot : krawtchoukSmallestRoot n (t n - 1) ≤ (1 / 2 - r / (1 + r ^ 2)) * (n : ℝ) := by
      rw [← hδ]
      exact hBracketN.2.2.2.2.le
    obtain ⟨a, hLower, _, hEnergy⟩ :=
      christoffelDarboux_energy_finite hDeg.1 hDeg.2 hr₀ hr₁ hz₀ hBase hRoot₀ hRoot
    have ha : 0 < a := hRoot₀.trans hLower
    have hDiagLe : 2 * ((n - t n : ℕ) : ℝ) / a * (n.choose (t n) : ℝ) ≤ d n := by
      have hnSub : ((n - t n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n (t n)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply (div_le_iff₀ ha).mpr
      calc
        _ ≤ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hnSub (by norm_num)
        _ = (2 / c) * (c * (n : ℝ)) := by field_simp [hc.ne']
        _ ≤ (2 / c) * a := mul_le_mul_of_nonneg_left (hLin.trans hLower.le) (by positivity)
    have hChoose : 0 < (n.choose (t n) : ℝ) := by
      exact_mod_cast Nat.choose_pos (show t n ≤ n by have := hDeg.2; omega)
    have hB₀ : 0 < B n := by
      change 0 < (n : ℝ) *
        (max 1 (Real.log ((1 + r) / (1 - r)) + Real.pi) * (1 + r⁻¹) ^ 2 / 2) /
        (n.choose (t n) : ℝ) * ((1 + r) ^ (2 * n) / r ^ (2 * t n)) *
        (((1 - r) ^ 2) / ((1 + r) ^ 2 * z)) ^ (δ * (n : ℝ))
      have hMax : 0 < max 1 (Real.log ((1 + r) / (1 - r)) + Real.pi) :=
        zero_lt_one.trans_le (le_max_left _ _)
      have hBase₀ := zero_lt_one.trans_le hBase
      positivity
    refine ⟨hB₀, hDiag, ?_⟩
    intro A hA
    have h := hEnergy hA
    rw [← hδ] at h
    change (Mn n R : ℝ) ≤ 2 * ((n - t n : ℕ) : ℝ) / a * (n.choose (t n) : ℝ) +
      2 * B n * delsarteEnergy z A at h
    exact h.trans (add_le_add hDiagLe le_rfl)
  have hResult := FD_plus_le_of_finite_energy_envelopes hz₀ hz₁.le hR₀ hR₁.le d B hFinite
    (tendsto_christoffelDarbouxCutoffEnvelope hτ₀ hτ₁ hτ'₀ hτ'₁ hz₀ hz₁)
  linarith only [hResult]

/-- The unconditional upper bound with the actual inverse MRRW distance. -/
theorem FD_plus_christoffelDarboux_bound {z R dLP : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1)
    (hR : R ∈ Ioo (0 : ℝ) 1) (hdLP : dLP ∈ Icc (0 : ℝ) (1 / 2))
    (hMRRW : MRRW1 dLP = R) :
    FD_plus z R ≤ Gz z (max (qParam z) dLP) - R := by
  obtain ⟨τR, hτR, hEnt⟩ := exists_cd_entropy_inverse hR
  refine cd_finish_scalar_upper_bound hz₀ hz₁ hτR hEnt hdLP hMRRW ?_
  intro τ hτ τ' hτ'
  have hτlt : τ < τR := hτ.2.trans_le (min_le_left _ _)
  have hτ₁ : τ < 1 / 2 := hτlt.trans hτR.2
  have hCut : τ' < tau1 z := hτ'.2.trans (hτ.2.trans_le (min_le_right _ _))
  have hRate : h2 τ < R := by
    rw [← hEnt]
    exact h2_strictMonoOn ⟨hτ.1.le, hτ₁.le⟩ ⟨hτR.1.le, hτR.2.le⟩ hτlt
  exact cd_intermediate_exponent hz₀ hz₁ hR.1 hR.2 hτ.1 hτ₁ hτ'.1 hτ'.2 hCut hRate

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  let extra := (← collectAxioms ``FD_plus_christoffelDarboux_bound).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "FD_plus_christoffelDarboux_bound depends on disallowed axioms: {extra}"
