module
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.Step3Final
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.HankelParseval
public import Mathlib.Order.LiminfLimsup

/-!
# Unconditional Asymptotic Blocklength Lower Bound (Theorem 2 & Corollary 1)

Formalizes Theorem 2 (`thm:asymptotic`) and Corollary 1 (`cor:phase_asymp`) of
*Permutation-Invariant Quantum Codes: Length Bounds and Transversal Phase Gates*:
- Step 1 (`step1_discrete_cdc_zero_tail`, imported from `Step23Transfer`): discrete Carré-du-Champ
  test function `F = G₀^2 + (n(n+1)/d^2) Γ(G₁, G₁)`, proving `(2 a_max)(2 a_max + 1) < 2 d(d+1)`,
  zero-tail nonpositivity `Fhat_L ≤ 0` for all `L > L_*`, and `L_* / d < 1.45` (`d ≥ 6`).
- Steps 2–3 (`compactWindowTransfer_HCont`, discharging `CompactWindowTransfer` via `CompactTransfer`,
  `Step23Transfer`, `Step3BulkTransfer`, and `Step3Final`): concrete bulk/tail discrete-to-continuous
  transfer bounds for `(HCont, hCont)`.
- Step 4 & Distance Reduction (`thm_asymptotic_compact_window`, `thm_asymptotic`):
  combining Step 1, Lemma 1 (`CertDualBoxes HCont hCont`), Steps 2–3 (`compactWindowTransfer_HCont`),
  and Theorem 1 (Version A + Distance-Reduction Lemma) to prove `c_PI(K) ≥ C_* K` for every `K ≥ 2`.
- Corollary 1 (`cor_phase_asymp`): `c_PI(2; m) ≥ c_PI(2) ≥ 2 C_* > 2.1824752` for all `m ≥ 2`.
-/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
open Finset

/-! ### Step 4 & Theorem 2: Compact-Window Contradiction and Asymptotic Bound -/

/-- Packaging the compact-window bulk/tail transfer bounds (`eq:inner_ptwise` and
`eq:unif_compact` from Steps 2–3 of Theorem 2) for a fixed `(K, r_max)` with `1 < r_max < C_*`. -/
structure CompactWindowTransfer (K : ℕ) (r_max : ℝ) (H h : ℝ → ℝ) where
  C_in : ℝ
  C_unif : ℝ
  L_H : ℝ
  hC_in : 0 ≤ C_in
  hC_unif : 0 ≤ C_unif
  hL_H : 0 ≤ L_H
  H_lip : ∀ v₁ v₂ : ℝ, 0 ≤ v₁ → v₁ ≤ 2.3 → 0 ≤ v₂ → v₂ ≤ 2.3 →
    |H v₁ - H v₂| ≤ L_H * |v₁ - v₂|
  inner_ptwise : ∀ (d n : ℕ) (_S : SphericalTensorSystem n), 32 ≤ d →
    (K : ℝ) * (d : ℝ) ^ 2 / 4 ≤ (n : ℝ) → (n : ℝ) ≤ r_max * ((K : ℝ) * (d : ℝ) ^ 2 / 4) →
    ∀ L' : Fin (n + 1), L'.val < d →
      |FDisc d n L' / (d : ℝ) ^ 2 - H ((d : ℝ) * Real.sqrt (racahX n L'.val))| ≤ C_in / (d : ℝ)
  unif_compact : ∀ (d n : ℕ) (_S : SphericalTensorSystem n), 32 ≤ d →
    (K : ℝ) * (d : ℝ) ^ 2 / 4 ≤ (n : ℝ) → (n : ℝ) ≤ r_max * ((K : ℝ) * (d : ℝ) ^ 2 / 4) →
    ∀ L : Fin (n + 1), L.val ≤ LstarDisc d →
      |racahHat n (FDisc d n) L - h ((L.val : ℝ) / (d : ℝ))| ≤
        C_unif / ((d : ℝ) ^ ((2 : ℝ) / 5))

/-- **Steps 2–3 of Theorem 2 (Discharged):** Unconditionally constructs
`CompactWindowTransfer K r_max HCont hCont` for every `K ≥ 2` and `r_max > 1`, connecting
`HCont_lipschitz`, `step3_inner_ptwise`, and `step3_unif_compact`. -/
theorem compactWindowTransfer_HCont {K : ℕ} (hK : 2 ≤ K) {r_max : ℝ} (hr1 : 1 < r_max) :
    Nonempty (CompactWindowTransfer K r_max HCont hCont) := by
  let R : ℝ := max 1 (r_max * (K : ℝ) / 4)
  have hR : 1 ≤ R := le_max_left _ _
  obtain ⟨C_in, hC_in, hin⟩ := step3_inner_ptwise R hR
  obtain ⟨C_unif, hC_unif, hunif⟩ := step3_unif_compact hK hr1
  refine ⟨{
    C_in := C_in
    C_unif := C_unif
    L_H := 11600
    hC_in := hC_in
    hC_unif := hC_unif
    hL_H := by norm_num
    H_lip := fun v₁ v₂ _ _ _ _ => HCont_lipschitz v₁ v₂
    inner_ptwise := fun d n S hd hn_lo hn_hi L' hL'd => by
      have hn : d ^ 2 / 2 ≤ n := by
        have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        have h1 : (d : ℝ) ^ 2 / 2 ≤ (n : ℝ) := by nlinarith [sq_nonneg (d : ℝ)]
        have h2 : ((d ^ 2 / 2 : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 / 2 := by
          have : 2 * (d ^ 2 / 2) ≤ d ^ 2 := Nat.mul_div_le (d ^ 2) 2
          have : 2 * ((d ^ 2 / 2 : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast this
          linarith
        exact Nat.cast_le.mp (h2.trans h1)
      have hnR : (n : ℝ) ≤ R * (d : ℝ) ^ 2 := by
        have h1 : r_max * (K : ℝ) / 4 ≤ R := le_max_right _ _
        have h2 : r_max * ((K : ℝ) * (d : ℝ) ^ 2 / 4) = (r_max * (K : ℝ) / 4) * (d : ℝ) ^ 2 := by ring
        nlinarith [sq_nonneg (d : ℝ)]
      exact hin d n S hd hn hnR L' hL'd
    unif_compact := fun d n S hd hn_lo hn_hi L hL =>
      hunif d n S hd hn_lo hn_hi L hL
  }⟩

set_option maxHeartbeats 600000 in
/-- **Step 4 of Theorem 2 (Compact-Window Nonexistence):**
For fixed `K ≥ 2` and `1 < r_max < C_*`, combining Step 1 (`step1_discrete_cdc_zero_tail`),
Lemma 1 (`CertDualBoxes HCont hCont`), Steps 2–3 (`compactWindowTransfer_HCont`), and Theorem 1
Version A (`thm_cdc_part1_versionA_cor`) yields `d₀ ≥ 32` with `r_max (1 - 1/d₀)^2 ≥ 1` such that
no PI `((n, K, d))` code exists for `d ≥ d₀` and `K d^2 / 4 ≤ n ≤ r_max K d^2 / 4`. -/
theorem thm_asymptotic_compact_window
    (HasCode : ℕ → ℕ → ℕ → Prop)
    (hcode_enum : ∀ {n K d}, HasCode n K d →
      Nonempty (SphericalTensorSystem n) ∧
      ∃ z : Enumerators n d (K : ℝ),
        ∀ L : Fin (n + 1), z.B L = (K : ℝ) * ∑ L' : Fin (n + 1), racahC n L L' * z.A L')
    {K : ℕ} (hK : 2 ≤ K) {r_max : ℝ} (hr1 : 1 < r_max) (hrC : r_max < Cstar)
    (hcert : CertDualBoxes HCont hCont) :
    ∃ d₀ : ℕ, 32 ≤ d₀ ∧ 1 ≤ r_max * (1 - 1 / (d₀ : ℝ)) ^ 2 ∧
      ∀ d n : ℕ, d₀ ≤ d →
        (K : ℝ) * (d : ℝ) ^ 2 / 4 ≤ (n : ℝ) →
        (n : ℝ) ≤ r_max * ((K : ℝ) * (d : ℝ) ^ 2 / 4) →
        ¬ HasCode n K d := by
  obtain ⟨htransfer⟩ := compactWindowTransfer_HCont hK hr1
  have hH0v := HCont_zero
  have hh0v := hCont_zero
  have hHnn : ∀ v, 0 ≤ HCont v := fun v => add_nonneg (sq_nonneg _) (sq_nonneg _)
  set H := HCont
  set h := hCont
  have hH0_pos : 0 < H 0 := by
    rw [hH0v, lem_cert_dual_item1.2.1]; positivity
  have hh0_pos : 0 < h 0 := by
    rw [hh0v, lem_cert_dual_item1.2.2.1]; positivity
  have h4H0_h0 : 4 * H 0 / h 0 = Cstar := by
    rw [hH0v, hh0v]; exact lem_cert_dual_item1.2.2.2.1
  have hr_pos : 0 < r_max := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  -- Choose `ε > 0` small enough for all three Step 4 strict inequalities simultaneously.
  let r_mid : ℝ := (r_max + Cstar) / 2
  have hr_mid_gt : r_max < r_mid := by dsimp [r_mid]; linarith
  have hr_mid_lt : r_mid < Cstar := by dsimp [r_mid]; linarith
  have hr_mid_pos : 0 < r_mid := by linarith
  let δ1 : ℝ := (3.8e-4 : ℝ) * h 0
  let δ2 : ℝ := h 0 * (Cstar / r_mid - 1) * (37 / 100)
  let δ3 : ℝ := (Cstar - r_mid) * h 0
  have hδ1 : 0 < δ1 := by dsimp [δ1]; positivity
  have hδ2 : 0 < δ2 := by
    dsimp [δ2]
    have hcr : 1 < Cstar / r_mid := (one_lt_div hr_mid_pos).mpr hr_mid_lt
    positivity
  have hδ3 : 0 < δ3 := by dsimp [δ3]; exact mul_pos (by linarith) hh0_pos
  let M1 : ℝ := max 1 (max (htransfer.C_unif / (δ1 / 2) + 1)
    (max ((4 * htransfer.C_in + 4 * htransfer.L_H + htransfer.C_unif + 1) / (δ2 / 2) + 1)
      (max ((4 * htransfer.C_in + r_mid * htransfer.C_unif + 1) / (δ3 / 2) + 1)
        (max (htransfer.C_unif / (h 0 / 2) + 1)
          (max (4 / (r_mid - r_max) + 1)
            (max (10 / (1 - 1 / Real.sqrt r_max) + 1) 100))))))
  have hM1_ge1 : 1 ≤ M1 := le_max_left _ _
  let d₀ : ℕ := max 32 ((Nat.ceil M1) ^ 3 + 1)
  have hd₀_ge32 : 32 ≤ d₀ := le_max_left _ _
  have hd₀_ge_M1 : ∀ d : ℕ, d₀ ≤ d → M1 ≤ (d : ℝ) ^ ((2 : ℝ) / 5) ∧ M1 ≤ (d : ℝ) := by
    intro d hd
    have hceil_ge : M1 ≤ (Nat.ceil M1 : ℝ) := Nat.le_ceil M1
    have hceil_ge1 : (1 : ℝ) ≤ (Nat.ceil M1 : ℝ) := hM1_ge1.trans hceil_ge
    have hd_ge_cube : ((Nat.ceil M1 : ℝ) ^ 3) ≤ (d : ℝ) := by
      have hnat : (Nat.ceil M1) ^ 3 ≤ d := by omega
      exact_mod_cast hnat
    have hM1_le_d : M1 ≤ (d : ℝ) := by
      have hsq : (Nat.ceil M1 : ℝ) ≤ (Nat.ceil M1 : ℝ) ^ 2 := by nlinarith
      have hcube : (Nat.ceil M1 : ℝ) ≤ (Nat.ceil M1 : ℝ) ^ 3 := by nlinarith
      linarith
    have hpow : M1 ^ 5 ≤ (d : ℝ) ^ 2 := by
      have h1 : M1 ^ 5 ≤ (Nat.ceil M1 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) hceil_ge 5
      have h2 : (Nat.ceil M1 : ℝ) ^ 5 ≤ (Nat.ceil M1 : ℝ) ^ 6 := by
        calc (Nat.ceil M1 : ℝ) ^ 5 = (Nat.ceil M1 : ℝ) ^ 5 * 1 := (mul_one _).symm
          _ ≤ (Nat.ceil M1 : ℝ) ^ 5 * (Nat.ceil M1 : ℝ) :=
                mul_le_mul_of_nonneg_left hceil_ge1 (by positivity)
          _ = (Nat.ceil M1 : ℝ) ^ 6 := by ring
      have h3 : (Nat.ceil M1 : ℝ) ^ 6 = ((Nat.ceil M1 : ℝ) ^ 3) ^ 2 := by ring
      have h4 : ((Nat.ceil M1 : ℝ) ^ 3) ^ 2 ≤ (d : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hd_ge_cube 2
      linarith
    have hM1_le_d25 : M1 ≤ (d : ℝ) ^ ((2 : ℝ) / 5) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        have : 0 < d := by omega
        exact_mod_cast this
      have hrpow : (M1 ^ 5) ^ ((1 : ℝ) / 5) ≤ ((d : ℝ) ^ 2) ^ ((1 : ℝ) / 5) :=
        Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      have hL : (M1 ^ 5) ^ ((1 : ℝ) / 5) = M1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      have hR : ((d : ℝ) ^ 2) ^ ((1 : ℝ) / 5) = (d : ℝ) ^ ((2 : ℝ) / 5) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
        norm_num
      linarith
    exact ⟨hM1_le_d25, hM1_le_d⟩
  -- Check `r_max * (1 - 1 / d₀)^2 ≥ 1`.
  have hgap : 1 ≤ r_max * (1 - 1 / (d₀ : ℝ)) ^ 2 := by
    have hsr_gt1 : 1 < Real.sqrt r_max := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt r_max := Real.sqrt_lt_sqrt (by norm_num) hr1
    have hden_pos : 0 < 1 - 1 / Real.sqrt r_max := by
      have : 1 / Real.sqrt r_max < 1 := (div_lt_one (by linarith)).mpr hsr_gt1
      linarith
    have hM1_ge : 10 / (1 - 1 / Real.sqrt r_max) + 1 ≤ M1 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))
    have hd₀_ge : 10 / (1 - 1 / Real.sqrt r_max) + 1 ≤ (d₀ : ℝ) :=
      hM1_ge.trans (hd₀_ge_M1 d₀ le_rfl).2
    have h1d : 1 / (d₀ : ℝ) ≤ 1 - 1 / Real.sqrt r_max := by
      have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by positivity
      rw [div_le_iff₀ hd₀_pos]
      have h1 : 10 ≤ (d₀ : ℝ) * (1 - 1 / Real.sqrt r_max) := by
        have := (div_le_iff₀ hden_pos).mp (show 10 / (1 - 1 / Real.sqrt r_max) ≤ (d₀ : ℝ) by linarith)
        linarith
      linarith
    have hinv : 1 / Real.sqrt r_max ≤ 1 - 1 / (d₀ : ℝ) := by linarith
    have hsq : (1 / Real.sqrt r_max) ^ 2 ≤ (1 - 1 / (d₀ : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv 2
    rw [div_pow, one_pow, Real.sq_sqrt hr_pos.le] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq hr_pos.le
    rw [mul_one_div_cancel hr_pos.ne'] at hmul
    exact hmul
  refine ⟨d₀, hd₀_ge32, hgap, ?_⟩
  -- Now prove compact-window nonexistence for `d ≥ d₀`, `K d^2 / 4 ≤ n ≤ r_max K d^2 / 4`.
  intro d n hd hn_lo hn_hi hcode
  obtain ⟨⟨S⟩, z, hB⟩ := hcode_enum hcode
  have hd32 : 32 ≤ d := hd₀_ge32.trans hd
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < (K : ℝ) * (d : ℝ) ^ 2 / 4 := by positivity
    linarith
  have hM1_bounds := hd₀_ge_M1 d hd
  have hzt := step1_discrete_cdc_zero_tail hd1 S
  -- Racah transform identity `(K / (n+1)) F(L') = K ∑_L Fhat_L C_{L, L'}`:
  have hF_dual : ∀ L' : Fin (n + 1),
      ((K : ℝ) / ((n : ℝ) + 1)) * FDisc d n L' =
        (K : ℝ) * ∑ L : Fin (n + 1), racahHat n (FDisc d n) L * racahC n L L' := by
    intro L'
    have hinv := racah_inversion S (FDisc d n) L'
    rw [hinv, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    unfold racahC; ring
  -- Item 1: `racahHat n (FDisc d n) L ≤ 0` for all `d ≤ L ≤ n`.
  have htail_nonpos : ∀ L : Fin (n + 1), d ≤ L.val → racahHat n (FDisc d n) L ≤ 0 := by
    intro L hL
    by_cases hgt : LstarDisc d < L.val
    · exact hzt.2.1 L hgt
    · push Not at hgt
      have hu_lo : 1 ≤ (L.val : ℝ) / (d : ℝ) := by
        rw [one_le_div hd_pos]; exact_mod_cast hL
      have hu_hi : (L.val : ℝ) / (d : ℝ) ≤ 1.45 := by
        have h1 : (L.val : ℝ) / (d : ℝ) ≤ (LstarDisc d : ℝ) / (d : ℝ) := by
          gcongr
        exact h1.trans (LstarDisc_ratio_lt (by omega : 6 ≤ d)).le
      have hc1 := hcert.cert1_neg ((L.val : ℝ) / (d : ℝ)) hu_lo hu_hi
      have hhu : h ((L.val : ℝ) / (d : ℝ)) ≤ -δ1 := by
        have hmul := mul_le_mul_of_nonneg_right hc1 hh0_pos.le
        rw [div_mul_cancel₀ _ hh0_pos.ne'] at hmul
        dsimp [δ1]; linarith
      have herr := htransfer.unif_compact d n S hd32 hn_lo hn_hi L hgt
      have hCunif_le : htransfer.C_unif / (d : ℝ) ^ ((2 : ℝ) / 5) ≤ δ1 / 2 := by
        have hM1_c1 : htransfer.C_unif / (δ1 / 2) + 1 ≤ M1 :=
          (le_max_left _ _).trans (le_max_right _ _)
        have hd25_pos : 0 < (d : ℝ) ^ ((2 : ℝ) / 5) := Real.rpow_pos_of_pos hd_pos _
        rw [div_le_iff₀ hd25_pos]
        have h1 : htransfer.C_unif / (δ1 / 2) ≤ (d : ℝ) ^ ((2 : ℝ) / 5) := by linarith [hM1_bounds.1]
        have h2 := (div_le_iff₀ (by linarith : 0 < δ1 / 2)).mp h1
        linarith
      have habs := (abs_le.mp herr).2
      linarith
  -- Item 2: `racahHat n (FDisc d n) L' ≤ (K / (n+1)) FDisc d n L'` for `1 ≤ L' < d`.
  have hinner_ok : ∀ L' : Fin (n + 1), 1 ≤ L'.val → L'.val < d →
      racahHat n (FDisc d n) L' ≤ ((K : ℝ) / ((n : ℝ) + 1)) * FDisc d n L' := by
    intro L' hL'1 hL'd
    let u : ℝ := (L'.val : ℝ) / (d : ℝ)
    let v : ℝ := (d : ℝ) * Real.sqrt (racahX n L'.val)
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have hu1 : u ≤ 1 := by dsimp [u]; rw [div_le_one hd_pos]; exact_mod_cast hL'd.le
    -- Upper bound `v ≤ 2 u + 1 / d ≤ 2.3` (actually `v ≤ 2 * (L' + 1) / d`? Wait: `L'(L'+1) ≤ (L' + 1/2)^2`,
    -- and `n(n+1) ≥ n^2 ≥ (K d^2 / 4)^2 ≥ (d^2 / 2)^2`, so `v ≤ 2 (L' + 1/2) / d = 2 u + 1/d`!).
    have hv_nn : 0 ≤ v := by dsimp [v]; positivity
    have hv_le : v ≤ 2 * u + 1 / (d : ℝ) := by
      have hsq : v ^ 2 ≤ (2 * u + 1 / (d : ℝ)) ^ 2 := by
        dsimp [v, u]
        rw [mul_pow, Real.sq_sqrt (by unfold racahX; positivity)]
        unfold racahX
        have hnum : (L'.val : ℝ) * ((L'.val : ℝ) + 1) ≤ ((L'.val : ℝ) + 1 / 2) ^ 2 := by nlinarith
        have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        have hn_ge : (d : ℝ) ^ 2 / 2 ≤ (n : ℝ) := by nlinarith
        have hden : ((d : ℝ) ^ 2 / 2) ^ 2 ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
        have h1 : (d : ℝ) ^ 2 * ((L'.val : ℝ) * ((L'.val : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1))) ≤
            (d : ℝ) ^ 2 * (((L'.val : ℝ) + 1 / 2) ^ 2 / ((d : ℝ) ^ 2 / 2) ^ 2) := by
          gcongr
        have h2 : (d : ℝ) ^ 2 * (((L'.val : ℝ) + 1 / 2) ^ 2 / ((d : ℝ) ^ 2 / 2) ^ 2) =
            (2 * ((L'.val : ℝ) / (d : ℝ)) + 1 / (d : ℝ)) ^ 2 := by
          field_simp
        linarith
      nlinarith [show 0 ≤ 2 * u + 1 / (d : ℝ) by positivity]
    have hv_le_23 : v ≤ 2.3 := by
      have h1d : 1 / (d : ℝ) ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd32)
      linarith
    -- Define `r = 4 (n + 1) / (K d^2)` and bound `1 ≤ r ≤ r_mid`.
    let r : ℝ := 4 * ((n : ℝ) + 1) / ((K : ℝ) * (d : ℝ) ^ 2)
    have hr_ge1 : 1 ≤ r := by
      dsimp [r]; rw [one_le_div (by positivity)]; linarith
    have hr_le_mid : r ≤ r_mid := by
      dsimp [r]
      have hM1_r : 4 / (r_mid - r_max) + 1 ≤ M1 :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
      have h1 : 4 / (r_mid - r_max) ≤ (d : ℝ) := by linarith [hM1_bounds.2]
      have h2 : 4 ≤ (d : ℝ) * (r_mid - r_max) := (div_le_iff₀ (by linarith)).mp h1
      have h3 : 4 ≤ (K : ℝ) * (d : ℝ) ^ 2 * (r_mid - r_max) := by
        have hKd : (d : ℝ) ≤ (K : ℝ) * (d : ℝ) ^ 2 := by
          have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
          have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          nlinarith
        nlinarith [show 0 < r_mid - r_max by linarith]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hr_pos' : 0 < r := by linarith
    -- Bound `H(2 u) - H(v) ≤ L_H / d` using monotonicity (`cert2_mono`) and Lipschitz (`H_lip`).
    have hHv_ge : H (2 * u) - htransfer.L_H / (d : ℝ) ≤ H v := by
      by_cases hvu : v ≤ 2 * u
      · have hmon := hcert.cert2_mono v (2 * u) hv_nn hvu (by linarith)
        have hnn : 0 ≤ htransfer.L_H / (d : ℝ) := div_nonneg htransfer.hL_H hd_pos.le
        linarith
      · push Not at hvu
        have hlip := htransfer.H_lip (2 * u) v (by linarith) (by linarith) hv_nn hv_le_23
        have habs : H (2 * u) - H v ≤ htransfer.L_H * |2 * u - v| := (abs_le.mp hlip).2
        have hdist : |2 * u - v| ≤ 1 / (d : ℝ) := by
          rw [abs_of_neg (by linarith)]; linarith
        have hmul := mul_le_mul_of_nonneg_left hdist htransfer.hL_H
        rw [mul_one_div] at hmul
        linarith
    -- Combine Cert 2 (`H(2u) ≥ H(2) > (37/100) H(0)`) and Cert 3 (`h(u) ≤ (4/C_*) H(2u)`).
    have hH2u_ge : (37 / 100 : ℝ) * H 0 ≤ H (2 * u) := by
      have h1 := hcert.cert2_mono (2 * u) 2 (by linarith) (by linarith) (by norm_num)
      have h2 := (lt_div_iff₀ hH0_pos).mp hcert.cert2_margin
      linarith
    have hhu_le : h u ≤ (4 / Cstar) * H (2 * u) := by
      have hc3 := hcert.cert3_inner u hu0 hu1
      have hmul := mul_le_mul_of_nonneg_right hc3 hh0_pos.le
      rw [div_mul_cancel₀ _ hh0_pos.ne'] at hmul
      have hC_pos : 0 < Cstar := by linarith [lem_cert_dual_item1.2.2.2.2.1]
      have hratio : H (2 * u) / H 0 * h 0 = (4 / Cstar) * H (2 * u) := by
        rw [← h4H0_h0]
        field_simp
      linarith
    have hmain_gap : δ2 ≤ (4 / r) * H (2 * u) - h u := by
      have h1 : 4 / r_mid ≤ 4 / r := div_le_div_of_nonneg_left (by norm_num) hr_pos' hr_le_mid
      have hC_pos : 0 < Cstar := by linarith [lem_cert_dual_item1.2.2.2.2.1]
      have hdiff_nn : 0 ≤ 4 / r_mid - 4 / Cstar := by
        have : 4 / Cstar ≤ 4 / r_mid := div_le_div_of_nonneg_left (by norm_num) hr_mid_pos hr_mid_lt.le
        linarith
      have h2 : (4 / r_mid - 4 / Cstar) * ((37 / 100 : ℝ) * H 0) ≤ (4 / r - 4 / Cstar) * H (2 * u) := by
        have hH2u_nn : 0 ≤ H (2 * u) := hHnn _
        have ha : (4 / r_mid - 4 / Cstar) * ((37 / 100 : ℝ) * H 0) ≤ (4 / r_mid - 4 / Cstar) * H (2 * u) :=
          mul_le_mul_of_nonneg_left hH2u_ge hdiff_nn
        have hb : (4 / r_mid - 4 / Cstar) * H (2 * u) ≤ (4 / r - 4 / Cstar) * H (2 * u) :=
          mul_le_mul_of_nonneg_right (by linarith) hH2u_nn
        exact ha.trans hb
      have heq : (4 / r_mid - 4 / Cstar) * ((37 / 100 : ℝ) * H 0) = δ2 := by
        dsimp [δ2]
        have hH0_eq : 4 * H 0 = Cstar * h 0 := (div_eq_iff hh0_pos.ne').mp h4H0_h0
        have hC_ne : Cstar ≠ 0 := hC_pos.ne'
        have hrm_ne : r_mid ≠ 0 := hr_mid_pos.ne'
        calc (4 / r_mid - 4 / Cstar) * ((37 / 100 : ℝ) * H 0)
            = (1 / r_mid - 1 / Cstar) * (4 * H 0) * (37 / 100) := by ring
          _ = (1 / r_mid - 1 / Cstar) * (Cstar * h 0) * (37 / 100) := by rw [hH0_eq]
          _ = h 0 * (Cstar / r_mid - 1) * (37 / 100) := by field_simp
      linarith
    -- Now compare `(K / (n + 1)) F(L')` with `(4 / r) H(v)` and `Fhat_{L'}` with `h(u)`.
    have hK_eq : ((K : ℝ) / ((n : ℝ) + 1)) * FDisc d n L' = (4 / r) * (FDisc d n L' / (d : ℝ) ^ 2) := by
      dsimp [r]; field_simp
    have hpt := htransfer.inner_ptwise d n S hd32 hn_lo hn_hi L' hL'd
    have hpt_lo : H v - htransfer.C_in / (d : ℝ) ≤ FDisc d n L' / (d : ℝ) ^ 2 := by
      have := (abs_le.mp hpt).1; dsimp [v]; linarith
    have hL'_le_Lstar : L'.val ≤ LstarDisc d := by
      have hd_le : d ≤ LstarDisc d := (LstarDisc_spec d).2 d (by nlinarith)
      omega
    have hunif := htransfer.unif_compact d n S hd32 hn_lo hn_hi L' hL'_le_Lstar
    have hunif_hi : racahHat n (FDisc d n) L' ≤ h u + htransfer.C_unif / (d : ℝ) ^ ((2 : ℝ) / 5) := by
      have := (abs_le.mp hunif).2; dsimp [u]; linarith
    have h4r_le : 4 / r ≤ 4 := by rw [div_le_iff₀ hr_pos']; linarith
    have hLHS_lo : (4 / r) * H (2 * u) - (4 * htransfer.C_in + 4 * htransfer.L_H) / (d : ℝ) ≤
        ((K : ℝ) / ((n : ℝ) + 1)) * FDisc d n L' := by
      rw [hK_eq]
      have h1 : (4 / r) * (H (2 * u) - (htransfer.C_in + htransfer.L_H) / (d : ℝ)) ≤
          (4 / r) * (FDisc d n L' / (d : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [show (htransfer.C_in + htransfer.L_H) / (d : ℝ) =
          htransfer.C_in / (d : ℝ) + htransfer.L_H / (d : ℝ) by ring]) (by positivity)
      have h2 : (4 / r) * ((htransfer.C_in + htransfer.L_H) / (d : ℝ)) ≤
          4 * ((htransfer.C_in + htransfer.L_H) / (d : ℝ)) :=
        mul_le_mul_of_nonneg_right h4r_le (div_nonneg (add_nonneg htransfer.hC_in htransfer.hL_H) hd_pos.le)
      linarith [show 4 * ((htransfer.C_in + htransfer.L_H) / (d : ℝ)) =
        (4 * htransfer.C_in + 4 * htransfer.L_H) / (d : ℝ) by ring]
    have herr_small : (4 * htransfer.C_in + 4 * htransfer.L_H) / (d : ℝ) +
        htransfer.C_unif / (d : ℝ) ^ ((2 : ℝ) / 5) ≤ δ2 / 2 := by
      have hM1_c2 : (4 * htransfer.C_in + 4 * htransfer.L_H + htransfer.C_unif + 1) / (δ2 / 2) + 1 ≤ M1 :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hd25_pos : 0 < (d : ℝ) ^ ((2 : ℝ) / 5) := Real.rpow_pos_of_pos hd_pos _
      have hd25_le_d : (d : ℝ) ^ ((2 : ℝ) / 5) ≤ (d : ℝ) := by
        calc (d : ℝ) ^ ((2 : ℝ) / 5) ≤ (d : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd1) (by norm_num)
          _ = (d : ℝ) := Real.rpow_one _
      have h1 : (4 * htransfer.C_in + 4 * htransfer.L_H) / (d : ℝ) ≤
          (4 * htransfer.C_in + 4 * htransfer.L_H) / (d : ℝ) ^ ((2 : ℝ) / 5) :=
        div_le_div_of_nonneg_left (by linarith [htransfer.hC_in, htransfer.hL_H]) hd25_pos hd25_le_d
      have h2 : (4 * htransfer.C_in + 4 * htransfer.L_H + htransfer.C_unif + 1) / (d : ℝ) ^ ((2 : ℝ) / 5) ≤ δ2 / 2 := by
        rw [div_le_iff₀ hd25_pos]
        have h3 : (4 * htransfer.C_in + 4 * htransfer.L_H + htransfer.C_unif + 1) / (δ2 / 2) ≤
            (d : ℝ) ^ ((2 : ℝ) / 5) := by linarith [hM1_bounds.1]
        have h4 := (div_le_iff₀ (by linarith : 0 < δ2 / 2)).mp h3
        linarith
      have h3 : (4 * htransfer.C_in + 4 * htransfer.L_H) / (d : ℝ) ^ ((2 : ℝ) / 5) +
          htransfer.C_unif / (d : ℝ) ^ ((2 : ℝ) / 5) ≤
          (4 * htransfer.C_in + 4 * htransfer.L_H + htransfer.C_unif + 1) / (d : ℝ) ^ ((2 : ℝ) / 5) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hd25_pos.le
      linarith
    linarith
  -- Item 3: Apply Version A (`thm_cdc_part1_versionA_cor`) to get `n + 1 ≥ K F(0) / Fhat_0`, contradiction!
  have hFhat0_pos : 0 < racahHat n (FDisc d n) 0 := by
    have hunif0 := htransfer.unif_compact d n S hd32 hn_lo hn_hi 0 (Nat.zero_le _)
    simp only [Fin.val_zero, Nat.cast_zero, zero_div] at hunif0
    have hlo := (abs_le.mp hunif0).1
    have hM1_h0 : htransfer.C_unif / (h 0 / 2) + 1 ≤ M1 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
    have hd25_pos : 0 < (d : ℝ) ^ ((2 : ℝ) / 5) := Real.rpow_pos_of_pos hd_pos _
    have hle : htransfer.C_unif / (d : ℝ) ^ ((2 : ℝ) / 5) ≤ h 0 / 2 := by
      rw [div_le_iff₀ hd25_pos]
      have h1 : htransfer.C_unif / (h 0 / 2) ≤ (d : ℝ) ^ ((2 : ℝ) / 5) := by linarith [hM1_bounds.1]
      have h2 := (div_le_iff₀ (by linarith : 0 < h 0 / 2)).mp h1
      linarith
    linarith
  have hverA := thm_cdc_part1_versionA_cor z (racahHat n (FDisc d n)) (FDisc d n) (racahC n)
    hB hF_dual (by positivity) (fun i _ => hzt.1 i) hinner_ok hFhat0_pos htail_nonpos
  -- Clear denominators: `K * F(0) ≤ (n + 1) * Fhat(0)`.
  have hKF0 : (K : ℝ) * FDisc d n 0 ≤ ((n : ℝ) + 1) * racahHat n (FDisc d n) 0 := by
    have := (div_le_iff₀ hFhat0_pos).mp hverA
    linarith
  have hF0_lo : H 0 - htransfer.C_in / (d : ℝ) ≤ FDisc d n 0 / (d : ℝ) ^ 2 := by
    have hpt0 := htransfer.inner_ptwise d n S hd32 hn_lo hn_hi 0 (by simp; omega)
    simp only [Fin.val_zero, racahX, Nat.cast_zero, zero_mul, zero_div, Real.sqrt_zero, mul_zero] at hpt0
    linarith [(abs_le.mp hpt0).1]
  have hFhat0_hi : racahHat n (FDisc d n) 0 ≤ h 0 + htransfer.C_unif / (d : ℝ) ^ ((2 : ℝ) / 5) := by
    have hunif0 := htransfer.unif_compact d n S hd32 hn_lo hn_hi 0 (Nat.zero_le _)
    simp only [Fin.val_zero, Nat.cast_zero, zero_div] at hunif0
    linarith [(abs_le.mp hunif0).2]
  have hn1_le : ((n : ℝ) + 1) ≤ r_mid * ((K : ℝ) * (d : ℝ) ^ 2 / 4) := by
    have hM1_r : 4 / (r_mid - r_max) + 1 ≤ M1 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
    have h1 : 4 / (r_mid - r_max) ≤ (d : ℝ) := by linarith [hM1_bounds.2]
    have h2 : 4 ≤ (d : ℝ) * (r_mid - r_max) := (div_le_iff₀ (by linarith)).mp h1
    have hKd : (d : ℝ) ≤ (K : ℝ) * (d : ℝ) ^ 2 := by
      have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      nlinarith
    have h3 : 4 ≤ (K : ℝ) * (d : ℝ) ^ 2 * (r_mid - r_max) := by nlinarith [show 0 < r_mid - r_max by linarith]
    linarith
  -- Combine: `4 (H 0 - C_in / d) ≤ r_mid (h 0 + C_unif / d^{2/5})`, contradicting `4 H 0 - r_mid h 0 = δ3`.
  have hcomb : 4 * (H 0 - htransfer.C_in / (d : ℝ)) ≤
      r_mid * (h 0 + htransfer.C_unif / (d : ℝ) ^ ((2 : ℝ) / 5)) := by
    have hKd2_pos : 0 < (K : ℝ) * (d : ℝ) ^ 2 / 4 := by positivity
    have hL : (K : ℝ) * (d : ℝ) ^ 2 / 4 * (4 * (H 0 - htransfer.C_in / (d : ℝ))) ≤ (K : ℝ) * FDisc d n 0 := by
      have hmul := mul_le_mul_of_nonneg_left hF0_lo (show 0 ≤ (K : ℝ) * (d : ℝ) ^ 2 by positivity)
      have hsimp : (K : ℝ) * (d : ℝ) ^ 2 * (FDisc d n 0 / (d : ℝ) ^ 2) = (K : ℝ) * FDisc d n 0 := by
        field_simp
      linarith
    have hR : ((n : ℝ) + 1) * racahHat n (FDisc d n) 0 ≤
        (K : ℝ) * (d : ℝ) ^ 2 / 4 * (r_mid * (h 0 + htransfer.C_unif / (d : ℝ) ^ ((2 : ℝ) / 5))) := by
      have h1 := mul_le_mul hn1_le hFhat0_hi hFhat0_pos.le (by positivity)
      linarith
    exact le_of_mul_le_mul_left (hL.trans (hKF0.trans hR)) hKd2_pos
  have h4H0_eq : 4 * H 0 = Cstar * h 0 := (div_eq_iff hh0_pos.ne').mp h4H0_h0
  have herr3 : 4 * htransfer.C_in / (d : ℝ) + r_mid * (htransfer.C_unif / (d : ℝ) ^ ((2 : ℝ) / 5)) ≤ δ3 / 2 := by
    have hM1_c3 : (4 * htransfer.C_in + r_mid * htransfer.C_unif + 1) / (δ3 / 2) + 1 ≤ M1 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hd25_pos : 0 < (d : ℝ) ^ ((2 : ℝ) / 5) := Real.rpow_pos_of_pos hd_pos _
    have hd25_le_d : (d : ℝ) ^ ((2 : ℝ) / 5) ≤ (d : ℝ) := by
      calc (d : ℝ) ^ ((2 : ℝ) / 5) ≤ (d : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd1) (by norm_num)
        _ = (d : ℝ) := Real.rpow_one _
    have h1 : 4 * htransfer.C_in / (d : ℝ) ≤ 4 * htransfer.C_in / (d : ℝ) ^ ((2 : ℝ) / 5) := by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left htransfer.hC_in hd25_pos hd25_le_d) (by norm_num)
    have h2 : (4 * htransfer.C_in + r_mid * htransfer.C_unif + 1) / (d : ℝ) ^ ((2 : ℝ) / 5) ≤ δ3 / 2 := by
      rw [div_le_iff₀ hd25_pos]
      have h3 : (4 * htransfer.C_in + r_mid * htransfer.C_unif + 1) / (δ3 / 2) ≤ (d : ℝ) ^ ((2 : ℝ) / 5) := by
        linarith [hM1_bounds.1]
      have h4 := (div_le_iff₀ (by linarith : 0 < δ3 / 2)).mp h3
      linarith
    have h3 : 4 * htransfer.C_in / (d : ℝ) ^ ((2 : ℝ) / 5) + r_mid * (htransfer.C_unif / (d : ℝ) ^ ((2 : ℝ) / 5)) ≤
        (4 * htransfer.C_in + r_mid * htransfer.C_unif + 1) / (d : ℝ) ^ ((2 : ℝ) / 5) := by
      rw [← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hd25_pos.le
    linarith
  have hδ3_eq : 4 * H 0 - r_mid * h 0 = δ3 := by dsimp [δ3]; linarith [h4H0_eq]
  linarith [show 4 * (H 0 - htransfer.C_in / (d : ℝ)) = 4 * H 0 - 4 * htransfer.C_in / (d : ℝ) by ring,
    show r_mid * (h 0 + htransfer.C_unif / (d : ℝ) ^ ((2 : ℝ) / 5)) =
      r_mid * h 0 + r_mid * (htransfer.C_unif / (d : ℝ) ^ ((2 : ℝ) / 5)) by ring]

/-- **Theorem 2 (Unconditional Asymptotic Quadratic Blocklength Lower Bound):**
For every fixed integer `K ≥ 2`, `c_PI(K) = liminf_{t → ∞} n_min(K, 2t + 1) / t^2 ≥ C_* K`. -/
theorem thm_asymptotic
    (HasCode : ℕ → ℕ → ℕ → Prop)
    (hn_ge_d : ∀ {n K d}, 2 ≤ K → HasCode n K d → d ≤ n)
    (hmono : ∀ {n K d d'}, d' ≤ d → HasCode n K d → HasCode n K d')
    (hcode_enum : ∀ {n K d}, HasCode n K d →
      Nonempty (SphericalTensorSystem n) ∧
      ∃ z : Enumerators n d (K : ℝ),
        ∀ L : Fin (n + 1), z.B L = (K : ℝ) * ∑ L' : Fin (n + 1), racahC n L L' * z.A L')
    {K : ℕ} (hK : 2 ≤ K)
    (hcert : CertDualBoxes HCont hCont) :
    ∀ r_max : ℝ, r_max < Cstar →
      ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ n : ℕ, HasCode n K (2 * t + 1) →
        r_max * (K : ℝ) * (t : ℝ) ^ 2 < (n : ℝ) := by
  intro r_max hrC
  -- Replace `r_max` by `r' = max ((1 + Cstar) / 2) r_max` so `1 < r' < Cstar`.
  let r' : ℝ := max ((1 + Cstar) / 2) r_max
  have hCgt1 : 1 < Cstar := by linarith [lem_cert_dual_item1.2.2.2.2.1]
  have hr'1 : 1 < r' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr'C : r' < Cstar := max_lt (by linarith) hrC
  have hr_le_r' : r_max ≤ r' := le_max_right _ _
  obtain ⟨d₀, hd₀_32, hgap, hwin⟩ :=
    thm_asymptotic_compact_window HasCode hcode_enum hK hr'1 hr'C hcert
  have hdr := thm_cdc_part2_distance_reduction HasCode hn_ge_d hmono hK (by omega : 1 ≤ d₀)
    (r_min := 1) (r_max := r') (by norm_num) hr'1 hgap (by
      intro d' n hd' hlo hhi
      exact hwin d' n hd' (by simpa using hlo) hhi)
  let B : ℝ := max (d₀ : ℝ) (r' * ((K : ℝ) * (d₀ : ℝ) ^ 2 / 4))
  refine ⟨Nat.ceil (B / 2) + 1, fun t ht n hcode => ?_⟩
  have hd_gt : B < ((2 * t + 1 : ℕ) : ℝ) := by
    have h1 : B / 2 ≤ (Nat.ceil (B / 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (B / 2) : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast ht
    push_cast
    linarith
  have hgt := hdr (2 * t + 1) n hd_gt hcode
  have hquad : (r_max : ℝ) * (K : ℝ) * (t : ℝ) ^ 2 ≤ r' * ((K : ℝ) * ((2 * t + 1 : ℕ) : ℝ) ^ 2 / 4) := by
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hr'_nn : 0 ≤ r' := by linarith
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have h1 : (t : ℝ) ^ 2 ≤ ((2 * t + 1 : ℕ) : ℝ) ^ 2 / 4 := by
      push_cast; nlinarith
    have h2 : r_max * (K : ℝ) * (t : ℝ) ^ 2 ≤ r' * (K : ℝ) * (t : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr_le_r' hK_nn) (sq_nonneg _)
    have h3 : r' * (K : ℝ) * (t : ℝ) ^ 2 ≤ r' * ((K : ℝ) * ((2 * t + 1 : ℕ) : ℝ) ^ 2 / 4) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hK_nn) hr'_nn
      linarith
    exact h2.trans h3
  exact lt_of_le_of_lt hquad hgt

/-- **Corollary 1 (Universal Asymptotic Bound for Transversal Phase Gates):**
For every fixed integer `m ≥ 2`, any family of transversal `Z^{1/m}` PI qubit codes
(which in particular are PI `((n, 2, 2t + 1))` codes) satisfies `c_PI(2; m) ≥ c_PI(2) ≥ 2 C_* > 2.1824752`. -/
theorem cor_phase_asymp
    (HasCode : ℕ → ℕ → ℕ → Prop)
    (HasPhaseCode : ℕ → ℕ → ℕ → Prop)
    (hphase_sub : ∀ {n d m}, 2 ≤ m → HasPhaseCode n d m → HasCode n 2 d)
    (hn_ge_d : ∀ {n K d}, 2 ≤ K → HasCode n K d → d ≤ n)
    (hmono : ∀ {n K d d'}, d' ≤ d → HasCode n K d → HasCode n K d')
    (hcode_enum : ∀ {n K d}, HasCode n K d →
      Nonempty (SphericalTensorSystem n) ∧
      ∃ z : Enumerators n d (K : ℝ),
        ∀ L : Fin (n + 1), z.B L = (K : ℝ) * ∑ L' : Fin (n + 1), racahC n L L' * z.A L')
    (hcert : CertDualBoxes HCont hCont)
    {m : ℕ} (hm : 2 ≤ m) :
    (2.1824752 : ℝ) < 2 * Cstar ∧
    ∀ c : ℝ, c < 2 * Cstar →
      ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ n : ℕ, HasPhaseCode n (2 * t + 1) m →
        c * (t : ℝ) ^ 2 < (n : ℝ) := by
  refine ⟨lem_cert_dual_item1.2.2.2.2.2.2, fun c hc => ?_⟩
  obtain ⟨t₀, ht₀⟩ := thm_asymptotic HasCode hn_ge_d hmono hcode_enum (le_refl 2) hcert
    (c / 2) (by linarith)
  refine ⟨t₀, fun t ht n hph => ?_⟩
  have h1 := ht₀ t ht n (hphase_sub hm hph)
  have h2 : (c / 2) * ((2 : ℕ) : ℝ) * (t : ℝ) ^ 2 = c * (t : ℝ) ^ 2 := by push_cast; ring
  linarith

end InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
