module
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.Step3BulkTransfer

/-!
# Step 3 of Theorem 2: Bulk Convergence and Compact-Window Transfer Discharge

Proves Step 3 (`eq:G0_conv`, `eq:G1_conv`, `eq:inner_ptwise`, `eq:unif_compact`) of
Theorem 2 (`thm:asymptotic`) of *Permutation-Invariant Quantum Codes: Length Bounds
and Transversal Phase Gates*, completely discharging the compact-window transfer bounds
for the concrete continuous Hankel pair `(HCont, hCont)` of Lemma 1.
-/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
open Finset MeasureTheory

/-! ### Helper Bounds on the Bulk Range `0 ≤ L' ≤ M` -/

lemma vCoord_le_two_V {d n L' : ℕ} (hd : 32 ≤ d) (hn : d ^ 2 / 2 ≤ n) (hL' : L' ≤ bulkCutoffM d n) :
    vCoord d n L' ≤ 2 * (d : ℝ) ^ ((1 : ℝ) / 5) ∧ racahX n L' ≤ 1 / 4 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hn_ge512 : 512 ≤ n := by
    have h1 : 1024 ≤ d ^ 2 := by nlinarith
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hV2, hVd, hM_half, _, _⟩ := bulkCutoffM_props hd hn
  set V := (d : ℝ) ^ ((1 : ℝ) / 5)
  have hM_le : (bulkCutoffM d n : ℝ) ≤ ((n : ℝ) / (d : ℝ)) * V := Nat.floor_le (by positivity)
  have hL'_le : (L' : ℝ) ≤ ((n : ℝ) / (d : ℝ)) * V := le_trans (by exact_mod_cast hL') hM_le
  have hv_le : vCoord d n L' ≤ 2 * V := by
    have hsq : vCoord d n L' ^ 2 ≤ (2 * V) ^ 2 := by
      rw [vCoord_sq]; unfold racahX
      rw [show (d : ℝ) ^ 2 * ((L' : ℝ) * ((L' : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1))) =
        (d : ℝ) ^ 2 * ((L' : ℝ) * ((L' : ℝ) + 1)) / ((n : ℝ) * ((n : ℝ) + 1)) by ring,
        div_le_iff₀ (by positivity)]
      have hdL : (d : ℝ) * (L' : ℝ) ≤ (n : ℝ) * V := by
        have := mul_le_mul_of_nonneg_left hL'_le hd_pos.le
        have hsimp : (d : ℝ) * ((n : ℝ) / (d : ℝ) * V) = (n : ℝ) * V := by field_simp
        linarith
      have hd1 : (d : ℝ) ≤ (n : ℝ) * V := by
        have hdn : (d : ℝ) ≤ (n : ℝ) := by
          have : 32 * d ≤ d ^ 2 := by nlinarith
          exact_mod_cast (by omega : d ≤ n)
        nlinarith
      have hprod : ((d : ℝ) * (L' : ℝ)) * ((d : ℝ) * (L' : ℝ) + (d : ℝ)) ≤ ((n : ℝ) * V) * (2 * (n : ℝ) * V) := by
        have h1 : (d : ℝ) * (L' : ℝ) + (d : ℝ) ≤ 2 * (n : ℝ) * V := by linarith
        exact mul_le_mul hdL h1 (by positivity) (by positivity)
      have hnn : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
      nlinarith [sq_nonneg V]
    nlinarith [vCoord_nonneg d n L']
  have hx_le : racahX n L' ≤ 1 / 4 := by
    have h1 : (d : ℝ) ^ 2 * racahX n L' ≤ 4 * V ^ 2 := by
      rw [← vCoord_sq]
      calc vCoord d n L' ^ 2 ≤ (2 * V) ^ 2 := pow_le_pow_left₀ (vCoord_nonneg _ _ _) hv_le 2
        _ = 4 * V ^ 2 := by ring
    have h2 : 4 * V ^ 2 ≤ (1 / 4 : ℝ) * (d : ℝ) ^ 2 := by
      have hVd_sq : (V / (d : ℝ)) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hVd 2
      rw [div_pow, div_le_iff₀ (by positivity)] at hVd_sq
      have h16 : (1 / 16 : ℝ) ^ 2 = 1 / 256 := by norm_num
      nlinarith
    nlinarith [show (0 : ℝ) < (d : ℝ) ^ 2 by positivity]
  exact ⟨hv_le, hx_le⟩

/-- Lipschitzness of `alphaProfile` on `ℝ` (`|α(r₁) - α(r₂)| ≤ 250 |r₁ - r₂|` on `[0, 1]`). -/
lemma alphaProfile_lipschitz_Icc {r₁ r₂ : ℝ} (h10 : 0 ≤ r₁) (h11 : r₁ ≤ 1) (h20 : 0 ≤ r₂) (h21 : r₂ ≤ 1) :
    |alphaProfile r₁ - alphaProfile r₂| ≤ 250 * |r₁ - r₂| := by
  unfold alphaProfile a2Param a3Param
  set s₁ := max 0 (1 - (r₁ / rho0) ^ 2)
  set s₂ := max 0 (1 - (r₂ / rho0) ^ 2)
  have hs10 : 0 ≤ s₁ := le_max_left _ _
  have hs11 : s₁ ≤ 1 := max_le (by norm_num) (by nlinarith [sq_nonneg (r₁ / rho0)])
  have hs20 : 0 ≤ s₂ := le_max_left _ _
  have hs21 : s₂ ≤ 1 := max_le (by norm_num) (by nlinarith [sq_nonneg (r₂ / rho0)])
  have hpoly : |s₁ ^ 2 * (25 + -18 * s₁) - s₂ ^ 2 * (25 + -18 * s₂)| ≤ 60 * |s₁ - s₂| := by
    have hfac : s₁ ^ 2 * (25 + -18 * s₁) - s₂ ^ 2 * (25 + -18 * s₂) =
        (s₁ - s₂) * (25 * (s₁ + s₂) - 18 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) := by ring
    rw [hfac, abs_mul]
    have hbd : |25 * (s₁ + s₂) - 18 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)| ≤ 60 := by
      rw [abs_le]; constructor <;> nlinarith
    calc |s₁ - s₂| * |25 * (s₁ + s₂) - 18 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)|
        ≤ |s₁ - s₂| * 60 := mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
      _ = 60 * |s₁ - s₂| := mul_comm _ _
  have hs_lip : |s₁ - s₂| ≤ (2 / rho0 ^ 2) * |r₁ - r₂| := by
    have hmax : |max (0 : ℝ) (1 - (r₁ / rho0) ^ 2) - max (0 : ℝ) (1 - (r₂ / rho0) ^ 2)| ≤
        |(1 - (r₁ / rho0) ^ 2) - (1 - (r₂ / rho0) ^ 2)| := by
      rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
    have hdiff : |(1 - (r₁ / rho0) ^ 2) - (1 - (r₂ / rho0) ^ 2)| =
        ((r₁ + r₂) / rho0 ^ 2) * |r₁ - r₂| := by
      have hid : (1 - (r₁ / rho0) ^ 2) - (1 - (r₂ / rho0) ^ 2) = -(((r₁ + r₂) / rho0 ^ 2) * (r₁ - r₂)) := by ring
      rw [hid, abs_neg, abs_mul, abs_of_nonneg (by unfold rho0; positivity)]
    have hrho_pos : 0 < rho0 ^ 2 := by unfold rho0; positivity
    have hr12 : (r₁ + r₂) / rho0 ^ 2 ≤ 2 / rho0 ^ 2 := div_le_div_of_nonneg_right (by linarith) hrho_pos.le
    calc |s₁ - s₂| ≤ ((r₁ + r₂) / rho0 ^ 2) * |r₁ - r₂| := hmax.trans hdiff.le
      _ ≤ (2 / rho0 ^ 2) * |r₁ - r₂| := mul_le_mul_of_nonneg_right hr12 (abs_nonneg _)
  have hfac : 60 * (2 / rho0 ^ 2) ≤ 250 := by unfold rho0; norm_num
  calc |s₁ ^ 2 * (25 + -18 * s₁) - s₂ ^ 2 * (25 + -18 * s₂)|
      ≤ 60 * |s₁ - s₂| := hpoly
    _ ≤ 60 * ((2 / rho0 ^ 2) * |r₁ - r₂|) := mul_le_mul_of_nonneg_left hs_lip (by norm_num)
    _ = (60 * (2 / rho0 ^ 2)) * |r₁ - r₂| := by ring
    _ ≤ 250 * |r₁ - r₂| := mul_le_mul_of_nonneg_right hfac (abs_nonneg _)

/-- Discretization difference `|alphaDisc d n a - alphaProfile (a / d)| ≤ 130 / d` for `a < d`. -/
lemma abs_alphaDisc_sub_alphaProfile {d n : ℕ} (hd : 1 ≤ d) (a : Fin (n + 1)) (had : a.val < d) :
    |alphaDisc d n a - alphaProfile ((a.val : ℝ) / (d : ℝ))| ≤ 130 / (d : ℝ) := by
  unfold alphaDisc alphaProfile a2Param a3Param
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hrho_pos : 0 < rho0 ^ 2 := by unfold rho0; positivity
  set s₁ := max 0 (1 - ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1)))
  set s₂ := max 0 (1 - ((a.val : ℝ) / (d : ℝ) / rho0) ^ 2)
  have hs10 : 0 ≤ s₁ := le_max_left _ _
  have hs11 : s₁ ≤ 1 := max_le (by norm_num) (by
    have : 0 ≤ ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1)) := by positivity
    linarith)
  have hs20 : 0 ≤ s₂ := le_max_left _ _
  have hs21 : s₂ ≤ 1 := max_le (by norm_num) (by nlinarith [sq_nonneg ((a.val : ℝ) / (d : ℝ) / rho0)])
  have hpoly : |25 * s₁ ^ 2 + -18 * s₁ ^ 3 - s₂ ^ 2 * (25 + -18 * s₂)| ≤ 60 * |s₁ - s₂| := by
    have hfac : 25 * s₁ ^ 2 + -18 * s₁ ^ 3 - s₂ ^ 2 * (25 + -18 * s₂) =
        (s₁ - s₂) * (25 * (s₁ + s₂) - 18 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) := by ring
    rw [hfac, abs_mul]
    have hbd : |25 * (s₁ + s₂) - 18 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)| ≤ 60 := by
      rw [abs_le]; constructor <;> nlinarith
    calc |s₁ - s₂| * |25 * (s₁ + s₂) - 18 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)|
        ≤ |s₁ - s₂| * 60 := mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
      _ = 60 * |s₁ - s₂| := mul_comm _ _
  have hs_diff : |s₁ - s₂| ≤ (1 / rho0 ^ 2) / (d : ℝ) := by
    have hmax : |s₁ - s₂| ≤
        |(1 - ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1))) -
         (1 - ((a.val : ℝ) / (d : ℝ) / rho0) ^ 2)| := by
      dsimp [s₁, s₂]; rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
    have hval : (1 - ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1))) -
        (1 - ((a.val : ℝ) / (d : ℝ) / rho0) ^ 2) =
        -(1 / rho0 ^ 2) * ((a.val : ℝ) * ((d : ℝ) - (a.val : ℝ)) / ((d : ℝ) ^ 2 * ((d : ℝ) + 1))) := by
      field_simp; ring
    have had_r : (a.val : ℝ) ≤ (d : ℝ) := by exact_mod_cast had.le
    have hfrac : (a.val : ℝ) * ((d : ℝ) - (a.val : ℝ)) / ((d : ℝ) ^ 2 * ((d : ℝ) + 1)) ≤ 1 / (d : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hd_pos]
      have h1 : (a.val : ℝ) * ((d : ℝ) - (a.val : ℝ)) ≤ (d : ℝ) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) a.val]
      nlinarith [sq_nonneg (d : ℝ)]
    have hfrac_nn : 0 ≤ (a.val : ℝ) * ((d : ℝ) - (a.val : ℝ)) / ((d : ℝ) ^ 2 * ((d : ℝ) + 1)) := by
      have : 0 ≤ (d : ℝ) - (a.val : ℝ) := by linarith
      positivity
    refine hmax.trans ?_
    rw [hval, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / rho0 ^ 2), abs_of_nonneg hfrac_nn]
    calc (1 / rho0 ^ 2) * ((a.val : ℝ) * ((d : ℝ) - (a.val : ℝ)) / ((d : ℝ) ^ 2 * ((d : ℝ) + 1)))
        ≤ (1 / rho0 ^ 2) * (1 / (d : ℝ)) := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (1 / rho0 ^ 2) / (d : ℝ) := by ring
  have h60 : 60 * (1 / rho0 ^ 2) ≤ 130 := by unfold rho0; norm_num
  calc |25 * s₁ ^ 2 + -18 * s₁ ^ 3 - s₂ ^ 2 * (25 + -18 * s₂)|
      ≤ 60 * |s₁ - s₂| := hpoly
    _ ≤ 60 * ((1 / rho0 ^ 2) / (d : ℝ)) := mul_le_mul_of_nonneg_left hs_diff (by norm_num)
    _ = (60 * (1 / rho0 ^ 2)) / (d : ℝ) := by ring
    _ ≤ 130 / (d : ℝ) := div_le_div_of_nonneg_right h60 hd_pos.le

/-- **Step 3A (`eq:G0_conv`):** For `0 ≤ L' ≤ M`,
`|G0Disc d n L' ^ 2 / d^2 - G0Cont (vCoord d n L') ^ 2| ≤ C_g0 / d`. -/
theorem step3_G0_conv :
    ∃ C_g0 : ℝ, 0 ≤ C_g0 ∧
      ∀ (d n : ℕ) (_S : SphericalTensorSystem n), 32 ≤ d → d ^ 2 / 2 ≤ n →
        ∀ L' : Fin (n + 1), L'.val ≤ bulkCutoffM d n →
          |G0Disc d n L' ^ 2 / (d : ℝ) ^ 2 - G0Cont (vCoord d n L'.val) ^ 2| ≤ C_g0 / (d : ℝ) := by
  obtain ⟨C_E, hCE_pos, hpart1⟩ := lem_elem_racah_part1
  let C_1 : ℝ := 50 * (12 * C_E + 6) + 25 + 260 + 800
  refine ⟨61200 * C_1, by positivity, ?_⟩
  intro d n S hd hn L' hL'
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd32 : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : 1024 ≤ d ^ 2 := by nlinarith
    have h2 : 1 ≤ n := by omega
    exact_mod_cast h2
  have hn_16d : 16 * d ≤ n := by
    have h1 : 32 * d ≤ d ^ 2 := by nlinarith
    omega
  have hn_d2' : d + 2 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_lo : (d : ℝ) ^ 2 / 3 ≤ (n : ℝ) := by
    have : d ^ 2 ≤ 2 * n + 1 := by omega
    have : (d : ℝ) ^ 2 ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast this
    nlinarith
  set v := vCoord d n L'.val
  have hv_nn : 0 ≤ v := vCoord_nonneg d n L'.val
  have ⟨hv_le, hx_le⟩ := vCoord_le_two_V hd hn hL'
  -- Step 1: Rewrite `G0Disc d n L' / d` as `(1/d) ∑_{a : Fin d} ...`.
  have hsum_disc : G0Disc d n L' / (d : ℝ) =
      (1 / (d : ℝ)) * ∑ a : Fin d,
        ((2 * (a.val : ℝ) + 1) / (d : ℝ)) * alphaDisc d n ⟨a.val, by omega⟩ * racahP n a.val (racahX n L'.val) := by
    unfold G0Disc
    rw [div_eq_mul_inv, mul_comm, ← mul_assoc]
    have hfilt : ∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * alphaDisc d n a * racahP n a.val (racahX n L'.val) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => a.val < d),
          (2 * (a.val : ℝ) + 1) * alphaDisc d n a * racahP n a.val (racahX n L'.val) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
      rw [alphaDisc_eq_zero_of_ge (by omega) a ha]; ring
    rw [hfilt]
    have hbij : ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => a.val < d),
          (2 * (a.val : ℝ) + 1) * alphaDisc d n a * racahP n a.val (racahX n L'.val) =
        ∑ a : Fin d, (2 * (a.val : ℝ) + 1) * alphaDisc d n ⟨a.val, by omega⟩ * racahP n a.val (racahX n L'.val) := by
      refine Finset.sum_bij (fun a ha => ⟨a.val, (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin d => x.val) h))
        (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩)
        (fun a _ => by
          have hfin : (⟨a.val, by omega⟩ : Fin (n + 1)) = a := Fin.ext rfl
          rw [hfin])
    rw [hbij, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  let g : ℝ → ℝ := fun r => 2 * r * alphaProfile r * besselJ0 (2 * r * v)
  -- Pointwise comparison for each `a : Fin d`:
  have hterm_diff : ∀ a : Fin d,
      |((2 * (a.val : ℝ) + 1) / (d : ℝ)) * alphaDisc d n ⟨a.val, by omega⟩ * racahP n a.val (racahX n L'.val) -
        g ((a.val : ℝ) / (d : ℝ))| ≤ (50 * (12 * C_E + 6) + 25 + 260) * (1 + v ^ 2) / (d : ℝ) := by
    intro a
    have halt : a.val < d := a.isLt
    have ha_le : (a.val : ℝ) ≤ (d : ℝ) := by exact_mod_cast halt.le
    have hr_le : (a.val : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr ha_le
    have hr_nn : 0 ≤ (a.val : ℝ) / (d : ℝ) := by positivity
    -- 1. `|P_a(x_{L'}) - J₀(2 (a/d) v)| ≤ (6 C_E + 6) (1 + v^2) / d`.
    have hP_diff : |racahP n a.val (racahX n L'.val) - besselJ0 (2 * ((a.val : ℝ) / (d : ℝ)) * v)| ≤
        (12 * C_E + 6) * (1 + v ^ 2) / (d : ℝ) := by
      have harg : 2 * ((a.val : ℝ) / (d : ℝ)) * v = 2 * (a.val : ℝ) * Real.sqrt (racahX n L'.val) := by
        dsimp [v]; unfold vCoord; field_simp
      rw [harg]
      by_cases hL'0 : L'.val = 0
      · have hx0 : racahX n L'.val = 0 := by unfold racahX; simp [hL'0]
        rw [hx0, racahP_at_zero, Real.sqrt_zero, mul_zero]
        have hJ00 : besselJ0 0 = 1 := by
          unfold besselJ0; simp only [zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul,
            sub_zero, mul_one, one_div_mul_cancel Real.pi_pos.ne']
        rw [hJ00, sub_self, abs_zero]; positivity
      · have hx_pos : 0 < racahX n L'.val := by
          unfold racahX
          have hL'1 : (1 : ℝ) ≤ (L'.val : ℝ) := by exact_mod_cast (by omega : 1 ≤ L'.val)
          have hL'pos : (0 : ℝ) < (L'.val : ℝ) := by linarith
          positivity
        have ha_half : a.val ≤ n / 2 := by omega
        have hp1 := (hpart1 n a.val (racahX n L'.val) hn4 ha_half hx_pos hx_le).2.1
        have hp2 := (lem_elem_racah_part2 a.val hx_pos.le hx_le).1
        have herr1 : |racahP n a.val (racahX n L'.val) - legP a.val (1 - 2 * racahX n L'.val)| ≤ 12 * C_E / (d : ℝ) := by
          unfold racahLegErr at hp1
          have h1 : (a.val : ℝ) / (n : ℝ) ≤ 3 / (d : ℝ) := by
            rw [div_le_div_iff₀ hn_pos hd_pos]; nlinarith
          have h2 : (a.val : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ 9 / (d : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hd_pos]
            have ha3 : (a.val : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg a.val) ha_le 3
            have ha3d : (a.val : ℝ) ^ 3 * (d : ℝ) ≤ (d : ℝ) ^ 4 := by nlinarith [pow_nonneg hd_pos.le 3]
            have hn2 : (d : ℝ) ^ 4 / 9 ≤ (n : ℝ) ^ 2 := by nlinarith
            linarith
          calc |racahP n a.val (racahX n L'.val) - legP a.val (1 - 2 * racahX n L'.val)|
              ≤ C_E * ((a.val : ℝ) / (n : ℝ) + (a.val : ℝ) ^ 3 / (n : ℝ) ^ 2) := hp1
            _ ≤ C_E * (3 / (d : ℝ) + 9 / (d : ℝ)) := by gcongr
            _ = 12 * C_E / (d : ℝ) := by ring
        have herr2 : |legP a.val (1 - 2 * racahX n L'.val) - besselJ0 (2 * (a.val : ℝ) * Real.sqrt (racahX n L'.val))| ≤
            6 * v ^ 2 / (d : ℝ) := by
          have hv2 : racahX n L'.val = v ^ 2 / (d : ℝ) ^ 2 := by
            dsimp [v]; rw [vCoord_sq, mul_div_cancel_left₀ _ (by positivity)]
          calc |legP a.val (1 - 2 * racahX n L'.val) - besselJ0 (2 * (a.val : ℝ) * Real.sqrt (racahX n L'.val))|
              ≤ 6 * (a.val : ℝ) * racahX n L'.val := hp2
            _ = 6 * ((a.val : ℝ) / (d : ℝ)) * (v ^ 2 / (d : ℝ)) := by rw [hv2]; field_simp
            _ ≤ 6 * 1 * (v ^ 2 / (d : ℝ)) := by gcongr
            _ = 6 * v ^ 2 / (d : ℝ) := by ring
        have htri : |racahP n a.val (racahX n L'.val) - besselJ0 (2 * (a.val : ℝ) * Real.sqrt (racahX n L'.val))| ≤
            |racahP n a.val (racahX n L'.val) - legP a.val (1 - 2 * racahX n L'.val)| +
            |legP a.val (1 - 2 * racahX n L'.val) - besselJ0 (2 * (a.val : ℝ) * Real.sqrt (racahX n L'.val))| :=
          abs_sub_le _ _ _
        have hbound : 12 * C_E / (d : ℝ) + 6 * v ^ 2 / (d : ℝ) ≤ (12 * C_E + 6) * (1 + v ^ 2) / (d : ℝ) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg v]) hd_pos.le
        linarith
    -- 2. Split the 3-factor difference cleanly.
    let A1 := (2 * (a.val : ℝ) + 1) / (d : ℝ)
    let A2 := 2 * ((a.val : ℝ) / (d : ℝ))
    let B1 := alphaDisc d n ⟨a.val, by omega⟩
    let B2 := alphaProfile ((a.val : ℝ) / (d : ℝ))
    let P1 := racahP n a.val (racahX n L'.val)
    let P2 := besselJ0 (2 * ((a.val : ℝ) / (d : ℝ)) * v)
    have hsplit3 : A1 * B1 * P1 - A2 * B2 * P2 =
        (A1 - A2) * B1 * P1 + A2 * (B1 - B2) * P1 + A2 * B2 * (P1 - P2) := by ring
    change |A1 * B1 * P1 - A2 * B2 * P2| ≤ _
    rw [hsplit3]
    have hP1 : |P1| ≤ 1 := abs_racahP_le_one S ⟨a.val, by omega⟩ L'
    have hB1 : |B1| ≤ 25 := abs_alphaDisc_le d n ⟨a.val, by omega⟩
    have hB2 : |B2| ≤ 25 := abs_alphaProfile_le _
    have hA2 : |A2| ≤ 2 := by dsimp [A2]; rw [abs_of_nonneg (by positivity)]; linarith
    have hd1 : |(A1 - A2) * B1 * P1| ≤ 25 / (d : ℝ) := by
      have hA12 : |A1 - A2| = 1 / (d : ℝ) := by
        dsimp [A1, A2]; rw [show (2 * (a.val : ℝ) + 1) / (d : ℝ) - 2 * ((a.val : ℝ) / (d : ℝ)) = 1 / (d : ℝ) by ring,
          abs_of_pos (by positivity)]
      rw [abs_mul, abs_mul, hA12]
      calc (1 / (d : ℝ)) * |B1| * |P1| ≤ (1 / (d : ℝ)) * 25 * 1 := by gcongr
        _ = 25 / (d : ℝ) := by ring
    have hd2 : |A2 * (B1 - B2) * P1| ≤ 260 / (d : ℝ) := by
      rw [abs_mul, abs_mul]
      have hB12 : |B1 - B2| ≤ 130 / (d : ℝ) := abs_alphaDisc_sub_alphaProfile (by omega) ⟨a.val, by omega⟩ halt
      calc |A2| * |B1 - B2| * |P1| ≤ 2 * (130 / (d : ℝ)) * 1 := by gcongr
        _ = 260 / (d : ℝ) := by ring
    have hd3 : |A2 * B2 * (P1 - P2)| ≤ 50 * (12 * C_E + 6) * (1 + v ^ 2) / (d : ℝ) := by
      rw [abs_mul, abs_mul]
      calc |A2| * |B2| * |P1 - P2| ≤ 2 * 25 * ((12 * C_E + 6) * (1 + v ^ 2) / (d : ℝ)) := by gcongr
        _ = 50 * (12 * C_E + 6) * (1 + v ^ 2) / (d : ℝ) := by ring
    have h1v : 1 ≤ 1 + v ^ 2 := by nlinarith
    have h25 : 25 / (d : ℝ) ≤ 25 * (1 + v ^ 2) / (d : ℝ) := div_le_div_of_nonneg_right (by linarith) hd_pos.le
    have h260 : 260 / (d : ℝ) ≤ 260 * (1 + v ^ 2) / (d : ℝ) := div_le_div_of_nonneg_right (by linarith) hd_pos.le
    have htri : |(A1 - A2) * B1 * P1 + A2 * (B1 - B2) * P1 + A2 * B2 * (P1 - P2)| ≤
        |(A1 - A2) * B1 * P1| + |A2 * (B1 - B2) * P1| + |A2 * B2 * (P1 - P2)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hsum_eq : 25 * (1 + v ^ 2) / (d : ℝ) + 260 * (1 + v ^ 2) / (d : ℝ) +
        50 * (12 * C_E + 6) * (1 + v ^ 2) / (d : ℝ) =
        (50 * (12 * C_E + 6) + 25 + 260) * (1 + v ^ 2) / (d : ℝ) := by ring
    linarith
  -- Step 2: Riemann sum error for `g` on `[0, 1]` (`L_g = 800 * (1 + v^2)`).
  have hriem : |(1 / (d : ℝ)) * (∑ a : Fin d, g ((a.val : ℝ) / (d : ℝ))) - G0Cont v| ≤
      800 * (1 + v ^ 2) / (d : ℝ) := by
    have h1 : (d : ℝ) * (1 / (d : ℝ)) = 1 := mul_one_div_cancel hd_pos.ne'
    have hlip : ∀ x ∈ Set.Icc (0 : ℝ) ((d : ℝ) * (1 / (d : ℝ))),
        ∀ y ∈ Set.Icc (0 : ℝ) ((d : ℝ) * (1 / (d : ℝ))),
        |g x - g y| ≤ (800 * (1 + v ^ 2)) * |x - y| := by
      intro x hx y hy
      rw [h1] at hx hy
      dsimp [g]
      have hsplit3 : 2 * x * alphaProfile x * besselJ0 (2 * x * v) - 2 * y * alphaProfile y * besselJ0 (2 * y * v) =
          2 * (x - y) * alphaProfile x * besselJ0 (2 * x * v) +
          2 * y * (alphaProfile x - alphaProfile y) * besselJ0 (2 * x * v) +
          2 * y * alphaProfile y * (besselJ0 (2 * x * v) - besselJ0 (2 * y * v)) := by ring
      rw [hsplit3]
      have ht1 : |2 * (x - y) * alphaProfile x * besselJ0 (2 * x * v)| ≤ 50 * |x - y| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |x - y| * |alphaProfile x| * |besselJ0 (2 * x * v)|
            ≤ 2 * |x - y| * 25 * 1 := by gcongr; exact abs_alphaProfile_le x; exact abs_besselJ0_le_one _
          _ = 50 * |x - y| := by ring
      have ht2 : |2 * y * (alphaProfile x - alphaProfile y) * besselJ0 (2 * x * v)| ≤ 500 * |x - y| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hy.1]
        calc 2 * y * |alphaProfile x - alphaProfile y| * |besselJ0 (2 * x * v)|
            ≤ 2 * 1 * (250 * |x - y|) * 1 := by
              gcongr
              · exact hy.2
              · exact alphaProfile_lipschitz_Icc hx.1 hx.2 hy.1 hy.2
              · exact abs_besselJ0_le_one _
          _ = 500 * |x - y| := by ring
      have ht3 : |2 * y * alphaProfile y * (besselJ0 (2 * x * v) - besselJ0 (2 * y * v))| ≤ 100 * v * |x - y| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hy.1]
        have hj : |besselJ0 (2 * x * v) - besselJ0 (2 * y * v)| ≤ 2 * v * |x - y| := by
          calc |besselJ0 (2 * x * v) - besselJ0 (2 * y * v)|
              ≤ |2 * x * v - 2 * y * v| := besselJ0_lipschitz _ _
            _ = 2 * v * |x - y| := by
              rw [show 2 * x * v - 2 * y * v = (2 * v) * (x - y) by ring, abs_mul, abs_of_nonneg (by linarith)]
        calc 2 * y * |alphaProfile y| * |besselJ0 (2 * x * v) - besselJ0 (2 * y * v)|
            ≤ 2 * 1 * 25 * (2 * v * |x - y|) := by gcongr; exact hy.2; exact abs_alphaProfile_le y
          _ = 100 * v * |x - y| := by ring
      have hv_le1 : v ≤ 1 + v ^ 2 := by nlinarith [sq_nonneg (v - 1)]
      have hsum : 50 * |x - y| + 500 * |x - y| + 100 * v * |x - y| ≤ (800 * (1 + v ^ 2)) * |x - y| := by
        nlinarith [abs_nonneg (x - y)]
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
    have hrem := riemann_sum_error_left (g := g) (L := 800 * (1 + v ^ 2)) (h := 1 / (d : ℝ))
      (by positivity) (by positivity) d (Continuous.continuousOn (by dsimp [g]; fun_prop)) hlip
    rw [h1] at hrem
    have hfin_eq : ∑ a : Fin d, g ((a.val : ℝ) / (d : ℝ)) =
        ∑ k ∈ Finset.range d, g ((k : ℝ) * (1 / (d : ℝ))) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => g ((k : ℝ) / (d : ℝ))) d]
      refine Finset.sum_congr rfl fun k _ => by rw [mul_one_div]
    rw [hfin_eq]
    change |(1 / (d : ℝ)) * (∑ k ∈ Finset.range d, g ((k : ℝ) * (1 / (d : ℝ)))) - ∫ t in (0 : ℝ)..1, g t| ≤ _
    calc _ ≤ 800 * (1 + v ^ 2) * 1 * (1 / (d : ℝ)) := hrem
      _ = 800 * (1 + v ^ 2) / (d : ℝ) := by ring
  -- Step 3: Combine `|G0Disc / d - G0Cont v| ≤ C_1 * (1 + v^2) / d`, then multiply by `|G0Disc/d| + |G0Cont v|`.
  have hG0_lin : |G0Disc d n L' / (d : ℝ) - G0Cont v| ≤ C_1 * (1 + v ^ 2) / (d : ℝ) := by
    have hdisc_riem : |G0Disc d n L' / (d : ℝ) - (1 / (d : ℝ)) * ∑ a : Fin d, g ((a.val : ℝ) / (d : ℝ))| ≤
        (50 * (12 * C_E + 6) + 25 + 260) * (1 + v ^ 2) / (d : ℝ) := by
      rw [hsum_disc, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 1 / (d : ℝ))]
      have hsum : |∑ a : Fin d, (((2 * (a.val : ℝ) + 1) / (d : ℝ)) * alphaDisc d n ⟨a.val, by omega⟩ *
            racahP n a.val (racahX n L'.val) - g ((a.val : ℝ) / (d : ℝ)))| ≤
          (d : ℝ) * ((50 * (12 * C_E + 6) + 25 + 260) * (1 + v ^ 2) / (d : ℝ)) := by
        calc |∑ a : Fin d, _|
            ≤ ∑ a : Fin d, |((2 * (a.val : ℝ) + 1) / (d : ℝ)) * alphaDisc d n ⟨a.val, by omega⟩ *
                racahP n a.val (racahX n L'.val) - g ((a.val : ℝ) / (d : ℝ))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _a : Fin d, ((50 * (12 * C_E + 6) + 25 + 260) * (1 + v ^ 2) / (d : ℝ)) :=
              Finset.sum_le_sum fun a _ => hterm_diff a
          _ = (d : ℝ) * ((50 * (12 * C_E + 6) + 25 + 260) * (1 + v ^ 2) / (d : ℝ)) := by simp
      calc (1 / (d : ℝ)) * |∑ a : Fin d, _|
          ≤ (1 / (d : ℝ)) * ((d : ℝ) * ((50 * (12 * C_E + 6) + 25 + 260) * (1 + v ^ 2) / (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (50 * (12 * C_E + 6) + 25 + 260) * (1 + v ^ 2) / (d : ℝ) := by field_simp
    have htri := abs_sub_le (G0Disc d n L' / (d : ℝ))
      ((1 / (d : ℝ)) * ∑ a : Fin d, g ((a.val : ℝ) / (d : ℝ))) (G0Cont v)
    have hsum_eq : (50 * (12 * C_E + 6) + 25 + 260) * (1 + v ^ 2) / (d : ℝ) + 800 * (1 + v ^ 2) / (d : ℝ) =
        C_1 * (1 + v ^ 2) / (d : ℝ) := by dsimp [C_1]; ring
    linarith
  have hsum_bd : |G0Disc d n L' / (d : ℝ) + G0Cont v| ≤ 61200 / (1 + v ^ 2) := by
    have h1 := (step2_G0Disc_bounds hd hn_d2' S L').2.2
    have h2 := abs_G0Cont_le v
    have hadd : (60100 : ℝ) / (1 + v ^ 2) + 1050 / (1 + v ^ 2) ≤ 61200 / (1 + v ^ 2) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact (abs_add_le _ _).trans (by linarith)
  have hsq_eq : G0Disc d n L' ^ 2 / (d : ℝ) ^ 2 - G0Cont v ^ 2 =
      (G0Disc d n L' / (d : ℝ) + G0Cont v) * (G0Disc d n L' / (d : ℝ) - G0Cont v) := by ring
  rw [hsq_eq, abs_mul]
  calc |G0Disc d n L' / (d : ℝ) + G0Cont v| * |G0Disc d n L' / (d : ℝ) - G0Cont v|
      ≤ (61200 / (1 + v ^ 2)) * (C_1 * (1 + v ^ 2) / (d : ℝ)) :=
        mul_le_mul hsum_bd hG0_lin (abs_nonneg _) (by positivity)
    _ = 61200 * C_1 / (d : ℝ) := by
        have hpos : (1 + v ^ 2) ≠ 0 := by positivity
        field_simp

/-! ### Step 3B: Convergence of `G1Disc` Differences and `racahGamma` (`eq:G1_conv`) -/

/-- Lipschitzness of `betaProfile` on `[0, 1]` (`|β(r₁) - β(r₂)| ≤ 60 |r₁ - r₂|`). -/
lemma betaProfile_lipschitz_Icc {r₁ r₂ : ℝ} (h10 : 0 ≤ r₁) (h11 : r₁ ≤ 1) (h20 : 0 ≤ r₂) (h21 : r₂ ≤ 1) :
    |betaProfile r₁ - betaProfile r₂| ≤ 60 * |r₁ - r₂| := by
  unfold betaProfile b2Param
  set s₁ := max 0 (1 - r₁ ^ 2)
  set s₂ := max 0 (1 - r₂ ^ 2)
  have hs10 : 0 ≤ s₁ := le_max_left _ _
  have hs11 : s₁ ≤ 1 := max_le (by norm_num) (by nlinarith)
  have hs20 : 0 ≤ s₂ := le_max_left _ _
  have hs21 : s₂ ≤ 1 := max_le (by norm_num) (by nlinarith)
  have hpoly : |(46 / 5 : ℝ) * s₁ ^ 2 - (46 / 5 : ℝ) * s₂ ^ 2| ≤ 30 * |s₁ - s₂| := by
    rw [show (46 / 5 : ℝ) * s₁ ^ 2 - (46 / 5 : ℝ) * s₂ ^ 2 = (46 / 5 : ℝ) * (s₁ + s₂) * (s₁ - s₂) by ring, abs_mul,
      abs_of_nonneg (by linarith)]
    calc (46 / 5 : ℝ) * (s₁ + s₂) * |s₁ - s₂| ≤ (46 / 5 : ℝ) * 2 * |s₁ - s₂| := by gcongr; linarith
      _ ≤ 30 * |s₁ - s₂| := by nlinarith [abs_nonneg (s₁ - s₂)]
  have hs_lip : |s₁ - s₂| ≤ 2 * |r₁ - r₂| := by
    have hmax : |s₁ - s₂| ≤ |(1 - r₁ ^ 2) - (1 - r₂ ^ 2)| := by
      dsimp [s₁, s₂]; rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
    have hdiff : |(1 - r₁ ^ 2) - (1 - r₂ ^ 2)| = (r₁ + r₂) * |r₁ - r₂| := by
      rw [show (1 - r₁ ^ 2) - (1 - r₂ ^ 2) = -((r₁ + r₂) * (r₁ - r₂)) by ring, abs_neg, abs_mul,
        abs_of_nonneg (by linarith)]
    exact hmax.trans (hdiff.le.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
  calc |(46 / 5 : ℝ) * s₁ ^ 2 - (46 / 5 : ℝ) * s₂ ^ 2| ≤ 30 * |s₁ - s₂| := hpoly
    _ ≤ 30 * (2 * |r₁ - r₂|) := mul_le_mul_of_nonneg_left hs_lip (by norm_num)
    _ = 60 * |r₁ - r₂| := by ring

/-- Discretization difference `|betaDisc d n a - betaProfile (a / d)| ≤ 30 / d` for `a < d`. -/
lemma abs_betaDisc_sub_betaProfile {d n : ℕ} (hd : 1 ≤ d) (a : Fin (n + 1)) (had : a.val < d) :
    |betaDisc d n a - betaProfile ((a.val : ℝ) / (d : ℝ))| ≤ 30 / (d : ℝ) := by
  unfold betaDisc betaProfile b2Param
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set s₁ := max 0 (1 - ((a.val : ℝ) * ((a.val : ℝ) + 1)) / ((d : ℝ) * ((d : ℝ) + 1)))
  set s₂ := max 0 (1 - ((a.val : ℝ) / (d : ℝ)) ^ 2)
  have hs10 : 0 ≤ s₁ := le_max_left _ _
  have hs11 : s₁ ≤ 1 := max_le (by norm_num) (by
    have : 0 ≤ ((a.val : ℝ) * ((a.val : ℝ) + 1)) / ((d : ℝ) * ((d : ℝ) + 1)) := by positivity
    linarith)
  have hs20 : 0 ≤ s₂ := le_max_left _ _
  have hs21 : s₂ ≤ 1 := max_le (by norm_num) (by nlinarith [sq_nonneg ((a.val : ℝ) / (d : ℝ))])
  have hpoly : |(46 / 5 : ℝ) * s₁ ^ 2 - (46 / 5 : ℝ) * s₂ ^ 2| ≤ 30 * |s₁ - s₂| := by
    rw [show (46 / 5 : ℝ) * s₁ ^ 2 - (46 / 5 : ℝ) * s₂ ^ 2 = (46 / 5 : ℝ) * (s₁ + s₂) * (s₁ - s₂) by ring, abs_mul,
      abs_of_nonneg (by linarith)]
    calc (46 / 5 : ℝ) * (s₁ + s₂) * |s₁ - s₂| ≤ (46 / 5 : ℝ) * 2 * |s₁ - s₂| := by gcongr; linarith
      _ ≤ 30 * |s₁ - s₂| := by nlinarith [abs_nonneg (s₁ - s₂)]
  have hs_diff : |s₁ - s₂| ≤ 1 / (d : ℝ) := by
    have hmax : |s₁ - s₂| ≤ |(1 - ((a.val : ℝ) * ((a.val : ℝ) + 1)) / ((d : ℝ) * ((d : ℝ) + 1))) -
        (1 - ((a.val : ℝ) / (d : ℝ)) ^ 2)| := by
      dsimp [s₁, s₂]; rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
    have hval : (1 - ((a.val : ℝ) * ((a.val : ℝ) + 1)) / ((d : ℝ) * ((d : ℝ) + 1))) -
        (1 - ((a.val : ℝ) / (d : ℝ)) ^ 2) =
        -((a.val : ℝ) * ((d : ℝ) - (a.val : ℝ)) / ((d : ℝ) ^ 2 * ((d : ℝ) + 1))) := by
      field_simp; ring
    have had_r : (a.val : ℝ) ≤ (d : ℝ) := by exact_mod_cast had.le
    have hfrac_nn : 0 ≤ (a.val : ℝ) * ((d : ℝ) - (a.val : ℝ)) / ((d : ℝ) ^ 2 * ((d : ℝ) + 1)) := by
      have : 0 ≤ (d : ℝ) - (a.val : ℝ) := by linarith
      positivity
    have hfrac : (a.val : ℝ) * ((d : ℝ) - (a.val : ℝ)) / ((d : ℝ) ^ 2 * ((d : ℝ) + 1)) ≤ 1 / (d : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hd_pos]
      have h1 : (a.val : ℝ) * ((d : ℝ) - (a.val : ℝ)) ≤ (d : ℝ) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) a.val]
      nlinarith [sq_nonneg (d : ℝ)]
    refine hmax.trans ?_
    rw [hval, abs_neg, abs_of_nonneg hfrac_nn]
    exact hfrac
  change |(46 / 5 : ℝ) * s₁ ^ 2 - (46 / 5 : ℝ) * s₂ ^ 2| ≤ 30 / (d : ℝ)
  calc |(46 / 5 : ℝ) * s₁ ^ 2 - (46 / 5 : ℝ) * s₂ ^ 2| ≤ 30 * |s₁ - s₂| := hpoly
    _ ≤ 30 * (1 / (d : ℝ)) := mul_le_mul_of_nonneg_left hs_diff (by norm_num)
    _ = 30 / (d : ℝ) := by ring

set_option maxHeartbeats 1200000 in
/-- Kernel difference lemma for `step3_G1_diff_conv`. -/
lemma step3_G1_diff_kernel (R C_E : ℝ) (hR : 1 ≤ R) (hCE_pos : 0 < C_E)
    (hpart1 : ∀ (n m : ℕ) (x : ℝ), 4 ≤ n → m ≤ n / 2 → 0 < x → x ≤ 1 / 4 →
      |racahP n (m + 1) x - racahP n m x| ≤ 4 * Real.sqrt x ∧
      |racahLegErr n m x| ≤ C_E * ((m : ℝ) / (n : ℝ) + (m : ℝ) ^ 3 / (n : ℝ) ^ 2) ∧
      |racahLegErr n (m + 1) x - racahLegErr n m x| ≤
        3 * C_E * Real.sqrt x * (((m : ℝ) + 1) / (n : ℝ) + ((m : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2))
    {d n : ℕ} (S : SphericalTensorSystem n) (hd : 32 ≤ d) (hn : d ^ 2 / 2 ≤ n) (hnR : (n : ℝ) ≤ R * (d : ℝ) ^ 2)
    (L' : Fin (n + 1)) (hL' : L'.val ≤ bulkCutoffM d n) (hL'n : L'.val + 1 ≤ n) (a : Fin d) :
    |(Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ)) *
      (racahP n a.val (racahX n (L'.val + 1)) - racahP n a.val (racahX n L'.val)) +
      2 * ((a.val : ℝ) / (d : ℝ)) * besselJ1 (2 * ((a.val : ℝ) / (d : ℝ)) * vCoord d n L'.val)| ≤
    (6 * C_E * (3 + 27 * R) + 924) * (1 + vCoord d n L'.val ^ 3) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd32 : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : 1024 ≤ d ^ 2 := by nlinarith
    have h2 : 1 ≤ n := by omega
    exact_mod_cast h2
  have hn_16d : 16 * d ≤ n := by
    have h1 : 32 * d ≤ d ^ 2 := by nlinarith
    omega
  have hn4 : 4 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_lo : (d : ℝ) ^ 2 / 3 ≤ (n : ℝ) := by
    have : d ^ 2 ≤ 2 * n + 1 := by omega
    have : (d : ℝ) ^ 2 ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast this
    nlinarith
  obtain ⟨_, _, hM_half, _, _⟩ := bulkCutoffM_props hd hn
  have hL'_half : L'.val ≤ n / 2 := le_trans hL' hM_half
  set v := vCoord d n L'.val
  have hv_nn : 0 ≤ v := vCoord_nonneg d n L'.val
  have hsqN_pos : 0 < Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
  have hsqN_ge : (n : ℝ) ≤ Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := by
    rw [Real.le_sqrt hn_pos.le (by positivity)]; nlinarith
  have hsqN_le : Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) ≤ 2 * (n : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have halt : a.val < d := a.isLt
  have ha_le : (a.val : ℝ) ≤ (d : ℝ) := by exact_mod_cast halt.le
  have hr_le : (a.val : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr ha_le
  have hL'_ov_n : ((L'.val : ℝ) + 1) / (n : ℝ) ≤ (2 * v + 1) / (d : ℝ) := by
    have hL'_le_v : (L'.val : ℝ) ≤ (2 * (n : ℝ) / (d : ℝ)) * v := by
      have hsq : (L'.val : ℝ) ≤ Real.sqrt ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]; nlinarith
      have hv_eq : v = (d : ℝ) * Real.sqrt ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) /
          Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := by
        dsimp [v]; unfold vCoord racahX; rw [Real.sqrt_div (by positivity), mul_div_assoc]
      have hv_ge : (d : ℝ) * (L'.val : ℝ) / (2 * (n : ℝ)) ≤ v := by
        rw [hv_eq]
        calc (d : ℝ) * (L'.val : ℝ) / (2 * (n : ℝ))
            ≤ (d : ℝ) * Real.sqrt ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) / (2 * (n : ℝ)) := by gcongr
          _ ≤ (d : ℝ) * Real.sqrt ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) :=
              div_le_div_of_nonneg_left (by positivity) hsqN_pos hsqN_le
      have := mul_le_mul_of_nonneg_left hv_ge (show (0 : ℝ) ≤ 2 * (n : ℝ) / (d : ℝ) by positivity)
      have hsimp : (2 * (n : ℝ) / (d : ℝ)) * ((d : ℝ) * (L'.val : ℝ) / (2 * (n : ℝ))) = (L'.val : ℝ) := by
        field_simp
      linarith
    have h1n : (1 : ℝ) / (n : ℝ) ≤ 1 / (d : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hd_pos (by exact_mod_cast (by omega : d ≤ n))
    calc ((L'.val : ℝ) + 1) / (n : ℝ) = (L'.val : ℝ) / (n : ℝ) + 1 / (n : ℝ) := add_div _ _ _
      _ ≤ ((2 * (n : ℝ) / (d : ℝ)) * v) / (n : ℝ) + 1 / (d : ℝ) := by gcongr
      _ = (2 * v + 1) / (d : ℝ) := by field_simp
  have h2v1_le : (2 * v + 1) ^ 3 ≤ 27 * (1 + v ^ 3) := by
    have : 0 ≤ (v - 1) ^ 2 * (19 * v + 26) := by positivity
    nlinarith
  have hL'3_ov_n2 : ((L'.val : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2 ≤ 27 * R * (1 + v ^ 3) / (d : ℝ) := by
    have hcub : (((L'.val : ℝ) + 1) / (n : ℝ)) ^ 3 ≤ ((2 * v + 1) / (d : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hL'_ov_n 3
    rw [div_pow, div_pow] at hcub
    have hmul := mul_le_mul hcub hnR hn_pos.le (by positivity)
    have hL : (((L'.val : ℝ) + 1) ^ 3 / (n : ℝ) ^ 3) * (n : ℝ) = ((L'.val : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2 := by
      field_simp
    have hR' : ((2 * v + 1) ^ 3 / (d : ℝ) ^ 3) * (R * (d : ℝ) ^ 2) = R * (2 * v + 1) ^ 3 / (d : ℝ) := by
      field_simp
    rw [hL, hR'] at hmul
    calc ((L'.val : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2 ≤ R * (2 * v + 1) ^ 3 / (d : ℝ) := hmul
      _ ≤ R * (27 * (1 + v ^ 3)) / (d : ℝ) := by gcongr
      _ = 27 * R * (1 + v ^ 3) / (d : ℝ) := by ring
  by_cases ha0 : a.val = 0
  · have hP0 : ∀ x, racahP n 0 x = 1 := fun x => by unfold racahP; simp
    simp only [ha0, hP0, sub_self, mul_zero, Nat.cast_zero, zero_div, zero_mul, add_zero, abs_zero]
    positivity
  · have hsd1 : racahP n a.val (racahX n (L'.val + 1)) = racahP n (L'.val + 1) (racahX n a.val) :=
      S.selfDual ⟨a.val, by omega⟩ ⟨L'.val + 1, by omega⟩
    have hsd0 : racahP n a.val (racahX n L'.val) = racahP n L'.val (racahX n a.val) :=
      S.selfDual ⟨a.val, by omega⟩ L'
    rw [hsd1, hsd0]
    set xa := racahX n a.val
    have hxa_pos : 0 < xa := by
      dsimp [xa]; unfold racahX
      have ha1 : (1 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast (by omega : 1 ≤ a.val)
      have hap : (0 : ℝ) < (a.val : ℝ) := by linarith
      positivity
    have hxa_le : xa ≤ 1 / 4 := by
      dsimp [xa]; unfold racahX
      rw [div_le_iff₀ (by positivity)]
      have : (a.val : ℝ) * ((a.val : ℝ) + 1) ≤ 2 * (d : ℝ) ^ 2 := by nlinarith
      have : (d : ℝ) ^ 2 ≤ 3 * (n : ℝ) := by linarith
      have : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 32 ≤ n)
      nlinarith
    have hsq_prod : Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) * Real.sqrt xa =
        Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) := by
      dsimp [xa]; unfold racahX; rw [Real.sqrt_div (by positivity), mul_div_cancel₀ _ hsqN_pos.ne']
    have hsqa_le : Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) ≤ (a.val : ℝ) + 1 / 2 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have hsqa_ge : (a.val : ℝ) ≤ Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]; nlinarith
    have hsqa_le2d : Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (d : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hd_pos]; linarith
    have hp1 := (hpart1 n L'.val xa hn4 hL'_half hxa_pos hxa_le).2.2
    have hp2 := (lem_elem_racah_part2 L'.val hxa_pos.le hxa_le).2
    have herr12 : |(racahP n (L'.val + 1) xa - racahP n L'.val xa) +
          2 * Real.sqrt xa * besselJ1 (2 * (L'.val : ℝ) * Real.sqrt xa)| ≤
        3 * C_E * Real.sqrt xa * (((L'.val : ℝ) + 1) / (n : ℝ) + ((L'.val : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2) +
        (24 * (L'.val : ℝ) * (xa * Real.sqrt xa) + 6 * xa) := by
      have hsplit : (racahP n (L'.val + 1) xa - racahP n L'.val xa) +
          2 * Real.sqrt xa * besselJ1 (2 * (L'.val : ℝ) * Real.sqrt xa) =
          (racahLegErr n (L'.val + 1) xa - racahLegErr n L'.val xa) +
          ((legP (L'.val + 1) (1 - 2 * xa) - legP L'.val (1 - 2 * xa)) +
            2 * Real.sqrt xa * besselJ1 (2 * (L'.val : ℝ) * Real.sqrt xa)) := by
        unfold racahLegErr; ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add hp1 hp2)
    have hmul12 : |(Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ)) *
          (racahP n (L'.val + 1) xa - racahP n L'.val xa) +
          2 * (Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (d : ℝ)) *
            besselJ1 (2 * (L'.val : ℝ) * Real.sqrt xa)| ≤
        (6 * C_E * (3 + 27 * R) + 900) * (1 + v ^ 3) / (d : ℝ) := by
      have heq : (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ)) *
          ((racahP n (L'.val + 1) xa - racahP n L'.val xa) +
            2 * Real.sqrt xa * besselJ1 (2 * (L'.val : ℝ) * Real.sqrt xa)) =
          (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ)) *
            (racahP n (L'.val + 1) xa - racahP n L'.val xa) +
          2 * (Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (d : ℝ)) *
            besselJ1 (2 * (L'.val : ℝ) * Real.sqrt xa) := by
        rw [mul_add, ← hsq_prod]; ring
      rw [← heq, abs_mul, abs_of_pos (by positivity : 0 < Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ))]
      have h1 : (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ)) *
          (3 * C_E * Real.sqrt xa * (((L'.val : ℝ) + 1) / (n : ℝ) + ((L'.val : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2)) ≤
          6 * C_E * (3 + 27 * R) * (1 + v ^ 3) / (d : ℝ) := by
        have heq1 : (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ)) *
            (3 * C_E * Real.sqrt xa * (((L'.val : ℝ) + 1) / (n : ℝ) + ((L'.val : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2)) =
            3 * C_E * (Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (d : ℝ)) *
              (((L'.val : ℝ) + 1) / (n : ℝ) + ((L'.val : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2) := by
          rw [← hsq_prod]; ring
        rw [heq1]
        have h2v1 : 2 * v + 1 ≤ 3 * (1 + v ^ 3) := by nlinarith [sq_nonneg (v - 1)]
        have hsum_bd : ((L'.val : ℝ) + 1) / (n : ℝ) + ((L'.val : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2 ≤
            (3 + 27 * R) * (1 + v ^ 3) / (d : ℝ) := by
          have ha' : (2 * v + 1) / (d : ℝ) ≤ 3 * (1 + v ^ 3) / (d : ℝ) :=
            div_le_div_of_nonneg_right h2v1 hd_pos.le
          have := add_le_add (hL'_ov_n.trans ha') hL'3_ov_n2
          linarith [show 3 * (1 + v ^ 3) / (d : ℝ) + 27 * R * (1 + v ^ 3) / (d : ℝ) =
            (3 + 27 * R) * (1 + v ^ 3) / (d : ℝ) by ring]
        calc 3 * C_E * (Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (d : ℝ)) *
              (((L'.val : ℝ) + 1) / (n : ℝ) + ((L'.val : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2)
            ≤ 3 * C_E * 2 * ((3 + 27 * R) * (1 + v ^ 3) / (d : ℝ)) := by gcongr
          _ = 6 * C_E * (3 + 27 * R) * (1 + v ^ 3) / (d : ℝ) := by ring
      have h2 : (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ)) *
          (24 * (L'.val : ℝ) * (xa * Real.sqrt xa) + 6 * xa) ≤ 900 * (1 + v ^ 3) / (d : ℝ) := by
        have hxa_bd : xa ≤ 6 / (n : ℝ) := by
          dsimp [xa]; unfold racahX
          rw [div_le_div_iff₀ (by positivity) hn_pos]
          have h1 : (a.val : ℝ) * ((a.val : ℝ) + 1) ≤ 2 * (d : ℝ) ^ 2 := by nlinarith
          have h2 : (d : ℝ) ^ 2 ≤ 3 * (n : ℝ) := by linarith
          nlinarith
        have hpart_a : (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ)) *
            (24 * (L'.val : ℝ) * (xa * Real.sqrt xa)) ≤ 864 * (1 + v ^ 3) / (d : ℝ) := by
          have heqa : (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ)) *
              (24 * (L'.val : ℝ) * (xa * Real.sqrt xa)) =
              24 * ((L'.val : ℝ) / (n : ℝ)) * (Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (d : ℝ)) *
                ((n : ℝ) * xa) := by
            rw [← hsq_prod]; field_simp
          rw [heqa]
          have hLn : (L'.val : ℝ) / (n : ℝ) ≤ 3 * (1 + v ^ 3) / (d : ℝ) := by
            have h1 : (L'.val : ℝ) / (n : ℝ) ≤ ((L'.val : ℝ) + 1) / (n : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hn_pos.le
            have h2 : 2 * v + 1 ≤ 3 * (1 + v ^ 3) := by nlinarith [sq_nonneg (v - 1)]
            exact h1.trans (hL'_ov_n.trans (div_le_div_of_nonneg_right h2 hd_pos.le))
          have hnxa : (n : ℝ) * xa ≤ 6 := by
            have := mul_le_mul_of_nonneg_left hxa_bd hn_pos.le
            rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
          calc 24 * ((L'.val : ℝ) / (n : ℝ)) * (Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (d : ℝ)) *
                ((n : ℝ) * xa)
              ≤ 24 * (3 * (1 + v ^ 3) / (d : ℝ)) * 2 * 6 := by
                have hnn1 : 0 ≤ (L'.val : ℝ) / (n : ℝ) := by positivity
                have hnn2 : 0 ≤ Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (d : ℝ) := by positivity
                have hnn3 : 0 ≤ (n : ℝ) * xa := by positivity
                gcongr
            _ = 864 * (1 + v ^ 3) / (d : ℝ) := by ring
        have hpart_b : (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ)) * (6 * xa) ≤ 36 / (d : ℝ) := by
          have hxa_eq : Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) * xa =
              (a.val : ℝ) * ((a.val : ℝ) + 1) / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := by
            dsimp [xa]; unfold racahX
            have hsq : Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) :=
              Real.sq_sqrt (by positivity)
            field_simp [hsqN_pos.ne']; nlinarith
          have h2' : Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) * xa ≤ 6 := by
            rw [hxa_eq]
            calc (a.val : ℝ) * ((a.val : ℝ) + 1) / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1))
                ≤ (2 * (d : ℝ) ^ 2) / (n : ℝ) := div_le_div₀ (by positivity) (by nlinarith) hn_pos hsqN_ge
              _ ≤ (2 * (3 * (n : ℝ))) / (n : ℝ) := by gcongr; linarith
              _ = 6 := by field_simp; norm_num
          rw [show (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ)) * (6 * xa) =
              6 * (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) * xa) / (d : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
        have h36 : 36 / (d : ℝ) ≤ 36 * (1 + v ^ 3) / (d : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hv_nn 3]) hd_pos.le
        rw [mul_add]
        linarith [show 864 * (1 + v ^ 3) / (d : ℝ) + 36 * (1 + v ^ 3) / (d : ℝ) =
          900 * (1 + v ^ 3) / (d : ℝ) by ring]
      calc (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ)) *
            |(racahP n (L'.val + 1) xa - racahP n L'.val xa) +
              2 * Real.sqrt xa * besselJ1 (2 * (L'.val : ℝ) * Real.sqrt xa)|
          ≤ (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ)) *
            (3 * C_E * Real.sqrt xa * (((L'.val : ℝ) + 1) / (n : ℝ) + ((L'.val : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2) +
             (24 * (L'.val : ℝ) * (xa * Real.sqrt xa) + 6 * xa)) :=
            mul_le_mul_of_nonneg_left herr12 (by positivity)
        _ ≤ (6 * C_E * (3 + 27 * R) + 900) * (1 + v ^ 3) / (d : ℝ) := by
            rw [mul_add]
            linarith [show 6 * C_E * (3 + 27 * R) * (1 + v ^ 3) / (d : ℝ) + 900 * (1 + v ^ 3) / (d : ℝ) =
              (6 * C_E * (3 + 27 * R) + 900) * (1 + v ^ 3) / (d : ℝ) by ring]
    have harg_diff : |2 * (L'.val : ℝ) * Real.sqrt xa - 2 * ((a.val : ℝ) / (d : ℝ)) * v| ≤
        6 * (1 + v ^ 3) / (d : ℝ) := by
      have harg1 : 2 * (L'.val : ℝ) * Real.sqrt xa =
          2 * (L'.val : ℝ) * Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := by
        dsimp [xa]; unfold racahX; rw [Real.sqrt_div (by positivity)]; ring
      have harg2 : 2 * ((a.val : ℝ) / (d : ℝ)) * v =
          2 * (a.val : ℝ) * Real.sqrt ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := by
        dsimp [v]; unfold vCoord racahX
        rw [Real.sqrt_div (by positivity)]
        have hdd : (a.val : ℝ) / (d : ℝ) * (d : ℝ) = (a.val : ℝ) := div_mul_cancel₀ _ hd_pos.ne'
        calc 2 * ((a.val : ℝ) / (d : ℝ)) * ((d : ℝ) * (Real.sqrt ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1))))
            = 2 * ((a.val : ℝ) / (d : ℝ) * (d : ℝ)) * (Real.sqrt ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1))) := by ring
          _ = 2 * (a.val : ℝ) * Real.sqrt ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := by rw [hdd]; ring
      rw [harg1, harg2, ← sub_div, abs_div, abs_of_pos hsqN_pos]
      have hsqL_ge : (L'.val : ℝ) ≤ Real.sqrt ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]; nlinarith
      have hsqL_le : Real.sqrt ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) ≤ (L'.val : ℝ) + 1 / 2 := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      rw [show 2 * (L'.val : ℝ) * Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) -
          2 * (a.val : ℝ) * Real.sqrt ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) =
          2 * (L'.val : ℝ) * (Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) - (a.val : ℝ)) -
          2 * (a.val : ℝ) * (Real.sqrt ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) - (L'.val : ℝ)) by ring]
      have hnum_bd : |2 * (L'.val : ℝ) * (Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) - (a.val : ℝ)) -
          2 * (a.val : ℝ) * (Real.sqrt ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) - (L'.val : ℝ))| ≤
          (L'.val : ℝ) + (a.val : ℝ) := by
        have h1 : |2 * (L'.val : ℝ) * (Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) - (a.val : ℝ))| ≤ (L'.val : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_nonneg (by linarith)]
          nlinarith [Nat.cast_nonneg (α := ℝ) L'.val]
        have h2 : |2 * (a.val : ℝ) * (Real.sqrt ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) - (L'.val : ℝ))| ≤ (a.val : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_nonneg (by linarith)]
          nlinarith [Nat.cast_nonneg (α := ℝ) a.val]
        exact (abs_sub _ _).trans (add_le_add h1 h2)
      have hLn : (L'.val : ℝ) / (n : ℝ) ≤ (2 * v + 1) / (d : ℝ) :=
        (div_le_div_of_nonneg_right (by linarith) hn_pos.le).trans hL'_ov_n
      have han : (a.val : ℝ) / (n : ℝ) ≤ 3 / (d : ℝ) := by
        rw [div_le_div_iff₀ hn_pos hd_pos]; nlinarith
      have h6v : (2 * v + 1) + 3 ≤ 6 * (1 + v ^ 3) := by
        have : 0 ≤ (v - 1) ^ 2 * (6 * v + 2) := by positivity
        nlinarith
      calc _ ≤ ((L'.val : ℝ) + (a.val : ℝ)) / (n : ℝ) := div_le_div₀ (by positivity) hnum_bd hn_pos hsqN_ge
        _ = (L'.val : ℝ) / (n : ℝ) + (a.val : ℝ) / (n : ℝ) := add_div _ _ _
        _ ≤ (2 * v + 1) / (d : ℝ) + 3 / (d : ℝ) := add_le_add hLn han
        _ = ((2 * v + 1) + 3) / (d : ℝ) := (add_div _ _ _).symm
        _ ≤ 6 * (1 + v ^ 3) / (d : ℝ) := div_le_div_of_nonneg_right h6v hd_pos.le
    have hJ_comp : |2 * (Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (d : ℝ)) *
          besselJ1 (2 * (L'.val : ℝ) * Real.sqrt xa) -
          2 * ((a.val : ℝ) / (d : ℝ)) * besselJ1 (2 * ((a.val : ℝ) / (d : ℝ)) * v)| ≤
        24 * (1 + v ^ 3) / (d : ℝ) := by
      rw [show 2 * (Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (d : ℝ)) *
            besselJ1 (2 * (L'.val : ℝ) * Real.sqrt xa) -
            2 * ((a.val : ℝ) / (d : ℝ)) * besselJ1 (2 * ((a.val : ℝ) / (d : ℝ)) * v) =
          2 * ((Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) - (a.val : ℝ)) / (d : ℝ)) *
            besselJ1 (2 * (L'.val : ℝ) * Real.sqrt xa) +
          2 * ((a.val : ℝ) / (d : ℝ)) *
            (besselJ1 (2 * (L'.val : ℝ) * Real.sqrt xa) - besselJ1 (2 * ((a.val : ℝ) / (d : ℝ)) * v)) by ring]
      have ht1 : |2 * ((Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) - (a.val : ℝ)) / (d : ℝ)) *
          besselJ1 (2 * (L'.val : ℝ) * Real.sqrt xa)| ≤ 1 / (d : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div,
          abs_of_nonneg (by linarith), abs_of_pos hd_pos]
        calc 2 * ((Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) - (a.val : ℝ)) / (d : ℝ)) *
              |besselJ1 (2 * (L'.val : ℝ) * Real.sqrt xa)|
            ≤ 2 * ((1 / 2) / (d : ℝ)) * 1 := by gcongr; linarith; exact abs_besselJ1_le_one _
          _ = 1 / (d : ℝ) := by ring
      have ht2 : |2 * ((a.val : ℝ) / (d : ℝ)) *
          (besselJ1 (2 * (L'.val : ℝ) * Real.sqrt xa) - besselJ1 (2 * ((a.val : ℝ) / (d : ℝ)) * v))| ≤
          12 * (1 + v ^ 3) / (d : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (by positivity)]
        calc 2 * ((a.val : ℝ) / (d : ℝ)) *
              |besselJ1 (2 * (L'.val : ℝ) * Real.sqrt xa) - besselJ1 (2 * ((a.val : ℝ) / (d : ℝ)) * v)|
            ≤ 2 * 1 * (6 * (1 + v ^ 3) / (d : ℝ)) := by
              gcongr; exact (besselJ1_lipschitz _ _).trans harg_diff
          _ = 12 * (1 + v ^ 3) / (d : ℝ) := by ring
      have h1v : 1 / (d : ℝ) ≤ 12 * (1 + v ^ 3) / (d : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hv_nn 3]) hd_pos.le
      exact (abs_add_le _ _).trans (by
        linarith [show 12 * (1 + v ^ 3) / (d : ℝ) + 12 * (1 + v ^ 3) / (d : ℝ) =
          24 * (1 + v ^ 3) / (d : ℝ) by ring])
    have heq : (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ)) *
          (racahP n (L'.val + 1) xa - racahP n L'.val xa) +
          2 * ((a.val : ℝ) / (d : ℝ)) * besselJ1 (2 * ((a.val : ℝ) / (d : ℝ)) * v) =
        ((Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ)) *
          (racahP n (L'.val + 1) xa - racahP n L'.val xa) +
          2 * (Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (d : ℝ)) *
            besselJ1 (2 * (L'.val : ℝ) * Real.sqrt xa)) -
        (2 * (Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (d : ℝ)) *
          besselJ1 (2 * (L'.val : ℝ) * Real.sqrt xa) -
          2 * ((a.val : ℝ) / (d : ℝ)) * besselJ1 (2 * ((a.val : ℝ) / (d : ℝ)) * v)) := by ring
    rw [heq]
    have hsum : (6 * C_E * (3 + 27 * R) + 900) * (1 + v ^ 3) / (d : ℝ) +
        24 * (1 + v ^ 3) / (d : ℝ) = (6 * C_E * (3 + 27 * R) + 924) * (1 + v ^ 3) / (d : ℝ) := by ring
    exact (abs_sub _ _).trans (by linarith)

/-- Forward difference convergence for `G1Disc`: for `0 ≤ L' ≤ M` and `d^2/2 ≤ n ≤ R d^2`,
`|(√(n(n+1)) / d^2) * (G1Disc (L' + 1) - G1Disc L') + 2 * G1Cont (vCoord d n L')| ≤ C_d1 * (1 + v^3) / d`. -/
lemma step3_G1_diff_conv (R : ℝ) (hR : 1 ≤ R) :
    ∃ C_d1 : ℝ, 0 ≤ C_d1 ∧
      ∀ (d n : ℕ) (_S : SphericalTensorSystem n), 32 ≤ d → d ^ 2 / 2 ≤ n → (n : ℝ) ≤ R * (d : ℝ) ^ 2 →
        ∀ (L' : Fin (n + 1)) (hL' : L'.val ≤ bulkCutoffM d n) (hL'n : L'.val + 1 ≤ n),
          |(Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) *
            (G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L') +
            2 * G1Cont (vCoord d n L'.val)| ≤ C_d1 * (1 + vCoord d n L'.val ^ 3) / (d : ℝ) := by
  obtain ⟨C_E, hCE_pos, hpart1⟩ := lem_elem_racah_part1
  let C_p : ℝ := 6 * C_E * (3 + 27 * R) + 924
  let C_1 : ℝ := 30 * C_p + 120 + 120 + 400
  refine ⟨C_1, by positivity, ?_⟩
  intro d n S hd hn hnR L' hL' hL'n
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hn_16d : 16 * d ≤ n := by
    have h1 : 32 * d ≤ d ^ 2 := by nlinarith
    omega
  set v := vCoord d n L'.val
  have hv_nn : 0 ≤ v := vCoord_nonneg d n L'.val
  -- Step 1: Rewrite `(√(n(n+1)) / d^2) * (G1Disc (L'+1) - G1Disc L')` as `(1/d) ∑_{a : Fin d} ...`.
  have hsum_disc : (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) *
      (G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L') =
      (1 / (d : ℝ)) * ∑ a : Fin d,
        ((2 * (a.val : ℝ) + 1) / (d : ℝ)) * betaDisc d n ⟨a.val, by omega⟩ *
        ((Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ)) *
          (racahP n a.val (racahX n (L'.val + 1)) - racahP n a.val (racahX n L'.val))) := by
    unfold G1Disc
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hfilt : ∑ a : Fin (n + 1),
        ((2 * (a.val : ℝ) + 1) * betaDisc d n a * racahP n a.val (racahX n (L'.val + 1)) -
         (2 * (a.val : ℝ) + 1) * betaDisc d n a * racahP n a.val (racahX n L'.val)) =
        ∑ a : Fin d,
        ((2 * (a.val : ℝ) + 1) * betaDisc d n ⟨a.val, by omega⟩ *
          (racahP n a.val (racahX n (L'.val + 1)) - racahP n a.val (racahX n L'.val))) := by
      have hsub : ∑ a : Fin (n + 1),
          ((2 * (a.val : ℝ) + 1) * betaDisc d n a * racahP n a.val (racahX n (L'.val + 1)) -
           (2 * (a.val : ℝ) + 1) * betaDisc d n a * racahP n a.val (racahX n L'.val)) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => a.val < d),
          ((2 * (a.val : ℝ) + 1) * betaDisc d n a * racahP n a.val (racahX n (L'.val + 1)) -
           (2 * (a.val : ℝ) + 1) * betaDisc d n a * racahP n a.val (racahX n L'.val)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
        rw [betaDisc_eq_zero_of_ge (by omega) a ha]; ring
      rw [hsub]
      refine Finset.sum_bij (fun a ha => ⟨a.val, (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin d => x.val) h))
        (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩)
        (fun a _ => by
          have hfin : (⟨a.val, by omega⟩ : Fin (n + 1)) = a := Fin.ext rfl
          rw [hfin]; ring)
    rw [hfilt, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  let g : ℝ → ℝ := fun r => 4 * r ^ 2 * betaProfile r * besselJ1 (2 * r * v)
  have h2G1_eq : 2 * G1Cont v = ∫ r in (0 : ℝ)..1, g r := by
    unfold G1Cont; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => by dsimp [g]; ring
  have hterm_diff : ∀ a : Fin d,
      |((2 * (a.val : ℝ) + 1) / (d : ℝ)) * betaDisc d n ⟨a.val, by omega⟩ *
        ((Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ)) *
          (racahP n a.val (racahX n (L'.val + 1)) - racahP n a.val (racahX n L'.val))) +
        g ((a.val : ℝ) / (d : ℝ))| ≤ (30 * C_p + 120 + 120) * (1 + v ^ 3) / (d : ℝ) := by
    intro a
    have halt : a.val < d := a.isLt
    have ha_le : (a.val : ℝ) ≤ (d : ℝ) := by exact_mod_cast halt.le
    have hr_le : (a.val : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr ha_le
    have hP_diff := step3_G1_diff_kernel R C_E hR hCE_pos hpart1 S hd hn hnR L' hL' hL'n a
    -- 2. Split the 3-factor difference cleanly (`A1 B1 P1 + A2 B2 P2 = A1 B1 (P1 + P2) + ...`):
    let A1 := (2 * (a.val : ℝ) + 1) / (d : ℝ)
    let A2 := 2 * ((a.val : ℝ) / (d : ℝ))
    let B1 := betaDisc d n ⟨a.val, by omega⟩
    let B2 := betaProfile ((a.val : ℝ) / (d : ℝ))
    let P1 := (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ)) *
      (racahP n a.val (racahX n (L'.val + 1)) - racahP n a.val (racahX n L'.val))
    let P2 := 2 * ((a.val : ℝ) / (d : ℝ)) * besselJ1 (2 * ((a.val : ℝ) / (d : ℝ)) * v)
    have hg_eq : g ((a.val : ℝ) / (d : ℝ)) = A2 * B2 * P2 := by dsimp [g, A2, B2, P2]; ring
    have hsplit3 : A1 * B1 * P1 + A2 * B2 * P2 =
        A1 * B1 * (P1 + P2) - (A1 - A2) * B1 * P2 - A2 * (B1 - B2) * P2 := by ring
    change |A1 * B1 * P1 + g ((a.val : ℝ) / (d : ℝ))| ≤ _
    rw [hg_eq, hsplit3]
    have hA1 : |A1| ≤ 2 := by
      dsimp [A1]; rw [abs_of_pos (by positivity), div_le_iff₀ hd_pos]
      have : a.val + 1 ≤ d := by omega
      have : (a.val : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
      linarith
    have hA2 : |A2| ≤ 2 := by dsimp [A2]; rw [abs_of_nonneg (by positivity)]; linarith
    have hB1 : |B1| ≤ 15 := (abs_betaDisc_le d n ⟨a.val, by omega⟩).trans (by norm_num)
    have hP2 : |P2| ≤ 2 := by
      dsimp [P2]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (by positivity)]
      calc 2 * ((a.val : ℝ) / (d : ℝ)) * |besselJ1 (2 * ((a.val : ℝ) / (d : ℝ)) * v)|
          ≤ 2 * 1 * 1 := by gcongr; exact abs_besselJ1_le_one _
        _ = 2 := by ring
    have hd1 : |A1 * B1 * (P1 + P2)| ≤ 30 * C_p * (1 + v ^ 3) / (d : ℝ) := by
      rw [abs_mul, abs_mul]
      calc |A1| * |B1| * |P1 + P2| ≤ 2 * 15 * (C_p * (1 + v ^ 3) / (d : ℝ)) := by gcongr
        _ = 30 * C_p * (1 + v ^ 3) / (d : ℝ) := by ring
    have hd2 : |(A1 - A2) * B1 * P2| ≤ 120 * (1 + v ^ 3) / (d : ℝ) := by
      have hA12 : |A1 - A2| = 1 / (d : ℝ) := by
        dsimp [A1, A2]; rw [show (2 * (a.val : ℝ) + 1) / (d : ℝ) - 2 * ((a.val : ℝ) / (d : ℝ)) = 1 / (d : ℝ) by ring,
          abs_of_pos (by positivity)]
      rw [abs_mul, abs_mul, hA12]
      calc (1 / (d : ℝ)) * |B1| * |P2| ≤ (1 / (d : ℝ)) * 15 * 2 := by gcongr
        _ = 30 / (d : ℝ) := by ring
        _ ≤ 120 * (1 + v ^ 3) / (d : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hv_nn 3]) hd_pos.le
    have hd3 : |A2 * (B1 - B2) * P2| ≤ 120 * (1 + v ^ 3) / (d : ℝ) := by
      rw [abs_mul, abs_mul]
      have hB12 : |B1 - B2| ≤ 30 / (d : ℝ) := abs_betaDisc_sub_betaProfile (by omega) ⟨a.val, by omega⟩ halt
      calc |A2| * |B1 - B2| * |P2| ≤ 2 * (30 / (d : ℝ)) * 2 := by gcongr
        _ = 120 / (d : ℝ) := by ring
        _ ≤ 120 * (1 + v ^ 3) / (d : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hv_nn 3]) hd_pos.le
    have htri : |A1 * B1 * (P1 + P2) - (A1 - A2) * B1 * P2 - A2 * (B1 - B2) * P2| ≤
        |A1 * B1 * (P1 + P2)| + |(A1 - A2) * B1 * P2| + |A2 * (B1 - B2) * P2| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have hsum : 30 * C_p * (1 + v ^ 3) / (d : ℝ) + 120 * (1 + v ^ 3) / (d : ℝ) + 120 * (1 + v ^ 3) / (d : ℝ) =
        (30 * C_p + 120 + 120) * (1 + v ^ 3) / (d : ℝ) := by ring
    linarith
  -- Step 2: Riemann sum error for `g` on `[0, 1]` (`L_g = 400 * (1 + v^3)`).
  have hriem : |(1 / (d : ℝ)) * (∑ a : Fin d, g ((a.val : ℝ) / (d : ℝ))) - 2 * G1Cont v| ≤
      400 * (1 + v ^ 3) / (d : ℝ) := by
    have h1 : (d : ℝ) * (1 / (d : ℝ)) = 1 := mul_one_div_cancel hd_pos.ne'
    have hlip : ∀ x ∈ Set.Icc (0 : ℝ) ((d : ℝ) * (1 / (d : ℝ))),
        ∀ y ∈ Set.Icc (0 : ℝ) ((d : ℝ) * (1 / (d : ℝ))),
        |g x - g y| ≤ (400 * (1 + v ^ 3)) * |x - y| := by
      intro x hx y hy
      rw [h1] at hx hy
      dsimp [g]
      have hsplit3 : 4 * x ^ 2 * betaProfile x * besselJ1 (2 * x * v) -
          4 * y ^ 2 * betaProfile y * besselJ1 (2 * y * v) =
          4 * (x + y) * (x - y) * betaProfile x * besselJ1 (2 * x * v) +
          4 * y ^ 2 * (betaProfile x - betaProfile y) * besselJ1 (2 * x * v) +
          4 * y ^ 2 * betaProfile y * (besselJ1 (2 * x * v) - besselJ1 (2 * y * v)) := by ring
      rw [hsplit3]
      have ht1 : |4 * (x + y) * (x - y) * betaProfile x * besselJ1 (2 * x * v)| ≤ 120 * |x - y| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_nonneg (by linarith [hx.1, hy.1])]
        calc 4 * (x + y) * |x - y| * |betaProfile x| * |besselJ1 (2 * x * v)|
            ≤ 4 * 2 * |x - y| * 15 * 1 := by
              gcongr
              · linarith [hx.2, hy.2]
              · exact (abs_betaProfile_le x).trans (by norm_num)
              · exact abs_besselJ1_le_one _
          _ = 120 * |x - y| := by ring
      have ht2 : |4 * y ^ 2 * (betaProfile x - betaProfile y) * besselJ1 (2 * x * v)| ≤ 240 * |x - y| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (sq_nonneg y)]
        calc 4 * y ^ 2 * |betaProfile x - betaProfile y| * |besselJ1 (2 * x * v)|
            ≤ 4 * 1 * (60 * |x - y|) * 1 := by
              gcongr
              · nlinarith [hy.1, hy.2]
              · exact betaProfile_lipschitz_Icc hx.1 hx.2 hy.1 hy.2
              · exact abs_besselJ1_le_one _
          _ = 240 * |x - y| := by ring
      have ht3 : |4 * y ^ 2 * betaProfile y * (besselJ1 (2 * x * v) - besselJ1 (2 * y * v))| ≤ 120 * v * |x - y| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (sq_nonneg y)]
        have hj : |besselJ1 (2 * x * v) - besselJ1 (2 * y * v)| ≤ 2 * v * |x - y| := by
          calc |besselJ1 (2 * x * v) - besselJ1 (2 * y * v)|
              ≤ |2 * x * v - 2 * y * v| := besselJ1_lipschitz _ _
            _ = 2 * v * |x - y| := by
              rw [show 2 * x * v - 2 * y * v = (2 * v) * (x - y) by ring, abs_mul, abs_of_nonneg (by linarith)]
        calc 4 * y ^ 2 * |betaProfile y| * |besselJ1 (2 * x * v) - besselJ1 (2 * y * v)|
            ≤ 4 * 1 * 15 * (2 * v * |x - y|) := by
              gcongr
              · nlinarith [hy.1, hy.2]
              · exact (abs_betaProfile_le y).trans (by norm_num)
          _ = 120 * v * |x - y| := by ring
      have hsum : 120 * |x - y| + 240 * |x - y| + 120 * v * |x - y| ≤ (400 * (1 + v ^ 3)) * |x - y| := by
        have hpoly : 360 + 120 * v ≤ 400 * (1 + v ^ 3) := by
          have : 0 ≤ (10 * v - 3) ^ 2 * (4 * v + 3) := by positivity
          nlinarith
        nlinarith [abs_nonneg (x - y)]
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
    have hrem := riemann_sum_error_left (g := g) (L := 400 * (1 + v ^ 3)) (h := 1 / (d : ℝ))
      (by positivity) (by positivity) d (Continuous.continuousOn (by dsimp [g]; fun_prop)) hlip
    rw [h1] at hrem
    have hfin_eq : ∑ a : Fin d, g ((a.val : ℝ) / (d : ℝ)) =
        ∑ k ∈ Finset.range d, g ((k : ℝ) * (1 / (d : ℝ))) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => g ((k : ℝ) / (d : ℝ))) d]
      refine Finset.sum_congr rfl fun k _ => by rw [mul_one_div]
    rw [hfin_eq, h2G1_eq]
    calc _ ≤ 400 * (1 + v ^ 3) * 1 * (1 / (d : ℝ)) := hrem
      _ = 400 * (1 + v ^ 3) / (d : ℝ) := by ring
  -- Step 3: Combine via triangle inequality!
  have hdisc_riem : |(Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) *
        (G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L') +
        (1 / (d : ℝ)) * ∑ a : Fin d, g ((a.val : ℝ) / (d : ℝ))| ≤
      (30 * C_p + 120 + 120) * (1 + v ^ 3) / (d : ℝ) := by
    rw [hsum_disc, ← mul_add, ← Finset.sum_add_distrib, abs_mul, abs_of_pos (by positivity : 0 < 1 / (d : ℝ))]
    have hsum : |∑ a : Fin d, (((2 * (a.val : ℝ) + 1) / (d : ℝ)) * betaDisc d n ⟨a.val, by omega⟩ *
          ((Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ)) *
            (racahP n a.val (racahX n (L'.val + 1)) - racahP n a.val (racahX n L'.val))) +
          g ((a.val : ℝ) / (d : ℝ)))| ≤
        (d : ℝ) * ((30 * C_p + 120 + 120) * (1 + v ^ 3) / (d : ℝ)) := by
      calc |∑ a : Fin d, _|
          ≤ ∑ a : Fin d, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : Fin d, ((30 * C_p + 120 + 120) * (1 + v ^ 3) / (d : ℝ)) :=
            Finset.sum_le_sum fun a _ => hterm_diff a
        _ = (d : ℝ) * ((30 * C_p + 120 + 120) * (1 + v ^ 3) / (d : ℝ)) := by simp
    calc (1 / (d : ℝ)) * |∑ a : Fin d, _|
        ≤ (1 / (d : ℝ)) * ((d : ℝ) * ((30 * C_p + 120 + 120) * (1 + v ^ 3) / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (30 * C_p + 120 + 120) * (1 + v ^ 3) / (d : ℝ) := by field_simp
  have htri : |(Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) *
        (G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L') + 2 * G1Cont v| ≤
      |(Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) *
        (G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L') +
        (1 / (d : ℝ)) * ∑ a : Fin d, g ((a.val : ℝ) / (d : ℝ))| +
      |(1 / (d : ℝ)) * ∑ a : Fin d, g ((a.val : ℝ) / (d : ℝ)) - 2 * G1Cont v| := by
    have heq : (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) *
          (G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L') + 2 * G1Cont v =
        ((Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) *
          (G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L') +
          (1 / (d : ℝ)) * ∑ a : Fin d, g ((a.val : ℝ) / (d : ℝ))) -
        ((1 / (d : ℝ)) * ∑ a : Fin d, g ((a.val : ℝ) / (d : ℝ)) - 2 * G1Cont v) := by ring
    rw [heq]; exact abs_sub _ _
  have hsum_eq : (30 * C_p + 120 + 120) * (1 + v ^ 3) / (d : ℝ) + 400 * (1 + v ^ 3) / (d : ℝ) =
      C_1 * (1 + v ^ 3) / (d : ℝ) := by dsimp [C_1]; ring
  linarith

set_option maxHeartbeats 600000 in
/-- **Step 3B (`eq:G1_conv`):** For `R ≥ 1`, `32 ≤ d`, `d^2 / 2 ≤ n ≤ R d^2`, and `0 ≤ L' ≤ M`,
`|((n(n+1)) / d^4) * racahGamma n (G1Disc d n) L' - G1Cont (vCoord d n L') ^ 2| ≤ C_g1 * (1 + v) / d`. -/
theorem step3_G1_conv (R : ℝ) (hR : 1 ≤ R) :
    ∃ C_g1 : ℝ, 0 ≤ C_g1 ∧
      ∀ (d n : ℕ) (S : SphericalTensorSystem n), 32 ≤ d → d ^ 2 / 2 ≤ n → (n : ℝ) ≤ R * (d : ℝ) ^ 2 →
        ∀ L' : Fin (n + 1), L'.val ≤ bulkCutoffM d n →
          |(((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 4) * racahGamma n (G1Disc d n) L' -
            G1Cont (vCoord d n L'.val) ^ 2| ≤ C_g1 * (1 + vCoord d n L'.val) / (d : ℝ) := by
  obtain ⟨C_d1, hCd1_nn, hdiff⟩ := step3_G1_diff_conv R hR
  let C_sq : ℝ := (C_d1 + 480) * (5 * C_d1 + 510000)
  refine ⟨C_sq + 4200000, by positivity, ?_⟩
  intro d n S hd hn hnR L' hL'
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd32 : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : 1024 ≤ d ^ 2 := by nlinarith
    have h2 : 1 ≤ n := by omega
    exact_mod_cast h2
  have hn_16d : 16 * d ≤ n := by
    have h1 : 32 * d ≤ d ^ 2 := by nlinarith
    omega
  have hn_d2' : d + 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_lo : (d : ℝ) ^ 2 / 3 ≤ (n : ℝ) := by
    have : d ^ 2 ≤ 2 * n + 1 := by omega
    have : (d : ℝ) ^ 2 ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast this
    nlinarith
  obtain ⟨_, _, hM_half, _, _⟩ := bulkCutoffM_props hd hn
  have hL'_half : L'.val ≤ n / 2 := le_trans hL' hM_half
  have hL'n : L'.val + 1 ≤ n := by omega
  set v := vCoord d n L'.val
  have hv_nn : 0 ≤ v := vCoord_nonneg d n L'.val
  have hsqN_pos : 0 < Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
  have hsqN_le : Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) ≤ 2 * (n : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hsqN_sq : (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) ^ 2 =
      ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 4 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; ring
  -- Helper: bound `|D^2 - 4 G1Cont v^2|` for any `L0 ≤ M` with `L0 ≤ L'` and `|v - v0| ≤ 6 / d`.
  have hD_sq_bound : ∀ (L0 : Fin (n + 1)) (hL0M : L0.val ≤ bulkCutoffM d n) (hL0n : L0.val + 1 ≤ n),
      vCoord d n L0.val ≤ v → v - vCoord d n L0.val ≤ 6 / (d : ℝ) →
      |((Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) *
          (G1Disc d n ⟨L0.val + 1, by omega⟩ - G1Disc d n L0)) ^ 2 -
        4 * G1Cont v ^ 2| ≤ C_sq * (1 + v) / (d : ℝ) := by
    intro L0 hL0M hL0n hv0_le hv_gap
    set v0 := vCoord d n L0.val
    have hv0_nn : 0 ≤ v0 := vCoord_nonneg d n L0.val
    set D := (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) *
      (G1Disc d n ⟨L0.val + 1, by omega⟩ - G1Disc d n L0)
    have hD_plus : |D + 2 * G1Cont v| ≤ (C_d1 + 480) * (1 + v ^ 3) / (d : ℝ) := by
      have h1 := hdiff d n S hd hn hnR L0 hL0M hL0n
      have h2 : |2 * G1Cont v - 2 * G1Cont v0| ≤ 480 / (d : ℝ) := by
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |G1Cont v - G1Cont v0| ≤ 2 * (40 * |v - v0|) :=
              mul_le_mul_of_nonneg_left (G1Cont_lipschitz v v0) (by norm_num)
          _ = 80 * (v - v0) := by rw [abs_of_nonneg (by linarith)]; ring
          _ ≤ 80 * (6 / (d : ℝ)) := by gcongr
          _ = 480 / (d : ℝ) := by ring
      have hv03 : 1 + v0 ^ 3 ≤ 1 + v ^ 3 := by
        have := pow_le_pow_left₀ hv0_nn hv0_le 3; linarith
      have h1' : |D + 2 * G1Cont v0| ≤ C_d1 * (1 + v ^ 3) / (d : ℝ) :=
        h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv03 hCd1_nn) hd_pos.le)
      have h2' : 480 / (d : ℝ) ≤ 480 * (1 + v ^ 3) / (d : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hv_nn 3]) hd_pos.le
      rw [show D + 2 * G1Cont v = (D + 2 * G1Cont v0) + (2 * G1Cont v - 2 * G1Cont v0) by ring]
      exact (abs_add_le _ _).trans (by
        linarith [show C_d1 * (1 + v ^ 3) / (d : ℝ) + 480 * (1 + v ^ 3) / (d : ℝ) =
          (C_d1 + 480) * (1 + v ^ 3) / (d : ℝ) by ring])
    have hD_minus : |D - 2 * G1Cont v| ≤ (5 * C_d1 + 510000) / (1 + v ^ 2) := by
      by_cases hv0_ge1 : 1 ≤ v0
      · have hL0_pos : 1 ≤ L0.val := by
          by_contra h0; push Not at h0
          have h0eq : L0.val = 0 := by omega
          have : v0 = 0 := by dsimp [v0]; unfold vCoord racahX; simp [h0eq]
          linarith
        have hL0_half : L0.val ≤ n / 2 := le_trans hL0M hM_half
        have hmid := step2_G1Disc_diff_mid hd hn S L0 hL0_pos hL0_half hv0_ge1
        have hD_bd : |D| ≤ 100000 / v0 ^ 2 := by
          dsimp [D]; rw [abs_mul, abs_of_pos (by positivity)]
          calc (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) *
                |G1Disc d n ⟨L0.val + 1, by omega⟩ - G1Disc d n L0|
              ≤ (2 * (n : ℝ) / (d : ℝ) ^ 2) * (50000 * (d : ℝ) ^ 2 / ((n : ℝ) * v0 ^ 2)) :=
                mul_le_mul (div_le_div_of_nonneg_right hsqN_le (by positivity)) hmid (abs_nonneg _) (by positivity)
            _ = 100000 / v0 ^ 2 := by field_simp; ring
        have hv_le2v0 : v ≤ 2 * v0 := by
          have : 6 / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; linarith
          linarith
        have h1v2 : 1 + v ^ 2 ≤ 5 * v0 ^ 2 := by nlinarith
        have hD_bd2 : |D| ≤ 500000 / (1 + v ^ 2) := by
          refine hD_bd.trans ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        have hG : |2 * G1Cont v| ≤ 2040 / (1 + v ^ 2) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h := abs_G1Cont_le v
          linarith [show 2 * (1020 / (1 + v ^ 2)) = 2040 / (1 + v ^ 2) by ring]
        have hsum : 500000 / (1 + v ^ 2) + 2040 / (1 + v ^ 2) ≤ (5 * C_d1 + 510000) / (1 + v ^ 2) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        exact (abs_sub _ _).trans (by linarith)
      · push Not at hv0_ge1
        have hv_lt2 : v ≤ 2 := by
          have : 6 / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; linarith
          linarith
        have h1v2 : 1 + v ^ 2 ≤ 5 := by nlinarith
        have hD_bd : |D| ≤ C_d1 + 2040 := by
          have h1 := hdiff d n S hd hn hnR L0 hL0M hL0n
          have h1' : |D + 2 * G1Cont v0| ≤ C_d1 := by
            have hv03 : 1 + v0 ^ 3 ≤ 2 := by
              have : v0 ^ 3 ≤ 1 := by nlinarith [sq_nonneg v0]
              linarith
            calc |D + 2 * G1Cont v0| ≤ C_d1 * (1 + v0 ^ 3) / (d : ℝ) := h1
              _ ≤ C_d1 * 2 / 32 :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hv03 hCd1_nn) (by norm_num) hd32
              _ ≤ C_d1 := by linarith
          have hG0 : |2 * G1Cont v0| ≤ 2040 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h := abs_G1Cont_le v0
            have h1 : 1020 / (1 + v0 ^ 2) ≤ 1020 := div_le_self (by norm_num) (by nlinarith)
            linarith
          have htri : |D| ≤ |D + 2 * G1Cont v0| + |2 * G1Cont v0| := by
            simpa [add_sub_cancel_right] using abs_sub (D + 2 * G1Cont v0) (2 * G1Cont v0)
          linarith
        have hG : |2 * G1Cont v| ≤ 2040 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h := abs_G1Cont_le v
          have h1 : 1020 / (1 + v ^ 2) ≤ 1020 := div_le_self (by norm_num) (by nlinarith)
          linarith
        have hsub : |D - 2 * G1Cont v| ≤ C_d1 + 4080 := (abs_sub _ _).trans (by linarith)
        refine hsub.trans ?_
        rw [le_div_iff₀ (by positivity)]
        nlinarith
    have h1v3 : 1 + v ^ 3 ≤ (1 + v) * (1 + v ^ 2) := by nlinarith [sq_nonneg v]
    have hsq_eq : D ^ 2 - 4 * G1Cont v ^ 2 = (D + 2 * G1Cont v) * (D - 2 * G1Cont v) := by ring
    rw [hsq_eq, abs_mul]
    calc |D + 2 * G1Cont v| * |D - 2 * G1Cont v|
        ≤ ((C_d1 + 480) * (1 + v ^ 3) / (d : ℝ)) * ((5 * C_d1 + 510000) / (1 + v ^ 2)) :=
          mul_le_mul hD_plus hD_minus (abs_nonneg _) (by positivity)
      _ ≤ ((C_d1 + 480) * ((1 + v) * (1 + v ^ 2)) / (d : ℝ)) * ((5 * C_d1 + 510000) / (1 + v ^ 2)) := by
          gcongr
      _ = C_sq * (1 + v) / (d : ℝ) := by
          have hpos : 1 + v ^ 2 ≠ 0 := by positivity
          dsimp [C_sq]; field_simp
  -- Split `L' = 0` vs `1 ≤ L' ≤ M`:
  by_cases hL'0 : L'.val = 0
  · have hv0 : v = 0 := by dsimp [v]; unfold vCoord racahX; simp [hL'0]
    have hG10 : G1Cont 0 = 0 := by
      unfold G1Cont
      have hJ10 : besselJ1 0 = 0 := by
        unfold besselJ1; simp only [zero_mul, Real.sin_zero, mul_zero, intervalIntegral.integral_zero]
      simp [hJ10]
    have hgam0 : racahGamma n (G1Disc d n) L' =
        (racahA n 1 / 2) * (G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L') ^ 2 := by
      unfold racahGamma
      simp only [hL'0, show ¬(1 ≤ 0) from by omega, Nat.cast_zero, mul_zero, zero_add, mul_one, ↓reduceDIte]
      have h1 : 1 ≤ n := by omega
      simp [h1]; ring
    rw [hv0, hG10, zero_pow (by norm_num), sub_zero, hgam0]
    have hA1_nn : 0 ≤ racahA n 1 := racahA_nonneg (by omega)
    have hA1_le : racahA n 1 ≤ 1 := by
      have := racahA_le_val (n := n) (k := 1) (by omega) (by omega)
      norm_num at this; linarith
    have heq : (((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 4) *
        ((racahA n 1 / 2) * (G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L') ^ 2) =
        (racahA n 1 / 2) * ((Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) *
          (G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L')) ^ 2 := by
      rw [mul_pow, hsqN_sq]; ring
    rw [heq, abs_of_nonneg (by positivity)]
    have hD0 := hD_sq_bound L' hL' hL'n le_rfl (by rw [sub_self]; positivity)
    rw [hv0, hG10, zero_pow (by norm_num), mul_zero, sub_zero, abs_of_nonneg (sq_nonneg _)] at hD0
    calc (racahA n 1 / 2) * ((Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) *
            (G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L')) ^ 2
        ≤ 1 * (C_sq * (1 + 0) / (d : ℝ)) := by
          exact mul_le_mul (by linarith) hD0 (sq_nonneg _) (by norm_num)
      _ ≤ (C_sq + 4200000) * (1 + 0) / (d : ℝ) := by
          rw [one_mul]; exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
  · have hL'1 : 1 ≤ L'.val := by omega
    let Lprev : Fin (n + 1) := ⟨L'.val - 1, by omega⟩
    have hLpM : Lprev.val ≤ bulkCutoffM d n := by dsimp [Lprev]; omega
    have hLpn : Lprev.val + 1 ≤ n := by dsimp [Lprev]; omega
    have hLp_succ : (⟨Lprev.val + 1, by omega⟩ : Fin (n + 1)) = L' := Fin.ext (by dsimp [Lprev]; omega)
    have hv_prev_le : vCoord d n Lprev.val ≤ v := by
      dsimp [v, Lprev]; unfold vCoord racahX
      apply mul_le_mul_of_nonneg_left _ hd_pos.le
      apply Real.sqrt_le_sqrt
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h1 : (L'.val - 1 : ℕ) ≤ L'.val := Nat.sub_le _ _
      have h2 : ((L'.val - 1 : ℕ) : ℝ) ≤ (L'.val : ℝ) := Nat.cast_le.mpr h1
      nlinarith [Nat.cast_nonneg (α := ℝ) (L'.val - 1)]
    have hv_gap : v - vCoord d n Lprev.val ≤ 6 / (d : ℝ) := by
      have hsq_diff : Real.sqrt ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) -
          Real.sqrt (((L'.val - 1 : ℕ) : ℝ) * (((L'.val - 1 : ℕ) : ℝ) + 1)) ≤ 2 := by
        have h1 : Real.sqrt ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) ≤ (L'.val : ℝ) + 1 := by
          rw [Real.sqrt_le_left (by positivity)]; nlinarith
        have h2 : ((L'.val - 1 : ℕ) : ℝ) ≤
            Real.sqrt (((L'.val - 1 : ℕ) : ℝ) * (((L'.val - 1 : ℕ) : ℝ) + 1)) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]; nlinarith
        have h3 : ((L'.val - 1 : ℕ) : ℝ) = (L'.val : ℝ) - 1 := by
          rw [Nat.cast_sub hL'1, Nat.cast_one]
        linarith
      have hv_eq : v - vCoord d n Lprev.val =
          (d : ℝ) / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) *
          (Real.sqrt ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) -
            Real.sqrt (((L'.val - 1 : ℕ) : ℝ) * (((L'.val - 1 : ℕ) : ℝ) + 1))) := by
        dsimp [v, Lprev]; unfold vCoord racahX
        rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]; ring
      rw [hv_eq]
      have hsqN_ge : (n : ℝ) ≤ Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := by
        rw [Real.le_sqrt hn_pos.le (by positivity)]; nlinarith
      have hdn : (d : ℝ) / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) ≤ 3 / (d : ℝ) := by
        calc (d : ℝ) / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1))
            ≤ (d : ℝ) / (n : ℝ) := div_le_div_of_nonneg_left hd_pos.le hn_pos hsqN_ge
          _ ≤ 3 / (d : ℝ) := by rw [div_le_div_iff₀ hn_pos hd_pos]; linarith
      calc _ ≤ (3 / (d : ℝ)) * 2 :=
            mul_le_mul hdn hsq_diff (by
              have : Real.sqrt (((L'.val - 1 : ℕ) : ℝ) * (((L'.val - 1 : ℕ) : ℝ) + 1)) ≤
                  Real.sqrt ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) := by
                apply Real.sqrt_le_sqrt
                have h2 : ((L'.val - 1 : ℕ) : ℝ) ≤ (L'.val : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
                nlinarith [Nat.cast_nonneg (α := ℝ) (L'.val - 1)]
              linarith) (by positivity)
        _ = 6 / (d : ℝ) := by ring
    have hDp := hD_sq_bound L' hL' hL'n le_rfl (by rw [sub_self]; positivity)
    have hDm := hD_sq_bound Lprev hLpM hLpn hv_prev_le hv_gap
    rw [hLp_succ] at hDm
    set Dp := (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) *
      (G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L')
    set Dm := (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) *
      (G1Disc d n L' - G1Disc d n Lprev)
    set wp := racahA n (L'.val + 1) / (2 * (2 * (L'.val : ℝ) + 1))
    set wm := racahA n L'.val / (2 * (2 * (L'.val : ℝ) + 1))
    have hwp_nn : 0 ≤ wp := div_nonneg (racahA_nonneg (by omega)) (by positivity)
    have hwm_nn : 0 ≤ wm := div_nonneg (racahA_nonneg (by omega)) (by positivity)
    have hgam_eq : (((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 4) * racahGamma n (G1Disc d n) L' =
        wp * Dp ^ 2 + wm * Dm ^ 2 := by
      unfold racahGamma
      simp only [hL'n, hL'1, ↓reduceDIte]
      dsimp [wp, wm, Dp, Dm, Lprev]
      rw [mul_pow, mul_pow, hsqN_sq]
      ring
    have hw_sum_eq : wp + wm - 1 / 4 =
        (((n : ℝ) + 1) - ((L'.val : ℝ) ^ 2 + (L'.val : ℝ) + 1)) / (4 * (n : ℝ) * ((n : ℝ) + 1)) := by
      dsimp [wp, wm]; unfold racahA
      have h2L : (2 * (L'.val : ℝ) + 1) ≠ 0 := by positivity
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hn1' : ((n : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    have hw_sum_le : wp + wm ≤ 1 := by
      have : wp + wm - 1 / 4 ≤ 1 / 4 := by
        rw [hw_sum_eq, div_le_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) L'.val]
      linarith
    have hw_err : |wp + wm - 1 / 4| ≤ (1 + v ^ 2) / (d : ℝ) ^ 2 := by
      rw [hw_sum_eq, abs_div, abs_of_pos (show (0 : ℝ) < 4 * (n : ℝ) * ((n : ℝ) + 1) by positivity)]
      have hnum : |((n : ℝ) + 1) - ((L'.val : ℝ) ^ 2 + (L'.val : ℝ) + 1)| ≤
          ((n : ℝ) + 1) + ((L'.val : ℝ) * ((L'.val : ℝ) + 1) + 1) := by
        have htri := abs_sub ((n : ℝ) + 1) ((L'.val : ℝ) ^ 2 + (L'.val : ℝ) + 1)
        rw [abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity),
          abs_of_pos (show (0 : ℝ) < (L'.val : ℝ) ^ 2 + (L'.val : ℝ) + 1 by positivity)] at htri
        linarith
      have hx_eq : ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) / ((n : ℝ) * ((n : ℝ) + 1)) = v ^ 2 / (d : ℝ) ^ 2 := by
        dsimp [v]; rw [vCoord_sq]; unfold racahX; field_simp
      calc |((n : ℝ) + 1) - ((L'.val : ℝ) ^ 2 + (L'.val : ℝ) + 1)| / (4 * (n : ℝ) * ((n : ℝ) + 1))
          ≤ (((n : ℝ) + 1) + ((L'.val : ℝ) * ((L'.val : ℝ) + 1) + 1)) / (4 * (n : ℝ) * ((n : ℝ) + 1)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = (1 / (4 * (n : ℝ)) + 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) +
            (1 / 4) * (((L'.val : ℝ) * ((L'.val : ℝ) + 1)) / ((n : ℝ) * ((n : ℝ) + 1))) := by
            field_simp; ring
        _ ≤ 1 / (d : ℝ) ^ 2 + (1 / 4) * (v ^ 2 / (d : ℝ) ^ 2) := by
            rw [hx_eq]
            have hdn : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : d ≤ n)
            have h1 : 1 / (4 * (n : ℝ)) + 1 / (4 * (n : ℝ) * ((n : ℝ) + 1)) ≤ 1 / (d : ℝ) ^ 2 := by
              have h1a : 1 / (4 * (n : ℝ)) ≤ 3 / (4 * (d : ℝ) ^ 2) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
              have h1b : 1 / (4 * (n : ℝ) * ((n : ℝ) + 1)) ≤ 1 / (4 * (d : ℝ) ^ 2) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have : (d : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
                linarith
              linarith [show 3 / (4 * (d : ℝ) ^ 2) + 1 / (4 * (d : ℝ) ^ 2) = 1 / (d : ℝ) ^ 2 by ring]
            linarith
        _ ≤ (1 + v ^ 2) / (d : ℝ) ^ 2 := by
            rw [add_div]
            have : (1 / 4) * (v ^ 2 / (d : ℝ) ^ 2) ≤ v ^ 2 / (d : ℝ) ^ 2 := by
              have : 0 ≤ v ^ 2 / (d : ℝ) ^ 2 := by positivity
              linarith
            linarith
    rw [hgam_eq]
    have hsplit : wp * Dp ^ 2 + wm * Dm ^ 2 - G1Cont v ^ 2 =
        wp * (Dp ^ 2 - 4 * G1Cont v ^ 2) + wm * (Dm ^ 2 - 4 * G1Cont v ^ 2) +
        (wp + wm - 1 / 4) * (4 * G1Cont v ^ 2) := by ring
    rw [hsplit]
    have ht12 : |wp * (Dp ^ 2 - 4 * G1Cont v ^ 2) + wm * (Dm ^ 2 - 4 * G1Cont v ^ 2)| ≤
        C_sq * (1 + v) / (d : ℝ) := by
      calc _ ≤ |wp * (Dp ^ 2 - 4 * G1Cont v ^ 2)| + |wm * (Dm ^ 2 - 4 * G1Cont v ^ 2)| := abs_add_le _ _
        _ = wp * |Dp ^ 2 - 4 * G1Cont v ^ 2| + wm * |Dm ^ 2 - 4 * G1Cont v ^ 2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hwp_nn, abs_of_nonneg hwm_nn]
        _ ≤ wp * (C_sq * (1 + v) / (d : ℝ)) + wm * (C_sq * (1 + v) / (d : ℝ)) := by gcongr
        _ = (wp + wm) * (C_sq * (1 + v) / (d : ℝ)) := by ring
        _ ≤ 1 * (C_sq * (1 + v) / (d : ℝ)) := mul_le_mul_of_nonneg_right hw_sum_le (by positivity)
        _ = C_sq * (1 + v) / (d : ℝ) := one_mul _
    have ht3 : |(wp + wm - 1 / 4) * (4 * G1Cont v ^ 2)| ≤ 4200000 * (1 + v) / (d : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * G1Cont v ^ 2)]
      have hGsq : 4 * G1Cont v ^ 2 ≤ 4200000 / (1 + v ^ 2) ^ 2 := by
        have h1 : G1Cont v ^ 2 ≤ (1020 / (1 + v ^ 2)) ^ 2 := by
          rw [← sq_abs (G1Cont v)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_G1Cont_le v) 2
        rw [div_pow] at h1
        have h2 : 4 * (1020 ^ 2 / (1 + v ^ 2) ^ 2) ≤ 4200000 / (1 + v ^ 2) ^ 2 := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith
      calc |wp + wm - 1 / 4| * (4 * G1Cont v ^ 2)
          ≤ ((1 + v ^ 2) / (d : ℝ) ^ 2) * (4200000 / (1 + v ^ 2) ^ 2) :=
            mul_le_mul hw_err hGsq (by positivity) (by positivity)
        _ = 4200000 / ((d : ℝ) ^ 2 * (1 + v ^ 2)) := by
            have hpos : 1 + v ^ 2 ≠ 0 := by positivity
            field_simp
        _ ≤ 4200000 / (d : ℝ) := by
            apply div_le_div_of_nonneg_left (by norm_num) hd_pos
            have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
            nlinarith [sq_nonneg v]
        _ ≤ 4200000 * (1 + v) / (d : ℝ) :=
            div_le_div_of_nonneg_right (by nlinarith) hd_pos.le
    exact (abs_add_le _ _).trans (by
      linarith [show C_sq * (1 + v) / (d : ℝ) + 4200000 * (1 + v) / (d : ℝ) =
        (C_sq + 4200000) * (1 + v) / (d : ℝ) by ring])

/-! ### Step 3C: Inner Pointwise Bound (`eq:inner_ptwise`) and Uniform Compact Transfer (`eq:unif_compact`) -/

/-- **Step 3C (`eq:inner_ptwise`):** For `R ≥ 1`, `32 ≤ d`, `d^2 / 2 ≤ n ≤ R d^2`, and `L' < d`,
`|FDisc d n L' / d^2 - HCont (vCoord d n L')| ≤ C_in / d`. -/
theorem step3_inner_ptwise (R : ℝ) (hR : 1 ≤ R) :
    ∃ C_in : ℝ, 0 ≤ C_in ∧
      ∀ (d n : ℕ) (S : SphericalTensorSystem n), 32 ≤ d → d ^ 2 / 2 ≤ n → (n : ℝ) ≤ R * (d : ℝ) ^ 2 →
        ∀ L' : Fin (n + 1), L'.val < d →
          |FDisc d n L' / (d : ℝ) ^ 2 - HCont (vCoord d n L'.val)| ≤ C_in / (d : ℝ) := by
  obtain ⟨C_g0, hCg0_nn, hg0⟩ := step3_G0_conv
  obtain ⟨C_g1, hCg1_nn, hg1⟩ := step3_G1_conv R hR
  refine ⟨C_g0 + 4 * C_g1, by positivity, ?_⟩
  intro d n S hd hn hnR L' hL'd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd32 : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : 1024 ≤ d ^ 2 := by nlinarith
    have h2 : 1 ≤ n := by omega
    exact_mod_cast h2
  have hn_lo : (d : ℝ) ^ 2 / 3 ≤ (n : ℝ) := by
    have : d ^ 2 ≤ 2 * n + 1 := by omega
    have : (d : ℝ) ^ 2 ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast this
    nlinarith
  obtain ⟨hV2, _, _, _, _⟩ := bulkCutoffM_props hd hn
  have hL'M : L'.val ≤ bulkCutoffM d n := by
    have hge : (d : ℝ) - 1 ≤ ((n : ℝ) / (d : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / 5) := by
      have h2n : (d : ℝ) ^ 2 - 1 ≤ 2 * (n : ℝ) := by
        have : d ^ 2 ≤ 2 * n + 1 := by omega
        have : (d : ℝ) ^ 2 ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast this
        linarith
      have h1 : (d : ℝ) - 1 ≤ 2 * ((n : ℝ) / (d : ℝ)) := by
        rw [show 2 * ((n : ℝ) / (d : ℝ)) = 2 * (n : ℝ) / (d : ℝ) by ring, le_div_iff₀ hd_pos]
        nlinarith
      have h2 : 2 * ((n : ℝ) / (d : ℝ)) ≤ ((n : ℝ) / (d : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / 5) := by
        have : 0 ≤ (n : ℝ) / (d : ℝ) := by positivity
        nlinarith
      linarith
    have hdm1 : (d - 1 : ℕ) ≤ bulkCutoffM d n := by
      unfold bulkCutoffM
      rw [Nat.le_floor_iff (by positivity)]
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      exact hge
    omega
  have hv_le3 : vCoord d n L'.val ≤ 3 := by
    have hv2 : vCoord d n L'.val ^ 2 ≤ 9 := by
      rw [vCoord_sq]; unfold racahX
      rw [show (d : ℝ) ^ 2 * ((L'.val : ℝ) * ((L'.val : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1))) =
        (d : ℝ) ^ 2 * ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) / ((n : ℝ) * ((n : ℝ) + 1)) by ring,
        div_le_iff₀ (by positivity)]
      have hLd : (L'.val : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : L'.val + 1 ≤ d)
      have hL1 : (L'.val : ℝ) * ((L'.val : ℝ) + 1) ≤ (d : ℝ) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) L'.val]
      have hnn : (d : ℝ) ^ 4 / 9 ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
      nlinarith [sq_nonneg (d : ℝ)]
    nlinarith [vCoord_nonneg d n L'.val]
  have hF_split : FDisc d n L' / (d : ℝ) ^ 2 - HCont (vCoord d n L'.val) =
      (G0Disc d n L' ^ 2 / (d : ℝ) ^ 2 - G0Cont (vCoord d n L'.val) ^ 2) +
      ((((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 4) * racahGamma n (G1Disc d n) L' -
        G1Cont (vCoord d n L'.val) ^ 2) := by
    unfold FDisc HCont; ring
  rw [hF_split]
  have h0 := hg0 d n S hd hn L' hL'M
  have h1 := hg1 d n S hd hn hnR L' hL'M
  have h1' : C_g1 * (1 + vCoord d n L'.val) / (d : ℝ) ≤ 4 * C_g1 / (d : ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith) hd_pos.le
  exact (abs_add_le _ _).trans (by
    linarith [show C_g0 / (d : ℝ) + 4 * C_g1 / (d : ℝ) = (C_g0 + 4 * C_g1) / (d : ℝ) by ring])

/-- Bulk summand comparison for `step3_unif_compact`: for `0 ≤ L' ≤ M` and `L ≤ LstarDisc d`,
bounds `|racahW n L' * FDisc d n L' * P_L(x_{L'}) - δ * (2 ṽ HCont ṽ J₀(2 u ṽ))|`. -/
lemma step3_bulk_kern_and_grid (C_E : ℝ) (hCE_pos : 0 < C_E)
    (hpart1 : ∀ (n m : ℕ) (x : ℝ), 4 ≤ n → m ≤ n / 2 → 0 < x → x ≤ 1 / 4 →
      |racahP n (m + 1) x - racahP n m x| ≤ 4 * Real.sqrt x ∧
      |racahLegErr n m x| ≤ C_E * ((m : ℝ) / (n : ℝ) + (m : ℝ) ^ 3 / (n : ℝ) ^ 2) ∧
      |racahLegErr n (m + 1) x - racahLegErr n m x| ≤
        3 * C_E * Real.sqrt x * (((m : ℝ) + 1) / (n : ℝ) + ((m : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2))
    {d n : ℕ} (hd : 32 ≤ d) (hn : d ^ 2 / 2 ≤ n)
    (L : Fin (n + 1)) (hL : L.val ≤ LstarDisc d)
    (L' : Fin (n + 1)) (hL' : L'.val ≤ bulkCutoffM d n) :
    |HCont (vCoord d n L'.val) * racahP n L.val (racahX n L'.val) -
      HCont ((L'.val : ℝ) * ((d : ℝ) / ((n : ℝ) + 1))) *
        besselJ0 (2 * ((L.val : ℝ) / (d : ℝ)) * ((L'.val : ℝ) * ((d : ℝ) / ((n : ℝ) + 1))))| ≤
    (2200000 * (78 * C_E + 12) + 30000000) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd32 : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : 1024 ≤ d ^ 2 := by nlinarith
    have h2 : 1 ≤ n := by omega
    exact_mod_cast h2
  have hn_16d : 16 * d ≤ n := by
    have h1 : 32 * d ≤ d ^ 2 := by nlinarith
    omega
  have hn4 : 4 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_lo : (d : ℝ) ^ 2 / 3 ≤ (n : ℝ) := by
    have : d ^ 2 ≤ 2 * n + 1 := by omega
    have : (d : ℝ) ^ 2 ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast this
    nlinarith
  have hL_le2d : L.val ≤ 2 * d := by
    have h1 := LstarDisc_ratio_lt (by omega : 6 ≤ d)
    have h2 : (LstarDisc d : ℝ) < 1.45 * (d : ℝ) := (div_lt_iff₀ hd_pos).mp h1
    have h3 : (L.val : ℝ) ≤ (LstarDisc d : ℝ) := by exact_mod_cast hL
    have h4 : (L.val : ℝ) < (2 * d : ℕ) := by push_cast; linarith
    exact (Nat.cast_lt.mp h4).le
  have hL_le2dr : (L.val : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hL_le2d
  set u := (L.val : ℝ) / (d : ℝ)
  have hu_nn : 0 ≤ u := by positivity
  have hu_le2 : u ≤ 2 := by dsimp [u]; rw [div_le_iff₀ hd_pos]; linarith
  set v := vCoord d n L'.val
  set vt := (L'.val : ℝ) * ((d : ℝ) / ((n : ℝ) + 1))
  have hv_nn : 0 ≤ v := vCoord_nonneg d n L'.val
  have ⟨_, hx_le⟩ := vCoord_le_two_V hd hn hL'
  -- 1. `HCont v * |P_L(x_{L'}) - J₀(2 u v)| ≤ 2200000 * (78 C_E + 12) / d`.
  have hP_diff : |racahP n L.val (racahX n L'.val) - besselJ0 (2 * u * v)| ≤
      (78 * C_E + 12) * (1 + v ^ 2) / (d : ℝ) := by
    have harg : 2 * u * v = 2 * (L.val : ℝ) * Real.sqrt (racahX n L'.val) := by
      dsimp [u, v]; unfold vCoord; field_simp
    rw [harg]
    by_cases hL'0 : L'.val = 0
    · have hx0 : racahX n L'.val = 0 := by unfold racahX; simp [hL'0]
      rw [hx0, racahP_at_zero, Real.sqrt_zero, mul_zero]
      have hJ00 : besselJ0 0 = 1 := by
        unfold besselJ0; simp only [zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul,
          sub_zero, mul_one, one_div_mul_cancel Real.pi_pos.ne']
      rw [hJ00, sub_self, abs_zero]; positivity
    · have hx_pos : 0 < racahX n L'.val := by
        unfold racahX
        have hL'1 : (1 : ℝ) ≤ (L'.val : ℝ) := by exact_mod_cast (by omega : 1 ≤ L'.val)
        have hL'p : (0 : ℝ) < (L'.val : ℝ) := by linarith
        positivity
      have hL_half : L.val ≤ n / 2 := by omega
      have hp1 := (hpart1 n L.val (racahX n L'.val) hn4 hL_half hx_pos hx_le).2.1
      have hp2 := (lem_elem_racah_part2 L.val hx_pos.le hx_le).1
      have herr1 : |racahP n L.val (racahX n L'.val) - legP L.val (1 - 2 * racahX n L'.val)| ≤ 78 * C_E / (d : ℝ) := by
        unfold racahLegErr at hp1
        have h1 : (L.val : ℝ) / (n : ℝ) ≤ 6 / (d : ℝ) := by
          rw [div_le_div_iff₀ hn_pos hd_pos]; nlinarith
        have h2 : (L.val : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ 72 / (d : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hd_pos]
          have hL3 : (L.val : ℝ) ^ 3 ≤ (2 * (d : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hL_le2dr 3
          have hL3d : (L.val : ℝ) ^ 3 * (d : ℝ) ≤ 8 * (d : ℝ) ^ 4 := by nlinarith [pow_nonneg hd_pos.le 3]
          have hn2 : (d : ℝ) ^ 4 / 9 ≤ (n : ℝ) ^ 2 := by nlinarith
          linarith
        calc _ ≤ C_E * ((L.val : ℝ) / (n : ℝ) + (L.val : ℝ) ^ 3 / (n : ℝ) ^ 2) := hp1
          _ ≤ C_E * (6 / (d : ℝ) + 72 / (d : ℝ)) := by gcongr
          _ = 78 * C_E / (d : ℝ) := by ring
      have herr2 : |legP L.val (1 - 2 * racahX n L'.val) - besselJ0 (2 * (L.val : ℝ) * Real.sqrt (racahX n L'.val))| ≤
          12 * v ^ 2 / (d : ℝ) := by
        have hv2 : racahX n L'.val = v ^ 2 / (d : ℝ) ^ 2 := by
          dsimp [v]; rw [vCoord_sq, mul_div_cancel_left₀ _ (by positivity)]
        calc _ ≤ 6 * (L.val : ℝ) * racahX n L'.val := hp2
          _ = 6 * ((L.val : ℝ) / (d : ℝ)) * (v ^ 2 / (d : ℝ)) := by rw [hv2]; field_simp
          _ ≤ 6 * 2 * (v ^ 2 / (d : ℝ)) := by gcongr
          _ = 12 * v ^ 2 / (d : ℝ) := by ring
      have htri := abs_sub_le (racahP n L.val (racahX n L'.val))
        (legP L.val (1 - 2 * racahX n L'.val)) (besselJ0 (2 * (L.val : ℝ) * Real.sqrt (racahX n L'.val)))
      have hbound : 78 * C_E / (d : ℝ) + 12 * v ^ 2 / (d : ℝ) ≤ (78 * C_E + 12) * (1 + v ^ 2) / (d : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg v]) hd_pos.le
      linarith
  have hpartA : |HCont v * (racahP n L.val (racahX n L'.val) - besselJ0 (2 * u * v))| ≤
      2200000 * (78 * C_E + 12) / (d : ℝ) := by
    rw [abs_mul, abs_of_nonneg (HCont_nonneg v)]
    have hH := HCont_decay v
    have hH1 : HCont v ≤ 2200000 / (1 + v ^ 2) := by
      refine hH.trans ?_
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith [sq_nonneg v]
    calc HCont v * |racahP n L.val (racahX n L'.val) - besselJ0 (2 * u * v)|
        ≤ (2200000 / (1 + v ^ 2)) * ((78 * C_E + 12) * (1 + v ^ 2) / (d : ℝ)) :=
          mul_le_mul hH1 hP_diff (abs_nonneg _) (by positivity)
      _ = 2200000 * (78 * C_E + 12) / (d : ℝ) := by
          have hpos : 1 + v ^ 2 ≠ 0 := by positivity
          field_simp
  -- 2. Grid shift `|v - vt| ≤ 3 / d`, giving `|HCont v J₀(2 u v) - HCont vt J₀(2 u vt)| ≤ 30000000 / d`.
  have hv_vt : |v - vt| ≤ 3 / (d : ℝ) := by
    have hsqN_pos : 0 < Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
    have hsqN_ge : (n : ℝ) ≤ Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := by
      rw [Real.le_sqrt hn_pos.le (by positivity)]; nlinarith
    have hsqN_le : Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) ≤ (n : ℝ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have hsqL_ge : (L'.val : ℝ) ≤ Real.sqrt ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]; nlinarith
    have hsqL_le : Real.sqrt ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) ≤ (L'.val : ℝ) + 1 / 2 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have hv_ge : vt ≤ v := by
      dsimp [v, vt]; unfold vCoord racahX; rw [Real.sqrt_div (by positivity)]
      calc (L'.val : ℝ) * ((d : ℝ) / ((n : ℝ) + 1))
          = (d : ℝ) * ((L'.val : ℝ) / ((n : ℝ) + 1)) := by ring
        _ ≤ (d : ℝ) * (Real.sqrt ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1))) := by
            apply mul_le_mul_of_nonneg_left _ hd_pos.le
            exact div_le_div₀ (by positivity) hsqL_ge hsqN_pos hsqN_le
    rw [abs_of_nonneg (by linarith)]
    have hv_le' : v ≤ (d : ℝ) * ((L'.val : ℝ) + 1 / 2) / (n : ℝ) := by
      dsimp [v]; unfold vCoord racahX; rw [Real.sqrt_div (by positivity), ← mul_div_assoc]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsqL_le hd_pos.le) hn_pos hsqN_ge
    have hdiff : (d : ℝ) * ((L'.val : ℝ) + 1 / 2) / (n : ℝ) - vt =
        (d : ℝ) / (2 * (n : ℝ)) + (d : ℝ) * (L'.val : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := by
      dsimp [vt]; field_simp; ring
    have hL'n : (L'.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : L'.val ≤ n)
    have hdn : (d : ℝ) / (n : ℝ) ≤ 3 / (d : ℝ) := by
      rw [div_le_div_iff₀ hn_pos hd_pos]; linarith
    have hterm1 : (d : ℝ) / (2 * (n : ℝ)) ≤ (1 / 2) * (3 / (d : ℝ)) := by
      rw [show (d : ℝ) / (2 * (n : ℝ)) = (1 / 2) * ((d : ℝ) / (n : ℝ)) by ring]; linarith
    have hterm2 : (d : ℝ) * (L'.val : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) ≤ 3 / (d : ℝ) := by
      calc (d : ℝ) * (L'.val : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))
          ≤ (d : ℝ) * (n : ℝ) / ((n : ℝ) * (n : ℝ)) := by
            apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hL'n hd_pos.le) (by positivity)
            nlinarith
        _ = (d : ℝ) / (n : ℝ) := by field_simp
        _ ≤ 3 / (d : ℝ) := hdn
    -- Wait: `(1/2)*3/d + 3/d = 4.5/d`? Check: `L' ≤ n/2` gives `1.5/d + 1.5/d = 3/d`!!
    have hL'_half : (L'.val : ℝ) ≤ (n : ℝ) / 2 := by
      obtain ⟨_, _, hM_half, _, _⟩ := bulkCutoffM_props hd hn
      have : 2 * L'.val ≤ n := by omega
      have : 2 * (L'.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hterm2' : (d : ℝ) * (L'.val : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) ≤ (1 / 2) * (3 / (d : ℝ)) := by
      calc (d : ℝ) * (L'.val : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))
          ≤ (d : ℝ) * ((n : ℝ) / 2) / ((n : ℝ) * (n : ℝ)) := by
            apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hL'_half hd_pos.le) (by positivity)
            nlinarith
        _ = (1 / 2) * ((d : ℝ) / (n : ℝ)) := by field_simp
        _ ≤ (1 / 2) * (3 / (d : ℝ)) := by linarith
    linarith
  have hpartB : |HCont v * besselJ0 (2 * u * v) - HCont vt * besselJ0 (2 * u * vt)| ≤
      30000000 / (d : ℝ) := by
    rw [show HCont v * besselJ0 (2 * u * v) - HCont vt * besselJ0 (2 * u * vt) =
        (HCont v - HCont vt) * besselJ0 (2 * u * v) +
        HCont vt * (besselJ0 (2 * u * v) - besselJ0 (2 * u * vt)) by ring]
    have h1 : |(HCont v - HCont vt) * besselJ0 (2 * u * v)| ≤ 34800 / (d : ℝ) := by
      rw [abs_mul]
      calc |HCont v - HCont vt| * |besselJ0 (2 * u * v)|
          ≤ (11600 * |v - vt|) * 1 := mul_le_mul (HCont_lipschitz v vt) (abs_besselJ0_le_one _) (abs_nonneg _) (by positivity)
        _ ≤ (11600 * (3 / (d : ℝ))) * 1 := by gcongr
        _ = 34800 / (d : ℝ) := by ring
    have h2 : |HCont vt * (besselJ0 (2 * u * v) - besselJ0 (2 * u * vt))| ≤ 26400000 / (d : ℝ) := by
      rw [abs_mul, abs_of_nonneg (HCont_nonneg vt)]
      have hHvt : HCont vt ≤ 2200000 := (HCont_decay vt).trans (div_le_self (by norm_num) (by nlinarith [sq_nonneg vt]))
      have hJ : |besselJ0 (2 * u * v) - besselJ0 (2 * u * vt)| ≤ 12 / (d : ℝ) := by
        calc _ ≤ |2 * u * v - 2 * u * vt| := besselJ0_lipschitz _ _
          _ = (2 * u) * |v - vt| := by
              rw [show 2 * u * v - 2 * u * vt = (2 * u) * (v - vt) by ring, abs_mul, abs_of_nonneg (by positivity)]
          _ ≤ 4 * (3 / (d : ℝ)) := by gcongr; linarith
          _ = 12 / (d : ℝ) := by ring
      calc HCont vt * |besselJ0 (2 * u * v) - besselJ0 (2 * u * vt)|
          ≤ 2200000 * (12 / (d : ℝ)) := mul_le_mul hHvt hJ (abs_nonneg _) (by norm_num)
        _ = 26400000 / (d : ℝ) := by ring
    exact (abs_add_le _ _).trans (by
      have : 34800 / (d : ℝ) + 26400000 / (d : ℝ) ≤ 30000000 / (d : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hd_pos.le
      linarith)
  rw [show HCont v * racahP n L.val (racahX n L'.val) - HCont vt * besselJ0 (2 * u * vt) =
      HCont v * (racahP n L.val (racahX n L'.val) - besselJ0 (2 * u * v)) +
      (HCont v * besselJ0 (2 * u * v) - HCont vt * besselJ0 (2 * u * vt)) by ring]
  exact (abs_add_le _ _).trans (by
    linarith [show 2200000 * (78 * C_E + 12) / (d : ℝ) + 30000000 / (d : ℝ) =
      (2200000 * (78 * C_E + 12) + 30000000) / (d : ℝ) by ring])

set_option maxHeartbeats 600000 in
/-- **Step 3D (`eq:unif_compact`):** For `R ≥ 1`, `32 ≤ d`, `d^2 / 2 ≤ n ≤ R d^2`, and `L ≤ LstarDisc d`,
`|racahHat n (FDisc d n) L - hCont (L / d)| ≤ C_unif / d^{2/5}`. -/
theorem step3_unif_compact {K : ℕ} (hK : 2 ≤ K) {r_max : ℝ} (hr1 : 1 < r_max) :
    ∃ C_unif : ℝ, 0 ≤ C_unif ∧
      ∀ (d n : ℕ) (S : SphericalTensorSystem n), 32 ≤ d →
        (K : ℝ) * (d : ℝ) ^ 2 / 4 ≤ (n : ℝ) → (n : ℝ) ≤ r_max * ((K : ℝ) * (d : ℝ) ^ 2 / 4) →
        ∀ L : Fin (n + 1), L.val ≤ LstarDisc d →
          |racahHat n (FDisc d n) L - hCont ((L.val : ℝ) / (d : ℝ))| ≤
            C_unif / ((d : ℝ) ^ ((2 : ℝ) / 5)) := by
  let R : ℝ := max 1 (r_max * (K : ℝ) / 4)
  have hR : 1 ≤ R := le_max_left _ _
  obtain ⟨C_E, hCE_pos, hpart1⟩ := lem_elem_racah_part1
  obtain ⟨C_tail, hCtail_nn, htail_bnd⟩ := step2_discrete_tail_bound hK hr1
  obtain ⟨C_g0, hCg0_nn, hg0⟩ := step3_G0_conv
  obtain ⟨C_g1, hCg1_nn, hg1⟩ := step3_G1_conv R hR
  let C_kg : ℝ := 2200000 * (78 * C_E + 12) + 30000000
  let C_unif : ℝ := C_tail + (4 * C_g0 + 12 * C_g1) + 4 * C_kg + 13200000 + 150000000 + 8800000
  refine ⟨C_unif, by positivity, ?_⟩
  intro d n S hd hn_loK hn_hiK L hL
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
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd32 : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : 1024 ≤ d ^ 2 := by nlinarith
    have h2 : 1 ≤ n := by omega
    exact_mod_cast h2
  have hn_16d : 16 * d ≤ n := by
    have h1 : 32 * d ≤ d ^ 2 := by nlinarith
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_lo : (d : ℝ) ^ 2 / 3 ≤ (n : ℝ) := by
    have : d ^ 2 ≤ 2 * n + 1 := by omega
    have : (d : ℝ) ^ 2 ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast this
    nlinarith
  obtain ⟨hV2, hVd, hM_half, _, hM_gt⟩ := bulkCutoffM_props hd hn
  set V := (d : ℝ) ^ ((1 : ℝ) / 5)
  have hV_pos : 0 < V := by linarith
  have hV2_eq : V ^ 2 = (d : ℝ) ^ ((2 : ℝ) / 5) := by
    dsimp [V]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
  have hV3_div_d : V ^ 3 / (d : ℝ) ≤ 1 / (d : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [div_le_div_iff₀ hd_pos (Real.rpow_pos_of_pos hd_pos _), one_mul]
    have hV5 : V ^ 5 = (d : ℝ) := by
      dsimp [V]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
    rw [← hV2_eq]
    have : V ^ 3 * V ^ 2 = V ^ 5 := by ring
    linarith
  have hV2_div_d : V ^ 2 / (d : ℝ) ≤ 1 / (d : ℝ) ^ ((2 : ℝ) / 5) := by
    have : V ^ 2 ≤ V ^ 3 := by nlinarith
    exact (div_le_div_of_nonneg_right this hd_pos.le).trans hV3_div_d
  have hV1_div_d : V / (d : ℝ) ≤ 1 / (d : ℝ) ^ ((2 : ℝ) / 5) := by
    have : V ≤ V ^ 2 := by nlinarith
    exact (div_le_div_of_nonneg_right this hd_pos.le).trans hV2_div_d
  set M := bulkCutoffM d n
  set δ := (d : ℝ) / ((n : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 3 / (d : ℝ) := by
    dsimp [δ]; rw [div_le_div_iff₀ (by positivity) hd_pos]; linarith
  have hM1_δ_le : ((M + 1 : ℕ) : ℝ) * δ ≤ 2 * V := by
    have hM_le : (M : ℝ) ≤ ((n : ℝ) / (d : ℝ)) * V := Nat.floor_le (by positivity)
    have h1 : ((M : ℝ) + 1) * δ ≤ ((n : ℝ) / ((n : ℝ) + 1)) * V + δ := by
      dsimp [δ]
      have hmul := mul_le_mul_of_nonneg_right (add_le_add_right hM_le 1) hδ_pos.le
      have hsimp : (((n : ℝ) / (d : ℝ)) * V + 1) * ((d : ℝ) / ((n : ℝ) + 1)) =
          ((n : ℝ) / ((n : ℝ) + 1)) * V + (d : ℝ) / ((n : ℝ) + 1) := by field_simp
      linarith
    have h2 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h3 : δ ≤ 1 := hδ_le.trans (by rw [div_le_one hd_pos]; linarith)
    push_cast; nlinarith
  have hM1_δ_ge : V / 2 ≤ ((M + 1 : ℕ) : ℝ) * δ := by
    have h1 : ((n : ℝ) / (d : ℝ)) * V < ((M : ℝ) + 1) := hM_gt
    have hmul := mul_le_mul_of_nonneg_right h1.le hδ_pos.le
    have hsimp : ((n : ℝ) / (d : ℝ)) * V * δ = ((n : ℝ) / ((n : ℝ) + 1)) * V := by dsimp [δ]; field_simp
    have h2 : (1 / 2 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    push_cast; nlinarith
  set u := (L.val : ℝ) / (d : ℝ)
  have hu_nn : 0 ≤ u := by positivity
  have hu_le2 : u ≤ 2 := by
    have h1 := LstarDisc_ratio_lt (by omega : 6 ≤ d)
    have h2 : (LstarDisc d : ℝ) < 1.45 * (d : ℝ) := (div_lt_iff₀ hd_pos).mp h1
    have h3 : (L.val : ℝ) ≤ (LstarDisc d : ℝ) := by exact_mod_cast hL
    dsimp [u]; rw [div_le_iff₀ hd_pos]; linarith
  have hM_le_n : M ≤ n := by dsimp [M]; omega
  -- Sum of bulk weights `∑_{L' ≤ M} racahW n L' * d^2 = ((M + 1) * δ)^2 ≤ 4 V^2`.
  have hW_bulk_sum : ∑ L' ∈ Finset.univ.filter (fun L' : Fin (n + 1) => L'.val ≤ M),
      racahW n L' * (d : ℝ) ^ 2 ≤ 4 * V ^ 2 := by
    have hbij : ∑ L' ∈ Finset.univ.filter (fun L' : Fin (n + 1) => L'.val ≤ M),
        (2 * (L'.val : ℝ) + 1) = ∑ k ∈ Finset.range (M + 1), (2 * (k : ℝ) + 1) := by
      refine Finset.sum_bij (fun L' _ => L'.val)
        (fun L' hL' => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hL').2; omega))
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, show k ≤ M by have := Finset.mem_range.mp hk; omega⟩, rfl⟩)
        (fun _ _ => rfl)
    have hsum_odd : ∑ k ∈ Finset.range (M + 1), (2 * (k : ℝ) + 1) = ((M + 1 : ℕ) : ℝ) ^ 2 := by
      induction M + 1 with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have heq : ∑ L' ∈ Finset.univ.filter (fun L' : Fin (n + 1) => L'.val ≤ M),
        racahW n L' * (d : ℝ) ^ 2 = (((M + 1 : ℕ) : ℝ) * δ) ^ 2 := by
      unfold racahW
      have h1 : ∀ L' : Fin (n + 1), (2 * (L'.val : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 * (d : ℝ) ^ 2 =
          (2 * (L'.val : ℝ) + 1) * δ ^ 2 := fun L' => by dsimp [δ]; field_simp
      simp_rw [h1, ← Finset.sum_mul, hbij, hsum_odd]; ring
    rw [heq]
    calc (((M + 1 : ℕ) : ℝ) * δ) ^ 2 ≤ (2 * V) ^ 2 := pow_le_pow_left₀ (by positivity) hM1_δ_le 2
      _ = 4 * V ^ 2 := by ring
  -- Split `racahHat n (FDisc d n) L` into bulk (`L' ≤ M`) + tail (`M < L'`).
  let Bset := Finset.univ.filter (fun L' : Fin (n + 1) => L'.val ≤ M)
  let Tset := Finset.univ.filter (fun L' : Fin (n + 1) => M < L'.val)
  have hhat_split : racahHat n (FDisc d n) L =
      (∑ L' ∈ Bset, racahW n L' * FDisc d n L' * racahP n L.val (racahX n L'.val)) +
      (∑ L' ∈ Tset, racahW n L' * FDisc d n L' * racahP n L.val (racahX n L'.val)) := by
    unfold racahHat racahInner
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun L' : Fin (n + 1) => L'.val ≤ M)]
    congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x; simp [Tset]
  -- Piece 1: Tail `≤ C_tail / d^{2/5}`.
  have hP1 : |∑ L' ∈ Tset, racahW n L' * FDisc d n L' * racahP n L.val (racahX n L'.val)| ≤
      C_tail / (d : ℝ) ^ ((2 : ℝ) / 5) := by
    have htail := htail_bnd d n S hd hn_loK hn_hiK L
    have hF_nn := (step1_discrete_cdc_zero_tail (by omega : 1 ≤ d) S).1
    calc |∑ L' ∈ Tset, racahW n L' * FDisc d n L' * racahP n L.val (racahX n L'.val)|
        ≤ ∑ L' ∈ Tset, |racahW n L' * FDisc d n L' * racahP n L.val (racahX n L'.val)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ L' ∈ Tset, racahW n L' * FDisc d n L' * |racahP n L.val (racahX n L'.val)| := by
          refine Finset.sum_congr rfl fun L' _ => ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg (by unfold racahW; positivity) (hF_nn L'))]
      _ ≤ C_tail / (d : ℝ) ^ ((2 : ℝ) / 5) := htail
  -- Piece 2: Replace `FDisc d n L'` by `d^2 * HCont (vCoord d n L')` on `Bset`.
  have hP2 : |(∑ L' ∈ Bset, racahW n L' * FDisc d n L' * racahP n L.val (racahX n L'.val)) -
      (∑ L' ∈ Bset, racahW n L' * (d : ℝ) ^ 2 * HCont (vCoord d n L'.val) * racahP n L.val (racahX n L'.val))| ≤
      (4 * C_g0 + 12 * C_g1) / (d : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ L' ∈ Bset,
        |racahW n L' * FDisc d n L' * racahP n L.val (racahX n L'.val) -
          racahW n L' * (d : ℝ) ^ 2 * HCont (vCoord d n L'.val) * racahP n L.val (racahX n L'.val)| ≤
        (racahW n L' * (d : ℝ) ^ 2) * ((C_g0 + 3 * C_g1 * V) / (d : ℝ)) := by
      intro L' hL'
      have hL'M : L'.val ≤ M := (Finset.mem_filter.mp hL').2
      have hW_nn : 0 ≤ racahW n L' * (d : ℝ) ^ 2 := by unfold racahW; positivity
      have heq : racahW n L' * FDisc d n L' * racahP n L.val (racahX n L'.val) -
          racahW n L' * (d : ℝ) ^ 2 * HCont (vCoord d n L'.val) * racahP n L.val (racahX n L'.val) =
          (racahW n L' * (d : ℝ) ^ 2) * (FDisc d n L' / (d : ℝ) ^ 2 - HCont (vCoord d n L'.val)) *
          racahP n L.val (racahX n L'.val) := by field_simp
      rw [heq, abs_mul, abs_mul, abs_of_nonneg hW_nn]
      have hF_err : |FDisc d n L' / (d : ℝ) ^ 2 - HCont (vCoord d n L'.val)| ≤ (C_g0 + 3 * C_g1 * V) / (d : ℝ) := by
        have hF_sp : FDisc d n L' / (d : ℝ) ^ 2 - HCont (vCoord d n L'.val) =
            (G0Disc d n L' ^ 2 / (d : ℝ) ^ 2 - G0Cont (vCoord d n L'.val) ^ 2) +
            ((((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 4) * racahGamma n (G1Disc d n) L' -
              G1Cont (vCoord d n L'.val) ^ 2) := by unfold FDisc HCont; ring
        rw [hF_sp]
        have h0 := hg0 d n S hd hn L' hL'M
        have h1 := hg1 d n S hd hn hnR L' hL'M
        have hv2V := (vCoord_le_two_V hd hn hL'M).1
        have h1v : 1 + vCoord d n L'.val ≤ 3 * V := by linarith
        have h1' : C_g1 * (1 + vCoord d n L'.val) / (d : ℝ) ≤ 3 * C_g1 * V / (d : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith) hd_pos.le
        exact (abs_add_le _ _).trans (by linarith [show C_g0 / (d : ℝ) + 3 * C_g1 * V / (d : ℝ) =
          (C_g0 + 3 * C_g1 * V) / (d : ℝ) by ring])
      calc (racahW n L' * (d : ℝ) ^ 2) * |FDisc d n L' / (d : ℝ) ^ 2 - HCont (vCoord d n L'.val)| *
            |racahP n L.val (racahX n L'.val)|
          ≤ (racahW n L' * (d : ℝ) ^ 2) * ((C_g0 + 3 * C_g1 * V) / (d : ℝ)) * 1 := by
            gcongr; exact abs_racahP_le_one S L L'
        _ = (racahW n L' * (d : ℝ) ^ 2) * ((C_g0 + 3 * C_g1 * V) / (d : ℝ)) := mul_one _
    calc _ ≤ ∑ L' ∈ Bset, (racahW n L' * (d : ℝ) ^ 2) * ((C_g0 + 3 * C_g1 * V) / (d : ℝ)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      _ = (∑ L' ∈ Bset, racahW n L' * (d : ℝ) ^ 2) * ((C_g0 + 3 * C_g1 * V) / (d : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (4 * V ^ 2) * ((C_g0 + 3 * C_g1 * V) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hW_bulk_sum (by positivity)
      _ = 4 * C_g0 * (V ^ 2 / (d : ℝ)) + 12 * C_g1 * (V ^ 3 / (d : ℝ)) := by ring
      _ ≤ 4 * C_g0 * (1 / (d : ℝ) ^ ((2 : ℝ) / 5)) + 12 * C_g1 * (1 / (d : ℝ) ^ ((2 : ℝ) / 5)) := by gcongr
      _ = (4 * C_g0 + 12 * C_g1) / (d : ℝ) ^ ((2 : ℝ) / 5) := by ring
  -- Piece 3: Replace `HCont v * P_L(x_{L'})` by `HCont (L' δ) * J₀(2 u L' δ)` on `Bset`.
  have hP3 : |(∑ L' ∈ Bset, racahW n L' * (d : ℝ) ^ 2 * HCont (vCoord d n L'.val) * racahP n L.val (racahX n L'.val)) -
      (∑ L' ∈ Bset, racahW n L' * (d : ℝ) ^ 2 * (HCont ((L'.val : ℝ) * δ) * besselJ0 (2 * u * ((L'.val : ℝ) * δ))))| ≤
      4 * C_kg / (d : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ L' ∈ Bset, |racahW n L' * (d : ℝ) ^ 2 * HCont (vCoord d n L'.val) * racahP n L.val (racahX n L'.val) -
          racahW n L' * (d : ℝ) ^ 2 * (HCont ((L'.val : ℝ) * δ) * besselJ0 (2 * u * ((L'.val : ℝ) * δ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ L' ∈ Bset, (racahW n L' * (d : ℝ) ^ 2) * (C_kg / (d : ℝ)) := by
          refine Finset.sum_le_sum fun L' hL' => ?_
          have hL'M : L'.val ≤ M := (Finset.mem_filter.mp hL').2
          have hW_nn : 0 ≤ racahW n L' * (d : ℝ) ^ 2 := by unfold racahW; positivity
          rw [show racahW n L' * (d : ℝ) ^ 2 * HCont (vCoord d n L'.val) * racahP n L.val (racahX n L'.val) -
              racahW n L' * (d : ℝ) ^ 2 * (HCont ((L'.val : ℝ) * δ) * besselJ0 (2 * u * ((L'.val : ℝ) * δ))) =
              (racahW n L' * (d : ℝ) ^ 2) * (HCont (vCoord d n L'.val) * racahP n L.val (racahX n L'.val) -
              HCont ((L'.val : ℝ) * δ) * besselJ0 (2 * u * ((L'.val : ℝ) * δ))) by ring,
            abs_mul, abs_of_nonneg hW_nn]
          exact mul_le_mul_of_nonneg_left (step3_bulk_kern_and_grid C_E hCE_pos hpart1 hd hn L hL L' hL'M) hW_nn
      _ = (∑ L' ∈ Bset, racahW n L' * (d : ℝ) ^ 2) * (C_kg / (d : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (4 * V ^ 2) * (C_kg / (d : ℝ)) := mul_le_mul_of_nonneg_right hW_bulk_sum (by positivity)
      _ = 4 * C_kg * (V ^ 2 / (d : ℝ)) := by ring
      _ ≤ 4 * C_kg * (1 / (d : ℝ) ^ ((2 : ℝ) / 5)) := by gcongr
      _ = 4 * C_kg / (d : ℝ) ^ ((2 : ℝ) / 5) := by ring
  -- Piece 4: Split `racahW n L' * d^2 = δ * (2 (L' δ)) + δ^2` into Riemann sum `δ ∑ g(k δ)` + `δ^2` error.
  let g : ℝ → ℝ := fun t => 2 * t * HCont t * besselJ0 (2 * u * t)
  have hP4 : |(∑ L' ∈ Bset, racahW n L' * (d : ℝ) ^ 2 * (HCont ((L'.val : ℝ) * δ) * besselJ0 (2 * u * ((L'.val : ℝ) * δ)))) -
      δ * ∑ k ∈ Finset.range (M + 1), g ((k : ℝ) * δ)| ≤ 13200000 / (d : ℝ) ^ ((2 : ℝ) / 5) := by
    have hbij : ∑ L' ∈ Bset, racahW n L' * (d : ℝ) ^ 2 * (HCont ((L'.val : ℝ) * δ) * besselJ0 (2 * u * ((L'.val : ℝ) * δ))) =
        ∑ k ∈ Finset.range (M + 1), (δ * g ((k : ℝ) * δ) + δ ^ 2 * (HCont ((k : ℝ) * δ) * besselJ0 (2 * u * ((k : ℝ) * δ)))) := by
      refine Finset.sum_bij (fun L' _ => L'.val)
        (fun L' hL' => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hL').2; omega))
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, show k ≤ M by have := Finset.mem_range.mp hk; omega⟩, rfl⟩)
        (fun L' _ => by unfold racahW; dsimp [δ, g]; field_simp)
    rw [hbij, Finset.sum_add_distrib, ← Finset.mul_sum, add_sub_cancel_left]
    calc |∑ k ∈ Finset.range (M + 1), δ ^ 2 * (HCont ((k : ℝ) * δ) * besselJ0 (2 * u * ((k : ℝ) * δ)))|
        ≤ ∑ k ∈ Finset.range (M + 1), |δ ^ 2 * (HCont ((k : ℝ) * δ) * besselJ0 (2 * u * ((k : ℝ) * δ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (M + 1), (δ ^ 2 * 2200000) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg δ), abs_mul, abs_of_nonneg (HCont_nonneg _)]
          have hH : HCont ((k : ℝ) * δ) ≤ 2200000 :=
            (HCont_decay _).trans (div_le_self (by norm_num) (by nlinarith [sq_nonneg ((k : ℝ) * δ)]))
          calc δ ^ 2 * (HCont ((k : ℝ) * δ) * |besselJ0 (2 * u * ((k : ℝ) * δ))|)
              ≤ δ ^ 2 * (2200000 * 1) := by gcongr; exact abs_besselJ0_le_one _
            _ = δ ^ 2 * 2200000 := by ring
      _ = ((M + 1 : ℕ) : ℝ) * δ * δ * 2200000 := by simp; ring
      _ ≤ (2 * V) * (3 / (d : ℝ)) * 2200000 := by gcongr
      _ = 13200000 * (V / (d : ℝ)) := by ring
      _ ≤ 13200000 * (1 / (d : ℝ) ^ ((2 : ℝ) / 5)) := by gcongr
      _ = 13200000 / (d : ℝ) ^ ((2 : ℝ) / 5) := by ring
  -- Piece 5: Left Riemann sum vs `∫_0^{(M+1) δ} g(t) dt` + continuous tail `hCont_tail_bound`.
  have hP5 : |δ * ∑ k ∈ Finset.range (M + 1), g ((k : ℝ) * δ) - hCont u| ≤
      (150000000 + 8800000) / (d : ℝ) ^ ((2 : ℝ) / 5) := by
    have hlip : ∀ x ∈ Set.Icc (0 : ℝ) (((M + 1 : ℕ) : ℝ) * δ),
        ∀ y ∈ Set.Icc (0 : ℝ) (((M + 1 : ℕ) : ℝ) * δ),
        |g x - g y| ≤ (25000000 * V) * |x - y| := by
      intro x hx y hy
      have hy2V : y ≤ 2 * V := hy.2.trans hM1_δ_le
      dsimp [g]
      rw [show 2 * x * HCont x * besselJ0 (2 * u * x) - 2 * y * HCont y * besselJ0 (2 * u * y) =
          2 * (x - y) * HCont x * besselJ0 (2 * u * x) +
          2 * y * (HCont x - HCont y) * besselJ0 (2 * u * x) +
          2 * y * HCont y * (besselJ0 (2 * u * x) - besselJ0 (2 * u * y)) by ring]
      have hHx : HCont x ≤ 2200000 := (HCont_decay x).trans (div_le_self (by norm_num) (by nlinarith [sq_nonneg x]))
      have hHy : HCont y ≤ 2200000 := (HCont_decay y).trans (div_le_self (by norm_num) (by nlinarith [sq_nonneg y]))
      have ht1 : |2 * (x - y) * HCont x * besselJ0 (2 * u * x)| ≤ 4400000 * |x - y| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (HCont_nonneg x)]
        calc 2 * |x - y| * HCont x * |besselJ0 (2 * u * x)|
            ≤ 2 * |x - y| * 2200000 * 1 := by gcongr; exact abs_besselJ0_le_one _
          _ = 4400000 * |x - y| := by ring
      have ht2 : |2 * y * (HCont x - HCont y) * besselJ0 (2 * u * x)| ≤ 46400 * V * |x - y| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hy.1]
        calc 2 * y * |HCont x - HCont y| * |besselJ0 (2 * u * x)|
            ≤ 2 * (2 * V) * (11600 * |x - y|) * 1 := by
              gcongr; exact HCont_lipschitz x y; exact abs_besselJ0_le_one _
          _ = 46400 * V * |x - y| := by ring
      have ht3' : |2 * y * HCont y * (besselJ0 (2 * u * x) - besselJ0 (2 * u * y))| ≤ 17600000 * |x - y| := by
        have hyH : y * HCont y ≤ 2200000 := by
          have hy1 : y ≤ (1 + y ^ 2) ^ 2 := by nlinarith [sq_nonneg (y - 1), sq_nonneg y]
          calc y * HCont y ≤ y * (2200000 / (1 + y ^ 2) ^ 2) := mul_le_mul_of_nonneg_left (HCont_decay y) hy.1
            _ = 2200000 * (y / (1 + y ^ 2) ^ 2) := by ring
            _ ≤ 2200000 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hy1) (by norm_num)
            _ = 2200000 := mul_one _
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hy.1,
          abs_of_nonneg (HCont_nonneg y)]
        have hj : |besselJ0 (2 * u * x) - besselJ0 (2 * u * y)| ≤ 4 * |x - y| := by
          calc _ ≤ |2 * u * x - 2 * u * y| := besselJ0_lipschitz _ _
            _ = (2 * u) * |x - y| := by
                rw [show 2 * u * x - 2 * u * y = (2 * u) * (x - y) by ring, abs_mul, abs_of_nonneg (by positivity)]
            _ ≤ 4 * |x - y| := by gcongr; linarith
        calc 2 * y * HCont y * |besselJ0 (2 * u * x) - besselJ0 (2 * u * y)|
            = 2 * (y * HCont y) * |besselJ0 (2 * u * x) - besselJ0 (2 * u * y)| := by ring
          _ ≤ 2 * 2200000 * (4 * |x - y|) := by gcongr
          _ = 17600000 * |x - y| := by ring
      have hsum : 4400000 * |x - y| + 46400 * V * |x - y| + 17600000 * |x - y| ≤ (25000000 * V) * |x - y| := by
        nlinarith [abs_nonneg (x - y)]
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
    have hg_cont : Continuous g :=
      ((continuous_const.mul continuous_id).mul continuous_HCont).mul
        (continuous_besselJ0.comp (continuous_const.mul continuous_id))
    have hrem := riemann_sum_error_left (g := g) (L := 25000000 * V) (h := δ)
      hδ_pos (by positivity) (M + 1) hg_cont.continuousOn hlip
    have hrem_bd : |δ * ∑ k ∈ Finset.range (M + 1), g ((k : ℝ) * δ) -
        ∫ t in (0 : ℝ)..(((M + 1 : ℕ) : ℝ) * δ), g t| ≤ 150000000 / (d : ℝ) ^ ((2 : ℝ) / 5) := by
      calc _ ≤ 25000000 * V * (((M + 1 : ℕ) : ℝ) * δ) * δ := hrem
        _ ≤ 25000000 * V * (2 * V) * (3 / (d : ℝ)) := by gcongr
        _ = 150000000 * (V ^ 2 / (d : ℝ)) := by ring
        _ ≤ 150000000 * (1 / (d : ℝ) ^ ((2 : ℝ) / 5)) := by gcongr
        _ = 150000000 / (d : ℝ) ^ ((2 : ℝ) / 5) := by ring
    have hctail := hCont_tail_bound u (((M + 1 : ℕ) : ℝ) * δ) (by positivity)
    have hctail_bd : |(∫ t in (0 : ℝ)..(((M + 1 : ℕ) : ℝ) * δ), g t) - hCont u| ≤
        8800000 / (d : ℝ) ^ ((2 : ℝ) / 5) := by
      rw [abs_sub_comm]
      calc |hCont u - ∫ t in (0 : ℝ)..(((M + 1 : ℕ) : ℝ) * δ), g t|
          ≤ 2200000 / (1 + (((M + 1 : ℕ) : ℝ) * δ) ^ 2) := hctail
        _ ≤ 2200000 / (V ^ 2 / 4) := by
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            have hsq : (V / 2) ^ 2 ≤ (((M + 1 : ℕ) : ℝ) * δ) ^ 2 := pow_le_pow_left₀ (by positivity) hM1_δ_ge 2
            nlinarith
        _ = 8800000 / (d : ℝ) ^ ((2 : ℝ) / 5) := by rw [← hV2_eq]; ring
    have htri := abs_sub_le (δ * ∑ k ∈ Finset.range (M + 1), g ((k : ℝ) * δ))
      (∫ t in (0 : ℝ)..(((M + 1 : ℕ) : ℝ) * δ), g t) (hCont u)
    linarith [show 150000000 / (d : ℝ) ^ ((2 : ℝ) / 5) + 8800000 / (d : ℝ) ^ ((2 : ℝ) / 5) =
      (150000000 + 8800000) / (d : ℝ) ^ ((2 : ℝ) / 5) by ring]
  -- Combine all 5 pieces by the triangle inequality!
  rw [hhat_split]
  set S1 := ∑ L' ∈ Bset, racahW n L' * FDisc d n L' * racahP n L.val (racahX n L'.val)
  set S2 := ∑ L' ∈ Bset, racahW n L' * (d : ℝ) ^ 2 * HCont (vCoord d n L'.val) * racahP n L.val (racahX n L'.val)
  set S3 := ∑ L' ∈ Bset, racahW n L' * (d : ℝ) ^ 2 * (HCont ((L'.val : ℝ) * δ) * besselJ0 (2 * u * ((L'.val : ℝ) * δ)))
  set S4 := δ * ∑ k ∈ Finset.range (M + 1), g ((k : ℝ) * δ)
  set ST := ∑ L' ∈ Tset, racahW n L' * FDisc d n L' * racahP n L.val (racahX n L'.val)
  have hdecomp : S1 + ST - hCont u = ST + (S1 - S2) + (S2 - S3) + (S3 - S4) + (S4 - hCont u) := by ring
  rw [hdecomp]
  have htri : |ST + (S1 - S2) + (S2 - S3) + (S3 - S4) + (S4 - hCont u)| ≤
      |ST| + |S1 - S2| + |S2 - S3| + |S3 - S4| + |S4 - hCont u| := by
    have t1 := abs_add_le (ST + (S1 - S2) + (S2 - S3) + (S3 - S4)) (S4 - hCont u)
    have t2 := abs_add_le (ST + (S1 - S2) + (S2 - S3)) (S3 - S4)
    have t3 := abs_add_le (ST + (S1 - S2)) (S2 - S3)
    have t4 := abs_add_le ST (S1 - S2)
    linarith
  have hsum : C_tail / (d : ℝ) ^ ((2 : ℝ) / 5) +
      (4 * C_g0 + 12 * C_g1) / (d : ℝ) ^ ((2 : ℝ) / 5) +
      4 * C_kg / (d : ℝ) ^ ((2 : ℝ) / 5) +
      13200000 / (d : ℝ) ^ ((2 : ℝ) / 5) +
      (150000000 + 8800000) / (d : ℝ) ^ ((2 : ℝ) / 5) =
      C_unif / (d : ℝ) ^ ((2 : ℝ) / 5) := by dsimp [C_unif]; ring
  linarith

end InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
