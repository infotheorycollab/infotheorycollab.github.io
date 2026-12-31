module
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.Step23Transfer

/-!
# Steps 2B & 3 of Theorem 2: Discrete Tail Bound and Compact-Window Bulk Convergence

Completes the formal proof of Steps 2 and 3 of Theorem 2 (`thm:asymptotic`) of
*Permutation-Invariant Quantum Codes: Length Bounds and Transversal Phase Gates*:
- **Step 2B:** Uniform decay bounds for `G0Disc`, `G1Disc`, `racahGamma n (G1Disc d n)` in
  both the mid-tail (`M < L' ≤ n/2`) and far-tail (`L' > n/2`) regimes, yielding the
  `O(d^{-2/5})` discrete tail bound (`step2_discrete_tail_bound`, `eq:tail_bnd`).
- **Step 3:** Bulk convergence on `0 ≤ L' ≤ M` for `G0Disc^2 / d^2 → G0Cont^2` (`eq:G0_conv`),
  `(n(n+1)/d^4) Γ(G1Disc, G1Disc) → G1Cont^2` (`eq:G1_conv`), inner pointwise convergence
  (`step3_inner_ptwise`, `eq:inner_ptwise`), and uniform compact-window convergence
  (`step3_unif_compact`, `eq:unif_compact`), completely discharging `CompactWindowTransfer`
  for `(HCont, hCont)`.
-/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
open Finset MeasureTheory

/-- Rescaled spectral coordinate `v_{L'} = d √(x_{L'})`. -/
def vCoord (d n L' : ℕ) : ℝ :=
  (d : ℝ) * Real.sqrt (racahX n L')

lemma vCoord_nonneg (d n L' : ℕ) : 0 ≤ vCoord d n L' := by
  unfold vCoord; positivity

lemma vCoord_sq (d n L' : ℕ) : vCoord d n L' ^ 2 = (d : ℝ) ^ 2 * racahX n L' := by
  unfold vCoord
  rw [mul_pow, Real.sq_sqrt (by unfold racahX; positivity)]

lemma vCoord_pos {d n L' : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hL' : 1 ≤ L') :
    0 < vCoord d n L' := by
  unfold vCoord racahX
  have : 0 < ((L' : ℝ) * ((L' : ℝ) + 1)) / ((n : ℝ) * ((n : ℝ) + 1)) := by positivity
  exact mul_pos (by positivity) (Real.sqrt_pos.mpr this)

/-! ### Step 2B: Decay Bounds for `G0Disc`, `G1Disc`, and `racahGamma (G1Disc)` -/

lemma abs_alphaDisc_le (d n : ℕ) (a : Fin (n + 1)) : |alphaDisc d n a| ≤ 25 := by
  unfold alphaDisc a2Param a3Param
  set s := max 0 (1 - ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1)))
  have hs0 : 0 ≤ s := le_max_left _ _
  have hs1 : s ≤ 1 := max_le (by norm_num) (by
    have : 0 ≤ ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1)) := by positivity
    linarith)
  rw [abs_of_nonneg (by nlinarith [sq_nonneg s])]
  nlinarith [sq_nonneg s]

lemma abs_betaDisc_le (d n : ℕ) (a : Fin (n + 1)) : |betaDisc d n a| ≤ 10 := by
  unfold betaDisc b2Param
  set s := max 0 (1 - ((a.val : ℝ) * ((a.val : ℝ) + 1)) / ((d : ℝ) * ((d : ℝ) + 1)))
  have hs0 : 0 ≤ s := le_max_left _ _
  have hs1 : s ≤ 1 := max_le (by norm_num) (by
    have : 0 ≤ ((a.val : ℝ) * ((a.val : ℝ) + 1)) / ((d : ℝ) * ((d : ℝ) + 1)) := by positivity
    linarith)
  rw [abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg s]

lemma alphaDisc_eq_zero_of_ge {d n : ℕ} (hd : 1 ≤ d) (a : Fin (n + 1)) (ha : d ≤ a.val) :
    alphaDisc d n a = 0 := by
  have hRsq : (0 : ℝ) < rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1) := by unfold rho0; positivity
  have hnat : d * (d + 1) ≤ a.val * (a.val + 1) := Nat.mul_le_mul ha (by omega)
  have hreal : (d : ℝ) * ((d : ℝ) + 1) ≤ (a.val : ℝ) * ((a.val : ℝ) + 1) := by exact_mod_cast hnat
  have hrho1 : rho0 ^ 2 ≤ 1 := by unfold rho0; norm_num
  have hdiv : 1 ≤ ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1)) := by
    rw [one_le_div hRsq]
    have : rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1) ≤ (d : ℝ) * ((d : ℝ) + 1) := by
      nlinarith [show (0 : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 1) by positivity]
    linarith
  simp [alphaDisc, max_eq_left (by linarith : 1 - ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1)) ≤ 0)]

lemma betaDisc_eq_zero_of_ge {d n : ℕ} (hd : 1 ≤ d) (a : Fin (n + 1)) (ha : d ≤ a.val) :
    betaDisc d n a = 0 := by
  have hRsq : (0 : ℝ) < (d : ℝ) * ((d : ℝ) + 1) := by positivity
  have hnat : d * (d + 1) ≤ a.val * (a.val + 1) := Nat.mul_le_mul ha (by omega)
  have hreal : (d : ℝ) * ((d : ℝ) + 1) ≤ (a.val : ℝ) * ((a.val : ℝ) + 1) := by exact_mod_cast hnat
  have hdiv : 1 ≤ ((a.val : ℝ) * ((a.val : ℝ) + 1)) / ((d : ℝ) * ((d : ℝ) + 1)) := by
    rw [one_le_div hRsq]; exact hreal
  simp [betaDisc, max_eq_left (by linarith : 1 - ((a.val : ℝ) * ((a.val : ℝ) + 1)) / ((d : ℝ) * ((d : ℝ) + 1)) ≤ 0)]

/-- Helper: `∑_{a : Fin (n+1), a ≤ d} (2 a + 1) ≤ 3 d^2` for `d ≥ 32`. -/
lemma sum_two_a_add_one_le {d n : ℕ} (hd : 32 ≤ d) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => a.val ≤ d), (2 * (a.val : ℝ) + 1) ≤
      3 * (d : ℝ) ^ 2 := by
  have hcard : (Finset.univ.filter fun a : Fin (n + 1) => a.val ≤ d).card ≤ d + 1 := by
    have hinj : Set.InjOn (fun a : Fin (n + 1) => a.val)
        (Finset.univ.filter fun a : Fin (n + 1) => a.val ≤ d : Set (Fin (n + 1))) :=
      fun _ _ _ _ h => Fin.ext h
    have hsub : (Finset.univ.filter fun a : Fin (n + 1) => a.val ≤ d).image (fun a : Fin (n + 1) => a.val) ⊆
        Finset.range (d + 1) := by
      intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp ha).2; omega)
    calc (Finset.univ.filter fun a : Fin (n + 1) => a.val ≤ d).card
        = ((Finset.univ.filter fun a : Fin (n + 1) => a.val ≤ d).image (fun a : Fin (n + 1) => a.val)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (d + 1)).card := Finset.card_le_card hsub
      _ = d + 1 := Finset.card_range (d + 1)
  have hd32 : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  calc ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => a.val ≤ d), (2 * (a.val : ℝ) + 1)
      ≤ ∑ _a ∈ Finset.univ.filter (fun a : Fin (n + 1) => a.val ≤ d), (2 * (d : ℝ) + 1) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have : (a.val : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_filter.mp ha).2
        linarith
    _ = ((Finset.univ.filter fun a : Fin (n + 1) => a.val ≤ d).card : ℝ) * (2 * (d : ℝ) + 1) := by simp; ring
    _ ≤ ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) := by
        gcongr; exact_mod_cast hcard
    _ ≤ 3 * (d : ℝ) ^ 2 := by nlinarith

/-- Uniform bounds on `G0Disc d n L'`:
1. `|G0Disc d n L'| ≤ 75 * d`;
2. `x_{L'} * |G0Disc d n L'| ≤ 60000 / d`, i.e., `|G0Disc d n L'| ≤ 60000 * d / v_{L'}^2`;
3. `|G0Disc d n L' / d| ≤ 60100 / (1 + v_{L'}^2)`. -/
lemma step2_G0Disc_bounds {d n : ℕ} (hd : 32 ≤ d) (hn : d + 2 ≤ n)
    (S : SphericalTensorSystem n) (L' : Fin (n + 1)) :
    |G0Disc d n L'| ≤ 75 * (d : ℝ) ∧
    racahX n L'.val * |G0Disc d n L'| ≤ 60000 / (d : ℝ) ∧
    |G0Disc d n L' / (d : ℝ)| ≤ 60100 / (1 + vCoord d n L' ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hconst : |G0Disc d n L'| ≤ 75 * (d : ℝ) := by
    unfold G0Disc
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (d : ℝ))]
    have hsum : |∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * alphaDisc d n a * racahP n a.val (racahX n L'.val)| ≤
        75 * (d : ℝ) ^ 2 := by
      calc |∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * alphaDisc d n a * racahP n a.val (racahX n L'.val)|
          ≤ ∑ a : Fin (n + 1), |(2 * (a.val : ℝ) + 1) * alphaDisc d n a * racahP n a.val (racahX n L'.val)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => a.val ≤ d), (2 * (a.val : ℝ) + 1) * 25 := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun a _ => ?_
            by_cases had : a.val ≤ d
            · rw [ite_eq_left had, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * (a.val : ℝ) + 1)]
              calc (2 * (a.val : ℝ) + 1) * |alphaDisc d n a| * |racahP n a.val (racahX n L'.val)|
                  ≤ (2 * (a.val : ℝ) + 1) * 25 * 1 := by
                    gcongr
                    · exact abs_alphaDisc_le d n a
                    · exact abs_racahP_le_one S a L'
                _ = (2 * (a.val : ℝ) + 1) * 25 := mul_one _
            · rw [ite_eq_right had, alphaDisc_eq_zero_of_ge (by omega) a (by omega)]
              simp
        _ = (∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => a.val ≤ d), (2 * (a.val : ℝ) + 1)) * 25 :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (3 * (d : ℝ) ^ 2) * 25 := mul_le_mul_of_nonneg_right (sum_two_a_add_one_le hd) (by norm_num)
        _ = 75 * (d : ℝ) ^ 2 := by ring
    calc (1 / (d : ℝ)) * |∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * alphaDisc d n a * racahP n a.val (racahX n L'.val)|
        ≤ (1 / (d : ℝ)) * (75 * (d : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 75 * (d : ℝ) := by field_simp
  have hdecay : racahX n L'.val * |G0Disc d n L'| ≤ 60000 / (d : ℝ) := by
    have hx_nn : 0 ≤ racahX n L'.val := by unfold racahX; positivity
    rw [← abs_of_nonneg hx_nn, ← abs_mul]
    have hid : racahX n L'.val * G0Disc d n L' =
        (1 / (d : ℝ)) * ∑ a : Fin (n + 1),
          (2 * (a.val : ℝ) + 1) * racahD n (alphaDisc d n) a * racahP n a.val (racahX n L'.val) := by
      unfold G0Disc
      rw [← mul_assoc, mul_comm (racahX n L'.val) (1 / (d : ℝ)), mul_assoc, racah_D_sum_identity S]
    rw [hid, abs_mul, abs_of_pos (by positivity : 0 < 1 / (d : ℝ))]
    have hsum : |∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * racahD n (alphaDisc d n) a * racahP n a.val (racahX n L'.val)| ≤
        60000 := by
      calc |∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * racahD n (alphaDisc d n) a * racahP n a.val (racahX n L'.val)|
          ≤ ∑ a : Fin (n + 1), |(2 * (a.val : ℝ) + 1) * racahD n (alphaDisc d n) a * racahP n a.val (racahX n L'.val)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => a.val ≤ d),
              (2 * (a.val : ℝ) + 1) * (20000 / (d : ℝ) ^ 2) := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun a _ => ?_
            have hD := racahD_alphaDisc_bound hd hn a
            by_cases had : a.val ≤ d
            · rw [ite_eq_left had] at hD ⊢
              rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * (a.val : ℝ) + 1)]
              calc (2 * (a.val : ℝ) + 1) * |racahD n (alphaDisc d n) a| * |racahP n a.val (racahX n L'.val)|
                  ≤ (2 * (a.val : ℝ) + 1) * (20000 / (d : ℝ) ^ 2) * 1 := by
                    gcongr; exact abs_racahP_le_one S a L'
                _ = (2 * (a.val : ℝ) + 1) * (20000 / (d : ℝ) ^ 2) := mul_one _
            · rw [ite_eq_right had] at hD ⊢
              have h0 : racahD n (alphaDisc d n) a = 0 := abs_nonpos_iff.mp hD
              simp [h0]
        _ = (∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => a.val ≤ d), (2 * (a.val : ℝ) + 1)) *
              (20000 / (d : ℝ) ^ 2) := (Finset.sum_mul _ _ _).symm
        _ ≤ (3 * (d : ℝ) ^ 2) * (20000 / (d : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (sum_two_a_add_one_le hd) (by positivity)
        _ = 60000 := by field_simp; ring
    calc (1 / (d : ℝ)) * |∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * racahD n (alphaDisc d n) a * racahP n a.val (racahX n L'.val)|
        ≤ (1 / (d : ℝ)) * 60000 := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 60000 / (d : ℝ) := by ring
  refine ⟨hconst, hdecay, ?_⟩
  rw [abs_div, abs_of_pos hd_pos, div_le_div_iff₀ hd_pos (by positivity)]
  have h1 : |G0Disc d n L'| ≤ 75 * (d : ℝ) := hconst
  have h2 : |G0Disc d n L'| * vCoord d n L' ^ 2 ≤ 60000 * (d : ℝ) := by
    rw [vCoord_sq]
    have hmul := mul_le_mul_of_nonneg_left hdecay (by positivity : 0 ≤ (d : ℝ) ^ 2)
    have hR : (d : ℝ) ^ 2 * (60000 / (d : ℝ)) = 60000 * (d : ℝ) := by field_simp
    linarith
  nlinarith

/-- Uniform bounds on `G1Disc d n L'`:
1. `|G1Disc d n L'| ≤ 30 * d`;
2. `x_{L'} * |G1Disc d n L'| ≤ 6000 / d`;
3. `x_{L'}^2 * |G1Disc d n L'| ≤ 100000 / d^2`. -/
lemma step2_G1Disc_bounds {d n : ℕ} (hd : 32 ≤ d) (hn : d ^ 2 / 2 ≤ n)
    (S : SphericalTensorSystem n) (L' : Fin (n + 1)) :
    |G1Disc d n L'| ≤ 30 * (d : ℝ) ∧
    racahX n L'.val * |G1Disc d n L'| ≤ 6000 / (d : ℝ) ∧
    racahX n L'.val ^ 2 * |G1Disc d n L'| ≤ 100000 / (d : ℝ) ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hn_ge : d + 2 ≤ n := by
    have h1 : 32 * d ≤ d ^ 2 := by nlinarith
    have h2 : 16 * d ≤ d ^ 2 / 2 := by omega
    omega
  have hconst : |G1Disc d n L'| ≤ 30 * (d : ℝ) := by
    unfold G1Disc
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (d : ℝ))]
    have hsum : |∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * betaDisc d n a * racahP n a.val (racahX n L'.val)| ≤
        30 * (d : ℝ) ^ 2 := by
      calc |∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * betaDisc d n a * racahP n a.val (racahX n L'.val)|
          ≤ ∑ a : Fin (n + 1), |(2 * (a.val : ℝ) + 1) * betaDisc d n a * racahP n a.val (racahX n L'.val)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => a.val ≤ d), (2 * (a.val : ℝ) + 1) * 10 := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun a _ => ?_
            by_cases had : a.val ≤ d
            · rw [ite_eq_left had, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * (a.val : ℝ) + 1)]
              calc (2 * (a.val : ℝ) + 1) * |betaDisc d n a| * |racahP n a.val (racahX n L'.val)|
                  ≤ (2 * (a.val : ℝ) + 1) * 10 * 1 := by
                    gcongr
                    · exact abs_betaDisc_le d n a
                    · exact abs_racahP_le_one S a L'
                _ = (2 * (a.val : ℝ) + 1) * 10 := mul_one _
            · rw [ite_eq_right had, betaDisc_eq_zero_of_ge (by omega) a (by omega)]
              simp
        _ = (∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => a.val ≤ d), (2 * (a.val : ℝ) + 1)) * 10 :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (3 * (d : ℝ) ^ 2) * 10 := mul_le_mul_of_nonneg_right (sum_two_a_add_one_le hd) (by norm_num)
        _ = 30 * (d : ℝ) ^ 2 := by ring
    calc (1 / (d : ℝ)) * |∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * betaDisc d n a * racahP n a.val (racahX n L'.val)|
        ≤ (1 / (d : ℝ)) * (30 * (d : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 30 * (d : ℝ) := by field_simp
  have hdec1 : racahX n L'.val * |G1Disc d n L'| ≤ 6000 / (d : ℝ) := by
    have hx_nn : 0 ≤ racahX n L'.val := by unfold racahX; positivity
    rw [← abs_of_nonneg hx_nn, ← abs_mul]
    have hid : racahX n L'.val * G1Disc d n L' =
        (1 / (d : ℝ)) * ∑ a : Fin (n + 1),
          (2 * (a.val : ℝ) + 1) * racahD n (betaDisc d n) a * racahP n a.val (racahX n L'.val) := by
      unfold G1Disc
      rw [← mul_assoc, mul_comm (racahX n L'.val) (1 / (d : ℝ)), mul_assoc, racah_D_sum_identity S]
    rw [hid, abs_mul, abs_of_pos (by positivity : 0 < 1 / (d : ℝ))]
    have hsum : |∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * racahD n (betaDisc d n) a * racahP n a.val (racahX n L'.val)| ≤
        6000 := by
      calc |∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * racahD n (betaDisc d n) a * racahP n a.val (racahX n L'.val)|
          ≤ ∑ a : Fin (n + 1), |(2 * (a.val : ℝ) + 1) * racahD n (betaDisc d n) a * racahP n a.val (racahX n L'.val)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => a.val ≤ d),
              (2 * (a.val : ℝ) + 1) * (2000 / (d : ℝ) ^ 2) := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun a _ => ?_
            have hD := racahD_betaDisc_bound hd hn_ge a
            by_cases had : a.val ≤ d
            · rw [ite_eq_left had] at hD ⊢
              rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * (a.val : ℝ) + 1)]
              calc (2 * (a.val : ℝ) + 1) * |racahD n (betaDisc d n) a| * |racahP n a.val (racahX n L'.val)|
                  ≤ (2 * (a.val : ℝ) + 1) * (2000 / (d : ℝ) ^ 2) * 1 := by
                    gcongr; exact abs_racahP_le_one S a L'
                _ = (2 * (a.val : ℝ) + 1) * (2000 / (d : ℝ) ^ 2) := mul_one _
            · rw [ite_eq_right had] at hD ⊢
              have h0 : racahD n (betaDisc d n) a = 0 := abs_nonpos_iff.mp hD
              simp [h0]
        _ = (∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => a.val ≤ d), (2 * (a.val : ℝ) + 1)) *
              (2000 / (d : ℝ) ^ 2) := (Finset.sum_mul _ _ _).symm
        _ ≤ (3 * (d : ℝ) ^ 2) * (2000 / (d : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (sum_two_a_add_one_le hd) (by positivity)
        _ = 6000 := by field_simp; ring
    calc (1 / (d : ℝ)) * |∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * racahD n (betaDisc d n) a * racahP n a.val (racahX n L'.val)|
        ≤ (1 / (d : ℝ)) * 6000 := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 6000 / (d : ℝ) := by ring
  have hdec2 : racahX n L'.val ^ 2 * |G1Disc d n L'| ≤ 100000 / (d : ℝ) ^ 2 := by
    have hx_nn : 0 ≤ racahX n L'.val ^ 2 := sq_nonneg _
    rw [← abs_of_nonneg hx_nn, ← abs_mul]
    have hid : racahX n L'.val ^ 2 * G1Disc d n L' =
        (1 / (d : ℝ)) * ∑ a : Fin (n + 1),
          (2 * (a.val : ℝ) + 1) * racahD n (racahD n (betaDisc d n)) a * racahP n a.val (racahX n L'.val) := by
      have h1 : racahX n L'.val * G1Disc d n L' =
          (1 / (d : ℝ)) * ∑ a : Fin (n + 1),
            (2 * (a.val : ℝ) + 1) * racahD n (betaDisc d n) a * racahP n a.val (racahX n L'.val) := by
        unfold G1Disc
        rw [← mul_assoc, mul_comm (racahX n L'.val) (1 / (d : ℝ)), mul_assoc, racah_D_sum_identity S]
      calc racahX n L'.val ^ 2 * G1Disc d n L'
          = racahX n L'.val * (racahX n L'.val * G1Disc d n L') := by ring
        _ = (1 / (d : ℝ)) * (racahX n L'.val * ∑ a : Fin (n + 1),
              (2 * (a.val : ℝ) + 1) * racahD n (betaDisc d n) a * racahP n a.val (racahX n L'.val)) := by
            rw [h1]; ring
        _ = (1 / (d : ℝ)) * ∑ a : Fin (n + 1),
              (2 * (a.val : ℝ) + 1) * racahD n (racahD n (betaDisc d n)) a * racahP n a.val (racahX n L'.val) := by
            rw [racah_D_sum_identity S]
    rw [hid, abs_mul, abs_of_pos (by positivity : 0 < 1 / (d : ℝ))]
    have hsum : |∑ a : Fin (n + 1),
          (2 * (a.val : ℝ) + 1) * racahD n (racahD n (betaDisc d n)) a * racahP n a.val (racahX n L'.val)| ≤
        100000 / (d : ℝ) := by
      calc |∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * racahD n (racahD n (betaDisc d n)) a * racahP n a.val (racahX n L'.val)|
          ≤ ∑ a : Fin (n + 1), |(2 * (a.val : ℝ) + 1) * racahD n (racahD n (betaDisc d n)) a * racahP n a.val (racahX n L'.val)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * |racahD n (racahD n (betaDisc d n)) a| := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * (a.val : ℝ) + 1)]
            calc (2 * (a.val : ℝ) + 1) * |racahD n (racahD n (betaDisc d n)) a| * |racahP n a.val (racahX n L'.val)|
                ≤ (2 * (a.val : ℝ) + 1) * |racahD n (racahD n (betaDisc d n)) a| * 1 := by
                  gcongr; exact abs_racahP_le_one S a L'
              _ = (2 * (a.val : ℝ) + 1) * |racahD n (racahD n (betaDisc d n)) a| := mul_one _
        _ ≤ 100000 / (d : ℝ) := racahD2_betaDisc_sum_bound hd hn
    calc (1 / (d : ℝ)) * |∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * racahD n (racahD n (betaDisc d n)) a * racahP n a.val (racahX n L'.val)|
        ≤ (1 / (d : ℝ)) * (100000 / (d : ℝ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 100000 / (d : ℝ) ^ 2 := by ring
  exact ⟨hconst, hdec1, hdec2⟩

/-- Step 2 mid-tail difference bound: for `1 ≤ L' ≤ n / 2` with `1 ≤ vCoord d n L'`,
`|G1Disc d n (L'+1) - G1Disc d n L'| ≤ 50000 * d^2 / (n * vCoord d n L' ^ 2)`. -/
lemma step2_G1Disc_diff_mid {d n : ℕ} (hd : 32 ≤ d) (hn : d ^ 2 / 2 ≤ n)
    (S : SphericalTensorSystem n) (L' : Fin (n + 1)) (hL'1 : 1 ≤ L'.val) (hL'n : L'.val ≤ n / 2)
    (hv1 : 1 ≤ vCoord d n L'.val) :
    |G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L'| ≤
      50000 * (d : ℝ) ^ 2 / ((n : ℝ) * vCoord d n L'.val ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hn_ge : d + 2 ≤ n := by
    have h1 : 32 * d ≤ d ^ 2 := by nlinarith
    have h2 : 16 * d ≤ d ^ 2 / 2 := by omega
    omega
  have hn4 : 4 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hxp_pos : 0 < racahX n (L'.val + 1) := by unfold racahX; positivity
  -- Use `x_{L'+1} (G1(L'+1) - G1(L')) = (x_{L'+1} G1(L'+1) - x_{L'} G1(L')) - (x_{L'+1} - x_{L'}) G1(L')`.
  have hdiff_id : racahX n (L'.val + 1) * (G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L') =
      (1 / (d : ℝ)) * ∑ a : Fin (n + 1),
        (2 * (a.val : ℝ) + 1) * racahD n (betaDisc d n) a *
          (racahP n a.val (racahX n (L'.val + 1)) - racahP n a.val (racahX n L'.val)) -
      (racahX n (L'.val + 1) - racahX n L'.val) * G1Disc d n L' := by
    have h1 : racahX n (L'.val + 1) * G1Disc d n ⟨L'.val + 1, by omega⟩ =
        (1 / (d : ℝ)) * ∑ a : Fin (n + 1),
          (2 * (a.val : ℝ) + 1) * racahD n (betaDisc d n) a * racahP n a.val (racahX n (L'.val + 1)) := by
      unfold G1Disc
      rw [← mul_assoc, mul_comm (racahX n (L'.val + 1)) (1 / (d : ℝ)), mul_assoc]
      exact congrArg (fun z => (1 / (d : ℝ)) * z) (racah_D_sum_identity S (betaDisc d n) ⟨L'.val + 1, by omega⟩)
    have h2 : racahX n L'.val * G1Disc d n L' =
        (1 / (d : ℝ)) * ∑ a : Fin (n + 1),
          (2 * (a.val : ℝ) + 1) * racahD n (betaDisc d n) a * racahP n a.val (racahX n L'.val) := by
      unfold G1Disc
      rw [← mul_assoc, mul_comm (racahX n L'.val) (1 / (d : ℝ)), mul_assoc, racah_D_sum_identity S]
    have hsub : (1 / (d : ℝ)) * ∑ a : Fin (n + 1),
          (2 * (a.val : ℝ) + 1) * racahD n (betaDisc d n) a *
            (racahP n a.val (racahX n (L'.val + 1)) - racahP n a.val (racahX n L'.val)) =
        racahX n (L'.val + 1) * G1Disc d n ⟨L'.val + 1, by omega⟩ - racahX n L'.val * G1Disc d n L' := by
      rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun a _ => by ring
    linarith
  -- Bound the first term: `|P_a(x_{L'+1}) - P_a(x_{L'})| ≤ 5 d / n` for `a ≤ d`.
  have hP_step : ∀ a : Fin (n + 1), a.val ≤ d →
      |racahP n a.val (racahX n (L'.val + 1)) - racahP n a.val (racahX n L'.val)| ≤ 5 * (d : ℝ) / (n : ℝ) := by
    intro a had
    by_cases ha0 : a.val = 0
    · simp [ha0, racahP]; positivity
    · have ha1 : 1 ≤ a.val := by omega
      have hxa0 : 0 < racahX n a.val := by unfold racahX; positivity
      have hxa14 : racahX n a.val ≤ 1 / 4 := by
        unfold racahX
        rw [div_le_iff₀ (by positivity)]
        have han : a.val * (a.val + 1) ≤ d * (d + 1) := Nat.mul_le_mul had (by omega)
        have hreal : (a.val : ℝ) * ((a.val : ℝ) + 1) ≤ (d : ℝ) * ((d : ℝ) + 1) := by exact_mod_cast han
        have hd32 : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hn_lo : (d : ℝ) ^ 2 / 3 ≤ (n : ℝ) := by
          have : d ^ 2 ≤ 2 * n + 1 := by omega
          have : (d : ℝ) ^ 2 ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast this
          nlinarith
        have h1 : (d : ℝ) * ((d : ℝ) + 1) ≤ 2 * (d : ℝ) ^ 2 := by nlinarith
        have h2 : (d : ℝ) ^ 4 / 9 ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
        have hd2 : (1024 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
        have h3 : 8 * (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 / 9 := by nlinarith
        nlinarith
      have hsd1 := S.selfDual a ⟨L'.val + 1, by omega⟩
      have hsd0 := S.selfDual a L'
      rw [hsd1, hsd0]
      have hstep := racahP_step_bound hn4 hL'n hxa0 hxa14
      have hsqrt_le : Real.sqrt (racahX n a.val) ≤ (5 / 4 : ℝ) * (d : ℝ) / (n : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]
        unfold racahX
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have han : (a.val : ℝ) * ((a.val : ℝ) + 1) ≤ (d : ℝ) * ((d : ℝ) + 1) := by
          exact_mod_cast Nat.mul_le_mul had (by omega)
        have hd32 : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have h1 : (d : ℝ) * ((d : ℝ) + 1) ≤ (5 / 4 * (d : ℝ)) ^ 2 := by nlinarith
        have h2 : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
        nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
      simp only at hstep ⊢
      have h45 : 4 * ((5 / 4 : ℝ) * (d : ℝ) / (n : ℝ)) = 5 * (d : ℝ) / (n : ℝ) := by ring
      linarith
  have hterm1 : |(1 / (d : ℝ)) * ∑ a : Fin (n + 1),
        (2 * (a.val : ℝ) + 1) * racahD n (betaDisc d n) a *
          (racahP n a.val (racahX n (L'.val + 1)) - racahP n a.val (racahX n L'.val))| ≤
      30000 / (n : ℝ) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (d : ℝ))]
    have hsum : |∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * racahD n (betaDisc d n) a *
          (racahP n a.val (racahX n (L'.val + 1)) - racahP n a.val (racahX n L'.val))| ≤
        30000 * (d : ℝ) / (n : ℝ) := by
      calc |∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * racahD n (betaDisc d n) a *
              (racahP n a.val (racahX n (L'.val + 1)) - racahP n a.val (racahX n L'.val))|
          ≤ ∑ a : Fin (n + 1), |(2 * (a.val : ℝ) + 1) * racahD n (betaDisc d n) a *
              (racahP n a.val (racahX n (L'.val + 1)) - racahP n a.val (racahX n L'.val))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => a.val ≤ d),
              (2 * (a.val : ℝ) + 1) * ((2000 / (d : ℝ) ^ 2) * (5 * (d : ℝ) / (n : ℝ))) := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun a _ => ?_
            have hD := racahD_betaDisc_bound hd hn_ge a
            by_cases had : a.val ≤ d
            · rw [ite_eq_left had] at hD ⊢
              rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * (a.val : ℝ) + 1), mul_assoc]
              gcongr
              exact hP_step a had
            · rw [ite_eq_right had] at hD ⊢
              have h0 : racahD n (betaDisc d n) a = 0 := abs_nonpos_iff.mp hD
              simp [h0]
        _ = (∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => a.val ≤ d), (2 * (a.val : ℝ) + 1)) *
              ((2000 / (d : ℝ) ^ 2) * (5 * (d : ℝ) / (n : ℝ))) := (Finset.sum_mul _ _ _).symm
        _ ≤ (3 * (d : ℝ) ^ 2) * ((2000 / (d : ℝ) ^ 2) * (5 * (d : ℝ) / (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (sum_two_a_add_one_le hd) (by positivity)
        _ = 30000 * (d : ℝ) / (n : ℝ) := by field_simp; ring
    calc (1 / (d : ℝ)) * |∑ a : Fin (n + 1), _| ≤ (1 / (d : ℝ)) * (30000 * (d : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 30000 / (n : ℝ) := by field_simp
  -- Bound the second term: `(x_{L'+1} - x_{L'}) |G1(L')| ≤ 20000 / (n * v_{L'}) ≤ 20000 / n`.
  have hterm2 : |(racahX n (L'.val + 1) - racahX n L'.val) * G1Disc d n L'| ≤ 20000 / (n : ℝ) := by
    have hdx : racahX n (L'.val + 1) - racahX n L'.val = 2 * ((L'.val : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1)) := by
      unfold racahX; push_cast; field_simp; ring
    rw [hdx, abs_mul, abs_of_pos (by positivity : 0 < 2 * ((L'.val : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1)))]
    have hG1 := (step2_G1Disc_bounds hd hn S L').2.1
    have hx_pos : 0 < racahX n L'.val := by unfold racahX; positivity
    have hG1_le : |G1Disc d n L'| ≤ 6000 / ((d : ℝ) * racahX n L'.val) := by
      rw [le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ hd_pos).mp hG1
      linarith
    have hL'1r : (1 : ℝ) ≤ (L'.val : ℝ) := by exact_mod_cast hL'1
    have hratio : 2 * ((L'.val : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1)) * (6000 / ((d : ℝ) * racahX n L'.val)) ≤
        20000 / ((n : ℝ) * vCoord d n L'.val) := by
      -- Since `x_{L'} = L'(L'+1)/(n(n+1))`, the `(n(n+1))` cancels!
      -- LHS `= 12000 / (d * L')` and RHS `= 20000 / (n * d * √(L'(L'+1)/(n(n+1))))`!
      -- Wait: `√(L'(L'+1)/(n(n+1))) ≤ (L'+1)/n ≤ 2 L' / n` so `n * d * √x ≤ 2 d L'`,
      -- hence `12000 / (d L') ≤ 24000 / (n v_{L'})`! Wait: check `12000 * 2 = 24000 > 20000`!
      -- Better: `√(L'(L'+1)/(n(n+1))) ≤ √((L'+1)^2 / n^2) = (L'+1)/n` and `(L'+1)/L' ≤ 2`, wait:
      -- `12000 / (d L') * (n * v) = 12000 * n * √(L'(L'+1)/(n(n+1))) / L' ≤ 12000 * √((L'+1)/L') ≤ 12000 * √2 < 20000`!!
      have hLHS_eq : 2 * ((L'.val : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1)) * (6000 / ((d : ℝ) * racahX n L'.val)) =
          12000 / ((d : ℝ) * (L'.val : ℝ)) := by
        unfold racahX
        have h1 : (L'.val : ℝ) ≠ 0 := by positivity
        have h2 : (L'.val : ℝ) + 1 ≠ 0 := by positivity
        have h3 : (n : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp; ring
      rw [hLHS_eq, div_le_div_iff₀ (by positivity) (mul_pos hn_pos (vCoord_pos (by omega) (by omega) hL'1))]
      have hv_le : (n : ℝ) * vCoord d n L'.val ≤ (3 / 2 : ℝ) * (d : ℝ) * (L'.val : ℝ) := by
        -- `n * v = d * n * √(L'(L'+1)/(n(n+1)))` and `n^2 * L'(L'+1)/(n(n+1)) ≤ n * 2 L'^2 / (n+1) ≤ 2 L'^2 < (3/2)^2 L'^2`!
        have hsq : ((n : ℝ) * vCoord d n L'.val) ^ 2 ≤ ((3 / 2 : ℝ) * (d : ℝ) * (L'.val : ℝ)) ^ 2 := by
          rw [mul_pow, vCoord_sq]
          unfold racahX
          have h1 : (n : ℝ) ^ 2 * ((d : ℝ) ^ 2 * ((L'.val : ℝ) * ((L'.val : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1)))) ≤
              2 * (d : ℝ) ^ 2 * (L'.val : ℝ) ^ 2 := by
            rw [show (n : ℝ) ^ 2 * ((d : ℝ) ^ 2 * ((L'.val : ℝ) * ((L'.val : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1)))) =
              (d : ℝ) ^ 2 * (n : ℝ) ^ 2 * ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) / ((n : ℝ) * ((n : ℝ) + 1)) by ring,
              div_le_iff₀ (by positivity)]
            have hL2 : (L'.val : ℝ) * ((L'.val : ℝ) + 1) ≤ 2 * (L'.val : ℝ) ^ 2 := by nlinarith
            have hn_le : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
            have hprod := mul_le_mul hn_le hL2 (by positivity) (by positivity)
            nlinarith [sq_nonneg (d : ℝ)]
          nlinarith [sq_nonneg ((d : ℝ) * (L'.val : ℝ))]
        have hnn : 0 ≤ (n : ℝ) * vCoord d n L'.val := mul_nonneg hn_pos.le (vCoord_nonneg d n L'.val)
        have hnn2 : 0 ≤ (3 / 2 : ℝ) * (d : ℝ) * (L'.val : ℝ) := by positivity
        nlinarith
      nlinarith
    have hv_div : 20000 / ((n : ℝ) * vCoord d n L'.val) ≤ 20000 / (n : ℝ) := by
      gcongr; nlinarith
    exact (mul_le_mul_of_nonneg_left hG1_le (by positivity)).trans (hratio.trans hv_div)
  -- Combine and divide by `racahX n (L'+1) ≥ racahX n L' = v_{L'}^2 / d^2`.
  have hcomb : racahX n (L'.val + 1) * |G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L'| ≤ 50000 / (n : ℝ) := by
    rw [← abs_of_pos hxp_pos, ← abs_mul, hdiff_id]
    calc |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ 30000 / (n : ℝ) + 20000 / (n : ℝ) := add_le_add hterm1 hterm2
      _ = 50000 / (n : ℝ) := by ring
  have hxp_ge : vCoord d n L'.val ^ 2 / (d : ℝ) ^ 2 ≤ racahX n (L'.val + 1) := by
    rw [vCoord_sq, mul_div_cancel_left₀ _ (by positivity)]
    unfold racahX
    gcongr
    · linarith
    · linarith
  have hv_pos : 0 < vCoord d n L'.val ^ 2 / (d : ℝ) ^ 2 := by
    have := vCoord_pos (by omega : 1 ≤ d) (by omega : 1 ≤ n) hL'1; positivity
  have h1 : (vCoord d n L'.val ^ 2 / (d : ℝ) ^ 2) * |G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L'| ≤
      50000 / (n : ℝ) :=
    (mul_le_mul_of_nonneg_right hxp_ge (abs_nonneg _)).trans hcomb
  rw [le_div_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (n : ℝ) * (d : ℝ) ^ 2)
  have hL : (n : ℝ) * (d : ℝ) ^ 2 * (vCoord d n L'.val ^ 2 / (d : ℝ) ^ 2 *
      |G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L'|) =
      |G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L'| * ((n : ℝ) * vCoord d n L'.val ^ 2) := by
    field_simp
  have hR : (n : ℝ) * (d : ℝ) ^ 2 * (50000 / (n : ℝ)) = 50000 * (d : ℝ) ^ 2 := by field_simp
  linarith

/-- Sum of Racah weights `∑_{L' : Fin (n + 1)} racahW n L' = 1`. -/
lemma sum_racahW_eq_one (n : ℕ) : ∑ L' : Fin (n + 1), racahW n L'.val = 1 := by
  unfold racahW
  rw [← Finset.sum_div]
  have hodd : ∀ m : ℕ, ∑ k ∈ Finset.range m, (2 * (k : ℝ) + 1) = (m : ℝ) ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hfin : ∑ L' : Fin (n + 1), (2 * (L'.val : ℝ) + 1) = ∑ k ∈ Finset.range (n + 1), (2 * (k : ℝ) + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => 2 * (k : ℝ) + 1) (n + 1)]
  rw [hfin, hodd (n + 1)]
  push_cast
  have hpos : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  exact div_self hpos

/-- Bulk cutoff index `M(d, n) = ⌊(n / d) * d^{1/5}⌋`. -/
def bulkCutoffM (d n : ℕ) : ℕ :=
  Nat.floor (((n : ℝ) / (d : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / 5))

lemma bulkCutoffM_props {d n : ℕ} (hd : 32 ≤ d) (hn : d ^ 2 / 2 ≤ n) :
    2 ≤ (d : ℝ) ^ ((1 : ℝ) / 5) ∧
    (d : ℝ) ^ ((1 : ℝ) / 5) / (d : ℝ) ≤ 1 / 16 ∧
    bulkCutoffM d n ≤ n / 2 ∧
    16 ≤ bulkCutoffM d n ∧
    ((n : ℝ) / (d : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / 5) < (bulkCutoffM d n : ℝ) + 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd32 : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hV2 : (2 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 5) := by
    have h1 : ((32 : ℝ) ^ ((1 : ℝ) / 5)) ≤ (d : ℝ) ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow (by norm_num) hd32 (by norm_num)
    have h32 : (32 : ℝ) ^ ((1 : ℝ) / 5) = 2 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hVd : (d : ℝ) ^ ((1 : ℝ) / 5) / (d : ℝ) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ hd_pos (by norm_num)]
    have h1 : ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ 5 = (d : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
    have hV4 : (16 : ℝ) ≤ ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ 4 := by
      have : (2 : ℝ) ^ 4 ≤ ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ 4 := pow_le_pow_left₀ (by norm_num) hV2 4
      linarith
    have hprod : ((d : ℝ) ^ ((1 : ℝ) / 5)) * 16 ≤ ((d : ℝ) ^ ((1 : ℝ) / 5)) * ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ 4 :=
      mul_le_mul_of_nonneg_left hV4 (by linarith)
    have hpow : ((d : ℝ) ^ ((1 : ℝ) / 5)) * ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ 4 = ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ 5 := by ring
    linarith
  have hM_le_real : (bulkCutoffM d n : ℝ) ≤ ((n : ℝ) / (d : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / 5) :=
    Nat.floor_le (by positivity)
  have hM_lt_real : ((n : ℝ) / (d : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / 5) < (bulkCutoffM d n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hM_le_half : bulkCutoffM d n ≤ n / 2 := by
    have h1 : (bulkCutoffM d n : ℝ) ≤ (n : ℝ) / 16 := by
      have : ((n : ℝ) / (d : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / 5) = (n : ℝ) * ((d : ℝ) ^ ((1 : ℝ) / 5) / (d : ℝ)) := by ring
      rw [this] at hM_le_real
      have := mul_le_mul_of_nonneg_left hVd (Nat.cast_nonneg n)
      linarith
    have hnat : 16 * bulkCutoffM d n ≤ n := by
      have : (16 * (bulkCutoffM d n : ℝ)) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hM_ge16 : 16 ≤ bulkCutoffM d n := by
    have hnd : (16 : ℝ) ≤ ((n : ℝ) / (d : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / 5) := by
      have h1 : 32 * d ≤ d ^ 2 := by nlinarith
      have h2 : 16 * d ≤ n := by omega
      have h2r : 16 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      have h3 : (16 : ℝ) ≤ (n : ℝ) / (d : ℝ) := (le_div_iff₀ hd_pos).mpr (by linarith)
      nlinarith
    exact Nat.le_floor hnd
  exact ⟨hV2, hVd, hM_le_half, hM_ge16, hM_lt_real⟩

set_option maxHeartbeats 600000 in
/-- **Step 2 of Theorem 2 (`eq:tail_bnd`):**
Uniform `O(d^{-2/5})` discrete tail bound on `M < L' ≤ n` for all `0 ≤ L ≤ n`. -/
theorem step2_discrete_tail_bound {K : ℕ} (hK : 2 ≤ K) {r_max : ℝ} (hr1 : 1 < r_max) :
    ∃ C_tail : ℝ, 0 ≤ C_tail ∧
      ∀ (d n : ℕ) (S : SphericalTensorSystem n), 32 ≤ d →
        (K : ℝ) * (d : ℝ) ^ 2 / 4 ≤ (n : ℝ) →
        (n : ℝ) ≤ r_max * ((K : ℝ) * (d : ℝ) ^ 2 / 4) →
        ∀ L : Fin (n + 1),
          ∑ L' ∈ Finset.univ.filter (fun j : Fin (n + 1) => bulkCutoffM d n < j.val),
            racahW n L'.val * FDisc d n L' * |racahP n L.val (racahX n L'.val)| ≤
          C_tail / (d : ℝ) ^ ((2 : ℝ) / 5) := by
  let C_mid : ℝ := 3600000000 + 25000000000
  let C_far : ℝ := 90000000000 + 50000000000000 * (r_max * (K : ℝ) / 4) ^ 2
  refine ⟨C_mid + C_far, by positivity, ?_⟩
  intro d n S hd hn_lo hn_hi L
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd32 : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hn_d2 : d ^ 2 / 2 ≤ n := by
    have : (d : ℝ) ^ 2 / 2 ≤ (n : ℝ) := by nlinarith
    have : d ^ 2 ≤ 2 * n := by
      have : (d : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hn_ge512 : 512 ≤ n := by
    have : 1024 ≤ d ^ 2 := by nlinarith
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_d2' : d + 2 ≤ n := by
    have : 32 * d ≤ d ^ 2 := by nlinarith
    omega
  obtain ⟨hV2, hVd, hM_half, hM_16, hM_lt⟩ := bulkCutoffM_props hd hn_d2
  set M := bulkCutoffM d n
  set V := (d : ℝ) ^ ((1 : ℝ) / 5)
  have hVsq : V ^ 2 = (d : ℝ) ^ ((2 : ℝ) / 5) := by
    dsimp [V]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
  -- Drop `|P_L(x_{L'})| ≤ 1` and split `M < L' ≤ n` into mid-tail `M < L' ≤ n/2` and far-tail `n/2 < L' ≤ n`.
  have hdrop : ∑ L' ∈ Finset.univ.filter (fun j : Fin (n + 1) => M < j.val),
        racahW n L'.val * FDisc d n L' * |racahP n L.val (racahX n L'.val)| ≤
      ∑ L' ∈ Finset.univ.filter (fun j : Fin (n + 1) => M < j.val ∧ j.val ≤ n / 2),
        racahW n L'.val * FDisc d n L' +
      ∑ L' ∈ Finset.univ.filter (fun j : Fin (n + 1) => n / 2 < j.val),
        racahW n L'.val * FDisc d n L' := by
    have h1 : ∑ L' ∈ Finset.univ.filter (fun j : Fin (n + 1) => M < j.val),
          racahW n L'.val * FDisc d n L' * |racahP n L.val (racahX n L'.val)| ≤
        ∑ L' ∈ Finset.univ.filter (fun j : Fin (n + 1) => M < j.val),
          racahW n L'.val * FDisc d n L' := by
      refine Finset.sum_le_sum fun L' _ => ?_
      have hW_nn : 0 ≤ racahW n L'.val := by unfold racahW; positivity
      have hF_nn : 0 ≤ FDisc d n L' := (step1_discrete_cdc_zero_tail (by omega) S).1 L'
      calc racahW n L'.val * FDisc d n L' * |racahP n L.val (racahX n L'.val)|
          ≤ racahW n L'.val * FDisc d n L' * 1 :=
            mul_le_mul_of_nonneg_left (abs_racahP_le_one S L L') (mul_nonneg hW_nn hF_nn)
        _ = racahW n L'.val * FDisc d n L' := mul_one _
    have hsplit : Finset.univ.filter (fun j : Fin (n + 1) => M < j.val) =
        (Finset.univ.filter (fun j : Fin (n + 1) => M < j.val ∧ j.val ≤ n / 2)) ∪
        (Finset.univ.filter (fun j : Fin (n + 1) => n / 2 < j.val)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    have hdisj : Disjoint
        (Finset.univ.filter (fun j : Fin (n + 1) => M < j.val ∧ j.val ≤ n / 2))
        (Finset.univ.filter (fun j : Fin (n + 1) => n / 2 < j.val)) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
    rw [← Finset.sum_union hdisj, ← hsplit]
    exact h1
  -- Mid-tail bound: for `M < L' ≤ n / 2`, `racahW n L' * FDisc d n L' ≤ C_mid * (n^2 / d^2) * (2L'+1)/(L'(L'+1))^2`.
  have hmid : ∑ L' ∈ Finset.univ.filter (fun j : Fin (n + 1) => M < j.val ∧ j.val ≤ n / 2),
        racahW n L'.val * FDisc d n L' ≤ C_mid / (d : ℝ) ^ ((2 : ℝ) / 5) := by
    have hterm : ∀ L' : Fin (n + 1), M < L'.val → L'.val ≤ n / 2 →
        racahW n L'.val * FDisc d n L' ≤
          C_mid * ((n : ℝ) ^ 2 / (d : ℝ) ^ 2) *
            ((2 * (L'.val : ℝ) + 1) / ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) ^ 2) := by
      intro L' hML hLn
      have hL'1 : 1 ≤ L'.val := by omega
      have hv_ge1 : ∀ k : ℕ, M ≤ k → 1 ≤ vCoord d n k := by
        intro k hk
        have hk_ge : (15 / 16 : ℝ) * ((M : ℝ) + 1) ≤ (k : ℝ) := by
          have hkM : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hM16r : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_16
          linarith
        have hsq : 1 ≤ vCoord d n k ^ 2 := by
          rw [vCoord_sq]; unfold racahX
          rw [show (d : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1))) =
            (d : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) + 1)) / ((n : ℝ) * ((n : ℝ) + 1)) by ring,
            one_le_div (by positivity)]
          have h1 : (n : ℝ) * ((n : ℝ) + 1) ≤ (513 / 512 : ℝ) * (n : ℝ) ^ 2 := by
            have : (512 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge512
            nlinarith
          have h2 : (15 / 16 : ℝ) * ((n : ℝ) / (d : ℝ)) * V ≤ (k : ℝ) := by nlinarith
          have h3 : (15 / 8 : ℝ) * ((n : ℝ) / (d : ℝ)) ≤ (k : ℝ) := by nlinarith
          have h4 : (15 / 8 : ℝ) * (n : ℝ) ≤ (d : ℝ) * (k : ℝ) := by
            have := mul_le_mul_of_nonneg_left h3 hd_pos.le
            have hsimp : (d : ℝ) * ((15 / 8 : ℝ) * ((n : ℝ) / (d : ℝ))) = (15 / 8 : ℝ) * (n : ℝ) := by field_simp
            linarith
          have h5 : (225 / 64 : ℝ) * (n : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 * (k : ℝ) ^ 2 := by nlinarith
          nlinarith [show (0 : ℝ) ≤ (d : ℝ) ^ 2 * (k : ℝ) by positivity]
        nlinarith [vCoord_nonneg d n k]
      have hvL' : 1 ≤ vCoord d n L'.val := hv_ge1 L'.val (by omega)
      have hvL'm : 1 ≤ vCoord d n (L'.val - 1) := hv_ge1 (L'.val - 1) (by omega)
      -- Bound `G0Disc^2 ≤ 3.6e9 * d^2 / v^4`.
      have hG0sq : G0Disc d n L' ^ 2 ≤ 3600000000 * (d : ℝ) ^ 2 / vCoord d n L'.val ^ 4 := by
        have h := (step2_G0Disc_bounds hd hn_d2' S L').2.1
        have h1 : |G0Disc d n L'| * vCoord d n L'.val ^ 2 ≤ 60000 * (d : ℝ) := by
          rw [vCoord_sq]
          have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (d : ℝ) ^ 2)
          have hR : (d : ℝ) ^ 2 * (60000 / (d : ℝ)) = 60000 * (d : ℝ) := by field_simp
          linarith
        have h2 : |G0Disc d n L'| ^ 2 * vCoord d n L'.val ^ 4 ≤ 3600000000 * (d : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) h1 2
          calc |G0Disc d n L'| ^ 2 * vCoord d n L'.val ^ 4
              = (|G0Disc d n L'| * vCoord d n L'.val ^ 2) ^ 2 := by ring
            _ ≤ (60000 * (d : ℝ)) ^ 2 := this
            _ = 3600000000 * (d : ℝ) ^ 2 := by ring
        rw [sq_abs] at h2
        rw [le_div_iff₀ (by positivity)]; exact h2
      -- Bound `(n(n+1)/d^2) * racahGamma (G1Disc) L' ≤ 2.5e10 * d^2 / v^4`.
      have hGam : (((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) * racahGamma n (G1Disc d n) L' ≤
          25000000000 * (d : ℝ) ^ 2 / vCoord d n L'.val ^ 4 := by
        have hdp := step2_G1Disc_diff_mid hd hn_d2 S L' hL'1 hLn hvL'
        have hdm_raw := step2_G1Disc_diff_mid hd hn_d2 S ⟨L'.val - 1, by omega⟩
          (by show 1 ≤ L'.val - 1; omega) (by show L'.val - 1 ≤ n / 2; omega) hvL'm
        have hdm : |G1Disc d n L' - G1Disc d n ⟨L'.val - 1, by omega⟩| ≤
            100000 * (d : ℝ) ^ 2 / ((n : ℝ) * vCoord d n L'.val ^ 2) := by
          have heq_fin : (⟨(⟨L'.val - 1, by omega⟩ : Fin (n + 1)).val + 1, by simp; omega⟩ : Fin (n + 1)) = L' :=
            Fin.ext (by simp; omega)
          rw [heq_fin] at hdm_raw
          simp only at hdm_raw
          -- `vCoord d n L' ^ 2 ≤ 2 * vCoord d n (L' - 1) ^ 2` since `L' ≥ 17`.
          have hv_rat : vCoord d n L'.val ^ 2 ≤ 2 * vCoord d n (L'.val - 1) ^ 2 := by
            rw [vCoord_sq, vCoord_sq]; unfold racahX
            have hcast : ((L'.val - 1 : ℕ) : ℝ) = (L'.val : ℝ) - 1 := by rw [Nat.cast_sub hL'1]; norm_num
            rw [hcast]
            have hL17 : (17 : ℝ) ≤ (L'.val : ℝ) := by exact_mod_cast (by omega : 17 ≤ L'.val)
            have hnum : (L'.val : ℝ) * ((L'.val : ℝ) + 1) ≤ 2 * (((L'.val : ℝ) - 1) * (((L'.val : ℝ) - 1) + 1)) := by
              nlinarith
            have h1 : (L'.val : ℝ) * ((L'.val : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1)) ≤
                2 * ((((L'.val : ℝ) - 1) * (((L'.val : ℝ) - 1) + 1)) / ((n : ℝ) * ((n : ℝ) + 1))) := by
              rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hnum (by positivity)
            nlinarith [sq_nonneg (d : ℝ)]
          calc |G1Disc d n L' - G1Disc d n ⟨L'.val - 1, by omega⟩|
              ≤ 50000 * (d : ℝ) ^ 2 / ((n : ℝ) * vCoord d n (L'.val - 1) ^ 2) := hdm_raw
            _ ≤ 100000 * (d : ℝ) ^ 2 / ((n : ℝ) * vCoord d n L'.val ^ 2) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hdn_nn : 0 ≤ (d : ℝ) ^ 2 * (n : ℝ) := by positivity
                nlinarith
        -- Now bound `racahGamma` using `racahA n (L'+1) ≤ L'+1` and `racahA n L' ≤ L'`.
        have hG_le : racahGamma n (G1Disc d n) L' ≤
            (100000 * (d : ℝ) ^ 2 / ((n : ℝ) * vCoord d n L'.val ^ 2)) ^ 2 := by
          unfold racahGamma
          have ha1 : L'.val + 1 ≤ n := by omega
          rw [dite_eq_left ha1, dite_eq_left hL'1]
          have hAp := racahA_le_val (by omega : 1 ≤ n) ha1
          have hAm := racahA_le_val (by omega : 1 ≤ n) (by omega : L'.val ≤ n)
          have hAp_nn := racahA_nonneg (n := n) (k := L'.val + 1) (by omega)
          have hAm_nn := racahA_nonneg (n := n) (k := L'.val) (by omega)
          have hsq1 : (G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L') ^ 2 ≤
              (100000 * (d : ℝ) ^ 2 / ((n : ℝ) * vCoord d n L'.val ^ 2)) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hdp.trans (by gcongr; norm_num)) 2
          have hsq2 : (G1Disc d n L' - G1Disc d n ⟨L'.val - 1, by omega⟩) ^ 2 ≤
              (100000 * (d : ℝ) ^ 2 / ((n : ℝ) * vCoord d n L'.val ^ 2)) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdm 2
          rw [div_le_iff₀ (by positivity)]
          set B := (100000 * (d : ℝ) ^ 2 / ((n : ℝ) * vCoord d n L'.val ^ 2)) ^ 2
          have hB_nn : 0 ≤ B := sq_nonneg _
          have h1 : racahA n (L'.val + 1) * (G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L') ^ 2 ≤
              ((L'.val : ℝ) + 1) * B := by
            have := mul_le_mul hAp hsq1 (sq_nonneg _) (by positivity)
            simpa [Nat.cast_add, Nat.cast_one] using this
          have h2 : racahA n L'.val * (G1Disc d n L' - G1Disc d n ⟨L'.val - 1, by omega⟩) ^ 2 ≤
              (L'.val : ℝ) * B :=
            mul_le_mul hAm hsq2 (sq_nonneg _) (by positivity)
          nlinarith
        have hnn1 : ((n : ℝ) * ((n : ℝ) + 1)) ≤ 2 * (n : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          nlinarith
        calc (((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) * racahGamma n (G1Disc d n) L'
            ≤ ((2 * (n : ℝ) ^ 2) / (d : ℝ) ^ 2) * (100000 * (d : ℝ) ^ 2 / ((n : ℝ) * vCoord d n L'.val ^ 2)) ^ 2 := by
              gcongr
              exact racahGamma_nonneg n (G1Disc d n) L'
          _ = 20000000000 * (d : ℝ) ^ 2 / vCoord d n L'.val ^ 4 := by
              have hne1 : (d : ℝ) ≠ 0 := hd_pos.ne'
              have hne2 : (n : ℝ) ≠ 0 := hn_pos.ne'
              have hne3 : vCoord d n L'.val ≠ 0 := (by linarith : 0 < vCoord d n L'.val).ne'
              field_simp; ring
          _ ≤ 25000000000 * (d : ℝ) ^ 2 / vCoord d n L'.val ^ 4 := by gcongr; norm_num
      -- Combine `FDisc = G0Disc^2 + (n(n+1)/d^2) Γ(G1Disc)` and multiply by `racahW n L'`.
      have hF_le : FDisc d n L' ≤ C_mid * (d : ℝ) ^ 2 / vCoord d n L'.val ^ 4 := by
        unfold FDisc
        have hsum : (3600000000 : ℝ) * (d : ℝ) ^ 2 / vCoord d n L'.val ^ 4 +
            25000000000 * (d : ℝ) ^ 2 / vCoord d n L'.val ^ 4 =
            C_mid * (d : ℝ) ^ 2 / vCoord d n L'.val ^ 4 := by dsimp [C_mid]; ring
        linarith
      have hW_nn : 0 ≤ racahW n L'.val := by unfold racahW; positivity
      have hrew : racahW n L'.val * (C_mid * (d : ℝ) ^ 2 / vCoord d n L'.val ^ 4) =
          C_mid * ((n : ℝ) ^ 2 / (d : ℝ) ^ 2) *
            ((2 * (L'.val : ℝ) + 1) / ((L'.val : ℝ) * ((L'.val : ℝ) + 1)) ^ 2) := by
        unfold racahW
        have hv4 : vCoord d n L'.val ^ 4 = ((d : ℝ) ^ 2 * racahX n L'.val) ^ 2 := by
          rw [← vCoord_sq]; ring
        rw [hv4]; unfold racahX
        have hne1 : (d : ℝ) ≠ 0 := hd_pos.ne'
        have hne2 : (n : ℝ) ≠ 0 := hn_pos.ne'
        have hne3 : (n : ℝ) + 1 ≠ 0 := by positivity
        have hne4 : (L'.val : ℝ) ≠ 0 := by positivity
        have hne5 : (L'.val : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      exact (mul_le_mul_of_nonneg_left hF_le hW_nn).trans hrew.le
    -- Re-index to `Finset.Ioc M (n / 2)` and apply `step2_telescoping_tail`.
    have hsum_le : ∑ L' ∈ Finset.univ.filter (fun j : Fin (n + 1) => M < j.val ∧ j.val ≤ n / 2),
          racahW n L'.val * FDisc d n L' ≤
        C_mid * ((n : ℝ) ^ 2 / (d : ℝ) ^ 2) *
          ∑ k ∈ Finset.Ioc M (n / 2), (2 * (k : ℝ) + 1) / ((k : ℝ) * ((k : ℝ) + 1)) ^ 2 := by
      rw [Finset.mul_sum]
      have himg : (Finset.univ.filter (fun j : Fin (n + 1) => M < j.val ∧ j.val ≤ n / 2)).image (fun j : Fin (n + 1) => j.val) =
          Finset.Ioc M (n / 2) := by
        ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioc]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
      rw [← himg, Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
      refine Finset.sum_le_sum fun L' hL' => ?_
      have hmem := (Finset.mem_filter.mp hL').2
      exact hterm L' hmem.1 hmem.2
    have htele := step2_telescoping_tail M (n / 2) hM_half
    have hMsq : ((n : ℝ) ^ 2 / (d : ℝ) ^ 2) * (1 / ((M : ℝ) + 1) ^ 2) ≤ 1 / V ^ 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (((n : ℝ) / (d : ℝ)) * V) ^ 2 ≤ ((M : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hM_lt.le 2
      have h2 : (((n : ℝ) / (d : ℝ)) * V) ^ 2 = ((n : ℝ) ^ 2 / (d : ℝ) ^ 2) * V ^ 2 := by ring
      linarith
    calc ∑ L' ∈ Finset.univ.filter (fun j : Fin (n + 1) => M < j.val ∧ j.val ≤ n / 2),
            racahW n L'.val * FDisc d n L'
        ≤ C_mid * ((n : ℝ) ^ 2 / (d : ℝ) ^ 2) *
            ∑ k ∈ Finset.Ioc M (n / 2), (2 * (k : ℝ) + 1) / ((k : ℝ) * ((k : ℝ) + 1)) ^ 2 := hsum_le
      _ ≤ C_mid * ((n : ℝ) ^ 2 / (d : ℝ) ^ 2) * (1 / ((M : ℝ) + 1) ^ 2) := by gcongr
      _ = C_mid * (((n : ℝ) ^ 2 / (d : ℝ) ^ 2) * (1 / ((M : ℝ) + 1) ^ 2)) := by ring
      _ ≤ C_mid * (1 / V ^ 2) := by gcongr
      _ = C_mid / (d : ℝ) ^ ((2 : ℝ) / 5) := by rw [hVsq, mul_one_div]
  -- Far-tail bound: for `n / 2 < L' ≤ n`, `x_j ≥ 1/5` for all `j ≥ n/2`, so `FDisc d n L' ≤ C_far / d^2`.
  have hfar : ∑ L' ∈ Finset.univ.filter (fun j : Fin (n + 1) => n / 2 < j.val),
        racahW n L'.val * FDisc d n L' ≤ C_far / (d : ℝ) ^ ((2 : ℝ) / 5) := by
    have hx_ge : ∀ j : Fin (n + 1), n / 2 ≤ j.val → (1 / 5 : ℝ) ≤ racahX n j.val := by
      intro j hj
      unfold racahX
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hjr : ((n : ℝ) - 1) / 2 ≤ (j.val : ℝ) := by
        have : n - 1 ≤ 2 * (n / 2) := by omega
        have : n - 1 ≤ 2 * j.val := by omega
        have : (n : ℝ) - 1 ≤ 2 * (j.val : ℝ) := by
          have h1 : ((n - 1 : ℕ) : ℝ) ≤ 2 * (j.val : ℝ) := by exact_mod_cast this
          have h2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
          linarith
        linarith
      have hn512 : (512 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge512
      nlinarith
    have hF_far : ∀ L' : Fin (n + 1), n / 2 < L'.val → FDisc d n L' ≤ C_far / (d : ℝ) ^ 2 := by
      intro L' hLn
      have hG0_far : G0Disc d n L' ^ 2 ≤ 90000000000 / (d : ℝ) ^ 2 := by
        have h := (step2_G0Disc_bounds hd hn_d2' S L').2.1
        have hx := hx_ge L' (by omega)
        have h1 : |G0Disc d n L'| ≤ 300000 / (d : ℝ) := by
          have h15 : (1 / 5 : ℝ) * |G0Disc d n L'| ≤ 60000 / (d : ℝ) :=
            (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans h
          have h5 : 5 * ((60000 : ℝ) / (d : ℝ)) = 300000 / (d : ℝ) := by ring
          linarith
        rw [← sq_abs]
        calc |G0Disc d n L'| ^ 2 ≤ (300000 / (d : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = 90000000000 / (d : ℝ) ^ 2 := by ring
      have hG1_j : ∀ j : Fin (n + 1), n / 2 ≤ j.val → |G1Disc d n j| ≤ 2500000 / (d : ℝ) ^ 2 := by
        intro j hj
        have h := (step2_G1Disc_bounds hd hn_d2 S j).2.2
        have hx := hx_ge j hj
        have hx2 : (1 / 25 : ℝ) ≤ racahX n j.val ^ 2 := by nlinarith
        have h125 : (1 / 25 : ℝ) * |G1Disc d n j| ≤ 100000 / (d : ℝ) ^ 2 :=
          (mul_le_mul_of_nonneg_right hx2 (abs_nonneg _)).trans h
        have h25 : 25 * ((100000 : ℝ) / (d : ℝ) ^ 2) = 2500000 / (d : ℝ) ^ 2 := by ring
        linarith
      have hGam_far : (((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) * racahGamma n (G1Disc d n) L' ≤
          50000000000000 * (r_max * (K : ℝ) / 4) ^ 2 / (d : ℝ) ^ 2 := by
        have hG_le : racahGamma n (G1Disc d n) L' ≤ (5000000 / (d : ℝ) ^ 2) ^ 2 := by
          unfold racahGamma
          have hL'1 : 1 ≤ L'.val := by omega
          rw [dite_eq_left hL'1, div_le_iff₀ (by positivity)]
          set B := (5000000 / (d : ℝ) ^ 2) ^ 2
          have hB_nn : 0 ≤ B := sq_nonneg _
          have hAm := racahA_le_val (by omega : 1 ≤ n) (by omega : L'.val ≤ n)
          have hdm : (G1Disc d n L' - G1Disc d n ⟨L'.val - 1, by omega⟩) ^ 2 ≤ B := by
            rw [← sq_abs]
            refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
            have h1 := hG1_j L' (by omega)
            have h2 := hG1_j ⟨L'.val - 1, by omega⟩ (by simp; omega)
            have h5m : (2500000 : ℝ) / (d : ℝ) ^ 2 + 2500000 / (d : ℝ) ^ 2 = 5000000 / (d : ℝ) ^ 2 := by ring
            linarith
          have hprev : racahA n L'.val * (G1Disc d n L' - G1Disc d n ⟨L'.val - 1, by omega⟩) ^ 2 ≤
              (L'.val : ℝ) * B := mul_le_mul hAm hdm (sq_nonneg _) (by positivity)
          have hnext : (if h : L'.val + 1 ≤ n then
              racahA n (L'.val + 1) * (G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L') ^ 2 else 0) ≤
              ((L'.val : ℝ) + 1) * B := by
            split_ifs with hp
            · have hAp := racahA_le_val (by omega : 1 ≤ n) hp
              have hdp : (G1Disc d n ⟨L'.val + 1, by omega⟩ - G1Disc d n L') ^ 2 ≤ B := by
                rw [← sq_abs]
                refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
                have h1 := hG1_j ⟨L'.val + 1, by omega⟩ (by simp; omega)
                have h2 := hG1_j L' (by omega)
                have h5m : (2500000 : ℝ) / (d : ℝ) ^ 2 + 2500000 / (d : ℝ) ^ 2 = 5000000 / (d : ℝ) ^ 2 := by ring
                linarith
              have := mul_le_mul hAp hdp (sq_nonneg _) (by positivity)
              simpa [Nat.cast_add, Nat.cast_one] using this
            · positivity
          nlinarith
        have hnn1 : ((n : ℝ) * ((n : ℝ) + 1)) ≤ 2 * (r_max * (K : ℝ) / 4) ^ 2 * (d : ℝ) ^ 4 := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          have h1 : (n : ℝ) * ((n : ℝ) + 1) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
          have h2 : (n : ℝ) ^ 2 ≤ (r_max * (K : ℝ) / 4 * (d : ℝ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ hn_pos.le (by linarith) 2
          nlinarith
        calc (((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) * racahGamma n (G1Disc d n) L'
            ≤ (2 * (r_max * (K : ℝ) / 4) ^ 2 * (d : ℝ) ^ 4 / (d : ℝ) ^ 2) * (5000000 / (d : ℝ) ^ 2) ^ 2 := by
              gcongr
              exact racahGamma_nonneg n (G1Disc d n) L'
          _ = 50000000000000 * (r_max * (K : ℝ) / 4) ^ 2 / (d : ℝ) ^ 2 := by field_simp; ring
      unfold FDisc
      have hsum : (90000000000 : ℝ) / (d : ℝ) ^ 2 + 50000000000000 * (r_max * (K : ℝ) / 4) ^ 2 / (d : ℝ) ^ 2 =
          C_far / (d : ℝ) ^ 2 := by dsimp [C_far]; ring
      linarith
    have hd25_le : (d : ℝ) ^ ((2 : ℝ) / 5) ≤ (d : ℝ) ^ 2 := by
      calc (d : ℝ) ^ ((2 : ℝ) / 5) ≤ (d : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (d : ℝ) ^ 2 := Real.rpow_two _
    calc ∑ L' ∈ Finset.univ.filter (fun j : Fin (n + 1) => n / 2 < j.val),
            racahW n L'.val * FDisc d n L'
        ≤ ∑ L' ∈ Finset.univ.filter (fun j : Fin (n + 1) => n / 2 < j.val),
            racahW n L'.val * (C_far / (d : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun L' hL' => ?_
          exact mul_le_mul_of_nonneg_left (hF_far L' (Finset.mem_filter.mp hL').2) (by unfold racahW; positivity)
      _ = (∑ L' ∈ Finset.univ.filter (fun j : Fin (n + 1) => n / 2 < j.val), racahW n L'.val) * (C_far / (d : ℝ) ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ L' : Fin (n + 1), racahW n L'.val) * (C_far / (d : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => by unfold racahW; positivity)
      _ = C_far / (d : ℝ) ^ 2 := by rw [sum_racahW_eq_one, one_mul]
      _ ≤ C_far / (d : ℝ) ^ ((2 : ℝ) / 5) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hd_pos _) hd25_le
  have hsum_add : C_mid / (d : ℝ) ^ ((2 : ℝ) / 5) + C_far / (d : ℝ) ^ ((2 : ℝ) / 5) =
      (C_mid + C_far) / (d : ℝ) ^ ((2 : ℝ) / 5) := by ring
  linarith

end InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
