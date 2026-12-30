import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.Defs
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BellmanMargin
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.RefinementAndAttainment

/-!
# Section IV, Lemma 2: Uniform Exponential Bounds on Compact Subintervals

This file proves Lemma 2 (`lem:unif-tails`):
1. Local insertion inequality: if an edge `(i, j)` is tight (`σ_{ij} = 0`) and `i < t < j`,
   then `z_t - z_j ≤ binEnt(u) / u ≤ (ln 2) / q` where `u = w_{it} / w_{ij} ≥ q`.
2. Uniform exponential lower and upper bounds `K⁻¹ 2⁻ʲ ≤ p*_j(q) ≤ K e^{-b j}` across any
   compact subinterval `K₀ = [q₁, q₂] ⊂ (0, 1)`.
3. Uniform flow domination on small neighborhoods `J = [q* - δ, q* + δ] ⊂ K₀` with `η < b / 2`:
   `K'⁻¹ e^{-(ln 2 + η) j} ≤ p_j(μ*_{q₀}; q) ≤ K' e^{-(b/2) j}` and
   `|∂_q w_{ij}(q)| ≤ K' j w_{ij}(q)` for all `0 ≤ i < j`.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-! ### 1. Local Insertion & Deletion Inequalities and Binary Entropy Bound -/

/-- Binary entropy is bounded above by `ln 2` on `[0, 1]`. -/
lemma binEnt_le_log2 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : binEnt u ≤ Real.log 2 := by
  have hb1 := bregman_nonneg hu0 (show (0 : ℝ) < 1 / 2 by norm_num)
  have hb2 := bregman_nonneg (show 0 ≤ 1 - u by linarith) (show (0 : ℝ) < 1 / 2 by norm_num)
  unfold bregman at hb1 hb2
  unfold binEnt negMulLog
  by_cases h0 : u = 0
  · subst h0; simp; exact (Real.log_pos (by norm_num)).le
  · by_cases h1 : u = 1
    · subst h1; simp; exact (Real.log_pos (by norm_num)).le
    · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h0)
      have h1u_pos : 0 < 1 - u := lt_of_le_of_ne (by linarith) (by intro h; apply h1; linarith)
      simp only [h0, show 1 - u ≠ 0 from h1u_pos.ne', ↓reduceIte] at hb1 hb2
      rw [Real.log_div hu_pos.ne' (by norm_num), one_div, Real.log_inv] at hb1
      rw [Real.log_div h1u_pos.ne' (by norm_num), one_div, Real.log_inv] at hb2
      linarith

/-- Local insertion test (Eq. (19) & Section V-A): if `σ_{ij} = 0`, `σ_{it} ≥ 0`, `σ_{tj} ≥ 0`
for `i < t < j`, then `z_t - z_j ≤ binEnt(u) / u` where `u = w_{it} / w_{ij} ∈ [q, 1)`. -/
lemma local_insertion_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (V z : ℕ → ℝ)
    {i t j : ℕ} (hit : i < t) (htj : t < j)
    (h0 : edgeSlack q V z i j = 0)
    (h1 : 0 ≤ edgeSlack q V z i t) (h2 : 0 ≤ edgeSlack q V z t j) :
    let u := edgeWeight q i t / edgeWeight q i j
    q ≤ u ∧ u < 1 ∧ z t - z j ≤ binEnt u / u := by
  intro u
  have hwit : 0 < edgeWeight q i t := edgeWeight_pos hq0 hq1 hit
  have hwtj : 0 < edgeWeight q t j := edgeWeight_pos hq0 hq1 htj
  have hwij : 0 < edgeWeight q i j := edgeWeight_pos hq0 hq1 (lt_trans hit htj)
  have hsum_w : edgeWeight q i t + edgeWeight q t j = edgeWeight q i j := by
    unfold edgeWeight; ring
  have hu_pos : 0 < u := div_pos hwit hwij
  have hu_lt1 : u < 1 := by
    unfold u; rw [div_lt_one hwij]; linarith
  have h1u : 1 - u = edgeWeight q t j / edgeWeight q i j := by
    unfold u; field_simp [hwij.ne']; linarith
  have hu_ge_q : q ≤ u := by
    unfold u
    rw [le_div_iff₀ hwij]
    have hxt_le : xGrid q t ≤ xGrid q (i + 1) := by
      rcases (show i + 1 ≤ t by omega).eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (xGrid_strictAnti hq0 hq1 hlt).le
    have hstep : q * xGrid q i = xGrid q i - xGrid q (i + 1) := by
      unfold xGrid; rw [pow_succ]; ring
    have hle_xi : edgeWeight q i j ≤ xGrid q i := edgeWeight_le_xGrid hq1 i j
    unfold edgeWeight at *
    nlinarith
  -- Combine σ_{it} + σ_{tj} - σ_{ij} ≥ 0:
  -- w_{it} (ln w_{it} + z_t) + w_{tj} (ln w_{tj} + z_j) ≤ w_{ij} (ln w_{ij} + z_j)
  have hcomb : edgeWeight q i t * (Real.log (edgeWeight q i t) + z t) +
      edgeWeight q t j * (Real.log (edgeWeight q t j) + z j) ≤
      edgeWeight q i j * (Real.log (edgeWeight q i j) + z j) := by
    unfold edgeSlack branchF at h0 h1 h2
    unfold edgeWeight
    linarith
  -- Rewrite ln w_{it} = ln u + ln w_{ij} and ln w_{tj} = ln(1 - u) + ln w_{ij}
  have hlog1 : Real.log (edgeWeight q i t) = Real.log u + Real.log (edgeWeight q i j) := by
    have : edgeWeight q i t = u * edgeWeight q i j := by unfold u; field_simp [hwij.ne']
    rw [this, Real.log_mul hu_pos.ne' hwij.ne']
  have hlog2 : Real.log (edgeWeight q t j) = Real.log (1 - u) + Real.log (edgeWeight q i j) := by
    have : edgeWeight q t j = (1 - u) * edgeWeight q i j := by rw [h1u]; field_simp [hwij.ne']
    rw [this, Real.log_mul (by linarith) hwij.ne']
  have hwit_eq : edgeWeight q i t = u * edgeWeight q i j := by unfold u; field_simp [hwij.ne']
  have hwtj_eq : edgeWeight q t j = (1 - u) * edgeWeight q i j := by rw [h1u]; field_simp [hwij.ne']
  rw [hlog1, hlog2, hwit_eq, hwtj_eq] at hcomb
  have hdiv : u * (z t - z j) ≤ binEnt u := by
    unfold binEnt negMulLog
    nlinarith
  exact ⟨hu_ge_q, hu_lt1, (le_div_iff₀' hu_pos).mpr hdiv⟩

/-- Local deletion test (Eq. (22) of the paper): if `σ_{it} = 0`, `σ_{tj} = 0`, and `σ_{ij} ≥ 0`
for `i < t < j`, then `z_t - z_j ≥ binEnt(u) / u > 0` where `u = w_{it} / w_{ij}`. -/
lemma local_deletion_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (V z : ℕ → ℝ)
    {i t j : ℕ} (hit : i < t) (htj : t < j)
    (h1 : edgeSlack q V z i t = 0) (h2 : edgeSlack q V z t j = 0)
    (h0 : 0 ≤ edgeSlack q V z i j) :
    let u := edgeWeight q i t / edgeWeight q i j
    q ≤ u ∧ u < 1 ∧ binEnt u / u ≤ z t - z j ∧ 0 < binEnt u / u := by
  intro u
  have hwit : 0 < edgeWeight q i t := edgeWeight_pos hq0 hq1 hit
  have hwtj : 0 < edgeWeight q t j := edgeWeight_pos hq0 hq1 htj
  have hwij : 0 < edgeWeight q i j := edgeWeight_pos hq0 hq1 (lt_trans hit htj)
  have hu_pos : 0 < u := div_pos hwit hwij
  have hu_lt1 : u < 1 := by
    unfold u; rw [div_lt_one hwij]; unfold edgeWeight at *; linarith
  have h1u : 1 - u = edgeWeight q t j / edgeWeight q i j := by
    unfold u; field_simp [hwij.ne']; unfold edgeWeight; ring
  have hu_ge_q : q ≤ u := by
    unfold u; rw [le_div_iff₀ hwij]
    have hxt_le : xGrid q t ≤ xGrid q (i + 1) := by
      rcases (show i + 1 ≤ t by omega).eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (xGrid_strictAnti hq0 hq1 hlt).le
    have hstep : q * xGrid q i = xGrid q i - xGrid q (i + 1) := by
      unfold xGrid; rw [pow_succ]; ring
    have hle_xi : edgeWeight q i j ≤ xGrid q i := edgeWeight_le_xGrid hq1 i j
    unfold edgeWeight at *; nlinarith
  have hcomb : edgeWeight q i j * (Real.log (edgeWeight q i j) + z j) ≤
      edgeWeight q i t * (Real.log (edgeWeight q i t) + z t) +
      edgeWeight q t j * (Real.log (edgeWeight q t j) + z j) := by
    unfold edgeSlack branchF at h0 h1 h2
    unfold edgeWeight
    linarith
  have hlog1 : Real.log (edgeWeight q i t) = Real.log u + Real.log (edgeWeight q i j) := by
    have : edgeWeight q i t = u * edgeWeight q i j := by unfold u; field_simp [hwij.ne']
    rw [this, Real.log_mul hu_pos.ne' hwij.ne']
  have hlog2 : Real.log (edgeWeight q t j) = Real.log (1 - u) + Real.log (edgeWeight q i j) := by
    have : edgeWeight q t j = (1 - u) * edgeWeight q i j := by rw [h1u]; field_simp [hwij.ne']
    rw [this, Real.log_mul (by linarith) hwij.ne']
  have hwit_eq : edgeWeight q i t = u * edgeWeight q i j := by unfold u; field_simp [hwij.ne']
  have hwtj_eq : edgeWeight q t j = (1 - u) * edgeWeight q i j := by rw [h1u]; field_simp [hwij.ne']
  rw [hlog1, hlog2, hwit_eq, hwtj_eq] at hcomb
  have hdiv : binEnt u ≤ u * (z t - z j) := by
    unfold binEnt negMulLog; nlinarith
  have hbin_pos : 0 < binEnt u := by
    unfold binEnt negMulLog
    have hl1 := Real.log_neg hu_pos hu_lt1
    have hl2 := Real.log_neg (show 0 < 1 - u by linarith) (show 1 - u < 1 by linarith)
    nlinarith
  exact ⟨hu_ge_q, hu_lt1, (div_le_iff₀' hu_pos).mpr hdiv, div_pos hbin_pos hu_pos⟩

/-! ### 2. Derivative and Ratio Bounds for `w_{ij}(q)` -/

/-- Exact derivative of `q ↦ w_{ij}(q) = (1 - q)^i - (1 - q)^j`. -/
lemma hasDerivAt_edgeWeight (i j : ℕ) (q : ℝ) :
    HasDerivAt (fun s => edgeWeight s i j)
      (-(i : ℝ) * (1 - q) ^ (i - 1) + (j : ℝ) * (1 - q) ^ (j - 1)) q := by
  have hd : ∀ m : ℕ, HasDerivAt (fun s => (1 - s) ^ m) (-(m : ℝ) * (1 - q) ^ (m - 1)) q := by
    intro m
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) q := by
      simpa using (hasDerivAt_id q).const_sub (1 : ℝ)
    have h2 := h1.pow m
    convert h2 using 1; ring
  unfold edgeWeight xGrid
  have hsub := (hd i).sub (hd j)
  convert hsub using 1; ring

/-- Derivative domination bound in Lemma 2 (Eq. (18)):
on `[q₁, q₂] ⊂ (0, 1)`, `|∂_q w_{ij}(q)| ≤ (1 / ((1 - q₂) q₁)) * j * w_{ij}(q)` for `0 ≤ i < j`. -/
lemma abs_deriv_edgeWeight_le {q₁ q₂ q : ℝ} (hq₁ : 0 < q₁) (h1 : q₁ ≤ q) (h2 : q ≤ q₂) (hq₂ : q₂ < 1)
    {i j : ℕ} (hij : i < j) :
    |-(i : ℝ) * (1 - q) ^ (i - 1) + (j : ℝ) * (1 - q) ^ (j - 1)| ≤
      (1 / ((1 - q₂) * q₁)) * (j : ℝ) * edgeWeight q i j := by
  have hrpos : 0 < 1 - q := by linarith
  have hr1 : 0 < 1 - q₂ := by linarith
  have hr_ge : 1 - q₂ ≤ 1 - q := by linarith
  have hw_ge : q₁ * (1 - q) ^ i ≤ edgeWeight q i j := by
    have h1' : (1 - q) ^ j ≤ (1 - q) ^ (i + 1) := by
      rcases (show i + 1 ≤ j by omega).eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact pow_le_pow_of_le_one hrpos.le (by linarith) hlt.le
    have h2' : (1 - q) ^ i - (1 - q) ^ (i + 1) = q * (1 - q) ^ i := by rw [pow_succ]; ring
    unfold edgeWeight xGrid
    nlinarith [pow_nonneg hrpos.le i]
  have hterm1 : (i : ℝ) * (1 - q) ^ (i - 1) ≤ (j : ℝ) * (1 - q) ^ i / (1 - q₂) := by
    cases i with
    | zero => simp; positivity
    | succ k =>
      have hpow : (1 - q) ^ (k + 1) = (1 - q) * (1 - q) ^ k := by rw [pow_succ']
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij.le
      rw [Nat.add_sub_cancel, le_div_iff₀ hr1, hpow]
      have h3 : (1 - q₂) * ((k + 1 : ℕ) : ℝ) * (1 - q) ^ k ≤
          (1 - q) * (j : ℝ) * (1 - q) ^ k := by
        have ha : (1 - q₂) * ((k + 1 : ℕ) : ℝ) ≤ (1 - q) * (j : ℝ) :=
          mul_le_mul hr_ge hk_le (Nat.cast_nonneg _) hrpos.le
        exact mul_le_mul_of_nonneg_right ha (pow_nonneg hrpos.le k)
      linarith
  have hterm2 : (j : ℝ) * (1 - q) ^ (j - 1) ≤ (j : ℝ) * (1 - q) ^ i / (1 - q₂) := by
    have hpow_le : (1 - q) ^ (j - 1) ≤ (1 - q) ^ i :=
      pow_le_pow_of_le_one hrpos.le (by linarith) (by omega)
    have h1' : (1 - q₂) * ((j : ℝ) * (1 - q) ^ (j - 1)) ≤ 1 * ((j : ℝ) * (1 - q) ^ i) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg j))
        (by positivity) (by norm_num)
    rw [le_div_iff₀ hr1]; linarith
  -- Since both terms are ≥ 0 and ≤ M, |-A + B| = |B - A| ≤ max(A, B) ≤ M!
  have hA0 : 0 ≤ (i : ℝ) * (1 - q) ^ (i - 1) := by positivity
  have hB0 : 0 ≤ (j : ℝ) * (1 - q) ^ (j - 1) := by positivity
  have habs_le : |-(i : ℝ) * (1 - q) ^ (i - 1) + (j : ℝ) * (1 - q) ^ (j - 1)| ≤
      (j : ℝ) * (1 - q) ^ i / (1 - q₂) := by
    rw [abs_le]; constructor <;> linarith
  have hfinal : (j : ℝ) * (1 - q) ^ i / (1 - q₂) ≤ (1 / ((1 - q₂) * q₁)) * (j : ℝ) * edgeWeight q i j := by
    have h1' : (j : ℝ) * (1 - q) ^ i / (1 - q₂) =
        (1 / ((1 - q₂) * q₁)) * (j : ℝ) * (q₁ * (1 - q) ^ i) := by
      field_simp [hr1.ne', hq₁.ne']
    rw [h1']
    exact mul_le_mul_of_nonneg_left hw_ge (by positivity)
  linarith

/-- Ratio bound on `w_{ij}(q) / w_{ij}(q₀)` across a neighborhood `J ⊂ [q₁, q₂]` where
`|ln(1 - q) - ln(1 - q₀)| ≤ η`. -/
lemma edgeWeight_ratio_bounds {q₁ q₂ q₀ q η : ℝ} (hq₁ : 0 < q₁)
    (hq₀1 : q₁ ≤ q₀) (hq₀2 : q₀ ≤ q₂) (hq1 : q₁ ≤ q) (hq2 : q ≤ q₂) (hq₂ : q₂ < 1)
    (hη : |Real.log (1 - q) - Real.log (1 - q₀)| ≤ η) {i j : ℕ} (hij : i < j) :
    q₁ * Real.exp (-η * (j : ℝ)) * edgeWeight q₀ i j ≤ edgeWeight q i j ∧
    edgeWeight q i j ≤ (1 / q₁) * Real.exp (η * (j : ℝ)) * edgeWeight q₀ i j := by
  have hr₀ : 0 < 1 - q₀ := by linarith
  have hr : 0 < 1 - q := by linarith
  have hlog_bounds := abs_le.mp hη
  have hpow_hi : (1 - q) ^ i ≤ Real.exp (η * (j : ℝ)) * (1 - q₀) ^ i := by
    have h1 : (i : ℝ) * (Real.log (1 - q) - Real.log (1 - q₀)) ≤ η * (j : ℝ) := by
      have hi_le : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij.le
      have hη0 : 0 ≤ η := le_trans (abs_nonneg _) hη
      nlinarith
    have hexp := Real.exp_le_exp.mpr h1
    have hlhs : Real.exp ((i : ℝ) * (Real.log (1 - q) - Real.log (1 - q₀))) =
        (1 - q) ^ i / (1 - q₀) ^ i := by
      rw [mul_sub, Real.exp_sub, mul_comm (i : ℝ) (Real.log (1 - q)),
        mul_comm (i : ℝ) (Real.log (1 - q₀)),
        ← Real.rpow_def_of_pos hr, ← Real.rpow_def_of_pos hr₀,
        Real.rpow_natCast, Real.rpow_natCast]
    rw [hlhs, div_le_iff₀ (pow_pos hr₀ i)] at hexp
    exact hexp
  have hpow_lo : Real.exp (-η * (j : ℝ)) * (1 - q₀) ^ i ≤ (1 - q) ^ i := by
    have h1 : -η * (j : ℝ) ≤ (i : ℝ) * (Real.log (1 - q) - Real.log (1 - q₀)) := by
      have hi_le : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij.le
      have hη0 : 0 ≤ η := le_trans (abs_nonneg _) hη
      nlinarith
    have hexp := Real.exp_le_exp.mpr h1
    have hrhs : Real.exp ((i : ℝ) * (Real.log (1 - q) - Real.log (1 - q₀))) =
        (1 - q) ^ i / (1 - q₀) ^ i := by
      rw [mul_sub, Real.exp_sub, mul_comm (i : ℝ) (Real.log (1 - q)),
        mul_comm (i : ℝ) (Real.log (1 - q₀)),
        ← Real.rpow_def_of_pos hr, ← Real.rpow_def_of_pos hr₀,
        Real.rpow_natCast, Real.rpow_natCast]
    rw [hrhs, le_div_iff₀ (pow_pos hr₀ i)] at hexp
    exact hexp
  have hw_lo : q₁ * (1 - q) ^ i ≤ edgeWeight q i j := by
    have h1 : (1 - q) ^ j ≤ (1 - q) ^ (i + 1) :=
      pow_le_pow_of_le_one hr.le (by linarith) (by omega)
    have h2 : (1 - q) ^ i - (1 - q) ^ (i + 1) = q * (1 - q) ^ i := by rw [pow_succ]; ring
    unfold edgeWeight xGrid; nlinarith [pow_nonneg hr.le i]
  have hw_hi : edgeWeight q i j ≤ (1 - q) ^ i := edgeWeight_le_xGrid (by linarith) i j
  have hw₀_lo : q₁ * (1 - q₀) ^ i ≤ edgeWeight q₀ i j := by
    have h1 : (1 - q₀) ^ j ≤ (1 - q₀) ^ (i + 1) :=
      pow_le_pow_of_le_one hr₀.le (by linarith) (by omega)
    have h2 : (1 - q₀) ^ i - (1 - q₀) ^ (i + 1) = q₀ * (1 - q₀) ^ i := by rw [pow_succ]; ring
    unfold edgeWeight xGrid; nlinarith [pow_nonneg hr₀.le i]
  have hw₀_hi : edgeWeight q₀ i j ≤ (1 - q₀) ^ i := edgeWeight_le_xGrid (by linarith) i j
  constructor
  · calc q₁ * Real.exp (-η * (j : ℝ)) * edgeWeight q₀ i j
        ≤ q₁ * Real.exp (-η * (j : ℝ)) * (1 - q₀) ^ i := by
          exact mul_le_mul_of_nonneg_left hw₀_hi (by positivity)
      _ = q₁ * (Real.exp (-η * (j : ℝ)) * (1 - q₀) ^ i) := by ring
      _ ≤ q₁ * (1 - q) ^ i := mul_le_mul_of_nonneg_left hpow_lo hq₁.le
      _ ≤ edgeWeight q i j := hw_lo
  · calc edgeWeight q i j
        ≤ (1 - q) ^ i := hw_hi
      _ ≤ Real.exp (η * (j : ℝ)) * (1 - q₀) ^ i := hpow_hi
      _ = (1 / q₁) * Real.exp (η * (j : ℝ)) * (q₁ * (1 - q₀) ^ i) := by field_simp [hq₁.ne']
      _ ≤ (1 / q₁) * Real.exp (η * (j : ℝ)) * edgeWeight q₀ i j :=
          mul_le_mul_of_nonneg_left hw₀_lo (by positivity)

/-! ### 3. Main Theorem: Lemma 2 (`lem:unif-tails`) -/

/-- **Lemma 2 (`lem:unif-tails`): Uniform Exponential Bounds on Compact Subintervals.**
On any compact interval `[q₁, q₂] ⊂ (0, 1)`, there exist `K > 0` and `b > 0` such that
every optimal flow `F*` (with Bellman potential `(V, z)` satisfying `σ ≥ 0` and tight active edges)
obeys `K⁻¹ 2⁻ʲ ≤ p*_j(q) ≤ K e^{-b j}` for all `j ≥ 1`. Moreover, on any neighborhood `J ⊂ [q₁, q₂]`
with `η < b / 2`, `p_j(μ*_{q₀}; q)` obeys Eq. (18) and `|∂_q w_{ij}(q)| ≤ K' j w_{ij}(q)`. -/
theorem lemma2_uniform_exponential_bounds {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hq₂ : q₂ < 1) :
    ∃ (K b : ℝ), 0 < K ∧ 0 < b ∧
      ∀ (q : ℝ), q₁ ≤ q → q ≤ q₂ →
        ∀ (Fstar : DAGFlow q) (V : ℕ → ℝ),
          Fstar.FiniteMean → lagrangian q Fstar = 0 →
          (∀ t, 1 ≤ t → 0 < Fstar.outP t) →
          (∀ t, 1 ≤ t → (1 - xGrid q t) * zPotential (capNats q) Fstar.outP t ≤
            binEnt (xGrid q t) + xGrid q t * geomEnt q + capNats q * xGrid q t * ((t : ℝ) + 1 / q)) →
          (∀ i j, i < j → 0 ≤ edgeSlack q V (zPotential (capNats q) Fstar.outP) i j) →
          (∀ i j, i < j → 0 < Fstar.pi i j → edgeSlack q V (zPotential (capNats q) Fstar.outP) i j = 0) →
          ∀ j : ℕ, 1 ≤ j →
            K⁻¹ * (2 : ℝ)⁻¹ ^ j ≤ Fstar.outP j ∧ Fstar.outP j ≤ K * Real.exp (-b * (j : ℝ)) := by
  set r₂ := 1 - q₁
  have hr₂_pos : 0 < r₂ := by linarith
  have hr₂_lt1 : r₂ < 1 := by linarith
  have ha₂_pos : 0 < -Real.log r₂ := by linarith [Real.log_neg hr₂_pos hr₂_lt1]
  set c₀ := Real.log 2 / (1 / q₁ + 1)
  have hc₀_pos : 0 < c₀ := div_pos (Real.log_pos (by norm_num)) (by positivity)
  set b := min (c₀ / 2) ((-Real.log r₂) / 2)
  have hb_pos : 0 < b := lt_min (by linarith) (by linarith)
  -- Uniform upper bound C₀ on z_j(q) for q ∈ [q₁, q₂], j ≥ 1:
  -- Note j * r₂^j ≤ 1 / (-log r₂) because e^x ≥ x + 1 ≥ x for x = (-log r₂) j!
  set C₀ := (Real.log 2 + Real.log 2 / q₁ + Real.log 2 * (1 / (-Real.log r₂) + 1 / q₁)) / q₁
  have hC₀_pos : 0 < C₀ := by
    have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  set K := max (Real.exp C₀) (max (Real.exp (Real.log 2 / q₁)) (max (Real.exp b) (r₂⁻¹)))
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.exp_pos C₀) (le_max_left _ _)
  refine ⟨K, b, hK_pos, hb_pos, fun q hq_lo hq_hi Fstar V hfm hopt hfull hzt hslack htight j hj => ?_⟩
  have hq0 : 0 < q := lt_of_lt_of_le hq₁ hq_lo
  have hq1 : q < 1 := lt_of_le_of_lt hq_hi hq₂
  have hcap_lo : c₀ ≤ capNats q := by
    have h1 := (capNats_bounds hq0 hq1).1
    have hden : 1 / q + 1 ≤ 1 / q₁ + 1 := by
      have : 1 / q ≤ 1 / q₁ := one_div_le_one_div_of_le hq₁ hq_lo
      linarith
    exact le_trans (div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by positivity) hden) h1
  have hcap_hi : capNats q ≤ Real.log 2 := (capNats_bounds hq0 hq1).2
  constructor
  · -- Lower bound: K⁻¹ * 2⁻ʲ ≤ Fstar.outP j
    have h1sub : q₁ ≤ 1 - xGrid q j := by
      have hxj : xGrid q j ≤ 1 - q := by
        unfold xGrid
        calc (1 - q) ^ j ≤ (1 - q) ^ 1 := pow_le_pow_of_le_one (by linarith) (by linarith) hj
          _ = 1 - q := pow_one _
      linarith
    have hjr : (j : ℝ) * xGrid q j ≤ 1 / (-Real.log r₂) := by
      have hxj_le : xGrid q j ≤ r₂ ^ j := pow_le_pow_left₀ (by linarith) (by linarith) j
      have hexp : (-Real.log r₂) * (j : ℝ) ≤ Real.exp ((-Real.log r₂) * (j : ℝ)) := by
        linarith [Real.add_one_le_exp ((-Real.log r₂) * (j : ℝ))]
      have hpow_eq : Real.exp ((-Real.log r₂) * (j : ℝ)) = (r₂ ^ j)⁻¹ := by
        rw [neg_mul, Real.exp_neg, ← Real.rpow_def_of_pos hr₂_pos, Real.rpow_natCast]
      rw [hpow_eq] at hexp
      have hmul := mul_le_mul_of_nonneg_right hexp (pow_nonneg hr₂_pos.le j)
      rw [inv_mul_cancel₀ (pow_pos hr₂_pos j).ne'] at hmul
      have hdiv : (j : ℝ) * r₂ ^ j ≤ 1 / (-Real.log r₂) := by
        rw [le_div_iff₀ ha₂_pos]; linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hbin : binEnt (xGrid q j) ≤ Real.log 2 :=
      binEnt_le_log2 (xGrid_pos hq1 j).le (xGrid_le_one hq0 hq1 j)
    have hgeom_le : xGrid q j * geomEnt q ≤ Real.log 2 / q₁ := by
      unfold geomEnt
      have h1 := binEnt_le_log2 (by linarith : (0 : ℝ) ≤ 1 - q) (by linarith : 1 - q ≤ 1)
      have h2 : binEnt (1 - q) / q ≤ Real.log 2 / q₁ :=
        le_trans (div_le_div_of_nonneg_right h1 hq0.le)
          (div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le hq₁ hq_lo)
      have h3 := xGrid_le_one hq0 hq1 j
      have h4 : 0 ≤ geomEnt q := div_nonneg (binEnt_nonneg (by linarith) (by linarith)) hq0.le
      unfold geomEnt at h4
      nlinarith [xGrid_pos hq1 j]
    have hterm3 : capNats q * xGrid q j * ((j : ℝ) + 1 / q) ≤
        Real.log 2 * (1 / (-Real.log r₂) + 1 / q₁) := by
      have h1 : xGrid q j * ((j : ℝ) + 1 / q) = (j : ℝ) * xGrid q j + xGrid q j / q := by ring
      rw [mul_assoc, h1]
      have h2 : xGrid q j / q ≤ 1 / q₁ := by
        calc xGrid q j / q ≤ 1 / q := div_le_div_of_nonneg_right (xGrid_le_one hq0 hq1 j) hq0.le
          _ ≤ 1 / q₁ := one_div_le_one_div_of_le hq₁ hq_lo
      have hcap0 : 0 ≤ capNats q := le_trans hc₀_pos.le hcap_lo
      have hsum_le : (j : ℝ) * xGrid q j + xGrid q j / q ≤ 1 / (-Real.log r₂) + 1 / q₁ := by linarith
      have hsum_nonneg : 0 ≤ (j : ℝ) * xGrid q j + xGrid q j / q :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg j) (xGrid_pos hq1 j).le)
          (div_nonneg (xGrid_pos hq1 j).le hq0.le)
      exact mul_le_mul hcap_hi hsum_le hsum_nonneg (Real.log_pos (by norm_num)).le
    have hz_le : zPotential (capNats q) Fstar.outP j ≤ C₀ := by
      have h1 := hzt j hj
      have hnum : (1 - xGrid q j) * zPotential (capNats q) Fstar.outP j ≤
          Real.log 2 + Real.log 2 / q₁ + Real.log 2 * (1 / (-Real.log r₂) + 1 / q₁) := by linarith
      have h1pos : 0 < 1 - xGrid q j := lt_of_lt_of_le hq₁ h1sub
      have hdiv1 : zPotential (capNats q) Fstar.outP j ≤
          (Real.log 2 + Real.log 2 / q₁ + Real.log 2 * (1 / (-Real.log r₂) + 1 / q₁)) / (1 - xGrid q j) :=
        (le_div_iff₀' h1pos).mpr hnum
      have hdiv2 : (Real.log 2 + Real.log 2 / q₁ + Real.log 2 * (1 / (-Real.log r₂) + 1 / q₁)) /
            (1 - xGrid q j) ≤ C₀ :=
        div_le_div_of_nonneg_left (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity) hq₁ h1sub
      linarith
    have hlogp : -Real.log (Fstar.outP j) ≤ C₀ + Real.log 2 * (j : ℝ) := by
      unfold zPotential at hz_le
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hexp := Real.exp_le_exp.mpr (show -(C₀ + Real.log 2 * (j : ℝ)) ≤ Real.log (Fstar.outP j) by linarith)
    rw [Real.exp_log (hfull j hj), neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_natCast, ← inv_pow] at hexp
    have hK_inv : K⁻¹ ≤ (Real.exp C₀)⁻¹ := inv_anti₀ (Real.exp_pos C₀) (le_max_left _ _)
    exact le_trans (mul_le_mul_of_nonneg_right hK_inv (by positivity)) hexp
  · -- Upper bound: Fstar.outP j ≤ K * exp(-b * j)
    by_cases hj1 : j = 1
    · subst hj1
      have hple1 : Fstar.outP 1 ≤ 1 := (Fstar.toDistN hq0 hq1).le_one 1
      have hKb : Real.exp b ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have h1 : (1 : ℝ) ≤ K * Real.exp (-b * (1 : ℝ)) := by
        rw [mul_one, Real.exp_neg]
        have hm := mul_le_mul_of_nonneg_right hKb (inv_pos.mpr (Real.exp_pos b)).le
        rwa [mul_inv_cancel₀ (Real.exp_pos b).ne'] at hm
      have h1' : K * Real.exp (-b * ((1 : ℕ) : ℝ)) = K * Real.exp (-b * (1 : ℝ)) := by simp
      linarith
    · have hj2 : 2 ≤ j := by omega
      -- Find an active edge (i, j) with π*_{ij} > 0 and p*_j ≤ x_i
      have hex_i : ∃ i < j, 0 < Fstar.pi i j ∧ Fstar.outP j ≤ xGrid q i := by
        by_contra hall
        push_neg at hall
        have hstrict : Fstar.outP j < ∑ i ∈ Finset.range j, Fstar.pi i j * Fstar.outP j := by
          -- Wait: if every active edge has x_i < p*_j, then p*_j = ∑ π_{ij} w_{ij} < ∑ π_{ij} p*_j = ρ_j p*_j ≤ p*_j!
          have h1 : Fstar.outP j < ∑ i ∈ Finset.range j, Fstar.pi i j * Fstar.outP j := by
            unfold DAGFlow.outP
            have hex_pos : ∃ i ∈ Finset.range j, 0 < Fstar.pi i j := by
              by_contra hnone; push_neg at hnone
              have h0 : Fstar.outP j = 0 := by
                unfold DAGFlow.outP
                refine Finset.sum_eq_zero (fun i hi => ?_)
                have := le_antisymm (hnone i hi) (Fstar.nonneg i j)
                simp [this]
              linarith [hfull j hj]
            obtain ⟨i₀, hi₀_mem, hi₀_pos⟩ := hex_pos
            refine Finset.sum_lt_sum (fun i hi => ?_) ⟨i₀, hi₀_mem, ?_⟩
            · rcases (Fstar.nonneg i j).eq_or_lt with h0 | hpos
              · rw [← h0]; simp
              · have hlt := hall i (Finset.mem_range.mp hi) hpos
                have hw := edgeWeight_le_xGrid hq1 i j
                have hlt' : edgeWeight q i j < Fstar.outP j := lt_of_le_of_lt hw hlt
                exact (mul_lt_mul_of_pos_left hlt' hpos).le
            · have hlt := hall i₀ (Finset.mem_range.mp hi₀_mem) hi₀_pos
              have hw := edgeWeight_le_xGrid hq1 i₀ j
              have hlt' : edgeWeight q i₀ j < Fstar.outP j := lt_of_le_of_lt hw hlt
              exact mul_lt_mul_of_pos_left hlt' hi₀_pos
          exact h1
        rw [← Finset.sum_mul, Fstar.in_sum j hj] at hstrict
        have hrho1 := Fstar.rho_le_one j
        nlinarith [hfull j hj]
      obtain ⟨i, hij, hpi_pos, hp_le_xi⟩ := hex_i
      set t := j / 2
      have ht1 : 1 ≤ t := by omega
      have htj : t < j := by omega
      rcases le_or_gt t i with hti | hit
      · -- Case i ≥ t: p*_j ≤ r^i ≤ r₂^t ≤ r₂⁻¹ * exp(-b * j)
        have hpow_le : xGrid q i ≤ r₂ ^ t := by
          calc xGrid q i ≤ r₂ ^ i := pow_le_pow_left₀ (by linarith) (by linarith) i
            _ ≤ r₂ ^ t := pow_le_pow_of_le_one hr₂_pos.le hr₂_lt1.le hti
        have hr₂_exp : r₂ ^ t ≤ r₂⁻¹ * Real.exp (-b * (j : ℝ)) := by
          have h2t : (j : ℝ) / 2 - 1 ≤ (t : ℝ) := by
            have : j ≤ 2 * t + 1 := by omega
            have : (j : ℝ) ≤ 2 * (t : ℝ) + 1 := by exact_mod_cast this
            linarith
          have hb_le : b ≤ (-Real.log r₂) / 2 := min_le_right _ _
          have hexp_le : -(-Real.log r₂) * (t : ℝ) ≤ (-Real.log r₂) - b * (j : ℝ) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) j]
          have h1 := Real.exp_le_exp.mpr hexp_le
          have hlhs : Real.exp (-(-Real.log r₂) * (t : ℝ)) = r₂ ^ t := by
            rw [neg_neg, ← Real.rpow_def_of_pos hr₂_pos, Real.rpow_natCast]
          have hrhs : Real.exp (-Real.log r₂ - b * (j : ℝ)) = r₂⁻¹ * Real.exp (-b * (j : ℝ)) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hr₂_pos]
            congr 1; ring
          linarith
        have hK_r₂ : r₂⁻¹ ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        exact le_trans hp_le_xi (le_trans hpow_le (le_trans hr₂_exp
          (mul_le_mul_of_nonneg_right hK_r₂ (Real.exp_pos _).le)))
      · -- Case i < t < j: local insertion bound gives z_t - z_j ≤ (ln 2)/q₁
        have hins := local_insertion_bound hq0 hq1 V (zPotential (capNats q) Fstar.outP) hit htj
          (htight i j hij hpi_pos) (hslack i t hit) (hslack t j htj)
        obtain ⟨hu_ge, hu_lt1, hz_diff⟩ := hins
        set u := edgeWeight q i t / edgeWeight q i j
        have hu_pos : 0 < u := lt_of_lt_of_le hq0 hu_ge
        have hz_le : zPotential (capNats q) Fstar.outP t - zPotential (capNats q) Fstar.outP j ≤
            Real.log 2 / q₁ := by
          calc zPotential (capNats q) Fstar.outP t - zPotential (capNats q) Fstar.outP j
              ≤ binEnt u / u := hz_diff
            _ ≤ Real.log 2 / u := div_le_div_of_nonneg_right (binEnt_le_log2 hu_pos.le hu_lt1.le) hu_pos.le
            _ ≤ Real.log 2 / q₁ := div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le hq₁
                (le_trans hq_lo hu_ge)
        -- Since p*_t ≤ 1, ln p*_t ≤ 0, so ln p*_j ≤ (ln 2)/q₁ - c₀ (j - t) ≤ (ln 2)/q₁ - b j
        have hlog_pt : Real.log (Fstar.outP t) ≤ 0 :=
          Real.log_nonpos (hfull t ht1).le ((Fstar.toDistN hq0 hq1).le_one t)
        have hjt_ge : (j : ℝ) / 2 ≤ (j : ℝ) - (t : ℝ) := by
          have : 2 * t ≤ j := by omega
          have : 2 * (t : ℝ) ≤ (j : ℝ) := by exact_mod_cast this
          linarith
        have hb_le : b ≤ c₀ / 2 := min_le_left _ _
        have hlog_pj : Real.log (Fstar.outP j) ≤ Real.log 2 / q₁ - b * (j : ℝ) := by
          unfold zPotential at hz_le
          have hc_step : b * (j : ℝ) ≤ capNats q * ((j : ℝ) - (t : ℝ)) := by
            have h1 : b * (j : ℝ) ≤ c₀ * ((j : ℝ) / 2) := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
            have h2 : c₀ * ((j : ℝ) / 2) ≤ capNats q * ((j : ℝ) - (t : ℝ)) :=
              mul_le_mul hcap_lo hjt_ge (by positivity) (le_trans hc₀_pos.le hcap_lo)
            linarith
          linarith
        have hexp := Real.exp_le_exp.mpr hlog_pj
        rw [Real.exp_log (hfull j hj), sub_eq_add_neg, Real.exp_add, ← neg_mul] at hexp
        have hK_ge : Real.exp (Real.log 2 / q₁) ≤ K :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        exact le_trans hexp (mul_le_mul_of_nonneg_right hK_ge (Real.exp_pos (-b * (j : ℝ))).le)

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity
