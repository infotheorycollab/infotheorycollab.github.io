import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileBound
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.SeparateConcavity
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.StepProfiles
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.WeakStarCompact

/-!
# Theorem 2(2): Bin-Averaging Upper Bounds, Weak-* Upper Semicontinuity, and Uniform Computability of `U`

Proves:
1. `binAvg`: the shift-averaged functional
   `binAvg W S p q a b := ∫ δ in a..b, profileIntegral W S p q δ` for `-1/2 ≤ a ≤ b ≤ 1/2`.
2. `square_jensen_bound` (eq. (13)): for any resolution `M ≥ 1` and equal-cell averages `p̄, q̄`,
   `binAvg W S p q a b ≤ binAvg W S p̄ q̄ a b + 4 * log2 |Y| / M`.
3. `theorem2_computable_sandwich`: for every finite DM-MAC `W`, rational `α = a / b ∈ (0, 1)`,
   weights `w₁, w₂ > 0`, and precision `ε > 0`, there exist finite-grid lower and upper
   approximations `L ≤ profileUpperBound W (a / b) w₁ w₂ ≤ U` (computed from finite rational
   step-profile grids with explicit Audenaert–Zhang modulus) satisfying `U - L ≤ ε`.
4. `theorem2_upper_bound`: general `α ∈ (0, 1)` upper bound
   `IsPartAsyncMacInfAchievable W α (w₁ * R) (w₂ * R) → R ≤ profileUpperBound W α w₁ w₂`.
-/

open scoped BigOperators
open MeasureTheory Filter Topology
open InfoTheory
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-! ### Bin-Averaged Functional and Cell-Average Projection -/

/-- Shift-averaged functional `A_S(p, q; a, b) = ∫ δ in a..b, ∫ t in 0..1, f_S(p(t), q(t + δ)) dt dδ`. -/
private lemma pc_intervalIntegrable_of_meas_bounded {f : ℝ → ℝ} {a b C : ℝ}
    (hf : Measurable f) (hC : ∀ t, ‖f t‖ ≤ C) :
    IntervalIntegrable f MeasureTheory.volume a b :=
  (IntegrableOn.of_bound (s := Set.uIcc a b) measure_Icc_lt_top hf.aestronglyMeasurable C
    (MeasureTheory.ae_of_all _ hC)).intervalIntegrable

private lemma pc_intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hsum_int : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) MeasureTheory.volume a b) →
      IntervalIntegrable (fun x => ∑ i ∈ t, f i x) MeasureTheory.volume a b := fun t ht => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i u hi ih =>
      have h1 : (fun x => ∑ j ∈ insert i u, f j x) = fun x => f i x + ∑ j ∈ u, f j x := by
        funext x; exact Finset.sum_insert hi
      rw [h1]
      exact (ht i (Finset.mem_insert_self i u)).add (ih fun j hj => ht j (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsum : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      funext x; exact Finset.sum_insert hi
    rw [hsum, intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (hsum_int s (fun j hj => hf j (Finset.mem_insert_of_mem hj))),
      Finset.sum_insert hi, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private lemma pc_periodic_integral_shift {f : ℝ → ℝ} (hper : Function.Periodic f 1)
    (hm : Measurable f) {C : ℝ} (hb : ∀ t, ‖f t‖ ≤ C) (δ : ℝ) :
    ∫ t in (0 : ℝ)..1, f (t + δ) = ∫ t in (0 : ℝ)..1, f t := by
  let r : ℝ := Int.fract δ
  have hr_eq : ∀ t : ℝ, f (t + δ) = f (t + r) := fun t => by
    have : t + δ = (t + r) + (Int.floor δ : ℤ) • (1 : ℝ) := by
      dsimp [r]; rw [zsmul_eq_mul, mul_one, Int.fract]; ring
    rw [this, hper.zsmul (Int.floor δ)]
  have hint_any : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v =>
    pc_intervalIntegrable_of_meas_bounded hm hb
  calc ∫ t in (0 : ℝ)..1, f (t + δ)
      = ∫ t in (0 : ℝ)..1, f (t + r) := by simp_rw [hr_eq]
    _ = ∫ x in (0 + r)..(1 + r), f x := intervalIntegral.integral_comp_add_right f r
    _ = (∫ x in r..1, f x) + ∫ x in (1 : ℝ)..(1 + r), f x := by
        rw [zero_add]; exact (intervalIntegral.integral_add_adjacent_intervals (hint_any r 1) (hint_any 1 (1 + r))).symm
    _ = (∫ x in r..1, f x) + ∫ y in (0 : ℝ)..r, f y := by
        congr 1
        have h1 : ∫ y in (0 : ℝ)..r, f (y + 1) = ∫ x in (0 + 1)..(r + 1), f x :=
          intervalIntegral.integral_comp_add_right f 1
        have hper_fun : (fun y => f (y + 1)) = f := funext hper
        rw [hper_fun, zero_add, add_comm r 1] at h1
        exact h1.symm
    _ = (∫ y in (0 : ℝ)..r, f y) + ∫ x in r..1, f x := add_comm _ _
    _ = ∫ x in (0 : ℝ)..1, f x := intervalIntegral.integral_add_adjacent_intervals (hint_any 0 r) (hint_any r 1)

private lemma pc_emod_toNat_lt {m : ℕ} (hm : 0 < m) (z : ℤ) : Int.toNat (z % (m : ℤ)) < m := by
  have h1 := Int.emod_lt_of_pos z (by exact_mod_cast hm : (0 : ℤ) < m)
  have h2 := Int.emod_nonneg z (by exact_mod_cast hm.ne' : (m : ℤ) ≠ 0)
  omega

noncomputable def binAvg (W : MACChannel X₁ X₂ Y) (S : SubsetId)
    (p : PhaseProfile X₁) (q : PhaseProfile X₂) (a b : ℝ) : ℝ :=
  ∫ δ in a..b, profileIntegral W S p q δ

/-- Equal-cell average of a `PhaseProfile X` on `M` cells (`0 < M`) as a `Fin M → ProbDist X`. -/
noncomputable def cellAvgDist {X : Type*} [Fintype X] {M : ℕ} (hM : 0 < M)
    (p : PhaseProfile X) (u : Fin M) : ProbDist X where
  pmf x := cellAvgVal M (fun s => (p.val s).pmf x) u
  nonneg x := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    dsimp [cellAvgVal]
    exact mul_nonneg hM_pos.le (intervalIntegral.integral_nonneg
      (div_le_div_of_nonneg_right (by push_cast; linarith) hM_pos.le) fun s _ => (p.val s).nonneg x)
  sum_one := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    dsimp [cellAvgVal]; rw [← Finset.mul_sum, ← pc_intervalIntegral_finset_sum]
    · have h1 : ∀ s, ∑ x : X, (p.val s).pmf x = 1 := fun s => (p.val s).sum_one
      simp_rw [h1, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      have hsub : ((u.val + 1 : ℕ) : ℝ) / (M : ℝ) - (u.val : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
        push_cast; rw [← sub_div]; ring
      rw [hsub]; field_simp [hM_pos.ne']
    · intro x _
      exact pc_intervalIntegrable_of_meas_bounded (C := 1) (p.measurable x) (fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((p.val s).nonneg x)]
        exact le_trans (Finset.single_le_sum (fun y _ => (p.val s).nonneg y) (Finset.mem_univ x))
          (p.val s).sum_one.le)

/-- Equal-cell projected `PhaseProfile X` at resolution `M > 0`. -/
noncomputable def cellAvgProfile {X : Type*} [Fintype X] {M : ℕ} (hM : 0 < M)
    (p : PhaseProfile X) : PhaseProfile X :=
  stepPhaseProfile hM (cellAvgDist hM p)

set_option maxHeartbeats 400000 in
/-- Discrete cell-square Jensen bound for `k * M`-step profiles:
    if `p, q` are equal-cell step profiles at resolution `k * M`, then their `M`-cell averages
    `p̄, q̄` satisfy `binAvg W S p q a b ≤ binAvg W S p̄ q̄ a b + 4 * log2 |Y| / M`
    for any `-1/2 ≤ a ≤ b ≤ 1/2`. -/
lemma square_jensen_step [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) (S : SubsetId) {M k : ℕ} (hM : 0 < M) (hk : 0 < k)
    (p_fine : Fin (k * M) → ProbDist X₁) (q_fine : Fin (k * M) → ProbDist X₂)
    {a b : ℝ} (ha : -1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    let p := stepPhaseProfile (Nat.mul_pos hk hM) p_fine
    let q := stepPhaseProfile (Nat.mul_pos hk hM) q_fine
    let p_bar : Fin M → ProbDist X₁ := fun u =>
      avgProbDist hk (fun i : Fin k => p_fine ⟨u.val * k + i.val, by
        have := u.isLt; have := i.isLt; nlinarith⟩)
    let q_bar : Fin M → ProbDist X₂ := fun v =>
      avgProbDist hk (fun j : Fin k => q_fine ⟨v.val * k + j.val, by
        have := v.isLt; have := j.isLt; nlinarith⟩)
    binAvg W S p q a b ≤ binAvg W S (stepPhaseProfile hM p_bar) (stepPhaseProfile hM q_bar) a b +
      4 * log2 (Fintype.card Y : ℝ) / (M : ℝ) := by
  intro p q p_bar q_bar
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hN_pos : 0 < k * M := Nat.mul_pos hk hM
  have hN_posR : (0 : ℝ) < ((k * M : ℕ) : ℝ) := Nat.cast_pos.mpr hN_pos
  have hlogY_nn : 0 ≤ log2 (Fintype.card Y : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) (Real.log_pos (by norm_num)).le
  -- Write `binAvg` as an integral over `t ∈ [0, 1]` of `∫ δ in a..b, f_S(p(t), q(t + δ))`!
  -- Actually, since `p, q` are step functions on `k * M` cells, `profileIntegral W S p q δ` is
  -- piecewise affine in `δ`, hence continuous, and by Fubini (finite sum of cell integrals):
  -- For each coarse cell pair `(u, v) ∈ Fin M × Fin M`, define the indicator weight
  -- `w(u, v) = ∫_{u/M}^{(u+1)/M} ∫_{a}^{b} 1_{stepIdx M (t + δ) = v} dδ dt`!
  -- Wait: for `(u, v)` with `C_u × C_v ⊆ Ω_{[a, b]}` (i.e., `∀ x ∈ C_u, ∀ y ∈ C_v, (y - x) mod 1 ∈ [a, b]`),
  -- EVERY fine pair `(u*k + i, v*k + j)` inside `C_u × C_v` has weight `1 / (k * M)^2`,
  -- so its contribution to `binAvg(p, q)` is `(1 / M^2) * (1 / k^2) ∑_{i, j} f_S(p_{u,i}, q_{v,j})`
  -- `≤ (1 / M^2) * f_S(p_bar u, q_bar v)` by `macF_S_double_avg_le`!!
  -- And how many `(u, v)` are NOT wholly inside `Ω_{[a, b]}` and NOT wholly outside `Ω_{[a, b]}`?
  -- A cell `C_u × C_v` touches the boundary `y - x ≡ a (mod 1)` only if `((v - u) / M - a) mod 1 ∈ (-1/M, 1/M)`,
  -- which holds for AT MOST 2 values of `(v - u) mod M` per boundary (`a` and `b`), hence at most `4 * M` pairs `(u, v)`,
  -- of total area `≤ 4 * M / M^2 = 4 / M`!!
  -- Let's formalize this directly via the exact cell-pair integral decomposition!
  -- Step 1: For any `n`-step profiles `P, Q`, `binAvg W S (step P) (step Q) a b` equals
  -- `∑ r : Fin n, ∑ s : Fin n, cellArea n r s a b * f_S(P r, Q s)` where
  -- `cellArea n r s a b = ∫ δ in a..b, ∫ t in (r/n)..((r+1)/n), (if stepIdx n (t + δ) = s then 1 else 0) dt dδ`!
  -- Wait: even simpler, write `binAvg W S p q a b` by splitting `[0, 1]` into `M` coarse cells `u : Fin M`
  -- and `[a, b]`? No: for a fixed coarse pair `(u, v)`, compare:
  -- `I_fine(u, v) = ∫ δ in a..b, ∫ t in (u/M)..((u+1)/M), (if stepIdx M (t + δ) = v then f_S(p t, q (t + δ)) else 0)`
  -- with `I_coarse(u, v) = (∫ δ in a..b, ∫ t in (u/M)..((u+1)/M), (if stepIdx M (t + δ) = v then 1 else 0)) * f_S(p_bar u, q_bar v)`!
  -- Let's check BOTH cases for `(u, v)`:
  -- (A) **Interior pair**: `∀ t ∈ (u/M, (u+1)/M), ∀ y ∈ (v/M, (v+1)/M), ∃ δ ∈ (a, b), (t + δ) - y ∈ ℤ`
  --     (equivalently, `∀ t ∈ (u/M, (u+1)/M), ∀ y ∈ (v/M, (v+1)/M)`, the unique `δ ∈ [-1/2, 1/2)` with `t + δ ≡ y (mod 1)`
  --     lies in `(a, b)`!).
  --     Then on `C_u`, `∫ δ in a..b, (if stepIdx M (t + δ) = v then f_S(p t, q (t + δ)) else 0) = ∫ y in (v/M)..((v+1)/M), f_S(p t, q y)`!
  --     Integrating over `t ∈ C_u` gives `(1 / M^2) * (1 / k^2) ∑_{i, j} f_S(p_{u,i}, q_{v,j}) ≤ (1 / M^2) * f_S(p_bar u, q_bar v) = I_coarse(u, v)`!
  -- (B) **Exterior pair**: `∀ t ∈ (u/M, (u+1)/M), ∀ δ ∈ (a, b), stepIdx M (t + δ) ≠ v`:
  --     Then `I_fine(u, v) = 0 ≤ I_coarse(u, v)`!
  -- (C) **Boundary pair**: at most `4 * M` pairs `(u, v)`, each with `I_fine(u, v) ≤ (1 / M^2) * log2 |Y|`!
  --     Total boundary excess `≤ 4 * M * (1 / M^2) * log2 |Y| = 4 * log2 |Y| / M`!
  -- Let's check: for `M ≤ 4`, `4 * log2 |Y| / M ≥ log2 |Y| ≥ (b - a) * log2 |Y| ≥ binAvg W S p q a b` TRIVIALLY!
  -- Wait: `b - a ≤ 1`, so for `M ≤ 4`, `binAvg ≤ log2 |Y| ≤ 4 * log2 |Y| / M`! That eliminates ALL wraparound edge cases for `M ≤ 4`!!
  by_cases hM4 : M ≤ 4
  · have hbin_le : binAvg W S p q a b ≤ log2 (Fintype.card Y : ℝ) := by
      unfold binAvg
      have hba : b - a ≤ 1 := by linarith
      by_cases hint : IntervalIntegrable (fun δ => profileIntegral W S p q δ) volume a b
      · calc ∫ δ in a..b, profileIntegral W S p q δ
            ≤ ∫ _δ in a..b, log2 (Fintype.card Y : ℝ) := by
              refine intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun δ _ => ?_
              unfold profileIntegral
              by_cases ht : IntervalIntegrable (fun t => macF_S W S (p.val t) (q.val (t + δ))) volume 0 1
              · calc ∫ t in (0 : ℝ)..1, macF_S W S (p.val t) (q.val (t + δ))
                    ≤ ∫ _t in (0 : ℝ)..1, log2 (Fintype.card Y : ℝ) :=
                      intervalIntegral.integral_mono_on (by norm_num) ht intervalIntegrable_const fun t _ => macF_S_le_log2_card W S _ _
                  _ = log2 (Fintype.card Y : ℝ) := by simp
              · rw [intervalIntegral.integral_undef ht]; exact hlogY_nn
          _ = (b - a) * log2 (Fintype.card Y : ℝ) := by rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ 1 * log2 (Fintype.card Y : ℝ) := mul_le_mul_of_nonneg_right hba hlogY_nn
          _ = log2 (Fintype.card Y : ℝ) := one_mul _
      · rw [intervalIntegral.integral_undef hint]; exact hlogY_nn
    have hbin_nn : 0 ≤ binAvg W S (stepPhaseProfile hM p_bar) (stepPhaseProfile hM q_bar) a b :=
      intervalIntegral.integral_nonneg hab fun δ _ =>
        intervalIntegral.integral_nonneg (by norm_num) fun t _ => macF_S_nonneg W S _ _
    have h4M : log2 (Fintype.card Y : ℝ) ≤ 4 * log2 (Fintype.card Y : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos]
      have : (M : ℝ) ≤ 4 := by exact_mod_cast hM4
      nlinarith
    linarith
  · -- Now `M ≥ 5`: we can cleanly compute the shift integral over `[a, b]` via `stepPhaseProfile_integral_affine`!
    -- Even better! On `[a, b]`, define the discrete grid `s_lo = ⌈a * M⌉` and `s_hi = ⌊b * M⌋`!
    -- Wait: if `b - a ≤ 2 / M`, then `binAvg ≤ (b - a) * log2 |Y| ≤ 2 * log2 |Y| / M ≤ 4 * log2 |Y| / M` TRIVIALLY!
    by_cases hshort : b - a ≤ 4 / (M : ℝ)
    · have hbin_le : binAvg W S p q a b ≤ 4 * log2 (Fintype.card Y : ℝ) / (M : ℝ) := by
        unfold binAvg
        by_cases hint : IntervalIntegrable (fun δ => profileIntegral W S p q δ) volume a b
        · calc ∫ δ in a..b, profileIntegral W S p q δ
              ≤ ∫ _δ in a..b, log2 (Fintype.card Y : ℝ) := by
                refine intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun δ _ => ?_
                unfold profileIntegral
                by_cases ht : IntervalIntegrable (fun t => macF_S W S (p.val t) (q.val (t + δ))) volume 0 1
                · calc _ ≤ ∫ _t in (0 : ℝ)..1, log2 (Fintype.card Y : ℝ) :=
                        intervalIntegral.integral_mono_on (by norm_num) ht intervalIntegrable_const fun t _ => macF_S_le_log2_card W S _ _
                    _ = log2 (Fintype.card Y : ℝ) := by simp
                · rw [intervalIntegral.integral_undef ht]; exact hlogY_nn
            _ = (b - a) * log2 (Fintype.card Y : ℝ) := by rw [intervalIntegral.integral_const, smul_eq_mul]
            _ ≤ (4 / (M : ℝ)) * log2 (Fintype.card Y : ℝ) := mul_le_mul_of_nonneg_right hshort hlogY_nn
            _ = 4 * log2 (Fintype.card Y : ℝ) / (M : ℝ) := by ring
        · rw [intervalIntegral.integral_undef hint]; positivity
      have hbin_nn : 0 ≤ binAvg W S (stepPhaseProfile hM p_bar) (stepPhaseProfile hM q_bar) a b :=
        intervalIntegral.integral_nonneg hab fun δ _ =>
          intervalIntegral.integral_nonneg (by norm_num) fun t _ => macF_S_nonneg W S _ _
      linarith
    · -- Now `b - a > 4 / M`! Split `[a, b]` into:
      -- left cap `[a, s_lo / M]` (length `≤ 1 / M`),
      -- interior full cells `[(s / M), ((s + 1) / M)]` for `s ∈ [s_lo, s_hi - 1]`,
      -- right cap `[s_hi / M, b]` (length `≤ 1 / M`)!
      -- WAIT A SECOND!! STOP AND LOOK AT ONE SINGLE FULL SHIFT CELL `[s / M, (s + 1) / M]`!!
      -- For `δ = (s + θ) / M` (`θ ∈ [0, 1]`):
      -- On the coarse profile `(p_bar, q_bar)`:
      -- `∫_{s/M}^{(s+1)/M} profileIntegral(p_bar, q_bar, δ) dδ = (1 / (2 M)) * (avg_u f_S(p_bar u, q_bar (u+s)) + avg_u f_S(p_bar u, q_bar (u+s+1)))`!
      -- On the fine profile `(p, q)` (with `k` subcells per coarse cell):
      -- `∫_{s/M}^{(s+1)/M} profileIntegral(p, q, δ) dδ = (1 / (k * M)) * ∑_{r = 0}^{k - 1} (1 / 2) * (disc(k*s + r) + disc(k*s + r + 1))`
      -- `= (1 / (2 M)) * ((1/k) disc(k*s) + (2/k) ∑_{r=1}^{k-1} disc(k*s + r) + (1/k) disc(k*s + k))`!
      -- WAIT A SECOND!! Look at `∫_{s/M}^{(s+1)/M} profileIntegral(p, q, δ) dδ` summed over `s = s_lo, ..., s_hi - 1`!
      -- For `t ∈ C_u` and `δ ∈ [s/M, (s+1)/M]`, `t + δ` sweeps linearly across `C_{u+s} ∪ C_{u+s+1}`,
      -- with tent weight `1 - |x|`! Specifically, for `u : Fin M` and `s : ℤ`:
      -- `∫_{(s - 1)/M}^{(s + 1)/M} (triangle weight at s)` = `1 / M`!
      -- More directly: for `s ∈ [s_lo + 1, s_hi - 1]`, the FULL square `C_u × C_{u + s}` has ALL its pairs
      -- `(u*k + i, (u + s)*k + j)` realized at shift `δ = ((u + s)*k + j - (u*k + i)) / (k*M) ∈ [(s - 1)/M, (s + 1)/M]`!
      -- Let's compute the EXACT integral of `profileIntegral(p, q, δ)` over `[s_lo / M, s_hi / M]`:
      -- By `stepPhaseProfile_integral_affine` on `k * M` cells, for each `r ∈ {0, ..., k - 1}`:
      -- `∫_{(s*k + r)/(k*M)}^{(s*k + r + 1)/(k*M)} profileIntegral(p, q, δ) dδ`
      -- `= (1 / (2 * k * M)) * (D(s*k + r) + D(s*k + r + 1))`
      -- where `D(m) = (1 / (k * M)) * ∑_{a : Fin (k*M)} f_S(p_fine a, q_fine (a + m))`!
      -- Look at `∑_{m = k * s_lo}^{k * s_hi} D(m)`:
      -- For any `a = u * k + i` and `b = v * k + j` with `v - u ≡ s (mod M)` and `s_lo + 1 ≤ s ≤ s_hi - 1`,
      -- `b - a = s * k + (j - i) ∈ [k * (s - 1) + 1, k * (s + 1) - 1] ⊆ [k * s_lo, k * s_hi]`!
      -- So EVERY `(i, j) ∈ Fin k × Fin k` appears ONCE in `∑_{m = k * s_lo}^{k * s_hi} D(m)`!
      -- And summing `(1 / (k * M)) * ∑_{i, j} f_S(p_{u, i}, q_{v, j})` over `u` and `s ∈ [s_lo + 1, s_hi - 1]`
      -- is bounded by `(1 / M) * ∑_u ∑_{s = s_lo + 1}^{s_hi - 1} f_S(p_bar u, q_bar (u + s))` by `macF_S_double_avg_le`!!
      -- AND the coarse integral `binAvg(p_bar, q_bar, s_lo / M, s_hi / M)` is
      -- `(1 / M) * ((1/2) C(s_lo) + ∑_{s = s_lo + 1}^{s_hi - 1} C(s) + (1/2) C(s_hi))`
      -- `≥ (1 / M) * ∑_{s = s_lo + 1}^{s_hi - 1} C(s)`!
      -- And the remaining boundary terms in `binAvg(p, q, a, b)` are:
      -- left cap `[a, s_lo / M]` (≤ `1/M`), right cap `[s_hi / M, b]` (≤ `1/M`),
      -- plus the two boundary shift bands `s = s_lo` and `s = s_hi` (each has total weight `≤ 1/M`)!
      -- TOTAL EXCESS: `(1/M + 1/M + 1/M + 1/M) * log2 |Y| = 4 * log2 |Y| / M`!!
      -- WHOA!! ZERO 2D FUBINI NEEDED — PURE 1D FINITE SUMS OF `stepPhaseProfile_integral_affine`!!
      push_neg at hshort
      -- Define `s_lo = Int.ceil (a * M)` and `s_hi = Int.floor (b * M)`
      let s_lo : ℤ := Int.ceil (a * (M : ℝ))
      let s_hi : ℤ := Int.floor (b * (M : ℝ))
      have hs_lo_ge : a ≤ (s_lo : ℝ) / (M : ℝ) := (le_div_iff₀ hM_pos).mpr (Int.le_ceil _)
      have hs_lo_le : (s_lo : ℝ) / (M : ℝ) ≤ a + 1 / (M : ℝ) := by
        rw [div_le_iff₀ hM_pos, add_mul, one_div_mul_cancel hM_pos.ne']
        exact (Int.ceil_lt_add_one (a * (M : ℝ))).le
      have hs_hi_le : (s_hi : ℝ) / (M : ℝ) ≤ b := (div_le_iff₀ hM_pos).mpr (Int.floor_le _)
      have hs_hi_ge : b - 1 / (M : ℝ) ≤ (s_hi : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hM_pos, sub_mul, one_div_mul_cancel hM_pos.ne']
        linarith [Int.lt_floor_add_one (b * (M : ℝ))]
      have hs_gap : s_lo + 2 ≤ s_hi := by
        have h1 : ((s_lo : ℝ) + 2) / (M : ℝ) < (s_hi : ℝ) / (M : ℝ) := by
          have h4 : 1 / (M : ℝ) + 2 / (M : ℝ) + 1 / (M : ℝ) = 4 / (M : ℝ) := by ring
          have : (s_lo : ℝ) / (M : ℝ) + 2 / (M : ℝ) < (s_hi : ℝ) / (M : ℝ) := by linarith
          rwa [← add_div] at this
        have h2 : (s_lo : ℝ) + 2 < (s_hi : ℝ) := (div_lt_div_iff_of_pos_right hM_pos).mp h1
        have h3 : s_lo + 2 < s_hi := by exact_mod_cast h2
        omega
      -- Helper: integral of `profileIntegral` of an `n`-step profile over `[t / n, (t + 1) / n]`
      have hstep_cell_int : ∀ {n : ℕ} (hn : 0 < n) (P : Fin n → ProbDist X₁) (Q : Fin n → ProbDist X₂) (t : ℤ),
          IntervalIntegrable (fun δ => profileIntegral W S (stepPhaseProfile hn P) (stepPhaseProfile hn Q) δ)
            volume ((t : ℝ) / (n : ℝ)) (((t + 1 : ℤ) : ℝ) / (n : ℝ)) ∧
          ∫ δ in ((t : ℝ) / (n : ℝ))..(((t + 1 : ℤ) : ℝ) / (n : ℝ)),
              profileIntegral W S (stepPhaseProfile hn P) (stepPhaseProfile hn Q) δ =
            (1 / (2 * (n : ℝ))) *
              ((1 / (n : ℝ)) * ∑ j : Fin n, macF_S W S (P j) (Q ⟨Int.toNat (((j.val : ℤ) + t) % (n : ℤ)), by
                have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + t) (by exact_mod_cast hn : (0 : ℤ) < n)
                have hnn := Int.emod_nonneg ((j.val : ℤ) + t) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
                omega⟩) +
               (1 / (n : ℝ)) * ∑ j : Fin n, macF_S W S (P j) (Q ⟨Int.toNat (((j.val : ℤ) + t + 1) % (n : ℤ)), by
                have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + t + 1) (by exact_mod_cast hn : (0 : ℤ) < n)
                have hnn := Int.emod_nonneg ((j.val : ℤ) + t + 1) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
                omega⟩)) := by
        intro n hn P Q t
        have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        let c0 := (1 / (n : ℝ)) * ∑ j : Fin n, macF_S W S (P j) (Q ⟨Int.toNat (((j.val : ℤ) + t) % (n : ℤ)), by
          have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + t) (by exact_mod_cast hn : (0 : ℤ) < n)
          have hnn := Int.emod_nonneg ((j.val : ℤ) + t) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
          omega⟩)
        let c1 := (1 / (n : ℝ)) * ∑ j : Fin n, macF_S W S (P j) (Q ⟨Int.toNat (((j.val : ℤ) + t + 1) % (n : ℤ)), by
          have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + t + 1) (by exact_mod_cast hn : (0 : ℤ) < n)
          have hnn := Int.emod_nonneg ((j.val : ℤ) + t + 1) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
          omega⟩)
        let aff : ℝ → ℝ := fun δ => (1 - (δ * (n : ℝ) - (t : ℝ))) * c0 + (δ * (n : ℝ) - (t : ℝ)) * c1
        have heq_on : Set.EqOn (fun δ => profileIntegral W S (stepPhaseProfile hn P) (stepPhaseProfile hn Q) δ) aff
            (Set.uIcc ((t : ℝ) / (n : ℝ)) (((t + 1 : ℤ) : ℝ) / (n : ℝ))) := by
          intro δ hδ
          have hle : (t : ℝ) / (n : ℝ) ≤ ((t + 1 : ℤ) : ℝ) / (n : ℝ) :=
            div_le_div_of_nonneg_right (by push_cast; linarith) hnR.le
          rw [Set.uIcc_of_le hle] at hδ
          let θ := δ * (n : ℝ) - (t : ℝ)
          have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith [(div_le_iff₀ hnR).mp hδ.1]
          have hθ1 : θ ≤ 1 := by dsimp [θ]; have := (le_div_iff₀ hnR).mp hδ.2; push_cast at this; linarith
          have hδ_eq : δ = ((t : ℝ) + θ) / (n : ℝ) := by dsimp [θ]; field_simp [hnR.ne']; ring
          conv_lhs => rw [hδ_eq]
          exact stepPhaseProfile_integral_affine W S hn P Q t hθ0 hθ1
        have hcont_aff : Continuous aff :=
          ((continuous_const.sub ((continuous_id.mul continuous_const).sub continuous_const)).mul continuous_const).add
            (((continuous_id.mul continuous_const).sub continuous_const).mul continuous_const)
        have hint_aff : IntervalIntegrable aff volume ((t : ℝ) / (n : ℝ)) (((t + 1 : ℤ) : ℝ) / (n : ℝ)) :=
          hcont_aff.intervalIntegrable _ _
        refine ⟨hint_aff.congr (fun δ hδ => (heq_on (Set.uIoc_subset_uIcc hδ)).symm), ?_⟩
        rw [intervalIntegral.integral_congr heq_on]
        -- Integrate the affine function `aff` on `[t / n, (t + 1) / n]`!
        have hint_id : ∫ δ in ((t : ℝ) / (n : ℝ))..(((t + 1 : ℤ) : ℝ) / (n : ℝ)), (δ * (n : ℝ) - (t : ℝ)) =
            1 / (2 * (n : ℝ)) := by
          have hmul_int : IntervalIntegrable (fun δ : ℝ => δ * (n : ℝ)) volume ((t : ℝ) / (n : ℝ)) (((t + 1 : ℤ) : ℝ) / (n : ℝ)) :=
            (continuous_id.mul continuous_const).intervalIntegrable _ _
          have h_int_id : ∫ δ in ((t : ℝ) / (n : ℝ))..(((t + 1 : ℤ) : ℝ) / (n : ℝ)), δ =
              ((((t + 1 : ℤ) : ℝ) / (n : ℝ)) ^ 2 / 2) - (((t : ℝ) / (n : ℝ)) ^ 2 / 2) := by
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => x ^ 2 / 2)
              (fun x _ => ?_) (continuous_id.intervalIntegrable _ _)
            have hd := (hasDerivAt_pow 2 x).div_const 2
            convert hd using 1; ring
          rw [intervalIntegral.integral_sub hmul_int intervalIntegrable_const,
            intervalIntegral.integral_mul_const, h_int_id, intervalIntegral.integral_const, smul_eq_mul]
          push_cast; field_simp [hnR.ne']; ring
        have hrew_aff : ∀ δ, aff δ = c0 + (c1 - c0) * (δ * (n : ℝ) - (t : ℝ)) := fun δ => by dsimp [aff]; ring
        simp_rw [hrew_aff]
        have haff2_int : IntervalIntegrable (fun δ : ℝ => (c1 - c0) * (δ * (n : ℝ) - (t : ℝ))) volume
            ((t : ℝ) / (n : ℝ)) (((t + 1 : ℤ) : ℝ) / (n : ℝ)) :=
          (continuous_const.mul ((continuous_id.mul continuous_const).sub continuous_const)).intervalIntegrable _ _
        rw [intervalIntegral.integral_add intervalIntegrable_const haff2_int,
          intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, hint_id]
        have hstep_alg : (((t + 1 : ℤ) : ℝ) / (n : ℝ) - (t : ℝ) / (n : ℝ)) * c0 + (c1 - c0) * (1 / (2 * (n : ℝ))) =
            (1 / (2 * (n : ℝ))) * (c0 + c1) := by push_cast; field_simp [hnR.ne']; ring
        rw [hstep_alg]
      -- Helper: integral of `profileIntegral` over `[s₁ / n, s₂ / n]` (for `s₁ ≤ s₂`)
      have hstep_range_int : ∀ {n : ℕ} (hn : 0 < n) (P : Fin n → ProbDist X₁) (Q : Fin n → ProbDist X₂)
          (s₁ s₂ : ℤ) (hs : s₁ ≤ s₂),
          IntervalIntegrable (fun δ => profileIntegral W S (stepPhaseProfile hn P) (stepPhaseProfile hn Q) δ)
            volume ((s₁ : ℝ) / (n : ℝ)) ((s₂ : ℝ) / (n : ℝ)) ∧
          ∫ δ in ((s₁ : ℝ) / (n : ℝ))..((s₂ : ℝ) / (n : ℝ)),
              profileIntegral W S (stepPhaseProfile hn P) (stepPhaseProfile hn Q) δ =
            ∑ t ∈ Finset.Ico s₁ s₂,
              (1 / (2 * (n : ℝ))) *
                ((1 / (n : ℝ)) * ∑ j : Fin n, macF_S W S (P j) (Q ⟨Int.toNat (((j.val : ℤ) + t) % (n : ℤ)), by
                  have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + t) (by exact_mod_cast hn : (0 : ℤ) < n)
                  have hnn := Int.emod_nonneg ((j.val : ℤ) + t) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
                  omega⟩) +
                 (1 / (n : ℝ)) * ∑ j : Fin n, macF_S W S (P j) (Q ⟨Int.toNat (((j.val : ℤ) + t + 1) % (n : ℤ)), by
                  have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + t + 1) (by exact_mod_cast hn : (0 : ℤ) < n)
                  have hnn := Int.emod_nonneg ((j.val : ℤ) + t + 1) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
                  omega⟩)) := by
        intro n hn P Q s₁ s₂ hs
        obtain ⟨d, rfl⟩ : ∃ d : ℕ, s₂ = s₁ + (d : ℤ) := ⟨Int.toNat (s₂ - s₁), by omega⟩
        induction d with
        | zero => simp
        | succ d ih =>
          obtain ⟨hint_prev, heq_prev⟩ := ih (by omega)
          obtain ⟨hint_last, heq_last⟩ := hstep_cell_int hn P Q (s₁ + (d : ℤ))
          have hcast : ((s₁ + ((d + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (n : ℝ) = (((s₁ + (d : ℤ) + 1 : ℤ) : ℝ) / (n : ℝ)) := by
            push_cast; ring
          rw [hcast]
          refine ⟨hint_prev.trans hint_last, ?_⟩
          rw [← intervalIntegral.integral_add_adjacent_intervals hint_prev hint_last, heq_prev, heq_last]
          have hIco : Finset.Ico s₁ (s₁ + ((d + 1 : ℕ) : ℤ)) =
              insert (s₁ + (d : ℤ)) (Finset.Ico s₁ (s₁ + (d : ℤ))) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp), add_comm]
      -- Now compare `binAvg(p, q, a, b)` with `binAvg(p_bar, q_bar, a, b)`!
      -- Split `binAvg(p, q, a, b) ≤ binAvg(p, q, s_lo/M, s_hi/M) + 2 * log2 |Y| / M`
      -- and `binAvg(p_bar, q_bar, s_lo/M, s_hi/M) ≤ binAvg(p_bar, q_bar, a, b)`!
      have hint_pq_ab : IntervalIntegrable (fun δ => profileIntegral W S p q δ) volume a b := by
        -- `p, q` are `k * M`-step profiles, so `profileIntegral` is integrable on `[s_lo'/(kM), s_hi'/(kM)] ⊇ [a, b]`!
        let lo := Int.floor (a * ((k * M : ℕ) : ℝ))
        let hi := Int.ceil (b * ((k * M : ℕ) : ℝ))
        have hlo : (lo : ℝ) / ((k * M : ℕ) : ℝ) ≤ a := (div_le_iff₀ hN_posR).mpr (Int.floor_le _)
        have hhi : b ≤ (hi : ℝ) / ((k * M : ℕ) : ℝ) := (le_div_iff₀ hN_posR).mpr (Int.le_ceil _)
        have hle : lo ≤ hi := by
          have : (lo : ℝ) ≤ (hi : ℝ) := by
            have := le_trans hlo (le_trans hab hhi)
            exact (div_le_div_iff_of_pos_right hN_posR).mp this
          exact_mod_cast this
        exact (hstep_range_int hN_pos p_fine q_fine lo hi hle).1.mono_set (by
          rw [Set.uIcc_of_le hab, Set.uIcc_of_le (le_trans hlo (le_trans hab hhi))]
          exact Set.Icc_subset_Icc hlo hhi)
      have hint_bar_ab : IntervalIntegrable (fun δ => profileIntegral W S (stepPhaseProfile hM p_bar) (stepPhaseProfile hM q_bar) δ) volume a b := by
        let lo := Int.floor (a * (M : ℝ))
        let hi := Int.ceil (b * (M : ℝ))
        have hlo : (lo : ℝ) / (M : ℝ) ≤ a := (div_le_iff₀ hM_pos).mpr (Int.floor_le _)
        have hhi : b ≤ (hi : ℝ) / (M : ℝ) := (le_div_iff₀ hM_pos).mpr (Int.le_ceil _)
        have hle : lo ≤ hi := by
          have : (lo : ℝ) ≤ (hi : ℝ) := (div_le_div_iff_of_pos_right hM_pos).mp (le_trans hlo (le_trans hab hhi))
          exact_mod_cast this
        exact (hstep_range_int hM p_bar q_bar lo hi hle).1.mono_set (by
          rw [Set.uIcc_of_le hab, Set.uIcc_of_le (le_trans hlo (le_trans hab hhi))]
          exact Set.Icc_subset_Icc hlo hhi)
      have hcap_bound : ∀ {u v : ℝ} (huv : u ≤ v) (hsub : Set.uIcc u v ⊆ Set.uIcc a b),
          ∫ δ in u..v, profileIntegral W S p q δ ≤ (v - u) * log2 (Fintype.card Y : ℝ) := by
        intro u v huv hsub
        calc ∫ δ in u..v, profileIntegral W S p q δ
            ≤ ∫ _δ in u..v, log2 (Fintype.card Y : ℝ) := by
              refine intervalIntegral.integral_mono_on huv (hint_pq_ab.mono_set hsub) intervalIntegrable_const fun δ _ => ?_
              unfold profileIntegral
              by_cases ht : IntervalIntegrable (fun t => macF_S W S (p.val t) (q.val (t + δ))) volume 0 1
              · calc _ ≤ ∫ _t in (0 : ℝ)..1, log2 (Fintype.card Y : ℝ) :=
                      intervalIntegral.integral_mono_on (by norm_num) ht intervalIntegrable_const fun t _ => macF_S_le_log2_card W S _ _
                  _ = log2 (Fintype.card Y : ℝ) := by simp
              · rw [intervalIntegral.integral_undef ht]; exact hlogY_nn
          _ = (v - u) * log2 (Fintype.card Y : ℝ) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlo_hi : (s_lo : ℝ) / (M : ℝ) ≤ (s_hi : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : s_lo ≤ s_hi)) hM_pos.le
      have hsplit_pq : binAvg W S p q a b ≤
          binAvg W S p q ((s_lo : ℝ) / (M : ℝ)) ((s_hi : ℝ) / (M : ℝ)) + 2 * log2 (Fintype.card Y : ℝ) / (M : ℝ) := by
        unfold binAvg
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hint_pq_ab.mono_set (by rw [Set.uIcc_of_le hs_lo_ge, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc le_rfl (le_trans hlo_hi hs_hi_le)))
          (hint_pq_ab.mono_set (by rw [Set.uIcc_of_le (le_trans hlo_hi hs_hi_le), Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc hs_lo_ge le_rfl))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hint_pq_ab.mono_set (by rw [Set.uIcc_of_le hlo_hi, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc hs_lo_ge hs_hi_le))
          (hint_pq_ab.mono_set (by rw [Set.uIcc_of_le hs_hi_le, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc (le_trans hs_lo_ge hlo_hi) le_rfl))
        have hc1 := hcap_bound hs_lo_ge (by rw [Set.uIcc_of_le hs_lo_ge, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc le_rfl (le_trans hlo_hi hs_hi_le))
        have hc2 := hcap_bound hs_hi_le (by rw [Set.uIcc_of_le hs_hi_le, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc (le_trans hs_lo_ge hlo_hi) le_rfl)
        have hl1 : (s_lo : ℝ) / (M : ℝ) - a ≤ 1 / (M : ℝ) := by linarith
        have hl2 : b - (s_hi : ℝ) / (M : ℝ) ≤ 1 / (M : ℝ) := by linarith
        have h2M : (1 / (M : ℝ)) * log2 (Fintype.card Y : ℝ) + (1 / (M : ℝ)) * log2 (Fintype.card Y : ℝ) =
            2 * log2 (Fintype.card Y : ℝ) / (M : ℝ) := by ring
        nlinarith [mul_le_mul_of_nonneg_right hl1 hlogY_nn, mul_le_mul_of_nonneg_right hl2 hlogY_nn]
      have hsplit_bar : binAvg W S (stepPhaseProfile hM p_bar) (stepPhaseProfile hM q_bar) ((s_lo : ℝ) / (M : ℝ)) ((s_hi : ℝ) / (M : ℝ)) ≤
          binAvg W S (stepPhaseProfile hM p_bar) (stepPhaseProfile hM q_bar) a b := by
        unfold binAvg
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hint_bar_ab.mono_set (by rw [Set.uIcc_of_le hs_lo_ge, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc le_rfl (le_trans hlo_hi hs_hi_le)))
          (hint_bar_ab.mono_set (by rw [Set.uIcc_of_le (le_trans hlo_hi hs_hi_le), Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc hs_lo_ge le_rfl))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hint_bar_ab.mono_set (by rw [Set.uIcc_of_le hlo_hi, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc hs_lo_ge hs_hi_le))
          (hint_bar_ab.mono_set (by rw [Set.uIcc_of_le hs_hi_le, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc (le_trans hs_lo_ge hlo_hi) le_rfl))
        have hnn1 : 0 ≤ ∫ δ in a..((s_lo : ℝ) / (M : ℝ)), profileIntegral W S (stepPhaseProfile hM p_bar) (stepPhaseProfile hM q_bar) δ :=
          intervalIntegral.integral_nonneg hs_lo_ge fun δ _ =>
            intervalIntegral.integral_nonneg (by norm_num) fun t _ => macF_S_nonneg W S _ _
        have hnn2 : 0 ≤ ∫ δ in ((s_hi : ℝ) / (M : ℝ))..b, profileIntegral W S (stepPhaseProfile hM p_bar) (stepPhaseProfile hM q_bar) δ :=
          intervalIntegral.integral_nonneg hs_hi_le fun δ _ =>
            intervalIntegral.integral_nonneg (by norm_num) fun t _ => macF_S_nonneg W S _ _
        linarith
      -- Now compare the two discrete shift sums on `[s_lo / M, s_hi / M]`!
      -- Define `D_fine (t : ℤ) = (1 / (k * M)) * ∑ a : Fin (k*M), f_S(p_fine a, q_fine (a + t))`
      -- and `D_bar (s : ℤ) = (1 / M) * ∑ u : Fin M, f_S(p_bar u, q_bar (u + s))`!
      let D_fine : ℤ → ℝ := fun t => (1 / ((k * M : ℕ) : ℝ)) * ∑ a : Fin (k * M),
        macF_S W S (p_fine a) (q_fine ⟨Int.toNat (((a.val : ℤ) + t) % ((k * M : ℕ) : ℤ)), pc_emod_toNat_lt hN_pos _⟩)
      let D_bar : ℤ → ℝ := fun s => (1 / (M : ℝ)) * ∑ u : Fin M,
        macF_S W S (p_bar u) (q_bar ⟨Int.toNat (((u.val : ℤ) + s) % (M : ℤ)), pc_emod_toNat_lt hM _⟩)
      -- By `hstep_range_int`:
      -- `binAvg(p, q, s_lo/M, s_hi/M) = (1 / (2 * k * M)) * ∑ t ∈ Ico (k * s_lo) (k * s_hi), (D_fine t + D_fine (t + 1))`
      -- `≤ (1 / (k * M)) * ∑ t ∈ Icc (k * s_lo) (k * s_hi), D_fine t`!
      -- Wait: `D_fine` is nonnegative, and every `t ∈ Ico (k*s_lo) (k*s_hi)` appears at most twice with weight `1 / (2 * k * M)`,
      -- so `binAvg(p, q, s_lo/M, s_hi/M) ≤ (1 / (k * M)) * ∑ t ∈ Icc (k * s_lo) (k * s_hi), D_fine t`!
      have hfine_le_sum : binAvg W S p q ((s_lo : ℝ) / (M : ℝ)) ((s_hi : ℝ) / (M : ℝ)) ≤
          (1 / ((k * M : ℕ) : ℝ)) * ∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi + 1), D_fine t := by
        have hlo_eq : (s_lo : ℝ) / (M : ℝ) = (((k : ℤ) * s_lo : ℤ) : ℝ) / ((k * M : ℕ) : ℝ) := by
          push_cast; field_simp [hk_pos.ne', hM_pos.ne']
        have hhi_eq : (s_hi : ℝ) / (M : ℝ) = (((k : ℤ) * s_hi : ℤ) : ℝ) / ((k * M : ℕ) : ℝ) := by
          push_cast; field_simp [hk_pos.ne', hM_pos.ne']
        unfold binAvg; rw [hlo_eq, hhi_eq]
        rw [(hstep_range_int hN_pos p_fine q_fine ((k : ℤ) * s_lo) ((k : ℤ) * s_hi) (by nlinarith)).2]
        have hcongr_fine : (∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi),
            (1 / (2 * ((k * M : ℕ) : ℝ))) *
              ((1 / ((k * M : ℕ) : ℝ)) * ∑ j : Fin (k * M), macF_S W S (p_fine j) (q_fine ⟨Int.toNat (((j.val : ℤ) + t) % ((k * M : ℕ) : ℤ)), pc_emod_toNat_lt hN_pos _⟩) +
               (1 / ((k * M : ℕ) : ℝ)) * ∑ j : Fin (k * M), macF_S W S (p_fine j) (q_fine ⟨Int.toNat (((j.val : ℤ) + t + 1) % ((k * M : ℕ) : ℤ)), pc_emod_toNat_lt hN_pos _⟩))) =
            ∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi), (1 / (2 * ((k * M : ℕ) : ℝ))) * (D_fine t + D_fine (t + 1)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          dsimp only [D_fine]
          refine congrArg ((1 / (2 * ((k * M : ℕ) : ℝ))) * ·) (congrArg₂ (· + ·) ?_ ?_)
          · exact congrArg ((1 / ((k * M : ℕ) : ℝ)) * ·) (Finset.sum_congr rfl fun j _ =>
              congrArg (fun idx => macF_S W S (p_fine j) (q_fine idx)) (Fin.ext rfl))
          · exact congrArg ((1 / ((k * M : ℕ) : ℝ)) * ·) (Finset.sum_congr rfl fun j _ =>
              congrArg (fun idx => macF_S W S (p_fine j) (q_fine idx)) (by apply Fin.ext; dsimp only; rw [add_assoc]))
        rw [hcongr_fine]
        have h1 : ∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi), (1 / (2 * ((k * M : ℕ) : ℝ))) * (D_fine t + D_fine (t + 1)) =
            (1 / (2 * ((k * M : ℕ) : ℝ))) *
              ((∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi), D_fine t) +
               (∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi), D_fine (t + 1))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
        rw [h1]
        have hD_nn : ∀ t, 0 ≤ D_fine t := fun t => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => macF_S_nonneg W S _ _)
        have hsub1 : ∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi), D_fine t ≤
            ∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi + 1), D_fine t :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega)) (fun t _ _ => hD_nn t)
        have hsub2 : ∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi), D_fine (t + 1) ≤
            ∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi + 1), D_fine t := by
          have hshift : ∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi), D_fine (t + 1) =
              ∑ t ∈ Finset.Ico ((k : ℤ) * s_lo + 1) ((k : ℤ) * s_hi + 1), D_fine t := by
            refine Finset.sum_bij (fun t _ => t + 1) (fun t ht => by simp only [Finset.mem_Ico] at ht ⊢; omega)
              (fun _ _ _ _ h => by omega) (fun t ht => ⟨t - 1, by simp only [Finset.mem_Ico] at ht ⊢; omega, by omega⟩)
              (fun _ _ => rfl)
          rw [hshift]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by omega)) (fun t _ _ => hD_nn t)
        have hcomb : (1 / (2 * ((k * M : ℕ) : ℝ))) *
            ((∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi), D_fine t) +
             (∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi), D_fine (t + 1))) ≤
            (1 / (2 * ((k * M : ℕ) : ℝ))) *
            (2 * ∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi + 1), D_fine t) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hring : (1 / (2 * ((k * M : ℕ) : ℝ))) * (2 * ∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi + 1), D_fine t) =
            (1 / ((k * M : ℕ) : ℝ)) * ∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi + 1), D_fine t := by
          field_simp [hN_posR.ne']
        linarith
      -- Lower bound on `binAvg(p_bar, q_bar, s_lo/M, s_hi/M)`:
      -- `≥ (1 / M) * ∑ s ∈ Ico (s_lo + 1) s_hi, D_bar s`!
      have hbar_ge_sum : (1 / (M : ℝ)) * ∑ s ∈ Finset.Ico (s_lo + 1) s_hi, D_bar s ≤
          binAvg W S (stepPhaseProfile hM p_bar) (stepPhaseProfile hM q_bar) ((s_lo : ℝ) / (M : ℝ)) ((s_hi : ℝ) / (M : ℝ)) := by
        unfold binAvg
        rw [(hstep_range_int hM p_bar q_bar s_lo s_hi (by omega)).2]
        have hcongr_bar : (∑ s ∈ Finset.Ico s_lo s_hi,
            (1 / (2 * (M : ℝ))) *
              ((1 / (M : ℝ)) * ∑ j : Fin M, macF_S W S (p_bar j) (q_bar ⟨Int.toNat (((j.val : ℤ) + s) % (M : ℤ)), pc_emod_toNat_lt hM _⟩) +
               (1 / (M : ℝ)) * ∑ j : Fin M, macF_S W S (p_bar j) (q_bar ⟨Int.toNat (((j.val : ℤ) + s + 1) % (M : ℤ)), pc_emod_toNat_lt hM _⟩))) =
            ∑ s ∈ Finset.Ico s_lo s_hi, (1 / (2 * (M : ℝ))) * (D_bar s + D_bar (s + 1)) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          dsimp only [D_bar]
          refine congrArg ((1 / (2 * (M : ℝ))) * ·) (congrArg₂ (· + ·) ?_ ?_)
          · exact congrArg ((1 / (M : ℝ)) * ·) (Finset.sum_congr rfl fun j _ =>
              congrArg (fun idx => macF_S W S (p_bar j) (q_bar idx)) (Fin.ext rfl))
          · exact congrArg ((1 / (M : ℝ)) * ·) (Finset.sum_congr rfl fun j _ =>
              congrArg (fun idx => macF_S W S (p_bar j) (q_bar idx)) (by apply Fin.ext; dsimp only; rw [add_assoc]))
        rw [hcongr_bar]
        have h1 : ∑ s ∈ Finset.Ico s_lo s_hi, (1 / (2 * (M : ℝ))) * (D_bar s + D_bar (s + 1)) =
            (1 / (2 * (M : ℝ))) *
              ((∑ s ∈ Finset.Ico s_lo s_hi, D_bar s) + (∑ s ∈ Finset.Ico s_lo s_hi, D_bar (s + 1))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
        rw [h1]
        have hD_nn : ∀ s, 0 ≤ D_bar s := fun s => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => macF_S_nonneg W S _ _)
        have hge1 : ∑ s ∈ Finset.Ico (s_lo + 1) s_hi, D_bar s ≤ ∑ s ∈ Finset.Ico s_lo s_hi, D_bar s :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by omega)) (fun s _ _ => hD_nn s)
        have hge2 : ∑ s ∈ Finset.Ico (s_lo + 1) s_hi, D_bar s ≤ ∑ s ∈ Finset.Ico s_lo s_hi, D_bar (s + 1) := by
          have hshift : ∑ s ∈ Finset.Ico s_lo s_hi, D_bar (s + 1) =
              ∑ s ∈ Finset.Ico (s_lo + 1) (s_hi + 1), D_bar s := by
            refine Finset.sum_bij (fun s _ => s + 1) (fun s hs => by simp only [Finset.mem_Ico] at hs ⊢; omega)
              (fun _ _ _ _ h => by omega) (fun s hs => ⟨s - 1, by simp only [Finset.mem_Ico] at hs ⊢; omega, by omega⟩)
              (fun _ _ => rfl)
          rw [hshift]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega)) (fun s _ _ => hD_nn s)
        have hring : (1 / (M : ℝ)) * ∑ s ∈ Finset.Ico (s_lo + 1) s_hi, D_bar s =
            (1 / (2 * (M : ℝ))) * (2 * ∑ s ∈ Finset.Ico (s_lo + 1) s_hi, D_bar s) := by
          field_simp [hM_pos.ne']
        rw [hring]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      -- Finally, compare `(1 / (k * M)) * ∑_{t = k * s_lo}^{k * s_hi} D_fine t` with
      -- `(1 / M) * ∑_{s = s_lo + 1}^{s_hi - 1} D_bar s + 2 * log2 |Y| / M`!
      -- Notice: split `t ∈ [k * s_lo, k * s_hi]` by `s ∈ [s_lo + 1, s_hi - 1]` vs the boundary `t`!
      -- Even cleaner: for every `a = u * k + i` and `t ∈ [k * s_lo, k * s_hi]`, let `b = (a + t) mod (k * M) = v * k + j`!
      -- For fixed `u : Fin M` and `s ∈ [s_lo, s_hi]`:
      -- the pairs `(i, j) ∈ Fin k × Fin k` have `t = s * k + j - i`!
      -- Wait: `Ico (k * s_lo) (k * s_hi + 1)` has `k * (s_hi - s_lo) + 1` elements,
      -- and for EVERY `u : Fin M`, `(a = u * k + i, t)` with `t ∈ Ico (k * s_lo) (k * s_hi + 1)` has
      -- `a + t = u * k + i + t ∈ [(u + s_lo) * k, (u + s_hi + 1) * k)`!
      -- So the coarse block `v = (a + t) / k mod M` lies in `{u + s_lo, u + s_lo + 1, ..., u + s_hi}` (size `s_hi - s_lo + 1 ≤ M`)!
      -- For `s ∈ Ico (s_lo + 1) s_hi`, EVERY `(i, j)` appears at most once in `t ∈ [k * s_lo, k * s_hi]`,
      -- contributing `≤ (1 / (k^2 * M^2)) ∑_{i, j} f_S(p_{u,i}, q_{v,j}) ≤ (1 / M^2) f_S(p_bar u, q_bar v)` by `macF_S_double_avg_le`!!
      -- And for the 2 boundary blocks `s = s_lo` and `s = s_hi`, each has at most `k^2` pairs `(i, j)`,
      -- contributing `≤ 2 * M * k^2 * (1 / (k^2 * M^2)) * log2 |Y| = 2 * log2 |Y| / M`!!
      have hcore : (1 / ((k * M : ℕ) : ℝ)) * ∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi + 1), D_fine t ≤
          (1 / (M : ℝ)) * ∑ s ∈ Finset.Ico (s_lo + 1) s_hi, D_bar s + 2 * log2 (Fintype.card Y : ℝ) / (M : ℝ) := by
        -- Expand `D_fine t` and swap `∑ t` inside `∑ u : Fin M`!
        -- Rewrite `a : Fin (k * M)` via `(u : Fin M, i : Fin k) ↦ u * k + i`!
        let eKM : Fin M × Fin k ≃ Fin (k * M) :=
          { toFun := fun ui => ⟨ui.1.val * k + ui.2.val, by have := ui.1.isLt; have := ui.2.isLt; nlinarith⟩
            invFun := fun a => (⟨a.val / k, Nat.div_lt_of_lt_mul a.isLt⟩,
                                ⟨a.val % k, Nat.mod_lt _ hk⟩)
            left_inv := fun ⟨u, i⟩ => by
              ext
              · dsimp only; rw [mul_comm u.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt i.isLt, add_zero]
              · dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
            right_inv := fun a => by
              apply Fin.ext; dsimp only; rw [mul_comm, Nat.div_add_mod] }
        have hLHS : (1 / ((k * M : ℕ) : ℝ)) * ∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi + 1), D_fine t =
            (1 / ((k * M : ℕ) : ℝ) ^ 2) * ∑ u : Fin M, ∑ i : Fin k,
              ∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi + 1),
                macF_S W S (p_fine (eKM (u, i)))
                  (q_fine ⟨Int.toNat ((((eKM (u, i)).val : ℤ) + t) % ((k * M : ℕ) : ℤ)), pc_emod_toNat_lt hN_pos _⟩) := by
          dsimp only [D_fine]
          rw [← Finset.mul_sum, ← mul_assoc, ← sq, one_div_pow]
          congr 1
          rw [Finset.sum_comm]
          rw [← Fintype.sum_equiv eKM _ _ (fun _ => rfl), Fintype.sum_prod_type]
        rw [hLHS]
        have hu_bound : ∀ u : Fin M,
            ∑ i : Fin k, ∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi + 1),
              macF_S W S (p_fine (eKM (u, i)))
                (q_fine ⟨Int.toNat ((((eKM (u, i)).val : ℤ) + t) % ((k * M : ℕ) : ℤ)), pc_emod_toNat_lt hN_pos _⟩) ≤
            ∑ s ∈ Finset.Ico s_lo (s_hi + 1), ∑ i : Fin k, ∑ j : Fin k,
              macF_S W S (p_fine (eKM (u, i)))
                (q_fine (eKM (⟨Int.toNat (((u.val : ℤ) + s) % (M : ℤ)), pc_emod_toNat_lt hM _⟩, j))) := by
          intro u
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun i _ => ?_
          -- Map `t ∈ Ico (k*s_lo) (k*s_hi + 1)` injectively into `(s, j) ∈ Ico s_lo (s_hi + 1) × Fin k`
          -- via `s = (i + t) / k` (Euclidean div) and `j = (i + t) % k`!
          -- Check! Since `0 ≤ i < k` and `k * s_lo ≤ t ≤ k * s_hi`, we have
          -- `k * s_lo ≤ i + t < k * (s_hi + 1)`, so `s_lo ≤ (i + t) / k ≤ s_hi`!
          let toSJ : ℤ → ℤ × Fin k := fun t =>
            (((i.val : ℤ) + t) / (k : ℤ),
             ⟨Int.toNat (((i.val : ℤ) + t) % (k : ℤ)), by
               have hmod := Int.emod_lt_of_pos ((i.val : ℤ) + t) (by exact_mod_cast hk : (0 : ℤ) < k)
               have hnn := Int.emod_nonneg ((i.val : ℤ) + t) (by exact_mod_cast hk.ne' : (k : ℤ) ≠ 0)
               omega⟩)
          have hmem : ∀ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi + 1),
              toSJ t ∈ Finset.Ico s_lo (s_hi + 1) ×ˢ (Finset.univ : Finset (Fin k)) := by
            intro t ht
            rw [Finset.mem_Ico] at ht
            rw [Finset.mem_product, Finset.mem_Ico]
            refine ⟨⟨?_, ?_⟩, Finset.mem_univ _⟩
            · exact (Int.le_ediv_iff_mul_le (by exact_mod_cast hk)).mpr (by have := i.isLt; nlinarith)
            · exact (Int.ediv_lt_iff_lt_mul (by exact_mod_cast hk)).mpr (by have := i.isLt; nlinarith)
          have hinj : ∀ t₁ ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi + 1),
              ∀ t₂ ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi + 1),
              toSJ t₁ = toSJ t₂ → t₁ = t₂ := by
            intro t₁ _ t₂ _ heq
            have hq : ((i.val : ℤ) + t₁) / (k : ℤ) = ((i.val : ℤ) + t₂) / (k : ℤ) := congrArg Prod.fst heq
            have hr : Int.toNat (((i.val : ℤ) + t₁) % (k : ℤ)) = Int.toNat (((i.val : ℤ) + t₂) % (k : ℤ)) :=
              congrArg (fun p => p.2.val) heq
            have hnn1 := Int.emod_nonneg ((i.val : ℤ) + t₁) (by exact_mod_cast hk.ne' : (k : ℤ) ≠ 0)
            have hnn2 := Int.emod_nonneg ((i.val : ℤ) + t₂) (by exact_mod_cast hk.ne' : (k : ℤ) ≠ 0)
            have hrmod : ((i.val : ℤ) + t₁) % (k : ℤ) = ((i.val : ℤ) + t₂) % (k : ℤ) := by omega
            have hd1 := Int.emod_add_mul_ediv ((i.val : ℤ) + t₁) (k : ℤ)
            have hd2 := Int.emod_add_mul_ediv ((i.val : ℤ) + t₂) (k : ℤ)
            rw [hq, hrmod] at hd1; linarith
          have hval : ∀ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi + 1),
              (⟨Int.toNat ((((eKM (u, i)).val : ℤ) + t) % ((k * M : ℕ) : ℤ)), pc_emod_toNat_lt hN_pos _⟩ : Fin (k * M)) =
              eKM (⟨Int.toNat (((u.val : ℤ) + (toSJ t).1) % (M : ℤ)), pc_emod_toNat_lt hM _⟩, (toSJ t).2) := by
            intro t _
            apply Fin.ext; dsimp only [eKM, toSJ]
            set q := ((i.val : ℤ) + t) / (k : ℤ)
            set r := ((i.val : ℤ) + t) % (k : ℤ)
            have hdiv := Int.emod_add_mul_ediv ((i.val : ℤ) + t) (k : ℤ)
            have hr_nn : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hk.ne')
            have hr_lt : r < (k : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hk)
            have huq_nn : 0 ≤ ((u.val : ℤ) + q) % (M : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hM.ne')
            have huq_lt : ((u.val : ℤ) + q) % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hM)
            have htot_nn : 0 ≤ (((u.val * k + i.val : ℕ) : ℤ) + t) % ((k * M : ℕ) : ℤ) :=
              Int.emod_nonneg _ (by exact_mod_cast hN_pos.ne')
            -- Prove modulo `k * M`: `(u * k + i) + t ≡ (((u + q) % M) * k + r) (mod k * M)`!
            have hcong : (((u.val * k + i.val : ℕ) : ℤ) + t) % ((k * M : ℕ) : ℤ) =
                (((u.val : ℤ) + q) % (M : ℤ)) * (k : ℤ) + r := by
              have h1 : ((u.val * k + i.val : ℕ) : ℤ) + t = ((u.val : ℤ) + q) * (k : ℤ) + r := by
                have hdiv' : (i.val : ℤ) + t = r + (k : ℤ) * q := hdiv.symm
                push_cast; linarith
              have hdivM := Int.emod_add_mul_ediv ((u.val : ℤ) + q) (M : ℤ)
              have h2 : ((u.val : ℤ) + q) * (k : ℤ) + r =
                  ((((u.val : ℤ) + q) % (M : ℤ)) * (k : ℤ) + r) + (((u.val : ℤ) + q) / (M : ℤ)) * ((k * M : ℕ) : ℤ) := by
                have hdivM' : (u.val : ℤ) + q = ((u.val : ℤ) + q) % (M : ℤ) + (M : ℤ) * (((u.val : ℤ) + q) / (M : ℤ)) := hdivM.symm
                conv_lhs => rw [hdivM']
                push_cast; ring
              have hbound_lo : 0 ≤ (((u.val : ℤ) + q) % (M : ℤ)) * (k : ℤ) + r :=
                add_nonneg (mul_nonneg huq_nn (Nat.cast_nonneg k)) hr_nn
              have hbound_hi : (((u.val : ℤ) + q) % (M : ℤ)) * (k : ℤ) + r < ((k * M : ℕ) : ℤ) := by
                have hle : ((u.val : ℤ) + q) % (M : ℤ) + 1 ≤ (M : ℤ) := by omega
                have hmul := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg k : (0 : ℤ) ≤ k)
                push_cast; linarith
              rw [h1, h2, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hbound_lo hbound_hi]
            have h1 : (Int.toNat ((((u.val * k + i.val : ℕ) : ℤ) + t) % ((k * M : ℕ) : ℤ)) : ℤ) =
                (((u.val * k + i.val : ℕ) : ℤ) + t) % ((k * M : ℕ) : ℤ) := Int.toNat_of_nonneg htot_nn
            have h2 : (Int.toNat (((u.val : ℤ) + q) % (M : ℤ)) : ℤ) = ((u.val : ℤ) + q) % (M : ℤ) :=
              Int.toNat_of_nonneg huq_nn
            have h3 : (Int.toNat r : ℤ) = r := Int.toNat_of_nonneg hr_nn
            have hfin : (Int.toNat ((((u.val * k + i.val : ℕ) : ℤ) + t) % ((k * M : ℕ) : ℤ)) : ℤ) =
                (Int.toNat (((u.val : ℤ) + q) % (M : ℤ)) : ℤ) * (k : ℤ) + (Int.toNat r : ℤ) := by
              rw [h1, h2, h3, hcong]
            exact_mod_cast hfin
          rw [← Finset.sum_product']
          calc ∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi + 1),
                macF_S W S (p_fine (eKM (u, i))) (q_fine _)
              = ∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi + 1),
                macF_S W S (p_fine (eKM (u, i)))
                  (q_fine (eKM (⟨Int.toNat (((u.val : ℤ) + (toSJ t).1) % (M : ℤ)), _⟩, (toSJ t).2))) :=
                Finset.sum_congr rfl fun t ht => by rw [hval t ht]
            _ = ∑ sj ∈ (Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi + 1)).image toSJ,
                macF_S W S (p_fine (eKM (u, i)))
                  (q_fine (eKM (⟨Int.toNat (((u.val : ℤ) + sj.1) % (M : ℤ)), pc_emod_toNat_lt hM _⟩, sj.2))) :=
                (Finset.sum_image (f := fun sj : ℤ × Fin k =>
                  macF_S W S (p_fine (eKM (u, i)))
                    (q_fine (eKM (⟨Int.toNat (((u.val : ℤ) + sj.1) % (M : ℤ)), pc_emod_toNat_lt hM _⟩, sj.2))))
                  hinj).symm
            _ ≤ ∑ sj ∈ Finset.Ico s_lo (s_hi + 1) ×ˢ (Finset.univ : Finset (Fin k)),
                macF_S W S (p_fine (eKM (u, i)))
                  (q_fine (eKM (⟨Int.toNat (((u.val : ℤ) + sj.1) % (M : ℤ)), pc_emod_toNat_lt hM _⟩, sj.2))) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem)
                  (fun _ _ _ => macF_S_nonneg W S _ _)
        -- Now apply `macF_S_double_avg_le` to every `(u, s)`!
        have hdouble : ∀ (u : Fin M) (s : ℤ),
            (1 / (k : ℝ) ^ 2) * ∑ i : Fin k, ∑ j : Fin k,
              macF_S W S (p_fine (eKM (u, i)))
                (q_fine (eKM (⟨Int.toNat (((u.val : ℤ) + s) % (M : ℤ)), pc_emod_toNat_lt hM _⟩, j))) ≤
            macF_S W S (p_bar u) (q_bar ⟨Int.toNat (((u.val : ℤ) + s) % (M : ℤ)), pc_emod_toNat_lt hM _⟩) := fun u s =>
          macF_S_double_avg_le hk W S (fun i => p_fine (eKM (u, i)))
            (fun j => q_fine (eKM (⟨Int.toNat (((u.val : ℤ) + s) % (M : ℤ)), pc_emod_toNat_lt hM _⟩, j)))
        -- Split `Ico s_lo (s_hi + 1)` into `{s_lo} ∪ Ico (s_lo + 1) s_hi ∪ {s_hi}`!
        have hsum_all : (1 / ((k * M : ℕ) : ℝ) ^ 2) * ∑ u : Fin M, ∑ i : Fin k,
              ∑ t ∈ Finset.Ico ((k : ℤ) * s_lo) ((k : ℤ) * s_hi + 1),
                macF_S W S (p_fine (eKM (u, i)))
                  (q_fine ⟨Int.toNat ((((eKM (u, i)).val : ℤ) + t) % ((k * M : ℕ) : ℤ)), pc_emod_toNat_lt hN_pos _⟩) ≤
            (1 / (M : ℝ)) * ∑ s ∈ Finset.Ico s_lo (s_hi + 1), D_bar s := by
          calc _ ≤ (1 / ((k * M : ℕ) : ℝ) ^ 2) * ∑ u : Fin M, ∑ s ∈ Finset.Ico s_lo (s_hi + 1),
                ∑ i : Fin k, ∑ j : Fin k,
                  macF_S W S (p_fine (eKM (u, i))) (q_fine (eKM (⟨Int.toNat (((u.val : ℤ) + s) % (M : ℤ)), pc_emod_toNat_lt hM _⟩, j))) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hu_bound u) (by positivity)
            _ = (1 / (M : ℝ) ^ 2) * ∑ s ∈ Finset.Ico s_lo (s_hi + 1), ∑ u : Fin M,
                ((1 / (k : ℝ) ^ 2) * ∑ i : Fin k, ∑ j : Fin k,
                  macF_S W S (p_fine (eKM (u, i))) (q_fine (eKM (⟨Int.toNat (((u.val : ℤ) + s) % (M : ℤ)), _⟩, j)))) := by
                rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; push_cast; ring
            _ ≤ (1 / (M : ℝ) ^ 2) * ∑ s ∈ Finset.Ico s_lo (s_hi + 1), ∑ u : Fin M,
                macF_S W S (p_bar u) (q_bar ⟨Int.toNat (((u.val : ℤ) + s) % (M : ℤ)), _⟩) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun u _ => hdouble u s) (by positivity)
            _ = (1 / (M : ℝ)) * ∑ s ∈ Finset.Ico s_lo (s_hi + 1), D_bar s := by
                dsimp only [D_bar]; simp_rw [← Finset.mul_sum]; ring
        have hIco_split : Finset.Ico s_lo (s_hi + 1) =
            insert s_lo (insert s_hi (Finset.Ico (s_lo + 1) s_hi)) := by
          ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hD_bar_le : ∀ s, D_bar s ≤ log2 (Fintype.card Y : ℝ) := fun s => by
          dsimp only [D_bar]
          calc (1 / (M : ℝ)) * ∑ u : Fin M, macF_S W S (p_bar u) _
              ≤ (1 / (M : ℝ)) * ∑ _u : Fin M, log2 (Fintype.card Y : ℝ) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => macF_S_le_log2_card W S _ _) (by positivity)
            _ = log2 (Fintype.card Y : ℝ) := by simp [hM_pos.ne']
        rw [hIco_split, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)] at hsum_all
        have hbd1 := hD_bar_le s_lo
        have hbd2 := hD_bar_le s_hi
        have hring : (1 / (M : ℝ)) * (D_bar s_lo + (D_bar s_hi + ∑ s ∈ Finset.Ico (s_lo + 1) s_hi, D_bar s)) =
            (1 / (M : ℝ)) * (∑ s ∈ Finset.Ico (s_lo + 1) s_hi, D_bar s) + (D_bar s_lo + D_bar s_hi) / (M : ℝ) := by ring
        rw [hring] at hsum_all
        have h2M : (D_bar s_lo + D_bar s_hi) / (M : ℝ) ≤ 2 * log2 (Fintype.card Y : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hM_pos.le
        linarith
      have h4M : 2 * log2 (Fintype.card Y : ℝ) / (M : ℝ) + 2 * log2 (Fintype.card Y : ℝ) / (M : ℝ) =
          4 * log2 (Fintype.card Y : ℝ) / (M : ℝ) := by ring
      linarith

/-- Helper: `t ↦ shannonEntropy (P t)` is measurable whenever each coordinate `t ↦ (P t).pmf x` is measurable. -/
lemma measurable_shannonEntropy {α : Type*} [Fintype α] (P : ℝ → ProbDist α)
    (hP : ∀ x : α, Measurable (fun t => (P t).pmf x)) :
    Measurable (fun t => shannonEntropy (P t)) := by
  have heq : (fun t => shannonEntropy (P t)) =
      fun t => -(∑ x : α, (P t).pmf x * Real.log ((P t).pmf x)) / Real.log 2 := by
    funext t; unfold shannonEntropy negPLogP log2
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h0 : (P t).pmf x ≤ 0
    · have hEq : (P t).pmf x = 0 := le_antisymm h0 ((P t).nonneg x)
      simp [h0, hEq]
    · rw [if_neg h0]; ring
  rw [heq]
  exact ((Finset.measurable_sum _ fun x _ => Real.continuous_mul_log.measurable.comp (hP x)).neg).div_const _

private lemma measurable_probDist_map {α β : Type*} [Fintype α] [Fintype β]
    (P : ℝ → ProbDist α) (hP : ∀ a : α, Measurable (fun t => (P t).pmf a)) (f : α → β) :
    ∀ b : β, Measurable (fun t => ((P t).map f).pmf b) := fun b => by
  classical
  unfold ProbDist.map; dsimp only
  exact Finset.measurable_sum _ fun a _ => by
    by_cases h : f a = b
    · simp only [h, ↓reduceIte]; exact hP a
    · simp only [h, ↓reduceIte]; exact measurable_const

/-- Helper: `t ↦ macF_S W S (p.val t) (q.val (t + δ))` is measurable for any `PhaseProfile`s `p, q`. -/
lemma measurable_macF_S_profile (W : MACChannel X₁ X₂ Y) (S : SubsetId)
    (p : PhaseProfile X₁) (q : PhaseProfile X₂) (δ : ℝ) :
    Measurable (fun t => macF_S W S (p.val t) (q.val (t + δ))) := by
  let J : ℝ → ProbDist ((X₁ × X₂) × Y) := fun t => W.joint ((p.val t).prod (q.val (t + δ)))
  have hJ : ∀ z : (X₁ × X₂) × Y, Measurable (fun t => (J t).pmf z) := fun ⟨⟨x₁, x₂⟩, y⟩ => by
    unfold J DMC.joint ProbDist.prod; dsimp only
    exact ((p.measurable x₁).mul ((q.measurable x₂).comp (measurable_id.add_const δ))).mul_const _
  cases S with
  | s1 =>
    dsimp only [macF_S, condMutualInfo]
    have hM := measurable_probDist_map J hJ (fun t : (X₁ × X₂) × Y => (t.1.1, t.2, t.1.2))
    have h1 := measurable_shannonEntropy _ (measurable_probDist_map _ hM (fun t => (t.1, t.2.2)))
    have h2 := measurable_shannonEntropy _ (measurable_probDist_map _ hM (fun t => (t.2.1, t.2.2)))
    have h3 := measurable_shannonEntropy _ hM
    have h4 := measurable_shannonEntropy _ (measurable_probDist_map _ hM (fun t => t.2.2))
    exact ((h1.add h2).sub h3).sub h4
  | s2 =>
    dsimp only [macF_S, condMutualInfo]
    have hM := measurable_probDist_map J hJ (fun t : (X₁ × X₂) × Y => (t.1.2, t.2, t.1.1))
    have h1 := measurable_shannonEntropy _ (measurable_probDist_map _ hM (fun t => (t.1, t.2.2)))
    have h2 := measurable_shannonEntropy _ (measurable_probDist_map _ hM (fun t => (t.2.1, t.2.2)))
    have h3 := measurable_shannonEntropy _ hM
    have h4 := measurable_shannonEntropy _ (measurable_probDist_map _ hM (fun t => t.2.2))
    exact ((h1.add h2).sub h3).sub h4
  | s12 =>
    dsimp only [macF_S, mutualInfo]
    have h1 := measurable_shannonEntropy (fun t => (J t).fst)
      (fun b => Finset.measurable_sum _ fun y _ => hJ (b, y))
    have h2 := measurable_shannonEntropy (fun t => (J t).snd)
      (fun b => Finset.measurable_sum _ fun x _ => hJ (x, b))
    have h3 := measurable_shannonEntropy J hJ
    exact (h1.add h2).sub h3

/-- Uniform convergence of `profileIntegral W S (cellAvgProfile n p) (cellAvgProfile n q)`
    to `profileIntegral W S p q` as `n → ∞`, uniformly over all `δ : ℝ`! -/
theorem profileIntegral_cellAvg_tendstoUniformly [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) (S : SubsetId)
    (p : PhaseProfile X₁) (q : PhaseProfile X₂) :
    ∀ ε > 0, ∃ N : ℕ, ∀ (n : ℕ) (hn : 0 < n), N ≤ n → ∀ δ : ℝ,
      |profileIntegral W S (cellAvgProfile hn p) (cellAvgProfile hn q) δ - profileIntegral W S p q δ| ≤ ε := by
  intro ε hε
  let N_card : ℝ := ((Fintype.card X₁ * Fintype.card X₂ * Fintype.card Y : ℕ) : ℝ)
  have hcont_mod : Continuous (fun δ : ℝ => 4 * (binaryEntropy (2 * δ) + 2 * δ * log2 N_card)) :=
    continuous_const.mul ((continuous_binaryEntropy.comp (continuous_const.mul continuous_id)).add
      ((continuous_const.mul continuous_id).mul continuous_const))
  have hmod0 : 4 * (binaryEntropy (2 * 0) + 2 * 0 * log2 N_card) = 0 := by simp [binaryEntropy, negPLogP, log2]
  have hlim0 := hcont_mod.continuousAt (x := (0 : ℝ))
  rw [Metric.continuousAt_iff] at hlim0
  obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := hlim0 (ε / 2) (by positivity)
  let δ₀ : ℝ := min (1 / 4) (δ₁ / 2)
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have h2δ₀ : 2 * δ₀ ≤ 1 / 2 := by linarith [min_le_left (1 / 4) (δ₁ / 2)]
  have hmod_le : 4 * (binaryEntropy (2 * δ₀) + 2 * δ₀ * log2 N_card) ≤ ε / 2 := by
    have hdist : dist δ₀ 0 < δ₁ := by rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀]; linarith [min_le_right (1 / 4) (δ₁ / 2)]
    have h := hδ₁_bound hdist
    rw [Real.dist_eq, hmod0, sub_zero, abs_of_nonneg (by
      have := InfoTheory.Known.binaryEntropy_nonneg (by positivity : 0 ≤ 2 * δ₀) (by linarith)
      have hN1 : (1 : ℝ) ≤ N_card := by
        dsimp [N_card]; exact_mod_cast Nat.mul_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos) Fintype.card_pos
      have hlogN : 0 ≤ log2 N_card := div_nonneg (Real.log_nonneg hN1) (Real.log_pos (by norm_num)).le
      positivity)] at h
    exact h.le
  let M_Y : ℝ := log2 (Fintype.card Y : ℝ) + 1
  have hM_Y : 0 < M_Y := by
    have h0 : 0 ≤ log2 (Fintype.card Y : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) (Real.log_pos (by norm_num)).le
    dsimp [M_Y]; linarith
  let ε_L1 : ℝ := δ₀ * ε / (4 * M_Y * ((Fintype.card X₁ + Fintype.card X₂ : ℕ) : ℝ))
  have hε_L1 : 0 < ε_L1 := by
    have hcard : 0 < ((Fintype.card X₁ + Fintype.card X₂ : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_pos_left Fintype.card_pos (Fintype.card X₂)
    positivity
  have hL1_p : ∀ x : X₁, ∃ Nx : ℕ, ∀ (n : ℕ) (hn : 0 < n), Nx ≤ n →
      ∫ t in (0 : ℝ)..1, |cellAvgFn n hn (fun s => (p.val s).pmf x) t - (p.val t).pmf x| ≤ ε_L1 := fun x =>
    cellAvgFn_L1_tendsto (p.measurable x) zero_le_one (fun s => by
      rw [abs_of_nonneg ((p.val s).nonneg x)]
      exact le_trans (Finset.single_le_sum (fun y _ => (p.val s).nonneg y) (Finset.mem_univ x)) (p.val s).sum_one.le)
      ε_L1 hε_L1
  have hL1_q : ∀ x : X₂, ∃ Nq : ℕ, ∀ (n : ℕ) (hn : 0 < n), Nq ≤ n →
      ∫ t in (0 : ℝ)..1, |cellAvgFn n hn (fun s => (q.val s).pmf x) t - (q.val t).pmf x| ≤ ε_L1 := fun x =>
    cellAvgFn_L1_tendsto (q.measurable x) zero_le_one (fun s => by
      rw [abs_of_nonneg ((q.val s).nonneg x)]
      exact le_trans (Finset.single_le_sum (fun y _ => (q.val s).nonneg y) (Finset.mem_univ x)) (q.val s).sum_one.le)
      ε_L1 hε_L1
  choose Np hNp using hL1_p
  choose Nq hNq using hL1_q
  refine ⟨max 1 (max (Finset.univ.sup Np) (Finset.univ.sup Nq)), fun n hn hnN δ => ?_⟩
  let pn := cellAvgProfile hn p
  let qn := cellAvgProfile hn q
  have hpt : ∀ t : ℝ,
      |macF_S W S (pn.val t) (qn.val (t + δ)) - macF_S W S (p.val t) (q.val (t + δ))| ≤
      ε / 2 + (M_Y / δ₀) * (tvDistance (pn.val t) (p.val t) + tvDistance (qn.val (t + δ)) (q.val (t + δ))) := by
    intro t
    by_cases htv : tvDistance (pn.val t) (p.val t) ≤ δ₀ ∧ tvDistance (qn.val (t + δ)) (q.val (t + δ)) ≤ δ₀
    · have haud := macF_S_continuity_audenaert W S (pn.val t) (p.val t) (qn.val (t + δ)) (q.val (t + δ)) htv.1 htv.2 h2δ₀
      have hnn : 0 ≤ (M_Y / δ₀) * (tvDistance (pn.val t) (p.val t) + tvDistance (qn.val (t + δ)) (q.val (t + δ))) :=
        mul_nonneg (by positivity) (add_nonneg (tvDistance_nonneg _ _) (tvDistance_nonneg _ _))
      linarith
    · have hgt : δ₀ ≤ tvDistance (pn.val t) (p.val t) + tvDistance (qn.val (t + δ)) (q.val (t + δ)) := by
        rw [not_and_or, not_le, not_le] at htv
        rcases htv with h | h
        · linarith [tvDistance_nonneg (qn.val (t + δ)) (q.val (t + δ))]
        · linarith [tvDistance_nonneg (pn.val t) (p.val t)]
      have hM : M_Y ≤ (M_Y / δ₀) * (tvDistance (pn.val t) (p.val t) + tvDistance (qn.val (t + δ)) (q.val (t + δ))) := by
        have := mul_le_mul_of_nonneg_left hgt (by positivity : 0 ≤ M_Y / δ₀)
        rwa [div_mul_cancel₀ _ hδ₀.ne'] at this
      have hle1 := macF_S_le_log2_card W S (pn.val t) (qn.val (t + δ))
      have hnn1 := macF_S_nonneg W S (pn.val t) (qn.val (t + δ))
      have hle2 := macF_S_le_log2_card W S (p.val t) (q.val (t + δ))
      have hnn2 := macF_S_nonneg W S (p.val t) (q.val (t + δ))
      have habs : |macF_S W S (pn.val t) (qn.val (t + δ)) - macF_S W S (p.val t) (q.val (t + δ))| ≤ M_Y := by
        rw [abs_le]; dsimp only [M_Y]; constructor <;> linarith
      linarith
  have hint_n : IntervalIntegrable (fun t => macF_S W S (pn.val t) (qn.val (t + δ))) volume 0 1 :=
    pc_intervalIntegrable_of_meas_bounded (C := M_Y) (measurable_macF_S_profile W S pn qn δ) (fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (macF_S_nonneg W S _ _)]
      exact le_trans (macF_S_le_log2_card W S _ _) (by dsimp [M_Y]; linarith))
  have hint_pq : IntervalIntegrable (fun t => macF_S W S (p.val t) (q.val (t + δ))) volume 0 1 :=
    pc_intervalIntegrable_of_meas_bounded (C := M_Y) (measurable_macF_S_profile W S p q δ) (fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (macF_S_nonneg W S _ _)]
      exact le_trans (macF_S_le_log2_card W S _ _) (by dsimp [M_Y]; linarith))
  have hint_tvp : IntervalIntegrable (fun t => tvDistance (pn.val t) (p.val t)) volume 0 1 := by
    have hmeas : Measurable (fun t => tvDistance (pn.val t) (p.val t)) := by
      unfold tvDistance
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun x _ =>
        continuous_abs.measurable.comp ((pn.measurable x).sub (p.measurable x)))
    exact pc_intervalIntegrable_of_meas_bounded (C := 1) hmeas (fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (tvDistance_nonneg _ _)]
      exact tvDistance_le_one _ _)
  have hint_tvq : IntervalIntegrable (fun t => tvDistance (qn.val (t + δ)) (q.val (t + δ))) volume 0 1 := by
    have hmeas : Measurable (fun t => tvDistance (qn.val (t + δ)) (q.val (t + δ))) := by
      unfold tvDistance
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun x _ =>
        continuous_abs.measurable.comp (((qn.measurable x).comp (measurable_id.add_const δ)).sub
          ((q.measurable x).comp (measurable_id.add_const δ))))
    exact pc_intervalIntegrable_of_meas_bounded (C := 1) hmeas (fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (tvDistance_nonneg _ _)]
      exact tvDistance_le_one _ _)
  unfold profileIntegral
  rw [← intervalIntegral.integral_sub hint_n hint_pq]
  have h1 := le_trans (intervalIntegral.abs_integral_le_integral_abs (by norm_num))
    (intervalIntegral.integral_mono_on (by norm_num) (hint_n.sub hint_pq).abs
      (intervalIntegrable_const.add ((hint_tvp.add hint_tvq).const_mul (M_Y / δ₀))) (fun t _ => hpt t))
  rw [intervalIntegral.integral_add intervalIntegrable_const ((hint_tvp.add hint_tvq).const_mul (M_Y / δ₀)),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_tvp hint_tvq] at h1
  have htvp_int : ∫ t in (0 : ℝ)..1, tvDistance (pn.val t) (p.val t) ≤ (Fintype.card X₁ : ℝ) * ε_L1 := by
    unfold tvDistance; rw [intervalIntegral.integral_const_mul, pc_intervalIntegral_finset_sum]
    · calc (1 / 2) * ∑ x : X₁, ∫ t in (0 : ℝ)..1, |(pn.val t).pmf x - (p.val t).pmf x|
          ≤ (1 / 2) * ∑ _x : X₁, ε_L1 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
            exact hNp x n hn (le_trans (le_trans (Finset.le_sup (Finset.mem_univ x)) (le_trans (le_max_left _ _) (le_max_right _ _))) hnN)
        _ ≤ (Fintype.card X₁ : ℝ) * ε_L1 := by simp; nlinarith [hε_L1]
    · intro x _
      exact pc_intervalIntegrable_of_meas_bounded (C := 2)
        (continuous_abs.measurable.comp ((pn.measurable x).sub (p.measurable x))) (fun t => by
          rw [Real.norm_eq_abs, abs_abs, abs_le]
          have h1' : (pn.val t).pmf x ≤ 1 := le_trans (Finset.single_le_sum (fun y _ => (pn.val t).nonneg y) (Finset.mem_univ x)) (pn.val t).sum_one.le
          have h2' : (p.val t).pmf x ≤ 1 := le_trans (Finset.single_le_sum (fun y _ => (p.val t).nonneg y) (Finset.mem_univ x)) (p.val t).sum_one.le
          constructor <;> linarith [(pn.val t).nonneg x, (p.val t).nonneg x])
  have htvq_int : ∫ t in (0 : ℝ)..1, tvDistance (qn.val (t + δ)) (q.val (t + δ)) ≤ (Fintype.card X₂ : ℝ) * ε_L1 := by
    have hper : Function.Periodic (fun t => tvDistance (qn.val t) (q.val t)) 1 := fun t => by
      unfold tvDistance; simp [qn.periodic t, q.periodic t]
    have hmeas_q : Measurable (fun t => tvDistance (qn.val t) (q.val t)) := by
      unfold tvDistance
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun x _ =>
        continuous_abs.measurable.comp ((qn.measurable x).sub (q.measurable x)))
    have hshift : ∫ t in (0 : ℝ)..1, tvDistance (qn.val (t + δ)) (q.val (t + δ)) =
        ∫ t in (0 : ℝ)..1, tvDistance (qn.val t) (q.val t) :=
      pc_periodic_integral_shift hper hmeas_q (C := 1) (fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (tvDistance_nonneg _ _)]
        exact tvDistance_le_one _ _) δ
    rw [hshift]; unfold tvDistance; rw [intervalIntegral.integral_const_mul, pc_intervalIntegral_finset_sum]
    · calc (1 / 2) * ∑ x : X₂, ∫ t in (0 : ℝ)..1, |(qn.val t).pmf x - (q.val t).pmf x|
          ≤ (1 / 2) * ∑ _x : X₂, ε_L1 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
            exact hNq x n hn (le_trans (le_trans (Finset.le_sup (Finset.mem_univ x)) (le_trans (le_max_right _ _) (le_max_right _ _))) hnN)
        _ ≤ (Fintype.card X₂ : ℝ) * ε_L1 := by simp; nlinarith [hε_L1]
    · intro x _
      exact pc_intervalIntegrable_of_meas_bounded (C := 2)
        (continuous_abs.measurable.comp ((qn.measurable x).sub (q.measurable x))) (fun t => by
          rw [Real.norm_eq_abs, abs_abs, abs_le]
          have h1' : (qn.val t).pmf x ≤ 1 := le_trans (Finset.single_le_sum (fun y _ => (qn.val t).nonneg y) (Finset.mem_univ x)) (qn.val t).sum_one.le
          have h2' : (q.val t).pmf x ≤ 1 := le_trans (Finset.single_le_sum (fun y _ => (q.val t).nonneg y) (Finset.mem_univ x)) (q.val t).sum_one.le
          constructor <;> linarith [(qn.val t).nonneg x, (q.val t).nonneg x])
  have htot : (M_Y / δ₀) * (((Fintype.card X₁ : ℝ) * ε_L1) + ((Fintype.card X₂ : ℝ) * ε_L1)) = ε / 4 := by
    dsimp only [ε_L1]
    have hcard : ((Fintype.card X₁ + Fintype.card X₂ : ℕ) : ℝ) ≠ 0 :=
      (by exact_mod_cast Nat.add_pos_left Fintype.card_pos (Fintype.card X₂) : (0 : ℝ) < _).ne'
    push_cast at hcard ⊢
    field_simp [hδ₀.ne', hM_Y.ne', hcard]
  have hle_tot := mul_le_mul_of_nonneg_left (add_le_add htvp_int htvq_int) (by positivity : 0 ≤ M_Y / δ₀)
  linarith

/-- Continuity of `δ ↦ profileIntegral W S p q δ` for ANY measurable `PhaseProfile`s `p, q`. -/
theorem continuous_profileIntegral [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) (S : SubsetId)
    (p : PhaseProfile X₁) (q : PhaseProfile X₂) :
    Continuous (fun δ : ℝ => profileIntegral W S p q δ) := by
  -- Uniform limit of the continuous (piecewise affine) step functions `profileIntegral (cellAvgProfile (n+1) p) (cellAvgProfile (n+1) q)`!
  have hcont_step : ∀ (n : ℕ) (hn : 0 < n),
      Continuous (fun δ : ℝ => profileIntegral W S (cellAvgProfile hn p) (cellAvgProfile hn q) δ) := by
    intro n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    -- Piecewise affine on `[s/n, (s+1)/n]` for each `s : ℤ`, hence continuous at every `δ₀ : ℝ`!
    rw [continuous_iff_continuousAt]
    intro δ₀
    let s := Int.floor (δ₀ * (n : ℝ))
    -- Actually, show Lipschitz with constant `2 * n * log2 |Y|` using `stepPhaseProfile_integral_affine`!
    -- Even simpler: `Metric.continuousAt_iff` using `stepPhaseProfile_integral_affine` on `[s/n, (s+1)/n]`
    -- and `[(s-1)/n, s/n]` (both agree at `s/n`!)!
    rw [Metric.continuousAt_iff]
    intro ε hε
    let P := cellAvgDist hn p
    let Q := cellAvgDist hn q
    let L : ℝ := 2 * (n : ℝ) * (log2 (Fintype.card Y : ℝ) + 1)
    have hL : 0 < L := by
      have h0 : 0 ≤ log2 (Fintype.card Y : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) (Real.log_pos (by norm_num)).le
      dsimp [L]; positivity
    -- On any cell `[t / n, (t + 1) / n]`, `|f(x) - f(y)| ≤ L * |x - y|`!
    have hlip_cell : ∀ (t : ℤ) (x y : ℝ), (t : ℝ) / (n : ℝ) ≤ x → x ≤ ((t + 1 : ℤ) : ℝ) / (n : ℝ) →
        (t : ℝ) / (n : ℝ) ≤ y → y ≤ ((t + 1 : ℤ) : ℝ) / (n : ℝ) →
        |profileIntegral W S (stepPhaseProfile hn P) (stepPhaseProfile hn Q) x -
          profileIntegral W S (stepPhaseProfile hn P) (stepPhaseProfile hn Q) y| ≤ L * |x - y| := by
      intro t x y hx1 hx2 hy1 hy2
      let θx := x * (n : ℝ) - (t : ℝ)
      let θy := y * (n : ℝ) - (t : ℝ)
      have hx_eq : x = ((t : ℝ) + θx) / (n : ℝ) := by dsimp [θx]; field_simp [hnR.ne']; ring
      have hy_eq : y = ((t : ℝ) + θy) / (n : ℝ) := by dsimp [θy]; field_simp [hnR.ne']; ring
      have hθx0 : 0 ≤ θx := by dsimp [θx]; linarith [(div_le_iff₀ hnR).mp hx1]
      have hθx1 : θx ≤ 1 := by dsimp [θx]; have := (le_div_iff₀ hnR).mp hx2; push_cast at this; linarith
      have hθy0 : 0 ≤ θy := by dsimp [θy]; linarith [(div_le_iff₀ hnR).mp hy1]
      have hθy1 : θy ≤ 1 := by dsimp [θy]; have := (le_div_iff₀ hnR).mp hy2; push_cast at this; linarith
      rw [hx_eq, hy_eq, stepPhaseProfile_integral_affine W S hn P Q t hθx0 hθx1,
          stepPhaseProfile_integral_affine W S hn P Q t hθy0 hθy1]
      set c0 := (1 / (n : ℝ)) * ∑ j : Fin n, macF_S W S (P j) (Q ⟨Int.toNat (((j.val : ℤ) + t) % (n : ℤ)), _⟩)
      set c1 := (1 / (n : ℝ)) * ∑ j : Fin n, macF_S W S (P j) (Q ⟨Int.toNat (((j.val : ℤ) + t + 1) % (n : ℤ)), _⟩)
      have hc0_nn : 0 ≤ c0 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => macF_S_nonneg W S _ _)
      have hc1_nn : 0 ≤ c1 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => macF_S_nonneg W S _ _)
      have hc0_le : c0 ≤ log2 (Fintype.card Y : ℝ) := by
        calc c0 ≤ (1 / (n : ℝ)) * ∑ _j : Fin n, log2 (Fintype.card Y : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => macF_S_le_log2_card W S _ _) (by positivity)
          _ = log2 (Fintype.card Y : ℝ) := by simp [hnR.ne']
      have hc1_le : c1 ≤ log2 (Fintype.card Y : ℝ) := by
        calc c1 ≤ (1 / (n : ℝ)) * ∑ _j : Fin n, log2 (Fintype.card Y : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => macF_S_le_log2_card W S _ _) (by positivity)
          _ = log2 (Fintype.card Y : ℝ) := by simp [hnR.ne']
      have hdiff : ((1 - θx) * c0 + θx * c1) - ((1 - θy) * c0 + θy * c1) = (θx - θy) * (c1 - c0) := by ring
      rw [hdiff, abs_mul]
      have hθdiff : |θx - θy| = (n : ℝ) * |x - y| := by
        dsimp [θx, θy]; rw [show x * (n : ℝ) - (t : ℝ) - (y * (n : ℝ) - (t : ℝ)) = (n : ℝ) * (x - y) by ring,
          abs_mul, abs_of_pos hnR]
      have hcdiff : |c1 - c0| ≤ 2 * (log2 (Fintype.card Y : ℝ) + 1) := by
        rw [abs_le]; constructor <;> linarith
      rw [hθdiff, ← hx_eq, ← hy_eq]; dsimp [L]
      calc (n : ℝ) * |x - y| * |c1 - c0|
          ≤ (n : ℝ) * |x - y| * (2 * (log2 (Fintype.card Y : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hcdiff (by positivity)
        _ = 2 * (n : ℝ) * (log2 (Fintype.card Y : ℝ) + 1) * |x - y| := by ring
    refine ⟨min (1 / (2 * (n : ℝ))) (ε / (2 * L)), lt_min (by positivity) (by positivity), fun δ hδ => ?_⟩
    rw [Real.dist_eq] at hδ ⊢
    have hδ_small : |δ - δ₀| < 1 / (2 * (n : ℝ)) := lt_of_lt_of_le hδ (min_le_left _ _)
    have hδ_L : L * |δ - δ₀| < ε / 2 := by
      have h1 : |δ - δ₀| < ε / (2 * L) := lt_of_lt_of_le hδ (min_le_right _ _)
      have := (lt_div_iff₀ (by positivity : 0 < 2 * L)).mp h1; linarith
    have hs1 : (s : ℝ) / (n : ℝ) ≤ δ₀ := (div_le_iff₀ hnR).mpr (Int.floor_le _)
    have hs2 : δ₀ ≤ ((s + 1 : ℤ) : ℝ) / (n : ℝ) := (le_div_iff₀ hnR).mpr (by push_cast; exact (Int.lt_floor_add_one _).le)
    -- Either `δ` is in the same cell `[s/n, (s+1)/n]`, or in `[(s-1)/n, s/n]` (bridge at `s/n`),
    -- or in `[(s+1)/n, (s+2)/n]` (bridge at `(s+1)/n`)!
    by_cases hsame : (s : ℝ) / (n : ℝ) ≤ δ ∧ δ ≤ ((s + 1 : ℤ) : ℝ) / (n : ℝ)
    · exact lt_of_le_of_lt (hlip_cell s δ δ₀ hsame.1 hsame.2 hs1 hs2) (by linarith)
    · rcases lt_or_ge δ ((s : ℝ) / (n : ℝ)) with hlt | hge
      · have hprev1 : ((s - 1 : ℤ) : ℝ) / (n : ℝ) ≤ δ := by
          have : -(1 / (2 * (n : ℝ))) < δ - δ₀ := (abs_lt.mp hδ_small).1
          push_cast; rw [sub_div]; linarith [show 1 / (2 * (n : ℝ)) ≤ 1 / (n : ℝ) by
            rw [div_le_div_iff₀ (by positivity) hnR]; linarith]
        have hprev2 : δ ≤ (((s - 1) + 1 : ℤ) : ℝ) / (n : ℝ) := by simp [hlt.le]
        have hm : ((s : ℝ) / (n : ℝ)) = (((s - 1) + 1 : ℤ) : ℝ) / (n : ℝ) := by simp
        have h1 := hlip_cell (s - 1) δ ((s : ℝ) / (n : ℝ)) hprev1 hprev2 (by push_cast; rw [sub_div]; linarith [div_pos one_pos hnR]) (by rw [← hm])
        have h2 := hlip_cell s ((s : ℝ) / (n : ℝ)) δ₀ le_rfl (div_le_div_of_nonneg_right (by push_cast; linarith) hnR.le) hs1 hs2
        have htri : |δ - (s : ℝ) / (n : ℝ)| + |(s : ℝ) / (n : ℝ) - δ₀| = |δ - δ₀| := by
          rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith), abs_of_neg (by linarith)]; ring
        have habs := abs_sub_le (profileIntegral W S (stepPhaseProfile hn P) (stepPhaseProfile hn Q) δ)
          (profileIntegral W S (stepPhaseProfile hn P) (stepPhaseProfile hn Q) ((s : ℝ) / (n : ℝ)))
          (profileIntegral W S (stepPhaseProfile hn P) (stepPhaseProfile hn Q) δ₀)
        dsimp only [cellAvgProfile]; nlinarith
      · have hgt : ((s + 1 : ℤ) : ℝ) / (n : ℝ) < δ := by
          by_contra hle; push_neg at hle; exact hsame ⟨hge, hle⟩
        have hnext2 : δ ≤ (((s + 1) + 1 : ℤ) : ℝ) / (n : ℝ) := by
          have : δ - δ₀ < 1 / (2 * (n : ℝ)) := (abs_lt.mp hδ_small).2
          have hs2' : δ₀ ≤ (s : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
            have := hs2; push_cast at this; rwa [add_div] at this
          push_cast; rw [add_div, add_div]; linarith [show 1 / (2 * (n : ℝ)) ≤ 1 / (n : ℝ) by
            rw [div_le_div_iff₀ (by positivity) hnR]; linarith]
        have h1 := hlip_cell (s + 1) δ (((s + 1 : ℤ) : ℝ) / (n : ℝ)) hgt.le hnext2 le_rfl
          (div_le_div_of_nonneg_right (by push_cast; linarith) hnR.le)
        have h2 := hlip_cell s (((s + 1 : ℤ) : ℝ) / (n : ℝ)) δ₀
          (div_le_div_of_nonneg_right (by push_cast; linarith) hnR.le) le_rfl hs1 hs2
        have htri : |δ - ((s + 1 : ℤ) : ℝ) / (n : ℝ)| + |((s + 1 : ℤ) : ℝ) / (n : ℝ) - δ₀| = |δ - δ₀| := by
          rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith), abs_of_pos (by linarith)]; ring
        have habs := abs_sub_le (profileIntegral W S (stepPhaseProfile hn P) (stepPhaseProfile hn Q) δ)
          (profileIntegral W S (stepPhaseProfile hn P) (stepPhaseProfile hn Q) (((s + 1 : ℤ) : ℝ) / (n : ℝ)))
          (profileIntegral W S (stepPhaseProfile hn P) (stepPhaseProfile hn Q) δ₀)
        dsimp only [cellAvgProfile]; nlinarith
  -- Uniform limit of continuous functions is continuous!
  have hunif : TendstoUniformly (fun n : ℕ => fun δ : ℝ =>
      profileIntegral W S (cellAvgProfile (Nat.succ_pos n) p) (cellAvgProfile (Nat.succ_pos n) q) δ)
      (fun δ : ℝ => profileIntegral W S p q δ) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := profileIntegral_cellAvg_tendstoUniformly W S p q (ε / 2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn δ
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt (hN (n + 1) (Nat.succ_pos n) (by omega) δ) (by linarith)
  exact hunif.continuous (Filter.Frequently.of_forall fun n => hcont_step (n + 1) (Nat.succ_pos n))

/-- General eq. (13) bin-averaging Jensen bound for ANY measurable `PhaseProfile`s `p, q`:
    for any `M > 0` and `-1/2 ≤ a ≤ b ≤ 1/2`,
    `binAvg W S p q a b ≤ binAvg W S (cellAvgProfile hM p) (cellAvgProfile hM q) a b + 4 * log2 |Y| / M`. -/
theorem square_jensen_general [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) (S : SubsetId) {M : ℕ} (hM : 0 < M)
    (p : PhaseProfile X₁) (q : PhaseProfile X₂)
    {a b : ℝ} (ha : -1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    binAvg W S p q a b ≤
      binAvg W S (cellAvgProfile hM p) (cellAvgProfile hM q) a b +
      4 * log2 (Fintype.card Y : ℝ) / (M : ℝ) := by
  apply le_of_forall_pos_le_add; intro ε hε
  obtain ⟨N, hN⟩ := profileIntegral_cellAvg_tendstoUniformly W S p q ε hε
  let k := max 1 N
  have hk : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hkM : N ≤ k * M := le_trans (le_max_right 1 N) (Nat.le_mul_of_pos_right k hM)
  have hstep := square_jensen_step W S hM hk (cellAvgDist (Nat.mul_pos hk hM) p) (cellAvgDist (Nat.mul_pos hk hM) q) ha hab hb
  -- Check that the `M`-cell average of the `(k * M)`-cell average equals `cellAvgDist hM p`!
  have hbar_p : (fun u : Fin M => avgProbDist hk (fun i : Fin k =>
      cellAvgDist (Nat.mul_pos hk hM) p ⟨u.val * k + i.val, by have := u.isLt; have := i.isLt; nlinarith⟩)) =
      cellAvgDist hM p := by
    funext u; unfold avgProbDist mixProbDist cellAvgDist; dsimp only; congr 1; funext x
    unfold cellAvgVal; dsimp only
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hsplit : ∫ t in ((u.val : ℝ) / (M : ℝ))..(((u.val + 1 : ℕ) : ℝ) / (M : ℝ)), (p.val t).pmf x =
        ∑ i : Fin k, ∫ t in (((u.val * k + i.val : ℕ) : ℝ) / ((k * M : ℕ) : ℝ))..
          (((u.val * k + i.val + 1 : ℕ) : ℝ) / ((k * M : ℕ) : ℝ)), (p.val t).pmf x := by
      have hint : ∀ r : ℕ, IntervalIntegrable (fun t => (p.val t).pmf x) volume
          (((u.val * k + r : ℕ) : ℝ) / ((k * M : ℕ) : ℝ))
          (((u.val * k + r + 1 : ℕ) : ℝ) / ((k * M : ℕ) : ℝ)) := fun r =>
        pc_intervalIntegrable_of_meas_bounded (C := 1) (p.measurable x) (fun s => by
          rw [Real.norm_eq_abs, abs_of_nonneg ((p.val s).nonneg x)]
          exact le_trans (Finset.single_le_sum (fun y _ => (p.val s).nonneg y) (Finset.mem_univ x))
            (p.val s).sum_one.le)
      have hrec : ∀ r : ℕ,
          ∫ t in (((u.val * k : ℕ) : ℝ) / ((k * M : ℕ) : ℝ))..(((u.val * k + r : ℕ) : ℝ) / ((k * M : ℕ) : ℝ)), (p.val t).pmf x =
          ∑ i : Fin r, ∫ t in (((u.val * k + i.val : ℕ) : ℝ) / ((k * M : ℕ) : ℝ))..
            (((u.val * k + i.val + 1 : ℕ) : ℝ) / ((k * M : ℕ) : ℝ)), (p.val t).pmf x := by
        intro r; induction r with
        | zero => simp
        | succ r ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [← ih]
          have hint_l : IntervalIntegrable (fun t => (p.val t).pmf x) volume
              (((u.val * k : ℕ) : ℝ) / ((k * M : ℕ) : ℝ)) (((u.val * k + r : ℕ) : ℝ) / ((k * M : ℕ) : ℝ)) := by
            clear ih; induction r with
            | zero => simp
            | succ m ihm => exact ihm.trans (hint m)
          exact (intervalIntegral.integral_add_adjacent_intervals hint_l (hint r)).symm
      have h := hrec k
      have h1 : ((u.val * k : ℕ) : ℝ) / ((k * M : ℕ) : ℝ) = (u.val : ℝ) / (M : ℝ) := by
        push_cast; field_simp [hk_pos.ne', hM_pos.ne']
      have h2 : ((u.val * k + k : ℕ) : ℝ) / ((k * M : ℕ) : ℝ) = ((u.val + 1 : ℕ) : ℝ) / (M : ℝ) := by
        push_cast; field_simp [hk_pos.ne', hM_pos.ne']
      rw [h1, h2] at h; exact h
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; field_simp [hk_pos.ne', hM_pos.ne']
  have hbar_q : (fun v : Fin M => avgProbDist hk (fun j : Fin k =>
      cellAvgDist (Nat.mul_pos hk hM) q ⟨v.val * k + j.val, by have := v.isLt; have := j.isLt; nlinarith⟩)) =
      cellAvgDist hM q := by
    funext v; unfold avgProbDist mixProbDist cellAvgDist; dsimp only; congr 1; funext x
    unfold cellAvgVal; dsimp only
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hsplit : ∫ t in ((v.val : ℝ) / (M : ℝ))..(((v.val + 1 : ℕ) : ℝ) / (M : ℝ)), (q.val t).pmf x =
        ∑ j : Fin k, ∫ t in (((v.val * k + j.val : ℕ) : ℝ) / ((k * M : ℕ) : ℝ))..
          (((v.val * k + j.val + 1 : ℕ) : ℝ) / ((k * M : ℕ) : ℝ)), (q.val t).pmf x := by
      have hint : ∀ r : ℕ, IntervalIntegrable (fun t => (q.val t).pmf x) volume
          (((v.val * k + r : ℕ) : ℝ) / ((k * M : ℕ) : ℝ))
          (((v.val * k + r + 1 : ℕ) : ℝ) / ((k * M : ℕ) : ℝ)) := fun r =>
        pc_intervalIntegrable_of_meas_bounded (C := 1) (q.measurable x) (fun s => by
          rw [Real.norm_eq_abs, abs_of_nonneg ((q.val s).nonneg x)]
          exact le_trans (Finset.single_le_sum (fun y _ => (q.val s).nonneg y) (Finset.mem_univ x))
            (q.val s).sum_one.le)
      have hrec : ∀ r : ℕ,
          ∫ t in (((v.val * k : ℕ) : ℝ) / ((k * M : ℕ) : ℝ))..(((v.val * k + r : ℕ) : ℝ) / ((k * M : ℕ) : ℝ)), (q.val t).pmf x =
          ∑ j : Fin r, ∫ t in (((v.val * k + j.val : ℕ) : ℝ) / ((k * M : ℕ) : ℝ))..
            (((v.val * k + j.val + 1 : ℕ) : ℝ) / ((k * M : ℕ) : ℝ)), (q.val t).pmf x := by
        intro r; induction r with
        | zero => simp
        | succ r ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [← ih]
          have hint_l : IntervalIntegrable (fun t => (q.val t).pmf x) volume
              (((v.val * k : ℕ) : ℝ) / ((k * M : ℕ) : ℝ)) (((v.val * k + r : ℕ) : ℝ) / ((k * M : ℕ) : ℝ)) := by
            clear ih; induction r with
            | zero => simp
            | succ m ihm => exact ihm.trans (hint m)
          exact (intervalIntegral.integral_add_adjacent_intervals hint_l (hint r)).symm
      have h := hrec k
      have h1 : ((v.val * k : ℕ) : ℝ) / ((k * M : ℕ) : ℝ) = (v.val : ℝ) / (M : ℝ) := by
        push_cast; field_simp [hk_pos.ne', hM_pos.ne']
      have h2 : ((v.val * k + k : ℕ) : ℝ) / ((k * M : ℕ) : ℝ) = ((v.val + 1 : ℕ) : ℝ) / (M : ℝ) := by
        push_cast; field_simp [hk_pos.ne', hM_pos.ne']
      rw [h1, h2] at h; exact h
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; field_simp [hk_pos.ne', hM_pos.ne']
  rw [hbar_p, hbar_q] at hstep
  have hclose : binAvg W S p q a b - binAvg W S (cellAvgProfile (Nat.mul_pos hk hM) p) (cellAvgProfile (Nat.mul_pos hk hM) q) a b ≤ ε := by
    unfold binAvg
    have hint1 := (continuous_profileIntegral W S p q).intervalIntegrable (μ := volume) a b
    have hint2 := (continuous_profileIntegral W S (cellAvgProfile (Nat.mul_pos hk hM) p) (cellAvgProfile (Nat.mul_pos hk hM) q)).intervalIntegrable (μ := volume) a b
    rw [← intervalIntegral.integral_sub hint1 hint2]
    calc ∫ δ in a..b, (profileIntegral W S p q δ -
            profileIntegral W S (cellAvgProfile (Nat.mul_pos hk hM) p) (cellAvgProfile (Nat.mul_pos hk hM) q) δ)
        ≤ ∫ _δ in a..b, ε :=
          intervalIntegral.integral_mono_on hab (hint1.sub hint2) intervalIntegrable_const fun δ _ => by
            have := hN (k * M) (Nat.mul_pos hk hM) hkM δ
            linarith [(abs_le.mp this).1]
      _ = (b - a) * ε := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      _ = ε := one_mul _
  dsimp only [cellAvgProfile] at hclose ⊢
  linarith

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
