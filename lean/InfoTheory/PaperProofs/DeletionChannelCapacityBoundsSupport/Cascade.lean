import Mathlib.Analysis.Complex.ExponentialBounds
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.CascadeLinearization
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.MarkerBracket
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.DifferentialCascade
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.FiniteBracketsSubadd

/-!
# Theorems 1–2 and Corollaries 1–2: Multiscale Mask-Information & Strict Quantitative Cascade

Formalizes:
- **Theorem 1 (`thm:multiscale-mask`)**: `thm_multiscale_mask` — for `0 < a < b < 1`, `ρ ∈ (0, 1)`,
  even `m ≥ m₀(a, b, ρ)`, `p ∈ [a, b]`, `q ∈ (p, 1]`, and `x ∈ {0, 1}^{m^6}` with at least
  `ρ m^6` adjacent transitions, `I(B; Z) ≥ c₁ r m` where `r = 1 - p/q`.
- **Theorem 2 (`thm:strict-cascade`)**: `thm_strict_cascade` — for `0 < a < b < 1`,
  `u F(q) - F(p) ≥ c_{a,b} r^6 / log₂^5(e/r)` (using `DoobMaximalBernoulli` and `MitzenmacherDrinea2006`).
- **Corollary 1 (`cor:strict-G`)**: `cor_strict_G` — `G(p) = F(p)/p` is strictly increasing on `(0, 1]`.
- **Corollary 2 (`cor:strict-jensen`)**: `cor_strict_jensen` — strict interior-chord convexity near `p = 0`.
-/

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

open scoped BigOperators Topology
open Filter Topology
open InfoTheory InfoTheory.Bridge InfoTheory.Known

/-! ### Adjacent transitions of a binary word -/

/-- Number of adjacent bit transitions `|{1 ≤ i < N : x_i ≠ x_{i+1}}|` of `x : Word N`. -/
def adjTransitions {N : ℕ} (x : Word N) : ℕ :=
  (Finset.univ.filter (fun i : Fin (N - 1) =>
    x ⟨i.1, by omega⟩ ≠ x ⟨i.1 + 1, by omega⟩)).card

/-! ### Case A: Large-imbalance cells (pigeonhole on residue classes mod `m`) -/

set_option maxHeartbeats 800000 in
/-- **Case A lower bound (eq. (270)):** If at least `ρ m² / 4` of the `m²` cells of length `W = m⁴`
have `|cellImbalance x (c * W) W| > K / √m` where `K = 4 C₀ / √(a(1-b))`, then
`∑ i, postVar p x i ≥ ρ a (1 - b) m / 144` for all even `m ≥ max 2 (⌈16 / ρ⌉)`. -/
lemma multiscale_caseA (hDoob : DoobMaximalBernoulli)
    {a b ρ p : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hp_lo : a ≤ p) (hp_hi : p ≤ b)
    {m : ℕ} (hm2 : 2 ≤ m) (hmeven : Even m) (hm_rho : 16 / ρ ≤ (m : ℝ))
    (x : Word (m ^ 6)) :
    let W := m ^ 4
    let C₀ : ℝ := 16 / a ^ 2 + 13 / (2 * a) + 5 / 4
    let K : ℝ := 4 * C₀ / Real.sqrt (a * (1 - b))
    let largeCells : Finset (Fin (m ^ 2)) :=
      Finset.univ.filter (fun c : Fin (m ^ 2) => K / Real.sqrt (m : ℝ) < |cellImbalance x (c.1 * W) W|)
    ρ * (m ^ 2 : ℝ) / 4 ≤ (largeCells.card : ℝ) →
    ρ * a * (1 - b) * (m : ℝ) / 144 ≤ ∑ i : Fin (m ^ 6), postVar p x i := by
  classical
  intro W C₀ K largeCells hlarge
  let N := m ^ 6
  have hp0 : 0 < p := lt_of_lt_of_le ha0 hp_lo
  have hp1 : p < 1 := lt_of_le_of_lt hp_hi hb1
  have hab_pos : 0 < a * (1 - b) := mul_pos ha0 (by linarith)
  have hv_ge : a * (1 - b) ≤ p * (1 - p) := by nlinarith
  have hv_pos : 0 < p * (1 - p) := lt_of_lt_of_le hab_pos hv_ge
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hW_pos : (0 : ℝ) < W := by dsimp [W]; positivity
  have hC0_pos : 0 < C₀ := by dsimp [C₀]; positivity
  have hK_pos : 0 < K := div_pos (by positivity) (Real.sqrt_pos.mpr hab_pos)
  -- Partition largeCells into m residue classes mod m; by pigeonhole, some residue class has ≥ ρ m / 4 cells!
  have hpigeon : ∃ r : Fin m,
      ρ * (m : ℝ) / 4 ≤ ((largeCells.filter (fun c : Fin (m ^ 2) => c.1 % m = r.1)).card : ℝ) := by
    by_contra hall; push_neg at hall
    have hsum_card : ∑ r : Fin m, ((largeCells.filter (fun c : Fin (m ^ 2) => c.1 % m = r.1)).card : ℝ) =
        (largeCells.card : ℝ) := by
      have hnat : ∑ r : Fin m, (largeCells.filter (fun c : Fin (m ^ 2) => c.1 % m = r.1)).card = largeCells.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext c
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun ⟨_, hc, _⟩ => hc, fun hc => ⟨⟨c.1 % m, Nat.mod_lt c.1 (by omega)⟩, hc, rfl⟩⟩
        · intro r₁ _ r₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]; intro c h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hne (Fin.ext (h1.2.symm.trans h2.2))
      exact_mod_cast hnat
    have hlt : (largeCells.card : ℝ) < (m : ℝ) * (ρ * (m : ℝ) / 4) := by
      rw [← hsum_card]
      calc ∑ r : Fin m, ((largeCells.filter (fun c : Fin (m ^ 2) => c.1 % m = r.1)).card : ℝ)
          < ∑ _r : Fin m, (ρ * (m : ℝ) / 4) :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun r _ => hall r)
        _ = (m : ℝ) * (ρ * (m : ℝ) / 4) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpow : (m : ℝ) * (ρ * (m : ℝ) / 4) = ρ * (m ^ 2 : ℝ) / 4 := by ring
    linarith
  obtain ⟨r, hr_card⟩ := hpigeon
  let R := largeCells.filter (fun c : Fin (m ^ 2) => c.1 % m = r.1)
  let emb : Fin R.card ↪o Fin (m ^ 2) := R.orderEmbOfFin rfl
  -- Pair successive elements: for ℓ : Fin (R.card / 2), let c1 = emb ⟨2*ℓ, _⟩, c2 = emb ⟨2*ℓ+1, _⟩
  -- Since c1, c2 ∈ R and c1 < c2 and c1 % m = c2 % m, we have c2 - c1 ≥ m, so k2 - k1 ≥ m * W = m^5!
  have hpair_bound : ∀ ℓ : Fin (R.card / 2),
      let c1 := emb ⟨2 * ℓ.1, by omega⟩
      let c2 := emb ⟨2 * ℓ.1 + 1, by omega⟩
      a * (1 - b) / 9 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N => c1.1 * W ≤ i.1 ∧ i.1 < c2.1 * W), postVar p x i := by
    intro ℓ c1 c2
    have hc1_R : c1 ∈ R := Finset.orderEmbOfFin_mem R rfl ⟨2 * ℓ.1, by omega⟩
    have hc2_R : c2 ∈ R := Finset.orderEmbOfFin_mem R rfl ⟨2 * ℓ.1 + 1, by omega⟩
    have hc12 : c1 < c2 := emb.strictMono (show (⟨2 * ℓ.1, by omega⟩ : Fin R.card) < ⟨2 * ℓ.1 + 1, by omega⟩ by simp [Fin.lt_def])
    have hc1_mod : c1.1 % m = r.1 := (Finset.mem_filter.mp hc1_R).2
    have hc2_mod : c2.1 % m = r.1 := (Finset.mem_filter.mp hc2_R).2
    have hc_gap : m ≤ c2.1 - c1.1 := by
      have h1 : c1.1 < c2.1 := hc12
      have h2 : c1.1 = m * (c1.1 / m) + r.1 := by rw [← hc1_mod]; exact (Nat.div_add_mod c1.1 m).symm
      have h3 : c2.1 = m * (c2.1 / m) + r.1 := by rw [← hc2_mod]; exact (Nat.div_add_mod c2.1 m).symm
      have hdiv : c1.1 / m + 1 ≤ c2.1 / m := by nlinarith
      have hle : c1.1 + m ≤ c2.1 := by nlinarith
      omega
    set k1 := c1.1 * W
    set k2 := c2.1 * W
    have hk1_W : k1 + W ≤ N := by
      have hc1_lt : c1.1 + 1 ≤ m ^ 2 := c1.2
      calc k1 + W = (c1.1 + 1) * W := by ring
        _ ≤ m ^ 2 * m ^ 4 := Nat.mul_le_mul_right W hc1_lt
        _ = N := by dsimp [N]; ring
    have hk2_W : k2 + W ≤ N := by
      have hc2_lt : c2.1 + 1 ≤ m ^ 2 := c2.2
      calc k2 + W = (c2.1 + 1) * W := by ring
        _ ≤ m ^ 2 * m ^ 4 := Nat.mul_le_mul_right W hc2_lt
        _ = N := by dsimp [N]; ring
    have hk_gap : m ^ 5 ≤ k2 - k1 := by
      calc m ^ 5 = m * W := by dsimp [W]; ring
        _ ≤ (c2.1 - c1.1) * W := Nat.mul_le_mul_right W hc_gap
        _ = k2 - k1 := by rw [Nat.sub_mul]
    have hk1_lt_k2 : k1 < k2 := by
      have : 1 ≤ m ^ 5 := Nat.one_le_pow 5 m (by omega)
      omega
    have hh1 : K / Real.sqrt (m : ℝ) < |cellImbalance x k1 W| := by
      dsimp only [k1, W]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hc1_R).1).2
    have hh2 : K / Real.sqrt (m : ℝ) < |cellImbalance x k2 W| := by
      dsimp only [k2, W]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hc2_R).1).2
    have hh1_ne : cellImbalance x k1 W ≠ 0 := fun h => by
      rw [h, abs_zero] at hh1; linarith [div_pos hK_pos (Real.sqrt_pos.mpr hm_pos)]
    have hh2_ne : cellImbalance x k2 W ≠ 0 := fun h => by
      rw [h, abs_zero] at hh2; linarith [div_pos hK_pos (Real.sqrt_pos.mpr hm_pos)]
    -- Define T(z) = cellStat p k2 W z / h2 - cellStat p k1 W z / h1 and J = {i | k1 ≤ i < k2}
    let h1 := cellImbalance x k1 W
    let h2 := cellImbalance x k2 W
    let T : DelOut N → ℝ := fun z => cellStat p k2 W z / h2 - cellStat p k1 W z / h1
    let μ0 : ℝ := cellCenter p x k2 W / h2 - cellCenter p x k1 W / h1
    let J : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => k1 ≤ i.1 ∧ i.1 < k2)
    let U : (Fin N → Bool) → ℝ := fun D => ∑ i ∈ J, ((if D i then (1 : ℝ) else 0) - p)
    let E1 := fun D : Fin N → Bool => cellStat p k1 W (applyMaskOut x D) - cellCenter p x k1 W - h1 * driftR p D k1
    let E2 := fun D : Fin N → Bool => cellStat p k2 W (applyMaskOut x D) - cellCenter p x k2 W - h2 * driftR p D k2
    let Err : (Fin N → Bool) → ℝ := fun D => E2 D / h2 - E1 D / h1
    have hU_eq : ∀ D : Fin N → Bool, U D = driftR p D k2 - driftR p D k1 := fun D => by
      rw [driftR_eq_sum p D (by omega), driftR_eq_sum p D (by omega), ← Finset.sum_sub_distrib]
      dsimp only [U, J]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => by
        by_cases h1' : i.1 < k2 <;> by_cases h2' : i.1 < k1
        · simp [h1', h2', show ¬(k1 ≤ i.1) by omega]
        · simp [h1', h2', show k1 ≤ i.1 by omega]
        · exfalso; omega
        · simp [h1', h2']
    have hT_eq : ∀ D : Fin N → Bool, T (applyMaskOut x D) - μ0 = U D + Err D := fun D => by
      rw [hU_eq D]; dsimp only [T, μ0, Err, E1, E2, h1, h2]
      field_simp [hh1_ne, hh2_ne]; ring
    -- Compute Var(U) = p(1-p)(k2 - k1) ≥ a(1-b) m^5
    have hJ_card : J.card = k2 - k1 := by
      refine Finset.card_bij (fun (i : Fin N) hi => (⟨i.1 - k1, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (k2 - k1)))
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => by
          have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
          have hv := congr_arg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
        (fun j _ => ⟨⟨k1 + j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := j.2; omega⟩, Fin.ext (by dsimp; omega)⟩) |>.trans (by simp)
    have hvarU : (maskL2 p U) ^ 2 = p * (1 - p) * ((k2 - k1 : ℕ) : ℝ) := by
      rw [maskL2_sq hp0.le hp1.le]
      have hU_lin : ∀ D, U D = ∑ i : Fin N, (if k1 ≤ i.1 ∧ i.1 < k2 then (1 : ℝ) else 0) * ((if D i then (1 : ℝ) else 0) - p) := fun D => by
        dsimp only [U, J]; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      simp_rw [hU_lin]; rw [mask_expect_lin_sq]
      congr 1
      have hsq1 : ∀ i : Fin N, (if k1 ≤ i.1 ∧ i.1 < k2 then (1 : ℝ) else 0) ^ 2 =
          if k1 ≤ i.1 ∧ i.1 < k2 then 1 else 0 := fun i => by split_ifs <;> norm_num
      simp_rw [hsq1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hJ_card
    have hvarU_ge : a * (1 - b) * (m : ℝ) ^ 5 ≤ (maskL2 p U) ^ 2 := by
      rw [hvarU]
      have hk_gapR : (m : ℝ) ^ 5 ≤ ((k2 - k1 : ℕ) : ℝ) := by exact_mod_cast hk_gap
      nlinarith [pow_nonneg hm_pos.le 5]
    have hvarU_pos : 0 < (maskL2 p U) ^ 2 := lt_of_lt_of_le (by positivity) hvarU_ge
    -- Bound ‖Err‖₂ ≤ (1 / 2) * ‖U‖₂!
    have hErr_le : maskL2 p Err ≤ (1 / 2 : ℝ) * maskL2 p U := by
      have hL1 := linError_L2_le hDoob ha0 hab hb1 hp_lo hp_hi hm2 hmeven hk1_W x
      have hL2 := linError_L2_le hDoob ha0 hab hb1 hp_lo hp_hi hm2 hmeven hk2_W x
      have hErr_tri : maskL2 p Err ≤ maskL2 p E2 / |h2| + maskL2 p E1 / |h1| := by
        have heq : Err = fun D => (1 / h2) * E2 D + (-1 / h1) * E1 D := funext fun D => by dsimp [Err]; ring
        rw [heq]
        refine (maskL2_add_le hp0.le hp1.le _ _).trans_eq ?_
        rw [maskL2_const_mul hp0.le hp1.le, maskL2_const_mul hp0.le hp1.le,
          abs_div, abs_one, abs_div, abs_neg, abs_one]
        ring
      have hdiv1 : maskL2 p E1 / |h1| ≤ C₀ * Real.sqrt (W : ℝ) / (K / Real.sqrt (m : ℝ)) := by
        calc maskL2 p E1 / |h1|
            ≤ C₀ * Real.sqrt (W : ℝ) / |h1| := div_le_div_of_nonneg_right hL1 (abs_nonneg _)
          _ ≤ C₀ * Real.sqrt (W : ℝ) / (K / Real.sqrt (m : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (div_pos hK_pos (Real.sqrt_pos.mpr hm_pos)) hh1.le
      have hdiv2 : maskL2 p E2 / |h2| ≤ C₀ * Real.sqrt (W : ℝ) / (K / Real.sqrt (m : ℝ)) := by
        calc maskL2 p E2 / |h2|
            ≤ C₀ * Real.sqrt (W : ℝ) / |h2| := div_le_div_of_nonneg_right hL2 (abs_nonneg _)
          _ ≤ C₀ * Real.sqrt (W : ℝ) / (K / Real.sqrt (m : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (div_pos hK_pos (Real.sqrt_pos.mpr hm_pos)) hh2.le
      have h2K : 2 * (C₀ * Real.sqrt (W : ℝ) / (K / Real.sqrt (m : ℝ))) =
          (1 / 2 : ℝ) * Real.sqrt (a * (1 - b) * (m : ℝ) ^ 5) := by
        have hsqrtW : Real.sqrt (W : ℝ) = (m : ℝ) ^ 2 := by
          dsimp only [W]; rw [Nat.cast_pow, show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
        have hsqrt5 : Real.sqrt (a * (1 - b) * (m : ℝ) ^ 5) = Real.sqrt (a * (1 - b)) * (m : ℝ) ^ 2 * Real.sqrt (m : ℝ) := by
          rw [Real.sqrt_mul hab_pos.le, show (m : ℝ) ^ 5 = ((m : ℝ) ^ 2) ^ 2 * (m : ℝ) by ring,
            Real.sqrt_mul (sq_nonneg ((m : ℝ) ^ 2)), Real.sqrt_sq (sq_nonneg (m : ℝ))]; ring
        rw [hsqrtW, hsqrt5]; dsimp only [K]
        field_simp [hC0_pos.ne', (Real.sqrt_pos.mpr hab_pos).ne', (Real.sqrt_pos.mpr hm_pos).ne']
        ring
      have hsqrtU : Real.sqrt (a * (1 - b) * (m : ℝ) ^ 5) ≤ maskL2 p U := by
        rw [← Real.sqrt_sq (maskL2_nonneg p U)]
        exact Real.sqrt_le_sqrt hvarU_ge
      linarith
    -- Now apply Cauchy--Schwarz covariance inequality (eq. (229))!
    let μT : ℝ := ∑ z : DelOut N, delOutProb p x z * T z
    let cov := ∑ D : Fin N → Bool, maskWeight p D * (T (applyMaskOut x D) - μT) * (∑ i ∈ J, (1 : ℝ) * ((if D i then (1 : ℝ) else 0) - p))
    let varT := ∑ z : DelOut N, delOutProb p x z * (T z - μT) ^ 2
    have hcs := cov_sq_le_var_mul_sum_postVar hp0.le hp1.le x T (fun _ => (1 : ℝ)) J
    dsimp only at hcs
    -- Note E[U] = 0, so cov = E[(T - μ0) * U] = E[U^2 + Err * U] ≥ (1/2) * Var(U)!
    have hEU : ∑ D : Fin N → Bool, maskWeight p D * U D = 0 := by
      dsimp only [U]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro i _
      have hcoord : ∑ D : Fin N → Bool, maskWeight p D * ((if D i then (1 : ℝ) else 0) - p) = 0 := by
        have hprod : ∀ D : Fin N → Bool, maskWeight p D * ((if D i then (1 : ℝ) else 0) - p) =
            ∏ j : Fin N, if j = i then (if D j then p else 1 - p) * ((if D j then (1 : ℝ) else 0) - p) else (if D j then p else 1 - p) := fun D => by
          unfold maskWeight
          rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin N => if D j = true then p else 1 - p) (Finset.mem_univ i),
              ← Finset.mul_prod_erase Finset.univ (fun j : Fin N => if j = i then (if D j = true then p else 1 - p) * ((if D j = true then (1 : ℝ) else 0) - p) else if D j = true then p else 1 - p) (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have he : ∏ j ∈ Finset.univ.erase i, (if j = i then (if D j then p else 1 - p) * ((if D j then (1 : ℝ) else 0) - p) else if D j then p else 1 - p) =
              ∏ j ∈ Finset.univ.erase i, (if D j then p else 1 - p) :=
            Finset.prod_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
          rw [he]; ring
        simp_rw [hprod]
        rw [(Fintype.prod_sum (fun j (b : Bool) => if j = i then (if b then p else 1 - p) * ((if b then (1 : ℝ) else 0) - p) else (if b then p else 1 - p))).symm]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [Fintype.sum_bool]; simp; ring
      exact hcoord
    have hcov_ge : (1 / 2 : ℝ) * (maskL2 p U) ^ 2 ≤ cov := by
      have hcov_eq : cov = (maskL2 p U) ^ 2 + ∑ D : Fin N → Bool, maskWeight p D * (Err D * U D) := by
        dsimp only [cov]
        have h1 : ∀ D : Fin N → Bool,
            maskWeight p D * (T (applyMaskOut x D) - μT) * (∑ i ∈ J, (1 : ℝ) * ((if D i then (1 : ℝ) else 0) - p)) =
            maskWeight p D * (U D) ^ 2 + maskWeight p D * (Err D * U D) + (μ0 - μT) * (maskWeight p D * U D) := fun D => by
          have hs : ∑ i ∈ J, (1 : ℝ) * ((if D i then (1 : ℝ) else 0) - p) = U D := by
            dsimp only [U]; refine Finset.sum_congr rfl fun i _ => one_mul _
          rw [hs]
          have hT := hT_eq D
          have : T (applyMaskOut x D) - μT = U D + Err D + (μ0 - μT) := by linarith
          rw [this]; ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hEU, mul_zero, add_zero, maskL2_sq hp0.le hp1.le]
      -- By Cauchy--Schwarz, |∑ maskWeight D * Err D * U D| ≤ ‖Err‖₂ * ‖U‖₂ ≤ (1/2) * ‖U‖₂²
      have hcs_EU : -(maskL2 p Err * maskL2 p U) ≤ ∑ D : Fin N → Bool, maskWeight p D * (Err D * U D) := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
          (f := fun D : Fin N → Bool => Real.sqrt (maskWeight p D) * Err D)
          (g := fun D : Fin N → Bool => Real.sqrt (maskWeight p D) * U D)
        have hL : ∑ D, (Real.sqrt (maskWeight p D) * Err D) * (Real.sqrt (maskWeight p D) * U D) =
            ∑ D, maskWeight p D * (Err D * U D) := by
          refine Finset.sum_congr rfl fun D _ => ?_
          have hsq := Real.mul_self_sqrt (maskWeight_nonneg hp0.le hp1.le D)
          calc _ = (Real.sqrt (maskWeight p D) * Real.sqrt (maskWeight p D)) * (Err D * U D) := by ring
            _ = _ := by rw [hsq]
        have hR1 : ∑ D, (Real.sqrt (maskWeight p D) * Err D) ^ 2 = (maskL2 p Err) ^ 2 := by
          rw [maskL2_sq hp0.le hp1.le]; refine Finset.sum_congr rfl fun D _ => by rw [mul_pow, Real.sq_sqrt (maskWeight_nonneg hp0.le hp1.le D)]
        have hR2 : ∑ D, (Real.sqrt (maskWeight p D) * U D) ^ 2 = (maskL2 p U) ^ 2 := by
          rw [maskL2_sq hp0.le hp1.le]; refine Finset.sum_congr rfl fun D _ => by rw [mul_pow, Real.sq_sqrt (maskWeight_nonneg hp0.le hp1.le D)]
        rw [hL, hR1, hR2] at h1
        have habs : |∑ D, maskWeight p D * (Err D * U D)| ≤ maskL2 p Err * maskL2 p U :=
          abs_le_of_sq_le_sq (by rw [mul_pow]; exact h1) (mul_nonneg (maskL2_nonneg p Err) (maskL2_nonneg p U))
        linarith [(abs_le.mp habs).1]
      nlinarith [maskL2_nonneg p U]
    -- Also varT ≤ E[(T - μ0)^2] = ‖U + Err‖₂² ≤ (9 / 4) * Var(U)!
    have hvarT_le : varT ≤ (9 / 4 : ℝ) * (maskL2 p U) ^ 2 := by
      have hvar_min : varT ≤ ∑ D : Fin N → Bool, maskWeight p D * (T (applyMaskOut x D) - μ0) ^ 2 := by
        have hpush : ∀ c : ℝ, ∑ z : DelOut N, delOutProb p x z * (T z - c) ^ 2 =
            ∑ D : Fin N → Bool, maskWeight p D * (T (applyMaskOut x D) - c) ^ 2 := fun c => by
          unfold delOutProb; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [Finset.sum_eq_single (applyMaskOut x D)]
          · simp
          · intro z _ hz; simp [Ne.symm hz]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← hpush μ0]
        have hdiff : ∑ z : DelOut N, delOutProb p x z * (T z - μ0) ^ 2 - varT = (μT - μ0) ^ 2 := by
          dsimp only [varT]
          rw [← Finset.sum_sub_distrib]
          have h1 : ∀ z, delOutProb p x z * (T z - μ0) ^ 2 - delOutProb p x z * (T z - μT) ^ 2 =
              2 * (μT - μ0) * (delOutProb p x z * T z) + (μ0 ^ 2 - μT ^ 2) * delOutProb p x z := fun z => by ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, sum_delOutProb]
          change 2 * (μT - μ0) * μT + (μ0 ^ 2 - μT ^ 2) * 1 = (μT - μ0) ^ 2
          ring
        linarith [sq_nonneg (μT - μ0)]
      have hnorm : ∑ D : Fin N → Bool, maskWeight p D * (T (applyMaskOut x D) - μ0) ^ 2 =
          (maskL2 p (fun D => U D + Err D)) ^ 2 := by
        rw [maskL2_sq hp0.le hp1.le]; refine Finset.sum_congr rfl fun D _ => by rw [hT_eq D]
      have htri : maskL2 p (fun D => U D + Err D) ≤ (3 / 2 : ℝ) * maskL2 p U := by
        linarith [maskL2_add_le hp0.le hp1.le U Err]
      have hsq : (maskL2 p (fun D => U D + Err D)) ^ 2 ≤ ((3 / 2 : ℝ) * maskL2 p U) ^ 2 :=
        pow_le_pow_left₀ (maskL2_nonneg p _) htri 2
      linarith [show ((3 / 2 : ℝ) * maskL2 p U) ^ 2 = (9 / 4 : ℝ) * (maskL2 p U) ^ 2 by ring]
    -- Combine hcs, hcov_ge, hvarT_le: (1/4) Var(U)^2 ≤ (9/4) Var(U) * (k2 - k1) * ∑_{i ∈ J} e_i
    have hsum_v : ∑ _i ∈ J, (1 : ℝ) ^ 2 = ((k2 - k1 : ℕ) : ℝ) := by
      simp [hJ_card]
    rw [hsum_v] at hcs
    have hcov_sq : (1 / 4 : ℝ) * ((maskL2 p U) ^ 2) ^ 2 ≤ cov ^ 2 := by
      have h1 : ((1 / 2 : ℝ) * (maskL2 p U) ^ 2) ^ 2 ≤ cov ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcov_ge 2
      linarith [show ((1 / 2 : ℝ) * (maskL2 p U) ^ 2) ^ 2 = (1 / 4 : ℝ) * ((maskL2 p U) ^ 2) ^ 2 by ring]
    have hsum_e_nn : 0 ≤ ∑ i ∈ J, postVar p x i := Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun z _ => mul_nonneg (Finset.sum_nonneg fun D _ => by split_ifs; exact maskWeight_nonneg hp0.le hp1.le D; exact le_rfl) (sq_nonneg _)
    have hstep : (1 / 4 : ℝ) * ((maskL2 p U) ^ 2) ^ 2 ≤
        (9 / 4 : ℝ) * (maskL2 p U) ^ 2 * ((k2 - k1 : ℕ) : ℝ) * ∑ i ∈ J, postVar p x i := by
      calc (1 / 4 : ℝ) * ((maskL2 p U) ^ 2) ^ 2 ≤ cov ^ 2 := hcov_sq
        _ ≤ varT * ((k2 - k1 : ℕ) : ℝ) * ∑ i ∈ J, postVar p x i := hcs
        _ ≤ ((9 / 4 : ℝ) * (maskL2 p U) ^ 2) * ((k2 - k1 : ℕ) : ℝ) * ∑ i ∈ J, postVar p x i := by
            have : 0 ≤ ((k2 - k1 : ℕ) : ℝ) * ∑ i ∈ J, postVar p x i := mul_nonneg (Nat.cast_nonneg _) hsum_e_nn
            nlinarith
    have hcancel : (1 / 4 : ℝ) * (maskL2 p U) ^ 2 ≤ (9 / 4 : ℝ) * ((k2 - k1 : ℕ) : ℝ) * ∑ i ∈ J, postVar p x i := by
      nlinarith
    rw [hvarU] at hcancel
    have hk_pos : (0 : ℝ) < ((k2 - k1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp_div : p * (1 - p) / 9 ≤ ∑ i ∈ J, postVar p x i := by nlinarith
    linarith
  -- Sum hpair_bound over the pairwise disjoint intervals J_ℓ for ℓ : Fin (R.card / 2)!
  let J_of (ℓ : Fin (R.card / 2)) : Finset (Fin N) :=
    Finset.univ.filter (fun i : Fin N => (emb ⟨2 * ℓ.1, by omega⟩).1 * W ≤ i.1 ∧ i.1 < (emb ⟨2 * ℓ.1 + 1, by omega⟩).1 * W)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (R.card / 2))) J_of := by
    intro ℓ₁ _ ℓ₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]; intro i h1 h2
    simp only [J_of, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : (emb ⟨2 * ℓ₁.1 + 1, by omega⟩).1 ≤ (emb ⟨2 * ℓ₂.1, by omega⟩).1 :=
        emb.monotone (show (⟨2 * ℓ₁.1 + 1, by omega⟩ : Fin R.card) ≤ ⟨2 * ℓ₂.1, by omega⟩ by simp [Fin.le_def]; omega)
      have : (emb ⟨2 * ℓ₁.1 + 1, by omega⟩).1 * W ≤ (emb ⟨2 * ℓ₂.1, by omega⟩).1 * W := Nat.mul_le_mul_right W hle
      omega
    · have hle : (emb ⟨2 * ℓ₂.1 + 1, by omega⟩).1 ≤ (emb ⟨2 * ℓ₁.1, by omega⟩).1 :=
        emb.monotone (show (⟨2 * ℓ₂.1 + 1, by omega⟩ : Fin R.card) ≤ ⟨2 * ℓ₁.1, by omega⟩ by simp [Fin.le_def]; omega)
      have : (emb ⟨2 * ℓ₂.1 + 1, by omega⟩).1 * W ≤ (emb ⟨2 * ℓ₁.1, by omega⟩).1 * W := Nat.mul_le_mul_right W hle
      omega
  have hsum_disj : ∑ ℓ : Fin (R.card / 2), ∑ i ∈ J_of ℓ, postVar p x i ≤ ∑ i : Fin N, postVar p x i := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg fun i =>
      Finset.sum_nonneg fun z _ => mul_nonneg (Finset.sum_nonneg fun D _ => by split_ifs; exact maskWeight_nonneg hp0.le hp1.le D; exact le_rfl) (sq_nonneg _)
  have hsum_lb : ((R.card / 2 : ℕ) : ℝ) * (a * (1 - b) / 9) ≤ ∑ ℓ : Fin (R.card / 2), ∑ i ∈ J_of ℓ, postVar p x i := by
    calc ((R.card / 2 : ℕ) : ℝ) * (a * (1 - b) / 9)
        = ∑ _ℓ : Fin (R.card / 2), (a * (1 - b) / 9) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ ℓ : Fin (R.card / 2), ∑ i ∈ J_of ℓ, postVar p x i := Finset.sum_le_sum fun ℓ _ => hpair_bound ℓ
  -- Since R.card ≥ ρ m / 4 and m ≥ 16 / ρ, we have R.card / 2 ≥ ρ m / 16!
  have hhalf : ρ * (m : ℝ) / 16 ≤ ((R.card / 2 : ℕ) : ℝ) := by
    have h1 : (R.card : ℝ) ≤ 2 * ((R.card / 2 : ℕ) : ℝ) + 1 := by
      have : R.card ≤ 2 * (R.card / 2) + 1 := by omega
      exact_mod_cast this
    have h2 : 16 ≤ ρ * (m : ℝ) := by rw [div_le_iff₀ hρ0] at hm_rho; linarith
    linarith
  calc ρ * a * (1 - b) * (m : ℝ) / 144
      = (ρ * (m : ℝ) / 16) * (a * (1 - b) / 9) := by ring
    _ ≤ ((R.card / 2 : ℕ) : ℝ) * (a * (1 - b) / 9) := mul_le_mul_of_nonneg_right hhalf (by positivity)
    _ ≤ ∑ ℓ : Fin (R.card / 2), ∑ i ∈ J_of ℓ, postVar p x i := hsum_lb
    _ ≤ ∑ i : Fin N, postVar p x i := hsum_disj

/-! ### Case B: Balanced cells and adjacent-swap covariance identity -/

/-- Exact adjacent-swap covariance identity (eq. (278)):
For any `i : Fin N` with `i.1 + 1 < N`,
`Cov(T_I, D_i - D_{i+1}) = p(1-p) (x_i - x_{i+1}) 𝔼[g(((S_i + 1)/p - k) / W)]`
(where `S_i = cumSurv D i.1` is the number of survivors strictly before `i`). -/
lemma cov_cellStat_adj_swap {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k W : ℕ) {N : ℕ}
    (x : Word N) (i : Fin N) (hi : i.1 + 1 < N) :
    let i1 : Fin N := ⟨i.1 + 1, hi⟩
    let μT : ℝ := ∑ z : DelOut N, delOutProb p x z * cellStat p k W z
    (∑ D : Fin N → Bool, maskWeight p D * (cellStat p k W (applyMaskOut x D) - μT) *
      (((if D i then (1 : ℝ) else 0) - p) - ((if D i1 then (1 : ℝ) else 0) - p))) =
      p * (1 - p) * ((if x i then (1 : ℝ) else 0) - (if x i1 then (1 : ℝ) else 0)) *
        ∑ D : Fin N → Bool, maskWeight p D *
          triG ((((cumSurv D i.1 : ℝ) + 1) / p - (k : ℝ)) / (W : ℝ)) := by
  classical
  intro i1 μT
  have hi_ne : i ≠ i1 := fun h => by have := congr_arg Fin.val h; dsimp [i1] at this; omega
  -- First, E[D_i - D_{i+1}] = 0 so subtracting μT drops out
  have hE0 : ∑ D : Fin N → Bool, maskWeight p D *
      ((if D i then (1 : ℝ) else 0) - (if D i1 then (1 : ℝ) else 0)) = 0 := by
    have hcoord : ∀ idx : Fin N, ∑ D : Fin N → Bool, maskWeight p D * (if D idx then (1 : ℝ) else 0) = p := fun idx => by
      have hprod : ∀ D : Fin N → Bool, maskWeight p D * (if D idx then (1 : ℝ) else 0) =
          ∏ j : Fin N, if j = idx then (if D j then p else (0 : ℝ)) else (if D j then p else 1 - p) := fun D => by
        unfold maskWeight
        rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin N => if D j = true then p else 1 - p) (Finset.mem_univ idx),
            ← Finset.mul_prod_erase Finset.univ (fun j : Fin N => if j = idx then (if D j = true then p else (0 : ℝ)) else if D j = true then p else 1 - p) (Finset.mem_univ idx)]
        simp only [↓reduceIte]
        have he : ∏ j ∈ Finset.univ.erase idx, (if j = idx then (if D j then p else (0 : ℝ)) else if D j then p else 1 - p) =
            ∏ j ∈ Finset.univ.erase idx, (if D j then p else 1 - p) :=
          Finset.prod_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
        rw [he]; cases D idx <;> simp
      simp_rw [hprod]
      rw [(Fintype.prod_sum (fun j (b : Bool) => if j = idx then (if b then p else (0 : ℝ)) else (if b then p else 1 - p))).symm]
      rw [Finset.prod_eq_single idx]
      · rw [Fintype.sum_bool]; simp
      · intro j _ hji; rw [Fintype.sum_bool]; simp [hji]
      · intro h; exact absurd (Finset.mem_univ idx) h
    have hsub : ∑ D : Fin N → Bool, maskWeight p D * ((if D i then (1 : ℝ) else 0) - (if D i1 then (1 : ℝ) else 0)) =
        (∑ D : Fin N → Bool, maskWeight p D * (if D i then (1 : ℝ) else 0)) -
        (∑ D : Fin N → Bool, maskWeight p D * (if D i1 then (1 : ℝ) else 0)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun D _ => by ring
    rw [hsub, hcoord i, hcoord i1, sub_self]
  have hlhs_simp :
      (∑ D : Fin N → Bool, maskWeight p D * (cellStat p k W (applyMaskOut x D) - μT) *
        (((if D i then (1 : ℝ) else 0) - p) - ((if D i1 then (1 : ℝ) else 0) - p))) =
      ∑ D : Fin N → Bool, maskWeight p D * cellStat p k W (applyMaskOut x D) *
        ((if D i then (1 : ℝ) else 0) - (if D i1 then (1 : ℝ) else 0)) := by
    have h1 : ∀ D : Fin N → Bool,
        maskWeight p D * (cellStat p k W (applyMaskOut x D) - μT) *
          (((if D i then (1 : ℝ) else 0) - p) - ((if D i1 then (1 : ℝ) else 0) - p)) =
        maskWeight p D * cellStat p k W (applyMaskOut x D) * ((if D i then (1 : ℝ) else 0) - (if D i1 then (1 : ℝ) else 0)) -
        μT * (maskWeight p D * ((if D i then (1 : ℝ) else 0) - (if D i1 then (1 : ℝ) else 0))) := fun D => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hE0, mul_zero, sub_zero]
  rw [hlhs_simp]
  -- Swap involution on Fin N → Bool exchanging coordinates i and i1
  let swapD : (Fin N → Bool) → (Fin N → Bool) := fun D j =>
    if j = i then D i1 else if j = i1 then D i else D j
  have hswap_invol : Function.Involutive swapD := fun D => by
    funext j; dsimp only [swapD]
    by_cases h1 : j = i
    · subst h1; simp only [↓reduceIte, hi_ne.symm]
    · by_cases h2 : j = i1
      · subst h2; simp only [↓reduceIte, hi_ne, hi_ne.symm]
      · simp [h1, h2]
  have hswap_w : ∀ D : Fin N → Bool, maskWeight p (swapD D) = maskWeight p D := fun D => by
    unfold maskWeight
    refine Finset.prod_bij (fun j _ => if j = i then i1 else if j = i1 then i else j)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by
        by_cases ha1 : a = i <;> by_cases ha2 : a = i1 <;>
        by_cases hb1 : b = i <;> by_cases hb2 : b = i1 <;>
        simp_all [hi_ne, hi_ne.symm])
      (fun j _ => ⟨if j = i then i1 else if j = i1 then i else j, Finset.mem_univ _, by
        by_cases h1 : j = i
        · subst h1; simp [hi_ne.symm]
        · by_cases h2 : j = i1
          · subst h2; simp [hi_ne]
          · simp [h1, h2]⟩)
      (fun j _ => by
        by_cases h1 : j = i
        · subst h1; simp [swapD, hi_ne]
        · by_cases h2 : j = i1
          · subst h2; simp [swapD, hi_ne.symm]
          · simp [swapD, h1, h2])
  -- Key identity: when D i = true and D i1 = false, T_I(D) - T_I(swapD D) = (x_i - x_{i1}) * triG(((cumSurv D i + 1)/p - k)/W)!
  have hdiff_swap : ∀ D : Fin N → Bool, D i = true → D i1 = false →
      cellStat p k W (applyMaskOut x D) - cellStat p k W (applyMaskOut x (swapD D)) =
      ((if x i then (1 : ℝ) else 0) - (if x i1 then (1 : ℝ) else 0)) *
        triG ((((cumSurv D i.1 : ℝ) + 1) / p - (k : ℝ)) / (W : ℝ)) := fun D hDi hDi1 => by
    rw [cellStat_applyMaskOut hp0 k W x D, cellStat_applyMaskOut hp0 k W x (swapD D), ← Finset.sum_sub_distrib]
    -- Every coordinate j ∉ {i, i1} has identical D j, x j, and cumSurv D (j.1 + 1) = cumSurv (swapD D) (j.1 + 1)!
    have hcum_other : ∀ j : Fin N, j ≠ i → j ≠ i1 → cumSurv (swapD D) (j.1 + 1) = cumSurv D (j.1 + 1) := fun j hji hji1 => by
      unfold cumSurv
      by_cases hlt : j.1 < i.1
      · congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hu : u.1 < j.1 + 1 → u ≠ i ∧ u ≠ i1 := fun h =>
          ⟨fun he => by rw [he] at h; omega, fun he => by rw [he] at h; dsimp [i1] at h; omega⟩
        constructor
        · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; have ⟨a, b⟩ := hu h1; simpa [swapD, a, b] using h2
        · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; have ⟨a, b⟩ := hu h1; simpa [swapD, a, b] using h2
      · -- j.1 > i.1 + 1, so both i and i1 are < j.1 + 1; swapD just swaps them inside the filter!
        have hgt : i.1 + 1 < j.1 := by
          have : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
          have : j.1 ≠ i.1 + 1 := fun h => hji1 (Fin.ext h)
          omega
        refine Finset.card_bij (fun (u : Fin N) _ => if u = i then i1 else if u = i1 then i else u)
          (fun u hu => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            by_cases h1 : u = i
            · subst h1; simp only [↓reduceIte]; exact ⟨by dsimp [i1]; omega, by simpa [swapD, hi_ne] using hu.2⟩
            · by_cases h2 : u = i1
              · subst h2; simp only [hi_ne.symm, ↓reduceIte]; exact ⟨by omega, by simpa [swapD, hi_ne.symm] using hu.2⟩
              · simp only [h1, h2, ↓reduceIte]; exact ⟨hu.1, by simpa [swapD, h1, h2] using hu.2⟩)
          (fun a _ b _ h => by
            by_cases ha1 : a = i <;> by_cases ha2 : a = i1 <;>
            by_cases hb1 : b = i <;> by_cases hb2 : b = i1 <;>
            simp_all [hi_ne, hi_ne.symm])
          (fun u hu => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            refine ⟨if u = i then i1 else if u = i1 then i else u, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases h1 : u = i
              · subst h1; simp only [↓reduceIte]; exact ⟨by dsimp [i1]; omega, by simp [swapD, hi_ne.symm, hu.2]⟩
              · by_cases h2 : u = i1
                · subst h2; simp only [hi_ne.symm, ↓reduceIte]; exact ⟨by omega, by simp [swapD, hu.2]⟩
                · simp only [h1, h2, ↓reduceIte]; exact ⟨hu.1, by simp [swapD, h1, h2, hu.2]⟩
            · by_cases h1 : u = i
              · subst h1; simp [hi_ne.symm]
              · by_cases h2 : u = i1
                · subst h2; simp [hi_ne]
                · simp [h1, h2]) |>.trans rfl
    rw [Finset.sum_eq_add i i1 hi_ne]
    · -- Only i (active in D) and i1 (active in swapD D) survive!
      have hsDi : swapD D i = false := by simp [swapD, hDi1]
      have hsDi1 : swapD D i1 = true := by simp [swapD, hi_ne.symm, hDi]
      have hcum_i : cumSurv D (i.1 + 1) = cumSurv D i.1 + 1 := by
        unfold cumSurv
        have hpart : Finset.univ.filter (fun u : Fin N => u.1 < i.1 + 1 ∧ D u = true) =
            insert i (Finset.univ.filter (fun u : Fin N => u.1 < i.1 ∧ D u = true)) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hui : u = i
            · left; exact hui
            · right; exact ⟨by have : u.1 ≠ i.1 := fun h => hui (Fin.ext h); omega, h2⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨Nat.lt_succ_self _, hDi⟩
            · exact ⟨by omega, h2⟩
        rw [hpart, Finset.card_insert_of_notMem (by simp)]
      have hcum_i1 : cumSurv (swapD D) (i1.1 + 1) = cumSurv D i.1 + 1 := by
        unfold cumSurv
        have hpart : Finset.univ.filter (fun u : Fin N => u.1 < i1.1 + 1 ∧ swapD D u = true) =
            insert i1 (Finset.univ.filter (fun u : Fin N => u.1 < i.1 ∧ D u = true)) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hui1 : u = i1
            · left; exact hui1
            · by_cases hui : u = i
              · subst hui; simp [hsDi] at h2
              · right
                have hu1 : u.1 ≠ i.1 := fun h => hui (Fin.ext h)
                have hu2 : u.1 ≠ i.1 + 1 := fun h => hui1 (Fin.ext h)
                dsimp [i1] at h1
                exact ⟨by omega, by simpa [swapD, hui, hui1] using h2⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨Nat.lt_succ_self _, hsDi1⟩
            · have hui : u ≠ i := fun h => by rw [h] at h1; omega
              have hui1 : u ≠ i1 := fun h => by rw [h] at h1; dsimp [i1] at h1; omega
              exact ⟨by dsimp [i1]; omega, by simpa [swapD, hui, hui1] using h2⟩
        rw [hpart, Finset.card_insert_of_notMem (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, i1]; omega)]
      have harg_i : ((i.1 + 1 : ℝ) - (k : ℝ) + driftR p D (i.1 + 1) / p) / (W : ℝ) =
          (((cumSurv D i.1 : ℝ) + 1) / p - (k : ℝ)) / (W : ℝ) := by
        unfold driftR; rw [hcum_i]; push_cast; field_simp [hp0.ne']; ring
      have harg_i1 : ((i1.1 + 1 : ℝ) - (k : ℝ) + driftR p (swapD D) (i1.1 + 1) / p) / (W : ℝ) =
          (((cumSurv D i.1 : ℝ) + 1) / p - (k : ℝ)) / (W : ℝ) := by
        unfold driftR; rw [hcum_i1]; push_cast; field_simp [hp0.ne']; ring
      simp only [hDi, hDi1, hsDi, hsDi1, ↓reduceIte, Bool.false_eq_true, one_mul, zero_mul,
        sub_zero, zero_sub, harg_i, harg_i1]
      ring
    · intro j _ hne
      have hji : j ≠ i := hne.1
      have hji1 : j ≠ i1 := hne.2
      have hDj : swapD D j = D j := by simp [swapD, hji, hji1]
      have hRj : driftR p (swapD D) (j.1 + 1) = driftR p D (j.1 + 1) := by
        unfold driftR; rw [hcum_other j hji hji1]
      rw [hDj, hRj, sub_self]
    · intro h; exact absurd (Finset.mem_univ i) h
    · intro h; exact absurd (Finset.mem_univ i1) h
  -- Now split LHS over (D i, D i1) ∈ {(true, false), (false, true)} and pair D ↔ swapD D!
  have hpair_lhs :
      ∑ D : Fin N → Bool, maskWeight p D * cellStat p k W (applyMaskOut x D) *
        ((if D i then (1 : ℝ) else 0) - (if D i1 then (1 : ℝ) else 0)) =
      ∑ D ∈ Finset.univ.filter (fun D : Fin N → Bool => D i = true ∧ D i1 = false),
        maskWeight p D * (cellStat p k W (applyMaskOut x D) - cellStat p k W (applyMaskOut x (swapD D))) := by
    let S_tf := Finset.univ.filter (fun D : Fin N → Bool => D i = true ∧ D i1 = false)
    let S_ft := Finset.univ.filter (fun D : Fin N → Bool => D i = false ∧ D i1 = true)
    have hS_disj : Disjoint S_tf S_ft := by
      rw [Finset.disjoint_left]; intro D h1 h2
      simp only [S_tf, S_ft, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1.1] at h2; cases h2.1
    have hrest : ∑ D : Fin N → Bool, maskWeight p D * cellStat p k W (applyMaskOut x D) *
        ((if D i then (1 : ℝ) else 0) - (if D i1 then (1 : ℝ) else 0)) =
        ∑ D ∈ S_tf ∪ S_ft, maskWeight p D * cellStat p k W (applyMaskOut x D) *
          ((if D i then (1 : ℝ) else 0) - (if D i1 then (1 : ℝ) else 0)) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun D _ hD => ?_
      simp only [Finset.mem_union, S_tf, S_ft, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hD
      cases h1 : D i <;> cases h2 : D i1 <;> simp [h1, h2] at hD ⊢
    rw [hrest, Finset.sum_union hS_disj]
    have hsum_tf : ∑ D ∈ S_tf, maskWeight p D * cellStat p k W (applyMaskOut x D) *
        ((if D i then (1 : ℝ) else 0) - (if D i1 then (1 : ℝ) else 0)) =
        ∑ D ∈ S_tf, maskWeight p D * cellStat p k W (applyMaskOut x D) := by
      refine Finset.sum_congr rfl fun D hD => ?_
      have := (Finset.mem_filter.mp hD).2; simp [this.1, this.2]
    have hsum_ft : ∑ D ∈ S_ft, maskWeight p D * cellStat p k W (applyMaskOut x D) *
        ((if D i then (1 : ℝ) else 0) - (if D i1 then (1 : ℝ) else 0)) =
        -∑ D ∈ S_tf, maskWeight p D * cellStat p k W (applyMaskOut x (swapD D)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun D _ => swapD D)
        (fun D hD => by
          have := (Finset.mem_filter.mp hD).2
          simp only [S_tf, Finset.mem_filter, Finset.mem_univ, true_and, swapD, hi_ne.symm, ↓reduceIte, this.1, this.2, and_self])
        (fun a _ b _ h => hswap_invol.injective h)
        (fun D hD => by
          have := (Finset.mem_filter.mp hD).2
          exact ⟨swapD D, by simp only [S_ft, Finset.mem_filter, Finset.mem_univ, true_and, swapD, hi_ne.symm, ↓reduceIte, this.1, this.2, and_self], hswap_invol D⟩)
        (fun D hD => by
          have := (Finset.mem_filter.mp hD).2
          rw [hswap_w D, hswap_invol D]
          simp [this.1, this.2])
    rw [hsum_tf, hsum_ft, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun D _ => by ring
  rw [hpair_lhs]
  have hsubst : ∑ D ∈ Finset.univ.filter (fun D : Fin N → Bool => D i = true ∧ D i1 = false),
      maskWeight p D * (cellStat p k W (applyMaskOut x D) - cellStat p k W (applyMaskOut x (swapD D))) =
      ((if x i then (1 : ℝ) else 0) - (if x i1 then (1 : ℝ) else 0)) *
        ∑ D : Fin N → Bool, maskWeight p D *
          (if D i = true ∧ D i1 = false then (1 : ℝ) else 0) *
          triG ((((cumSurv D i.1 : ℝ) + 1) / p - (k : ℝ)) / (W : ℝ)) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun D _ => ?_
    by_cases hD : D i = true ∧ D i1 = false
    · rw [if_pos hD, if_pos hD, hdiff_swap D hD.1 hD.2]; ring
    · rw [if_neg hD, if_neg hD]; ring
  rw [hsubst]
  -- Independence of (D i, D i1) (coords ≥ i.1) from cumSurv D i.1 (coords < i.1)!
  have hindep := mask_expect_indep_split p i.1
    (fun D : Fin N → Bool => triG ((((cumSurv D i.1 : ℝ) + 1) / p - (k : ℝ)) / (W : ℝ)))
    (fun D : Fin N → Bool => if D i = true ∧ D i1 = false then (1 : ℝ) else 0)
    (fun D₁ D₂ h => by
      have hcum_eq : cumSurv D₁ i.1 = cumSurv D₂ i.1 := by
        unfold cumSurv; congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← h u h1]; exact h2⟩, fun ⟨h1, h2⟩ => ⟨h1, by rw [h u h1]; exact h2⟩⟩
      rw [hcum_eq])
    (fun D₁ D₂ h => by
      rw [h i le_rfl, h i1 (by dsimp [i1]; omega)])
  have hprob_tf : ∑ D : Fin N → Bool, maskWeight p D * (if D i = true ∧ D i1 = false then (1 : ℝ) else 0) =
      p * (1 - p) := by
    have hprod : ∀ D : Fin N → Bool, maskWeight p D * (if D i = true ∧ D i1 = false then (1 : ℝ) else 0) =
        ∏ j : Fin N, if j = i then (if D j then p else (0 : ℝ))
          else if j = i1 then (if D j then (0 : ℝ) else 1 - p)
          else (if D j then p else 1 - p) := fun D => by
      unfold maskWeight
      have hi1_mem : i1 ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i1⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin N => if D j = true then p else 1 - p) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun j : Fin N => if D j = true then p else 1 - p) hi1_mem,
          ← Finset.mul_prod_erase Finset.univ (fun j : Fin N => if j = i then (if D j = true then p else (0 : ℝ)) else if j = i1 then (if D j = true then (0 : ℝ) else 1 - p) else if D j = true then p else 1 - p) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun j : Fin N => if j = i then (if D j = true then p else (0 : ℝ)) else if j = i1 then (if D j = true then (0 : ℝ) else 1 - p) else if D j = true then p else 1 - p) hi1_mem]
      simp only [↓reduceIte, hi_ne.symm]
      have he : ∏ j ∈ (Finset.univ.erase i).erase i1,
            (if j = i then (if D j then p else (0 : ℝ)) else if j = i1 then (if D j then (0 : ℝ) else 1 - p) else if D j then p else 1 - p) =
          ∏ j ∈ (Finset.univ.erase i).erase i1, (if D j then p else 1 - p) :=
        Finset.prod_congr rfl fun j hj => by
          have hj1 : j ≠ i1 := Finset.ne_of_mem_erase hj
          have hj0 : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          simp [hj0, hj1]
      rw [he]
      cases D i <;> cases D i1 <;> simp <;> ring
    simp_rw [hprod]
    rw [(Fintype.prod_sum (fun j (b : Bool) => if j = i then (if b then p else (0 : ℝ)) else if j = i1 then (if b then (0 : ℝ) else 1 - p) else (if b then p else 1 - p))).symm]
    have hi1_mem : i1 ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i1⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ hi1_mem]
    have he : ∏ j ∈ (Finset.univ.erase i).erase i1,
        ∑ b : Bool, (if j = i then (if b then p else (0 : ℝ)) else if j = i1 then (if b then (0 : ℝ) else 1 - p) else if b then p else 1 - p) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hj1 : j ≠ i1 := Finset.ne_of_mem_erase hj
      have hj0 : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      rw [Fintype.sum_bool]; simp [hj0, hj1]
    rw [he, mul_one, Fintype.sum_bool, Fintype.sum_bool]
    simp [hi_ne.symm]
  have hreord : ∑ D : Fin N → Bool, maskWeight p D * (if D i = true ∧ D i1 = false then (1 : ℝ) else 0) *
      triG ((((cumSurv D i.1 : ℝ) + 1) / p - (k : ℝ)) / (W : ℝ)) =
      ∑ D : Fin N → Bool, maskWeight p D *
        (triG ((((cumSurv D i.1 : ℝ) + 1) / p - (k : ℝ)) / (W : ℝ)) * (if D i = true ∧ D i1 = false then (1 : ℝ) else 0)) :=
    Finset.sum_congr rfl fun D _ => by ring
  rw [hreord, hindep, hprob_tf]; ring

set_option maxHeartbeats 1600000 in
/-- **Case B lower bound (eq. (299)):** If fewer than `ρ m² / 4` of the `m²` cells of length
`W = m⁴` are large (`|h_I| > K / √m`), and `x` has at least `ρ N` adjacent transitions, then
`∑ j, postVar p x j ≥ ρ a² (1 - b)² δ² / (32 (K/2 + C₀)²) * m` where `δ = ρ / 16`. -/
lemma multiscale_caseB (hDoob : DoobMaximalBernoulli)
    {a b ρ p : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hp_lo : a ≤ p) (hp_hi : p ≤ b)
    {m : ℕ} (hm2 : 2 ≤ m) (hmeven : Even m)
    (hm_delta : 2 / (a * (ρ / 16)) ≤ (m : ℝ))
    (hm4_rho : 24 / ρ ≤ (m ^ 4 : ℝ))
    (x : Word (m ^ 6)) (htrans : ρ * (m ^ 6 : ℝ) ≤ (adjTransitions x : ℝ)) :
    let W := m ^ 4
    let C₀ : ℝ := 16 / a ^ 2 + 13 / (2 * a) + 5 / 4
    let K : ℝ := 4 * C₀ / Real.sqrt (a * (1 - b))
    let δ : ℝ := ρ / 16
    let largeCells : Finset (Fin (m ^ 2)) :=
      Finset.univ.filter (fun c : Fin (m ^ 2) => K / Real.sqrt (m : ℝ) < |cellImbalance x (c.1 * W) W|)
    (largeCells.card : ℝ) < ρ * (m ^ 2 : ℝ) / 4 →
    ρ * a ^ 2 * (1 - b) ^ 2 * δ ^ 2 / (32 * (K / 2 + C₀) ^ 2) * (m : ℝ) ≤
      ∑ j : Fin (m ^ 6), postVar p x j := by
  classical
  intro W C₀ K δ largeCells hsmall
  let N := m ^ 6
  have hp0 : 0 < p := lt_of_lt_of_le ha0 hp_lo
  have hp1 : p < 1 := lt_of_le_of_lt hp_hi hb1
  have hab_pos : 0 < a * (1 - b) := mul_pos ha0 (by linarith)
  have hv_ge : a * (1 - b) ≤ p * (1 - p) := by nlinarith
  have hv_pos : 0 < p * (1 - p) := lt_of_lt_of_le hab_pos hv_ge
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm2R : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm2
  have hW_pos : (0 : ℝ) < W := by dsimp [W]; positivity
  have hN_pos : (0 : ℝ) < N := by dsimp [N]; positivity
  have hC0_pos : 0 < C₀ := by dsimp [C₀]; positivity
  have hK_pos : 0 < K := div_pos (by positivity) (Real.sqrt_pos.mpr hab_pos)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hW_nat : 0 < W := by dsimp [W]; positivity
  have hN_eq : N = m ^ 2 * W := by dsimp [N, W]; ring
  have hi_div : ∀ i : Fin (N - 1), i.1 / W < m ^ 2 := fun i =>
    Nat.div_lt_of_lt_mul (by have := i.2; rw [mul_comm]; omega)
  -- Good transition indices: i : Fin (N - 1) with x_i ≠ x_{i+1}, cell c = i / W not large,
  -- and δ W ≤ (i % W) + 1 ≤ (1 - δ) W - 1.
  let allTrans : Finset (Fin (N - 1)) :=
    Finset.univ.filter (fun i : Fin (N - 1) => x ⟨i.1, by omega⟩ ≠ x ⟨i.1 + 1, by omega⟩)
  let inLarge : Finset (Fin (N - 1)) :=
    Finset.univ.filter (fun i : Fin (N - 1) => (⟨i.1 / W, hi_div i⟩ : Fin (m ^ 2)) ∈ largeCells)
  let nearBdry : Finset (Fin (N - 1)) :=
    Finset.univ.filter (fun i : Fin (N - 1) =>
      ¬(δ * (W : ℝ) ≤ ((i.1 % W : ℕ) : ℝ) + 1 ∧ ((i.1 % W : ℕ) : ℝ) + 1 ≤ (1 - δ) * (W : ℝ) - 1))
  let good : Finset (Fin (N - 1)) := allTrans \ (inLarge ∪ nearBdry)
  -- Bound |inLarge| ≤ largeCells.card * W < ρ N / 4
  have hinLarge_card : (inLarge.card : ℝ) ≤ (largeCells.card : ℝ) * (W : ℝ) := by
    have hnat : inLarge.card ≤ largeCells.card * W := by
      have hsub : inLarge ⊆ largeCells.biUnion (fun c =>
          Finset.univ.filter (fun i : Fin (N - 1) => i.1 / W = c.1)) := by
        intro i hi
        simp only [inLarge, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_biUnion.mpr ⟨⟨i.1 / W, _⟩, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      calc inLarge.card
          ≤ (largeCells.biUnion (fun c => Finset.univ.filter (fun i : Fin (N - 1) => i.1 / W = c.1))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ c ∈ largeCells, (Finset.univ.filter (fun i : Fin (N - 1) => i.1 / W = c.1)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ largeCells, W := by
            refine Finset.sum_le_sum fun c _ => ?_
            have hinj : ∀ a ∈ Finset.univ.filter (fun i : Fin (N - 1) => i.1 / W = c.1),
                ∀ b ∈ Finset.univ.filter (fun i : Fin (N - 1) => i.1 / W = c.1),
                a.1 % W = b.1 % W → a = b := fun a ha b hb hmod => by
              have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              exact Fin.ext (by
                rw [← Nat.div_add_mod a.1 W, ← Nat.div_add_mod b.1 W, ha', hb', hmod])
            calc (Finset.univ.filter (fun i : Fin (N - 1) => i.1 / W = c.1)).card
                ≤ (Finset.univ : Finset (Fin W)).card :=
                  Finset.card_le_card_of_injOn (fun i => ⟨i.1 % W, Nat.mod_lt _ hW_nat⟩)
                    (fun _ _ => Finset.mem_univ _)
                    (fun a ha b hb h => hinj a ha b hb (congr_arg Fin.val h))
              _ = W := by simp
        _ = largeCells.card * W := by rw [Finset.sum_const, smul_eq_mul]
    exact_mod_cast hnat
  -- Bound |nearBdry| ≤ m^2 * (2 δ W + 3) = 2 δ N + 3 m^2 ≤ ρ N / 4
  have hnearBdry_card : (nearBdry.card : ℝ) ≤ (m ^ 2 : ℝ) * (2 * δ * (W : ℝ) + 3) := by
    let badRem : Finset (Fin W) := Finset.univ.filter (fun r : Fin W =>
      ¬(δ * (W : ℝ) ≤ (r.1 : ℝ) + 1 ∧ (r.1 : ℝ) + 1 ≤ (1 - δ) * (W : ℝ) - 1))
    have hbadRem_card : (badRem.card : ℝ) ≤ 2 * δ * (W : ℝ) + 3 := by
      let S1 := Finset.univ.filter (fun r : Fin W => (r.1 : ℝ) + 1 < δ * (W : ℝ))
      let S2 := Finset.univ.filter (fun r : Fin W => (1 - δ) * (W : ℝ) - 1 < (r.1 : ℝ) + 1)
      have hsub : badRem ⊆ S1 ∪ S2 := by
        intro r hr
        simp only [badRem, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hr
        simp only [Finset.mem_union, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hr
      have hS1 : (S1.card : ℝ) ≤ δ * (W : ℝ) := by
        have hnat : S1.card ≤ Nat.floor (δ * (W : ℝ)) := by
          have hsub1 : S1.image Fin.val ⊆ Finset.range (Nat.floor (δ * (W : ℝ))) := by
            intro k hk
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
            have hr' := (Finset.mem_filter.mp hr).2
            rw [Finset.mem_range]
            have hlt : (r.1 + 1 : ℕ) ≤ Nat.floor (δ * (W : ℝ)) :=
              Nat.le_floor (by push_cast; linarith)
            omega
          calc S1.card = (S1.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ ≤ (Finset.range (Nat.floor (δ * (W : ℝ)))).card := Finset.card_le_card hsub1
            _ = Nat.floor (δ * (W : ℝ)) := Finset.card_range _
        exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))
      have hS2 : (S2.card : ℝ) ≤ δ * (W : ℝ) + 3 := by
        have hnat : S2.card ≤ Nat.floor (δ * (W : ℝ)) + 3 := by
          have hsub2 : S2.image (fun r : Fin W => W - 1 - r.1) ⊆ Finset.range (Nat.floor (δ * (W : ℝ)) + 3) := by
            intro k hk
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
            have hr' := (Finset.mem_filter.mp hr).2
            rw [Finset.mem_range]
            have hlt : ((W - 1 - r.1 : ℕ) : ℝ) < δ * (W : ℝ) + 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; linarith
            have hfl : W - 1 - r.1 ≤ Nat.floor (δ * (W : ℝ)) + 1 := by
              have := Nat.lt_floor_add_one (δ * (W : ℝ))
              have h1 : ((W - 1 - r.1 : ℕ) : ℝ) < ((Nat.floor (δ * (W : ℝ)) + 2 : ℕ) : ℝ) := by push_cast; linarith
              have h2 : W - 1 - r.1 < Nat.floor (δ * (W : ℝ)) + 2 := Nat.cast_lt.mp h1
              omega
            omega
          have hinj : Set.InjOn (fun r : Fin W => W - 1 - r.1) S2 := fun a _ b _ h =>
            Fin.ext (by have := a.2; have := b.2; dsimp only at h; omega)
          calc S2.card = (S2.image (fun r : Fin W => W - 1 - r.1)).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range (Nat.floor (δ * (W : ℝ)) + 3)).card := Finset.card_le_card hsub2
            _ = Nat.floor (δ * (W : ℝ)) + 3 := Finset.card_range _
        have h1 : (S2.card : ℝ) ≤ (Nat.floor (δ * (W : ℝ)) : ℝ) + 3 := by exact_mod_cast hnat
        linarith [Nat.floor_le (by positivity : 0 ≤ δ * (W : ℝ))]
      have hcard : (badRem.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S1 S2)
      linarith
    have hnat : nearBdry.card ≤ m ^ 2 * badRem.card := by
      have hinj : Set.InjOn (fun i : Fin (N - 1) =>
          ((⟨i.1 / W, hi_div i⟩ : Fin (m ^ 2)),
           (⟨i.1 % W, Nat.mod_lt _ hW_nat⟩ : Fin W))) nearBdry := fun a _ b _ h => by
        have h1 := congr_arg (fun p => p.1.1) h
        have h2 := congr_arg (fun p => p.2.1) h
        dsimp only at h1 h2
        exact Fin.ext (by rw [← Nat.div_add_mod a.1 W, ← Nat.div_add_mod b.1 W, h1, h2])
      have hmaps : ∀ i ∈ nearBdry,
          ((⟨i.1 / W, hi_div i⟩ : Fin (m ^ 2)),
           (⟨i.1 % W, Nat.mod_lt _ hW_nat⟩ : Fin W)) ∈ (Finset.univ : Finset (Fin (m ^ 2))) ×ˢ badRem := fun i hi => by
        simp only [Finset.mem_product, Finset.mem_univ, true_and, badRem, Finset.mem_filter]
        exact (Finset.mem_filter.mp hi).2
      calc nearBdry.card
          ≤ ((Finset.univ : Finset (Fin (m ^ 2))) ×ˢ badRem).card := Finset.card_le_card_of_injOn _ hmaps hinj
        _ = m ^ 2 * badRem.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    calc (nearBdry.card : ℝ)
        ≤ (m ^ 2 : ℝ) * (badRem.card : ℝ) := by exact_mod_cast hnat
      _ ≤ (m ^ 2 : ℝ) * (2 * δ * (W : ℝ) + 3) := mul_le_mul_of_nonneg_left hbadRem_card (by positivity)
  have hgood_card : ρ * (N : ℝ) / 2 ≤ (good.card : ℝ) := by
    have hcard_ge : (allTrans.card : ℝ) - (inLarge.card : ℝ) - (nearBdry.card : ℝ) ≤ (good.card : ℝ) := by
      have h1 : allTrans.card ≤ good.card + (inLarge ∪ nearBdry).card := by
        have hsub : allTrans ⊆ good ∪ (inLarge ∪ nearBdry) := by
          intro i hi; by_cases h : i ∈ inLarge ∪ nearBdry
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le inLarge nearBdry
      have h3 : allTrans.card ≤ good.card + inLarge.card + nearBdry.card := by omega
      have h3R : (allTrans.card : ℝ) ≤ (good.card : ℝ) + (inLarge.card : ℝ) + (nearBdry.card : ℝ) := by exact_mod_cast h3
      linarith
    have hN_cast : (N : ℝ) = (m ^ 2 : ℝ) * (W : ℝ) := by exact_mod_cast hN_eq
    have h3m2 : 3 * (m ^ 2 : ℝ) ≤ ρ * (N : ℝ) / 8 := by
      have h1 : 24 ≤ ρ * (W : ℝ) := by
        rw [div_le_iff₀ hρ0] at hm4_rho; dsimp [W]; push_cast; linarith
      rw [hN_cast]; nlinarith [sq_nonneg (m : ℝ)]
    have hnear_le : (nearBdry.card : ℝ) ≤ ρ * (N : ℝ) / 4 := by
      have : (m ^ 2 : ℝ) * (2 * δ * (W : ℝ) + 3) = ρ * (N : ℝ) / 8 + 3 * (m ^ 2 : ℝ) := by
        dsimp only [δ]; rw [hN_cast]; ring
      linarith
    have hlarge_le : (inLarge.card : ℝ) ≤ ρ * (N : ℝ) / 4 := by
      have : (largeCells.card : ℝ) * (W : ℝ) ≤ ρ * (m ^ 2 : ℝ) / 4 * (W : ℝ) :=
        mul_le_mul_of_nonneg_right hsmall.le hW_pos.le
      rw [hN_cast]; linarith
    have hall_ge : ρ * (N : ℝ) ≤ (allTrans.card : ℝ) := by
      dsimp only [N, allTrans]; rw [Nat.cast_pow]; unfold adjTransitions at htrans; exact htrans
    linarith
  -- For each good transition index i, prove e_i + e_{i+1} ≥ a^2 (1-b)^2 δ^2 / (8 (K/2 + C0)^2 m^5)!
  have hpair_lb : ∀ i ∈ good,
      a ^ 2 * (1 - b) ^ 2 * δ ^ 2 / (8 * (K / 2 + C₀) ^ 2 * (m ^ 5 : ℝ)) ≤
      postVar p x ⟨i.1, by omega⟩ + postVar p x ⟨i.1 + 1, by omega⟩ := fun i hi => by
    have hmem_sdiff := Finset.mem_sdiff.mp hi
    have htrans_i : x ⟨i.1, by omega⟩ ≠ x ⟨i.1 + 1, by omega⟩ := (Finset.mem_filter.mp hmem_sdiff.1).2
    have hnot_inLarge : ¬((⟨i.1 / W, hi_div i⟩ : Fin (m ^ 2)) ∈ largeCells) := by
      intro hc; exact hmem_sdiff.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))
    have hnot_bdry : δ * (W : ℝ) ≤ ((i.1 % W : ℕ) : ℝ) + 1 ∧ ((i.1 % W : ℕ) : ℝ) + 1 ≤ (1 - δ) * (W : ℝ) - 1 := by
      by_contra hnb
      exact hmem_sdiff.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnb⟩))
    let c : Fin (m ^ 2) := ⟨i.1 / W, hi_div i⟩
    let k : ℕ := c.1 * W
    have hcell_small : |cellImbalance x k W| ≤ K / Real.sqrt (m : ℝ) := by
      simp only [largeCells, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot_inLarge
      dsimp only [k, c, W]; exact hnot_inLarge
    -- Bound Var(T_I) ≤ (K/2 + C_0)^2 * m^5
    let T_fn : DelOut N → ℝ := cellStat p k W
    let μT : ℝ := ∑ z : DelOut N, delOutProb p x z * T_fn z
    let E_I : (Fin N → Bool) → ℝ := fun D =>
      cellStat p k W (applyMaskOut x D) - cellCenter p x k W - cellImbalance x k W * driftR p D k
    have hk_le : k + W ≤ N := by
      dsimp only [k]; rw [hN_eq]
      have : c.1 + 1 ≤ m ^ 2 := c.2
      calc c.1 * W + W = (c.1 + 1) * W := by ring
        _ ≤ m ^ 2 * W := Nat.mul_le_mul_right W this
    have hE_L2 : maskL2 p E_I ≤ C₀ * Real.sqrt (W : ℝ) :=
      linError_L2_le hDoob ha0 hab hb1 hp_lo hp_hi hm2 hmeven hk_le x
    have hR_L2 : maskL2 p (fun D : Fin N → Bool => driftR p D k) ≤ (m ^ 3 : ℝ) / 2 := by
      have hsq : (maskL2 p (fun D : Fin N → Bool => driftR p D k)) ^ 2 ≤ ((m ^ 3 : ℝ) / 2) ^ 2 := by
        rw [maskL2_sq hp0.le hp1.le]
        have hv := mask_expect_lin_sq p (fun j : Fin N => if j.1 < k then (1 : ℝ) else 0)
        have hdrift_eq : ∀ D : Fin N → Bool, driftR p D k = ∑ j : Fin N, (if j.1 < k then (1 : ℝ) else 0) * ((if D j then (1 : ℝ) else 0) - p) := fun D => by
          rw [driftR_eq_sum p D (by omega)]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        simp_rw [hdrift_eq]; rw [hv]
        have hsum_le : ∑ j : Fin N, (if j.1 < k then (1 : ℝ) else 0) ^ 2 ≤ (N : ℝ) := by
          calc ∑ j : Fin N, (if j.1 < k then (1 : ℝ) else 0) ^ 2
              ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
            _ = (N : ℝ) := by simp
        have hpv : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
        have hN_cast : (N : ℝ) = (m ^ 3 : ℝ) ^ 2 := by dsimp [N]; push_cast; ring
        have hnn : 0 ≤ ∑ j : Fin N, (if j.1 < k then (1 : ℝ) else 0) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp1.le)]
      exact le_of_sq_le_sq hsq (by positivity)
    have hvar_le : (∑ z : DelOut N, delOutProb p x z * (T_fn z - μT) ^ 2) ≤ (K / 2 + C₀) ^ 2 * (m ^ 5 : ℝ) := by
      have hmin : ∑ z : DelOut N, delOutProb p x z * (T_fn z - μT) ^ 2 ≤
          ∑ D : Fin N → Bool, maskWeight p D * (cellStat p k W (applyMaskOut x D) - cellCenter p x k W) ^ 2 := by
        have hpush : ∀ c : ℝ, ∑ z : DelOut N, delOutProb p x z * (T_fn z - c) ^ 2 =
            ∑ D : Fin N → Bool, maskWeight p D * (cellStat p k W (applyMaskOut x D) - c) ^ 2 := fun c => by
          unfold delOutProb; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [Finset.sum_eq_single (applyMaskOut x D)]
          · simp [T_fn]
          · intro z _ hz; simp [Ne.symm hz]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← hpush (cellCenter p x k W)]
        have hdiff_id : ∑ z : DelOut N, delOutProb p x z * (T_fn z - cellCenter p x k W) ^ 2 =
            (∑ z : DelOut N, delOutProb p x z * (T_fn z - μT) ^ 2) + (μT - cellCenter p x k W) ^ 2 := by
          have h1 : ∀ z, delOutProb p x z * (T_fn z - cellCenter p x k W) ^ 2 =
              delOutProb p x z * (T_fn z - μT) ^ 2 +
              2 * (μT - cellCenter p x k W) * (delOutProb p x z * (T_fn z - μT)) +
              (μT - cellCenter p x k W) ^ 2 * delOutProb p x z := fun z => by ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hmean0 : ∑ z : DelOut N, delOutProb p x z * (T_fn z - μT) = 0 := by
            have h2 : ∀ z, delOutProb p x z * (T_fn z - μT) = delOutProb p x z * T_fn z - μT * delOutProb p x z := fun z => by ring
            simp_rw [h2]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_delOutProb p x]
            dsimp only [μT]; ring
          rw [hmean0, sum_delOutProb p x]; ring
        linarith [sq_nonneg (μT - cellCenter p x k W)]
      have hL2_bd : maskL2 p (fun D => cellStat p k W (applyMaskOut x D) - cellCenter p x k W) ≤
          (K / 2 + C₀) * Real.sqrt (m ^ 5 : ℝ) := by
        have hfun : (fun D => cellStat p k W (applyMaskOut x D) - cellCenter p x k W) =
            fun D => cellImbalance x k W * driftR p D k + E_I D := funext fun D => by dsimp [E_I]; ring
        rw [hfun]
        have htri := maskL2_add_le hp0.le hp1.le (fun D => cellImbalance x k W * driftR p D k) E_I
        rw [maskL2_const_mul hp0.le hp1.le] at htri
        have hsqrtm5 : Real.sqrt (m ^ 5 : ℝ) = (m ^ 2 : ℝ) * Real.sqrt (m : ℝ) := by
          have : (m ^ 5 : ℝ) = ((m ^ 2 : ℝ) ^ 2) * (m : ℝ) := by ring
          rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        have hsqrtW : Real.sqrt (W : ℝ) = (m ^ 2 : ℝ) := by
          dsimp [W]; push_cast; rw [show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
        have h1 : |cellImbalance x k W| * maskL2 p (fun D : Fin N → Bool => driftR p D k) ≤
            (K / 2) * Real.sqrt (m ^ 5 : ℝ) := by
          calc |cellImbalance x k W| * maskL2 p (fun D : Fin N → Bool => driftR p D k)
              ≤ (K / Real.sqrt (m : ℝ)) * ((m ^ 3 : ℝ) / 2) :=
                mul_le_mul hcell_small hR_L2 (maskL2_nonneg _ _) (by positivity)
            _ = (K / 2) * ((m ^ 2 : ℝ) * Real.sqrt (m : ℝ)) := by
                have hsm : (m : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := (Real.mul_self_sqrt hm_pos.le).symm
                have hspos : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
                field_simp [hspos]; rw [Real.sq_sqrt hm_pos.le]
            _ = (K / 2) * Real.sqrt (m ^ 5 : ℝ) := by rw [← hsqrtm5]
        have h2 : maskL2 p E_I ≤ C₀ * Real.sqrt (m ^ 5 : ℝ) := by
          have h1le : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
          calc maskL2 p E_I ≤ C₀ * Real.sqrt (W : ℝ) := hE_L2
            _ = C₀ * (m ^ 2 : ℝ) := by rw [hsqrtW]
            _ ≤ C₀ * ((m ^ 2 : ℝ) * Real.sqrt (m : ℝ)) := by nlinarith [mul_nonneg hC0_pos.le (sq_nonneg (m : ℝ))]
            _ = C₀ * Real.sqrt (m ^ 5 : ℝ) := by rw [← hsqrtm5]
        linarith
      have hsq : (maskL2 p (fun D => cellStat p k W (applyMaskOut x D) - cellCenter p x k W)) ^ 2 ≤
          ((K / 2 + C₀) * Real.sqrt (m ^ 5 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (maskL2_nonneg _ _) hL2_bd 2
      rw [maskL2_sq hp0.le hp1.le, mul_pow, Real.sq_sqrt (by positivity)] at hsq
      exact hmin.trans hsq
    -- Lower bound |Cov(T_I, D_i - D_{i+1})| ≥ a(1-b) δ / 2 using cov_cellStat_adj_swap!
    let i0 : Fin N := ⟨i.1, by omega⟩
    let i1 : Fin N := ⟨i.1 + 1, by omega⟩
    have hcov_id := cov_cellStat_adj_swap hp0 hp1 k W x i0 (by dsimp [i0]; omega)
    have hE_triG : δ / 2 ≤ ∑ D : Fin N → Bool, maskWeight p D *
        triG ((((cumSurv D i0.1 : ℝ) + 1) / p - (k : ℝ)) / (W : ℝ)) := by
      have htriG_center : δ ≤ triG ((((i.1 % W : ℕ) : ℝ) + 1) / (W : ℝ)) := by
        unfold triG
        have h1 : δ ≤ (((i.1 % W : ℕ) : ℝ) + 1) / (W : ℝ) := (le_div_iff₀ hW_pos).mpr hnot_bdry.1
        have h2 : δ ≤ 1 - (((i.1 % W : ℕ) : ℝ) + 1) / (W : ℝ) := by
          rw [le_sub_comm, div_le_iff₀ hW_pos]; linarith [hnot_bdry.2]
        exact le_max_of_le_right (le_min h1 h2)
      have hpt : ∀ D : Fin N → Bool,
          δ - (|driftR p D i0.1| + 1) / (p * (W : ℝ)) ≤
          triG ((((cumSurv D i0.1 : ℝ) + 1) / p - (k : ℝ)) / (W : ℝ)) := fun D => by
        have hlip := triG_lipschitz ((((cumSurv D i0.1 : ℝ) + 1) / p - (k : ℝ)) / (W : ℝ)) ((((i.1 % W : ℕ) : ℝ) + 1) / (W : ℝ))
        have hdiff : ((((cumSurv D i0.1 : ℝ) + 1) / p - (k : ℝ)) / (W : ℝ)) - ((((i.1 % W : ℕ) : ℝ) + 1) / (W : ℝ)) =
            (driftR p D i0.1 + (1 - p)) / (p * (W : ℝ)) := by
          have hk_mod : (k : ℝ) + ((i.1 % W : ℕ) : ℝ) = (i0.1 : ℝ) := by
            have hnat : c.1 * W + i.1 % W = i.1 := by
              have := Nat.div_add_mod i.1 W; dsimp [c]; linarith
            exact_mod_cast hnat
          unfold driftR; dsimp [i0] at hk_mod ⊢
          field_simp [hp0.ne', hW_pos.ne']; nlinarith [hk_mod]
        have habs_le : |(driftR p D i0.1 + (1 - p)) / (p * (W : ℝ))| ≤ (|driftR p D i0.1| + 1) / (p * (W : ℝ)) := by
          rw [abs_div, abs_of_pos (mul_pos hp0 hW_pos)]
          apply div_le_div_of_nonneg_right _ (mul_pos hp0 hW_pos).le
          calc |driftR p D i0.1 + (1 - p)| ≤ |driftR p D i0.1| + |1 - p| := abs_add_le _ _
            _ = |driftR p D i0.1| + (1 - p) := by rw [abs_of_pos (sub_pos.mpr hp1)]
            _ ≤ |driftR p D i0.1| + 1 := by linarith
        have hge : triG ((((i.1 % W : ℕ) : ℝ) + 1) / (W : ℝ)) - (|driftR p D i0.1| + 1) / (p * (W : ℝ)) ≤
            triG ((((cumSurv D i0.1 : ℝ) + 1) / p - (k : ℝ)) / (W : ℝ)) := by
          have := (abs_le.mp (hlip.trans (hdiff ▸ habs_le))).1
          linarith
        linarith
      have hER_le : ∑ D : Fin N → Bool, maskWeight p D * |driftR p D i0.1| ≤ (m ^ 3 : ℝ) / 2 := by
        -- Cauchy-Schwarz: (E[|R|])^2 ≤ E[R^2] = i0 * p * (1 - p) ≤ N / 4 = (m^3 / 2)^2
        have hcs : (∑ D : Fin N → Bool, maskWeight p D * |driftR p D i0.1|) ^ 2 ≤
            (∑ D : Fin N → Bool, maskWeight p D * (driftR p D i0.1) ^ 2) := by
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N → Bool))
            (fun D => Real.sqrt (maskWeight p D))
            (fun D => Real.sqrt (maskWeight p D) * |driftR p D i0.1|)
          have hL : ∀ D : Fin N → Bool, Real.sqrt (maskWeight p D) * (Real.sqrt (maskWeight p D) * |driftR p D i0.1|) =
              maskWeight p D * |driftR p D i0.1| := fun D => by
            rw [← mul_assoc, Real.mul_self_sqrt (maskWeight_nonneg hp0.le hp1.le D)]
          have hR1 : ∀ D : Fin N → Bool, (Real.sqrt (maskWeight p D)) ^ 2 = maskWeight p D := fun D =>
            Real.sq_sqrt (maskWeight_nonneg hp0.le hp1.le D)
          have hR2 : ∀ D : Fin N → Bool, (Real.sqrt (maskWeight p D) * |driftR p D i0.1|) ^ 2 =
              maskWeight p D * (driftR p D i0.1) ^ 2 := fun D => by
            rw [mul_pow, Real.sq_sqrt (maskWeight_nonneg hp0.le hp1.le D), sq_abs]
          simp_rw [hL, hR1, hR2] at h1
          rw [sum_maskWeight p, one_mul] at h1
          exact h1
        have hvarR : ∑ D : Fin N → Bool, maskWeight p D * (driftR p D i0.1) ^ 2 ≤ ((m ^ 3 : ℝ) / 2) ^ 2 := by
          have hv := mask_expect_lin_sq p (fun j : Fin N => if j.1 < i0.1 then (1 : ℝ) else 0)
          have hdrift_eq : ∀ D, driftR p D i0.1 = ∑ j : Fin N, (if j.1 < i0.1 then (1 : ℝ) else 0) * ((if D j then (1 : ℝ) else 0) - p) := fun D => by
            rw [driftR_eq_sum p D (le_of_lt i0.2)]
            exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          simp_rw [hdrift_eq]; rw [hv]
          have hsum_le : ∑ j : Fin N, (if j.1 < i0.1 then (1 : ℝ) else 0) ^ 2 ≤ (N : ℝ) := by
            calc ∑ j : Fin N, (if j.1 < i0.1 then (1 : ℝ) else 0) ^ 2
                ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
              _ = (N : ℝ) := by simp
          have hpv : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
          have hN_cast : (N : ℝ) = (m ^ 3 : ℝ) ^ 2 := by dsimp [N]; push_cast; ring
          have hnn : 0 ≤ ∑ j : Fin N, (if j.1 < i0.1 then (1 : ℝ) else 0) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp1.le)]
        exact le_of_sq_le_sq (hcs.trans hvarR) (by positivity)
      have havg_ge : δ - ((m ^ 3 : ℝ) / 2 + 1) / (p * (W : ℝ)) ≤
          ∑ D : Fin N → Bool, maskWeight p D *
            triG ((((cumSurv D i0.1 : ℝ) + 1) / p - (k : ℝ)) / (W : ℝ)) := by
        have hsum_pt : ∑ D : Fin N → Bool, maskWeight p D * (δ - (|driftR p D i0.1| + 1) / (p * (W : ℝ))) ≤
            ∑ D : Fin N → Bool, maskWeight p D * triG ((((cumSurv D i0.1 : ℝ) + 1) / p - (k : ℝ)) / (W : ℝ)) :=
          Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (hpt D) (maskWeight_nonneg hp0.le hp1.le D)
        have hlhs_eq : ∑ D : Fin N → Bool, maskWeight p D * (δ - (|driftR p D i0.1| + 1) / (p * (W : ℝ))) =
            δ - ((∑ D : Fin N → Bool, maskWeight p D * |driftR p D i0.1|) + 1) / (p * (W : ℝ)) := by
          have h1 : ∀ D : Fin N → Bool, maskWeight p D * (δ - (|driftR p D i0.1| + 1) / (p * (W : ℝ))) =
              δ * maskWeight p D - (1 / (p * (W : ℝ))) * (maskWeight p D * |driftR p D i0.1|) -
              (1 / (p * (W : ℝ))) * maskWeight p D := fun D => by ring
          simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_maskWeight p]; ring
        rw [hlhs_eq] at hsum_pt
        have hdiv_le : ((∑ D : Fin N → Bool, maskWeight p D * |driftR p D i0.1|) + 1) / (p * (W : ℝ)) ≤
            ((m ^ 3 : ℝ) / 2 + 1) / (p * (W : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (mul_pos hp0 hW_pos).le
        linarith
      have herr_le : ((m ^ 3 : ℝ) / 2 + 1) / (p * (W : ℝ)) ≤ δ / 2 := by
        have h1 : (1 : ℝ) ≤ (m ^ 3 : ℝ) / 2 := by nlinarith [pow_nonneg hm_pos.le 2]
        have h2 : ((m ^ 3 : ℝ) / 2 + 1) / (p * (W : ℝ)) ≤ (m ^ 3 : ℝ) / (a * (m ^ 4 : ℝ)) := by
          have hden : a * (m ^ 4 : ℝ) ≤ p * (W : ℝ) := by dsimp [W]; push_cast; nlinarith [pow_nonneg hm_pos.le 4]
          calc ((m ^ 3 : ℝ) / 2 + 1) / (p * (W : ℝ))
              ≤ (m ^ 3 : ℝ) / (p * (W : ℝ)) := div_le_div_of_nonneg_right (by linarith) (mul_pos hp0 hW_pos).le
            _ ≤ (m ^ 3 : ℝ) / (a * (m ^ 4 : ℝ)) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        have h3 : (m ^ 3 : ℝ) / (a * (m ^ 4 : ℝ)) = 1 / (a * (m : ℝ)) := by field_simp [ha0.ne', hm_pos.ne']
        have h4 : 1 / (a * (m : ℝ)) ≤ δ / 2 := by
          rw [div_le_div_iff₀ (mul_pos ha0 hm_pos) (by norm_num)]
          have hmd : 2 ≤ (m : ℝ) * (a * δ) := by dsimp [δ]; rwa [div_le_iff₀ (mul_pos ha0 (by positivity))] at hm_delta
          linarith
        linarith
      linarith
    -- Apply cov_sq_le_var_mul_sum_postVar on J = {i0, i1} with v_{i0} = 1, v_{i1} = -1!
    have hi01_ne : i0 ≠ i1 := fun h => by have := congr_arg Fin.val h; dsimp [i0, i1] at this; omega
    let J : Finset (Fin N) := {i0, i1}
    let v : Fin N → ℝ := fun j => if j = i0 then 1 else if j = i1 then -1 else 0
    have hcs_cov : (∑ D : Fin N → Bool, maskWeight p D * (T_fn (applyMaskOut x D) - μT) *
          (∑ j ∈ J, v j * ((if D j then (1 : ℝ) else 0) - p))) ^ 2 ≤
        (∑ z : DelOut N, delOutProb p x z * (T_fn z - μT) ^ 2) *
          (∑ j ∈ J, (v j) ^ 2) * (∑ j ∈ J, postVar p x j) :=
      cov_sq_le_var_mul_sum_postVar hp0.le hp1.le x T_fn v J
    have hsum_v : ∀ D : Fin N → Bool,
        ∑ j ∈ J, v j * ((if D j then (1 : ℝ) else 0) - p) =
        ((if D i0 then (1 : ℝ) else 0) - p) - ((if D i1 then (1 : ℝ) else 0) - p) := fun D => by
      dsimp only [J]; rw [Finset.sum_pair hi01_ne]; simp [v, hi01_ne.symm]
    simp_rw [hsum_v] at hcs_cov
    have hsum_v2 : ∑ j ∈ J, (v j) ^ 2 = 2 := by
      dsimp only [J]; rw [Finset.sum_pair hi01_ne]; simp [v, hi01_ne.symm]; norm_num
    have hsum_e : ∑ j ∈ J, postVar p x j = postVar p x i0 + postVar p x i1 :=
      Finset.sum_pair hi01_ne
    rw [hsum_v2, hsum_e] at hcs_cov
    have hcov_abs : a * (1 - b) * δ / 2 ≤
        |∑ D : Fin N → Bool, maskWeight p D * (T_fn (applyMaskOut x D) - μT) *
          (((if D i0 then (1 : ℝ) else 0) - p) - ((if D i1 then (1 : ℝ) else 0) - p))| := by
      rw [hcov_id, abs_mul, abs_mul, abs_of_pos hv_pos]
      have hxdiff : |(if x i0 then (1 : ℝ) else 0) - (if x i1 then (1 : ℝ) else 0)| = 1 := by
        cases hx0 : x i0 <;> cases hx1 : x i1
        · exact absurd (hx0.trans hx1.symm) htrans_i
        · norm_num
        · norm_num
        · exact absurd (hx0.trans hx1.symm) htrans_i
      rw [hxdiff, mul_one, abs_of_pos (lt_of_lt_of_le (by positivity) hE_triG)]
      calc a * (1 - b) * δ / 2 = (a * (1 - b)) * (δ / 2) := by ring
        _ ≤ (p * (1 - p)) * (∑ D : Fin N → Bool, maskWeight p D *
            triG ((((cumSurv D i0.1 : ℝ) + 1) / p - (k : ℝ)) / (W : ℝ))) :=
          mul_le_mul hv_ge hE_triG (by positivity) hv_pos.le
    have hcov_sq : (a * (1 - b) * δ / 2) ^ 2 ≤
        (K / 2 + C₀) ^ 2 * (m ^ 5 : ℝ) * 2 * (postVar p x i0 + postVar p x i1) := by
      have h1 : (a * (1 - b) * δ / 2) ^ 2 ≤
          (∑ D : Fin N → Bool, maskWeight p D * (T_fn (applyMaskOut x D) - μT) *
            (((if D i0 then (1 : ℝ) else 0) - p) - ((if D i1 then (1 : ℝ) else 0) - p))) ^ 2 := by
        calc (a * (1 - b) * δ / 2) ^ 2
            ≤ |∑ D : Fin N → Bool, maskWeight p D * (T_fn (applyMaskOut x D) - μT) *
              (((if D i0 then (1 : ℝ) else 0) - p) - ((if D i1 then (1 : ℝ) else 0) - p))| ^ 2 :=
              pow_le_pow_left₀ (by positivity) hcov_abs 2
          _ = _ := sq_abs _
      have hpost_nn_i : ∀ j : Fin N, 0 ≤ postVar p x j := fun j =>
        Finset.sum_nonneg fun z _ => mul_nonneg (Finset.sum_nonneg fun D _ => by split_ifs; exact maskWeight_nonneg hp0.le hp1.le D; exact le_rfl) (sq_nonneg _)
      have h2 : (∑ z : DelOut N, delOutProb p x z * (T_fn z - μT) ^ 2) * 2 * (postVar p x i0 + postVar p x i1) ≤
          ((K / 2 + C₀) ^ 2 * (m ^ 5 : ℝ)) * 2 * (postVar p x i0 + postVar p x i1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hvar_le (by norm_num))
          (add_nonneg (hpost_nn_i i0) (hpost_nn_i i1))
      exact h1.trans (hcs_cov.trans h2)
    have hden_pos : 0 < 8 * (K / 2 + C₀) ^ 2 * (m ^ 5 : ℝ) := by positivity
    rw [div_le_iff₀ hden_pos]
    calc a ^ 2 * (1 - b) ^ 2 * δ ^ 2 = 4 * (a * (1 - b) * δ / 2) ^ 2 := by ring
      _ ≤ 4 * ((K / 2 + C₀) ^ 2 * (m ^ 5 : ℝ) * 2 * (postVar p x i0 + postVar p x i1)) :=
        mul_le_mul_of_nonneg_left hcov_sq (by norm_num)
      _ = (postVar p x i0 + postVar p x i1) * (8 * (K / 2 + C₀) ^ 2 * (m ^ 5 : ℝ)) := by ring
  -- Sum over all good transition indices; each j : Fin N appears at most twice!
  have hsum_good : (good.card : ℝ) * (a ^ 2 * (1 - b) ^ 2 * δ ^ 2 / (8 * (K / 2 + C₀) ^ 2 * (m ^ 5 : ℝ))) ≤
      2 * ∑ j : Fin N, postVar p x j := by
    have h1 : (good.card : ℝ) * (a ^ 2 * (1 - b) ^ 2 * δ ^ 2 / (8 * (K / 2 + C₀) ^ 2 * (m ^ 5 : ℝ))) ≤
        ∑ i ∈ good, (postVar p x ⟨i.1, by omega⟩ + postVar p x ⟨i.1 + 1, by omega⟩) := by
      calc _ = ∑ _i ∈ good, (a ^ 2 * (1 - b) ^ 2 * δ ^ 2 / (8 * (K / 2 + C₀) ^ 2 * (m ^ 5 : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hpair_lb
    have hpost_nn : ∀ j : Fin N, 0 ≤ postVar p x j := fun j =>
      Finset.sum_nonneg fun z _ => mul_nonneg (Finset.sum_nonneg fun D _ => by split_ifs; exact maskWeight_nonneg hp0.le hp1.le D; exact le_rfl) (sq_nonneg _)
    have h2 : ∑ i ∈ good, postVar p x ⟨i.1, by omega⟩ ≤ ∑ j : Fin N, postVar p x j := by
      rw [← Finset.sum_image (f := fun j : Fin N => postVar p x j)
        (g := fun i : Fin (N - 1) => (⟨i.1, by omega⟩ : Fin N))
        (fun a _ b _ h => Fin.ext (congr_arg (Fin.val (n := N)) h))]
      exact Finset.sum_le_univ_sum_of_nonneg hpost_nn
    have h3 : ∑ i ∈ good, postVar p x ⟨i.1 + 1, by omega⟩ ≤ ∑ j : Fin N, postVar p x j := by
      rw [← Finset.sum_image (f := fun j : Fin N => postVar p x j)
        (g := fun i : Fin (N - 1) => (⟨i.1 + 1, by omega⟩ : Fin N))
        (fun a _ b _ h => Fin.ext (by have := congr_arg (Fin.val (n := N)) h; dsimp at this; omega))]
      exact Finset.sum_le_univ_sum_of_nonneg hpost_nn
    rw [Finset.sum_add_distrib] at h1
    linarith
  have hN_mul : (N : ℝ) = (m : ℝ) * (m ^ 5 : ℝ) := by dsimp [N]; push_cast; ring
  have hfrac_pos : 0 ≤ a ^ 2 * (1 - b) ^ 2 * δ ^ 2 / (8 * (K / 2 + C₀) ^ 2 * (m ^ 5 : ℝ)) := by positivity
  have hmul_le := mul_le_mul_of_nonneg_right hgood_card hfrac_pos
  have hlhs_eq : ρ * (N : ℝ) / 2 * (a ^ 2 * (1 - b) ^ 2 * δ ^ 2 / (8 * (K / 2 + C₀) ^ 2 * (m ^ 5 : ℝ))) =
      2 * (ρ * a ^ 2 * (1 - b) ^ 2 * δ ^ 2 / (32 * (K / 2 + C₀) ^ 2) * (m : ℝ)) := by
    rw [hN_mul]; field_simp [hm_pos.ne', (show K / 2 + C₀ ≠ 0 by positivity)]; ring
  linarith

/-! ### Theorem 1 (`thm:multiscale-mask`): Multiscale Mask-Information Lower Bound -/

/-- **Theorem 1 (`thm:multiscale-mask`):**
Fix `0 < a < b < 1` and `ρ ∈ (0, 1)`. There exist an even integer `m₀ = m₀(a, b, ρ) ≥ 2` and a
constant `c₁ = c₁(a, b, ρ) > 0` such that for every even `m ≥ m₀`, every `p ∈ [a, b]`, every
`q ∈ (p, 1]` with `u = p / q` and `r = 1 - u`, and every `x ∈ {0, 1}^{m⁶}` with at least
`ρ m⁶` adjacent transitions, `I(B; Z) ≥ c₁ r m`. -/
theorem thm_multiscale_mask (hDoob : DoobMaximalBernoulli)
    {a b ρ : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ (m₀ : ℕ) (c₁ : ℝ), 2 ≤ m₀ ∧ Even m₀ ∧ 0 < c₁ ∧
      ∀ (m : ℕ), m₀ ≤ m → Even m →
        ∀ {p q : ℝ} (hp_lo : a ≤ p) (hp_hi : p ≤ b) (hpq : p < q) (hq1 : q ≤ 1),
        ∀ (x : Word (m ^ 6)), ρ * (m ^ 6 : ℝ) ≤ (adjTransitions x : ℝ) →
          let u : ℝ := p / q
          let r : ℝ := 1 - u
          let hu0 : 0 ≤ u := div_nonneg (lt_of_lt_of_le ha0 hp_lo).le (lt_of_lt_of_le (lt_of_lt_of_le ha0 hp_lo) hpq.le).le
          let hu1 : u ≤ 1 := (div_le_one (lt_of_lt_of_le (lt_of_lt_of_le ha0 hp_lo) hpq.le)).mpr hpq.le
          let hq0 : 0 ≤ q := (lt_of_lt_of_le (lt_of_lt_of_le ha0 hp_lo) hpq.le).le
          c₁ * r * (m : ℝ) ≤ mutualInfo (cascadeBZ hu0 hu1 hq0 hq1 x) := by
  let C₀ : ℝ := 16 / a ^ 2 + 13 / (2 * a) + 5 / 4
  let K : ℝ := 4 * C₀ / Real.sqrt (a * (1 - b))
  let δ : ℝ := ρ / 16
  let cA : ℝ := ρ * a * (1 - b) / 144
  let cB : ℝ := ρ * a ^ 2 * (1 - b) ^ 2 * δ ^ 2 / (32 * (K / 2 + C₀) ^ 2)
  let c₁ : ℝ := min cA cB / (2 * (1 - a) * Real.log 2)
  -- Pick even m₀ ≥ max(2, ⌈16/ρ⌉, ⌈2/(a δ)⌉, ⌈24/ρ⌉)
  let M : ℕ := max 2 (max (Nat.ceil (16 / ρ)) (max (Nat.ceil (2 / (a * δ))) (Nat.ceil (24 / ρ))))
  let m₀ : ℕ := 2 * M
  have hab_pos : 0 < a * (1 - b) := mul_pos ha0 (by linarith)
  have hC0_pos : 0 < C₀ := by dsimp [C₀]; positivity
  have hK_pos : 0 < K := div_pos (by positivity) (Real.sqrt_pos.mpr hab_pos)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hcA_pos : 0 < cA := by dsimp [cA]; positivity
  have hcB_pos : 0 < cB := by dsimp [cB]; positivity
  have hden_pos : 0 < 2 * (1 - a) * Real.log 2 :=
    mul_pos (mul_pos two_pos (by linarith : 0 < 1 - a)) (Real.log_pos one_lt_two)
  have hc1_pos : 0 < c₁ := div_pos (lt_min hcA_pos hcB_pos) hden_pos
  refine ⟨m₀, c₁, by dsimp [m₀, M]; omega, ⟨M, by dsimp [m₀]; ring⟩, hc1_pos, ?_⟩
  intro m hm hmeven p q hp_lo hp_hi hpq hq1 x htrans u r hu0 hu1 hq0
  have hm2 : 2 ≤ m := by dsimp [m₀, M] at hm; omega
  have hm_rho : 16 / ρ ≤ (m : ℝ) := by
    have h1 : Nat.ceil (16 / ρ) ≤ m := by dsimp [m₀, M] at hm; omega
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hm_delta : 2 / (a * δ) ≤ (m : ℝ) := by
    have h1 : Nat.ceil (2 / (a * δ)) ≤ m := by dsimp [m₀, M] at hm; omega
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hm4_rho : 24 / ρ ≤ (m ^ 4 : ℝ) := by
    have h1 : Nat.ceil (24 / ρ) ≤ m := by dsimp [m₀, M] at hm; omega
    have h2 : 24 / ρ ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (by omega)
    calc 24 / ρ ≤ (m : ℝ) := h2
      _ ≤ (m : ℝ) ^ 4 := by
          have hm2R : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
          have hm3R : (1 : ℝ) ≤ (m : ℝ) ^ 3 := by nlinarith
          nlinarith
      _ = (m ^ 4 : ℝ) := by push_cast; rfl
  have hp0 : 0 < p := lt_of_lt_of_le ha0 hp_lo
  have hp1 : p < 1 := lt_of_le_of_lt hp_hi hb1
  have hr_pos : 0 < r := by dsimp [r, u]; rw [sub_pos, div_lt_one (lt_trans hp0 hpq)]; exact hpq
  -- Step 1: I(B; Z) ≥ r / (2 (1 - a) ln 2) * ∑ e_i
  have hibz := cascade_IBZ_ge_sum_postVar hp0 hpq hq1 x
  have h1ma : 1 - p ≤ 1 - a := by linarith
  have hstep1 : r / (2 * (1 - a) * Real.log 2) * ∑ i : Fin (m ^ 6), postVar p x i ≤
      mutualInfo (cascadeBZ hu0 hu1 hq0 hq1 x) := by
    have hdiv : r / (2 * (1 - a) * Real.log 2) ≤ r / (2 * (1 - p) * Real.log 2) :=
      div_le_div_of_nonneg_left hr_pos.le (mul_pos (mul_pos two_pos (by linarith : 0 < 1 - p)) (Real.log_pos one_lt_two))
        (by have := Real.log_pos one_lt_two; nlinarith)
    have hsum_nn : 0 ≤ ∑ i : Fin (m ^ 6), postVar p x i := Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun z _ => mul_nonneg (Finset.sum_nonneg fun D _ => by split_ifs; exact maskWeight_nonneg hp0.le hp1.le D; exact le_rfl) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right hdiv hsum_nn).trans hibz
  -- Step 3: Dichotomy between Case A and Case B!
  let W := m ^ 4
  let largeCells : Finset (Fin (m ^ 2)) :=
    Finset.univ.filter (fun c : Fin (m ^ 2) => K / Real.sqrt (m : ℝ) < |cellImbalance x (c.1 * W) W|)
  have hsum_e : min cA cB * (m : ℝ) ≤ ∑ i : Fin (m ^ 6), postVar p x i := by
    by_cases hcase : ρ * (m ^ 2 : ℝ) / 4 ≤ (largeCells.card : ℝ)
    · have hA := multiscale_caseA hDoob ha0 hab hb1 hρ0 hρ1 hp_lo hp_hi hm2 hmeven hm_rho x hcase
      have hle : min cA cB * (m : ℝ) ≤ cA * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg m)
      dsimp only [cA] at hle; linarith
    · push_neg at hcase
      have hB := multiscale_caseB hDoob ha0 hab hb1 hρ0 hρ1 hp_lo hp_hi hm2 hmeven hm_delta hm4_rho x htrans hcase
      have hle : min cA cB * (m : ℝ) ≤ cB * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg m)
      dsimp only [cB] at hle; linarith
  have hcomb : c₁ * r * (m : ℝ) = r / (2 * (1 - a) * Real.log 2) * (min cA cB * (m : ℝ)) := by
    dsimp only [c₁]; ring
  rw [hcomb]
  exact (mul_le_mul_of_nonneg_left hsum_e (div_nonneg hr_pos.le hden_pos.le)).trans hstep1

/-! ### Helper lemmas for Theorem 2 (`thm:strict-cascade`) -/

/-- Concavity of `binaryEntropy` over a finite uniform average (proved directly via `D_KL ≥ 0`). -/
lemma avg_binaryEntropy_le {ι : Type*} [Fintype ι] [Nonempty ι] (q : ι → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    (∑ i : ι, binaryEntropy (q i)) / (Fintype.card ι : ℝ) ≤
      binaryEntropy ((∑ i : ι, q i) / (Fintype.card ι : ℝ)) := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let qbar : ℝ := (∑ i : ι, q i) / (Fintype.card ι : ℝ)
  have hqbar0 : 0 ≤ qbar := div_nonneg (Finset.sum_nonneg fun i _ => hq0 i) hcard_pos.le
  have hqbar1 : qbar ≤ 1 := by
    rw [div_le_one hcard_pos]
    calc ∑ i : ι, q i ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => hq1 i
      _ = Fintype.card ι := by simp
  by_cases hbar0 : qbar = 0
  · have hall0 : ∀ i, q i = 0 := fun i => by
      have hsum0 : ∑ j : ι, q j = 0 := by
        have := (div_eq_zero_iff.mp hbar0).resolve_right hcard_pos.ne'
        exact this
      have hle := Finset.single_le_sum (fun j _ => hq0 j) (Finset.mem_univ i)
      linarith [hq0 i]
    simp only [qbar] at hbar0; rw [hbar0]
    simp [hall0, binaryEntropy, negPLogP, log2]
  by_cases hbar1 : qbar = 1
  · have hall1 : ∀ i, q i = 1 := fun i => by
      have hsum1 : ∑ j : ι, (1 - q j) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have : ∑ j : ι, q j = Fintype.card ι := by
          have := (div_eq_one_iff_eq hcard_pos.ne').mp hbar1; exact this
        linarith
      have hle := Finset.single_le_sum (fun j _ => by linarith [hq1 j] : ∀ j ∈ Finset.univ, 0 ≤ 1 - q j) (Finset.mem_univ i)
      linarith [hq1 i]
    simp only [qbar] at hbar1; rw [hbar1]
    simp [hall1, binaryEntropy, negPLogP, log2]
  have hqbar_pos : 0 < qbar := lt_of_le_of_ne hqbar0 (Ne.symm hbar0)
  have h1mqbar_pos : 0 < 1 - qbar := by linarith [lt_of_le_of_ne hqbar1 hbar1]
  -- For each i, D_KL(Bern(q_i) ‖ Bern(qbar)) ≥ 0, and averaging gives binaryEntropy qbar - avg binaryEntropy (q i) ≥ 0!
  let Qbar : ProbDist Bool :=
    { pmf := fun b => if b then qbar else 1 - qbar
      nonneg := fun b => by cases b <;> simp [hqbar0, h1mqbar_pos.le]
      sum_one := by simp [Fintype.sum_bool] }
  have hQbar_pos : ∀ b, 0 < Qbar.pmf b := fun b => by cases b <;> simp [Qbar, hqbar_pos, h1mqbar_pos]
  have hterm : ∀ i : ι,
      0 ≤ -binaryEntropy (q i) - (q i * log2 qbar + (1 - q i) * log2 (1 - qbar)) := fun i => by
    let Qi : ProbDist Bool :=
      { pmf := fun b => if b then q i else 1 - q i
        nonneg := fun b => by cases b <;> simp [hq0 i, hq1 i]
        sum_one := by simp [Fintype.sum_bool] }
    have hkl := klDivergence_nonneg Qi Qbar (fun b h => absurd h (hQbar_pos b).ne')
    have hid : klDivergence Qi Qbar = -binaryEntropy (q i) - (q i * log2 qbar + (1 - q i) * log2 (1 - qbar)) := by
      unfold klDivergence binaryEntropy negPLogP Qi Qbar
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      have hpart : ∀ (r s : ℝ), 0 ≤ r → 0 < s →
          (if r ≤ 0 then 0 else r * log2 (r / s)) = -(if r ≤ 0 then 0 else -(r * log2 r)) - r * log2 s := fun r s hr hs => by
        by_cases hr0 : r ≤ 0
        · have : r = 0 := le_antisymm hr0 hr; simp [hr0, this]
        · have hrp : 0 < r := not_le.mp hr0
          simp only [hr0, ↓reduceIte, log2, Real.log_div hrp.ne' hs.ne']; ring
      rw [hpart (q i) qbar (hq0 i) hqbar_pos, hpart (1 - q i) (1 - qbar) (by linarith [hq1 i]) h1mqbar_pos]
      ring
    linarith
  have hsum_nn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hterm i
  have hsum_eq : ∑ i : ι, (-binaryEntropy (q i) - (q i * log2 qbar + (1 - q i) * log2 (1 - qbar))) =
      (Fintype.card ι : ℝ) * binaryEntropy qbar - ∑ i : ι, binaryEntropy (q i) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul]
    have hsq : ∑ i : ι, q i = (Fintype.card ι : ℝ) * qbar := by
      dsimp [qbar]; field_simp [hcard_pos.ne']
    have hs1mq : ∑ i : ι, (1 - q i) = (Fintype.card ι : ℝ) * (1 - qbar) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hsq]; ring
    rw [hsq, hs1mq]
    unfold binaryEntropy negPLogP
    rw [if_neg (not_le.mpr hqbar_pos), if_neg (not_le.mpr h1mqbar_pos)]; ring
  rw [hsum_eq] at hsum_nn
  rw [div_le_iff₀ hcard_pos]; linarith

private def wordFromTransitions (n : ℕ) (b : Bool) (t : Fin (n - 1) → Bool) : (k : ℕ) → k < n → Bool
  | 0, _ => b
  | j + 1, hk => xor (wordFromTransitions n b t j (by omega)) (t ⟨j, by omega⟩)

/-- **Transition-count entropy upper bound:** For any `n ≥ 2` and `P : ProbDist (Word n)`,
`H(X) ≤ 1 + (n - 1) h_2(𝔼[T(X)] / (n - 1))`. -/
lemma shannonEntropy_le_one_add_adjTransitions {n : ℕ} (hn : 2 ≤ n) (P : ProbDist (Word n)) :
    shannonEntropy P ≤
      1 + ((n - 1 : ℕ) : ℝ) * binaryEntropy
        ((∑ x : Word n, P.pmf x * (adjTransitions x : ℝ)) / ((n - 1 : ℕ) : ℝ)) := by
  classical
  -- Bijection Word n ≃ Bool × (Fin (n - 1) → Bool) via (x_0, (x_i ≠ x_{i+1})_i)
  let e : Word n ≃ Bool × (Fin (n - 1) → Bool) :=
    { toFun := fun x => (x ⟨0, by omega⟩, fun i => xor (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩))
      invFun := fun ⟨b, t⟩ j => wordFromTransitions n b t j.1 j.2
      left_inv := fun x => by
        have hrec : ∀ (k : ℕ) (hk : k < n),
            wordFromTransitions n (x ⟨0, by omega⟩) (fun i => xor (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩)) k hk = x ⟨k, hk⟩ := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ m ih =>
            intro hm
            simp only [wordFromTransitions, ih (by omega)]
            cases x ⟨m, by omega⟩ <;> cases x ⟨m + 1, hm⟩ <;> rfl
        funext j; exact hrec j.1 j.2
      right_inv := fun ⟨b, t⟩ => by
        apply Prod.ext
        · rfl
        · funext i
          simp only [wordFromTransitions]
          cases wordFromTransitions n b t i.1 (by omega) <;> cases t i <;> rfl }
  -- H(P) = H(P.map e) ≤ H((P.map e).fst) + ∑ i, H(coord i of (P.map e).snd)
  have hH_eq : shannonEntropy P = shannonEntropy (P.map e) := (shannonEntropy_map_equiv P e).symm
  have hsub_pair : shannonEntropy (P.map e) ≤
      shannonEntropy (P.map e).fst + shannonEntropy (P.map e).snd :=
    shannonEntropy_le_fst_add_snd (P.map e)
  have hH_fst : shannonEntropy (P.map e).fst ≤ 1 := by
    have h := shannonEntropy_le_log2_card (P.map e).fst
    have h2 : log2 (Fintype.card Bool : ℝ) = 1 := by
      simp only [Fintype.card_bool, Nat.cast_ofNat, log2, div_self (Real.log_pos one_lt_two).ne']
    linarith
  -- Subadditivity over Fin m coordinates: H(Q : ProbDist (Fin m → Bool)) ≤ ∑ i, H(Q.map (· i))
  have hH_pi : ∀ (m : ℕ) (Q : ProbDist (Fin m → Bool)),
      shannonEntropy Q ≤ ∑ i : Fin m, shannonEntropy (Q.map (fun v => v i)) := by
    intro m; induction m with
    | zero =>
      intro Q
      have hcard : Fintype.card (Fin 0 → Bool) = 1 := by simp
      have hle := shannonEntropy_le_log2_card Q
      rw [hcard, Nat.cast_one] at hle
      simpa [log2] using hle
    | succ m ih =>
      intro Q
      let eSplit : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
        { toFun := fun v => (v 0, fun i => v i.succ)
          invFun := fun ⟨b, w⟩ i => Fin.cases b w i
          left_inv := fun v => by funext i; refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨b, w⟩ => by apply Prod.ext <;> simp }
      have h1 : shannonEntropy Q = shannonEntropy (Q.map eSplit) := (shannonEntropy_map_equiv Q eSplit).symm
      have h2 := shannonEntropy_le_fst_add_snd (Q.map eSplit)
      have hfst_eq : (Q.map eSplit).fst = Q.map (fun v => v 0) := by
        apply probDist_ext; intro b
        simp only [ProbDist.fst, ProbDist.map, eSplit, Equiv.coe_fn_mk]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_eq_single (fun i : Fin m => v i.succ)]
        · simp
        · intro w _ hw; simp [Prod.mk.injEq, Ne.symm hw]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsnd_map : ∀ i : Fin m, ((Q.map eSplit).snd).map (fun w => w i) = Q.map (fun v => v i.succ) := fun i => by
        apply probDist_ext; intro b
        simp only [ProbDist.snd, ProbDist.map, eSplit, Equiv.coe_fn_mk]
        have hswap : ∑ w : Fin m → Bool, (if w i = b then ∑ b0 : Bool, ∑ v : Fin (m + 1) → Bool,
            if (v 0, fun j => v j.succ) = (b0, w) then Q.pmf v else 0 else 0) =
            ∑ v : Fin (m + 1) → Bool, ∑ w : Fin m → Bool, ∑ b0 : Bool,
              if w i = b ∧ (v 0, fun j => v j.succ) = (b0, w) then Q.pmf v else 0 := by
          trans (∑ w : Fin m → Bool, ∑ b0 : Bool, ∑ v : Fin (m + 1) → Bool,
              if w i = b ∧ (v 0, fun j => v j.succ) = (b0, w) then Q.pmf v else 0)
          · refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hw : w i = b
            · rw [if_pos hw]
              refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun v _ => by
                by_cases h2 : (v 0, fun j => v j.succ) = (b0, w) <;> simp [hw, h2]
            · rw [if_neg hw]; symm
              exact Finset.sum_eq_zero fun b0 _ => Finset.sum_eq_zero fun v _ => if_neg (fun hc => hw hc.1)
          · rw [Finset.sum_comm]
            trans (∑ b0 : Bool, ∑ v : Fin (m + 1) → Bool, ∑ w : Fin m → Bool,
                if w i = b ∧ (v 0, fun j => v j.succ) = (b0, w) then Q.pmf v else 0)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        have hgoal : (∑ w : Fin m → Bool, if w i = b then ∑ b0 : Bool, ∑ v : Fin (m + 1) → Bool,
            if (v 0, fun j => v j.succ) = (b0, w) then Q.pmf v else 0 else 0) =
            ∑ v : Fin (m + 1) → Bool, if v i.succ = b then Q.pmf v else 0 := by
          rw [hswap]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_eq_single (fun j : Fin m => v j.succ)]
          · rw [Finset.sum_eq_single (v 0)]
            · simp
            · intro b0 _ hb0; simp [Prod.mk.injEq, Ne.symm hb0]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro w _ hw; apply Finset.sum_eq_zero; intro b0 _; simp [Prod.mk.injEq, Ne.symm hw]
          · intro h; exact absurd (Finset.mem_univ _) h
        trans (∑ w : Fin m → Bool, if w i = b then ∑ b0 : Bool, ∑ v : Fin (m + 1) → Bool,
            if (v 0, fun j => v j.succ) = (b0, w) then Q.pmf v else 0 else 0)
        · refine Finset.sum_congr rfl fun w _ => ?_
          by_cases hw : w i = b
          · simp only [hw, ↓reduceIte]
            exact Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun v _ => by
              by_cases h2 : (v 0, fun j => v j.succ) = (b0, w) <;> simp only [h2, ↓reduceIte]
          · simp only [hw, ↓reduceIte]
        · exact Eq.trans hgoal (Finset.sum_congr rfl fun v _ => by
            by_cases h2 : v i.succ = b <;> simp only [h2, ↓reduceIte])
      have hih := ih (Q.map eSplit).snd
      simp_rw [hsnd_map] at hih
      rw [Fin.sum_univ_succ, ← hfst_eq]
      linarith
  have hH_snd := hH_pi (n - 1) (P.map e).snd
  -- For each i : Fin (n - 1), H(((P.map e).snd).map (· i)) = binaryEntropy (q i)
  let q : Fin (n - 1) → ℝ := fun i =>
    ∑ x : Word n, if x ⟨i.1, by omega⟩ ≠ x ⟨i.1 + 1, by omega⟩ then P.pmf x else 0
  have hq0 : ∀ i, 0 ≤ q i := fun i => Finset.sum_nonneg fun x _ => by split_ifs; exact P.nonneg x; exact le_rfl
  have hq1 : ∀ i, q i ≤ 1 := fun i => by
    calc q i ≤ ∑ x : Word n, P.pmf x := Finset.sum_le_sum fun x _ => by split_ifs; exact le_rfl; exact P.nonneg x
      _ = 1 := P.sum_one
  have hH_coord : ∀ i : Fin (n - 1), shannonEntropy (((P.map e).snd).map (fun v => v i)) = binaryEntropy (q i) := fun i => by
    have hpmf_true : (((P.map e).snd).map (fun v => v i)).pmf true = q i := by
      simp only [ProbDist.map, ProbDist.snd, e, Equiv.coe_fn_mk]
      trans (∑ x : Word n, ∑ v : Fin (n - 1) → Bool, ∑ b0 : Bool,
          if v i = true ∧ (x ⟨0, by omega⟩, fun j : Fin (n - 1) => xor (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) = (b0, v)
          then P.pmf x else 0)
      · trans (∑ v : Fin (n - 1) → Bool, ∑ b0 : Bool, ∑ x : Word n,
            if v i = true ∧ (x ⟨0, by omega⟩, fun j : Fin (n - 1) => xor (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) = (b0, v)
            then P.pmf x else 0)
        · refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v i = true
          · rw [if_pos hv]
            refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun x _ => by
              by_cases h2 : (x ⟨0, by omega⟩, fun j : Fin (n - 1) => xor (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) = (b0, v) <;> simp [hv, h2]
          · rw [if_neg hv]; symm
            exact Finset.sum_eq_zero fun b0 _ => Finset.sum_eq_zero fun x _ => if_neg (fun hc => hv hc.1)
        · rw [Finset.sum_comm]
          trans (∑ b0 : Bool, ∑ x : Word n, ∑ v : Fin (n - 1) → Bool,
              if v i = true ∧ (x ⟨0, by omega⟩, fun j : Fin (n - 1) => xor (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) = (b0, v)
              then P.pmf x else 0)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (fun j : Fin (n - 1) => xor (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩))]
        · rw [Finset.sum_eq_single (x ⟨0, by omega⟩)]
          · simp only [and_true]; cases x ⟨i.1, by omega⟩ <;> cases x ⟨i.1 + 1, by omega⟩ <;> simp
          · intro b0 _ hb0; simp [Prod.mk.injEq, Ne.symm hb0]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro v _ hv; apply Finset.sum_eq_zero; intro b0 _; simp [Prod.mk.injEq, Ne.symm hv]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hpmf_false : (((P.map e).snd).map (fun v => v i)).pmf false = 1 - q i := by
      have hsum := (((P.map e).snd).map (fun v => v i)).sum_one
      rw [Fintype.sum_bool, hpmf_true] at hsum; linarith
    unfold shannonEntropy binaryEntropy
    rw [Fintype.sum_bool, hpmf_true, hpmf_false]
  simp_rw [hH_coord] at hH_snd
  haveI : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  have havg := avg_binaryEntropy_le q hq0 hq1
  simp only [Fintype.card_fin] at havg
  have hsum_q : ∑ i : Fin (n - 1), q i = ∑ x : Word n, P.pmf x * (adjTransitions x : ℝ) := by
    dsimp only [q]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold adjTransitions
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum_q] at havg
  have hnm1_pos : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hmul : ∑ i : Fin (n - 1), binaryEntropy (q i) ≤
      ((n - 1 : ℕ) : ℝ) * binaryEntropy ((∑ x : Word n, P.pmf x * (adjTransitions x : ℝ)) / ((n - 1 : ℕ) : ℝ)) := by
    rwa [div_le_iff₀ hnm1_pos, mul_comm] at havg
  linarith

/-- **Cascade Markov upper bound:** For `0 < p < q ≤ 1`, `u = p / q`, and any `P : ProbDist (Word n)`,
`I_P(X^n; Y(p)) + ∑_x P(x) I(B; Z | X = x) ≤ n u F(q) + 2 log₂(n + 1)`. -/
lemma cascade_IYZ_sub_IBZ {n : ℕ} {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q ≤ 1)
    (P : ProbDist (Word n)) :
    let u : ℝ := p / q
    let hu0 : 0 ≤ u := div_nonneg hp0.le (lt_trans hp0 hpq).le
    let hu1 : u ≤ 1 := (div_le_one (lt_trans hp0 hpq)).mpr hpq.le
    let hq0 : 0 ≤ q := (lt_trans hp0 hpq).le
    deletionChannelMI (1 - p) n P + ∑ x : Word n, P.pmf x * mutualInfo (cascadeBZ hu0 hu1 hq0 hq1 x) ≤
      (n : ℝ) * u * F q + 2 * log2 ((n : ℝ) + 1) := by
  classical
  intro u hu0 hu1 hq0
  have hq_pos : 0 < q := lt_trans hp0 hpq
  have hp1 : p ≤ 1 := hpq.le.trans hq1
  have huq : u * q = p := div_mul_cancel₀ p hq_pos.ne'
  -- Define W₁ = Del(1 - u) on Word n → DelOut n, and W₂ = Del(1 - q) on DelOut n → DelOut n
  let W₁ : DMC (Word n) (DelOut n) := deletionDMC u hu0 hu1 n
  let W₂ : DMC (DelOut n) (DelOut n) :=
    { trans := fun y z => deletionProb (1 - q) (List.ofFn y.2) (List.ofFn z.2)
      nonneg := fun y z => by
        unfold deletionProb; split_ifs
        · have h1q : 0 ≤ 1 - q := by linarith
          have h11q : 0 ≤ 1 - (1 - q) := by linarith
          positivity
        · exact le_rfl
      sum_one := fun y => by
        have h0 := (deletionDMC q hq0 hq1 y.1.1).sum_one y.2
        have hfilt : ∑ z : DelOut n, deletionProb (1 - q) (List.ofFn y.2) (List.ofFn z.2) =
            ∑ z ∈ Finset.univ.filter (fun z : DelOut n => z.1.1 ≤ y.1.1),
              deletionProb (1 - q) (List.ofFn y.2) (List.ofFn z.2) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          unfold deletionProb; simp [List.length_ofFn, hz]
        rw [hfilt]
        have hbij : ∑ z ∈ Finset.univ.filter (fun z : DelOut n => z.1.1 ≤ y.1.1),
              deletionProb (1 - q) (List.ofFn y.2) (List.ofFn z.2) =
            ∑ z : DelOut y.1.1, (deletionDMC q hq0 hq1 y.1.1).trans y.2 z := by
          symm
          refine Finset.sum_nbij'
            (fun z : DelOut y.1.1 => (⟨⟨z.1.1, by have := z.1.2; have := y.1.2; omega⟩, z.2⟩ : DelOut n))
            (fun z : DelOut n => if h : z.1.1 ≤ y.1.1 then (⟨⟨z.1.1, by omega⟩, z.2⟩ : DelOut y.1.1) else ⟨⟨0, by omega⟩, fun i => i.elim0⟩)
            (fun z _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := z.1.2; omega)
            (fun _ _ => Finset.mem_univ _)
            (fun z _ => by simp only [show z.1.1 ≤ y.1.1 by have := z.1.2; omega, ↓reduceDIte])
            (fun z hz => by
              have hle : z.1.1 ≤ y.1.1 := (Finset.mem_filter.mp hz).2
              dsimp only; rw [dif_pos hle])
            (fun z _ => rfl)
        exact hbij.trans h0 }
  let PY : ProbDist (DelOut n) := (W₁.joint P).snd
  let PYZ : ProbDist (DelOut n × DelOut n) := W₂.joint PY
  let Wp : DMC (Word n) (DelOut n) := deletionDMC p hp0.le hp1 n
  -- Step 1: Show (Wp.joint P).snd = PYZ.snd (cascade composition!)
  have hZ_eq : (Wp.joint P).snd = PYZ.snd := by
    apply probDist_ext; intro z
    simp only [ProbDist.snd, DMC.joint, PYZ, PY, Wp, W₁, W₂, deletionDMC]
    have hcas : ∀ x : Word n,
        deletionProb (1 - p) (List.ofFn x) (List.ofFn z.2) =
        ∑ y : DelOut n, deletionProb (1 - u) (List.ofFn x) (List.ofFn y.2) *
          deletionProb (1 - q) (List.ofFn y.2) (List.ofFn z.2) := fun x => by
      have h := nested_thinning_comp (⟨⟨n, Nat.lt_succ_self n⟩, x⟩ : DelOut n) z hu0 hu1 hq0 hq1
      simpa [huq] using h.symm
    simp_rw [hcas, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by ring
  -- Step 2: For each x, mutualInfo (cascadeBZ hu0 hu1 hq0 hq1 x) =
  --   shannonEntropy (dmcRow Wp x) - ∑ y, W₁.trans x y * shannonEntropy (dmcRow W₂ y)!
  have hIBZ_eq : ∀ x : Word n,
      mutualInfo (cascadeBZ hu0 hu1 hq0 hq1 x) =
      shannonEntropy (dmcRow Wp x) - ∑ y : DelOut n, W₁.trans x y * shannonEntropy (dmcRow W₂ y) := fun x => by
    -- Express cascadeBZ as W_B.joint (maskDist u) where W_B.trans B z = W₂.trans (applyMaskOut x B) z!
    let WB : DMC (Fin n → Bool) (DelOut n) :=
      { trans := fun B z => W₂.trans (applyMaskOut x B) z
        nonneg := fun B z => W₂.nonneg _ _
        sum_one := fun B => W₂.sum_one _ }
    have hcbz_eq : cascadeBZ hu0 hu1 hq0 hq1 x = WB.joint (maskDist u hu0 hu1 n) := by
      apply probDist_ext; rintro ⟨B, z⟩
      simp only [cascadeBZ, ProbDist.map, cascadeMaskDist, DMC.joint, maskDist, WB, W₂]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single B]
      · simp only [Prod.mk.injEq, true_and]
        have hpull : (∑ E : Fin n → Bool, if applyMaskOut x (fun i => B i && E i) = z then maskWeight u B * maskWeight q E else 0) =
            maskWeight u B * ∑ E : Fin n → Bool, if applyMaskOut x (fun i => B i && E i) = z then maskWeight q E else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun E _ => by split_ifs <;> ring
        rw [hpull]
        congr 1
        -- ∑ E, (if applyMaskOut x (B && E) = z then maskWeight q E else 0) = deletionProb (1-q) (applyMaskOut x B) z
        have hdel : deletionProb (1 - q) (List.ofFn (applyMaskOut x B).2) (List.ofFn z.2) =
            ∑ E : Fin n → Bool, if applyMask x (fun i => B i && E i) = List.ofFn z.2 then maskWeight q E else 0 := by
          -- Use deletionProb_cascade inner identity! Wait: directly from applyMaskOut_eq_iff and deletionProb_eq_sum_maskWeight:
          -- Actually easier: for fixed B, let filt = (List.finRange n).filter (fun i => B i).
          -- Same 25-line splitting of E into active/inactive coordinates of B!
          rw [deletionProb_eq_sum_maskWeight q]
          set filt := (List.finRange n).filter (fun i => B i)
          set nfilt := (List.finRange n).filter (fun i => !B i)
          have hfilt_len : filt.length = (applyMaskOut x B).1.1 := by simp [filt, applyMaskOut, applyMask]
          have hnd_f : filt.Nodup := (List.nodup_finRange _).filter _
          have hnd_nf : nfilt.Nodup := (List.nodup_finRange _).filter _
          let eE : (Fin n → Bool) ≃ ((Fin (applyMaskOut x B).1.1 → Bool) × (Fin nfilt.length → Bool)) :=
            { toFun := fun E => (fun j => E (filt[j.1]'(by omega)), fun j => E (nfilt[j.1]'j.2))
              invFun := fun ⟨Ea, Eb⟩ i =>
                if hi : B i = true then
                  let hm := List.mem_iff_getElem.mp (show i ∈ filt by simp [filt, hi])
                  Ea ⟨Classical.choose hm, by have := (Classical.choose_spec hm).1; omega⟩
                else
                  let hm := List.mem_iff_getElem.mp (show i ∈ nfilt by simp [nfilt, hi])
                  Eb ⟨Classical.choose hm, (Classical.choose_spec hm).1⟩
              left_inv := fun E => by
                funext i; by_cases hi : B i = true
                · simp only [hi, ↓reduceDIte]
                  exact congr_arg E (Classical.choose_spec (List.mem_iff_getElem.mp (show i ∈ filt by simp [filt, hi]))).2
                · simp only [hi, ↓reduceDIte]
                  exact congr_arg E (Classical.choose_spec (List.mem_iff_getElem.mp (show i ∈ nfilt by simp [nfilt, hi]))).2
              right_inv := fun ⟨Ea, Eb⟩ => by
                ext j
                · set i := filt[j.1]'(by omega)
                  have hi : B i = true := (List.mem_filter.mp (List.getElem_mem _)).2
                  simp only [hi, ↓reduceDIte]
                  set hm := List.mem_iff_getElem.mp (show i ∈ filt by simp [filt, hi])
                  have hidx : Classical.choose hm = j.1 :=
                    (List.Nodup.getElem_inj_iff hnd_f).mp (Classical.choose_spec hm).2
                  rw [dif_pos hi]; congr 1; exact Fin.ext hidx
                · set i := nfilt[j.1]'j.2
                  have hi : B i ≠ true := by
                    have hmem : i ∈ nfilt := List.getElem_mem (l := nfilt) (n := j.1) j.2
                    have := (List.mem_filter.mp hmem).2
                    cases h : B i <;> simp [h] at this ⊢
                  simp only [hi, ↓reduceDIte]
                  set hm := List.mem_iff_getElem.mp (show i ∈ nfilt by simp [nfilt, hi])
                  have hidx : Classical.choose hm = j.1 :=
                    (List.Nodup.getElem_inj_iff hnd_nf).mp (Classical.choose_spec hm).2
                  rw [dif_neg hi]; congr 1; exact Fin.ext hidx }
          rw [← Equiv.sum_comp eE.symm, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun Ea _ => ?_
          have hmask_eq : ∀ Eb, applyMask x (fun i => B i && eE.symm (Ea, Eb) i) =
              applyMask (applyMaskOut x B).2 Ea := fun Eb => by
            have he := eE.apply_symm_apply (Ea, Eb)
            have hEa : ∀ j : Fin (applyMaskOut x B).1.1, eE.symm (Ea, Eb) (filt[j.1]'(by omega)) = Ea j := fun j =>
              congr_fun (congr_arg Prod.fst he) j
            unfold applyMask
            have hff : (List.finRange n).filter (fun i => B i && eE.symm (Ea, Eb) i) =
                filt.filter (fun i => eE.symm (Ea, Eb) i) := by
              dsimp only [filt]; rw [List.filter_filter]; congr 1; funext i; cases B i <;> simp
            rw [hff]
            have hfilt_ofFn : filt = (List.finRange (applyMaskOut x B).1.1).map (fun j => filt[j.1]'(by omega)) := by
              apply List.ext_getElem (by simp [hfilt_len]); intro k hk1 hk2; simp
            conv_lhs => rw [hfilt_ofFn, List.filter_map, List.map_map]
            simp only [Function.comp_def]
            have hcomp1 : (fun j : Fin (applyMaskOut x B).1.1 => eE.symm (Ea, Eb) (filt[j.1]'(by omega))) = Ea :=
              funext hEa
            rw [hcomp1]
            congr 1; funext j; simp [applyMaskOut, applyMask, filt]
          have hw_eq : ∀ Eb, maskWeight q (eE.symm (Ea, Eb)) = maskWeight q Ea * maskWeight q Eb := fun Eb => by
            unfold maskWeight
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => B i = true)]
            congr 1
            · refine Finset.prod_bij
                (fun i hi =>
                  let hm := List.mem_iff_getElem.mp (show i ∈ filt by simp [filt, (Finset.mem_filter.mp hi).2])
                  (⟨Classical.choose hm, by have := (Classical.choose_spec hm).1; omega⟩ : Fin (applyMaskOut x B).1.1))
                (fun _ _ => Finset.mem_univ _)
                (fun a ha b hb h => by
                  have h1 := (Classical.choose_spec (List.mem_iff_getElem.mp (show a ∈ filt by simp [filt, (Finset.mem_filter.mp ha).2]))).2
                  have h2 := (Classical.choose_spec (List.mem_iff_getElem.mp (show b ∈ filt by simp [filt, (Finset.mem_filter.mp hb).2]))).2
                  rw [← h1, ← h2]; congr 1; exact congr_arg Fin.val h)
                (fun j _ => by
                  set i := filt[j.1]'(by omega)
                  have hBi : B i = true := (List.mem_filter.mp (List.getElem_mem _)).2
                  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBi⟩, Fin.ext ?_⟩
                  exact (List.Nodup.getElem_inj_iff hnd_f).mp
                    (Classical.choose_spec (List.mem_iff_getElem.mp (show i ∈ filt by simp [filt, hBi]))).2)
                (fun i hi => by
                  have hBi : B i = true := (Finset.mem_filter.mp hi).2
                  simp only [eE, Equiv.coe_fn_symm_mk, hBi, ↓reduceDIte])
            · refine Finset.prod_bij
                (fun i hi =>
                  let hm := List.mem_iff_getElem.mp (show i ∈ nfilt by simp [nfilt, (Finset.mem_filter.mp hi).2])
                  (⟨Classical.choose hm, (Classical.choose_spec hm).1⟩ : Fin nfilt.length))
                (fun _ _ => Finset.mem_univ _)
                (fun a ha b hb h => by
                  have h1 := (Classical.choose_spec (List.mem_iff_getElem.mp (show a ∈ nfilt by simp [nfilt, (Finset.mem_filter.mp ha).2]))).2
                  have h2 := (Classical.choose_spec (List.mem_iff_getElem.mp (show b ∈ nfilt by simp [nfilt, (Finset.mem_filter.mp hb).2]))).2
                  rw [← h1, ← h2]; congr 1; exact congr_arg Fin.val h)
                (fun j _ => by
                  set i := nfilt[j.1]'j.2
                  have hBi : B i ≠ true := by
                    have hmem : i ∈ nfilt := List.getElem_mem (l := nfilt) (n := j.1) j.2
                    have := (List.mem_filter.mp hmem).2
                    cases h : B i <;> simp [h] at this ⊢
                  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBi⟩, Fin.ext ?_⟩
                  exact (List.Nodup.getElem_inj_iff hnd_nf).mp
                    (Classical.choose_spec (List.mem_iff_getElem.mp (show i ∈ nfilt by simp [nfilt, hBi]))).2)
                (fun i hi => by
                  have hBi : B i ≠ true := (Finset.mem_filter.mp hi).2
                  simp [eE, hBi])
          by_cases hEa : applyMask (applyMaskOut x B).2 Ea = List.ofFn z.2
          · simp_rw [hmask_eq, hEa]
            simp only [↓reduceIte]
            simp_rw [hw_eq]
            rw [← Finset.mul_sum, sum_maskWeight, mul_one]
          · simp_rw [hmask_eq, hEa]
            simp only [↓reduceIte, Finset.sum_const_zero]
        rw [hdel]
        refine Finset.sum_congr rfl fun E _ => ?_
        have hiff : applyMaskOut x (fun i => B i && E i) = z ↔ applyMask x (fun i => B i && E i) = List.ofFn z.2 :=
          applyMaskOut_eq_iff _ _ _
        by_cases h : applyMaskOut x (fun i => B i && E i) = z
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc))]
      · intro B' _ hB'; apply Finset.sum_eq_zero; intro E _; simp [Prod.mk.injEq, hB']
      · intro h; exact absurd (Finset.mem_univ B) h
    rw [hcbz_eq]
    change WB.mutualInfo (maskDist u hu0 hu1 n) = _
    rw [mutualInfo_eq_entropy_output_sub]
    have hsnd_eq : (WB.joint (maskDist u hu0 hu1 n)).snd = dmcRow Wp x := by
      apply probDist_ext; intro z
      simp only [ProbDist.snd, DMC.joint, maskDist, WB, W₂, dmcRow, Wp, deletionDMC]
      have hcas := nested_thinning_comp (⟨⟨n, Nat.lt_succ_self n⟩, x⟩ : DelOut n) z hu0 hu1 hq0 hq1
      rw [huq] at hcas; rw [← hcas]
      trans (∑ y : DelOut n, (∑ B : Fin n → Bool, if applyMaskOut x B = y then maskWeight u B else 0) *
          deletionProb (1 - q) (List.ofFn y.2) (List.ofFn z.2))
      · symm
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [Finset.sum_eq_single (applyMaskOut x B)]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [deletionProb_eq_sum_maskWeight u]
        refine Finset.sum_congr rfl fun B _ => ?_
        have hiff : applyMaskOut x B = y ↔ applyMask x B = List.ofFn y.2 := applyMaskOut_eq_iff _ _ _
        by_cases h : applyMaskOut x B = y
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc))]
    have hcond_eq : ∑ B : Fin n → Bool, (maskDist u hu0 hu1 n).pmf B * ∑ z : DelOut n, negPLogP (WB.trans B z) =
        ∑ y : DelOut n, W₁.trans x y * shannonEntropy (dmcRow W₂ y) := by
      unfold shannonEntropy dmcRow
      trans (∑ y : DelOut n, (∑ B : Fin n → Bool, if applyMaskOut x B = y then maskWeight u B else 0) *
          ∑ z : DelOut n, negPLogP (W₂.trans y z))
      · symm
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [Finset.sum_eq_single (applyMaskOut x B)]
        · simp [maskDist, WB]
        · intro y _ hy; simp [Ne.symm hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_congr rfl fun y _ => ?_
        congr 1; simp only [W₁, deletionDMC]
        rw [deletionProb_eq_sum_maskWeight u]
        refine Finset.sum_congr rfl fun B _ => ?_
        have hiff : applyMaskOut x B = y ↔ applyMask x B = List.ofFn y.2 := applyMaskOut_eq_iff _ _ _
        by_cases h : applyMaskOut x B = y
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc))]
    rw [hsnd_eq, hcond_eq]
  -- Step 3: Add I(X; Z) + ∑ x P(x) I(B; Z | X = x) = I(Y; Z) = mutualInfo PYZ!
  have hsum_eq_IYZ : deletionChannelMI (1 - p) n P +
      ∑ x : Word n, P.pmf x * mutualInfo (cascadeBZ hu0 hu1 hq0 hq1 x) = mutualInfo PYZ := by
    rw [← deletionDMC_mutualInfo_eq p hp0.le hp1 n P]
    change Wp.mutualInfo P + _ = W₂.mutualInfo PY
    dsimp only [PYZ] at hZ_eq
    rw [mutualInfo_eq_entropy_output_sub Wp P, mutualInfo_eq_entropy_output_sub W₂ PY, hZ_eq]
    simp_rw [hIBZ_eq, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have hswap : ∑ x : Word n, ∑ y : DelOut n, P.pmf x * (W₁.trans x y * shannonEntropy (dmcRow W₂ y)) =
        ∑ y : DelOut n, PY.pmf y * ∑ z : DelOut n, negPLogP (W₂.trans y z) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [PY, ProbDist.snd, DMC.joint, shannonEntropy, dmcRow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hswap]
    have hrow : ∑ x : Word n, P.pmf x * shannonEntropy (dmcRow Wp x) =
        ∑ x : Word n, P.pmf x * ∑ z : DelOut n, negPLogP (Wp.trans x z) := rfl
    rw [hrow]; simp_rw [← Finset.mul_sum]; ring
  rw [hsum_eq_IYZ]
  -- Step 4: Bound mutualInfo PYZ ≤ H(|Y|) + ∑ ℓ Pr(|Y| = ℓ) * J ℓ q ≤ n u F q + 2 log2 (n + 1)!
  -- First, marginal of |Y| under PY is binomDist n u hu0 hu1!
  have hlen_marg : ∀ ℓ : Fin (n + 1),
      ∑ y : Fin ℓ.1 → Bool, PY.pmf ⟨ℓ, y⟩ = (binomDist n u hu0 hu1).pmf ℓ := fun ℓ => by
    simp only [PY, ProbDist.snd, DMC.joint, W₁, deletionDMC]
    rw [Finset.sum_comm]
    have hinner : ∀ x : Word n,
        ∑ y : Fin ℓ.1 → Bool, P.pmf x * deletionProb (1 - u) (List.ofFn x) (List.ofFn y) =
        P.pmf x * (binomDist n u hu0 hu1).pmf ℓ := fun x => by
      rw [← Finset.mul_sum]; congr 1
      have hmask : ∀ y : Fin ℓ.1 → Bool,
          deletionProb (1 - u) (List.ofFn x) (List.ofFn y) =
          ∑ D : Fin n → Bool, if applyMaskOut x D = ⟨ℓ, y⟩ then maskWeight u D else 0 := fun y => by
        rw [deletionProb_eq_sum_maskWeight u]
        refine Finset.sum_congr rfl fun D _ => ?_
        have hiff : applyMaskOut x D = ⟨ℓ, y⟩ ↔ applyMask x D = List.ofFn y := applyMaskOut_eq_iff _ _ _
        by_cases h : applyMaskOut x D = ⟨ℓ, y⟩
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc))]
      simp_rw [hmask]; rw [Finset.sum_comm]
      unfold binomDist ProbDist.map maskDist
      refine Finset.sum_congr rfl fun D _ => ?_
      by_cases hlen : (applyMaskOut x D).1 = ℓ
      · have hlen_card : (⟨(Finset.univ.filter (fun i : Fin n => D i = true)).card,
            Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩ : Fin (n + 1)) = ℓ := by
          apply Fin.ext; have := congr_arg Fin.val hlen
          simpa [applyMaskOut, length_applyMask] using this
        rw [if_pos hlen_card]
        let y₀ : Fin ℓ.1 → Bool := fun j => (applyMaskOut x D).2 (Fin.cast (congr_arg Fin.val hlen).symm j)
        have heq_y₀ : applyMaskOut x D = ⟨ℓ, y₀⟩ := by
          rw [applyMaskOut_eq_iff]
          apply List.ext_getElem
          · simp [y₀, ← congr_arg Fin.val hlen, applyMaskOut]
          · intro idx h1 h2
            simp only [List.getElem_ofFn, y₀, applyMaskOut]
            rfl
        rw [Finset.sum_eq_single y₀]
        · rw [if_pos heq_y₀]
        · intro y _ hy
          have hne : applyMaskOut x D ≠ ⟨ℓ, y⟩ := fun hc => by
            apply hy; funext j
            have h1 := congr_arg (fun o : DelOut n => (List.ofFn o.2)[j.1]?) hc
            have h2 := congr_arg (fun o : DelOut n => (List.ofFn o.2)[j.1]?) heq_y₀
            rw [h1] at h2
            simp [j.2] at h2; exact h2
          rw [if_neg hne]
        · intro h; exact absurd (Finset.mem_univ y₀) h
      · have hlen_card : (⟨(Finset.univ.filter (fun i : Fin n => D i = true)).card,
            Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩ : Fin (n + 1)) ≠ ℓ := fun hc => by
          apply hlen; apply Fin.ext; have := congr_arg Fin.val hc
          simpa [applyMaskOut, length_applyMask] using this
        rw [if_neg hlen_card]
        apply Finset.sum_eq_zero; intro y _
        have hne : applyMaskOut x D ≠ ⟨ℓ, y⟩ := fun hc => hlen (congr_arg Sigma.fst hc)
        rw [if_neg hne]
    simp_rw [hinner, ← Finset.sum_mul, P.sum_one, one_mul]
  -- Condition PYZ on L = y.1: H(Z) ≤ H(L) + H(Z | L), so I(Y; Z) ≤ H(L) + ∑ ℓ P(L = ℓ) I(Y; Z | L = ℓ)
  let PLZ : ProbDist (Fin (n + 1) × DelOut n) := PYZ.map (fun ⟨y, z⟩ => (y.1, z))
  have hHZ_le : shannonEntropy PYZ.snd ≤ shannonEntropy PLZ.fst + (shannonEntropy PLZ - shannonEntropy PLZ.fst) := by
    have h1 : shannonEntropy PYZ.snd = shannonEntropy PLZ.snd := by
      congr 1; apply probDist_ext; intro z
      simp only [ProbDist.snd, PLZ, ProbDist.map]
      symm
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single y.1]
        · simp
        · intro ℓ _ hℓ; simp [Prod.mk.injEq, Ne.symm hℓ]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro z' _ hz'; apply Finset.sum_eq_zero; intro ℓ _; simp [Prod.mk.injEq, hz']
      · intro h; exact absurd (Finset.mem_univ z) h
    have h2 : shannonEntropy PLZ.snd ≤ shannonEntropy PLZ := by
      have := shannonEntropy_map_le PLZ Prod.snd
      have hmap : PLZ.map Prod.snd = PLZ.snd := by
        apply probDist_ext; intro z; simp only [ProbDist.map, ProbDist.snd]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [Finset.sum_eq_single z]
        · simp
        · intro z' _ hz'; simp [hz']
        · intro h; exact absurd (Finset.mem_univ z) h
      rwa [hmap] at this
    linarith
  have hHL_le : shannonEntropy PLZ.fst ≤ log2 ((n : ℝ) + 1) := by
    have h := shannonEntropy_le_log2_card PLZ.fst
    simpa [Fintype.card_fin] using h
  -- Express (H(L, Z) - H(L)) - H(Z | Y) = ∑ ℓ (binomDist n u).pmf ℓ * I(Y; Z | L = ℓ) ≤ ∑ ℓ (binomDist n u).pmf ℓ * J ℓ q!
  have hcond_bound : (shannonEntropy PLZ - shannonEntropy PLZ.fst) -
      ∑ y : DelOut n, PY.pmf y * ∑ z : DelOut n, negPLogP (W₂.trans y z) ≤
      ∑ ℓ : Fin (n + 1), (binomDist n u hu0 hu1).pmf ℓ * J ℓ.1 q := by
    -- Compute PLZ.fst.pmf ℓ = (binomDist n u).pmf ℓ
    have hPL_pmf : ∀ ℓ : Fin (n + 1), PLZ.fst.pmf ℓ = (binomDist n u hu0 hu1).pmf ℓ := fun ℓ => by
      rw [← hlen_marg ℓ]
      simp only [ProbDist.fst, PLZ, ProbDist.map, PYZ, DMC.joint]
      rw [Finset.sum_comm, Fintype.sum_prod_type, Fintype.sum_sigma]
      rw [Finset.sum_eq_single ℓ]
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        trans (∑ z' : DelOut n, PY.pmf ⟨ℓ, y⟩ * W₂.trans ⟨ℓ, y⟩ z')
        · refine Finset.sum_congr rfl fun z' _ => ?_
          rw [Finset.sum_eq_single z']
          · simp
          · intro z _ hz; simp [Prod.mk.injEq, hz]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [← Finset.mul_sum, W₂.sum_one, mul_one]
      · intro ℓ' _ hℓ'; apply Finset.sum_eq_zero; intro y _; apply Finset.sum_eq_zero; intro z' _
        apply Finset.sum_eq_zero; intro z _; simp [Prod.mk.injEq, hℓ']
      · intro h; exact absurd (Finset.mem_univ ℓ) h
    -- Compute PLZ.pmf (ℓ, z) = ∑ y : Fin ℓ.1 → Bool, PY.pmf ⟨ℓ, y⟩ * W₂.trans ⟨ℓ, y⟩ z
    have hPLZ_pmf : ∀ ℓ z, PLZ.pmf (ℓ, z) = ∑ y : Fin ℓ.1 → Bool, PY.pmf ⟨ℓ, y⟩ * W₂.trans ⟨ℓ, y⟩ z := fun ℓ z => by
      simp only [PLZ, ProbDist.map, PYZ, DMC.joint]
      rw [Fintype.sum_prod_type, Fintype.sum_sigma, Finset.sum_eq_single ℓ]
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single z]
        · simp
        · intro z' _ hz'; simp [Prod.mk.injEq, hz']
        · intro h; exact absurd (Finset.mem_univ z) h
      · intro ℓ' _ hℓ'; apply Finset.sum_eq_zero; intro y _; apply Finset.sum_eq_zero; intro z' _
        simp [Prod.mk.injEq, hℓ']
      · intro h; exact absurd (Finset.mem_univ ℓ) h
    -- Split LHS over ℓ : Fin (n + 1)
    unfold shannonEntropy
    rw [Fintype.sum_prod_type, Fintype.sum_sigma, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    set pL := (binomDist n u hu0 hu1).pmf ℓ
    by_cases hpL : pL ≤ 0
    · have hpL0 : pL = 0 := le_antisymm hpL ((binomDist n u hu0 hu1).nonneg ℓ)
      have hallY : ∀ y : Fin ℓ.1 → Bool, PY.pmf ⟨ℓ, y⟩ = 0 := fun y => by
        have hle := Finset.single_le_sum (fun y' _ => PY.nonneg ⟨ℓ, y'⟩) (Finset.mem_univ y)
        rw [hlen_marg ℓ] at hle; linarith [PY.nonneg ⟨ℓ, y⟩]
      have hallZ : ∀ z : DelOut n, PLZ.pmf (ℓ, z) = 0 := fun z => by
        rw [hPLZ_pmf]; apply Finset.sum_eq_zero; intro y _; simp [hallY y]
      simp [hPL_pmf ℓ, hpL0, hallY, hallZ, negPLogP]
      rw [if_pos (by linarith [hpL0])]
    · have hpLp : 0 < pL := not_le.mp hpL
      -- Define conditional input law P_ℓ on Word ℓ.1
      let Pℓ : ProbDist (Word ℓ.1) :=
        { pmf := fun y => PY.pmf ⟨ℓ, y⟩ / pL
          nonneg := fun y => div_nonneg (PY.nonneg _) hpLp.le
          sum_one := by rw [← Finset.sum_div, hlen_marg ℓ, div_self hpLp.ne'] }
      -- Show LHS_ℓ = pL * deletionChannelMI (1 - q) ℓ.1 Pℓ ≤ pL * J ℓ.1 q!
      have hmi_le : deletionChannelMI (1 - q) ℓ.1 Pℓ ≤ J ℓ.1 q := deletionChannelMI_le_J hq0 hq1 ℓ.1 Pℓ
      have hmi_eq : (∑ z : DelOut n, negPLogP (PLZ.pmf (ℓ, z))) - negPLogP (PLZ.fst.pmf ℓ) -
          ∑ y : Fin ℓ.1 → Bool, PY.pmf ⟨ℓ, y⟩ * ∑ z : DelOut n, negPLogP (W₂.trans ⟨ℓ, y⟩ z) =
          pL * deletionChannelMI (1 - q) ℓ.1 Pℓ := by
        rw [← deletionDMC_mutualInfo_eq q hq0 hq1 ℓ.1 Pℓ, mutualInfo_eq_entropy_output_sub]
        -- Rewrite ∑ z : DelOut n in terms of ∑ z : DelOut ℓ.1 (since W₂.trans ⟨ℓ, y⟩ z = 0 for z.1 > ℓ.1!)
        let Wq := deletionDMC q hq0 hq1 ℓ.1
        have hHZ_ℓ : ∑ z : DelOut n, negPLogP (PLZ.pmf (ℓ, z)) - negPLogP (PLZ.fst.pmf ℓ) =
            pL * shannonEntropy (Wq.joint Pℓ).snd := by
          have hzero : ∀ z : DelOut n, ¬(z.1.1 ≤ ℓ.1) → PLZ.pmf (ℓ, z) = 0 := fun z hz => by
            rw [hPLZ_pmf]; apply Finset.sum_eq_zero; intro y _
            have : W₂.trans ⟨ℓ, y⟩ z = 0 := by unfold W₂ deletionProb; simp [List.length_ofFn, hz]
            rw [this, mul_zero]
          have hfilt : ∑ z : DelOut n, negPLogP (PLZ.pmf (ℓ, z)) =
              ∑ z : DelOut ℓ.1, negPLogP (pL * (Wq.joint Pℓ).snd.pmf z) := by
            have h1 : ∑ z : DelOut n, negPLogP (PLZ.pmf (ℓ, z)) =
                ∑ z ∈ Finset.univ.filter (fun z : DelOut n => z.1.1 ≤ ℓ.1), negPLogP (PLZ.pmf (ℓ, z)) := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
              rw [hzero z hz]; simp [negPLogP]
            rw [h1]; symm
            refine Finset.sum_nbij'
              (fun z : DelOut ℓ.1 => (⟨⟨z.1.1, by have := z.1.2; have := ℓ.2; omega⟩, z.2⟩ : DelOut n))
              (fun z : DelOut n => if h : z.1.1 ≤ ℓ.1 then (⟨⟨z.1.1, by omega⟩, z.2⟩ : DelOut ℓ.1) else ⟨⟨0, by omega⟩, fun i => i.elim0⟩)
              (fun z _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := z.1.2; omega)
              (fun _ _ => Finset.mem_univ _)
              (fun z _ => by simp only [show z.1.1 ≤ ℓ.1 by have := z.1.2; omega, ↓reduceDIte])
              (fun z hz => by
                have hle : z.1.1 ≤ ℓ.1 := (Finset.mem_filter.mp hz).2
                dsimp only; rw [dif_pos hle])
              (fun z _ => by
                congr 1; rw [hPLZ_pmf]; simp only [ProbDist.snd, DMC.joint, Pℓ, Wq, W₂, deletionDMC, Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => by field_simp [hpLp.ne'])
          rw [hfilt, hPL_pmf ℓ]
          have hmul : ∀ z : DelOut ℓ.1, negPLogP (pL * (Wq.joint Pℓ).snd.pmf z) =
              (Wq.joint Pℓ).snd.pmf z * negPLogP pL + pL * negPLogP ((Wq.joint Pℓ).snd.pmf z) := fun z =>
            negPLogP_mul_eq hpLp.le ((Wq.joint Pℓ).snd.nonneg z)
          simp_rw [hmul, Finset.sum_add_distrib, ← Finset.sum_mul, (Wq.joint Pℓ).snd.sum_one, one_mul, ← Finset.mul_sum]
          unfold shannonEntropy; ring
        have hHcond_ℓ : ∑ y : Fin ℓ.1 → Bool, PY.pmf ⟨ℓ, y⟩ * ∑ z : DelOut n, negPLogP (W₂.trans ⟨ℓ, y⟩ z) =
            pL * ∑ y : Fin ℓ.1 → Bool, Pℓ.pmf y * ∑ z : DelOut ℓ.1, negPLogP (Wq.trans y z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hPY : PY.pmf ⟨ℓ, y⟩ = pL * Pℓ.pmf y := by dsimp [Pℓ]; field_simp [hpLp.ne']
          rw [hPY, mul_assoc]; congr 1; congr 1
          have h1 : ∑ z : DelOut n, negPLogP (W₂.trans ⟨ℓ, y⟩ z) =
              ∑ z ∈ Finset.univ.filter (fun z : DelOut n => z.1.1 ≤ ℓ.1), negPLogP (W₂.trans ⟨ℓ, y⟩ z) := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
            have : W₂.trans ⟨ℓ, y⟩ z = 0 := by unfold W₂ deletionProb; simp [List.length_ofFn, hz]
            rw [this]; simp [negPLogP]
          rw [h1]; symm
          refine Finset.sum_nbij'
            (fun z : DelOut ℓ.1 => (⟨⟨z.1.1, by have := z.1.2; have := ℓ.2; omega⟩, z.2⟩ : DelOut n))
            (fun z : DelOut n => if h : z.1.1 ≤ ℓ.1 then (⟨⟨z.1.1, by omega⟩, z.2⟩ : DelOut ℓ.1) else ⟨⟨0, by omega⟩, fun i => i.elim0⟩)
            (fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp z.1.2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun z _ => by dsimp only; rw [dif_pos (Nat.lt_succ_iff.mp z.1.2)])
            (fun z hz => by
              have hle : z.1.1 ≤ ℓ.1 := (Finset.mem_filter.mp hz).2
              dsimp only; rw [dif_pos hle])
            (fun z _ => rfl)
        rw [hHZ_ℓ, hHcond_ℓ]; ring
      rw [hmi_eq]
      exact mul_le_mul_of_nonneg_left hmi_le hpLp.le
  -- Bound ∑ ℓ (binomDist n u).pmf ℓ * J ℓ q ≤ n * u * F q + log2 (n + 1) using J_le_mul_F_add_log2!
  have hJ_sum : ∑ ℓ : Fin (n + 1), (binomDist n u hu0 hu1).pmf ℓ * J ℓ.1 q ≤
      (n : ℝ) * u * F q + log2 ((n : ℝ) + 1) := by
    have h1 : ∀ ℓ : Fin (n + 1), J ℓ.1 q ≤ (ℓ.1 : ℝ) * F q + log2 ((n : ℝ) + 1) := fun ℓ => by
      have h := J_le_mul_F_add_log2 hq0 hq1 ℓ.1
      have hlog : log2 ((ℓ.1 : ℝ) + 1) ≤ log2 ((n : ℝ) + 1) := by
        unfold log2; apply div_le_div_of_nonneg_right _ (Real.log_pos one_lt_two).le
        exact Real.log_le_log (by positivity) (by have : ℓ.1 ≤ n := Nat.lt_succ_iff.mp ℓ.2; exact_mod_cast Nat.add_le_add_right this 1)
      linarith
    have hmean : ∑ ℓ : Fin (n + 1), (binomDist n u hu0 hu1).pmf ℓ * (ℓ.1 : ℝ) = (n : ℝ) * u := by
      -- Pushforward of maskDist: E[|D|] = ∑ i E[D_i] = n * u
      have hpush : ∑ ℓ : Fin (n + 1), (binomDist n u hu0 hu1).pmf ℓ * (ℓ.1 : ℝ) =
          ∑ D : Fin n → Bool, maskWeight u D * ((Finset.univ.filter (fun i : Fin n => D i = true)).card : ℝ) := by
        unfold binomDist ProbDist.map maskDist
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [Finset.sum_eq_single (⟨(Finset.univ.filter (fun i : Fin n => D i = true)).card,
            Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩ : Fin (n + 1))]
        · simp
        · intro ℓ _ hℓ; simp [Ne.symm hℓ]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hpush]
      have hcard : ∀ D : Fin n → Bool,
          ((Finset.univ.filter (fun i : Fin n => D i = true)).card : ℝ) =
          ∑ i : Fin n, if D i then (1 : ℝ) else 0 := fun D => by
        rw [Finset.card_filter]; push_cast; refine Finset.sum_congr rfl fun i _ => by cases D i <;> simp
      simp_rw [hcard, Finset.mul_sum]; rw [Finset.sum_comm]
      have hcoord : ∀ i : Fin n, ∑ D : Fin n → Bool, maskWeight u D * (if D i then (1 : ℝ) else 0) = u := fun i => by
        have hprod : ∀ D : Fin n → Bool, maskWeight u D * (if D i then (1 : ℝ) else 0) =
            ∏ j : Fin n, if j = i then (if D j then u else (0 : ℝ)) else (if D j then u else 1 - u) := fun D => by
          unfold maskWeight
          rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin n => if D j = true then u else 1 - u) (Finset.mem_univ i),
              ← Finset.mul_prod_erase Finset.univ (fun j : Fin n => if j = i then (if D j = true then u else (0 : ℝ)) else if D j = true then u else 1 - u) (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have he : ∏ j ∈ Finset.univ.erase i, (if j = i then (if D j then u else (0 : ℝ)) else if D j then u else 1 - u) =
              ∏ j ∈ Finset.univ.erase i, (if D j then u else 1 - u) :=
            Finset.prod_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
          rw [he]; cases D i <;> simp
        simp_rw [hprod]
        rw [(Fintype.prod_sum (fun j (b : Bool) => if j = i then (if b then u else (0 : ℝ)) else (if b then u else 1 - u))).symm]
        rw [Finset.prod_eq_single i]
        · rw [Fintype.sum_bool]; simp
        · intro j _ hji; rw [Fintype.sum_bool]; simp [hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ∑ ℓ : Fin (n + 1), (binomDist n u hu0 hu1).pmf ℓ * J ℓ.1 q
        ≤ ∑ ℓ : Fin (n + 1), (binomDist n u hu0 hu1).pmf ℓ * ((ℓ.1 : ℝ) * F q + log2 ((n : ℝ) + 1)) :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) ((binomDist n u hu0 hu1).nonneg ℓ)
      _ = (∑ ℓ : Fin (n + 1), (binomDist n u hu0 hu1).pmf ℓ * (ℓ.1 : ℝ)) * F q +
          (∑ ℓ : Fin (n + 1), (binomDist n u hu0 hu1).pmf ℓ) * log2 ((n : ℝ) + 1) := by
          simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ℓ _ => by ring
      _ = (n : ℝ) * u * F q + log2 ((n : ℝ) + 1) := by rw [hmean, (binomDist n u hu0 hu1).sum_one, one_mul]
  rw [show mutualInfo PYZ = shannonEntropy PYZ.snd - ∑ y : DelOut n, PY.pmf y * ∑ z : DelOut n, negPLogP (W₂.trans y z) from
        mutualInfo_eq_entropy_output_sub W₂ PY]
  linarith

/-- Entropy of a product distribution equals the sum of marginal entropies. -/
private lemma shannonEntropy_prodDist {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (Q : ProbDist β) :
    shannonEntropy (prodDist P Q) = shannonEntropy P + shannonEntropy Q := by
  unfold shannonEntropy prodDist
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (b : β),
      negPLogP (P.pmf a * Q.pmf b) = Q.pmf b * negPLogP (P.pmf a) + P.pmf a * negPLogP (Q.pmf b) := fun a b =>
    negPLogP_mul_eq (P.nonneg a) (Q.nonneg b)
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Q.sum_one, one_mul, ← Finset.mul_sum]
  rw [← Finset.sum_mul, P.sum_one, one_mul]

/-- Two-block superadditivity of cascade mask information:
for `x : Word (m + n)` split into `x₁ : Word m` and `x₂ : Word n`,
`I(B₁; Z₁) + I(B₂; Z₂) - log₂(m + 1) ≤ I(B; Z)`. -/
lemma cascade_two_block_superadditivity {m n : ℕ} {u q : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : Word (m + n)) :
    let x₁ : Word m := (splitWordEquiv m n x).1
    let x₂ : Word n := (splitWordEquiv m n x).2
    mutualInfo (cascadeBZ hu0 hu1 hq0 hq1 x₁) + mutualInfo (cascadeBZ hu0 hu1 hq0 hq1 x₂) -
        log2 ((m : ℝ) + 1) ≤
      mutualInfo (cascadeBZ hu0 hu1 hq0 hq1 x) := by
  classical
  intro x₁ x₂
  -- Product distribution of the two independent block pairs ((B₁, Z₁), (B₂, Z₂))
  let P₁ := cascadeBZ hu0 hu1 hq0 hq1 x₁
  let P₂ := cascadeBZ hu0 hu1 hq0 hq1 x₂
  let P₁₂ : ProbDist (((Fin m → Bool) × (Fin n → Bool)) × (DelOut m × DelOut n)) :=
    (prodDist P₁ P₂).map (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
  -- Map ((B₁, B₂), (Z₁, Z₂)) ↦ (merge B₁ B₂, (concatOut Z₁ Z₂, Z₁.1)) is injective!
  let mergeMask : (Fin m → Bool) × (Fin n → Bool) → (Fin (m + n) → Bool) :=
    (splitWordEquiv m n).symm
  have hconcat_inj : Function.Injective (fun p : DelOut m × DelOut n => (concatOut p.1 p.2, p.1.1)) := by
    rintro ⟨z1, z2⟩ ⟨w1, w2⟩ h
    have hc : concatOut z1 z2 = concatOut w1 w2 := (Prod.mk.inj h).1
    have h1 : z1.1 = w1.1 := (Prod.mk.inj h).2
    have hlist : List.ofFn z1.2 ++ List.ofFn z2.2 = List.ofFn w1.2 ++ List.ofFn w2.2 := by
      have h1' := congr_arg (fun o : DelOut (m + n) => List.ofFn o.2) hc
      dsimp only [concatOut] at h1'
      rw [List.ofFn_get, List.ofFn_get] at h1'
      exact h1'
    have hlen1 : (List.ofFn z1.2).length = (List.ofFn w1.2).length := by
      simp [congr_arg Fin.val h1]
    have ⟨hl1, hl2⟩ := List.append_inj hlist hlen1
    have hz1 : z1 = w1 := by
      cases z1 with | mk k1 f1 => cases w1 with | mk k2 f2 =>
        dsimp only at h1 hl1; subst h1; congr 1; exact List.ofFn_injective hl1
    have hz2 : z2 = w2 := by
      cases z2 with | mk k1 f1 => cases w2 with | mk k2 f2 =>
        have hk : k1 = k2 := Fin.ext (by have := congr_arg List.length hl2; simpa using this)
        subst hk; congr 1; exact List.ofFn_injective hl2
    exact Prod.ext hz1 hz2
  -- Helper: entropy is invariant under injective maps
  have hH_inj : ∀ {α β : Type} [Fintype α] [Fintype β] (Q : ProbDist α) (f : α → β),
      Function.Injective f → shannonEntropy (Q.map f) = shannonEntropy Q := by
    intro α β _ _ Q f hf
    unfold shannonEntropy ProbDist.map
    have hfilt : ∑ b : β, negPLogP (∑ a : α, if f a = b then Q.pmf a else 0) =
        ∑ b ∈ Finset.univ.image f, negPLogP (∑ a : α, if f a = b then Q.pmf a else 0) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
      have h0 : ∑ a : α, (if f a = b then Q.pmf a else 0) = 0 := by
        apply Finset.sum_eq_zero; intro a _
        have hne : f a ≠ b := fun h => hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h⟩)
        rw [if_neg hne]
      rw [h0]; simp [negPLogP]
    rw [hfilt, Finset.sum_image (fun a _ b _ h => hf h)]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1; rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'; simp [hf.ne ha']
    · intro h; exact absurd (Finset.mem_univ a) h
  -- Compute mutualInfo P₁₂ = mutualInfo P₁ + mutualInfo P₂
  have hMI_prod : mutualInfo P₁₂ = mutualInfo P₁ + mutualInfo P₂ := by
    have he12 : Function.Injective (fun p : ((Fin m → Bool) × DelOut m) × ((Fin n → Bool) × DelOut n) =>
        ((p.1.1, p.2.1), (p.1.2, p.2.2))) := by
      rintro ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ h
      simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
    have hH12 : shannonEntropy P₁₂ = shannonEntropy P₁ + shannonEntropy P₂ := by
      dsimp only [P₁₂]
      rw [hH_inj _ _ he12, shannonEntropy_prodDist]
    have hfst12 : P₁₂.fst = prodDist P₁.fst P₂.fst := by
      apply probDist_ext; rintro ⟨B₁, B₂⟩
      simp only [ProbDist.fst, P₁₂, ProbDist.map, prodDist]
      rw [Finset.sum_comm]
      trans (∑ p : ((Fin m → Bool) × DelOut m) × ((Fin n → Bool) × DelOut n),
          if (p.1.1, p.2.1) = (B₁, B₂) then P₁.pmf p.1 * P₂.pmf p.2 else 0)
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single (p.1.2, p.2.2)]
        · simp [Prod.mk.injEq]
        · intro z _ hz; simp [Prod.mk.injEq, Ne.symm hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single B₁]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z1 _ => ?_
          rw [Finset.sum_eq_single B₂]
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z2 _ => by simp
          · intro b2 _ hb2; apply Finset.sum_eq_zero; intro z2 _; simp [hb2]
          · intro h; exact absurd (Finset.mem_univ B₂) h
        · intro b1 _ hb1; apply Finset.sum_eq_zero; intro z1 _; apply Finset.sum_eq_zero; intro b2 _
          apply Finset.sum_eq_zero; intro z2 _; simp [hb1]
        · intro h; exact absurd (Finset.mem_univ B₁) h
    have hsnd12 : P₁₂.snd = prodDist P₁.snd P₂.snd := by
      apply probDist_ext; rintro ⟨Z₁, Z₂⟩
      simp only [ProbDist.snd, P₁₂, ProbDist.map, prodDist]
      rw [Finset.sum_comm]
      trans (∑ p : ((Fin m → Bool) × DelOut m) × ((Fin n → Bool) × DelOut n),
          if (p.1.2, p.2.2) = (Z₁, Z₂) then P₁.pmf p.1 * P₂.pmf p.2 else 0)
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single (p.1.1, p.2.1)]
        · simp [Prod.mk.injEq]
        · intro b _ hb; simp [Prod.mk.injEq, Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b1 _ => ?_
        rw [Finset.sum_eq_single Z₁]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b2 _ => ?_
          rw [Finset.sum_eq_single Z₂]
          · simp
          · intro z2 _ hz2; simp [hz2]
          · intro h; exact absurd (Finset.mem_univ Z₂) h
        · intro z1 _ hz1; apply Finset.sum_eq_zero; intro b2 _; apply Finset.sum_eq_zero; intro z2 _; simp [hz1]
        · intro h; exact absurd (Finset.mem_univ Z₁) h
    unfold mutualInfo
    rw [hH12, hfst12, hsnd12, shannonEntropy_prodDist, shannonEntropy_prodDist]; ring
  -- Define P_BZL = P₁₂.map (mergeMask × (concatOut, Z₁.1)) and P_BZ = P_BZL.map (id × fst)
  let P_BZL : ProbDist ((Fin (m + n) → Bool) × (DelOut (m + n) × Fin (m + 1))) :=
    P₁₂.map (fun q => (mergeMask q.1, (concatOut q.2.1 q.2.2, q.2.1.1)))
  let P_BZ : ProbDist ((Fin (m + n) → Bool) × DelOut (m + n)) :=
    P_BZL.map (fun q => (q.1, q.2.1))
  -- Show mutualInfo P_BZL = mutualInfo P₁₂
  have hMI_BZL : mutualInfo P_BZL = mutualInfo P₁₂ := by
    have hinj_all : Function.Injective (fun q : ((Fin m → Bool) × (Fin n → Bool)) × (DelOut m × DelOut n) =>
        (mergeMask q.1, (concatOut q.2.1 q.2.2, q.2.1.1))) := by
      rintro ⟨b1, z1⟩ ⟨b2, z2⟩ h
      exact Prod.ext ((splitWordEquiv m n).symm.injective (Prod.mk.inj h).1) (hconcat_inj (Prod.mk.inj h).2)
    have hfst_eq : P_BZL.fst = P₁₂.fst.map mergeMask := by
      apply probDist_ext; intro B
      simp only [ProbDist.fst, P_BZL, ProbDist.map]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      trans (∑ b : (Fin m → Bool) × (Fin n → Bool), ∑ z : DelOut m × DelOut n,
          if mergeMask b = B then P₁₂.pmf (b, z) else 0)
      · refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single (concatOut z.1 z.2, z.1.1)]
        · simp [Prod.mk.injEq]
        · intro y _ hy; simp [Prod.mk.injEq, Ne.symm hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : mergeMask b = B <;> simp [hb]
    have hsnd_eq : P_BZL.snd = P₁₂.snd.map (fun p : DelOut m × DelOut n => (concatOut p.1 p.2, p.1.1)) := by
      apply probDist_ext; intro y
      simp only [ProbDist.snd, P_BZL, ProbDist.map]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      trans (∑ z : DelOut m × DelOut n, ∑ b : (Fin m → Bool) × (Fin n → Bool),
          if (concatOut z.1 z.2, z.1.1) = y then P₁₂.pmf (b, z) else 0)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single (mergeMask b)]
        · simp [Prod.mk.injEq]
        · intro B _ hB; simp [Prod.mk.injEq, Ne.symm hB]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : (concatOut z.1 z.2, z.1.1) = y <;> simp [hz]
    unfold mutualInfo
    rw [show shannonEntropy P_BZL = shannonEntropy P₁₂ from hH_inj _ _ hinj_all,
        hfst_eq, hsnd_eq,
        hH_inj _ _ (splitWordEquiv m n).symm.injective, hH_inj _ _ hconcat_inj]
  -- Show P_BZ = cascadeBZ hu0 hu1 hq0 hq1 x!
  have hPBZ_eq : P_BZ = cascadeBZ hu0 hu1 hq0 hq1 x := by
    apply probDist_ext; rintro ⟨B, z⟩
    have hmap_comp : P_BZ = (prodDist P₁ P₂).map (fun p => (mergeMask (p.1.1, p.2.1), concatOut p.1.2 p.2.2)) := by
      apply probDist_ext; intro r
      have hcollapse : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
          (Q : ProbDist α) (f : α → β) (g : β → γ) (c : γ),
          ((Q.map f).map g).pmf c = (Q.map (g ∘ f)).pmf c := by
        intro α β γ _ _ _ Q f g c
        simp only [ProbDist.map, Function.comp_apply]
        trans (∑ a : α, ∑ b : β, if g b = c ∧ f a = b then Q.pmf a else 0)
        · trans (∑ b : β, ∑ a : α, if g b = c ∧ f a = b then Q.pmf a else 0)
          · refine Finset.sum_congr rfl fun b _ => by
              by_cases h : g b = c
              · rw [if_pos h]; refine Finset.sum_congr rfl fun a _ => by by_cases h2 : f a = b <;> simp [h, h2]
              · rw [if_neg h]; symm; exact Finset.sum_eq_zero fun a _ => if_neg (fun hc => h hc.1)
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single (f a)]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ _) h
      have h1 := hcollapse P₁₂ (fun q => (mergeMask q.1, (concatOut q.2.1 q.2.2, q.2.1.1)))
        (fun q => (q.1, q.2.1)) r
      have h2 := hcollapse (prodDist P₁ P₂) (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
        ((fun q => (q.1, q.2.1)) ∘ (fun q => (mergeMask q.1, (concatOut q.2.1 q.2.2, q.2.1.1)))) r
      exact h1.trans h2
    rw [hmap_comp]
    -- Expand both sides in terms of masks (B₁, E₁) and (B₂, E₂)!
    simp only [ProbDist.map, prodDist, P₁, P₂, cascadeBZ, cascadeMaskDist]
    let eS := splitWordEquiv m n
    have hmerge_mask : ∀ (B₁ E₁ : Fin m → Bool) (B₂ E₂ : Fin n → Bool),
        applyMaskOut x (fun i => mergeMask (B₁, B₂) i && mergeMask (E₁, E₂) i) =
        concatOut (applyMaskOut x₁ (fun i => B₁ i && E₁ i)) (applyMaskOut x₂ (fun i => B₂ i && E₂ i)) := fun B₁ E₁ B₂ E₂ => by
      rw [applyMaskOut_eq_iff]
      have hcat : List.ofFn (concatOut (applyMaskOut x₁ (fun i => B₁ i && E₁ i))
            (applyMaskOut x₂ (fun i => B₂ i && E₂ i))).2 =
          applyMask x₁ (fun i => B₁ i && E₁ i) ++ applyMask x₂ (fun i => B₂ i && E₂ i) := by
        dsimp only [concatOut]; rw [List.ofFn_get]; simp [applyMaskOut]
      rw [hcat]
      have hD_eq : (fun i => mergeMask (B₁, B₂) i && mergeMask (E₁, E₂) i) =
          Fin.append (fun i => B₁ i && E₁ i) (fun i => B₂ i && E₂ i) := by
        funext i; dsimp [mergeMask, splitWordEquiv]
        by_cases h : i.1 < m <;> simp [Fin.append, Fin.addCases, h]
      have hx_eq : x = Fin.append x₁ x₂ := ((splitWordEquiv m n).left_inv x).symm
      rw [hD_eq, hx_eq]
      exact applyMask_append x₁ x₂ (fun i => B₁ i && E₁ i) (fun i => B₂ i && E₂ i)
    have hmerge_w : ∀ (p : ℝ) (D₁ : Fin m → Bool) (D₂ : Fin n → Bool),
        maskWeight p (mergeMask (D₁, D₂)) = maskWeight p D₁ * maskWeight p D₂ := fun p D₁ D₂ =>
      maskWeight_append p D₁ D₂
    -- Rewrite RHS by splitting (B', E') via eS
    have hrhs : (∑ x_1 : (Fin (m + n) → Bool) × (Fin (m + n) → Bool),
          if (x_1.1, applyMaskOut x (fun i => x_1.1 i && x_1.2 i)) = (B, z) then
            maskWeight u x_1.1 * maskWeight q x_1.2
          else 0) =
        ∑ b1 : Fin m → Bool, ∑ e1 : Fin m → Bool, ∑ b2 : Fin n → Bool, ∑ e2 : Fin n → Bool,
          if (mergeMask (b1, b2), concatOut (applyMaskOut x₁ (fun i => b1 i && e1 i))
              (applyMaskOut x₂ (fun i => b2 i && e2 i))) = (B, z) then
            (maskWeight u b1 * maskWeight q e1) * (maskWeight u b2 * maskWeight q e2)
          else 0 := by
      let eAll : ((Fin m → Bool) × (Fin m → Bool)) × ((Fin n → Bool) × (Fin n → Bool)) ≃
          (Fin (m + n) → Bool) × (Fin (m + n) → Bool) :=
        { toFun := fun ⟨⟨b1, e1⟩, ⟨b2, e2⟩⟩ => (mergeMask (b1, b2), mergeMask (e1, e2))
          invFun := fun ⟨B', E'⟩ => (((eS B').1, (eS E').1), ((eS B').2, (eS E').2))
          left_inv := fun ⟨⟨b1, e1⟩, ⟨b2, e2⟩⟩ => by
            have h1 := eS.apply_symm_apply (b1, b2)
            have h2 := eS.apply_symm_apply (e1, e2)
            simp [mergeMask, eS, h1, h2]
          right_inv := fun ⟨B', E'⟩ => by
            simp [mergeMask, eS] }
      rw [← Equiv.sum_comp eAll, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun e1 _ =>
        Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun e2 _ => ?_
      simp only [eAll, Equiv.coe_fn_mk, hmerge_mask, hmerge_w]
      split_ifs <;> ring
    refine Eq.trans ?_ (Eq.trans hrhs.symm (Finset.sum_congr rfl fun a _ => by congr 1))
    -- Collapse LHS sums over (z1, z2) and (b1', b2')!
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    trans (∑ b1 : Fin m → Bool, ∑ e1 : Fin m → Bool, ∑ b2 : Fin n → Bool, ∑ e2 : Fin n → Bool,
        ∑ b1' : Fin m → Bool, ∑ z1 : DelOut m, ∑ b2' : Fin n → Bool, ∑ z2 : DelOut n,
          if (mergeMask (b1', b2'), concatOut z1 z2) = (B, z) ∧
             (b1, applyMaskOut x₁ (fun i => b1 i && e1 i)) = (b1', z1) ∧
             (b2, applyMaskOut x₂ (fun i => b2 i && e2 i)) = (b2', z2)
          then (maskWeight u b1 * maskWeight q e1) * (maskWeight u b2 * maskWeight q e2) else 0)
    · -- Rearrange sums on LHS
      have hlhs1 : ∀ b1' z1 b2' z2,
          (if (mergeMask (b1', b2'), concatOut z1 z2) = (B, z) then
            (∑ a : (Fin m → Bool) × (Fin m → Bool),
              if (a.1, applyMaskOut x₁ (fun i => a.1 i && a.2 i)) = (b1', z1) then maskWeight u a.1 * maskWeight q a.2 else 0) *
            (∑ c : (Fin n → Bool) × (Fin n → Bool),
              if (c.1, applyMaskOut x₂ (fun i => c.1 i && c.2 i)) = (b2', z2) then maskWeight u c.1 * maskWeight q c.2 else 0)
          else 0) =
          ∑ b1 : Fin m → Bool, ∑ e1 : Fin m → Bool, ∑ b2 : Fin n → Bool, ∑ e2 : Fin n → Bool,
            if (mergeMask (b1', b2'), concatOut z1 z2) = (B, z) ∧
               (b1, applyMaskOut x₁ (fun i => b1 i && e1 i)) = (b1', z1) ∧
               (b2, applyMaskOut x₂ (fun i => b2 i && e2 i)) = (b2', z2)
            then (maskWeight u b1 * maskWeight q e1) * (maskWeight u b2 * maskWeight q e2) else 0 := fun b1' z1 b2' z2 => by
        by_cases h0 : (mergeMask (b1', b2'), concatOut z1 z2) = (B, z)
        · simp only [h0, true_and, ↓reduceIte, Fintype.sum_prod_type]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b1 _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b2 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e2 _ => ?_
          by_cases h1 : (b1, applyMaskOut x₁ (fun i => b1 i && e1 i)) = (b1', z1) <;>
          by_cases h2 : (b2, applyMaskOut x₂ (fun i => b2 i && e2 i)) = (b2', z2) <;>
          simp [h1, h2]
        · simp [h0]
      refine Eq.trans (Finset.sum_congr rfl fun b1' _ => Finset.sum_congr rfl fun z1 _ =>
        Finset.sum_congr rfl fun b2' _ => Finset.sum_congr rfl fun z2 _ => by
          convert hlhs1 b1' z1 b2' z2 using 1
          simp only [Fintype.sum_prod_type]) ?_
      -- Swap outer 4 sums (b1', z1, b2', z2) with inner 4 sums (b1, e1, b2, e2) via Prod
      let f : ((Fin m → Bool) × DelOut m × (Fin n → Bool) × DelOut n) →
              ((Fin m → Bool) × (Fin m → Bool) × (Fin n → Bool) × (Fin n → Bool)) → ℝ :=
        fun ⟨b1', z1, b2', z2⟩ ⟨b1, e1, b2, e2⟩ =>
          if (mergeMask (b1', b2'), concatOut z1 z2) = (B, z) ∧
             (b1, applyMaskOut x₁ (fun i => b1 i && e1 i)) = (b1', z1) ∧
             (b2, applyMaskOut x₂ (fun i => b2 i && e2 i)) = (b2', z2)
          then (maskWeight u b1 * maskWeight q e1) * (maskWeight u b2 * maskWeight q e2) else 0
      have hcomm := Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := f)
      simpa only [f, Fintype.sum_prod_type] using hcomm
    · refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun e1 _ =>
        Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun e2 _ => ?_
      rw [Finset.sum_eq_single b1]
      · rw [Finset.sum_eq_single (applyMaskOut x₁ (fun i => b1 i && e1 i))]
        · rw [Finset.sum_eq_single b2]
          · rw [Finset.sum_eq_single (applyMaskOut x₂ (fun i => b2 i && e2 i))]
            · simp
            · intro z2 _ hz2; simp [Prod.mk.injEq, Ne.symm hz2]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b2' _ hb2'; apply Finset.sum_eq_zero; intro z2 _; simp [Prod.mk.injEq, Ne.symm hb2']
          · intro h; exact absurd (Finset.mem_univ b2) h
        · intro z1 _ hz1; apply Finset.sum_eq_zero; intro b2' _; apply Finset.sum_eq_zero; intro z2 _; simp [Prod.mk.injEq, Ne.symm hz1]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b1' _ hb1'; apply Finset.sum_eq_zero; intro z1 _; apply Finset.sum_eq_zero; intro b2' _; apply Finset.sum_eq_zero; intro z2 _; simp [Prod.mk.injEq, Ne.symm hb1']
      · intro h; exact absurd (Finset.mem_univ b1) h
  -- Finally, compare mutualInfo P_BZL ≤ mutualInfo P_BZ + log2 (m + 1)!
  have hfst_PBZ : P_BZ.fst = P_BZL.fst := by
    apply probDist_ext; intro B
    simp only [ProbDist.fst, P_BZ, ProbDist.map]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single B]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single y.1]
      · simp
      · intro z _ hz; simp [Prod.mk.injEq, Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro B' _ hB'; apply Finset.sum_eq_zero; intro y _; apply Finset.sum_eq_zero; intro z _; simp [Prod.mk.injEq, hB']
    · intro h; exact absurd (Finset.mem_univ B) h
  have hsnd_PBZ : P_BZ.snd = P_BZL.snd.fst := by
    apply probDist_ext; intro z
    simp only [ProbDist.snd, ProbDist.fst, P_BZ, ProbDist.map]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    trans (∑ B : Fin (m + n) → Bool, ∑ y : DelOut (m + n) × Fin (m + 1),
        if y.1 = z then P_BZL.pmf (B, y) else 0)
    · refine Finset.sum_congr rfl fun B _ => ?_
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single B]
      · simp [Prod.mk.injEq]
      · intro B' _ hB'; simp [Prod.mk.injEq, Ne.symm hB']
      · intro h; exact absurd (Finset.mem_univ B) h
    · rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_eq_single z]
      · refine Finset.sum_congr rfl fun ℓ _ => ?_
        refine Finset.sum_congr rfl fun B _ => by simp
      · intro z' _ hz'; apply Finset.sum_eq_zero; intro ℓ _; apply Finset.sum_eq_zero; intro B _; simp [hz']
      · intro h; exact absurd (Finset.mem_univ z) h
  have hH_le : shannonEntropy P_BZ ≤ shannonEntropy P_BZL := shannonEntropy_map_le P_BZL _
  have hHsnd_le : shannonEntropy P_BZL.snd ≤ shannonEntropy P_BZ.snd + log2 ((m : ℝ) + 1) := by
    have h1 := shannonEntropy_le_fst_add_snd P_BZL.snd
    have h2 : shannonEntropy P_BZL.snd.snd ≤ log2 ((m : ℝ) + 1) := by
      have := shannonEntropy_le_log2_card P_BZL.snd.snd
      simpa [Fintype.card_fin] using this
    rw [hsnd_PBZ]; linarith
  rw [← hPBZ_eq, ← hMI_prod, ← hMI_BZL]
  unfold mutualInfo
  rw [hfst_PBZ]
  linarith

/-- Slice block `j : Fin k` of length `N` from a word of length `k * N`. -/
def sliceBlock {k N : ℕ} (j : Fin k) (x : Word (k * N)) : Word N :=
  fun i => x ⟨j.1 * N + i.1, by
    have hj := j.2; have hi := i.2
    calc j.1 * N + i.1 < j.1 * N + N := Nat.add_lt_add_left hi _
      _ = (j.1 + 1) * N := by ring
      _ ≤ k * N := Nat.mul_le_mul_right N hj⟩

/-- **k-block superadditivity of cascade mask information:**
`∑_{j < k} I(B^{(j)}; Z^{(j)}) - k log₂(N + 1) ≤ I(B; Z)`. -/
lemma cascade_block_superadditivity (k N : ℕ) {u q : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : Word (k * N)) :
    (∑ j : Fin k, mutualInfo (cascadeBZ hu0 hu1 hq0 hq1 (sliceBlock j x))) -
        (k : ℝ) * log2 ((N : ℝ) + 1) ≤
      mutualInfo (cascadeBZ hu0 hu1 hq0 hq1 x) := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_mul, sub_zero]
    exact mutualInfo_nonneg _
  | succ k ih =>
    -- Split (k + 1) * N = N + k * N!
    have hcast_len : (k + 1) * N = N + k * N := by ring
    let x' : Word (N + k * N) := fun i => x ⟨i.1, by omega⟩
    have hMI_cast : mutualInfo (cascadeBZ hu0 hu1 hq0 hq1 x') = mutualInfo (cascadeBZ hu0 hu1 hq0 hq1 x) := by
      have hgen : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (y : Word n₁),
          mutualInfo (cascadeBZ hu0 hu1 hq0 hq1 (fun i : Fin n₂ => y ⟨i.1, h ▸ i.2⟩)) =
          mutualInfo (cascadeBZ hu0 hu1 hq0 hq1 y) := by
        intro n₁ n₂ h y; subst h; rfl
      exact hgen hcast_len x
    have htwo := cascade_two_block_superadditivity hu0 hu1 hq0 hq1 x'
    have hhead : (splitWordEquiv N (k * N) x').1 = sliceBlock (0 : Fin (k + 1)) x := by
      funext i; simp [splitWordEquiv, sliceBlock, x']
    have htail : ∀ j : Fin k, sliceBlock j (splitWordEquiv N (k * N) x').2 = sliceBlock j.succ x := fun j => by
      funext i; dsimp only [splitWordEquiv, sliceBlock, x', Equiv.coe_fn_mk, Fin.natAdd, Fin.val_succ]
      congr 1; apply Fin.ext; dsimp only; ring
    have hih := ih (splitWordEquiv N (k * N) x').2
    simp_rw [htail] at hih
    rw [Fin.sum_univ_succ, ← hhead, ← hMI_cast]
    push_cast
    linarith

/-! ### Theorem 2 (`thm:strict-cascade`): Strict Quantitative Cascade Inequality -/

set_option maxHeartbeats 800000 in
/-- **Theorem 2 (`thm:strict-cascade`):**
For every `0 < a < b < 1`, there exists `c_{a,b} > 0` such that for all `p ∈ [a, b]` and
`q ∈ (p, 1]`, setting `u = p / q` and `r = 1 - u`,
`u F(q) - F(p) ≥ c_{a,b} * r^6 / log₂^5(e / r)`. -/
theorem thm_strict_cascade (hDoob : DoobMaximalBernoulli) (hMD : MitzenmacherDrinea2006)
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    ∃ c_ab : ℝ, 0 < c_ab ∧
      ∀ {p q : ℝ}, a ≤ p → p ≤ b → p < q → q ≤ 1 →
        let u : ℝ := p / q
        let r : ℝ := 1 - u
        c_ab * (r ^ 6 / (log2 (Real.exp 1 / r)) ^ 5) ≤ u * F q - F p := by
  -- Step 1: Choose ρ ∈ (0, 1/8) such that binaryEntropy (4 * ρ) < a / 18!
  have hrho_ex : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 8 ∧ binaryEntropy (4 * ρ) < a / 18 := by
    -- Real.continuous_mul_log gives Tendsto (fun t => -(t * log t / log 2) - ((1 - t) * log (1 - t) / log 2)) (𝓝[>] 0) (𝓝 0)
    have hcont_f : Continuous (fun t : ℝ => -(t * Real.log t / Real.log 2) - (1 - t) * Real.log (1 - t) / Real.log 2) := by
      have h1 : Continuous (fun t : ℝ => -(t * Real.log t / Real.log 2)) :=
        (Real.continuous_mul_log.div_const (Real.log 2)).neg
      have h2 : Continuous (fun t : ℝ => (1 - t) * Real.log (1 - t) / Real.log 2) :=
        (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).div_const (Real.log 2)
      exact h1.sub h2
    have hlim0 : Tendsto (fun t : ℝ => -(t * Real.log t / Real.log 2) - (1 - t) * Real.log (1 - t) / Real.log 2)
        (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun t : ℝ => -(t * Real.log t / Real.log 2) - (1 - t) * Real.log (1 - t) / Real.log 2)
          (𝓝 0) (𝓝 0) := by
        simpa using hcont_f.continuousAt (x := 0) |>.tendsto
      exact h.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 / 2 ∧
        -(t * Real.log t / Real.log 2) - (1 - t) * Real.log (1 - t) / Real.log 2 < a / 18 :=
      (Filter.Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun t ht => ht.2).and
        (hlim0.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < a / 18)))
    obtain ⟨t, ⟨ht_half, ht_lt⟩, ht_pos⟩ := (hev.and self_mem_nhdsWithin).exists
    refine ⟨t / 4, by linarith, by linarith, ?_⟩
    rw [show 4 * (t / 4) = t by ring]
    unfold binaryEntropy negPLogP log2
    rw [if_neg (not_le.mpr ht_pos), if_neg (not_le.mpr (by linarith : 0 < 1 - t))]
    have heq : -t * (Real.log t / Real.log 2) + -(1 - t) * (Real.log (1 - t) / Real.log 2) =
        -(t * Real.log t / Real.log 2) - (1 - t) * Real.log (1 - t) / Real.log 2 := by ring
    linarith
  obtain ⟨ρ, hρ0, hρ_lt, hbin_lt⟩ := hrho_ex
  have hρ1 : ρ < 1 := by linarith
  -- Step 2: Obtain m₀, c₁ from Theorem 1 (thm_multiscale_mask)!
  obtain ⟨m₀, c₁, hm0_ge2, hm0_even, hc1_pos, hmask_thm⟩ :=
    thm_multiscale_mask hDoob ha0 hab hb1 hρ0 hρ1
  -- Step 3: For every even m ≥ max m₀ ⌈ρ^{-1/6}⌉, prove eq. (347):
  --   u F(q) - F(p) ≥ (2 ρ c₁ r m - log₂(m⁶ + 1)) / m⁶!
  have hm_bound : ∀ (m : ℕ), m₀ ≤ m → Even m → 1 / ρ ≤ (m ^ 6 : ℝ) →
      ∀ {p q : ℝ}, a ≤ p → p ≤ b → p < q → q ≤ 1 →
        let u : ℝ := p / q
        let r : ℝ := 1 - u
        (2 * ρ * c₁ * r * (m : ℝ) - log2 ((m ^ 6 : ℝ) + 1)) / (m ^ 6 : ℝ) ≤ u * F q - F p := by
    intro m hm_m0 hmeven hm6_rho p q hp_lo hp_hi hpq hq1 u r
    set N := m ^ 6
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < N := by dsimp [N]; rw [Nat.cast_pow]; exact pow_pos hm_pos 6
    have hN_ge2 : 2 ≤ N := by
      have : 2 ≤ m := by omega
      dsimp [N]; calc 2 ≤ m := this
        _ ≤ m ^ 6 := Nat.le_self_pow (by decide) m
    have hp0 : 0 < p := lt_of_lt_of_le ha0 hp_lo
    have hp1 : p < 1 := lt_of_le_of_lt hp_hi hb1
    have hq0 : 0 ≤ q := (lt_trans hp0 hpq).le
    have hu0 : 0 ≤ u := div_nonneg hp0.le (lt_trans hp0 hpq).le
    have hu1 : u ≤ 1 := (div_le_one (lt_trans hp0 hpq)).mpr hpq.le
    -- For every k ≥ ⌈18 / (a N)⌉ + 1, prove the finite-n inequality and let k → ∞!
    have hk_ineq : ∀ k : ℕ, 1 ≤ k → 18 / (a * (N : ℝ)) ≤ (k : ℝ) →
        (2 * ρ * c₁ * r * (m : ℝ) - log2 ((N : ℝ) + 1)) / (N : ℝ) -
          2 * log2 ((k * N : ℝ) + 1) / ((k : ℝ) * (N : ℝ)) ≤ u * F q - F p := fun k hk1 hka => by
      set n := k * N
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hn_ge2 : 2 ≤ n := by dsimp [n]; nlinarith
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn_cast : (n : ℝ) = (k : ℝ) * (N : ℝ) := by dsimp [n]; push_cast; rfl
      -- Pick capacity-achieving input P for J n p
      obtain ⟨P, hP_att, _⟩ := existsUnique_maximizer_J (n := n) hp0 hp1
      -- Step 3a: H(P) ≥ J n p ≥ n F p ≥ (a / 9) n (by hMD)
      have hFn_lb : (a / 9) * (n : ℝ) ≤ J n p := by
        have h1 : (n : ℝ) * F p ≤ J n p := by
          have := (le_div_iff₀ hn_pos).mp (F_le_J_div p (by omega : 0 < n))
          linarith
        have h2 : p / 9 ≤ F p := hMD.lower_bound p ⟨hp0.le, hp1.le⟩
        nlinarith
      have hH_ge : (a / 9) * (n : ℝ) ≤ shannonEntropy P := by
        have h1 : deletionChannelMI (1 - p) n P ≤ shannonEntropy P := by
          rw [← deletionDMC_mutualInfo_eq p hp0.le hp1.le n P]
          have hce := condEntropy_nonneg ((deletionDMC p hp0.le hp1.le n).joint P)
          have hfst : ((deletionDMC p hp0.le hp1.le n).joint P).fst = P := by
            apply probDist_ext; intro x
            simp only [ProbDist.fst, DMC.joint, ← Finset.mul_sum, (deletionDMC p hp0.le hp1.le n).sum_one, mul_one]
          unfold DMC.mutualInfo mutualInfo
          have hce' : 0 ≤ shannonEntropy ((deletionDMC p hp0.le hp1.le n).joint P) -
              shannonEntropy ((deletionDMC p hp0.le hp1.le n).joint P).snd := hce
          rw [hfst]; linarith
        linarith
      -- Step 3b: Deduce 𝔼[T(X)] ≥ 4 ρ (n - 1) using shannonEntropy_le_one_add_adjTransitions!
      have hET_ge : 4 * ρ * ((n - 1 : ℕ) : ℝ) ≤ ∑ x : Word n, P.pmf x * (adjTransitions x : ℝ) := by
        have hH_ub := shannonEntropy_le_one_add_adjTransitions hn_ge2 P
        set avgT := (∑ x : Word n, P.pmf x * (adjTransitions x : ℝ)) / ((n - 1 : ℕ) : ℝ)
        have hnm1_pos : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
        have havgT0 : 0 ≤ avgT := div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (Nat.cast_nonneg _)) hnm1_pos.le
        have havgT_ge : 4 * ρ ≤ avgT := by
          by_contra hlt; push_neg at hlt
          -- binaryEntropy is strictly increasing on [0, 1/2], so binaryEntropy avgT ≤ binaryEntropy (4 * ρ) < a / 18!
          have hmono : binaryEntropy avgT ≤ binaryEntropy (4 * ρ) := by
            have hderiv_nn : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 ≤ deriv binaryEntropy t := fun t ht => by
              have hd : HasDerivAt binaryEntropy (log2 ((1 - t) / t)) t := by
                have heq : binaryEntropy =ᶠ[𝓝 t] (fun s => -(s * Real.log s / Real.log 2) - (1 - s) * Real.log (1 - s) / Real.log 2) := by
                  filter_upwards [Ioo_mem_nhds ht.1 (by linarith [ht.2] : t < 1)] with s hs
                  unfold binaryEntropy negPLogP log2
                  rw [if_neg (not_le.mpr hs.1), if_neg (not_le.mpr (by linarith [hs.2] : 0 < 1 - s))]; ring
                have hd1 : HasDerivAt (fun s : ℝ => s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
                  (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.1.ne')
                have hd2 : HasDerivAt (fun s : ℝ => (1 - s) * Real.log (1 - s))
                    (-(1 * Real.log (1 - t) + (1 - t) * (1 - t)⁻¹)) t := by
                  have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
                    ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by ring)
                  have hb : HasDerivAt (fun s : ℝ => s * Real.log s) (1 * Real.log (1 - t) + (1 - t) * (1 - t)⁻¹) (1 - t) :=
                    (hasDerivAt_id (1 - t)).mul (Real.hasDerivAt_log (by linarith [ht.2]))
                  have hcomp : HasDerivAt (fun s : ℝ => (1 - s) * Real.log (1 - s))
                      ((1 * Real.log (1 - t) + (1 - t) * (1 - t)⁻¹) * (-1)) t := by
                    simpa only [Function.comp_def] using hb.comp t ha
                  exact hcomp.congr_deriv (by ring)
                have htot := ((hd1.div_const (Real.log 2)).neg).sub (hd2.div_const (Real.log 2))
                refine (htot.congr_deriv ?_).congr_of_eventuallyEq heq
                unfold log2
                rw [mul_inv_cancel₀ ht.1.ne', mul_inv_cancel₀ (by linarith [ht.2] : (1 - t) ≠ 0),
                    Real.log_div (by linarith [ht.2]) ht.1.ne']
                ring
              rw [hd.deriv]; unfold log2
              refine div_nonneg (Real.log_nonneg ?_) (Real.log_pos one_lt_two).le
              rw [one_le_div ht.1]; linarith [ht.2]
            have hcont : ContinuousOn binaryEntropy (Set.Icc 0 (1 / 2)) := by
              have hcf : Continuous (fun s : ℝ => -(s * Real.log s / Real.log 2) - (1 - s) * Real.log (1 - s) / Real.log 2) :=
                ((Real.continuous_mul_log.div_const (Real.log 2)).neg).sub
                  ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).div_const (Real.log 2))
              refine hcf.continuousOn.congr fun s hs => ?_
              unfold binaryEntropy negPLogP log2
              by_cases hs0 : s ≤ 0
              · have : s = 0 := le_antisymm hs0 hs.1; subst this; simp
              · rw [if_neg hs0, if_neg (by linarith [hs.2] : ¬(1 - s ≤ 0))]; ring
            have hmon := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2)) hcont
              (fun t ht => by
                rw [interior_Icc] at ht
                have hd : HasDerivAt binaryEntropy (log2 ((1 - t) / t)) t := by
                  have heq : binaryEntropy =ᶠ[𝓝 t] (fun s => -(s * Real.log s / Real.log 2) - (1 - s) * Real.log (1 - s) / Real.log 2) := by
                    filter_upwards [Ioo_mem_nhds ht.1 (by linarith [ht.2] : t < 1)] with s hs
                    unfold binaryEntropy negPLogP log2
                    rw [if_neg (not_le.mpr hs.1), if_neg (not_le.mpr (by linarith [hs.2] : 0 < 1 - s))]; ring
                  have hd1 : HasDerivAt (fun s : ℝ => s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
                    (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.1.ne')
                  have hd2 : HasDerivAt (fun s : ℝ => (1 - s) * Real.log (1 - s))
                      (-(1 * Real.log (1 - t) + (1 - t) * (1 - t)⁻¹)) t := by
                    have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
                      ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by ring)
                    have hb : HasDerivAt (fun s : ℝ => s * Real.log s) (1 * Real.log (1 - t) + (1 - t) * (1 - t)⁻¹) (1 - t) :=
                      (hasDerivAt_id (1 - t)).mul (Real.hasDerivAt_log (by linarith [ht.2]))
                    have hcomp : HasDerivAt (fun s : ℝ => (1 - s) * Real.log (1 - s))
                        ((1 * Real.log (1 - t) + (1 - t) * (1 - t)⁻¹) * (-1)) t := by
                      simpa only [Function.comp_def] using hb.comp t ha
                    exact hcomp.congr_deriv (by ring)
                  refine (((hd1.div_const (Real.log 2)).neg).sub (hd2.div_const (Real.log 2)) |>.congr_deriv ?_).congr_of_eventuallyEq heq
                  unfold log2; rw [mul_inv_cancel₀ ht.1.ne', mul_inv_cancel₀ (by linarith [ht.2] : (1 - t) ≠ 0), Real.log_div (by linarith [ht.2]) ht.1.ne']; ring
                exact hd.differentiableAt.differentiableWithinAt)
              (fun t ht => by rw [interior_Icc] at ht; exact hderiv_nn t ht)
            exact hmon ⟨havgT0, by linarith⟩ ⟨by linarith, by linarith⟩ hlt.le
          have h1n : (1 : ℝ) ≤ a * (n : ℝ) / 18 := by
            rw [hn_cast]
            have : 18 ≤ (k : ℝ) * (a * (N : ℝ)) := by rwa [div_le_iff₀ (mul_pos ha0 hN_pos)] at hka
            linarith
          have hnm1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
          have hlt2 : 1 + ((n - 1 : ℕ) : ℝ) * binaryEntropy avgT < (a / 9) * (n : ℝ) := by
            have h1 : ((n - 1 : ℕ) : ℝ) * binaryEntropy avgT < ((n - 1 : ℕ) : ℝ) * (a / 18) :=
              mul_lt_mul_of_pos_left (lt_of_le_of_lt hmono hbin_lt) hnm1_pos
            nlinarith
          linarith
        rwa [le_div_iff₀ hnm1_pos] at havgT_ge
      -- Step 3c: Average over k blocks of length N: ∑ j Pr(T_j ≥ ρ N) ≥ 2 ρ k!
      have hgood_avg : 2 * ρ * (k : ℝ) ≤
          ∑ x : Word n, P.pmf x *
            ((Finset.univ.filter (fun j : Fin k => ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ))).card : ℝ) := by
        -- For every x : Word n, adjTransitions x ≤ ∑ j, adjTransitions (sliceBlock j x) + (k - 1)!
        have hdrop : ∀ x : Word n, (adjTransitions x : ℝ) ≤
            (∑ j : Fin k, (adjTransitions (sliceBlock j x) : ℝ)) + ((k : ℝ) - 1) := fun x => by
          have hnat : adjTransitions x ≤ (∑ j : Fin k, adjTransitions (sliceBlock j x)) + (k - 1) := by
            unfold adjTransitions
            let S_all := Finset.univ.filter (fun i : Fin (n - 1) => x ⟨i.1, by omega⟩ ≠ x ⟨i.1 + 1, by omega⟩)
            let S_int := S_all.filter (fun i : Fin (n - 1) => i.1 % N + 1 < N)
            let S_bdry := S_all.filter (fun i : Fin (n - 1) => ¬(i.1 % N + 1 < N))
            have hpart : S_all.card = S_int.card + S_bdry.card := (Finset.card_filter_add_card_filter_not _).symm
            have hbdry_le : S_bdry.card ≤ k - 1 := by
              have hinj : Set.InjOn (fun i : Fin (n - 1) => i.1 / N) S_bdry := fun a ha b hb hdiv => by
                have ha' : a.1 % N = N - 1 := by
                  have h1 := (Finset.mem_filter.mp ha).2
                  have h2 := Nat.mod_lt a.1 (by omega : 0 < N)
                  omega
                have hb' : b.1 % N = N - 1 := by
                  have h1 := (Finset.mem_filter.mp hb).2
                  have h2 := Nat.mod_lt b.1 (by omega : 0 < N)
                  omega
                dsimp only at hdiv
                exact Fin.ext (by rw [← Nat.div_add_mod a.1 N, ← Nat.div_add_mod b.1 N, hdiv, ha', hb'])
              have hmaps : ∀ i ∈ S_bdry, i.1 / N ∈ Finset.range (k - 1) := fun i hi => by
                rw [Finset.mem_range]
                have h1 := (Finset.mem_filter.mp hi).2
                have h2 := Nat.mod_lt i.1 (by omega : 0 < N)
                have h3 : i.1 < k * N - 1 := i.2
                have h4 := Nat.div_add_mod i.1 N
                have hmod : i.1 % N = N - 1 := by omega
                have hmul_eq : (i.1 / N + 1) * N = N * (i.1 / N) + N := by ring
                have hmul : (i.1 / N + 1) * N < k * N := by omega
                have hlt : i.1 / N + 1 < k := Nat.lt_of_mul_lt_mul_right hmul
                omega
              calc S_bdry.card ≤ (Finset.range (k - 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
                _ = k - 1 := Finset.card_range _
            have hint_le : S_int.card ≤ ∑ j : Fin k, (Finset.univ.filter (fun r : Fin (N - 1) =>
                sliceBlock j x ⟨r.1, by omega⟩ ≠ sliceBlock j x ⟨r.1 + 1, by omega⟩)).card := by
              have hsub : S_int ⊆ Finset.univ.biUnion (fun j : Fin k =>
                  (Finset.univ.filter (fun r : Fin (N - 1) =>
                    sliceBlock j x ⟨r.1, by omega⟩ ≠ sliceBlock j x ⟨r.1 + 1, by omega⟩)).image
                    (fun r : Fin (N - 1) => (⟨j.1 * N + r.1, by
                      have hj := j.2; have hr := r.2
                      have hjn : (j.1 + 1) * N ≤ k * N := Nat.mul_le_mul_right N hj
                      have heq : (j.1 + 1) * N = j.1 * N + N := by ring
                      omega⟩ : Fin (n - 1)))) := by
                intro i hi
                have hi_all := (Finset.mem_filter.mp hi).1
                have hi_mod := (Finset.mem_filter.mp hi).2
                have hi_ne := (Finset.mem_filter.mp hi_all).2
                have hj_lt : i.1 / N < k := by
                  have : i.1 < k * N := by have := i.2; omega
                  exact Nat.div_lt_of_lt_mul (by linarith)
                refine Finset.mem_biUnion.mpr ⟨⟨i.1 / N, hj_lt⟩, Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
                refine ⟨⟨i.1 % N, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · simp only [sliceBlock]
                  have h1 : i.1 / N * N + i.1 % N = i.1 := by have := Nat.div_add_mod i.1 N; linarith
                  have h2 : i.1 / N * N + (i.1 % N + 1) = i.1 + 1 := by omega
                  convert hi_ne using 2 <;> exact Fin.ext (by dsimp; omega)
                · exact Fin.ext (by have := Nat.div_add_mod i.1 N; dsimp; linarith)
              calc S_int.card ≤ _ := Finset.card_le_card hsub
                _ ≤ ∑ j : Fin k, ((Finset.univ.filter _).image _).card := Finset.card_biUnion_le
                _ ≤ _ := Finset.sum_le_sum fun j _ => Finset.card_image_le
            change S_all.card ≤ _
            omega
          have hR : (adjTransitions x : ℝ) ≤ (∑ j : Fin k, (adjTransitions (sliceBlock j x) : ℝ)) + ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast hnat
          rw [Nat.cast_sub hk1, Nat.cast_one] at hR; exact hR
        -- For every x and j, adjTransitions (sliceBlock j x) ≤ ρ N + N * 1_{≥ ρ N}!
        have hmarkov : ∀ x : Word n,
            ∑ j : Fin k, (adjTransitions (sliceBlock j x) : ℝ) ≤
            ρ * (n : ℝ) + (N : ℝ) * ((Finset.univ.filter (fun j : Fin k => ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ))).card : ℝ) := fun x => by
          have hterm : ∀ j : Fin k, (adjTransitions (sliceBlock j x) : ℝ) ≤
              ρ * (N : ℝ) + if ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ) then (N : ℝ) else 0 := fun j => by
            by_cases h : ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ)
            · rw [if_pos h]
              have hle : adjTransitions (sliceBlock j x) ≤ N := by
                unfold adjTransitions; exact (Finset.card_le_univ _).trans (by simp)
              have hleR : (adjTransitions (sliceBlock j x) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hle
              linarith [mul_pos hρ0 hN_pos]
            · rw [if_neg h, add_zero]; linarith
          calc ∑ j : Fin k, (adjTransitions (sliceBlock j x) : ℝ)
              ≤ ∑ j : Fin k, (ρ * (N : ℝ) + if ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ) then (N : ℝ) else 0) :=
                Finset.sum_le_sum fun j _ => hterm j
            _ = (k : ℝ) * (ρ * (N : ℝ)) + (N : ℝ) * ((Finset.univ.filter (fun j : Fin k => ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ))).card : ℝ) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
            _ = ρ * (n : ℝ) + _ := by rw [hn_cast]; ring
        -- Combine hET_ge, hdrop, and hmarkov averaged over P!
        have havg1 : ∑ x : Word n, P.pmf x * (adjTransitions x : ℝ) ≤
            ρ * (n : ℝ) + (N : ℝ) * (∑ x : Word n, P.pmf x *
              ((Finset.univ.filter (fun j : Fin k => ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ))).card : ℝ)) + ((k : ℝ) - 1) := by
          have h1 : ∀ x : Word n, P.pmf x * (adjTransitions x : ℝ) ≤
              P.pmf x * (ρ * (n : ℝ) + (N : ℝ) * ((Finset.univ.filter (fun j : Fin k => ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ))).card : ℝ) + ((k : ℝ) - 1)) := fun x =>
            mul_le_mul_of_nonneg_left ((hdrop x).trans (by linarith [hmarkov x])) (P.nonneg x)
          have h2 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h1 x
          have h3 : ∑ x : Word n, P.pmf x * (ρ * (n : ℝ) + (N : ℝ) * ((Finset.univ.filter (fun j : Fin k => ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ))).card : ℝ) + ((k : ℝ) - 1)) =
              ρ * (n : ℝ) + (N : ℝ) * (∑ x : Word n, P.pmf x * ((Finset.univ.filter (fun j : Fin k => ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ))).card : ℝ)) + ((k : ℝ) - 1) := by
            have hdist : ∀ x : Word n,
                P.pmf x * (ρ * (n : ℝ) + (N : ℝ) * ((Finset.univ.filter (fun j : Fin k => ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ))).card : ℝ) + ((k : ℝ) - 1)) =
                (ρ * (n : ℝ) + ((k : ℝ) - 1)) * P.pmf x +
                (N : ℝ) * (P.pmf x * ((Finset.univ.filter (fun j : Fin k => ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ))).card : ℝ)) := fun x => by ring
            simp_rw [hdist, Finset.sum_add_distrib, ← Finset.mul_sum, P.sum_one, mul_one]; ring
          linarith
        -- Since 1 / ρ ≤ N, 1 ≤ ρ N, so 4 ρ (n - 1) - (k - 1) ≥ 3 ρ n!
        have h1_le_rhoN : 1 ≤ ρ * (N : ℝ) := by
          rw [div_le_iff₀ hρ0] at hm6_rho; dsimp [N]; push_cast; linarith
        have hnm1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        rw [hnm1_cast] at hET_ge
        have h3rho : 3 * ρ * (n : ℝ) ≤ 4 * ρ * ((n : ℝ) - 1) - ((k : ℝ) - 1) := by
          rw [hn_cast]; nlinarith
        have h2rhoN : 2 * ρ * (k : ℝ) * (N : ℝ) ≤
            (N : ℝ) * (∑ x : Word n, P.pmf x *
              ((Finset.univ.filter (fun j : Fin k => ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ))).card : ℝ)) := by
          rw [hn_cast] at hET_ge h3rho havg1; linarith
        nlinarith
      -- Step 3d: Apply cascade_IYZ_sub_IBZ + cascade_block_superadditivity + Theorem 1!
      have hIYZ := cascade_IYZ_sub_IBZ hp0 hpq hq1 P
      have hIBZ_lb : (k : ℝ) * (2 * ρ * c₁ * r * (m : ℝ) - log2 ((N : ℝ) + 1)) ≤
          ∑ x : Word n, P.pmf x * mutualInfo (cascadeBZ hu0 hu1 hq0 hq1 x) := by
        have hpt : ∀ x : Word n,
            ((Finset.univ.filter (fun j : Fin k => ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ))).card : ℝ) * (c₁ * r * (m : ℝ)) -
              (k : ℝ) * log2 ((N : ℝ) + 1) ≤ mutualInfo (cascadeBZ hu0 hu1 hq0 hq1 x) := fun x => by
          have hblk := cascade_block_superadditivity k N hu0 hu1 hq0 hq1 x
          have hsum_ge : ((Finset.univ.filter (fun j : Fin k => ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ))).card : ℝ) * (c₁ * r * (m : ℝ)) ≤
              ∑ j : Fin k, mutualInfo (cascadeBZ hu0 hu1 hq0 hq1 (sliceBlock j x)) := by
            have h1 : ∀ j : Fin k,
                (if ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ) then c₁ * r * (m : ℝ) else 0) ≤
                mutualInfo (cascadeBZ hu0 hu1 hq0 hq1 (sliceBlock j x)) := fun j => by
              by_cases hj : ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ)
              · rw [if_pos hj]
                exact hmask_thm m hm_m0 hmeven hp_lo hp_hi hpq hq1 (sliceBlock j x) (by dsimp [N] at hj; push_cast at hj; exact hj)
              · rw [if_neg hj]; exact mutualInfo_nonneg _
            calc ((Finset.univ.filter (fun j : Fin k => ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ))).card : ℝ) * (c₁ * r * (m : ℝ))
                = ∑ j : Fin k, if ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ) then c₁ * r * (m : ℝ) else 0 := by
                    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              _ ≤ _ := Finset.sum_le_sum fun j _ => h1 j
          linarith
        have havg := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hpt x) (P.nonneg x)
        have hlhs_eq : ∑ x : Word n, P.pmf x *
              (((Finset.univ.filter (fun j : Fin k => ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ))).card : ℝ) * (c₁ * r * (m : ℝ)) -
                (k : ℝ) * log2 ((N : ℝ) + 1)) =
            (∑ x : Word n, P.pmf x *
              ((Finset.univ.filter (fun j : Fin k => ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ))).card : ℝ)) * (c₁ * r * (m : ℝ)) -
              (k : ℝ) * log2 ((N : ℝ) + 1) := by
          have h1 : ∀ x : Word n, P.pmf x *
              (((Finset.univ.filter (fun j : Fin k => ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ))).card : ℝ) * (c₁ * r * (m : ℝ)) -
                (k : ℝ) * log2 ((N : ℝ) + 1)) =
              (P.pmf x * ((Finset.univ.filter (fun j : Fin k => ρ * (N : ℝ) ≤ (adjTransitions (sliceBlock j x) : ℝ))).card : ℝ)) * (c₁ * r * (m : ℝ)) -
              ((k : ℝ) * log2 ((N : ℝ) + 1)) * P.pmf x := fun x => by ring
          simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, P.sum_one, mul_one]
        rw [hlhs_eq] at havg
        have hr_pos : 0 < r := by dsimp [r, u]; rw [sub_pos, div_lt_one (lt_trans hp0 hpq)]; exact hpq
        have hcm_nn : 0 ≤ c₁ * r * (m : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hgood_avg hcm_nn]
      -- Combine n * F p ≤ J n p = deletionChannelMI (1-p) n P and divide by n = k * N!
      have hFn : (n : ℝ) * F p ≤ deletionChannelMI (1 - p) n P := by
        rw [hP_att]
        have := (le_div_iff₀ hn_pos).mp (F_le_J_div p (by omega : 0 < n))
        linarith
      have hcomb : (k : ℝ) * (2 * ρ * c₁ * r * (m : ℝ) - log2 ((N : ℝ) + 1)) - 2 * log2 ((n : ℝ) + 1) ≤
          (n : ℝ) * (u * F q - F p) := by linarith
      rw [hn_cast] at hcomb
      have hdiv := div_le_div_of_nonneg_right hcomb (mul_pos hk_pos hN_pos).le
      have hleft_eq : ((k : ℝ) * (2 * ρ * c₁ * r * (m : ℝ) - log2 ((N : ℝ) + 1)) - 2 * log2 ((k : ℝ) * (N : ℝ) + 1)) /
            ((k : ℝ) * (N : ℝ)) =
          (2 * ρ * c₁ * r * (m : ℝ) - log2 ((N : ℝ) + 1)) / (N : ℝ) -
            2 * log2 ((k : ℝ) * (N : ℝ) + 1) / ((k : ℝ) * (N : ℝ)) := by
        field_simp [hk_pos.ne', hN_pos.ne']
      have hright_eq : (k : ℝ) * (N : ℝ) * (u * F q - F p) / ((k : ℝ) * (N : ℝ)) = u * F q - F p := by
        field_simp [hk_pos.ne', hN_pos.ne']
      rw [hleft_eq, hright_eq] at hdiv
      exact hdiv
    -- Let k → ∞: log₂(k N + 1) / (k N) → 0!
    have hlog_tendsto : Tendsto (fun k : ℕ => 2 * log2 ((k : ℝ) * (N : ℝ) + 1) / ((k : ℝ) * (N : ℝ))) atTop (𝓝 0) := by
      -- log(x) ≤ √x for x > 0 (since log(√x) ≤ √x - 1 ⇒ log x = 2 log √x ≤ 2 √x)
      have hbound : ∀ᶠ k : ℕ in atTop,
          |2 * log2 ((k : ℝ) * (N : ℝ) + 1) / ((k : ℝ) * (N : ℝ))| ≤
            (4 / Real.log 2) * (Real.sqrt ((k : ℝ) * (N : ℝ) + 1) / ((k : ℝ) * (N : ℝ))) := by
        refine eventually_atTop.mpr ⟨1, fun k hk => ?_⟩
        have hkN_pos : 0 < (k : ℝ) * (N : ℝ) := mul_pos (Nat.cast_pos.mpr hk) hN_pos
        have hx_pos : 0 < (k : ℝ) * (N : ℝ) + 1 := by linarith
        have hlog_nn : 0 ≤ log2 ((k : ℝ) * (N : ℝ) + 1) :=
          div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos one_lt_two).le
        rw [abs_of_nonneg (by positivity)]
        have hlog_sq : Real.log ((k : ℝ) * (N : ℝ) + 1) ≤ 2 * Real.sqrt ((k : ℝ) * (N : ℝ) + 1) := by
          have hs_pos : 0 < Real.sqrt ((k : ℝ) * (N : ℝ) + 1) := Real.sqrt_pos.mpr hx_pos
          have h1 := Real.log_le_sub_one_of_pos hs_pos
          have h2 : Real.log ((k : ℝ) * (N : ℝ) + 1) = 2 * Real.log (Real.sqrt ((k : ℝ) * (N : ℝ) + 1)) := by
            rw [Real.log_sqrt hx_pos.le]; ring
          linarith
        unfold log2
        rw [show 2 * (Real.log ((k : ℝ) * (N : ℝ) + 1) / Real.log 2) / ((k : ℝ) * (N : ℝ)) =
            (2 / Real.log 2) * (Real.log ((k : ℝ) * (N : ℝ) + 1) / ((k : ℝ) * (N : ℝ))) by ring]
        have hdiv : Real.log ((k : ℝ) * (N : ℝ) + 1) / ((k : ℝ) * (N : ℝ)) ≤
            2 * Real.sqrt ((k : ℝ) * (N : ℝ) + 1) / ((k : ℝ) * (N : ℝ)) :=
          div_le_div_of_nonneg_right hlog_sq hkN_pos.le
        have : (2 / Real.log 2) * (2 * Real.sqrt ((k : ℝ) * (N : ℝ) + 1) / ((k : ℝ) * (N : ℝ))) =
            (4 / Real.log 2) * (Real.sqrt ((k : ℝ) * (N : ℝ) + 1) / ((k : ℝ) * (N : ℝ))) := by ring
        nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) (Real.log_pos one_lt_two)]
      have hsqrt_tendsto : Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) * (N : ℝ) + 1) / ((k : ℝ) * (N : ℝ))) atTop (𝓝 0) := by
        have hupper : ∀ᶠ k : ℕ in atTop,
            0 ≤ Real.sqrt ((k : ℝ) * (N : ℝ) + 1) / ((k : ℝ) * (N : ℝ)) ∧
            Real.sqrt ((k : ℝ) * (N : ℝ) + 1) / ((k : ℝ) * (N : ℝ)) ≤ Real.sqrt 2 / Real.sqrt (k : ℝ) := by
          refine eventually_atTop.mpr ⟨1, fun k hk => ?_⟩
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
          have hkN_ge1 : (1 : ℝ) ≤ (k : ℝ) * (N : ℝ) := by
            have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
            have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
            nlinarith
          refine ⟨by positivity, ?_⟩
          have h1 : Real.sqrt ((k : ℝ) * (N : ℝ) + 1) ≤ Real.sqrt (2 * ((k : ℝ) * (N : ℝ))) :=
            Real.sqrt_le_sqrt (by linarith)
          rw [Real.sqrt_mul (by norm_num)] at h1
          have h2 : Real.sqrt ((k : ℝ) * (N : ℝ)) / ((k : ℝ) * (N : ℝ)) = 1 / Real.sqrt ((k : ℝ) * (N : ℝ)) := by
            have hs : Real.sqrt ((k : ℝ) * (N : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
            field_simp [hs]; exact Real.sq_sqrt (by linarith : 0 ≤ (k : ℝ) * (N : ℝ))
          have h3 : 1 / Real.sqrt ((k : ℝ) * (N : ℝ)) ≤ 1 / Real.sqrt (k : ℝ) := by
            apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hk_pos)
            apply Real.sqrt_le_sqrt
            have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
            nlinarith
          calc Real.sqrt ((k : ℝ) * (N : ℝ) + 1) / ((k : ℝ) * (N : ℝ))
              ≤ (Real.sqrt 2 * Real.sqrt ((k : ℝ) * (N : ℝ))) / ((k : ℝ) * (N : ℝ)) :=
                div_le_div_of_nonneg_right h1 (by linarith)
            _ = Real.sqrt 2 * (Real.sqrt ((k : ℝ) * (N : ℝ)) / ((k : ℝ) * (N : ℝ))) := by ring
            _ = Real.sqrt 2 * (1 / Real.sqrt ((k : ℝ) * (N : ℝ))) := by rw [h2]
            _ ≤ Real.sqrt 2 * (1 / Real.sqrt (k : ℝ)) := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
            _ = Real.sqrt 2 / Real.sqrt (k : ℝ) := by ring
        have hlim_hi : Tendsto (fun k : ℕ => Real.sqrt 2 / Real.sqrt (k : ℝ)) atTop (𝓝 0) := by
          have hsq : Tendsto (fun k : ℕ => Real.sqrt (k : ℝ)) atTop atTop :=
            Filter.tendsto_atTop_atTop.mpr fun B =>
              ⟨Nat.ceil (max 0 B ^ 2), fun k hk => by
                have h1 : max 0 B ^ 2 ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
                calc B ≤ max 0 B := le_max_right _ _
                  _ = Real.sqrt (max 0 B ^ 2) := (Real.sqrt_sq (le_max_left _ _)).symm
                  _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt h1⟩
          exact tendsto_const_nhds.div_atTop hsq
        exact squeeze_zero' (hupper.mono fun _ h => h.1) (hupper.mono fun _ h => h.2) hlim_hi
      have hlim_bd : Tendsto (fun k : ℕ => (4 / Real.log 2) * (Real.sqrt ((k : ℝ) * (N : ℝ) + 1) / ((k : ℝ) * (N : ℝ))))
          atTop (𝓝 0) := by simpa using hsqrt_tendsto.const_mul (4 / Real.log 2)
      exact squeeze_zero_norm' hbound hlim_bd
    have hlhs_tendsto : Tendsto (fun k : ℕ =>
        (2 * ρ * c₁ * r * (m : ℝ) - log2 ((N : ℝ) + 1)) / (N : ℝ) -
          2 * log2 ((k : ℝ) * (N : ℝ) + 1) / ((k : ℝ) * (N : ℝ)))
        atTop (𝓝 ((2 * ρ * c₁ * r * (m : ℝ) - log2 ((N : ℝ) + 1)) / (N : ℝ))) := by
      simpa using tendsto_const_nhds.sub hlog_tendsto
    have hev : ∀ᶠ k : ℕ in atTop,
        (2 * ρ * c₁ * r * (m : ℝ) - log2 ((N : ℝ) + 1)) / (N : ℝ) -
          2 * log2 ((k : ℝ) * (N : ℝ) + 1) / ((k : ℝ) * (N : ℝ)) ≤ u * F q - F p := by
      refine eventually_atTop.mpr ⟨max 1 (Nat.ceil (18 / (a * (N : ℝ)))), fun k hk => ?_⟩
      have h := hk_ineq k (le_trans (le_max_left _ _) hk)
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hk)))
      simpa only [Nat.cast_mul] using h
    have hN_cast : (N : ℝ) = (m : ℝ) ^ 6 := by dsimp [N]; push_cast; rfl
    simpa [hN_cast] using le_of_tendsto hlhs_tendsto hev
  -- Step 4: Choose K' large enough and pick even m ∈ ((K'/r) log₂(e/r), (2 K'/r) log₂(e/r)]!
  -- Using log₂(x) ≤ x / (e ln 2) ≤ x (or log₂(4 K' / r * log₂(e/r)) ≤ ...):
  -- Even simpler: for any y ≥ 1, log₂(y) ≤ 2 √y, and for K' large enough, 6 log₂(2 m) ≤ ρ c₁ K' log₂(e/r)!
  have hlog2e_gt1 : 1 < log2 (Real.exp 1) := by
    unfold log2; rw [Real.log_exp, one_lt_div (Real.log_pos one_lt_two)]
    exact Real.log_two_lt_d9.trans (by norm_num)
  -- Explicit K': K' ≥ max(m₀, ⌈1/ρ⌉ + 1, (48 / (ρ c₁))² + 1, 16)
  let K' : ℝ := max (max (m₀ : ℝ) (1 / ρ + 1)) (max ((48 / (ρ * c₁)) ^ 2 + 1) 16)
  have hK'_pos : 0 < K' := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hK'_ge16 : 16 ≤ K' := le_trans (le_max_right _ _) (le_max_right _ _)
  have hK'_m0 : (m₀ : ℝ) ≤ K' := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK'_rho : 1 / ρ ≤ K' := by
    have : 1 / ρ + 1 ≤ K' := le_trans (le_max_right _ _) (le_max_left _ _); linarith
  have hK'_rc : (48 / (ρ * c₁)) ^ 2 ≤ K' := by
    have : (48 / (ρ * c₁)) ^ 2 + 1 ≤ K' := le_trans (le_max_left _ _) (le_max_right _ _); linarith
  refine ⟨ρ * c₁ / (2 * K') ^ 5, by positivity, ?_⟩
  intro p q hp_lo hp_hi hpq hq1 u r
  have hp0 : 0 < p := lt_of_lt_of_le ha0 hp_lo
  have hq_pos : 0 < q := lt_trans hp0 hpq
  have hr0 : 0 < r := by dsimp [r, u]; rw [sub_pos, div_lt_one hq_pos]; exact hpq
  have hr1 : r < 1 := by dsimp [r, u]; linarith [div_pos hp0 hq_pos]
  have hlog_ge1 : 1 < log2 (Real.exp 1 / r) := by
    have h1 : Real.exp 1 < Real.exp 1 / r := lt_div_iff₀ hr0 |>.mpr (by nlinarith [Real.exp_pos 1])
    have h2 : log2 (Real.exp 1) < log2 (Real.exp 1 / r) := by
      unfold log2; exact div_lt_div_of_pos_right (Real.log_lt_log (Real.exp_pos 1) h1) (Real.log_pos one_lt_two)
    linarith
  set T : ℝ := (K' / r) * log2 (Real.exp 1 / r)
  have hT_ge : K' ≤ T := by
    have h1 : 1 ≤ (1 / r) * log2 (Real.exp 1 / r) := by
      have : 1 ≤ 1 / r := (one_le_div hr0).mpr hr1.le
      nlinarith
    have hTeq : T = K' * ((1 / r) * log2 (Real.exp 1 / r)) := by dsimp [T]; ring
    rw [hTeq]; nlinarith
  -- Let m = 2 * (⌊T / 2⌋ + 1), which is even and satisfies T < m ≤ T + 2 ≤ 2 T!
  let m : ℕ := 2 * (Nat.floor (T / 2) + 1)
  have hm_even : Even m := ⟨Nat.floor (T / 2) + 1, by dsimp [m]; ring⟩
  have hm_gt_T : T < (m : ℝ) := by
    dsimp [m]; push_cast
    have := Nat.lt_floor_add_one (T / 2); linarith
  have hm_le_2T : (m : ℝ) ≤ 2 * T := by
    dsimp [m]; push_cast
    have := Nat.floor_le (by linarith : 0 ≤ T / 2); linarith
  have hm_ge_m0 : m₀ ≤ m := by
    have : (m₀ : ℝ) < (m : ℝ) := lt_of_le_of_lt (hK'_m0.trans hT_ge) hm_gt_T
    exact (Nat.cast_lt.mp this).le
  have hm6_rho : 1 / ρ ≤ (m ^ 6 : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := by linarith
    calc 1 / ρ ≤ K' := hK'_rho
      _ ≤ T := hT_ge
      _ ≤ (m : ℝ) := hm_gt_T.le
      _ ≤ (m : ℝ) ^ 6 := by
          have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
          have h4 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := by nlinarith
          have h5 : (1 : ℝ) ≤ (m : ℝ) ^ 5 := by nlinarith
          nlinarith
      _ = (m ^ 6 : ℝ) := by push_cast; rfl
  -- Show log₂(m⁶ + 1) ≤ ρ c₁ r m!
  have hlog_le_rcm : log2 ((m ^ 6 : ℝ) + 1) ≤ ρ * c₁ * r * (m : ℝ) := by
    have hm_pos : (0 : ℝ) < m := by linarith
    have h1 : (m ^ 6 : ℝ) + 1 ≤ (2 * (m : ℝ)) ^ 6 := by
      have hm1 : (1 : ℝ) ≤ m := by linarith
      have hm6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ hm1
      push_cast; nlinarith
    have hlog1 : log2 ((m ^ 6 : ℝ) + 1) ≤ 6 * log2 (2 * (m : ℝ)) := by
      unfold log2
      have := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at this
      have hdiv := div_le_div_of_nonneg_right this (Real.log_pos one_lt_two).le
      have hmul : (↑(6 : ℕ) * Real.log (2 * (m : ℝ))) / Real.log 2 = 6 * (Real.log (2 * (m : ℝ)) / Real.log 2) := by
        push_cast; ring
      linarith
    -- Since 2 m ≤ 4 T = (4 K' / r) * log₂(e / r), bound log₂(2 m) ≤ log₂(4 K') + log₂(1/r) + log₂(log₂(e/r))
    -- Using log₂(x) ≤ 2 √x for x > 0 (since log √x ≤ √x ⇒ log x = 2 log √x ≤ 2 √x ⇒ log₂ x ≤ 2 √x / ln 2 ≤ 3 √x)!
    have hlog2_le_3sqrt : ∀ x : ℝ, 0 < x → log2 x ≤ 3 * Real.sqrt x := fun x hx => by
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have h1 := Real.log_le_sub_one_of_pos hs
      have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by rw [Real.log_sqrt hx.le]; ring
      unfold log2
      rw [div_le_iff₀ (Real.log_pos one_lt_two)]
      have hln2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have hlog_2m : log2 (2 * (m : ℝ)) ≤ log2 (4 * K') + 2 * log2 (Real.exp 1 / r) := by
      have h2m_le : 2 * (m : ℝ) ≤ (4 * K') * (Real.exp 1 / r) * (Real.exp 1 / r) := by
        have hlog_le_self : log2 (Real.exp 1 / r) ≤ Real.exp 1 / r := by
          have h1 := hlog2_le_3sqrt (Real.exp 1 / r) (div_pos (Real.exp_pos 1) hr0)
          -- Actually even simpler: log(x) ≤ x - 1 ⇒ log₂(x) ≤ x / ln 2? No, 1/ln 2 ≈ 1.44 > 1,
          -- wait: for x ≥ e, log₂(x) ≤ x because 3 √x ≤ x for x ≥ 9, and for x ∈ [e, 9]:
          -- Use log(x) ≤ x / e (since log(x/e) ≤ x/e - 1 ⇒ log x ≤ x / e), so log₂(x) ≤ x / (e ln 2) ≤ x!
          have hxe := Real.log_le_sub_one_of_pos (div_pos (div_pos (Real.exp_pos 1) hr0) (Real.exp_pos 1))
          rw [Real.log_div (div_pos (Real.exp_pos 1) hr0).ne' (Real.exp_pos 1).ne', Real.log_exp] at hxe
          unfold log2
          rw [div_le_iff₀ (Real.log_pos one_lt_two)]
          have heln2 : (1 : ℝ) ≤ Real.exp 1 * Real.log 2 := by
            have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have hl : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
            nlinarith
          calc Real.log (Real.exp 1 / r) ≤ (Real.exp 1 / r) / Real.exp 1 := by linarith
            _ ≤ (Real.exp 1 / r) * Real.log 2 := by
                rw [div_le_iff₀ (Real.exp_pos 1)]
                nlinarith [div_pos (Real.exp_pos 1) hr0]
        have h1 : 1 / r ≤ Real.exp 1 / r := by
          apply div_le_div_of_nonneg_right _ hr0.le; linarith [Real.add_one_le_exp (1 : ℝ)]
        calc 2 * (m : ℝ) ≤ 4 * T := by linarith
          _ = (4 * K') * (1 / r) * log2 (Real.exp 1 / r) := by dsimp [T]; ring
          _ ≤ (4 * K') * (Real.exp 1 / r) * (Real.exp 1 / r) := by
              have hA : (4 * K') * (1 / r) ≤ (4 * K') * (Real.exp 1 / r) := mul_le_mul_of_nonneg_left h1 (by positivity)
              exact mul_le_mul hA hlog_le_self (by linarith) (by positivity)
      unfold log2
      have hlog_le := Real.log_le_log (by positivity) h2m_le
      rw [Real.log_mul (by positivity) (div_pos (Real.exp_pos 1) hr0).ne',
          Real.log_mul (by positivity) (div_pos (Real.exp_pos 1) hr0).ne'] at hlog_le
      have hdiv := div_le_div_of_nonneg_right hlog_le (Real.log_pos one_lt_two).le
      have hsplit : (Real.log (4 * K') + Real.log (Real.exp 1 / r) + Real.log (Real.exp 1 / r)) / Real.log 2 =
          Real.log (4 * K') / Real.log 2 + 2 * (Real.log (Real.exp 1 / r) / Real.log 2) := by ring
      linarith
    have hlog_4K : log2 (4 * K') ≤ 6 * Real.sqrt K' := by
      have h := hlog2_le_3sqrt (4 * K') (by positivity)
      have hsq4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Real.sqrt_mul (by norm_num), hsq4] at h
      linarith
    -- Now 6 * log2 (2 m) ≤ 36 √K' + 12 log2(e/r) ≤ (36 √K' + 12) log2(e/r) ≤ 24 √K' * ... wait:
    -- 36 √K' + 12 ≤ 48 √K' (since √K' ≥ 4 ⇒ 12 ≤ 3 √K'), wait: our K' has √K' ≥ 24 / (ρ c₁),
    -- so we want 6 * (6 √K' + 2) ≤ ρ c₁ K', i.e. 36 √K' + 12 ≤ ρ c₁ K'!
    -- Since √K' ≥ 4, 12 ≤ 3 √K', so 36 √K' + 12 ≤ 39 √K' — wait: 24 < 39! Let's check:
    -- We have √K' ≥ 24 / (ρ c₁) only gives 24 √K' ≤ ρ c₁ K'; let's tighten the coefficient in K' to 48 / (ρ c₁)!
    -- Actually, we can just check: 36 + 12/4 = 39 ≤ 48! Let's use 48 in K' above!
    have hrc_sq : 48 * Real.sqrt K' ≤ ρ * c₁ * K' := by
      have h1 : 48 / (ρ * c₁) ≤ Real.sqrt K' := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 48 / (ρ * c₁))]
        exact Real.sqrt_le_sqrt hK'_rc
      have h2 : 48 ≤ ρ * c₁ * Real.sqrt K' := by
        rwa [div_le_iff₀ (mul_pos hρ0 hc1_pos), mul_comm] at h1
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg K')
      rw [mul_assoc, Real.mul_self_sqrt hK'_pos.le] at h3
      exact h3
    have hsqrt_ge4 : 4 ≤ Real.sqrt K' := by
      rw [show (4 : ℝ) = Real.sqrt 16 from by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hK'_ge16
    have h6_le : 6 * log2 (2 * (m : ℝ)) ≤ ρ * c₁ * K' * log2 (Real.exp 1 / r) := by
      nlinarith
    have hrcm_ge : ρ * c₁ * K' * log2 (Real.exp 1 / r) ≤ ρ * c₁ * r * (m : ℝ) := by
      have h1 : ρ * c₁ * K' * log2 (Real.exp 1 / r) = ρ * c₁ * r * T := by
        dsimp [T]; field_simp [hr0.ne']
      rw [h1]; exact mul_le_mul_of_nonneg_left hm_gt_T.le (by positivity)
    linarith
  -- Substitute into hm_bound!
  have hmb := hm_bound m hm_ge_m0 hm_even hm6_rho hp_lo hp_hi hpq hq1
  have hm_pos : (0 : ℝ) < m := by linarith
  have hstep : ρ * c₁ * r / (m : ℝ) ^ 5 ≤ u * F q - F p := by
    have h1 : (2 * ρ * c₁ * r * (m : ℝ) - log2 ((m ^ 6 : ℝ) + 1)) / (m ^ 6 : ℝ) ≥
        (ρ * c₁ * r * (m : ℝ)) / (m ^ 6 : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : (ρ * c₁ * r * (m : ℝ)) / (m ^ 6 : ℝ) = ρ * c₁ * r / (m : ℝ) ^ 5 := by
      push_cast; field_simp [hm_pos.ne']
    linarith
  have hm5_le : (m : ℝ) ^ 5 ≤ (2 * K') ^ 5 * ((log2 (Real.exp 1 / r)) ^ 5 / r ^ 5) := by
    have h1 : (m : ℝ) ^ 5 ≤ (2 * T) ^ 5 := pow_le_pow_left₀ hm_pos.le hm_le_2T 5
    have h2 : (2 * T) ^ 5 = (2 * K') ^ 5 * ((log2 (Real.exp 1 / r)) ^ 5 / r ^ 5) := by
      dsimp [T]; field_simp [hr0.ne']
    linarith
  have hfinal : ρ * c₁ / (2 * K') ^ 5 * (r ^ 6 / (log2 (Real.exp 1 / r)) ^ 5) ≤ ρ * c₁ * r / (m : ℝ) ^ 5 := by
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ ρ * c₁ * r) (pow_pos hm_pos 5) hm5_le
    have hsimp : ρ * c₁ * r / ((2 * K') ^ 5 * ((log2 (Real.exp 1 / r)) ^ 5 / r ^ 5)) =
        ρ * c₁ / (2 * K') ^ 5 * (r ^ 6 / (log2 (Real.exp 1 / r)) ^ 5) := by
      field_simp [hr0.ne', (show (2 * K') ^ 5 ≠ 0 by positivity), (show (log2 (Real.exp 1 / r)) ^ 5 ≠ 0 by positivity)]
    linarith
  exact hfinal.trans hstep

/-! ### Corollary 1 (`cor:strict-G`): Strict Monotonicity of `G(p) = F(p) / p` -/

/-- **Corollary 1 (`cor:strict-G`):**
The normalized capacity `G(p) = F(p) / p` is strictly increasing on `(0, 1]`. -/
theorem cor_strict_G (hDoob : DoobMaximalBernoulli) (hMD : MitzenmacherDrinea2006)
    {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q ≤ 1) :
    F p / p < F q / q := by
  have ha0 : 0 < p / 2 := by linarith
  have hab : p / 2 < (1 + p) / 2 := by linarith
  have hb1 : (1 + p) / 2 < 1 := by linarith
  obtain ⟨c_ab, hc_pos, hcas⟩ := thm_strict_cascade hDoob hMD ha0 hab hb1
  have h := hcas (p := p) (q := q) (by linarith) (by linarith) hpq hq1
  dsimp only at h
  have hq0 : 0 < q := lt_trans hp0 hpq
  have hr0 : 0 < 1 - p / q := by rw [sub_pos, div_lt_one hq0]; exact hpq
  have hlog_pos : 0 < log2 (Real.exp 1 / (1 - p / q)) := by
    have h1 : 1 < Real.exp 1 / (1 - p / q) := by
      rw [one_lt_div hr0]
      have : 1 - p / q < 1 := by linarith [div_pos hp0 hq0]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    unfold log2; exact div_pos (Real.log_pos h1) (Real.log_pos one_lt_two)
  have hpos : 0 < c_ab * ((1 - p / q) ^ 6 / (log2 (Real.exp 1 / (1 - p / q))) ^ 5) := by positivity
  have hstrict : 0 < (p / q) * F q - F p := lt_of_lt_of_le hpos h
  have hdiv : 0 < ((p / q) * F q - F p) / p := div_pos hstrict hp0
  have heq : ((p / q) * F q - F p) / p = F q / q - F p / p := by
    field_simp [hp0.ne', hq0.ne']
  linarith

/-! ### Corollary 2 (`cor:strict-jensen`): Strict Interior-Chord Convexity Near Complete Deletion -/

set_option maxHeartbeats 400000 in
/-- **Corollary 2 (`cor:strict-jensen`):**
For every `0 < A < D < 1`, there exists `ε = ε(A, D) > 0` such that
`F((1 - t) s + t q) < t F(q) < (1 - t) F(s) + t F(q)`
whenever `A ≤ q ≤ D`, `0 < t < 1`, and `0 < s ≤ ε * t * (1 - t)^6 / log₂^5(e / (1 - t))`. -/
theorem cor_strict_jensen (hDoob : DoobMaximalBernoulli) (hMD : MitzenmacherDrinea2006)
    {A D : ℝ} (hA0 : 0 < A) (hAD : A < D) (hD1 : D < 1) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {q t s : ℝ}, A ≤ q → q ≤ D → 0 < t → t < 1 →
        0 < s → s ≤ ε * t * (1 - t) ^ 6 / (log2 (Real.exp 1 / (1 - t))) ^ 5 →
        F ((1 - t) * s + t * q) < t * F q ∧ t * F q < (1 - t) * F s + t * F q := by
  obtain ⟨c_AD, hc_pos, hcas⟩ := thm_strict_cascade hDoob hMD (by linarith : 0 < A / 2) (by linarith : A / 2 < D) hD1
  let γ : ℝ := (2 : ℝ) ^ (-11 : ℤ) * c_AD / D
  have hγ_pos : 0 < γ := by
    dsimp [γ]; exact div_pos (mul_pos (zpow_pos two_pos (-11)) hc_pos) (lt_trans hA0 hAD)
  let ε : ℝ := min (A / 4) (γ * A / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  refine ⟨ε, hε_pos, ?_⟩
  intro q t s hAq hqD ht0 ht1 hs0 hs_le
  have h1mt0 : 0 < 1 - t := by linarith
  have hlog2e_gt1 : 1 < log2 (Real.exp 1) := by
    unfold log2; rw [Real.log_exp, one_lt_div (Real.log_pos one_lt_two)]
    exact Real.log_two_lt_d9.trans (by norm_num)
  have hlog_y : 1 < log2 (Real.exp 1 / (1 - t)) := by
    have h1 : Real.exp 1 < Real.exp 1 / (1 - t) := (lt_div_iff₀ h1mt0).mpr (by nlinarith [Real.exp_pos 1])
    unfold log2 at hlog2e_gt1 ⊢
    exact lt_trans hlog2e_gt1 (div_lt_div_of_pos_right (Real.log_lt_log (Real.exp_pos 1) h1) (Real.log_pos one_lt_two))
  let f : ℝ → ℝ := fun y => y ^ 6 / (log2 (Real.exp 1 / y)) ^ 5
  have hf_half : (2 : ℝ) ^ (-11 : ℤ) * f (1 - t) ≤ f ((1 - t) / 2) := by
    dsimp only [f]
    have hlog_half : log2 (Real.exp 1 / ((1 - t) / 2)) = 1 + log2 (Real.exp 1 / (1 - t)) := by
      have harg : Real.exp 1 / ((1 - t) / 2) = 2 * (Real.exp 1 / (1 - t)) := by field_simp [h1mt0.ne']
      rw [harg]; unfold log2
      rw [Real.log_mul two_ne_zero (div_pos (Real.exp_pos 1) h1mt0).ne']
      field_simp [(Real.log_pos one_lt_two).ne']
    rw [hlog_half]
    have hden_le : (1 + log2 (Real.exp 1 / (1 - t))) ^ 5 ≤ (2 * log2 (Real.exp 1 / (1 - t))) ^ 5 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 5
    have hpow2 : (2 : ℝ) ^ (-11 : ℤ) = 1 / ((2 : ℝ) ^ 6 * (2 : ℝ) ^ 5) := by norm_num
    rw [hpow2, div_pow, mul_pow] at *
    have hstep1 : ((1 - t) ^ 6 / (2 : ℝ) ^ 6) / ((2 : ℝ) ^ 5 * (log2 (Real.exp 1 / (1 - t))) ^ 5) ≤
        ((1 - t) ^ 6 / (2 : ℝ) ^ 6) / (1 + log2 (Real.exp 1 / (1 - t))) ^ 5 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    have heq : 1 / ((2 : ℝ) ^ 6 * (2 : ℝ) ^ 5) * ((1 - t) ^ 6 / (log2 (Real.exp 1 / (1 - t))) ^ 5) =
        ((1 - t) ^ 6 / (2 : ℝ) ^ 6) / ((2 : ℝ) ^ 5 * (log2 (Real.exp 1 / (1 - t))) ^ 5) := by ring
    linarith
  -- Apply Theorem 2 to w = ((1 + t) / 2) * q and q
  let w : ℝ := ((1 + t) / 2) * q
  have hw_lo : A / 2 ≤ w := by dsimp [w]; nlinarith
  have hw_lt_q : w < q := by dsimp [w]; nlinarith
  have hw_pos : 0 < w := by linarith
  have hw_le_D : w ≤ D := by linarith
  have hcas_wq := hcas hw_lo hw_le_D hw_lt_q (by linarith : q ≤ 1)
  dsimp only at hcas_wq
  have h1mwq : 1 - w / q = (1 - t) / 2 := by
    dsimp [w]; field_simp [(lt_of_lt_of_le hA0 hAq).ne']; ring
  rw [h1mwq] at hcas_wq
  -- Divide by w ≤ D to get G(q) - G(w) ≥ γ * f(1 - t)!
  have hG_gap : γ * f (1 - t) ≤ F q / q - F w / w := by
    have hdiv : c_AD * f ((1 - t) / 2) / w ≤ F q / q - F w / w := by
      have h1 := div_le_div_of_nonneg_right hcas_wq hw_pos.le
      have h2 : ((w / q) * F q - F w) / w = F q / q - F w / w := by
        field_simp [hw_pos.ne', (lt_of_lt_of_le hA0 hAq).ne']
      dsimp only [f]; linarith
    have hf_half_nn : 0 ≤ f ((1 - t) / 2) := by
      have hlog_pos : 0 < log2 (Real.exp 1 / ((1 - t) / 2)) := by
        have h1 : Real.exp 1 < Real.exp 1 / ((1 - t) / 2) := (lt_div_iff₀ (by linarith)).mpr (by nlinarith [Real.exp_pos 1])
        unfold log2 at hlog2e_gt1 ⊢
        exact lt_trans (by linarith) (lt_trans hlog2e_gt1 (div_lt_div_of_pos_right (Real.log_lt_log (Real.exp_pos 1) h1) (Real.log_pos one_lt_two)))
      dsimp [f]; exact div_nonneg (pow_nonneg (by linarith) 6) (pow_nonneg hlog_pos.le 5)
    have h3 : c_AD * f ((1 - t) / 2) / D ≤ c_AD * f ((1 - t) / 2) / w :=
      div_le_div_of_nonneg_left (mul_nonneg hc_pos.le hf_half_nn) hw_pos hw_le_D
    have h4 : γ * f (1 - t) ≤ c_AD * f ((1 - t) / 2) / D := by
      dsimp only [γ]
      have : (2 : ℝ) ^ (-11 : ℤ) * c_AD / D * f (1 - t) = (c_AD / D) * ((2 : ℝ) ^ (-11 : ℤ) * f (1 - t)) := by ring
      rw [this, ← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_left hf_half (div_nonneg hc_pos.le (lt_trans hA0 hAD).le)
    linarith
  -- Show t * f(1 - t) < 1, so s < A / 2 ≤ q / 2, hence z = (1 - t) s + t q ≤ w!
  have htf_lt1 : t * f (1 - t) < 1 := by
    dsimp only [f]
    have hnum : t * (1 - t) ^ 6 < 1 := by
      have : (1 - t) ^ 6 ≤ 1 := pow_le_one₀ h1mt0.le (by linarith)
      nlinarith
    have hden : 1 < (log2 (Real.exp 1 / (1 - t))) ^ 5 := one_lt_pow₀ hlog_y (by decide)
    rw [mul_div_assoc', div_lt_one (by positivity)]; linarith
  have hs_lt_half : s < A / 2 := by
    have h1 : ε ≤ A / 4 := min_le_left _ _
    have h2 : s ≤ ε * (t * f (1 - t)) := by
      dsimp only [f]; rw [mul_div_assoc', mul_div_assoc', ← mul_assoc]; exact hs_le
    nlinarith
  let z : ℝ := (1 - t) * s + t * q
  have hz_pos : 0 < z := by dsimp [z]; nlinarith
  have hz_le_w : z ≤ w := by dsimp [z, w]; nlinarith
  have hGz_le_Gw : F z / z ≤ F w / w := by
    rcases eq_or_lt_of_le hz_le_w with hzw | hlt
    · rw [hzw]
    · exact (cor_strict_G hDoob hMD hz_pos hlt (by linarith)).le
  -- Also G(q) = F(q) / q ≤ 1 (since F(q) ≤ q from J_n(q) ≤ n q!)
  have hGq_le1 : F q / q ≤ 1 := by
    rw [div_le_one (lt_of_lt_of_le hA0 hAq)]
    have h1 : F q ≤ J 1 q := by
      have := F_le_J_div q one_pos
      simpa using this
    have h2 : J 1 q ≤ 1 * q := J_le_mul_p (by linarith : 0 ≤ q) (by linarith : q ≤ 1)
    linarith
  -- Combine: F(z) = z * G(z) ≤ z * (G(q) - γ f(1 - t)) ≤ s + t F(q) - γ A t f(1 - t) < t F(q)!
  have hFz_lt : F z < t * F q := by
    have hGz_ub : F z / z ≤ F q / q - γ * f (1 - t) := by linarith
    have hFz_eq : F z = z * (F z / z) := by field_simp [hz_pos.ne']
    have h1 : F z ≤ z * (F q / q - γ * f (1 - t)) := by
      rw [hFz_eq]; exact mul_le_mul_of_nonneg_left hGz_ub hz_pos.le
    have h2 : z * (F q / q) ≤ s + t * F q := by
      dsimp [z]
      have hqF : t * q * (F q / q) = t * F q := by field_simp [(lt_of_lt_of_le hA0 hAq).ne']
      have h1ms : (1 - t) * s * (F q / q) ≤ s := by
        have h1' : (1 - t) * s ≤ s := by nlinarith
        nlinarith [F_nonneg q, div_nonneg (F_nonneg q) (lt_of_lt_of_le hA0 hAq).le]
      nlinarith
    have h3 : γ * A * (t * f (1 - t)) ≤ z * (γ * f (1 - t)) := by
      have hz_ge : t * A ≤ z := by dsimp [z]; nlinarith
      have hgf_nn : 0 ≤ γ * f (1 - t) := by dsimp [f]; positivity
      nlinarith
    have hs_lt_gam : s < γ * A * (t * f (1 - t)) := by
      have h1' : ε ≤ γ * A / 2 := min_le_right _ _
      have h2' : s ≤ ε * (t * f (1 - t)) := by
        dsimp only [f]; rw [mul_div_assoc', mul_div_assoc', ← mul_assoc]; exact hs_le
      have htf_pos : 0 < t * f (1 - t) := by dsimp [f]; positivity
      nlinarith
    linarith
  -- Second inequality: t F(q) < (1 - t) F(s) + t F(q) since F(s) ≥ s / 9 > 0!
  have hFs_pos : 0 < F s := by
    have h := hMD.lower_bound s ⟨hs0.le, by linarith⟩
    linarith
  exact ⟨hFz_lt, by nlinarith⟩

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
