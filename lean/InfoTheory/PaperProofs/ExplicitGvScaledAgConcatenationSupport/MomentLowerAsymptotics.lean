import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RaoAndMoments
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.TowerAsymptotics
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.EntropyScale
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateScales
import Lean.Util.CollectAxioms

/-! The actual central moment order and large-tower union lower bound. -/

open Filter Finset
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

universe v

/-- The even moment order rounded down from `α b² N`. -/
noncomputable def momentOrderFloor (n m : ℕ) (α b : ℝ) : ℕ :=
  2 * ⌊α * b ^ 2 * ((n : ℝ) * (m : ℝ)) / 2⌋₊

/-- Rounding the even moment order changes the order per symbol by a
vanishing amount at fixed inner parameters. -/
theorem momentOrderFloor_div_tendsto {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (tower : AbstractAGTower F) (m : ℕ) {α b : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun i => (momentOrderFloor (tower.n i) m α b : ℝ) / (tower.n i : ℝ))
      atTop (𝓝 (α * b ^ 2 * (m : ℝ))) := by
  let u := α * b ^ 2 * (m : ℝ) / 2
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have h := (agTower_floorDimension_tendsto tower hu).const_mul (2 : ℝ)
  have hLimit : 2 * u = α * b ^ 2 * (m : ℝ) := by dsimp only [u]; ring
  rw [hLimit] at h
  refine h.congr fun i => ?_
  have hArg : α * b ^ 2 * ((tower.n i : ℝ) * (m : ℝ)) / 2 = u * (tower.n i : ℝ) := by
    dsimp only [u]
    ring
  simp only [momentOrderFloor, hArg, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]

/-- Central-moment Markov union sum for the one-point outer code and
independent uniform field inputs on the support of every nonzero codeword. -/
noncomputable def centralMomentMarkovSum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g : ℕ} (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (δ : ℝ) (t : ℕ) : ℝ :=
  let Q := (Fintype.card F : ℝ)
  let N := (n : ℝ) * (m : ℝ)
  ∑ f ∈ univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0),
    (((Q ^ hammingWt f)⁻¹ * ∑ a : Fin (hammingWt f) → F,
      ((hammingWt f : ℝ) * (m : ℝ) / 2 -
        (∑ i : Fin (hammingWt f), hammingWt (innerEncode G (iso (a i))) : ℝ)) ^ t) /
      ((hammingWt f : ℝ) * (m : ℝ) / 2 - δ * N) ^ t)

/-- Insert the finite-support Cramér lower bound uniformly over the heavy
support words on a sufficiently large tower level. -/
theorem agTower_momentUnion_eventually_lower {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m : ℕ} (hm : 0 < m) (tower : AbstractAGTower F) (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) {u δ α η : ℝ}
    (hu : 0 ≤ u) (hgap : (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹ < u)
    (hQ3 : 3 ≤ Fintype.card F) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hα0 : 0 < α) (hα1 : α < 1)
    (hη : 0 < η) (hbGap : 2 / (Fintype.card F : ℝ) < 1 - 2 * δ) :
    ∀ᶠ i in atTop,
      let n := tower.n i
      let K := ⌊u * (n : ℝ)⌋₊
      let b := 1 - 2 * δ
      let t := momentOrderFloor n m α b
      let Q := (Fintype.card F : ℝ)
      ∀ (C : AbstractAGCode F n K (tower.g i)) {j : ℕ}, Even j → j ≤ t →
        (Q ^ K / 2) * (Real.sqrt α * (1 - 2 / Q)) ^ t *
          (2 : ℝ) ^ (-((n : ℝ) * (m : ℝ)) * (RGV ((1 - Real.sqrt α * b) / 2) + η)) ≤
          centralMomentMarkovSum iso G C δ j := by
  let Q := (Fintype.card F : ℝ)
  let b := 1 - 2 * δ
  let τ := Real.sqrt α * b
  let H := RGV ((1 - τ) / 2) + η
  let ν := 1 - 2 / Q
  have hQ3R : 3 ≤ Q := by dsimp only [Q]; exact_mod_cast hQ3
  have hQ0 : 0 < Q := by linarith only [hQ3R]
  have hν : 0 < ν := by dsimp only [ν]; rw [sub_pos, div_lt_one hQ0]; linarith only [hQ3R]
  have hb0 : 0 < b := by dsimp only [b]; linarith only [hδ1]
  have hb1 : b < 1 := by dsimp only [b]; linarith only [hδ0]
  have hτ0 : 0 < τ := mul_pos (Real.sqrt_pos.mpr hα0) hb0
  have hτ1 : τ < 1 := by
    have hroot : Real.sqrt α < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hα0.le hα1
    exact (mul_lt_mul_of_pos_right hroot hb0).trans_le (by simpa only [one_mul] using hb1.le)
  have hH : 0 ≤ H := by
    have hδτ0 : 0 < (1 - τ) / 2 := by linarith only [hτ1]
    have hδτ1 : (1 - τ) / 2 < 1 := by linarith only [hτ0]
    have hFenchel := fenchel_binEnt_le (lam := 0) hδτ0 hδτ1
    norm_num [log2] at hFenchel
    have hRGV_nn : 0 ≤ RGV ((1 - τ) / 2) := by unfold RGV; linarith only [hFenchel]
    exact add_nonneg hRGV_nn hη.le
  obtain ⟨w₀, hCramer⟩ := cramer_iid_inner_lower_bound hm G hτ0 hτ1 hη
  have hDivLimit := (agTower_floorDimension_tendsto tower hu).sub tower.g_ratio
  have hDivPos := (tendsto_order.1 hDivLimit).1 0 (sub_pos.mpr hgap)
  filter_upwards [tower.n_tendsto.eventually_gt_atTop 0,
    tower.n_tendsto.eventually_ge_atTop ((w₀ : ℝ) / ν), hDivPos] with i hni hlarge hDiff
  intro n K b' t Q' C j hj hjt
  have hkgR : (tower.g i : ℝ) < K :=
    (div_lt_div_iff_of_pos_right hni).mp (sub_pos.mp hDiff)
  have hkg : tower.g i < K := by exact_mod_cast hkgR
  have hdual : 1 ≤ K - tower.g i := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hTf (f : Fin n → F) (_ : f ∈ C.code)
      (hf : ((n - hammingWt f : ℕ) : ℝ) ≤ 2 * (n : ℝ) / Q) :
      0 < (hammingWt f : ℝ) * (m : ℝ) / 2 - δ * ((n : ℝ) * (m : ℝ)) := by
    rw [Nat.cast_sub (hammingWt_le f)] at hf
    have hg := mul_lt_mul_of_pos_right hbGap hni
    have hThreshold : 2 * (n : ℝ) / Q < b * (n : ℝ) := by
      simpa only [div_mul_eq_mul_div] using hg
    have hfThreshold := hf.trans_lt hThreshold
    have hBalance : b * (n : ℝ) = (n : ℝ) - 2 * δ * (n : ℝ) := by dsimp only [b]; ring
    rw [hBalance] at hfThreshold
    have hWeighted := mul_lt_mul_of_pos_right hfThreshold hmR
    nlinarith only [hWeighted]
  let lower := (2 : ℝ) ^ (-((n : ℝ) * (m : ℝ)) * H)
  have hFinite := theorem2a_moment_union_lb hm iso G C hdual hQ3 hδ0 hδ1 hα0 hα1 hj hTf
    lower (Real.rpow_nonneg (by norm_num) _)
  have hBase0 : 0 ≤ Real.sqrt α * ν := mul_nonneg (Real.sqrt_nonneg _) hν.le
  have hRoot : Real.sqrt α ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hα1.le
  have hν1 : ν ≤ 1 := sub_le_self _ (div_nonneg (by norm_num) hQ0.le)
  have hBase1 : Real.sqrt α * ν ≤ 1 := mul_le_one₀ hRoot hν.le hν1
  have hPow := pow_le_pow_of_le_one hBase0 hBase1 hjt
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hPow (show 0 ≤ Q ^ K / 2 by positivity))
    (Real.rpow_nonneg (by norm_num) _)).trans (hFinite ?_)
  intro w hw hwn
  have hlargeR : (w₀ : ℝ) ≤ (n : ℝ) * ν := (div_le_iff₀ hν).mp hlarge
  have hlow : w₀ ≤ w := by exact_mod_cast hlargeR.trans hw
  have hWle : (w : ℝ) * (m : ℝ) ≤ (n : ℝ) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hwn) hmR.le
  have hPower : -((n : ℝ) * (m : ℝ)) * H ≤ -((w : ℝ) * (m : ℝ)) * H :=
    mul_le_mul_of_nonneg_right (neg_le_neg hWle) hH
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hPower).trans (hCramer w hlow)

private theorem normalized_log_moment_product {n m A t : ℕ} {Q P H : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hQ : 0 < Q) (hP : 0 < P) :
    log2 ((Q ^ A / 2) * P ^ t * (2 : ℝ) ^ (-((n : ℝ) * (m : ℝ)) * H)) /
        ((n : ℝ) * (m : ℝ)) =
      (((A : ℝ) / n) * log2 Q + ((t : ℝ) / n) * log2 P - (n : ℝ)⁻¹) / (m : ℝ) - H := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hln := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  unfold log2
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos h2 _).ne',
    Real.log_mul (by positivity) (pow_ne_zero _ hP.ne'), Real.log_div (pow_ne_zero _ hQ.ne') h2.ne',
    Real.log_pow, Real.log_pow, Real.log_rpow h2]
  field_simp [hnR.ne', hmR.ne', hln.ne']
  <;> ring

/-- The fixed-parameter logarithmic lower bound in Theorem 2(a), expressed by
an arbitrary eventual error, holds uniformly over the one-point code at each level. -/
theorem agTower_momentUnion_eventually_log_lower {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m : ℕ} (hm : 0 < m) (tower : AbstractAGTower F) (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) {u δ α η : ℝ}
    (hu : 0 ≤ u) (hgap : (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹ < u)
    (hQ3 : 3 ≤ Fintype.card F) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hα0 : 0 < α) (hα1 : α < 1)
    (hη : 0 < η) (hbGap : 2 / (Fintype.card F : ℝ) < 1 - 2 * δ) :
    ∀ᶠ i in atTop,
      let n := tower.n i
      let K := ⌊u * (n : ℝ)⌋₊
      let b := 1 - 2 * δ
      let t := momentOrderFloor n m α b
      let Q := (Fintype.card F : ℝ)
      ∀ (C : AbstractAGCode F n K (tower.g i)) {j : ℕ}, Even j → j ≤ t →
        (u * log2 Q) / (m : ℝ) + α * b ^ 2 * log2 (Real.sqrt α * (1 - 2 / Q)) -
          RGV ((1 - Real.sqrt α * b) / 2) - η ≤ log2 (centralMomentMarkovSum iso G C δ j) / ((n : ℝ) * (m : ℝ)) := by
  let Q := (Fintype.card F : ℝ)
  let b := 1 - 2 * δ
  let P := Real.sqrt α * (1 - 2 / Q)
  let H := RGV ((1 - Real.sqrt α * b) / 2) + η / 2
  let L := (u * log2 Q) / (m : ℝ) + α * b ^ 2 * log2 P
  let n := tower.n
  let K := fun i => ⌊u * (n i : ℝ)⌋₊
  let t := fun i => momentOrderFloor (n i) m α b
  let E := fun i => (((K i : ℝ) / (n i : ℝ)) * log2 Q + ((t i : ℝ) / (n i : ℝ)) * log2 P -
    (n i : ℝ)⁻¹) / (m : ℝ)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hQ3R : (3 : ℝ) ≤ Q := by dsimp only [Q]; exact_mod_cast hQ3
  have hQ0 : 0 < Q := by linarith only [hQ3R]
  have hP0 : 0 < P := by
    apply mul_pos (Real.sqrt_pos.mpr hα0)
    rw [sub_pos, div_lt_one hQ0]
    linarith only [hQ3R]
  have hInv := tendsto_inv_atTop_zero.comp tower.n_tendsto
  have hK := (agTower_floorDimension_tendsto tower hu).mul_const (log2 Q)
  have ht := (momentOrderFloor_div_tendsto tower m (b := b) hα0.le).mul_const (log2 P)
  have hE : Tendsto E atTop (𝓝 L) := by
    have h := ((hK.add ht).sub hInv).div_const (m : ℝ)
    simp only [sub_zero] at h
    have hLimit : (u * log2 Q + α * b ^ 2 * (m : ℝ) * log2 P) / (m : ℝ) = L := by
      unfold L
      field_simp [hmR.ne']
      <;> ring
    rw [hLimit] at h
    exact h
  have hElo := (tendsto_order.1 hE).1 (L - η / 2) (sub_lt_self _ (by positivity))
  have hProb := agTower_momentUnion_eventually_lower hm tower iso G hu hgap
    hQ3 hδ0 hδ1 hα0 hα1 (show 0 < η / 2 by positivity) hbGap
  filter_upwards [hElo, hProb, tower.n_tendsto.eventually_gt_atTop 0] with i hEi hProb_i hni
  intro n' K' b' t' Q' C j hj hjt
  have hniNat : 0 < n i := by exact_mod_cast hni
  let T := (Q ^ K i / 2) * P ^ t i * (2 : ℝ) ^ (-((n i : ℝ) * (m : ℝ)) * H)
  have hT : 0 < T := by
    exact mul_pos (mul_pos (div_pos (pow_pos hQ0 _) (by norm_num)) (pow_pos hP0 _))
      (Real.rpow_pos_of_pos (by norm_num) _)
  have hS : T ≤ centralMomentMarkovSum iso G C δ j := hProb_i C hj hjt
  have hLog : log2 T / ((n i : ℝ) * (m : ℝ)) ≤
      log2 (centralMomentMarkovSum iso G C δ j) / ((n i : ℝ) * (m : ℝ)) := by
    unfold log2
    apply div_le_div_of_nonneg_right _ (mul_pos hni hmR).le
    exact div_le_div_of_nonneg_right (Real.log_le_log hT hS) (Real.log_pos (by norm_num)).le
  have hEq : log2 T / ((n i : ℝ) * (m : ℝ)) = E i - H :=
    normalized_log_moment_product hniNat hm hQ0 hP0
  rw [hEq] at hLog
  change L - RGV ((1 - Real.sqrt α * b) / 2) - η ≤
    log2 (centralMomentMarkovSum iso G C δ j) / ((n i : ℝ) * (m : ℝ))
  linarith only [hLog, hEi, show H = RGV ((1 - Real.sqrt α * b) / 2) + η / 2 from rfl]

/-- The error in the low-rate moment exponent is quartic, uniformly over
all fixed fractions of the limiting moment order. -/
theorem lowRate_momentExponent_quartic {x b α Q : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    (hb : balanceDeficit b = Real.log 2 * (x ^ 2 + x ^ 4))
    (hα0 : 0 < α) (hα1 : α < 1) (hQ : 4 ≤ Q) (hQinv : Q⁻¹ ≤ x ^ 2) :
    (1 - α * (1 - Real.log α)) * x ^ 2 - 20 * x ^ 4 ≤
      x ^ 2 + α * b ^ 2 * log2 (Real.sqrt α * (1 - 2 / Q)) -
        RGV ((1 - Real.sqrt α * b) / 2) := by
  let l := Real.log 2
  let ν := 1 - 2 / Q
  let τ := Real.sqrt α * b
  have hl : 0 < l := Real.log_pos (by norm_num)
  have hl1 : l ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hx4 : x ^ 4 ≤ x ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le hx1 : x ^ 2 ≤ 1) (sq_nonneg x)
    simpa only [← pow_add, one_mul, mul_one] using h
  have hQuartic0 : 0 ≤ x ^ 4 := pow_nonneg hx0.le 4
  have hquad := (balanceDeficit_quadratic hb0 hb1).1
  rw [hb] at hquad
  have hbSq : b ^ 2 ≤ 2 * l * (x ^ 2 + x ^ 4) := by nlinarith only [hquad]
  have hbSqLoose : b ^ 2 ≤ 4 * l * x ^ 2 := by
    nlinarith only [hbSq, mul_le_mul_of_nonneg_left hx4 hl.le]
  have hbScale : b ^ 2 / (2 * l) ≤ x ^ 2 + x ^ 4 :=
    (div_le_iff₀ (mul_pos (by norm_num) hl)).mpr (by nlinarith only [hbSq])
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hνhalf : 1 / 2 ≤ ν := by
    have h := (div_le_iff₀ hQ0).mpr (show (2 : ℝ) ≤ (1 / 2 : ℝ) * Q by linarith only [hQ])
    change 1 / 2 ≤ 1 - 2 / Q
    linarith only [h]
  have hν0 : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hνhalf
  have hν1 : ν ≤ 1 := sub_le_self _ (div_nonneg (by norm_num) hQ0.le)
  have hLogν : -(4 * x ^ 2) ≤ Real.log ν := by
    have hLog := Real.log_le_sub_one_of_pos (inv_pos.mpr hν0)
    rw [Real.log_inv] at hLog
    have hEq : ν⁻¹ - 1 = (2 / Q) / ν := by
      calc
        _ = (1 - ν) / ν := by rw [sub_div, div_self hν0.ne', one_div]
        _ = _ := by dsimp only [ν]; ring
    have hRatio : (2 / Q) / ν ≤ 4 * Q⁻¹ := by
      calc
        _ ≤ (2 / Q) / (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (div_nonneg (by norm_num) hQ0.le) (by norm_num) hνhalf
        _ = _ := by ring
    linarith only [hLog, hEq, hRatio, hQinv]
  have hLogα0 : Real.log α ≤ 0 := Real.log_nonpos hα0.le hα1.le
  have hαLog : -1 ≤ α * Real.log α := by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hα0)) hα0.le
    rw [Real.log_inv, mul_sub, mul_inv_cancel₀ hα0.ne', mul_one] at h
    linarith only [h, hα0]
  have hFirst : α * Real.log α * x ^ 2 - x ^ 4 ≤ α * b ^ 2 * (Real.log α / 2) / l := by
    have hScale := mul_le_mul_of_nonpos_right hbScale (mul_nonpos_of_nonneg_of_nonpos hα0.le hLogα0)
    have hQuartic := mul_le_mul_of_nonneg_right hαLog hQuartic0
    calc
      _ ≤ (x ^ 2 + x ^ 4) * (α * Real.log α) := by nlinarith only [hQuartic]
      _ ≤ (b ^ 2 / (2 * l)) * (α * Real.log α) := hScale
      _ = _ := by field_simp [hl.ne'] <;> ring
  have hSecond : -16 * x ^ 4 ≤ α * b ^ 2 * Real.log ν / l := by
    have hScale : α * b ^ 2 / l ≤ 4 * x ^ 2 := by
      apply (div_le_iff₀ hl).mpr
      nlinarith only [mul_le_of_le_one_left (sq_nonneg b) hα1.le, hbSqLoose]
    calc
      _ = (-(4 * x ^ 2)) * (4 * x ^ 2) := by ring
      _ ≤ Real.log ν * (4 * x ^ 2) := mul_le_mul_of_nonneg_right hLogν (by positivity)
      _ ≤ Real.log ν * (α * b ^ 2 / l) :=
        mul_le_mul_of_nonpos_left hScale (Real.log_nonpos hν0.le hν1)
      _ = _ := by ring
  have hτ0 : 0 ≤ τ := mul_nonneg (Real.sqrt_nonneg _) hb0
  have hτb : τ ≤ b := by
    exact mul_le_of_le_one_left hb0 (Real.sqrt_le_one.mpr hα1.le)
  have hτ1 := hτb.trans hb1
  have hτSq : τ ^ 2 = α * b ^ 2 := by
    unfold τ
    rw [mul_pow, Real.sq_sqrt hα0.le]
  have hτ4 : τ ^ 4 ≤ 16 * l ^ 2 * x ^ 4 := by
    have hτBound := (pow_le_pow_left₀ hτ0 hτb 2).trans hbSqLoose
    nlinarith only [pow_le_pow_left₀ (sq_nonneg τ) hτBound 2]
  have hEntropy : RGV ((1 - τ) / 2) ≤ α * x ^ 2 + 3 * x ^ 4 := by
    apply (mul_le_mul_iff_of_pos_left hl).mp
    rw [← balanceDeficit_eq_log_mul_RGV (show -1 < τ by linarith only [hτ0])
      (hτ1.trans_lt (by norm_num))]
    have hUpper := (balanceDeficit_quadratic hτ0 hτ1).2
    rw [hτSq] at hUpper
    have hSq := mul_le_mul_of_nonneg_left hbSq hα0.le
    have hLx := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hl.le hl1) hQuartic0
    have hAx := mul_le_of_le_one_left (mul_nonneg hl.le hQuartic0) hα1.le
    nlinarith only [hUpper, hSq, hτ4, hLx, hAx, mul_nonneg hl.le hQuartic0]
  change (1 - α * (1 - Real.log α)) * x ^ 2 - 20 * x ^ 4 ≤
    x ^ 2 + α * b ^ 2 * log2 (Real.sqrt α * ν) - RGV ((1 - τ) / 2)
  unfold log2
  rw [Real.log_mul (Real.sqrt_pos.mpr hα0).ne' hν0.ne', Real.log_sqrt hα0.le, add_div, mul_add]
  simp only [← mul_div_assoc] at hFirst hSecond ⊢
  linarith only [hFirst, hSecond, hEntropy]

/-- At the rounded low-rate alphabet and length, the normalized logarithmic
union bound has the stated strictly positive quartic lower estimate. -/
theorem lowRate_momentUnion_exponent
    {p c α : ℝ} (hp : 2 < p) (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ {x : ℝ}, 0 < x → x ≤ x₀ →
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let u := x ^ 2 / ((k : ℝ) / (m : ℝ))
      let E := (1 - α * (1 - Real.log α)) * x ^ 2 - 20 * x ^ 4
      0 < E ∧ ∀ (F : Type v) [Field F] [Fintype F] [DecidableEq F]
        (iso : F ≃+ (Fin k → ZMod 2)) (tower : AbstractAGTower F)
        (G : Matrix (Fin k) (Fin m) (ZMod 2)) {b : ℝ},
        0 < b → b ≤ 1 / 2 → balanceDeficit b = Real.log 2 * (x ^ 2 + x ^ 4) →
        ∀ {η : ℝ}, 0 < η → ∀ᶠ i in atTop,
          let n := tower.n i
          let K := ⌊u * (n : ℝ)⌋₊
          ∀ (C : AbstractAGCode F n K (tower.g i)) {j : ℕ},
            Even j → j ≤ momentOrderFloor n m α b →
            E - η ≤ log2 (centralMomentMarkovSum iso G C ((1 - b) / 2) j) /
              ((n : ℝ) * (m : ℝ)) := by
  let a := Real.sqrt (2 * Real.log 2)
  let B := (2 * Real.log 2 + (32 / 9 : ℝ) * Real.log 2 ^ 2) / a
  let A := 1 - α * (1 - Real.log α)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hA : 0 < A := theorem2a_exponent_pos hα0 hα1
  have hp0 : 0 < p := zero_lt_two.trans hp
  have hScaleCoeff : 0 < 1 / (2 * c) := by positivity
  obtain ⟨y, hy, hScales⟩ := lowRate_exists_scale_cutoff hp hc hScaleCoeff 2
  let cap := min (a / 8) (min (a / (2 * (B + 1))) (Real.sqrt (A / 40)))
  let x₀ := min y (min (1 / 2 : ℝ) cap)
  have hcap : 0 < cap := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨x₀, lt_min hy (lt_min (by norm_num) hcap), ?_⟩
  intro x hx0 hx k m u E
  have hxHalf : x ≤ 1 / 2 := (hx.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hx1 : x ≤ 1 := hxHalf.trans (by norm_num)
  have hxCap : x ≤ cap := (hx.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hxA := hxCap.trans (min_le_left (a / 8) (min (a / (2 * (B + 1))) (Real.sqrt (A / 40))))
  have hxB : x ≤ a / (2 * (B + 1)) := (hxCap.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hxE : x ≤ Real.sqrt (A / 40) := (hxCap.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hxSq : x ^ 2 ≤ A / 40 := by
    have h := pow_le_pow_left₀ hx0.le hxE 2
    rwa [Real.sq_sqrt (by positivity : 0 ≤ A / 40)] at h
  have hE : 0 < E := by
    change 0 < A * x ^ 2 - 20 * x ^ 4
    nlinarith only [mul_le_mul_of_nonneg_right hxSq (sq_nonneg x), mul_pos hA (pow_pos hx0 2)]
  refine ⟨hE, ?_⟩
  intro F _ _ _ iso tower G b hb0 hb1 hb η hη
  let δ := (1 - b) / 2
  let Q := (2 : ℝ) ^ k
  let γ := (Real.sqrt Q - 1)⁻¹
  obtain ⟨hk, _, hGenus, _⟩ := hScales hx0 (hx.trans (min_le_left _ _))
  have hk0 : 0 < k := by omega
  have hQ4 : 4 ≤ Q := by
    simpa only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
  have hQeq : (Fintype.card F : ℝ) = Q := by
    have hCard : Fintype.card F = 2 ^ k := by
      rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    dsimp only [Q]
    exact_mod_cast hCard
  have hQ3 : 3 ≤ Fintype.card F := by
    have h : (3 : ℝ) ≤ Fintype.card F := by rw [hQeq]; linarith only [hQ4]
    exact_mod_cast h
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hLen : (k : ℝ) / (c * x) ≤ m := Nat.le_ceil _
  have hmR : (0 : ℝ) < m := (div_pos hkR (mul_pos hc hx0)).trans_le hLen
  have hm : 0 < m := by exact_mod_cast hmR
  have hu := (lowRateOuterRate_bounds hc hx0 hk0).1
  have hu0 : 0 < u := (div_pos hx0 hc).trans_le hu
  have hγu : γ < u := by
    have hScale : (1 / (2 * c)) * x ≤ x / c := by
      calc
        _ = x / (2 * c) := by ring
        _ ≤ _ := div_le_div_of_nonneg_left hx0.le hc (by linarith only [hc])
    exact hGenus.trans_le (hScale.trans hu)
  have hQinv : Q⁻¹ ≤ x ^ 2 := by
    have hQlower : x ^ (-p) ≤ Q := (lowRateAlphabet_bounds hp0 hx0 (hxHalf.trans_lt (by norm_num))).1
    have h := inv_anti₀ (Real.rpow_pos_of_pos hx0 _) hQlower
    rw [Real.rpow_neg hx0.le, inv_inv] at h
    exact h.trans (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hp.le)
  have hbC : |b - a * x| ≤ B * x ^ 3 := balanceDeficit_cubic_scale hx0 hx1 hb0.le hb1 hb
  have hBsmall : B * x ^ 2 ≤ a / 2 := by
    have hxSqX : x ^ 2 ≤ x := by rw [pow_two]; exact mul_le_of_le_one_right hx0.le hx1
    have h := (le_div_iff₀ (show 0 < 2 * (B + 1) by positivity)).mp hxB
    nlinarith only [h, mul_le_mul_of_nonneg_left hxSqX hB, hx0]
  have hbLower : a * x / 2 ≤ b := by
    nlinarith only [(abs_le.mp hbC).1, mul_le_mul_of_nonneg_right hBsmall hx0.le]
  have hbδ : 1 - 2 * δ = b := by dsimp only [δ]; ring
  have hbGap : 2 / (Fintype.card F : ℝ) < 1 - 2 * δ := by
    rw [hQeq, hbδ, div_eq_mul_inv]
    nlinarith only [hQinv, mul_le_mul_of_nonneg_right hxA hx0.le, mul_pos ha hx0, hbLower]
  have hRate : u * log2 Q / (m : ℝ) = x ^ 2 := by
    have hlog : log2 Q = k := by
      unfold Q log2
      rw [Real.log_pow, mul_div_cancel_right₀ _ hl.ne']
    rw [hlog]
    dsimp only [u]
    field_simp [hkR.ne', hmR.ne']
  have hScalar := lowRate_momentExponent_quartic hx0 hx1 hb0.le hb1 hb hα0 hα1 hQ4 hQinv
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith only [hb1]
  have hδ1 : δ < 1 / 2 := by dsimp only [δ]; linarith only [hb0]
  have hLog := agTower_momentUnion_eventually_log_lower hm tower iso G hu0.le
    (by simpa only [hQeq] using hγu) hQ3 hδ0 hδ1 hα0 hα1 hη hbGap
  filter_upwards [hLog] with i hi
  intro n K C j hj hjt
  rw [← hbδ] at hjt
  have hBound := hi C hj hjt
  rw [hQeq, hRate, hbδ] at hBound
  change (1 - α * (1 - Real.log α)) * x ^ 2 - 20 * x ^ 4 - η ≤ _
  linarith only [hScalar, hBound]

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``momentOrderFloor, ``momentOrderFloor_div_tendsto, ``centralMomentMarkovSum,
      ``agTower_momentUnion_eventually_lower, ``agTower_momentUnion_eventually_log_lower,
      ``lowRate_momentExponent_quartic, ``lowRate_momentUnion_exponent] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
