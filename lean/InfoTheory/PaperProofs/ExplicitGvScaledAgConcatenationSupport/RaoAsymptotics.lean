import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RaoAndMoments
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.TowerAsymptotics
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateScales
import Lean.Util.CollectAxioms

/-! Logarithmic support bounds from the Rao inequality and a rounded moment order. -/

open Filter Finset
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

universe v

/-- The last summand of the finite Rao bound gives a useful support bound
at every smaller even order allowed by the multiplier law. -/
theorem rao_support_log_lower {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n s t : ℕ} (iso : F ≃+ (Fin k → ZMod 2)) (hs0 : 0 < s) (hsn : s ≤ n)
    (hst : 2 * s ≤ t) (μ : TWiseIndepUnif F n t) :
    (s : ℝ) * (log2 ((n : ℝ) / (s : ℝ)) + log2 ((Fintype.card F : ℝ) - 1)) ≤
      log2 ((univ.filter (fun α : Fin n → F => μ.pmf α ≠ 0)).card : ℝ) := by
  let μ' : TWiseIndepUnif F n (2 * s) :=
    { pmf := μ.pmf
      nonneg := μ.nonneg
      sum_eq_one := μ.sum_eq_one
      t_wise := fun S hS y => μ.t_wise S (hS.trans hst) y }
  let Q := Fintype.card F
  let supp := (univ.filter (fun α : Fin n → F => μ.pmf α ≠ 0)).card
  have hRao : ∑ j ∈ Icc 0 s, Nat.choose n j * (Q - 1) ^ j ≤ supp := theorem2b_rao_finite iso hsn μ'
  have hTerm : Nat.choose n s * (Q - 1) ^ s ≤ ∑ j ∈ Icc 0 s, Nat.choose n j * (Q - 1) ^ j :=
    single_le_sum (f := fun j => Nat.choose n j * (Q - 1) ^ j)
      (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩)
  have hUpper : (Nat.choose n s : ℝ) * ((Q : ℝ) - 1) ^ s ≤ (supp : ℝ) := by
    have hQ : 1 ≤ Q := (Fintype.one_lt_card (α := F)).le
    have hCast : ((Nat.choose n s * (Q - 1) ^ s : ℕ) : ℝ) ≤ (supp : ℝ) := by
      exact_mod_cast hTerm.trans hRao
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hQ, Nat.cast_one] using hCast
  have hQ2 : (2 : ℝ) ≤ Q := by exact_mod_cast (Fintype.one_lt_card (α := F))
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by linarith only [hQ2]
  have hn0 := hs0.trans_le hsn
  have hNS : 0 < (n : ℝ) / (s : ℝ) := by positivity
  have hProduct : ((n : ℝ) / (s : ℝ)) ^ s * ((Q : ℝ) - 1) ^ s ≤ (supp : ℝ) :=
    (mul_le_mul_of_nonneg_right (pow_div_le_choose hs0 hsn) (pow_nonneg hQ1.le _)).trans hUpper
  have hLog := Real.log_le_log (mul_pos (pow_pos hNS _) (pow_pos hQ1 _)) hProduct
  rw [Real.log_mul (pow_ne_zero _ hNS.ne') (pow_ne_zero _ hQ1.ne'), Real.log_pow, Real.log_pow] at hLog
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold log2
  apply (le_div_iff₀ hl).mpr
  have heq : (s : ℝ) * (Real.log ((n : ℝ) / (s : ℝ)) / Real.log 2 +
      Real.log ((Q : ℝ) - 1) / Real.log 2) * Real.log 2 =
      (s : ℝ) * Real.log ((n : ℝ) / (s : ℝ)) + (s : ℝ) * Real.log ((Q : ℝ) - 1) := by
    field_simp [hl.ne']
    <;> ring
  rwa [heq]

/-- At fixed inner parameters, any independence order at least `2 v n`
gives the corresponding support-rate lower bound with arbitrarily small
error on all sufficiently large tower lengths. -/
theorem agTower_rao_eventually_log_lower {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m : ℕ} (hm : 0 < m) (tower : AbstractAGTower F) (iso : F ≃+ (Fin k → ZMod 2))
    {v η : ℝ} (hv0 : 0 < v) (hv1 : v < 1) (hη : 0 < η) :
    ∀ᶠ i in atTop,
      let n := tower.n i
      ∀ {t : ℕ}, 2 * v * (n : ℝ) ≤ (t : ℝ) → ∀ μ : TWiseIndepUnif F n t,
        (v / (m : ℝ)) * (log2 (1 / v) + log2 ((Fintype.card F : ℝ) - 1)) - η ≤
          log2 ((univ.filter (fun α : Fin n → F => μ.pmf α ≠ 0)).card : ℝ) / ((n : ℝ) * (m : ℝ)) := by
  let n := tower.n
  let s := fun i => ⌊v * (n i : ℝ)⌋₊
  let ρ := fun i => (s i : ℝ) / (n i : ℝ)
  let q := log2 ((Fintype.card F : ℝ) - 1)
  let A := (v / (m : ℝ)) * (log2 (1 / v) + q)
  have hρ : Tendsto ρ atTop (𝓝 v) := agTower_floorDimension_tendsto tower hv0.le
  have hL : Tendsto (fun i => log2 (1 / ρ i)) atTop (𝓝 (log2 (1 / v))) :=
    ((tendsto_const_nhds.div hρ hv0.ne').log (one_div_pos.mpr hv0).ne').div_const _
  have hRate : Tendsto (fun i => (ρ i / (m : ℝ)) * (log2 (1 / ρ i) + q)) atTop (𝓝 A) :=
    (hρ.div_const (m : ℝ)).mul (hL.add_const q)
  have hlo := (tendsto_order.1 hRate).1 (A - η) (sub_lt_self _ hη)
  have hρPos := (tendsto_order.1 hρ).1 0 hv0
  filter_upwards [hlo, hρPos, tower.n_tendsto.eventually_gt_atTop 0] with i hi hsR hni
  intro n' t ht μ
  have hsPos : (0 : ℝ) < s i := (div_pos_iff_of_pos_right hni).mp hsR
  have hs0 : 0 < s i := by exact_mod_cast hsPos
  have hFloor : (s i : ℝ) ≤ v * (n i : ℝ) := Nat.floor_le (mul_nonneg hv0.le hni.le)
  have hsn : s i ≤ n i := by
    exact_mod_cast hFloor.trans (mul_le_of_le_one_left hni.le hv1.le)
  have hst : 2 * s i ≤ t := by
    have h : (2 : ℝ) * (s i : ℝ) ≤ t := by nlinarith only [hFloor, ht]
    exact_mod_cast h
  have hFinite := rao_support_log_lower iso hs0 hsn hst μ
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hFinite' := div_le_div_of_nonneg_right hFinite (mul_pos hni hmR).le
  have hEq : ((s i : ℝ) * (log2 ((n i : ℝ) / (s i : ℝ)) + q)) / ((n i : ℝ) * (m : ℝ)) =
      (ρ i / (m : ℝ)) * (log2 (1 / ρ i) + q) := by
    have hDiv : (n i : ℝ) / (s i : ℝ) = 1 / ρ i := by
      unfold ρ
      rw [one_div_div]
    rw [hDiv]
    unfold ρ
    field_simp [hni.ne', hmR.ne']
    <;> ring
  change ((s i : ℝ) * (log2 ((n i : ℝ) / (s i : ℝ)) + q)) / ((n i : ℝ) * (m : ℝ)) ≤ _ at hFinite'
  rw [hEq] at hFinite'
  exact hi.le.trans hFinite'

private theorem lowRate_logRef_tendsto : Tendsto (fun x : ℝ => log2 (1 / x)) (𝓝[>] 0) atTop := by
  have h := (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).atTop_div_const
    (Real.log_pos (show (1 : ℝ) < 2 by norm_num))
  simpa only [Function.comp_def, log2, one_div] using h

private theorem lowRate_eventually_pos_and_log_pos :
    ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ 0 < log2 (1 / x) := by
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
    lowRate_logRef_tendsto.eventually_gt_atTop 0] with x hx hlog
  exact ⟨hx, hlog⟩

/-- The logarithm of `Q - 1` has the same leading coefficient as the
logarithm of the rounded alphabet. -/
theorem lowRate_logAlphabetMinusOne_div_tendsto {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ => log2 ((2 : ℝ) ^ lowRateDimension p x - 1) / log2 (1 / x))
      (𝓝[>] 0) (𝓝 p) := by
  have hInv : Tendsto (fun x : ℝ => (log2 (1 / x))⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp lowRate_logRef_tendsto
  have hDim := lowRateDimension_div_log_tendsto hp
  have hlo : Tendsto (fun x : ℝ => ((lowRateDimension p x : ℝ) - 1) / log2 (1 / x))
      (𝓝[>] 0) (𝓝 p) := by
    simpa only [sub_zero, sub_div, one_div] using hDim.sub hInv
  have hk0 := (lowRateDimension_tendsto_atTop hp).eventually_ge_atTop 1
  have hLogBounds : ∀ᶠ x : ℝ in 𝓝[>] 0,
      (lowRateDimension p x : ℝ) - 1 ≤ log2 ((2 : ℝ) ^ lowRateDimension p x - 1) ∧
      log2 ((2 : ℝ) ^ lowRateDimension p x - 1) ≤ (lowRateDimension p x : ℝ) := by
    filter_upwards [hk0] with x hx
    let k := lowRateDimension p x
    let Q := (2 : ℝ) ^ k
    have hQ : 2 ≤ Q := by
      simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hx)
    have hQ0 : 0 < Q := by linarith only [hQ]
    have hQ1 : 0 < Q - 1 := by linarith only [hQ]
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hK : log2 Q = k := by unfold Q log2; rw [Real.log_pow, mul_div_cancel_right₀ _ hl.ne']
    have hHalf : log2 (Q / 2) = (k : ℝ) - 1 := by
      unfold log2 at hK ⊢
      rw [Real.log_div hQ0.ne' (by norm_num), sub_div, hK, div_self hl.ne']
    change (k : ℝ) - 1 ≤ log2 (Q - 1) ∧ log2 (Q - 1) ≤ k
    constructor
    · rw [← hHalf]
      exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos hQ0 (by norm_num))
        (by linarith only [hQ])) hl.le
    · rw [← hK]
      exact div_le_div_of_nonneg_right (Real.log_le_log hQ1 (by linarith)) hl.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hDim ?_ ?_
  · filter_upwards [lowRate_eventually_pos_and_log_pos, hLogBounds] with x hx hBounds
    exact div_le_div_of_nonneg_right hBounds.1 hx.2.le
  · filter_upwards [lowRate_eventually_pos_and_log_pos, hLogBounds] with x hx hBounds
    exact div_le_div_of_nonneg_right hBounds.2 hx.2.le

/-- The rounded inner length has leading scale `(p/c) log₂(1/x)/x`. -/
theorem lowRateLength_normalized_tendsto {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    Tendsto (fun x : ℝ => (lowRateLength c x (lowRateDimension p x) : ℝ) * x / log2 (1 / x))
      (𝓝[>] 0) (𝓝 (p / c)) := by
  have h := (lowRateDimension_div_log_tendsto hp).div (lowRateInnerRate_div_tendsto hp hc) hc.ne'
  refine h.congr' ?_
  filter_upwards [lowRate_eventually_pos_and_log_pos,
    (lowRateDimension_tendsto_atTop hp).eventually_gt_atTop 0] with x hx hk
  let k := lowRateDimension p x
  let m := lowRateLength c x k
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hmR : (0 : ℝ) < m := (div_pos hkR (mul_pos hc hx.1)).trans_le (Nat.le_ceil _)
  change ((k : ℝ) / log2 (1 / x)) / (((k : ℝ) / (m : ℝ)) / x) =
    (m : ℝ) * x / log2 (1 / x)
  field_simp [hkR.ne', hmR.ne', hx.1.ne', hx.2.ne']

/-- A positive quantity asymptotic to a constant times `x log₂(1/x)` has
inverse logarithm with leading coefficient one. -/
theorem lowRate_logInv_div_of_normalized_tendsto {f : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (h : Tendsto (fun x => f x / (x * log2 (1 / x))) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun x => log2 (1 / f x) / log2 (1 / x)) (𝓝[>] 0) (𝓝 1) := by
  let L := fun x : ℝ => log2 (1 / x)
  let D := fun x : ℝ => f x / (x * L x)
  let l := Real.log 2
  have hl : 0 < l := Real.log_pos (by norm_num)
  have hLogL : Tendsto (fun x => Real.log (L x) / L x / l) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp lowRate_logRef_tendsto).div_const l
    simpa only [Function.comp_def, id_eq, zero_div] using h
  have hLogD : Tendsto (fun x => Real.log (D x) / L x / l) (𝓝[>] 0) (𝓝 0) := by
    have hInv := tendsto_inv_atTop_zero.comp lowRate_logRef_tendsto
    have hLog : Tendsto (fun x => Real.log (D x)) (𝓝[>] 0) (𝓝 (Real.log C)) := h.log hC.ne'
    have h := (hLog.mul hInv).div_const l
    simp only [mul_zero, zero_div] at h
    exact h.congr fun x => by simp only [Function.comp_def, L, div_eq_mul_inv]
  have hOne : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
  have hResult := ((hOne.sub hLogL).sub hLogD)
  simp only [sub_zero] at hResult
  refine hResult.congr' ?_
  filter_upwards [lowRate_eventually_pos_and_log_pos, (tendsto_order.1 h).1 0 hC] with x hx hDx
  have hxL : 0 < L x := hx.2
  have hDpos : 0 < D x := hDx
  have hf : f x = x * L x * D x := by
    unfold D
    field_simp [hx.1.ne', hxL.ne']
  have hLogx : Real.log x = -l * L x := by
    unfold l L log2
    rw [one_div, Real.log_inv]
    field_simp [hl.ne']
    <;> ring
  have hLogf : log2 (1 / f x) = -(Real.log x + Real.log (L x) + Real.log (D x)) / l := by
    rw [hf, log2, one_div, Real.log_inv, Real.log_mul (mul_pos hx.1 hxL).ne' hDpos.ne',
      Real.log_mul hx.1.ne' hxL.ne']
  change 1 - Real.log (L x) / L x / l - Real.log (D x) / L x / l = log2 (1 / f x) / L x
  rw [hLogf, hLogx]
  field_simp [hl.ne', hxL.ne']
  <;> ring

/-- Target half-order per outer symbol in the low-rate Rao comparison. -/
noncomputable def lowRateRaoOrderRatio (p c : ℝ) (safety : ℝ → ℝ) (x : ℝ) : ℝ :=
  safety x * Real.log 2 * x ^ 2 * (lowRateLength c x (lowRateDimension p x) : ℝ)

/-- The rounded Rao lower expression has the low-rate seed coefficient
`(p + 1) ln 2`. The target order is admissible on a sufficiently small interval. -/
theorem lowRate_rao_coefficient {p c : ℝ} (hp : 0 < p) (hc : 0 < c)
    {safety : ℝ → ℝ} (hSafety : Tendsto safety (𝓝[>] 0) (𝓝 1)) :
    let v := lowRateRaoOrderRatio p c safety
    Tendsto (fun x : ℝ =>
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      ((v x / (m : ℝ)) * (log2 (1 / v x) + log2 ((2 : ℝ) ^ k - 1))) /
        (x ^ 2 * log2 (1 / x))) (𝓝[>] 0) (𝓝 ((p + 1) * Real.log 2)) ∧
    ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < v x ∧ v x < 1 := by
  intro v
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCoeff : 0 < Real.log 2 * (p / c) := mul_pos hl (div_pos hp hc)
  have hNorm : Tendsto (fun x : ℝ => v x / (x * log2 (1 / x))) (𝓝[>] 0)
      (𝓝 (Real.log 2 * (p / c))) := by
    have h := (hSafety.mul_const (Real.log 2)).mul (lowRateLength_normalized_tendsto hp hc)
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [lowRate_eventually_pos_and_log_pos] with x hx
    dsimp only [v, lowRateRaoOrderRatio]
    field_simp [hx.1.ne', hx.2.ne']
    <;> ring
  have hLogOrder := lowRate_logInv_div_of_normalized_tendsto hCoeff hNorm
  have hLogQ := lowRate_logAlphabetMinusOne_div_tendsto hp
  have h := (hSafety.mul_const (Real.log 2)).mul (hLogOrder.add hLogQ)
  rw [one_mul, add_comm (1 : ℝ) p, mul_comm (Real.log 2)] at h
  constructor
  · refine h.congr' ?_
    filter_upwards [lowRate_eventually_pos_and_log_pos,
      (lowRateDimension_tendsto_atTop hp).eventually_gt_atTop 0] with x hx hk
    let k := lowRateDimension p x
    let m := lowRateLength c x k
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hmR : (0 : ℝ) < m := (div_pos hkR (mul_pos hc hx.1)).trans_le (Nat.le_ceil _)
    change (safety x * Real.log 2) * (log2 (1 / v x) / log2 (1 / x) +
      log2 ((2 : ℝ) ^ k - 1) / log2 (1 / x)) =
      ((v x / (m : ℝ)) * (log2 (1 / v x) + log2 ((2 : ℝ) ^ k - 1))) / (x ^ 2 * log2 (1 / x))
    have hEval : v x = safety x * Real.log 2 * x ^ 2 * (m : ℝ) := rfl
    generalize log2 (1 / v x) = logV
    rw [hEval]
    field_simp [hmR.ne', hx.1.ne', hx.2.ne']
    <;> ring
  · have hSmall : Tendsto v (𝓝[>] 0) (𝓝 0) := by
      have h := (hSafety.mul (lowRateLength_mul_sq_tendsto_zero hp hc)).mul_const (Real.log 2)
      simp only [mul_zero, one_mul, zero_mul] at h
      refine h.congr fun x => ?_
      dsimp only [v, lowRateRaoOrderRatio]
      ring
    filter_upwards [lowRate_eventually_pos_and_log_pos, (tendsto_order.1 hNorm).1 0 hCoeff,
      (tendsto_order.1 hSmall).2 1 zero_lt_one] with x hx hxNorm hxSmall
    exact ⟨(div_pos_iff_of_pos_right (mul_pos hx.1 hx.2)).mp hxNorm, hxSmall⟩

/-- The asymptotic seed lower bound of Theorem 2(b), with an arbitrary
coefficient error and a moment-order factor tending to one. -/
theorem lowRate_rao_support
    {p c ε : ℝ} (hp : 0 < p) (hc : 0 < c) (hε : 0 < ε)
    {safety : ℝ → ℝ} (hSafety : Tendsto safety (𝓝[>] 0) (𝓝 1)) :
    ∀ᶠ x : ℝ in 𝓝[>] 0,
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let v := lowRateRaoOrderRatio p c safety x
      ∀ (F : Type v) [Field F] [Fintype F] [DecidableEq F]
        (iso : F ≃+ (Fin k → ZMod 2)) (tower : AbstractAGTower F),
        ∀ᶠ i in atTop,
          let n := tower.n i
          ∀ {t : ℕ}, 2 * v * (n : ℝ) ≤ (t : ℝ) → ∀ μ : TWiseIndepUnif F n t,
            ((p + 1) * Real.log 2 - ε) * x ^ 2 * log2 (1 / x) ≤
              log2 ((univ.filter (fun α : Fin n → F => μ.pmf α ≠ 0)).card : ℝ) / ((n : ℝ) * (m : ℝ)) := by
  obtain ⟨hLimit, hAdmissible⟩ := lowRate_rao_coefficient hp hc hSafety
  have hlo := (tendsto_order.1 hLimit).1 ((p + 1) * Real.log 2 - ε / 2) (sub_lt_self _ (by positivity))
  filter_upwards [lowRate_eventually_pos_and_log_pos, hAdmissible, hlo,
    (lowRateDimension_tendsto_atTop hp).eventually_gt_atTop 0] with x hx hv hLower hk
  intro k m v F _ _ _ iso tower
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hmR : (0 : ℝ) < m := (div_pos hkR (mul_pos hc hx.1)).trans_le (Nat.le_ceil _)
  have hm : 0 < m := by exact_mod_cast hmR
  have hQeq : (Fintype.card F : ℝ) = (2 : ℝ) ^ k := by
    have hCard : Fintype.card F = 2 ^ k := by
      rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact_mod_cast hCard
  let L := x ^ 2 * log2 (1 / x)
  have hL : 0 < L := mul_pos (pow_pos hx.1 2) hx.2
  let η := ε / 2 * L
  have hη : 0 < η := mul_pos (by positivity) hL
  have hC := (lt_div_iff₀ hL).mp hLower
  rw [← hQeq] at hC
  have hBound := agTower_rao_eventually_log_lower hm tower iso hv.1 hv.2 hη
  filter_upwards [hBound] with i hi
  intro n t ht μ
  have hSeed := hi ht μ
  change ((p + 1) * Real.log 2 - ε) * x ^ 2 * log2 (1 / x) ≤ _
  dsimp only [η, L] at hC hSeed
  nlinarith only [hC, hSeed]

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``rao_support_log_lower, ``agTower_rao_eventually_log_lower,
      ``lowRate_logAlphabetMinusOne_div_tendsto, ``lowRateLength_normalized_tendsto,
      ``lowRate_logInv_div_of_normalized_tendsto, ``lowRateRaoOrderRatio,
      ``lowRate_rao_coefficient, ``lowRate_rao_support] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
