import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConverseTheorem
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.BinomialTails
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.GenusWeightedTail
import Lean.Util.CollectAxioms

/-!
# Shared AbstractAGTower Assembly for Theorem 4

Discharges the finite-blocklength hypotheses of `theorem4_three_region_converse`
uniformly over all injective inner maps `G` along any `AbstractAGTower F`.
-/

open Filter
open scoped Topology Classical

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

noncomputable section

/-- For any injective binary linear inner map `G` and any `s' ∈ (0, 1)`,
    the nonzero-multiplier moment `M(s')` lies strictly in `(0, 1)` and
    satisfies `0 < q0Param Q (M(s')) ≤ (Q * UParam m s')⁻¹`. -/
lemma injective_M_and_q0_bounds {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m : ℕ} (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (hInj : Function.Injective (innerEncode G)) {s' : ℝ} (hs'0 : 0 < s') (hs'1 : s' < 1) :
    let Q := Fintype.card F
    let M := ((Q : ℝ) * ZVal G s' - 1) / ((Q : ℝ) - 1)
    0 < M ∧ M < 1 ∧ 0 < q0Param Q M ∧ q0Param Q M ≤ ((Q : ℝ) * UParam m s')⁻¹ := by
  intro Q M
  have hQ_eq : Q = 2 ^ k := by
    simp only [Q]
    rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card
  have hQ2R : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
  have hQm1_pos : (0 : ℝ) < (Q : ℝ) - 1 := by linarith
  have hz0 : 0 < zParam s' := div_pos (by linarith) (by linarith)
  have hz1 : zParam s' < 1 := by
    rw [zParam, div_lt_one (by linarith)]; linarith
  -- `Q * ZVal G s' = 1 + ∑_{a ≠ 0} z^{wt(aG)}`
  have hQZ_eq : (Q : ℝ) * ZVal G s' =
      1 + ∑ a ∈ Finset.univ.erase (0 : Fin k → ZMod 2), (zParam s') ^ hammingWt (innerEncode G a) := by
    rw [ZVal, hQ_eq, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel_left₀ (by positivity)]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin k → ZMod 2))]
    have h0 : innerEncode G 0 = 0 := by simp [innerEncode, Matrix.zero_vecMul]
    rw [h0, hammingWt_zero, pow_zero]
  -- Nonempty erase set since `Q ≥ 2`
  have hcard_erase : (Finset.univ.erase (0 : Fin k → ZMod 2)).card = Q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card, hQ_eq]
  have herase_ne : (Finset.univ.erase (0 : Fin k → ZMod 2)).Nonempty := by
    rw [← Finset.card_pos, hcard_erase]; omega
  -- `1 < Q * ZVal G s'`
  have hQZ_gt1 : 1 < (Q : ℝ) * ZVal G s' := by
    rw [hQZ_eq]
    have hpos : 0 < ∑ a ∈ Finset.univ.erase (0 : Fin k → ZMod 2),
        (zParam s') ^ hammingWt (innerEncode G a) :=
      Finset.sum_pos (fun a _ => pow_pos hz0 _) herase_ne
    linarith
  -- `Q * ZVal G s' < Q` because `G` is injective (`wt(aG) ≥ 1` for `a ≠ 0`)
  have hQZ_ltQ : (Q : ℝ) * ZVal G s' < (Q : ℝ) := by
    rw [hQZ_eq]
    have hlt : ∑ a ∈ Finset.univ.erase (0 : Fin k → ZMod 2),
        (zParam s') ^ hammingWt (innerEncode G a) <
        ∑ _a ∈ Finset.univ.erase (0 : Fin k → ZMod 2), (1 : ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty herase_ne
      intro a ha
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have hGa0 : innerEncode G a ≠ 0 := by
        intro h0
        apply ha0
        exact hInj (h0.trans (by simp [innerEncode, Matrix.zero_vecMul]))
      have hwt : 1 ≤ hammingWt (innerEncode G a) :=
        Nat.succ_le_of_lt ((hammingWt_pos_iff _).mpr hGa0)
      exact pow_lt_one₀ hz0.le hz1 (by omega)
    rw [Finset.sum_const, hcard_erase, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega),
      Nat.cast_one] at hlt
    linarith
  have hM0 : 0 < M := div_pos (by linarith) hQm1_pos
  have hM1 : M < 1 := (div_lt_one hQm1_pos).mpr (by linarith)
  have hq0_pos : 0 < q0Param Q M := q0Param_pos hQ2 hM0 hM1
  -- `q0Param Q M = (1 - M) / (Q * ZVal G s') ≤ 1 / (Q * UParam m s')`
  have hden : 1 + ((Q : ℝ) - 1) * M = (Q : ℝ) * ZVal G s' := by
    simp only [M]
    field_simp [hQm1_pos.ne']
    ring
  have hZ_ge_U : UParam m s' ≤ ZVal G s' := by
    rw [lemma1_walsh_Z G (show 1 + s' ≠ 0 by linarith)]
    have hE := EsVal_nonneg G hs'0.le
    have hU : 0 < UParam m s' := by unfold UParam; positivity
    nlinarith
  have hQU_pos : 0 < (Q : ℝ) * UParam m s' := mul_pos (by linarith) (by unfold UParam; positivity)
  have hq0_le : q0Param Q M ≤ ((Q : ℝ) * UParam m s')⁻¹ := by
    rw [q0Param, Ztilde_M_eq_Z hQ2, ← one_div]
    calc (1 - M) / ((Q : ℝ) * ZVal G s')
        ≤ 1 / ((Q : ℝ) * ZVal G s') :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ 1 / ((Q : ℝ) * UParam m s') :=
          one_div_le_one_div_of_le hQU_pos (mul_le_mul_of_nonneg_left hZ_ge_U (by linarith))
  exact ⟨hM0, hM1, hq0_pos, hq0_le⟩

/-- Upper bound on `log₂(chernoffSum)` at `s_opt` from Lemma 2. -/
lemma chernoffSum_upper_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g : ℕ} (hm : 1 ≤ m) (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) {δ s' : ℝ} (hs'0 : 0 < s') (hs'1 : s' < 1)
    (hM_pos : 0 < ((Fintype.card F : ℝ) * ZVal G s' - 1) / ((Fintype.card F : ℝ) - 1))
    (hM_lt1 : ((Fintype.card F : ℝ) * ZVal G s' - 1) / ((Fintype.card F : ℝ) - 1) < 1)
    {R_up : ℝ} (hR_pos : 0 < R_up)
    (hR_ge : 1 + (Fintype.card F : ℝ) ^ g *
      binTailGt n (q0Param (Fintype.card F)
        (((Fintype.card F : ℝ) * ZVal G s' - 1) / ((Fintype.card F : ℝ) - 1))) (K - g) ≤ R_up) :
    let N : ℝ := (n : ℝ) * (m : ℝ)
    log2 (chernoffSum iso G C δ s') / N ≤
      (k : ℝ) / (m : ℝ) * ((K : ℝ) / (n : ℝ)) + Bdelta δ s' +
        log2 (1 + EsVal G s') / (m : ℝ) + log2 R_up / N := by
  intro N
  have hQ_eq : Fintype.card F = 2 ^ k := by
    rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hQ2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by have := C.hmu_lt; omega
    positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hN_pos : 0 < N := mul_pos hn_pos hm_pos
  have hz0 : 0 < zParam s' := div_pos (by linarith) (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M := ((Fintype.card F : ℝ) * ZVal G s' - 1) / ((Fintype.card F : ℝ) - 1)
  have hZtM : Ztilde (Fintype.card F) M = ZVal G s' := Ztilde_M_eq_Z hQ2 (ZVal G s')
  have hL2 := (lemma2_outer_count C hM_pos hM_lt1 (j₁ := 0) (Nat.zero_le _)).2
  rw [hZtM] at hL2
  have hZ_pos : 0 < ZVal G s' := by rw [← hZtM]; exact Ztilde_pos hQ2 hM_pos hM_lt1
  have hden_pos : 0 < (Fintype.card F : ℝ) ^ K * (ZVal G s') ^ n := by positivity
  have hsum_le : ∑ f ∈ Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0), M ^ hammingWt f ≤
      R_up * ((Fintype.card F : ℝ) ^ K * (ZVal G s') ^ n) :=
    (div_le_iff₀ hden_pos).mp (le_trans hL2 hR_ge)
  have hSum_le : chernoffSum iso G C δ s' ≤
      R_up * ((zParam s') ^ (-(δ * N)) * ((Fintype.card F : ℝ) ^ K * (ZVal G s') ^ n)) := by
    rw [chernoffSum_eq_outer_sum iso G C δ hs'0 hs'1]
    have h1 := mul_le_mul_of_nonneg_left hsum_le (Real.rpow_pos_of_pos hz0 (-(δ * N))).le
    linarith
  have hSum_pos : 0 < chernoffSum iso G C δ s' := by
    rw [chernoffSum_eq_outer_sum iso G C δ hs'0 hs'1]
    have hnz_ne : (Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0)).Nonempty := by
      have hcard : Fintype.card C.code = (Fintype.card F) ^ K := by
        rw [Module.card_eq_pow_finrank (K := F), C.finrank_eq]
      have hgt1 : 1 < Fintype.card C.code := by
        rw [hcard]
        exact lt_of_lt_of_le (by norm_num) (le_trans hQ2 (Nat.le_self_pow (by have := C.hK_pos; omega) _))
      obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card hgt1 (0 : C.code)
      exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, fun h0 => hx (Subtype.ext h0)⟩⟩
    exact mul_pos (Real.rpow_pos_of_pos hz0 _) (Finset.sum_pos (fun f _ => pow_pos hM_pos _) hnz_ne)
  have hlog_le : log2 (chernoffSum iso G C δ s') ≤
      log2 (R_up * ((zParam s') ^ (-(δ * N)) * ((Fintype.card F : ℝ) ^ K * (ZVal G s') ^ n))) := by
    rw [log2, log2]
    exact div_le_div_of_nonneg_right (Real.log_le_log hSum_pos hSum_le) hlog2.le
  have hwalsh := lemma1_walsh_Z G (show 1 + s' ≠ 0 by linarith)
  have hE_nn : 0 ≤ EsVal G s' := EsVal_nonneg G hs'0.le
  have hlog_exp : log2 (R_up * ((zParam s') ^ (-(δ * N)) * ((Fintype.card F : ℝ) ^ K * (ZVal G s') ^ n))) / N =
      (k : ℝ) / (m : ℝ) * ((K : ℝ) / (n : ℝ)) + Bdelta δ s' +
      log2 (1 + EsVal G s') / (m : ℝ) + log2 R_up / N := by
    have hlogQ : log2 (Fintype.card F : ℝ) = (k : ℝ) := by
      rw [hQ_eq, Nat.cast_pow, Nat.cast_ofNat, log2, Real.log_pow, mul_div_cancel_right₀ _ hlog2.ne']
    have hlogU : log2 (UParam m s') = -(m : ℝ) * log2 (1 + s') := by
      rw [UParam, log2, log2, Real.log_inv, Real.log_pow]; ring
    have hlogZ : log2 (ZVal G s') = -(m : ℝ) * log2 (1 + s') + log2 (1 + EsVal G s') := by
      rw [hwalsh, log2, Real.log_mul (by rw [UParam]; positivity) (by linarith), add_div]
      change log2 (UParam m s') + log2 (1 + EsVal G s') = _
      rw [hlogU]
    have hlogz : log2 (zParam s') = log2 (1 - s') - log2 (1 + s') := by
      rw [zParam, log2, log2, log2, Real.log_div (by linarith) (by linarith), sub_div]
    have hlog_all : log2 (R_up * ((zParam s') ^ (-(δ * N)) * ((Fintype.card F : ℝ) ^ K * (ZVal G s') ^ n))) =
        log2 R_up + (-(δ * N)) * log2 (zParam s') +
        (K : ℝ) * log2 (Fintype.card F : ℝ) + (n : ℝ) * log2 (ZVal G s') := by
      rw [log2, Real.log_mul hR_pos.ne' (by positivity),
        Real.log_mul (Real.rpow_pos_of_pos hz0 _).ne' (by positivity),
        Real.log_mul (by positivity) (pow_pos hZ_pos n).ne',
        Real.log_rpow hz0, Real.log_pow, Real.log_pow]
      simp only [log2]; ring
    rw [hlog_all, hlogQ, hlogZ, hlogz, Bdelta]
    simp only [N]
    field_simp [hn_pos.ne', hm_pos.ne']
    ring
  rw [← hlog_exp]
  exact div_le_div_of_nonneg_right hlog_le hN_pos.le

set_option maxHeartbeats 400000 in
/-- Shared `AbstractAGTower` instantiation of `theorem4_three_region_converse`:
    given fixed inner parameters and uniform collision / curvature / tail-contraction bounds,
    for all sufficiently large tower levels `i`, every AG code `C` at level `i` and every
    injective inner map `G` satisfy `chernoffSum iso G C δ s' ≥ 2^(γ_gap * N / 2)` for all
    `s' ∈ [0, 1)`. -/
theorem agTower_converse_three_region {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m : ℕ} (hm : 1 ≤ m) (iso : F ≃+ (Fin k → ZMod 2)) (tower : AbstractAGTower F)
    {δ s_lo s_hi γ_gap u qbar : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hγ_pos : 0 < γ_gap)
    (hslo0 : 0 < s_lo) (hslo_lt : s_lo < 1 - 2 * δ)
    (hshi_gt : 1 - 2 * δ < s_hi) (hshi1 : s_hi < 1)
    (hu0 : 0 < u) (hu1 : u < 1)
    (hγ_half : (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹ < u / 2)
    (hqbar0 : 0 < qbar) (hqbar_lt : qbar < u / 2)
    (hqbar_ge : ((Fintype.card F : ℝ) * UParam m s_hi)⁻¹ ≤ qbar)
    (hcontract :
      let γ := (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹
      (Fintype.card F : ℝ) ^ γ * (Real.exp 1 * qbar / (u - γ)) ^ (u - γ) < 1)
    (hrate : -γ_gap ≤ (k : ℝ) / (m : ℝ) * u + Bdelta δ (1 - 2 * δ))
    (hzero_rate : γ_gap / 2 < (k : ℝ) / (m : ℝ) * u)
    (hB_left : ∀ s' : ℝ, 0 < s' → s' ≤ s_lo → 2 * γ_gap ≤ Bdelta δ s' - Bdelta δ (1 - 2 * δ))
    (hB_hi : 2 * γ_gap ≤ Bdelta δ s_hi - Bdelta δ (1 - 2 * δ))
    (hcoll_mid : ∀ (G : Matrix (Fin k) (Fin m) (ZMod 2)),
      Function.Injective (innerEncode G) →
      ∀ s' : ℝ, s_lo ≤ s' → s' ≤ s_hi → 2 * γ_gap ≤ log2 (1 + EsVal G s') / (m : ℝ)) :
    ∀ᶠ i in atTop,
      let n := tower.n i
      let K := ⌊u * (n : ℝ)⌋₊
      ∀ (C : AbstractAGCode F n K (tower.g i)) (G : Matrix (Fin k) (Fin m) (ZMod 2)),
        Function.Injective (innerEncode G) →
        ∀ s' : ℝ, 0 ≤ s' → s' < 1 →
          (2 : ℝ) ^ (γ_gap * ((n : ℝ) * (m : ℝ)) / 2) ≤ chernoffSum iso G C δ s' := by
  let Q := Fintype.card F
  let γ := (Real.sqrt (Q : ℝ) - 1)⁻¹
  have hQ_eq : Q = 2 ^ k := by
    simp only [Q]
    rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card
  have hQ2R : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqbar1 : qbar < 1 := by linarith
  have hγ_u : γ < u := by linarith
  -- 1. `K / n → u`, `g / n → γ < u / 2`
  have hKn : Tendsto (fun i => (⌊u * (tower.n i : ℝ)⌋₊ : ℝ) / (tower.n i : ℝ)) atTop (𝓝 u) :=
    agTower_floorDimension_tendsto tower hu0.le
  have hgn : Tendsto (fun i => (tower.g i : ℝ) / (tower.n i : ℝ)) atTop (𝓝 γ) := tower.g_ratio
  have hg_ev : ∀ᶠ i in atTop, tower.g i ≤ (⌊u * (tower.n i : ℝ)⌋₊ + 1) / 2 := by
    have hdiff : Tendsto (fun i => (⌊u * (tower.n i : ℝ)⌋₊ : ℝ) / (tower.n i : ℝ) / 2 -
        (tower.g i : ℝ) / (tower.n i : ℝ)) atTop (𝓝 (u / 2 - γ)) :=
      (hKn.div_const 2).sub hgn
    filter_upwards [(tendsto_order.1 hdiff).1 0 (sub_pos.mpr hγ_half),
      tower.n_tendsto.eventually_gt_atTop 0] with i hi hni
    have h1 : (tower.g i : ℝ) < (⌊u * (tower.n i : ℝ)⌋₊ : ℝ) / 2 := by
      have : (tower.g i : ℝ) / (tower.n i : ℝ) < (⌊u * (tower.n i : ℝ)⌋₊ : ℝ) / (tower.n i : ℝ) / 2 := by
        linarith
      rw [div_div, div_lt_div_iff₀ hni (mul_pos hni two_pos)] at this
      nlinarith
    have h2 : 2 * tower.g i < ⌊u * (tower.n i : ℝ)⌋₊ := by
      exact_mod_cast (by linarith : (2 * tower.g i : ℝ) < (⌊u * (tower.n i : ℝ)⌋₊ : ℝ))
    omega
  -- 2. Rate offset `hrate_low`
  have hrate_ev : ∀ᶠ i in atTop,
      -γ_gap - γ_gap / 4 ≤
        (k : ℝ) / (m : ℝ) * ((⌊u * (tower.n i : ℝ)⌋₊ : ℝ) / (tower.n i : ℝ)) +
          Bdelta δ (1 - 2 * δ) := by
    have hlim : Tendsto (fun i => (k : ℝ) / (m : ℝ) * ((⌊u * (tower.n i : ℝ)⌋₊ : ℝ) / (tower.n i : ℝ)) +
        Bdelta δ (1 - 2 * δ)) atTop (𝓝 ((k : ℝ) / (m : ℝ) * u + Bdelta δ (1 - 2 * δ))) :=
      (hKn.const_mul ((k : ℝ) / (m : ℝ))).add_const _
    filter_upwards [(tendsto_order.1 hlim).1 (-γ_gap - γ_gap / 4) (by linarith)] with i hi
    exact hi.le
  -- 3. `c_low = 1/2` error bound `-(γ_gap / 4) ≤ log2 (1/2) / N` and `1 / N ≤ γ_gap / 2`
  have hN_ev : ∀ᶠ i in atTop,
      -(γ_gap / 4) ≤ log2 (1 / 2 : ℝ) / ((tower.n i : ℝ) * (m : ℝ)) ∧
      log2 (2 : ℝ) / ((tower.n i : ℝ) * (m : ℝ)) ≤ γ_gap / 2 := by
    have hlog_half : log2 (1 / 2 : ℝ) = -1 := by
      rw [log2, one_div, Real.log_inv, neg_div, div_self hlog2.ne']
    have hlog_two : log2 (2 : ℝ) = 1 := by rw [log2, div_self hlog2.ne']
    filter_upwards [tower.n_tendsto.eventually_gt_atTop (4 / (γ_gap * (m : ℝ)))] with i hni
    have hni_pos : 0 < (tower.n i : ℝ) := lt_trans (by positivity) hni
    have hNm_gt : 4 / γ_gap < (tower.n i : ℝ) * (m : ℝ) := by
      have h1 := (div_lt_iff₀ (mul_pos hγ_pos hm_pos)).mp hni
      exact (div_lt_iff₀ hγ_pos).mpr (by linarith)
    rw [hlog_half, hlog_two]
    constructor
    · rw [neg_div, neg_le_neg_iff, div_le_iff₀ (mul_pos hni_pos hm_pos)]
      have := (div_lt_iff₀ hγ_pos).mp hNm_gt
      linarith
    · rw [div_le_iff₀ (mul_pos hni_pos hm_pos)]
      have := (div_lt_iff₀ hγ_pos).mp hNm_gt
      linarith
  -- 4. `Q^g * binTailGt n qbar (K - g) → 0`, so eventually `≤ 1`
  have htail_gt_ev : ∀ᶠ i in atTop,
      (Q : ℝ) ^ tower.g i * binTailGt (tower.n i) qbar (⌊u * (tower.n i : ℝ)⌋₊ - tower.g i) ≤ 1 := by
    have hlim := agTower_genusWeighted_tail_tendsto tower hu0.le hu1 hγ_u hqbar0 hqbar1 hcontract
    filter_upwards [(tendsto_order.1 hlim).2 1 zero_lt_one] with i hi
    exact hi.le
  -- 5. `(1 - (Q^(K/2))⁻¹) * binTailLe n qbar (K/2) ≥ 1/2` eventually
  have hclow_ev : ∀ᶠ i in atTop,
      (1 / 2 : ℝ) ≤ (1 - ((Q : ℝ) ^ ((⌊u * (tower.n i : ℝ)⌋₊ : ℝ) / 2))⁻¹) *
        binTailLe (tower.n i) qbar (⌊u * (tower.n i : ℝ)⌋₊ / 2) := by
    have hgap_q : 0 < u / 2 - qbar := sub_pos.mpr hqbar_lt
    -- `K / 2 ≥ (u / 2 + qbar) / 2 * n` eventually
    have hK2_lim : Tendsto (fun i => ((⌊u * (tower.n i : ℝ)⌋₊ / 2 : ℕ) : ℝ) / (tower.n i : ℝ))
        atTop (𝓝 (u / 2)) := by
      have hfloor2 : Tendsto (fun i => (⌊u * (tower.n i : ℝ)⌋₊ : ℝ) / (tower.n i : ℝ) / 2)
          atTop (𝓝 (u / 2)) := hKn.div_const 2
      have hinv : Tendsto (fun i => (tower.n i : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tower.n_tendsto
      have hlo : Tendsto (fun i => (⌊u * (tower.n i : ℝ)⌋₊ : ℝ) / (tower.n i : ℝ) / 2 -
          (tower.n i : ℝ)⁻¹) atTop (𝓝 (u / 2)) := by
        simpa only [sub_zero] using hfloor2.sub hinv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hfloor2 ?_ ?_
      · filter_upwards [tower.n_tendsto.eventually_gt_atTop 0] with i hni
        have hnat : ⌊u * (tower.n i : ℝ)⌋₊ ≤ 2 * (⌊u * (tower.n i : ℝ)⌋₊ / 2) + 1 := by omega
        have hR : (⌊u * (tower.n i : ℝ)⌋₊ : ℝ) ≤ 2 * ((⌊u * (tower.n i : ℝ)⌋₊ / 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast hnat
        rw [div_div, sub_le_iff_le_add, div_le_iff₀ (mul_pos hni two_pos)]
        have : (((⌊u * (tower.n i : ℝ)⌋₊ / 2 : ℕ) : ℝ) / (tower.n i : ℝ) + (tower.n i : ℝ)⁻¹) *
            ((tower.n i : ℝ) * 2) = 2 * ((⌊u * (tower.n i : ℝ)⌋₊ / 2 : ℕ) : ℝ) + 2 := by
          field_simp [hni.ne']
        linarith
      · filter_upwards [tower.n_tendsto.eventually_gt_atTop 0] with i hni
        have hnat : 2 * (⌊u * (tower.n i : ℝ)⌋₊ / 2) ≤ ⌊u * (tower.n i : ℝ)⌋₊ := by omega
        have hR : 2 * ((⌊u * (tower.n i : ℝ)⌋₊ / 2 : ℕ) : ℝ) ≤ (⌊u * (tower.n i : ℝ)⌋₊ : ℝ) := by
          exact_mod_cast hnat
        rw [div_div, div_le_div_iff₀ hni (mul_pos hni two_pos)]
        nlinarith
    have hK_top : Tendsto (fun i => (⌊u * (tower.n i : ℝ)⌋₊ : ℝ)) atTop atTop := by
      have hmul := Tendsto.atTop_mul_const hu0 tower.n_tendsto
      refine tendsto_atTop_mono' atTop ?_ (hmul.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
      filter_upwards with i
      have := Nat.lt_floor_add_one (u * (tower.n i : ℝ))
      linarith
    set d := (u / 2 - qbar) / 2
    have hd_pos : 0 < d := by positivity
    filter_upwards [(tendsto_order.1 hK2_lim).1 (qbar + d) (by dsimp [d]; linarith),
      hK_top.eventually_ge_atTop 4,
      tower.n_tendsto.eventually_gt_atTop (4 * qbar * (1 - qbar) / d ^ 2)] with i hK2 hK4 hni_big
    have hni_pos : 0 < (tower.n i : ℝ) :=
      lt_of_le_of_lt (div_nonneg (by nlinarith) (sq_nonneg d)) hni_big
    -- Factor 1: `1 - (Q^(K/2))⁻¹ ≥ 3/4` since `Q ≥ 2` and `K ≥ 4` (`2^2 = 4`)
    have hfac1 : (3 / 4 : ℝ) ≤ 1 - ((Q : ℝ) ^ ((⌊u * (tower.n i : ℝ)⌋₊ : ℝ) / 2))⁻¹ := by
      have hQpow : (4 : ℝ) ≤ (Q : ℝ) ^ ((⌊u * (tower.n i : ℝ)⌋₊ : ℝ) / 2) := by
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          _ ≤ (Q : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hQ2R (by norm_num)
          _ ≤ (Q : ℝ) ^ ((⌊u * (tower.n i : ℝ)⌋₊ : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hinv : ((Q : ℝ) ^ ((⌊u * (tower.n i : ℝ)⌋₊ : ℝ) / 2))⁻¹ ≤ 1 / 4 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hQpow
      linarith
    -- Factor 2: `binTailLe n qbar (K/2) ≥ 3/4` via Chebyshev
    have hfac2 : (3 / 4 : ℝ) ≤ binTailLe (tower.n i) qbar (⌊u * (tower.n i : ℝ)⌋₊ / 2) := by
      have hdiff_ge : d * (tower.n i : ℝ) ≤
          ((⌊u * (tower.n i : ℝ)⌋₊ / 2 : ℕ) : ℝ) + 1 - (tower.n i : ℝ) * qbar := by
        have h1 : (qbar + d) * (tower.n i : ℝ) < ((⌊u * (tower.n i : ℝ)⌋₊ / 2 : ℕ) : ℝ) :=
          (lt_div_iff₀ hni_pos).mp hK2
        linarith
      have hlt_mean : (tower.n i : ℝ) * qbar < ((⌊u * (tower.n i : ℝ)⌋₊ / 2 : ℕ) : ℝ) + 1 := by
        nlinarith [mul_pos hd_pos hni_pos]
      have hcheb := binTailGt_chebyshev_upper hqbar0.le hqbar1.le hlt_mean
      have hcheb_le : (tower.n i : ℝ) * qbar * (1 - qbar) /
          (((⌊u * (tower.n i : ℝ)⌋₊ / 2 : ℕ) : ℝ) + 1 - (tower.n i : ℝ) * qbar) ^ 2 ≤ 1 / 4 := by
        have hsq : (d * (tower.n i : ℝ)) ^ 2 ≤
            (((⌊u * (tower.n i : ℝ)⌋₊ / 2 : ℕ) : ℝ) + 1 - (tower.n i : ℝ) * qbar) ^ 2 :=
          pow_le_pow_left₀ (mul_pos hd_pos hni_pos).le hdiff_ge 2
        calc (tower.n i : ℝ) * qbar * (1 - qbar) /
              (((⌊u * (tower.n i : ℝ)⌋₊ / 2 : ℕ) : ℝ) + 1 - (tower.n i : ℝ) * qbar) ^ 2
            ≤ (tower.n i : ℝ) * qbar * (1 - qbar) / (d * (tower.n i : ℝ)) ^ 2 :=
              div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hni_pos.le hqbar0.le) (by linarith only [hqbar1]))
                (sq_pos_of_pos (mul_pos hd_pos hni_pos)) hsq
          _ = qbar * (1 - qbar) / (d ^ 2 * (tower.n i : ℝ)) := by
              field_simp [hni_pos.ne', hd_pos.ne']
          _ ≤ 1 / 4 := by
              rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hd_pos) hni_pos) (by norm_num)]
              have := (div_lt_iff₀ (sq_pos_of_pos hd_pos)).mp hni_big
              linarith
      have hsum1 := binTailLe_add_binTailGt_eq_one (tower.n i) qbar (⌊u * (tower.n i : ℝ)⌋₊ / 2)
      linarith
    nlinarith
  -- 6. `hzero_ge`: `2^(γ_gap * N / 2) ≤ Q^K - 1` eventually
  have hzero_ev : ∀ᶠ i in atTop,
      (2 : ℝ) ^ (γ_gap * ((tower.n i : ℝ) * (m : ℝ)) / 2) ≤
        (Q : ℝ) ^ ⌊u * (tower.n i : ℝ)⌋₊ - 1 := by
    set δ₀ := ((k : ℝ) / (m : ℝ) * u - γ_gap / 2) / 2
    have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; linarith
    have hlim : Tendsto (fun i => (k : ℝ) / (m : ℝ) * ((⌊u * (tower.n i : ℝ)⌋₊ : ℝ) / (tower.n i : ℝ)))
        atTop (𝓝 ((k : ℝ) / (m : ℝ) * u)) := hKn.const_mul _
    filter_upwards [(tendsto_order.1 hlim).1 (γ_gap / 2 + δ₀) (by dsimp [δ₀]; linarith),
      tower.n_tendsto.eventually_gt_atTop (1 / (δ₀ * (m : ℝ)))] with i hrate_i hni
    have hni_pos : 0 < (tower.n i : ℝ) := lt_trans (by positivity) hni
    have hNm_pos : 0 < (tower.n i : ℝ) * (m : ℝ) := mul_pos hni_pos hm_pos
    have hexp_ge : γ_gap * ((tower.n i : ℝ) * (m : ℝ)) / 2 + 1 ≤
        (k : ℝ) * (⌊u * (tower.n i : ℝ)⌋₊ : ℝ) := by
      have h1 : (γ_gap / 2 + δ₀) * ((tower.n i : ℝ) * (m : ℝ)) ≤
          (k : ℝ) * (⌊u * (tower.n i : ℝ)⌋₊ : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hrate_i.le hNm_pos.le
        have heq : (k : ℝ) / (m : ℝ) * ((⌊u * (tower.n i : ℝ)⌋₊ : ℝ) / (tower.n i : ℝ)) *
            ((tower.n i : ℝ) * (m : ℝ)) = (k : ℝ) * (⌊u * (tower.n i : ℝ)⌋₊ : ℝ) := by
          field_simp [hni_pos.ne', hm_pos.ne']
        linarith only [hmul, heq]
      have h2 : 1 ≤ δ₀ * ((tower.n i : ℝ) * (m : ℝ)) := by
        have hlt := (div_lt_iff₀ (mul_pos hδ₀_pos hm_pos)).mp hni
        linarith only [hlt]
      linarith only [h1, h2]
    have hQK_eq : (Q : ℝ) ^ ⌊u * (tower.n i : ℝ)⌋₊ =
        (2 : ℝ) ^ ((k : ℝ) * (⌊u * (tower.n i : ℝ)⌋₊ : ℝ)) := by
      rw [hQ_eq, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← Real.rpow_natCast, Nat.cast_mul]
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (γ_gap * ((tower.n i : ℝ) * (m : ℝ)) / 2) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    rw [hQK_eq]
    calc (2 : ℝ) ^ (γ_gap * ((tower.n i : ℝ) * (m : ℝ)) / 2)
        ≤ 2 * (2 : ℝ) ^ (γ_gap * ((tower.n i : ℝ) * (m : ℝ)) / 2) - 1 := by linarith
      _ = (2 : ℝ) ^ (γ_gap * ((tower.n i : ℝ) * (m : ℝ)) / 2 + 1) - 1 := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
      _ ≤ (2 : ℝ) ^ ((k : ℝ) * (⌊u * (tower.n i : ℝ)⌋₊ : ℝ)) - 1 :=
          sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge) 1
  -- Combine all eventual properties and invoke `theorem4_three_region_converse`
  filter_upwards [hg_ev, hrate_ev, hN_ev, htail_gt_ev, hclow_ev, hzero_ev]
    with i hg_i hrate_i hN_i htail_i hclow_i hzero_i
  intro n K C G hInj
  -- Uniform `M(s') ∈ (0, 1)` and `q0(M(s')) ≤ qbar` for `s' ∈ (0, s_hi]`
  have hMq : ∀ s' : ℝ, 0 < s' → s' ≤ s_hi →
      0 < ((Q : ℝ) * ZVal G s' - 1) / ((Q : ℝ) - 1) ∧
      ((Q : ℝ) * ZVal G s' - 1) / ((Q : ℝ) - 1) < 1 ∧
      0 < q0Param Q (((Q : ℝ) * ZVal G s' - 1) / ((Q : ℝ) - 1)) ∧
      q0Param Q (((Q : ℝ) * ZVal G s' - 1) / ((Q : ℝ) - 1)) ≤ qbar := by
    intro s' hs'0 hs'hi
    obtain ⟨hM0, hM1, hq0, hqU⟩ := injective_M_and_q0_bounds iso G hInj hs'0 (lt_of_le_of_lt hs'hi hshi1)
    have hU_mono : UParam m s_hi ≤ UParam m s' := by
      unfold UParam
      have h1 : 0 < 1 + s' := by linarith
      exact inv_anti₀ (pow_pos h1 m) (pow_le_pow_left₀ h1.le (by linarith) m)
    have hQU_le : ((Q : ℝ) * UParam m s')⁻¹ ≤ ((Q : ℝ) * UParam m s_hi)⁻¹ :=
      inv_anti₀ (mul_pos (by linarith) (by unfold UParam; exact inv_pos.mpr (pow_pos (by linarith) m)))
        (mul_le_mul_of_nonneg_left hU_mono (by linarith))
    exact ⟨hM0, hM1, hq0, (hqU.trans hQU_le).trans hqbar_ge⟩
  -- `hM_range` using `binTailLe_antitone`
  have hM_range : ∀ s' : ℝ, 0 < s' → s' ≤ s_hi →
      0 < ((Q : ℝ) * ZVal G s' - 1) / ((Q : ℝ) - 1) ∧
      ((Q : ℝ) * ZVal G s' - 1) / ((Q : ℝ) - 1) < 1 ∧
      (1 / 2 : ℝ) ≤ (1 - ((Q : ℝ) ^ ((K : ℝ) / 2))⁻¹) *
        binTailLe n (q0Param Q (((Q : ℝ) * ZVal G s' - 1) / ((Q : ℝ) - 1))) (K / 2) := by
    intro s' hs'0 hs'hi
    obtain ⟨hM0, hM1, hq0, hqle⟩ := hMq s' hs'0 hs'hi
    refine ⟨hM0, hM1, ?_⟩
    have hanti := binTailLe_antitone n (K / 2) hq0.le hqle hqbar1.le
    have hfac_nn : 0 ≤ 1 - ((Q : ℝ) ^ ((K : ℝ) / 2))⁻¹ := by
      have h1 : (1 : ℝ) ≤ (Q : ℝ) ^ ((K : ℝ) / 2) := Real.one_le_rpow (by linarith) (by positivity)
      have h2 : ((Q : ℝ) ^ ((K : ℝ) / 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      linarith
    exact hclow_i.trans (mul_le_mul_of_nonneg_left hanti hfac_nn)
  -- `hupper_opt` at `s_opt = 1 - 2δ` using `chernoffSum_upper_bound` and `binTailGt_monotone`
  have hsopt0 : 0 < 1 - 2 * δ := by linarith
  have hsopt1 : 1 - 2 * δ < 1 := by linarith
  obtain ⟨hM0_opt, hM1_opt, hq0_opt, hqle_opt⟩ := hMq (1 - 2 * δ) hsopt0 hshi_gt.le
  have hR_ge : 1 + (Q : ℝ) ^ tower.g i *
      binTailGt n (q0Param Q (((Q : ℝ) * ZVal G (1 - 2 * δ) - 1) / ((Q : ℝ) - 1))) (K - tower.g i) ≤ 2 := by
    have hmono := binTailGt_monotone n (K - tower.g i) hq0_opt.le hqle_opt hqbar1.le
    have h1 := mul_le_mul_of_nonneg_left hmono (pow_nonneg (by linarith : (0 : ℝ) ≤ Q) (tower.g i))
    linarith
  have hup := chernoffSum_upper_bound (δ := δ) hm iso G C hsopt0 hsopt1 hM0_opt hM1_opt (by norm_num : (0 : ℝ) < 2) hR_ge
  have hupper_opt : log2 (chernoffSum iso G C δ (1 - 2 * δ)) / ((n : ℝ) * (m : ℝ)) ≤
      (k : ℝ) / (m : ℝ) * ((K : ℝ) / (n : ℝ)) + Bdelta δ (1 - 2 * δ) +
        log2 (1 + EsVal G (1 - 2 * δ)) / (m : ℝ) + γ_gap / 2 := by
    linarith [hup, hN_i.2]
  exact theorem4_three_region_converse hm iso G C hg_i hδ0 hδ1 hγ_pos hslo0 hslo_lt hshi_gt hshi1
    hrate_i hupper_opt (by norm_num : (0 : ℝ) < 1 / 2) hN_i.1 hM_range hB_left hB_hi
    (hcoll_mid G hInj) hzero_i

end

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``injective_M_and_q0_bounds, ``chernoffSum_upper_bound,
      ``agTower_converse_three_region] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
