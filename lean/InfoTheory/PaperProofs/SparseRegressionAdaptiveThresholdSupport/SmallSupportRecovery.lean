import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.SmallSupport

/-! Theorem 3(a): exact recovery by the enumeration algorithm. -/

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped Topology ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

open InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

variable {n p : ℕ}

theorem residual_empty (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) : screeningResidual X y ∅ = y := by
  have h : regressionIndicator (∅ : Finset (Fin p)) = 0 := by funext j; simp [regressionIndicator]
  rw [screeningResidual_eq, h]
  unfold designApply
  simp

/-- The candidate list is the first screen at the lower level `b - 2v`. -/
theorem candidateList_eq_screen (k : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) {y : Obs n} (hy : y ≠ 0) :
    candidateList k X y = screeningStep X y (parB p k - 2 * parV p k) univ ∅ := by
  ext j
  rw [mem_screeningStep, residual_empty]
  simp [candidateList, hy]

/-- The numerical conditions used at a fixed large `p`. -/
structure SmallConditions (p k : ℕ) (σ : ℝ) : Prop where
  k_ge : 64 ≤ k
  k_le : k ≤ p
  L_ge : 40000 ≤ parL p k
  v_ge : 1000 ≤ parV p k
  σ_nonneg : 0 ≤ σ
  σ_small : σ * parB p k ≤ 1/100
  shift : 6 * parEll p k / parB p k ≤ 1
  ell_nonneg : 0 ≤ parEll p k

namespace SmallConditions
variable {k : ℕ} {σ : ℝ} (H : SmallConditions p k σ)
include H

theorem basics : parB p k = √2 * √(parL p k) ∧ parV p k * √(k:ℝ) = √(parL p k) ∧ 8 ≤ √(k:ℝ) ∧
    200 ≤ √(parL p k) ∧ 8 * parV p k ≤ √(parL p k) ∧ (1.41:ℝ) ≤ √2 ∧ √2 ≤ 1.42 := by
  have hL0 : 0 < parL p k := by linarith [H.L_ge]
  have hkR : (64:ℝ) ≤ k := by exact_mod_cast H.k_ge
  have hsk : 8 ≤ √(k:ℝ) := le_sqrt_of_sq_le (by linarith)
  have hv : parV p k * √(k:ℝ) = √(parL p k) := by
    unfold parV; rw [sqrt_div hL0.le, div_mul_cancel₀ _ (by linarith)]
  have hv0 : 0 ≤ parV p k := by linarith [H.v_ge]
  refine ⟨by unfold parB; rw [sqrt_mul two_pos.le], hv, hsk, le_sqrt_of_sq_le (by linarith [H.L_ge]), ?_,
    le_sqrt_of_sq_le (by norm_num), by rw [sqrt_le_left (by norm_num)]; norm_num⟩
  rw [← hv]; nlinarith

theorem two_v_le : 2 * parV p k ≤ parB p k := by
  obtain ⟨h1, -, -, h4, h5, h6, -⟩ := H.basics
  rw [h1]; nlinarith

/-- `k(L+1) ≤ n`, `b - v ≤ μ ≤ b`. -/
theorem sample : (k:ℝ) * (parL p k + 1) ≤ smallSampleSize p k ∧
    parB p k - parV p k ≤ parMu (smallSampleSize p k) k ∧ parMu (smallSampleSize p k) k ≤ parB p k := by
  obtain ⟨h1, -, -, h4, h5, h6, -⟩ := H.basics
  have hkR : (64:ℝ) ≤ k := by exact_mod_cast H.k_ge
  have hk0 : (0:ℝ) < k := by linarith
  have hL0 : 0 < parL p k := by linarith [H.L_ge]
  have hsq := mul_self_sqrt hL0.le
  have hv0 : 1000 ≤ parV p k := H.v_ge
  have hbv : 1.28 * √(parL p k) ≤ parB p k - parV p k := by rw [h1]; nlinarith
  have hbv0 : 0 ≤ parB p k - parV p k := by linarith
  have hn1 : (k:ℝ) * (parB p k - parV p k)^2 ≤ smallSampleSize p k := Nat.le_ceil _
  have hn2 : (smallSampleSize p k : ℝ) < k * (parB p k - parV p k)^2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hsq2 : 1.6 * parL p k ≤ (parB p k - parV p k)^2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hk0.le) hn1
    linarith [H.L_ge]
  · refine le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hk0]; linarith
  · have hb0 : 0 ≤ parB p k := sqrt_nonneg _
    refine sqrt_le_iff.mpr ⟨hb0, ?_⟩
    rw [div_le_iff₀ hk0]
    have h7 := H.two_v_le
    have h8 : (parB p k - parV p k)^2 + 1 ≤ parB p k^2 := by nlinarith
    nlinarith

theorem radii : gramDelta (smallSampleSize p k) k k ≤ 100/√(parL p k) ∧ gramDelta (smallSampleSize p k) k p ≤ 100 := by
  have hL0 : 0 < parL p k := by linarith [H.L_ge]
  have hk : 0 < k := by have := H.k_ge; omega
  exact ⟨gramDelta_self_le hk hL0 H.sample.1, gramDelta_full_le hk H.k_le H.sample.1 hL0⟩

theorem n_pos : 0 < smallSampleSize p k := by
  have hkR : (64:ℝ) ≤ k := by exact_mod_cast H.k_ge
  have h : (0:ℝ) < smallSampleSize p k := lt_of_lt_of_le (mul_pos (by linarith) (by linarith [H.L_ge])) H.sample.1
  exact_mod_cast h

/-- The interference bound without false selections. -/
theorem interference : parMu (smallSampleSize p k) k * (gramDelta (smallSampleSize p k) k k * √(k:ℝ) +
      gramDelta (smallSampleSize p k) k p * √((0:ℕ):ℝ) +
      2*σ*√(1 + gramDelta (smallSampleSize p k) k p)) ≤ 102 * √(k:ℝ) := by
  have hn0 : (0:ℝ) < smallSampleSize p k := by exact_mod_cast H.n_pos
  have hk : 0 < k := by have := H.k_ge; omega
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, -, hsk, -⟩ := H.basics
  have hμδ : parMu (smallSampleSize p k) k * gramDelta (smallSampleSize p k) k k = 100 := by
    have h1 : entropyScale k k = k := by unfold entropyScale; rw [log_e_div hk hk]; ring
    unfold parMu gramDelta
    rw [h1]
    calc _ = 100 * √((smallSampleSize p k:ℝ)/k * (k/smallSampleSize p k)) := by
          rw [sqrt_mul (by positivity)]; ring
      _ = _ := by rw [div_mul_div_cancel₀ hkR.ne', div_self hn0.ne', sqrt_one, mul_one]
  have hs : √(1 + gramDelta (smallSampleSize p k) k p) ≤ 11 := by
    rw [sqrt_le_left (by norm_num)]; linarith [H.radii.2]
  have hs0 := sqrt_nonneg (1 + gramDelta (smallSampleSize p k) k p)
  have hμσ : parMu (smallSampleSize p k) k * σ ≤ 1/100 := by
    calc _ ≤ parB p k * σ := mul_le_mul_of_nonneg_right H.sample.2.2 H.σ_nonneg
      _ ≤ _ := by linarith [H.σ_small]
  have hμσ0 : 0 ≤ parMu (smallSampleSize p k) k * σ := mul_nonneg (sqrt_nonneg _) H.σ_nonneg
  rw [Nat.cast_zero, sqrt_zero, mul_zero, add_zero]
  calc _ = parMu (smallSampleSize p k) k * gramDelta (smallSampleSize p k) k k * √(k:ℝ) +
        2 * (parMu (smallSampleSize p k) k * σ) * √(1 + gramDelta (smallSampleSize p k) k p) := by ring
    _ ≤ 100 * √(k:ℝ) + 2 * (1/100) * 11 := by
        rw [hμδ]
        exact add_le_add le_rfl (mul_le_mul (by linarith) hs hs0 (by norm_num))
    _ ≤ _ := by linarith

/-- The residual slack `e = 50/√L + 2σ/√k` satisfies `b e ≤ 72` and `e ≤ 1`. -/
theorem slack : parB p k * (100/√(parL p k)/2 + 2*σ/√(k:ℝ)) ≤ 72 ∧ 100/√(parL p k)/2 + 2*σ/√(k:ℝ) ≤ 1 ∧
    0 ≤ 100/√(parL p k)/2 + 2*σ/√(k:ℝ) := by
  obtain ⟨h1, -, hsk, h4, h5, h6, h7⟩ := H.basics
  have hsL : 0 < √(parL p k) := by linarith
  have hsk0 : 0 < √(k:ℝ) := by linarith
  have hσ := H.σ_nonneg
  have hb : 1 ≤ parB p k := by rw [h1]; nlinarith
  have hσ1 : σ ≤ 1/100 := by nlinarith [H.σ_small]
  have h8 : 2*σ/√(k:ℝ) ≤ 2*σ := div_le_self (by linarith) (by linarith)
  have h9 : 100/√(parL p k)/2 ≤ 1/4 := by rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨?_, by linarith, by positivity⟩
  rw [mul_add]
  have e1 : parB p k * (100/√(parL p k)/2) = 50 * √2 := by rw [h1]; field_simp; norm_num
  have e2 : parB p k * (2*σ/√(k:ℝ)) ≤ 2 * (1/100) := by
    calc _ ≤ parB p k * (2*σ) := mul_le_mul_of_nonneg_left h8 (by linarith)
      _ ≤ _ := by linarith [H.σ_small]
  rw [e1]; linarith

/-- On the event of Lemma 1, at most `41616 k/v²` true coordinates are outside the list. -/
theorem list_capture {S : Finset (Fin p)} (hS : S.card = k) {ω : Sample (smallSampleSize p k) p}
    (hω : ω ∈ GramEvent k σ S) (hy : observation S ω ≠ 0) :
    ((S \ candidateList k ω.1 (observation S ω)).card : ℝ) ≤ 41616 * (k/parV p k^2) := by
  have hk : 1 ≤ k := by have := H.k_ge; omega
  have hv := H.v_ge
  have hv0 : 0 < parV p k := by linarith
  obtain ⟨hsL1, -, hsk, h4, -⟩ := H.basics
  have hE : (∅ : Finset (Fin p)) \ S = ∅ := empty_sdiff S
  have hup := residual_upper (A := ∅) hk H.n_pos (by positivity : 0 ≤ 100/√(parL p k)) hS hω H.radii.1 H.radii.2
    (by rw [hE, card_empty]; omega)
  rw [residual_empty, hE, empty_inter, card_empty, Nat.cast_zero, zero_div, zero_div, mul_zero, sqrt_zero, sub_zero,
    add_zero] at hup
  have hgap : parV p k/2 ≤ parMu (smallSampleSize p k) k - (parB p k - 2 * parV p k) *
      (‖observation S ω‖ / √((smallSampleSize p k:ℝ)*k)) := by
    have h1 := mul_le_mul_of_nonneg_left hup (sub_nonneg.mpr H.two_v_le)
    obtain ⟨h2, -, h3⟩ := H.slack
    have h5 := H.sample.2.1
    have h6 := mul_nonneg (mul_nonneg two_pos.le hv0.le) h3
    nlinarith
  have h := bulk_capture (A := ∅) (t := parB p k - 2 * parV p k) (g := parV p k/2) (W := 102 * √(k:ℝ)) hk H.n_pos
    H.σ_nonneg (by positivity) hS hω (by simp) (by rw [residual_empty]; exact hy)
    (by rw [residual_empty]; exact hgap) (by rw [hE, card_empty]; exact H.interference)
  rw [candidateList_eq_screen k ω.1 hy]
  refine h.trans (le_of_eq ?_)
  rw [div_pow, mul_pow, div_pow, sq_sqrt (Nat.cast_nonneg _)]
  field_simp; norm_num

/-- The list keeps at least `s₀` true coordinates. -/
theorem trueList_large {S : Finset (Fin p)} (hS : S.card = k) {ω : Sample (smallSampleSize p k) p}
    (hω : ω ∈ GramEvent k σ S) (hy : observation S ω ≠ 0) : enumerationSize k ≤ (trueList k S ω).card := by
  have h := H.list_capture hS hω hy
  have hkR : (64:ℝ) ≤ k := by exact_mod_cast H.k_ge
  have hv2 : (1000000:ℝ) ≤ parV p k^2 := by nlinarith [H.v_ge]
  have h1 : 41616 * ((k:ℝ)/parV p k^2) ≤ k/4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have h2 : (k:ℝ) = ((S \ candidateList k ω.1 (observation S ω)).card : ℝ) + ((trueList k S ω).card : ℝ) := by
    have h3 := card_sdiff_add_card_inter S (candidateList k ω.1 (observation S ω))
    rw [hS, inter_comm] at h3
    exact_mod_cast h3.symm
  obtain ⟨-, -, hsk, -⟩ := H.basics
  have h3 := mul_self_sqrt (show (0:ℝ) ≤ k by linarith)
  refine Nat.ceil_le.mpr ?_
  nlinarith

/-- The witness branch starts the cleanup within `41616 k/v² + k L⁻³` of the true support. -/
theorem witness_error {S : Finset (Fin p)} (hS : S.card = k) {ω : Sample (smallSampleSize p k) p}
    (hω : ω ∈ GramEvent k σ S) (hy : observation S ω ≠ 0)
    (hF : ((witnessActive k S ω \ S).card : ℝ) ≤ k/parL p k^3) :
    ((errorSet S (regressionIndicator (witnessActive k S ω))).card : ℝ) ≤
      41616 * (k/parV p k^2) + k/parL p k^3 := by
  classical
  have hk : 1 ≤ k := by have := H.k_ge; omega
  have hkR : (64:ℝ) ≤ k := by exact_mod_cast H.k_ge
  have hv := H.v_ge
  have hv0 : 0 < parV p k := by linarith
  obtain ⟨hb, hvk, hsk, h4, h5, h6, h7⟩ := H.basics
  have hsL0 : 0 < √(parL p k) := by linarith
  have hsk0 : 0 < √(k:ℝ) := by linarith
  set W := witness k S ω with hW
  have hWS : W ⊆ S := witness_subset k S ω
  have hWc : W.card = enumerationSize k := pickSubset_card (H.trueList_large hS hω hy)
  have hE : W \ S = ∅ := sdiff_eq_empty_iff_subset.mpr hWS
  have hI : W ∩ S = W := inter_eq_left.mpr hWS
  -- a zero residual is impossible: it would leave few missing coordinates
  have hr : screeningResidual ω.1 (observation S ω) W ≠ 0 := by
    intro h0
    have hσ1 : σ ≤ 1 := by
      have h1 : 1 ≤ parB p k := by rw [hb]; nlinarith
      nlinarith [H.σ_small, H.σ_nonneg]
    have h1 := zero_residual_missed hk H.n_pos H.σ_nonneg hσ1 hS hω
      (H.radii.1.trans (by rw [div_le_iff₀ hsL0]; linarith)) H.radii.2 (by rw [hE, card_empty]; omega) h0
    rw [hE, card_empty, Nat.cast_zero, mul_zero, zero_add] at h1
    have h2 : (k:ℝ) = ((S \ W).card : ℝ) + W.card := by
      have h3 := card_sdiff_add_card_inter S W
      rw [hS, inter_comm, hI] at h3
      exact_mod_cast h3.symm
    have h3 : (W.card : ℝ) < 3 * √(k:ℝ) + 1 := by rw [hWc]; exact Nat.ceil_lt_add_one (by positivity)
    have h8 := mul_self_sqrt (show (0:ℝ) ≤ k by linarith)
    nlinarith
  have hup := residual_upper (A := W) hk H.n_pos (by positivity : 0 ≤ 100/√(parL p k)) hS hω H.radii.1 H.radii.2
    (by rw [hE, card_empty]; omega)
  rw [hE, hI, card_empty, Nat.cast_zero, zero_div, mul_zero, sqrt_zero, add_zero] at hup
  set ρ := ‖screeningResidual ω.1 (observation S ω) W‖ / √((smallSampleSize p k:ℝ)*k) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  -- the loss from the witness coordinates
  have hq : 2.115 * parV p k ≤ parB p k * ((W.card:ℝ)/(2*k)) := by
    have h1 : 3 * √(k:ℝ) ≤ W.card := by rw [hWc]; exact Nat.le_ceil _
    have h2 : 3/(2*√(k:ℝ)) ≤ (W.card:ℝ)/(2*k) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 := mul_self_sqrt (show (0:ℝ) ≤ k by linarith)
      nlinarith
    have hb0 : 0 ≤ parB p k := sqrt_nonneg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hb0)
    have h3 : parB p k * (3/(2*√(k:ℝ))) = 3/2 * √2 * parV p k := by
      rw [hb, ← hvk]; field_simp
    rw [h3]; nlinarith
  have hgap : parV p k/2 ≤ parMu (smallSampleSize p k) k - parT p k * ρ := by
    obtain ⟨h1, h2, h3⟩ := H.slack
    have h8 := H.sample.2.1
    have hb0 : 0 ≤ parB p k := sqrt_nonneg _
    have hW0 : 0 ≤ (W.card:ℝ)/(2*k) := by positivity
    have h9 : ρ ≤ 2 := by linarith
    have h10 : parT p k * ρ ≤ parB p k * ρ + 2 := by
      have h11 : parT p k * ρ = parB p k * ρ + 6 * parEll p k / parB p k * ρ := by unfold parT; ring
      have h12 := mul_le_mul H.shift h9 hρ0 zero_le_one
      rw [h11]; linarith
    have h13 := mul_le_mul_of_nonneg_left hup hb0
    nlinarith
  have h := bulk_capture (A := W) (t := parT p k) (g := parV p k/2) (W := 102 * √(k:ℝ)) hk H.n_pos
    H.σ_nonneg (by positivity) hS hω (by rw [hE]; simp) hr hgap (by rw [hE, card_empty]; exact H.interference)
  have hsub : S \ screeningStep ω.1 (observation S ω) (parT p k) univ W = S \ witnessActive k S ω := rfl
  rw [hsub] at h
  have h2 : ((S \ witnessActive k S ω).card : ℝ) ≤ 41616 * (k/parV p k^2) := by
    refine h.trans (le_of_eq ?_)
    rw [div_pow, mul_pow, div_pow, sq_sqrt (Nat.cast_nonneg _)]
    field_simp; norm_num
  rw [errorSet_indicator]
  have h3 : (symmDiff (witnessActive k S ω) S).card ≤ (witnessActive k S ω \ S).card + (S \ witnessActive k S ω).card :=
    card_union_le _ _
  have h4 : ((symmDiff (witnessActive k S ω) S).card : ℝ) ≤
      ((witnessActive k S ω \ S).card : ℝ) + ((S \ witnessActive k S ω).card : ℝ) := by exact_mod_cast h3
  linarith

end SmallConditions

/-! ### Sequence statement -/

/-- The scaling of Theorem 3(a): `k = o(p)`, `k → ∞` and `k ≤ L/ℓ`. -/
structure SmallRegime (k : ℕ → ℕ) : Prop where
  small : Tendsto (fun p => (k p : ℝ) / p) atTop (𝓝 0)
  top : Tendsto k atTop atTop
  le : ∀ᶠ p in atTop, (k p : ℝ) ≤ parL p (k p) / parEll p (k p)

namespace SmallRegime
variable {k : ℕ → ℕ} (h : SmallRegime k)
include h

theorem L_top : Tendsto (fun p => parL p (k p)) atTop atTop := parL_tendsto h.small (h.top.eventually_ge_atTop 1)

theorem L_div_k_top : Tendsto (fun p => parL p (k p) / (k p : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (parEll_tendsto h.L_top)
  filter_upwards [h.le, h.top.eventually_ge_atTop 1, (parEll_tendsto h.L_top).eventually_gt_atTop 0] with p h1 h2 h3
  have hk0 : (0:ℝ) < k p := by exact_mod_cast h2
  rw [le_div_iff₀ h3] at h1
  rw [le_div_iff₀ hk0]; linarith

theorem v_top : Tendsto (fun p => parV p (k p)) atTop atTop := tendsto_sqrt_atTop.comp h.L_div_k_top

theorem L_div_sqrt_k_top : Tendsto (fun p => parL p (k p) / √(k p : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ h.L_div_k_top
  filter_upwards [h.top.eventually_ge_atTop 1, h.L_top.eventually_ge_atTop 0] with p h1 h2
  have hk1 : (1:ℝ) ≤ k p := by exact_mod_cast h1
  have hs : √(k p : ℝ) ≤ k p := by
    rw [sqrt_le_left (by linarith)]; nlinarith
  exact div_le_div_of_nonneg_left h2 (sqrt_pos.mpr (by linarith)) hs

theorem conditions {α : ℝ} (hα : 0 < α) : ∀ᶠ p in atTop, SmallConditions p (k p) (noiseLevel α p) := by
  have hlog : Tendsto (fun p : ℕ => √2 * (log (p:ℝ)^(1/2:ℝ) / (p:ℝ)^α)) atTop (𝓝 0) := by
    have h1 := ((isLittleO_log_rpow_rpow_atTop (1/2:ℝ) hα).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul √2
    rw [mul_zero] at h1
    exact h1
  have hshift : Tendsto (fun p => 6 * (parEll p (k p)^1 / √(parL p (k p)))) atTop (𝓝 0) := by
    simpa using (ell_pow_div_sqrtL h.L_top 1).const_mul 6
  filter_upwards [h.top.eventually_ge_atTop 64, h.small.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 1,
    h.L_top.eventually_ge_atTop 40000, h.v_top.eventually_ge_atTop 1000,
    hlog.eventually (gt_mem_nhds (show (0:ℝ) < 1/100 by norm_num)), hshift.eventually (gt_mem_nhds one_pos),
    (parEll_tendsto h.L_top).eventually_ge_atTop 0] with p h1 h2 h3 h4 h5 h6 h7 h8
  have hpR : (0:ℝ) < p := by exact_mod_cast h3
  have hkR : (1:ℝ) ≤ k p := by exact_mod_cast (by omega : 1 ≤ k p)
  have hL0 : 0 < parL p (k p) := by linarith
  rw [div_lt_one hpR] at h2
  refine ⟨h1, by exact_mod_cast h2.le, h4, h5, noiseLevel_nonneg α p, ?_, ?_, h8⟩
  · refine le_trans ?_ h6.le
    · have hLlog : parL p (k p) ≤ log p := by
        unfold parL; exact log_le_log (by positivity) (div_le_self hpR.le hkR)
      have h9 : √(parL p (k p)) ≤ log (p:ℝ)^(1/2:ℝ) := by rw [← sqrt_eq_rpow]; exact sqrt_le_sqrt hLlog
      have h10 : noiseLevel α p = ((p:ℝ)^α)⁻¹ := by unfold noiseLevel; rw [rpow_neg hpR.le]
      calc _ = √2 * (√(parL p (k p)) / (p:ℝ)^α) := by
            rw [h10]; unfold parB; rw [sqrt_mul two_pos.le, div_eq_mul_inv]; ring
        _ ≤ _ := by gcongr
  · have hsL : 0 < √(parL p (k p)) := sqrt_pos.mpr hL0
    have hb : √(parL p (k p)) ≤ parB p (k p) := sqrt_le_sqrt (by linarith)
    rw [pow_one] at h7
    calc _ ≤ 6 * parEll p (k p) / √(parL p (k p)) := div_le_div_of_nonneg_left (by linarith) hsL hb
      _ = 6 * (parEll p (k p) / √(parL p (k p))) := by ring
      _ ≤ 1 := h7.le

end SmallRegime

/-- Theorem 3(a): for `k = o(p)`, `k → ∞`, `k ≤ L/ℓ`, `σ = p^{-α}` and
`n = ⌈k(√(2L) - √(L/k))²⌉`, every output of the enumeration algorithm equals `β` with probability
`1 - o(1)`, uniformly over the supports. -/
theorem small_support_recovery {k : ℕ → ℕ} (h : SmallRegime k) {α : ℝ} (hα : 0 < α) :
    Whp k (fun p => smallSampleSize p (k p)) (noiseLevel α)
      (fun p S => {ω | ∀ u, IsEnumerationOutput (k p) ω.1 (observation S ω) u → u = regressionIndicator S}) := by
  classical
  have hcond := h.conditions hα
  have hn : ∀ᶠ p in atTop, (k p : ℝ) * (parL p (k p) + 1) ≤ smallSampleSize p (k p) :=
    hcond.mono fun p H => H.sample.1
  have hgram := gram_concentration (n := fun p => smallSampleSize p (k p)) (noiseLevel_nonneg α) h.top h.small hn
  -- the null events
  have hfalse : Whp k (fun p => smallSampleSize p (k p)) (noiseLevel α) (fun p S =>
      {ω | ((witnessActive (k p) S ω \ S).card : ℝ) ≤ k p / parL p (k p)^3}) := by
    have hlim : Tendsto (fun p => 1/parL p (k p)^3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop three_ne_zero).comp h.L_top)
    refine Whp.of_bound hlim ?_
    filter_upwards [hcond] with p H S hS
    refine (measureReal_mono ?_).trans
      (witness_false_tail (noiseLevel α p) (by have := H.k_ge; omega) S (by linarith [H.L_ge]))
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hω
    exact hω
  have hlist : Whp k (fun p => smallSampleSize p (k p)) (noiseLevel α) (fun p S =>
      {ω | observation S ω ≠ 0 → ((candidateList (k p) ω.1 (observation S ω) \ S).card : ℝ) ≤
        k p * exp (3 * (parL p (k p) / √(k p : ℝ)))}) := by
    have hlim : Tendsto (fun p => exp (-(parL p (k p) / √(k p : ℝ))/10)) atTop (𝓝 0) := by
      refine (tendsto_exp_neg_atTop_nhds_zero.comp (h.L_div_sqrt_k_top.atTop_div_const (show (0:ℝ) < 10 by norm_num))).congr
        fun p => ?_
      simp only [Function.comp_apply]; congr 1; ring
    refine Whp.of_bound hlim ?_
    filter_upwards [hcond] with p H S hS
    refine (measureReal_mono ?_).trans
      (list_tail (noiseLevel α p) (by have := H.k_ge; omega) S (by linarith [H.L_ge])
        (sub_nonneg.mpr H.two_v_le))
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le] at hω
    exact ⟨hω.1, hω.2⟩
  have hnz : Whp k (fun p => smallSampleSize p (k p)) (noiseLevel α) (fun p S => {ω | observation S ω ≠ 0}) := by
    refine Whp.of_bound tendsto_const_nhds ?_
    filter_upwards [hcond, eventually_ge_atTop 1] with p H hp S hS
    have h1 := observation_ne_zero_ae (noiseLevel_pos α hp) H.n_pos S
    rw [ae_iff] at h1
    exact le_of_eq (by simp only [Measure.real]; rw [show {ω : Sample (smallSampleSize p (k p)) p | observation S ω ≠ 0}ᶜ =
      {ω | ¬ observation S ω ≠ 0} from rfl, h1, ENNReal.toReal_zero])
  have hsep : Whp k (fun p => smallSampleSize p (k p)) (noiseLevel α) (fun p S =>
      {ω | ∃ T : Finset (Fin p), T.card = k p ∧ T ≠ S ∧
        ‖designApply ω.1 (regressionIndicator S - regressionIndicator T)‖ ≤
          4 * noiseLevel α p * √(smallSampleSize p (k p) : ℝ)}ᶜ) := by
    have hlim : Tendsto (fun p => (1/2:ℝ)^(k p)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp h.top
    refine Whp.of_bound hlim ?_
    have hσ : Tendsto (fun p => exp 1 * (4/√2 * √(exp 1)) * noiseLevel α p) atTop (𝓝 0) := by
      simpa using (noiseLevel_tendsto hα).const_mul (exp 1 * (4/√2 * √(exp 1)))
    filter_upwards [hcond, eventually_ge_atTop 1, hσ.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
      with p H hp hσp S hS
    rw [compl_compl]
    have hσ0 := noiseLevel_pos α hp
    have hn0 : (0:ℝ) < smallSampleSize p (k p) := by exact_mod_cast H.n_pos
    have hk : 0 < k p := by have := H.k_ge; omega
    refine (separation_tail H.n_pos _ hS (by positivity)).trans ?_
    set N := smallSampleSize p (k p)
    have e1 : 4 * noiseLevel α p * √(N:ℝ)/√2 * √(exp 1)/√(N:ℝ) = 4/√2 * √(exp 1) * noiseLevel α p := by
      field_simp
    have e2 : (p.choose (k p) : ℝ) ≤ exp 1^N := by
      refine (choose_le_exp hk H.k_le).trans ?_
      rw [← exp_nat_mul, mul_one]
      refine exp_le_exp.mpr (le_trans (le_of_eq ?_) H.sample.1)
      have hpR : (0:ℝ) < p := by exact_mod_cast hp
      have hkR : (0:ℝ) < k p := by exact_mod_cast hk
      unfold entropyScale parL
      rw [log_e_div hk hp, log_div hpR.ne' hkR.ne']; ring
    have hkN : k p ≤ N := by
      have h1 : (k p : ℝ) ≤ N := by
        refine le_trans ?_ H.sample.1
        have : (0:ℝ) ≤ k p := Nat.cast_nonneg _
        nlinarith [H.L_ge]
      exact_mod_cast h1
    rw [e1]
    calc _ ≤ exp 1^N * (4/√2 * √(exp 1) * noiseLevel α p)^N := mul_le_mul_of_nonneg_right e2 (by positivity)
      _ = (exp 1 * (4/√2 * √(exp 1)) * noiseLevel α p)^N := by rw [← mul_pow]; congr 1; ring
      _ ≤ (1/2:ℝ)^N := pow_le_pow_left₀ (by positivity) hσp.le N
      _ ≤ (1/2:ℝ)^(k p) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hkN
  -- the cleanup radius is `o(k)`
  have hd : Tendsto (fun p => (41616 * (k p/parV p (k p)^2) + k p/parL p (k p)^3)/(k p:ℝ)) atTop (𝓝 0) := by
    have e1 : Tendsto (fun p => 41616/parV p (k p)^2 + 1/parL p (k p)^3) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (41616:ℝ)).div_atTop ((tendsto_pow_atTop two_ne_zero).comp h.v_top)).add
        (tendsto_const_nhds (x := (1:ℝ)).div_atTop ((tendsto_pow_atTop three_ne_zero).comp h.L_top))
    refine e1.congr' ?_
    filter_upwards [h.top.eventually_ge_atTop 1] with p hk
    have hk0 : (0:ℝ) < k p := by exact_mod_cast hk
    field_simp
  refine ((((hgram.inter hfalse).inter hlist).inter hnz).inter hsep).mono ?_
  filter_upwards [hcond, cleanup_recovery hα h.top h.small hn hd, eventually_ge_atTop 2,
    h.L_div_sqrt_k_top.eventually_ge_atTop 1] with p H hclean hp hx S hS ω hω u hu
  obtain ⟨⟨⟨⟨hG, hF⟩, hLst⟩, hy⟩, hSep⟩ := hω
  have hy' : observation S ω ≠ 0 := hy
  have hkR : (0:ℝ) < k p := by exact_mod_cast (by have := H.k_ge; omega : 0 < k p)
  -- the list cap is respected
  have hcap : ¬ (observation S ω = 0 ∨ listCap p (k p) < (candidateList (k p) ω.1 (observation S ω)).card) := by
    rw [not_or]
    refine ⟨hy', not_lt.mpr ?_⟩
    have h1 : ((candidateList (k p) ω.1 (observation S ω)).card : ℝ) ≤
        ((candidateList (k p) ω.1 (observation S ω) \ S).card : ℝ) + k p := by
      have h2 := card_sdiff_add_card_inter (candidateList (k p) ω.1 (observation S ω)) S
      have h3 : (candidateList (k p) ω.1 (observation S ω) ∩ S).card ≤ k p :=
        (card_le_card inter_subset_right).trans_eq hS
      have h4 : (candidateList (k p) ω.1 (observation S ω)).card ≤
        (candidateList (k p) ω.1 (observation S ω) \ S).card + k p := by omega
      exact_mod_cast h4
    refine h1.trans ((add_le_add (hLst hy') le_rfl).trans ?_)
    unfold listCap
    set x := parL p (k p) / √(k p : ℝ)
    have h5 : 1 ≤ exp (3*x) := one_le_exp (by linarith)
    have h6 : 2 ≤ exp x := by have := add_one_le_exp x; linarith
    have h7 : exp (4*x) = exp (3*x) * exp x := by rw [← exp_add]; congr 1; ring
    rw [h7]
    have h8 : exp (3*x) + 1 ≤ exp (3*x) * exp x := by nlinarith
    nlinarith
  -- the witness branch returns the truth
  have hWmem : witness (k p) S ω ∈ (candidateList (k p) ω.1 (observation S ω)).powersetCard (enumerationSize (k p)) :=
    mem_powersetCard.mpr ⟨(pickSubset_subset _ _).trans inter_subset_left,
      pickSubset_card (H.trueList_large hS hG hy')⟩
  have hWout : enumerationBranch (k p) ω.1 (observation S ω) (witness (k p) S ω) = regressionIndicator S :=
    hclean S hS ω hG _ (isBinary_indicator _) (H.witness_error hS hG hy' hF)
  have hWwt : weight (enumerationBranch (k p) ω.1 (observation S ω) (witness (k p) S ω)) = k p := by
    rw [hWout, weight_indicator, hS]
  unfold IsEnumerationOutput at hu
  rw [if_neg hcap] at hu
  rcases hu with ⟨W, hW, hwt, rfl, hmin⟩ | ⟨hnone, -⟩
  · obtain ⟨T, hT⟩ := binary_eq_indicator (isBinary_branch hp (k p) ω.1 (observation S ω) W)
    have hTc : T.card = k p := by rw [← weight_indicator, ← hT, hwt]
    have h1 := hmin _ hWmem hWwt
    rw [hWout, hT] at h1
    rw [hT]
    by_contra hne
    have hTS : T ≠ S := fun h => hne (by rw [h])
    have hz : ‖ω.2‖ ≤ 2 * noiseLevel α p * √(smallSampleSize p (k p) : ℝ) :=
      (div_le_iff₀ (sqrt_pos.mpr (by exact_mod_cast H.n_pos))).mp hG.2.2.1
    have h2 : 2 * (2 * noiseLevel α p * √(smallSampleSize p (k p) : ℝ)) <
        ‖designApply ω.1 (regressionIndicator S - regressionIndicator T)‖ := by
      by_contra h3
      exact hSep ⟨T, hTc, hTS, by linarith⟩
    exact absurd h1 (not_le.mpr (residual_strict hz h2))
  · exact absurd hWwt (hnone _ hWmem)

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
