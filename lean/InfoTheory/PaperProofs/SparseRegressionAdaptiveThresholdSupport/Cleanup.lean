import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Drift

/-! Lemma 5: error-halving binary-rounding cleanup. -/

open MeasureTheory Real Filter Finset
open scoped Topology RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

variable {n p : ℕ}

/-- Coordinates where `u` differs from `1_S`; its cardinality is the Hamming error. -/
def errorSet (S : Finset (Fin p)) (u : Fin p → ℝ) : Finset (Fin p) := by
  classical exact {j | u j ≠ regressionIndicator S j}

/-- `u ∈ {0,1}^p`. -/
def IsBinary (u : Fin p → ℝ) : Prop := ∀ j, u j = 0 ∨ u j = 1

theorem mem_errorSet {S : Finset (Fin p)} {u : Fin p → ℝ} {j : Fin p} :
    j ∈ errorSet S u ↔ u j ≠ regressionIndicator S j := by simp [errorSet]

theorem isBinary_indicator (S : Finset (Fin p)) : IsBinary (regressionIndicator S) := fun j => by
  unfold regressionIndicator; split_ifs <;> simp

theorem isBinary_round (v : Fin p → ℝ) : IsBinary (binaryRound v) := fun j => by
  unfold binaryRound; split_ifs <;> simp

theorem isBinary_cleanupStep (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (u : Fin p → ℝ) :
    IsBinary (cleanupStep X y u) := isBinary_round _

theorem errorSet_empty {S : Finset (Fin p)} {u : Fin p → ℝ} (h : (errorSet S u).card = 0) :
    u = regressionIndicator S := by
  funext j
  by_contra hj
  have := mem_errorSet.mpr hj
  rw [card_eq_zero.mp h] at this
  simp at this

theorem vecNorm_error {S : Finset (Fin p)} {u : Fin p → ℝ} (hu : IsBinary u) :
    vecNorm (u - regressionIndicator S) = √((errorSet S u).card : ℝ) := by
  rw [← sqrt_sq (vecNorm_nonneg _), vecNorm_sq]
  congr 1
  rw [← sum_subset (subset_univ (errorSet S u)) fun j _ hj => by
    have h : u j = regressionIndicator S j := by
      by_contra h; exact hj (mem_errorSet.mpr h)
    simp [h]]
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_errorSet.mp hj
  rcases hu j with h1 | h1 <;> rcases isBinary_indicator S j with h2 | h2 <;>
    simp [h1, h2] at h ⊢

/-- The deviation `ξ = (I - G) e + Xᵀ z / n` of the unrounded iterate from `1_S`. -/
def cleanupDeviation (S : Finset (Fin p)) (ω : Sample n p) (u : Fin p → ℝ) (j : Fin p) : ℝ :=
  (u j + (1/(n:ℝ)) * columnScore ω.1 (observation S ω - designApply ω.1 u) j) - regressionIndicator S j

theorem deviation_ge {S : Finset (Fin p)} {ω : Sample n p} {u : Fin p → ℝ} {j : Fin p}
    (hj : j ∈ errorSet S (cleanupStep ω.1 (observation S ω) u)) :
    1/2 ≤ |cleanupDeviation S ω u j| := by
  have h := mem_errorSet.mp hj
  unfold cleanupStep binaryRound at h
  unfold cleanupDeviation
  rcases isBinary_indicator S j with h2 | h2
  · rw [h2] at h ⊢
    split_ifs at h with h3
    · exact le_abs.mpr (Or.inl (by linarith))
    · exact absurd rfl h
  · rw [h2] at h ⊢
    split_ifs at h with h3
    · exact absurd rfl h
    · exact le_abs.mpr (Or.inr (by linarith))

/-- `‖ξ_T‖₂ ≤ δ √d + 2σ √(1+δ_h)`. -/
theorem deviation_norm_le (hn : 0 < n) {S T : Finset (Fin p)} {ω : Sample n p} {u : Fin p → ℝ}
    (hu : IsBinary u) {δ ν : ℝ}
    (hG : ‖gramBlock ω.1 (T ∪ errorSet S u) (T ∪ errorSet S u) - 1‖ ≤ δ) (hν : noiseCorrelation ω T ≤ ν) :
    √(∑ j ∈ T, cleanupDeviation S ω u j ^ 2) ≤ δ * √((errorSet S u).card : ℝ) + ν := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  set e := u - regressionIndicator S with he
  set Q := √(∑ j ∈ T, cleanupDeviation S ω u j ^ 2) with hQ
  have hQ2 : Q^2 = ∑ j ∈ T, cleanupDeviation S ω u j ^ 2 := sq_sqrt (sum_nonneg fun j _ => sq_nonneg _)
  let v : Fin p → ℝ := fun j => if j ∈ T then cleanupDeviation S ω u j else 0
  have hvsup : ∀ j ∉ T, v j = 0 := fun j hj => by simp [v, hj]
  have hvn : vecNorm v = Q := by
    rw [hQ, ← sqrt_sq (vecNorm_nonneg v), vecNorm_sq]
    congr 1
    rw [← sum_subset (subset_univ T) fun j _ hj => by rw [hvsup j hj]; norm_num]
    exact sum_congr rfl fun j hj => by simp [v, hj]
  have hdev (j : Fin p) : cleanupDeviation S ω u j =
      e j - columnScore ω.1 (designApply ω.1 e) j / n + columnScore ω.1 ω.2 j / n := by
    have h1 : observation S ω - designApply ω.1 u = ω.2 - designApply ω.1 e := by
      rw [he, designApply_sub]; unfold observation; abel
    unfold cleanupDeviation
    rw [h1, columnScore_sub, he, Pi.sub_apply]
    ring
  have hform : Q^2 = (∑ j, v j * e j - ⟪designApply ω.1 v, designApply ω.1 e⟫ / n) +
      ∑ j ∈ T, v j * (columnScore ω.1 ω.2 j / n) := by
    rw [hQ2, ← sum_mul_columnScore, sum_div, ← sum_sub_distrib]
    rw [← sum_subset (subset_univ T) fun j _ hj => by rw [hvsup j hj]; ring, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hv : v j = cleanupDeviation S ω u j := by simp [v, hj]
    rw [hv, sq]
    conv_lhs => rw [hdev j]
    rw [hdev j]
    ring
  have hv1 : ∀ j ∉ T ∪ errorSet S u, v j = 0 := fun j hj => hvsup j fun h => hj (mem_union_left _ h)
  have he1 : ∀ j ∉ T ∪ errorSet S u, e j = 0 := fun j hj => by
    have h : u j = regressionIndicator S j := by
      by_contra h; exact hj (mem_union_right _ (mem_errorSet.mpr h))
    rw [he, Pi.sub_apply, h, sub_self]
  have b1 := (abs_le.mp (gram_form_le hG hv1 he1)).1
  rw [hvn, he, vecNorm_error hu, ← he] at b1
  have b2 : ∑ j ∈ T, v j * (columnScore ω.1 ω.2 j / n) ≤ Q * noiseCorrelation ω T := by
    have h := sum_mul_le_sqrt_mul_sqrt T v fun j => columnScore ω.1 ω.2 j / n
    refine h.trans (le_of_eq ?_)
    unfold noiseCorrelation
    congr 1
    rw [hQ]
    congr 1
    exact sum_congr rfl fun j hj => by simp [v, hj]
  have hQ0 : 0 ≤ Q := sqrt_nonneg _
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hG
  have hν0 : 0 ≤ ν := (sqrt_nonneg _).trans hν
  have hdot : v ⬝ᵥ e = ∑ j, v j * e j := rfl
  rw [hdot] at b1
  have hmain : Q^2 ≤ Q * (δ * √((errorSet S u).card : ℝ) + ν) := by
    have h3 := mul_le_mul_of_nonneg_left hν hQ0
    rw [hform]
    linarith
  rcases hQ0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact add_nonneg (mul_nonneg hδ (sqrt_nonneg _)) hν0
  · rw [sq] at hmain; exact le_of_mul_le_mul_left hmain h0

/-- One rounding step at least halves the Hamming error, and keeps zero errors at zero. -/
theorem cleanup_halves {k D : ℕ} {σ : ℝ} (hn : 0 < n) (hD : 1 ≤ D) (hDk : 2*D ≤ k) (hkp : k ≤ p)
    (hδ : gramDelta n (2*D) p ≤ 1/8) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1/32) {S : Finset (Fin p)} {ω : Sample n p}
    (hω : ω ∈ GramEvent k σ S) {u : Fin p → ℝ} (hu : IsBinary u) (hud : (errorSet S u).card ≤ D) :
    (errorSet S (cleanupStep ω.1 (observation S ω) u)).card ≤ (errorSet S u).card / 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨d, hd⟩ : ∃ d, d = (errorSet S u).card := ⟨_, rfl⟩
  rw [← hd] at hcon hud
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hcon)
  have hcard : (T ∪ errorSet S u).card ≤ 2*D := by
    refine (card_union_le _ _).trans ?_
    rw [hTc, ← hd]; omega
  have hTD : T.card ≤ 2*D := by rw [hTc]; omega
  have hG := (hω.2.1 (2*D) (by omega) hDk _ hcard).trans hδ
  have hν : noiseCorrelation ω T ≤ 1/8 := by
    refine (hω.2.2.2 T (hTD.trans hDk)).trans ?_
    have h1 : gramDelta n T.card p ≤ 1/8 := (gramDelta_mono hTD (hDk.trans hkp)).trans hδ
    have h2 : √(1 + gramDelta n T.card p) ≤ 2 := by
      rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq two_pos.le]]
      exact sqrt_le_sqrt (by linarith)
    nlinarith [sqrt_nonneg (1 + gramDelta n T.card p)]
  have hup := deviation_norm_le hn hu hG hν
  rw [← hd] at hup
  have hlow : (T.card : ℝ) * (1/4) ≤ ∑ j ∈ T, cleanupDeviation S ω u j ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun j hj => ?_
    have h := pow_le_pow_left₀ (by norm_num) (deviation_ge (hT hj)) 2
    rw [sq_abs] at h
    linarith
  have hsq : ∑ j ∈ T, cleanupDeviation S ω u j ^ 2 ≤ (1/8 * √(d:ℝ) + 1/8)^2 := by
    have h0 : 0 ≤ ∑ j ∈ T, cleanupDeviation S ω u j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
    have h1 := pow_le_pow_left₀ (sqrt_nonneg _) hup 2
    rwa [sq_sqrt h0] at h1
  have hTd : ((d:ℝ)+1)/2 ≤ T.card := by
    rw [hTc]
    have h1 : d + 1 ≤ 2 * (d/2).succ := by omega
    have h2 : ((d:ℝ) + 1) ≤ 2 * ((d/2).succ : ℕ) := by exact_mod_cast h1
    linarith
  have hsd : √(d:ℝ)^2 = d := sq_sqrt (Nat.cast_nonneg d)
  have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [sq_nonneg (√(d:ℝ) - 1)]

/-- Repeated halving reaches exact recovery. -/
theorem cleanup_iterate {k D : ℕ} {σ : ℝ} (hn : 0 < n) (hD : 1 ≤ D) (hDk : 2*D ≤ k) (hkp : k ≤ p)
    (hδ : gramDelta n (2*D) p ≤ 1/8) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1/32) {S : Finset (Fin p)} {ω : Sample n p}
    (hω : ω ∈ GramEvent k σ S) {u : Fin p → ℝ} (hu : IsBinary u) (hud : (errorSet S u).card ≤ D) (s : ℕ) :
    IsBinary ((cleanupStep ω.1 (observation S ω))^[s] u) ∧
    (errorSet S ((cleanupStep ω.1 (observation S ω))^[s] u)).card ≤ (errorSet S u).card / 2^s := by
  induction s with
  | zero => simpa using hu
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨isBinary_cleanupStep _ _ _, ?_⟩
    have h := cleanup_halves hn hD hDk hkp hδ hσ0 hσ hω ih.1
      (ih.2.trans ((Nat.div_le_self _ _).trans hud))
    refine h.trans ((Nat.div_le_div_right ih.2).trans (le_of_eq ?_))
    rw [Nat.div_div_eq_div_mul, pow_succ]

theorem lt_two_pow_cleanupSteps (hp : 2 ≤ p) : p < 2^cleanupSteps p := by
  have hpR : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hlog : 0 < logb 2 p := logb_pos one_lt_two (by linarith)
  have h1 : logb 2 (p:ℝ) < cleanupSteps p := by
    have := Nat.le_ceil (3 * logb 2 (p:ℝ))
    unfold cleanupSteps
    linarith
  have h2 : (p:ℝ) < (2:ℝ)^(cleanupSteps p) := by
    rw [← rpow_natCast]
    calc (p:ℝ) = 2^(logb 2 (p:ℝ)) := (rpow_logb two_pos (by norm_num) hp0).symm
      _ < _ := rpow_lt_rpow_of_exponent_lt one_lt_two h1
  exact_mod_cast h2

/-- `δ_{2D}(p)² ≤ 30000 √(2D/k)` when `n ≥ k(L+1)`. -/
theorem gramDelta_small {k D : ℕ} (hD : 1 ≤ D) (hDk : 2*D ≤ k) (hkp : k ≤ p) (hL : 0 ≤ parL p k)
    (hn : (k:ℝ) * (parL p k + 1) ≤ n) :
    gramDelta n (2*D) p ^ 2 ≤ 30000 * √((2*D : ℕ)/(k:ℝ)) := by
  have hk0 : 0 < k := by omega
  have hkR : (0:ℝ) < k := by exact_mod_cast hk0
  have hsR : (0:ℝ) < ((2*D : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < 2*D)
  have hpR : (0:ℝ) < p := by exact_mod_cast hk0.trans_le hkp
  have hsk : ((2*D : ℕ):ℝ) ≤ k := by exact_mod_cast hDk
  rw [gramDelta_sq (hDk.trans hkp)]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ((2*D : ℕ):ℝ) := ⟨_, rfl⟩
  have hent : entropyScale p (2*D) = s * (parL p k + 1 + log (k/s)) := by
    unfold entropyScale parL
    rw [log_e_div (by omega) (hk0.trans_le hkp), log_div hpR.ne' hkR.ne', ← hs,
      log_div hkR.ne' (by rw [hs]; exact hsR.ne')]
    ring
  rw [← hs] at hsR hsk ⊢
  set u := s/k with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := (div_le_one hkR).mpr hsk
  have hsu : 0 < √u := sqrt_pos.mpr hu0
  have hsu2 : √u * √u = u := mul_self_sqrt hu0.le
  have hsu1 : √u ≤ 1 := sqrt_le_one.mpr hu1
  have hlog : log (k/s) ≤ 2/√u := by
    have h1 : (k:ℝ)/s = (1/√u)^2 := by
      rw [div_pow, one_pow, sq, hsu2, hu, one_div_div]
    have h2 := log_le_sub_one_of_pos (show 0 < 1/√u by positivity)
    rw [h1, log_pow]
    push_cast
    calc 2 * log (1/√u) ≤ 2*(1/√u) := by linarith
      _ = _ := by ring
  have hL1 : 0 < parL p k + 1 := by linarith
  have hn0 : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hsum : 0 ≤ parL p k + 1 + 2/√u := by positivity
  have hmain : entropyScale p (2*D) / n ≤ 3*√u := by
    rw [hent, div_le_iff₀ hn0]
    calc s * (parL p k + 1 + log (k/s)) ≤ s * (parL p k + 1 + 2/√u) := by gcongr
      _ = k * (u * (parL p k + 1) + 2*(u/√u)) := by rw [hu]; field_simp
      _ = k * (u * (parL p k + 1) + 2*√u) := by rw [div_sqrt]
      _ ≤ k * (√u * (parL p k + 1) + 2*√u*(parL p k + 1)) := by
          have h1 : u ≤ √u := by nlinarith
          have h2 : 2*√u ≤ 2*√u*(parL p k + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
          gcongr
      _ = 3*√u * (k * (parL p k + 1)) := by ring
      _ ≤ _ := by gcongr
  linarith

/-- Lemma 5. On the event of Lemma 1, for every deterministic `d₀ = o(k)` and all large `p`, every
binary initialization within Hamming distance `d₀` of `β = 1_S` is mapped exactly to `β` by
`S_max = ⌈3 log₂ p⌉` rounding steps with the same `(X, y)`. -/
theorem cleanup_recovery {k n : ℕ → ℕ} {α : ℝ} (hα : 0 < α) (hk : Tendsto k atTop atTop)
    (hkp : Tendsto (fun p => (k p : ℝ) / p) atTop (𝓝 0))
    (hn : ∀ᶠ p in atTop, (k p : ℝ) * (parL p (k p) + 1) ≤ n p) {d₀ : ℕ → ℝ}
    (hd : Tendsto (fun p => d₀ p / k p) atTop (𝓝 0)) :
    ∀ᶠ p in atTop, ∀ S : Finset (Fin p), S.card = k p →
      ∀ ω ∈ GramEvent (n := n p) (k p) (noiseLevel α p) S, ∀ u : Fin p → ℝ, IsBinary u →
        ((errorSet S u).card : ℝ) ≤ d₀ p →
          (cleanupStep ω.1 (observation S ω))^[cleanupSteps p] u = regressionIndicator S := by
  have hkR : Tendsto (fun p => (k p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have hk1 : ∀ᶠ p in atTop, 1 ≤ k p := hk.eventually_ge_atTop 1
  have hlim : Tendsto (fun p => 2*(d₀ p / k p) + 2/(k p : ℝ)) atTop (𝓝 0) := by
    simpa using (hd.const_mul 2).add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hkR)
  have hε : (0:ℝ) < (1/(64*30000))^2 := by positivity
  filter_upwards [hk1, hn, (parL_tendsto hkp hk1).eventually_ge_atTop 0,
    hkp.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 2, hlim.eventually (gt_mem_nhds hε),
    (noiseLevel_tendsto hα).eventually (gt_mem_nhds (show (0:ℝ) < 1/32 by norm_num))]
    with p hk1 hn hL hkp1 hp hsmall hσ S hS ω hω u hu hud
  have hkR : (0:ℝ) < k p := by exact_mod_cast hk1
  have hpR : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hkp' : k p ≤ p := by
    rw [div_lt_one hpR] at hkp1
    exact_mod_cast hkp1.le
  have hd0 : 0 ≤ d₀ p := (Nat.cast_nonneg _).trans hud
  set D := ⌊d₀ p⌋₊ + 1 with hD
  have hDR : ((2*D : ℕ):ℝ)/(k p) ≤ 2*(d₀ p / k p) + 2/(k p : ℝ) := by
    have h1 := Nat.floor_le hd0
    rw [hD]; push_cast
    calc 2*((⌊d₀ p⌋₊:ℝ)+1)/(k p) ≤ 2*(d₀ p + 1)/(k p) := by gcongr
      _ = _ := by ring
  have hratio := hDR.trans hsmall.le
  have hDk : 2*D ≤ k p := by
    have h1 : ((2*D : ℕ):ℝ)/(k p) ≤ 1 := hratio.trans (by norm_num)
    rw [div_le_one hkR] at h1
    exact_mod_cast h1
  have hn0 : 0 < n p := by
    have h1 : (0:ℝ) < n p := lt_of_lt_of_le (by positivity) hn
    exact_mod_cast h1
  have hδ : gramDelta (n p) (2*D) p ≤ 1/8 := by
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    refine (gramDelta_small (by omega) hDk hkp' hL hn).trans ?_
    have h1 : √(((2*D : ℕ):ℝ)/(k p)) ≤ 1/(64*30000) := by
      rw [← sqrt_sq (show (0:ℝ) ≤ 1/(64*30000) by norm_num)]
      exact sqrt_le_sqrt hratio
    calc _ ≤ 30000 * (1/(64*30000) : ℝ) := by gcongr
      _ = _ := by norm_num
  have hudD : (errorSet S u).card ≤ D := (Nat.le_floor hud).trans (by omega)
  have h := cleanup_iterate hn0 (by omega) hDk hkp' hδ (noiseLevel_nonneg α p) hσ.le hω hu hudD
    (cleanupSteps p)
  refine errorSet_empty (Nat.le_zero.mp (h.2.trans (le_of_eq ?_)))
  refine Nat.div_eq_of_lt (lt_of_le_of_lt ?_ (lt_two_pow_cleanupSteps hp))
  exact (card_le_univ _).trans_eq (Fintype.card_fin p)

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
