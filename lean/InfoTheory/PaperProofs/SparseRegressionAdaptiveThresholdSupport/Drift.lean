import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Shrink

/-! Lemma 3(b): the number of true coordinates whose score drifts by more than `η/√ℓ`. -/

open MeasureTheory Real Filter Finset
open scoped Topology RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

variable {n p : ℕ}

/-- The score drift `X_jᵀ r/√(nk) - W_j`. -/
def scoreDrift (k : ℕ) (S A : Finset (Fin p)) (ω : Sample n p) (j : Fin p) : ℝ :=
  columnScore ω.1 (screeningResidual ω.1 (observation S ω) A) j / √((n:ℝ)*k) - initialScore k S ω j

theorem columnScore_sub (X : Matrix (Fin n) (Fin p) ℝ) (r s : Obs n) (j : Fin p) :
    columnScore X (r - s) j = columnScore X r j - columnScore X s j := by
  unfold columnScore
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [PiLp.sub_apply]; ring

theorem scoreDrift_eq (k : ℕ) (S A : Finset (Fin p)) (ω : Sample n p) (j : Fin p) :
    scoreDrift k S A ω j = -(columnScore ω.1 (designApply ω.1 (regressionIndicator A)) j / √((n:ℝ)*k)) := by
  unfold scoreDrift initialScore
  rw [screeningResidual_eq, columnScore_sub]
  ring

/-- `‖v_T‖₂ ≤ μ (δ √|B| + δ' √|F|)` for a set `T` disjoint from `B ∪ F`. -/
theorem drift_norm_le {k : ℕ} (hk : 0 < k) (hn : 0 < n) {S T B F' : Finset (Fin p)} {ω : Sample n p}
    {δ δ' : ℝ} (hBF : Disjoint B F') (hTB : Disjoint T B) (hTF : Disjoint T F')
    (hG : ‖gramBlock ω.1 (T ∪ B) (T ∪ B) - 1‖ ≤ δ) (hG' : ‖gramBlock ω.1 (T ∪ F') (T ∪ F') - 1‖ ≤ δ') :
    √(∑ j ∈ T, scoreDrift k S (B ∪ F') ω j ^ 2) ≤
      parMu n k * (δ * √(B.card : ℝ) + δ' * √(F'.card : ℝ)) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hN : 0 < √((n:ℝ)*k) := sqrt_pos.mpr (by positivity)
  set Q := √(∑ j ∈ T, scoreDrift k S (B ∪ F') ω j ^ 2) with hQ
  have hQ2 : Q^2 = ∑ j ∈ T, scoreDrift k S (B ∪ F') ω j ^ 2 := sq_sqrt (sum_nonneg fun j _ => sq_nonneg _)
  let v : Fin p → ℝ := fun j => if j ∈ T then scoreDrift k S (B ∪ F') ω j else 0
  have hvsup : ∀ j ∉ T, v j = 0 := fun j hj => by simp [v, hj]
  have hvn : vecNorm v = Q := by
    rw [hQ, ← sqrt_sq (vecNorm_nonneg v), vecNorm_sq]
    congr 1
    rw [← sum_filter_add_sum_filter_not univ (· ∈ T)]
    rw [sum_congr rfl (g := fun j => scoreDrift k S (B ∪ F') ω j ^ 2) fun j hj => by
      simp [v, (mem_filter.mp hj).2]]
    rw [sum_eq_zero (s := filter (fun x => x ∉ T) univ) fun j hj => by simp [v, (mem_filter.mp hj).2]]
    simp
  have hform : Q^2 = -((⟪designApply ω.1 v, designApply ω.1 (regressionIndicator B)⟫ +
      ⟪designApply ω.1 v, designApply ω.1 (regressionIndicator F')⟫) / √((n:ℝ)*k)) := by
    rw [← inner_add_right, ← designApply_add, ← regressionIndicator_union hBF, ← sum_mul_columnScore,
      hQ2, sum_div, ← sum_neg_distrib]
    rw [← sum_subset (subset_univ T) fun j _ hj => by simp [v, hj]]
    refine sum_congr rfl fun j hj => ?_
    simp only [v, hj, if_true]
    rw [sq]
    conv_lhs => rw [scoreDrift_eq k S (B ∪ F') ω j]
    rw [scoreDrift_eq]
    ring
  have hv1 : ∀ j ∉ T ∪ B, v j = 0 := fun j hj => hvsup j fun h => hj (mem_union_left _ h)
  have hv2 : ∀ j ∉ T ∪ F', v j = 0 := fun j hj => hvsup j fun h => hj (mem_union_left _ h)
  have b1 := gram_form_le hG hv1 (regressionIndicator_support (subset_union_right (s₁ := T)))
  have b2 := gram_form_le hG' hv2 (regressionIndicator_support (subset_union_right (s₁ := T)))
  rw [regressionIndicator_dot_disjoint hTB.symm v hvsup, sub_zero, vecNorm_indicator, hvn, abs_div,
    abs_of_pos hnR, div_le_iff₀ hnR] at b1
  rw [regressionIndicator_dot_disjoint hTF.symm v hvsup, sub_zero, vecNorm_indicator, hvn, abs_div,
    abs_of_pos hnR, div_le_iff₀ hnR] at b2
  have hμ : parMu n k = n / √((n:ℝ)*k) := by
    unfold parMu
    rw [sqrt_div hnR.le, sqrt_mul hnR.le]
    have h5 : √(n:ℝ) * √(n:ℝ) = n := mul_self_sqrt hnR.le
    have h6 : 0 < √(n:ℝ) := sqrt_pos.mpr hnR
    have h7 : 0 < √(k:ℝ) := sqrt_pos.mpr hkR
    field_simp
    rw [sq, h5]
  have hmain : Q^2 ≤ Q * (parMu n k * (δ * √(B.card : ℝ) + δ' * √(F'.card : ℝ))) := by
    rw [hform, hμ, ← neg_div, div_le_iff₀ hN]
    have e : Q * (n / √((n:ℝ)*k) * (δ * √(B.card : ℝ) + δ' * √(F'.card : ℝ))) * √((n:ℝ)*k) =
        δ * Q * √(B.card : ℝ) * n + δ' * Q * √(F'.card : ℝ) * n := by field_simp
    rw [e]
    linarith [neg_abs_le (⟪designApply ω.1 v, designApply ω.1 (regressionIndicator B)⟫ : ℝ),
      neg_abs_le (⟪designApply ω.1 v, designApply ω.1 (regressionIndicator F')⟫ : ℝ)]
  have hQ0 : 0 ≤ Q := sqrt_nonneg _
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hG
  have hδ' : 0 ≤ δ' := (norm_nonneg _).trans hG'
  have hμ0 : 0 ≤ parMu n k := sqrt_nonneg _
  rcases hQ0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hμ0 (add_nonneg (mul_nonneg hδ (sqrt_nonneg _)) (mul_nonneg hδ' (sqrt_nonneg _)))
  · rw [sq] at hmain; exact le_of_mul_le_mul_left hmain h0

/-- The drift event of Lemma 3(b). -/
def DriftEvent (η ε : ℝ) (k : ℕ) (S : Finset (Fin p)) : Set (Sample n p) :=
  {ω | ∀ B F', Admissible k S B F' → ∀ T ⊆ S \ B,
    (∀ j ∈ T, η / √(parEll p k) < |scoreDrift k S (B ∪ F') ω j|) → (T.card : ℝ) ≤ ε * (k * parA p k)}

/-- `ln(ek/s) ≤ 2ℓ` for `s ≥ ka`. -/
theorem entropyScale_drift_le {p k s : ℕ} (hk : 0 < k) (hs : 0 < s) (hL : 1 ≤ parL p k)
    (hl : 2 ≤ parEll p k) (hsa : (k:ℝ) * parA p k ≤ s) :
    entropyScale k s ≤ s * (2 * parEll p k) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  set L := parL p k with hLd
  set ell := parEll p k with hld
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < ell := by linarith
  have ha : 0 < parA p k := by unfold parA; positivity
  unfold entropyScale
  rw [log_e_div hs hk]
  refine mul_le_mul_of_nonneg_left ?_ hsR.le
  have h1 : log (k:ℝ) + log (parA p k) ≤ log s := by
    rw [← log_mul hkR.ne' ha.ne']; exact log_le_log (by positivity) hsa
  have h2 : log (parA p k) = (log 2 - (ell + log ell))/2 := by
    unfold parA
    rw [log_sqrt (by positivity), log_div two_ne_zero (by positivity), log_mul hL0.ne' hl0.ne']
    rfl
  have h3 : log ell ≤ ell := (log_le_sub_one_of_pos hl0).trans (by linarith)
  have h4 : 0 ≤ log (2:ℝ) := log_nonneg one_le_two
  rw [h2] at h1
  linarith

/-- Block (T ∪ B) contributes `O(aℓ⁴)`, block (T ∪ F) contributes `O(ℓ²/√L)`. -/
theorem drift_numeric {K N L ell a E s b f : ℝ} (hK : 0 < K) (hN : 0 < N) (hL : 1 ≤ L) (hl : 1 ≤ ell)
    (ha : a = √2/(√L*√ell)) (hE : E ≤ s * (2*ell)) (hs : s ≤ 4*K*a*ell)
    (hb0 : 0 ≤ b) (hb : b ≤ 3*K*a*ell) (hf0 : 0 ≤ f) (hf : f ≤ K/L^3) :
    2*(N/K) * (10000 * (E/N) * b + 10000 * (K*(L+1)/N) * f) ≤
      (K*a/ell) * (20000 * (24 * (a*ell^4) + 2 * (ell^2/√L))) := by
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < ell := by linarith
  have hsL : 0 < √L := sqrt_pos.mpr hL0
  have hsl : 0 < √ell := sqrt_pos.mpr hl0
  have hs2 : (1:ℝ) ≤ √2 := one_le_sqrt.mpr one_le_two
  have ha0 : 0 < a := by rw [ha]; positivity
  have e1 : 2*(N/K) * (10000 * (E/N) * b + 10000 * (K*(L+1)/N) * f) =
      20000 * (E*b/K) + 20000 * ((L+1)*f) := by field_simp; ring
  have t1 : E*b/K ≤ (K*a/ell) * (24 * (a*ell^4)) := by
    have e : (K*a/ell) * (24 * (a*ell^4)) * K = ((4*K*a*ell)*(2*ell)) * (3*K*a*ell) := by
      field_simp; ring
    rw [div_le_iff₀ hK, e]
    exact mul_le_mul (hE.trans (mul_le_mul_of_nonneg_right hs (by positivity))) hb hb0 (by positivity)
  have t2 : (L+1)*f ≤ (K*a/ell) * (2 * (ell^2/√L)) := by
    have hLL : √L^2 = L := sq_sqrt hL0.le
    have hll : √ell^2 = ell := sq_sqrt hl0.le
    have hsell : 1 ≤ √ell := one_le_sqrt.mpr hl
    have e2 : (K*a/ell) * (2 * (ell^2/√L)) = 2*√2*√ell*(K/L) := by
      calc (K*a/ell) * (2 * (ell^2/√L)) = 2*√2*K*ell/(√L^2*√ell) := by rw [ha]; field_simp
        _ = 2*√2*K*(√ell^2)/(L*√ell) := by rw [hLL, hll]
        _ = _ := by field_simp
    rw [e2]
    calc (L+1)*f ≤ (2*L) * (K/L^3) := mul_le_mul (by linarith) hf hf0 (by linarith)
      _ = 2 * (K/L) / L := by field_simp
      _ ≤ 2 * (K/L) := div_le_self (by positivity) hL
      _ = 2*1*1*(K/L) := by ring
      _ ≤ 2*√2*√ell*(K/L) := by gcongr
  rw [e1]
  calc _ ≤ 20000 * ((K*a/ell) * (24 * (a*ell^4))) + 20000 * ((K*a/ell) * (2 * (ell^2/√L))) := by
        linarith
    _ = _ := by ring

/-- Deterministic form of Lemma 3(b). -/
theorem drift_count {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) (hL : 2 ≤ parL p k) (hl : 2 ≤ parEll p k)
    (ha1 : parA p k * parEll p k < 1/8) (hn : (k:ℝ) * (parL p k + 1) ≤ n)
    (hM : (cascadeCap p k : ℝ) ≤ 3 * k * parA p k * parEll p k) (hka : 1 ≤ (k:ℝ) * parA p k)
    {η ε σ : ℝ} (hη : 0 < η) (hε : 0 < ε) (hε1 : ε < 1)
    (hsmall : 20000 * (24 * (parA p k * parEll p k^4) + 2 * (parEll p k^2 / √(parL p k))) < ε*η^2)
    {S : Finset (Fin p)} {ω : Sample n p} (hω : ω ∈ GramEvent k σ S) : ω ∈ DriftEvent η ε k S := by
  intro B F' hA T hT hviol
  obtain ⟨hB, hBM, hF, hFc⟩ := hA
  by_contra hcon
  push Not at hcon
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hk0 : 0 < k := hk
  have hL1 : 1 ≤ parL p k := by linarith
  have haeq : parA p k = √2/(√(parL p k)*√(parEll p k)) := by
    unfold parA; rw [sqrt_div two_pos.le, sqrt_mul (by linarith)]
  have hkaR := entropyScale_drift_le (p := p) (k := k) (s := cascadeCap p k + (⌊ε * (k * parA p k)⌋₊ + 1))
    hk0 (by omega) hL1 hl
  have hn0R : (0:ℝ) < n := by nlinarith
  have hn0 : 0 < n := by exact_mod_cast hn0R
  have hceil : 2 * (k:ℝ) * parA p k * parEll p k ≤ cascadeCap p k := Nat.le_ceil _
  have hE' : entropyScale p k = k * (parL p k + 1) := by
    have hpR : (0:ℝ) < p := by exact_mod_cast hk0.trans_le hkp
    unfold entropyScale parL
    rw [log_e_div hk0 (hk0.trans_le hkp), log_div hpR.ne' hkR.ne']; ring
  generalize parL p k = L at *
  generalize parEll p k = ell at *
  generalize parA p k = a at *
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < ell := by linarith
  have ha0 : 0 < a := by rw [haeq]; positivity
  have hka0 : (0:ℝ) < k*a := by positivity
  have hsl : 0 < √ell := sqrt_pos.mpr hl0
  -- a violating set of size `h = ⌊ε k a⌋ + 1`
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊ε * (k * a)⌋₊ + 1 := ⟨_, rfl⟩
  rw [← hm] at hkaR
  have hm1 : ε * (k * a) < m := by rw [hm]; push_cast; exact Nat.lt_floor_add_one _
  have hm2 : (m:ℝ) ≤ 2 * (k * a) := by
    rw [hm]; push_cast
    have h1 := Nat.floor_le (show 0 ≤ ε * (k * a) by positivity)
    nlinarith
  have hmT : m ≤ T.card := by
    rw [hm]; exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr hcon)
  obtain ⟨T', hT', hT'c⟩ := exists_subset_card_eq hmT
  have hT'S : T' ⊆ S := (hT'.trans hT).trans sdiff_subset
  have hTB : Disjoint T' B := disjoint_left.mpr fun j hj hjB => (mem_sdiff.mp (hT (hT' hj))).2 hjB
  have hTF : Disjoint T' F' := disjoint_left.mpr fun j hj hjF => disjoint_left.mp hF hjF (hT'S hj)
  have hmpos : 0 < m := by omega
  have hkal : (k:ℝ)*a*2 ≤ k * a * ell := mul_le_mul_of_nonneg_left hl hka0.le
  -- the two block sizes
  obtain ⟨s, hs⟩ : ∃ s, s = cascadeCap p k + m := ⟨_, rfl⟩
  rw [← hs] at hkaR
  have hsc : (s:ℝ) = cascadeCap p k + m := by rw [hs]; push_cast; rfl
  have hsR : (s:ℝ) ≤ 4 * k * a * ell := by rw [hsc]; linarith
  have h8 : (k:ℝ) * (a*ell) ≤ k * (1/8) := mul_le_mul_of_nonneg_left ha1.le hkR.le
  have hsk : s ≤ k := by
    have h1 : (s:ℝ) ≤ k := by linarith
    exact_mod_cast h1
  have hsb : (T' ∪ B).card ≤ s := by
    refine (card_union_le _ _).trans ?_
    rw [hT'c, hs]; omega
  have hFk : (T' ∪ F').card ≤ k := by
    have h1 : ((T' ∪ F').card : ℝ) ≤ k := by
      have h2 : ((T' ∪ F').card : ℝ) ≤ T'.card + F'.card := by exact_mod_cast card_union_le _ _
      rw [hT'c] at h2
      have h3 : (k:ℝ)/L^3 ≤ k / 2 := by
        refine div_le_div_of_nonneg_left hkR.le two_pos ?_
        calc (2:ℝ) ≤ L := hL
          _ ≤ L^3 := le_self_pow₀ (by linarith) three_ne_zero
      linarith
    exact_mod_cast h1
  have hs1 : 1 ≤ s := by omega
  have hG := hω.1 s hs1 hsk (T' ∪ B) (union_subset hT'S hB) hsb
  have hG' := hω.2.1 k hk le_rfl (T' ∪ F') hFk
  have hD := drift_norm_le (S := S) hk0 hn0 (disjoint_of_subset_left hB hF.symm) hTB hTF hG hG'
  -- lower bound of the drift norm
  have hlow : (m:ℝ) * (η^2/ell) ≤ ∑ j ∈ T', scoreDrift k S (B ∪ F') ω j ^ 2 := by
    rw [← hT'c, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun j hj => ?_
    have h1 := hviol j (hT' hj)
    have h2 := pow_le_pow_left₀ (by positivity) h1.le 2
    rwa [div_pow, sq_sqrt hl0.le, sq_abs] at h2
  -- upper bound of the drift norm
  have hμ2 : parMu n k^2 = n/k := sq_sqrt (by positivity)
  have hup : ∑ j ∈ T', scoreDrift k S (B ∪ F') ω j ^ 2 ≤
      2*(n/k) * (gramDelta n s k^2 * B.card + gramDelta n k p^2 * F'.card) := by
    have h0 : 0 ≤ ∑ j ∈ T', scoreDrift k S (B ∪ F') ω j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
    have h1 := pow_le_pow_left₀ (sqrt_nonneg _) hD 2
    rw [sq_sqrt h0, mul_pow, hμ2] at h1
    refine h1.trans ?_
    have h2 := add_sq_le (a := gramDelta n s k * √(B.card : ℝ)) (b := gramDelta n k p * √(F'.card : ℝ))
    rw [mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg _), sq_sqrt (Nat.cast_nonneg _)] at h2
    calc _ ≤ (n/k : ℝ) * (2 * (gramDelta n s k^2 * B.card + gramDelta n k p^2 * F'.card)) :=
          mul_le_mul_of_nonneg_left (h2.trans (le_of_eq (by ring))) (by positivity)
      _ = _ := by ring
  have hBc : (B.card : ℝ) ≤ 3 * k * a * ell := (Nat.cast_le.mpr hBM).trans hM
  have hsa : (k:ℝ) * a ≤ s := by
    have h4 : (0:ℝ) ≤ m := Nat.cast_nonneg _
    rw [hsc]; linarith
  rw [gramDelta_sq hsk, gramDelta_sq hkp, hE'] at hup
  have hfin := drift_numeric hkR hn0R hL1 (by linarith) haeq (hkaR hsa) hsR (Nat.cast_nonneg B.card) hBc
    (Nat.cast_nonneg F'.card) hFc
  have hcontr : (m:ℝ) * (η^2/ell) ≤ (k * a / ell) * (ε*η^2) :=
    (hlow.trans (hup.trans hfin)).trans (mul_le_mul_of_nonneg_left hsmall.le (by positivity))
  have h9 : (k * a / ell) * (ε*η^2) < (m:ℝ) * (η^2/ell) := by
    calc _ = (ε * (k * a)) * (η^2/ell) := by ring
      _ < _ := mul_lt_mul_of_pos_right hm1 (by positivity)
  linarith

/-- Lemma 3(b): with probability `1 - o(1)`, simultaneously for all admissible `A = B ∪ F`, at most
`ε ka` coordinates `j ∈ S \ B` satisfy `|X_jᵀ r/√(nk) - W_j| > η/√ℓ`. -/
theorem score_drift {k : ℕ → ℕ} (h : Regime k) (α c : ℝ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (hε1 : ε < 1) : Whp k (fun p => sampleSize c p (k p)) (noiseLevel α)
      (fun p S => DriftEvent η ε (k p) S) := by
  refine (gram_whp h α c).mono ?_
  have hlim : Tendsto (fun p => 20000 * (24 * (parA p (k p) * parEll p (k p)^4) +
      2 * (parEll p (k p)^2 / √(parL p (k p))))) atTop (𝓝 0) := by
    have h1 := (((h.a_ell_pow 4).const_mul 24).add ((ell_pow_div_sqrtL h.L_top 2).const_mul 2)).const_mul
      20000
    simpa using h1
  have hεη : 0 < ε*η^2 := by positivity
  filter_upwards [h.k_pos, h.kpos_le, h.L_top.eventually_ge_atTop 2, h.ell_top.eventually_ge_atTop 2,
    (h.a_ell_pow 1).eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)),
    sampleSize_large h.L_top h.k_pos c, h.cascadeCap_le, h.large.eventually_ge_atTop 1,
    hlim.eventually (gt_mem_nhds hεη)]
    with p hk hkp hL hl ha1 hn hM hka hsmall S hS ω hω
  rw [pow_one] at ha1
  exact drift_count hk hkp hL hl ha1 hn hM hka hη hε hε1 hsmall hω

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
