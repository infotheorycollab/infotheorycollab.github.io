import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.Vanish
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SsLimit
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.FourCounter

/-!
# Theorem 6(2): the vanishing-signal regime, half-subset selection and binary membership mechanisms
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology MeasureTheory WithLp

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ}

/-- The centering projection `Π = I - 11ᵀ/k`. -/
noncomputable def cenP (k : ℕ) : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => (if i = j then 1 else 0) - 1 / (k:ℝ)

/-- `c_k = M_k/(k-1)`. -/
noncomputable def critC (k : ℕ) : ℝ := criticalMk k / ((k:ℝ) - 1)

/-- The uniform `s`-Subset Selection channel `Q_s` at privacy level `ε`. -/
noncomputable def ssCh (hk : 1 ≤ k) {s : ℕ} (hs : s ≤ k) {ε : ℝ} (hε : 0 < ε) : DMC (Fin k) (Finset (Fin k)) :=
  stairCh (Real.one_lt_exp_iff.mpr hε) (layerD hk hs (Real.one_lt_exp_iff.mpr hε))

/-- Binary randomized response on the membership bit `1{x ∈ S}`. -/
noncomputable def memCh (S : Finset (Fin k)) (ε : ℝ) : DMC (Fin k) Bool where
  trans x b := (if (decide (x ∈ S)) = b then Real.exp ε else 1) / (Real.exp ε + 1)
  nonneg x b := by have := Real.exp_pos ε; split_ifs <;> positivity
  sum_one x := by
    have := Real.exp_pos ε
    by_cases h : x ∈ S <;> simp [h] <;> field_simp <;> ring

lemma indicator_sum (S : Finset (Fin k)) : ∑ i : Fin k, (if i ∈ S then (1:ℝ) else 0) = S.card := by simp

section Pattern
variable {α : Type*} [Fintype α] {Q : DMC (Fin k) α}

/-- Scores of a two-level output column. -/
lemma pat_score (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) {y : α} {c : ℝ} (hc : c ≠ 0) (S : Finset (Fin k))
    (h : ∀ i, Q.trans i y = c * (1 + δ * if i ∈ S then 1 else 0)) :
    qu Q y = c * (1 + δ * (S.card / k)) ∧
      ∀ i, vS Q δ y i = ((if i ∈ S then 1 else 0) - (S.card:ℝ) / k) / (1 + δ * (S.card / k)) := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hp : 0 < 1 + δ * ((S.card:ℝ) / k) := by positivity
  have h1 : qu Q y = c * (1 + δ * (S.card / k)) := by
    unfold qu
    simp only [h]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, indicator_sum]
    simp; field_simp
  refine ⟨h1, fun i => ?_⟩
  unfold vS
  rw [h1, if_neg (mul_ne_zero hc hp.ne'), h]
  field_simp; ring

end Pattern

section Layer
variable {s : ℕ} {ε : ℝ}

lemma ssCh_ldp (hk : 1 ≤ k) (hs : s ≤ k) (hε : 0 < ε) : IsEpsLDP ε (ssCh hk hs hε) :=
  staircaseChannel_isEpsLDP hε _ (layerD hk hs (Real.one_lt_exp_iff.mpr hε)).2

/-- Score matrix of a uniform layer, summed form. -/
lemma GM_ssCh (hk : 1 ≤ k) (hs : s ≤ k) (hε : 0 < ε) (i j : Fin k) :
    GM (ssCh hk hs hε) (Real.exp ε - 1) i j = ∑ S : Finset (Fin k), layerW k s (Real.exp ε) S *
      ((((if i ∈ S then 1 else 0) - (s:ℝ) / k) * ((if j ∈ S then 1 else 0) - (s:ℝ) / k)) / (1 + (Real.exp ε - 1) * (s / k))) := by
  have hE := Real.one_lt_exp_iff.mpr hε
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hδ : 0 < Real.exp ε - 1 := by linarith
  simp only [GM, Matrix.of_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hc : S.card = s
  · have hw : layerW k s (Real.exp ε) S ≠ 0 := by
      unfold layerW; rw [if_pos hc]
      have : (0:ℝ) < k.choose s := by exact_mod_cast Nat.choose_pos hs
      have h2 : 0 < (k:ℝ) + (Real.exp ε - 1) * s := by positivity
      positivity
    obtain ⟨h1, h2⟩ := pat_score (Q := ssCh hk hs hε) hk hδ (y := S) hw S fun i => by
      show layerW k s (Real.exp ε) S * staircasePattern (Real.exp ε) S i = _
      rw [staircasePattern_eq_one_add]
    rw [h1, h2, h2, hc]
    have hp : 0 < 1 + (Real.exp ε - 1) * ((s:ℝ) / k) := by positivity
    generalize 1 + (Real.exp ε - 1) * ((s:ℝ) / k) = D at hp
    field_simp
  · have hw : layerW k s (Real.exp ε) S = 0 := layerW_off s S hc
    have h1 : qu (ssCh hk hs hε) S = 0 := by
      unfold qu
      rw [Finset.sum_eq_zero fun i _ => ?_, zero_div]
      show layerW k s (Real.exp ε) S * _ = 0
      rw [hw, zero_mul]
    rw [h1, hw]; ring

lemma ssCh_trace (hk : 1 ≤ k) (hs : s ≤ k) (hε : 0 < ε) :
    (GM (ssCh hk hs hε) (Real.exp ε - 1)).trace = (s:ℝ) * (k - s) / k / (1 + (Real.exp ε - 1) * (s / k)) ^ 2 := by
  have hE := Real.one_lt_exp_iff.mpr hε
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hδ : 0 < Real.exp ε - 1 := by linarith
  have hp : 0 < 1 + (Real.exp ε - 1) * ((s:ℝ) / k) := by positivity
  simp only [Matrix.trace, Matrix.diag_apply, GM_ssCh]
  rw [Finset.sum_comm]
  have e : ∀ S : Finset (Fin k), ∑ i, layerW k s (Real.exp ε) S * ((((if i ∈ S then 1 else 0) - (s:ℝ) / k) *
      ((if i ∈ S then 1 else 0) - (s:ℝ) / k)) / (1 + (Real.exp ε - 1) * (s / k))) =
      layerW k s (Real.exp ε) S * ((s:ℝ) * (k - s) / k / (1 + (Real.exp ε - 1) * (s / k))) := by
    intro S
    by_cases hc : S.card = s
    · rw [← Finset.mul_sum, ← Finset.sum_div]
      have := (critical_indicator_proj_norm_sq hk S).1
      rw [hc] at this
      simp only [← sq]; rw [this]
    · rw [layerW_off s S hc]; simp
  simp only [e]
  rw [← Finset.sum_mul]
  have h1 : (∑ S : Finset (Fin k), layerW k s (Real.exp ε) S) * (1 + (Real.exp ε - 1) * (s / k)) = 1 := by
    have h2 := qu_sum hk (ssCh hk hs hε)
    refine Eq.trans ?_ h2
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold qu
    have : ∑ i, (ssCh hk hs hε).trans i S = layerW k s (Real.exp ε) S * (k + (Real.exp ε - 1) * S.card) := by
      show ∑ i, layerW k s (Real.exp ε) S * staircasePattern (Real.exp ε) S i = _
      rw [← Finset.mul_sum, sum_staircasePattern_eq]
    rw [this]
    by_cases hc : S.card = s
    · rw [hc]; field_simp
    · rw [layerW_off s S hc]; simp
  rw [eq_div_iff (pow_pos hp 2).ne']
  generalize 1 + (Real.exp ε - 1) * ((s:ℝ) / k) = D at *
  calc _ = ((∑ S : Finset (Fin k), layerW k s (Real.exp ε) S) * D) * ((s:ℝ) * (k - s) / k) := by field_simp
    _ = _ := by rw [h1, one_mul]

/-- `G(Q_s) = s(k-s)/(k(k-1)(1+δs/k)²) Π`. -/
theorem GM_ssCh_eq (hk : 2 ≤ k) (hs : s ≤ k) (hε : 0 < ε) :
    GM (ssCh (by omega : 1 ≤ k) hs hε) (Real.exp ε - 1) =
      ((s:ℝ) * (k - s) / (k * (k - 1)) / (1 + (Real.exp ε - 1) * (s / k)) ^ 2) • cenP k := by
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0:ℝ) < (k:ℝ) - 1 := by linarith
  have hE := Real.one_lt_exp_iff.mpr hε
  have hp : 0 < 1 + (Real.exp ε - 1) * ((s:ℝ) / k) := by
    have : 0 < Real.exp ε - 1 := by linarith
    positivity
  have hsym : ∀ (π : Equiv.Perm (Fin k)) r c, GM (ssCh (by omega : 1 ≤ k) hs hε) (Real.exp ε - 1) (π r) (π c) =
      GM (ssCh (by omega : 1 ≤ k) hs hε) (Real.exp ε - 1) r c := by
    intro π r c
    rw [GM_ssCh, GM_ssCh, ← sum_map_perm π]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [layerW_sym s]
    simp
  have htot : ∑ r, ∑ c, GM (ssCh (by omega : 1 ≤ k) hs hε) (Real.exp ε - 1) r c = 0 :=
    Finset.sum_eq_zero fun r _ => GM_row (by omega) _ _ r
  ext r c
  rw [perm_invariant_entry hk hsym r c, htot, ssCh_trace, Matrix.smul_apply, smul_eq_mul]
  simp only [cenP, Matrix.of_apply]
  generalize 1 + (Real.exp ε - 1) * ((s:ℝ) / k) = D at *
  split_ifs <;> field_simp <;> ring

lemma ssRisk_le_ssCh (hk : 1 ≤ k) (hs : 1 ≤ s ∧ s < k) (hε : 0 < ε) (n : ℕ) :
    ssRisk k ε n ≤ minimaxRisk (ssCh hk hs.2.le hε) n := by
  have hE := Real.one_lt_exp_iff.mpr hε
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hch : (0:ℝ) < k.choose s := by exact_mod_cast Nat.choose_pos hs.2.le
  have h2 : 0 < (k:ℝ) + (Real.exp ε - 1) * s := by
    have : 0 < Real.exp ε - 1 := by linarith
    positivity
  exact ssRisk_le_of_commensurable hε hs _ ⟨(layerD hk hs.2.le hE).2, fun S h => layerW_off s S h⟩
    (c := (k : ℝ) / ((k.choose s : ℝ) * (k + (Real.exp ε - 1) * s))) (by positivity)
    (fun S => if S.card = s then 1 else 0)
    (fun S => by show layerW k s (Real.exp ε) S = _; unfold layerW; split_ifs <;> simp) n

end Layer

/-! ### Half-size subsets -/

/-- `s ∈ {⌊k/2⌋, ⌈k/2⌉}`. -/
def IsHalf (k s : ℕ) : Prop := s = k / 2 ∨ s = (k + 1) / 2

lemma IsHalf.range {s : ℕ} (hk : 2 ≤ k) (h : IsHalf k s) : 1 ≤ s ∧ s < k := by
  rcases h with h | h <;> omega

lemma IsHalf.prod {s : ℕ} (hk : 2 ≤ k) (h : IsHalf k s) : (s:ℝ) * (k - s) / k = criticalMk k := by
  have hr := h.range hk
  unfold criticalMk
  congr 1
  have : s * (k - s) = k * k / 4 := by
    rcases Nat.even_or_odd' k with ⟨m, hm | hm⟩
    · have hsm : s = m := by rcases h with h | h <;> omega
      subst hsm
      have e : k * k = 4 * (s * s) := by rw [hm]; ring
      rw [e, Nat.mul_div_cancel_left _ (by norm_num)]
      congr 1; omega
    · have hdiv : k * k / 4 = m * (m + 1) := by
        have e : k * k = 4 * (m * (m + 1)) + 1 := by rw [hm]; ring
        rw [e]; omega
      rw [hdiv]
      have : s = m ∨ s = m + 1 := by rcases h with h | h <;> omega
      rcases this with h' | h'
      · have : k - s = m + 1 := by omega
        rw [this, h']
      · have : k - s = m := by omega
        rw [this, h']; ring
  rw [← this, Nat.cast_mul, Nat.cast_sub hr.2.le]

lemma criticalMk_bounds (hk : 2 ≤ k) : 0 < criticalMk k ∧ criticalMk k ≤ k := by
  have hkr : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold criticalMk
  constructor
  · have : 0 < k * k / 4 := Nat.div_pos (by nlinarith) (by norm_num)
    have : (0:ℝ) < ((k * k / 4 : ℕ) : ℝ) := by exact_mod_cast this
    positivity
  · rw [div_le_iff₀ hkr]
    exact_mod_cast Nat.div_le_self (k * k) 4

lemma critC_pos (hk : 2 ≤ k) : 0 < critC k := by
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  exact div_pos (criticalMk_bounds hk).1 (by linarith)

/-! ### Theorem 6(2) -/

section Main
variable {ε : ℝ}

/-- Error scale of the expansion, `b δ + b^{3/2}` with `b = n δ²`. -/
noncomputable def vErr (ε : ℝ) (n : ℕ) : ℝ :=
  n * (Real.exp ε - 1) ^ 2 * (Real.exp ε - 1) + (n * (Real.exp ε - 1) ^ 2) ^ (3 / 2 : ℝ)

lemma vErr_eq (ε : ℝ) (n : ℕ) : vErr ε n = n * (Real.exp ε - 1) ^ 2 * (Real.exp ε - 1) +
    n * (Real.exp ε - 1) ^ 2 * Real.sqrt (n * (Real.exp ε - 1) ^ 2) := by
  unfold vErr
  have hb : (0:ℝ) ≤ n * (Real.exp ε - 1) ^ 2 := by positivity
  congr 1
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg hb (by norm_num) (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow]

lemma small_delta (hε : 0 < ε) {n : ℕ} (hn : 0 < n) (hb : n * (Real.exp ε - 1) ^ 2 ≤ 1 / 4) : Real.exp ε - 1 ≤ 1 / 2 := by
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hδ0 : 0 < Real.exp ε - 1 := by linarith [Real.one_lt_exp_iff.mpr hε]
  nlinarith [sq_nonneg (Real.exp ε - 1)]

lemma toReal_abs_le {R : ℝ≥0∞} {x e₁ e₂ e : ℝ} (hl : ENNReal.ofReal (x - e₁) ≤ R) (hu : R ≤ ENNReal.ofReal (x + e₂))
    (h1 : e₁ ≤ e) (h2 : e₂ ≤ e) (hx : 0 ≤ x + e₂) : R ≠ ∞ ∧ |R.toReal - x| ≤ e := by
  have ht : R ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  refine ⟨ht, abs_le.mpr ⟨?_, ?_⟩⟩
  · have := (ENNReal.ofReal_le_iff_le_toReal ht).mp hl; linarith
  · have := ENNReal.toReal_le_of_le_ofReal hx hu; linarith

lemma nonneg_of_bounds {R : ℝ≥0∞} {x u : ℝ} (hx : 0 < x) (h1 : ENNReal.ofReal x ≤ R) (h2 : R ≤ ENNReal.ofReal u) : 0 ≤ u := by
  by_contra h
  rw [ENNReal.ofReal_of_nonpos (by linarith)] at h2
  have := h1.trans h2
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this; linarith

/-- **Theorem 6(2), uniform expansion.** The constant depends only on `k`. -/
theorem vanishing_uniform (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ε : ℝ), 0 < n → 0 < ε →
    n * (Real.exp ε - 1) ^ 2 ≤ 1 / 4 → ∀ (m : ℕ) (Q : DMC (Fin k) (Fin m)), IsEpsLDP ε Q →
      minimaxRisk Q n ≠ ∞ ∧ |(minimaxRisk Q n).toReal -
        (Real.log k - n * (Real.exp ε - 1) ^ 2 / (2 * k) * (GM Q (Real.exp ε - 1)).trace)| ≤ C * vErr ε n := by
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨400 * k, by linarith, fun n ε hn hε hb m Q hQ => ?_⟩
  have hδ := small_delta hε hn hb
  have hδ0 : 0 < Real.exp ε - 1 := by linarith [Real.one_lt_exp_iff.mpr hε]
  have hl := (ENNReal.ofReal_le_ofReal (vBayes_lower (by omega) hε hδ hQ n)).trans (vBayes_le (by omega) hε hδ hQ n)
  have hu := vanish_upper (by omega) hε hQ hn (hb.trans (by norm_num))
  rw [← vErr_eq] at hu
  have he : 4 * (n * (Real.exp ε - 1) ^ 3) ≤ 400 * k * vErr ε n := by
    have h1 : (n:ℝ) * (Real.exp ε - 1) ^ 3 ≤ vErr ε n := by
      unfold vErr
      have : 0 ≤ ((n:ℝ) * (Real.exp ε - 1) ^ 2) ^ (3 / 2 : ℝ) := by positivity
      calc _ = n * (Real.exp ε - 1) ^ 2 * (Real.exp ε - 1) := by ring
        _ ≤ _ := by linarith
    have h0 : 0 ≤ vErr ε n := le_trans (by positivity) h1
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k - 1) h0]
  refine toReal_abs_le hl hu he le_rfl ?_
  -- the leading term is positive
  have hb0 : 0 < n * (Real.exp ε - 1) ^ 2 := mul_pos (by exact_mod_cast hn) (pow_pos hδ0 2)
  have h1 : (0:ℝ) ≤ vErr ε n := by unfold vErr; positivity
  have h2 : n * (Real.exp ε - 1) ^ 2 / (2 * k) * (GM Q (Real.exp ε - 1)).trace ≤ 1 / 8 := by
    have h3 := trace_GM_le (by omega) hε hQ
    have h4 := (criticalMk_bounds hk).2
    calc _ ≤ n * (Real.exp ε - 1) ^ 2 / (2 * k) * k := mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
      _ = n * (Real.exp ε - 1) ^ 2 / 2 := by field_simp
      _ ≤ _ := by linarith
  have h5 : (1:ℝ) / 2 ≤ Real.log k := by
    have := Real.log_le_log (by norm_num) hkr
    linarith [Real.log_two_gt_d9]
  have : 0 ≤ 400 * k * vErr ε n := by positivity
  linarith

lemma half_trace_ge (hk : 2 ≤ k) {s : ℕ} (hs : IsHalf k s) (hε : 0 < ε) :
    criticalMk k - 2 * (Real.exp ε - 1) * k ≤ (GM (ssCh (by omega : 1 ≤ k) (hs.range hk).2.le hε) (Real.exp ε - 1)).trace := by
  have hkr : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hδ0 : 0 < Real.exp ε - 1 := by linarith [Real.one_lt_exp_iff.mpr hε]
  rw [ssCh_trace, hs.prod hk]
  have hM := criticalMk_bounds hk
  set x := (Real.exp ε - 1) * ((s:ℝ) / k) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ Real.exp ε - 1 := by
    refine mul_le_of_le_one_right hδ0.le ((div_le_one hkr).mpr ?_)
    exact_mod_cast (hs.range hk).2.le
  rw [le_div_iff₀ (by positivity)]
  have h1 : (1 - 2 * x) * (1 + x) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hx0 hx0, mul_nonneg hx0 (mul_nonneg hx0 hx0)]
  have h2 : criticalMk k - 2 * (Real.exp ε - 1) * k ≤ criticalMk k * (1 - 2 * x) := by nlinarith [hM.1, hM.2]
  calc _ ≤ criticalMk k * (1 - 2 * x) * (1 + x) ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = criticalMk k * ((1 - 2 * x) * (1 + x) ^ 2) := by ring
    _ ≤ _ := mul_le_of_le_one_right hM.1.le h1

/-- **Theorem 6(2), optimal values.** Both unrestricted and Subset Selection risks have the sharp coefficient `M_k`. -/
theorem vanishing_values (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ε : ℝ), 0 < n → 0 < ε →
    n * (Real.exp ε - 1) ^ 2 ≤ 1 / 4 →
      (ldpRisk k ε n ≠ ∞ ∧ |(ldpRisk k ε n).toReal -
        (Real.log k - n * (Real.exp ε - 1) ^ 2 / (2 * k) * criticalMk k)| ≤ C * vErr ε n) ∧
      (ssRisk k ε n ≠ ∞ ∧ |(ssRisk k ε n).toReal -
        (Real.log k - n * (Real.exp ε - 1) ^ 2 / (2 * k) * criticalMk k)| ≤ C * vErr ε n) := by
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨401 * k, by linarith, fun n ε hn hε hb => ?_⟩
  have hδ := small_delta hε hn hb
  have hδ0 : 0 < Real.exp ε - 1 := by linarith [Real.one_lt_exp_iff.mpr hε]
  have hhalf : IsHalf k (k / 2) := Or.inl rfl
  have hb0 : 0 < n * (Real.exp ε - 1) ^ 2 := mul_pos (by exact_mod_cast hn) (pow_pos hδ0 2)
  have hv1 : n * (Real.exp ε - 1) ^ 2 * (Real.exp ε - 1) ≤ vErr ε n := by
    unfold vErr
    have : 0 ≤ ((n:ℝ) * (Real.exp ε - 1) ^ 2) ^ (3 / 2 : ℝ) := by positivity
    linarith
  have h0 : 0 ≤ vErr ε n := le_trans (by positivity) hv1
  have hl : ENNReal.ofReal (Real.log k - n * (Real.exp ε - 1) ^ 2 / (2 * k) * criticalMk k - 4 * (n * (Real.exp ε - 1) ^ 3)) ≤
      ldpRisk k ε n := by
    refine le_iInf fun m => le_iInf fun Q => le_iInf fun hQ => ?_
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (vBayes_le (by omega) hε hδ hQ n)
    refine le_trans ?_ (vBayes_lower (by omega) hε hδ hQ n)
    have := mul_le_mul_of_nonneg_left (trace_GM_le (by omega) hε hQ) (by positivity : 0 ≤ n * (Real.exp ε - 1) ^ 2 / (2 * k))
    linarith
  have hls := ldpRisk_le_ssRisk (k := k) hε.le n
  have hu : ssRisk k ε n ≤ ENNReal.ofReal (Real.log k - n * (Real.exp ε - 1) ^ 2 / (2 * k) * criticalMk k + 401 * k * vErr ε n) := by
    refine (ssRisk_le_ssCh (by omega) (hhalf.range hk) hε n).trans ((vanish_upper (by omega) hε (ssCh_ldp _ _ hε) hn (hb.trans (by norm_num))).trans
      (ENNReal.ofReal_le_ofReal ?_))
    rw [← vErr_eq]
    have h1 := mul_le_mul_of_nonneg_left (half_trace_ge hk hhalf hε) (by positivity : 0 ≤ n * (Real.exp ε - 1) ^ 2 / (2 * k))
    have h2 : n * (Real.exp ε - 1) ^ 2 / (2 * k) * (criticalMk k - 2 * (Real.exp ε - 1) * k) =
        n * (Real.exp ε - 1) ^ 2 / (2 * k) * criticalMk k - n * (Real.exp ε - 1) ^ 2 * (Real.exp ε - 1) := by field_simp
    rw [h2] at h1
    have h3 : vErr ε n ≤ k * vErr ε n := le_mul_of_one_le_left h0 (by linarith)
    linarith
  have he : 4 * (n * (Real.exp ε - 1) ^ 3) ≤ 401 * k * vErr ε n := by
    have e : (n:ℝ) * (Real.exp ε - 1) ^ 3 = n * (Real.exp ε - 1) ^ 2 * (Real.exp ε - 1) := by ring
    rw [e]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k - 1) h0]
  have hpos : 0 ≤ Real.log k - n * (Real.exp ε - 1) ^ 2 / (2 * k) * criticalMk k + 401 * k * vErr ε n := by
    have h2 : n * (Real.exp ε - 1) ^ 2 / (2 * k) * criticalMk k ≤ 1 / 8 := by
      calc _ ≤ n * (Real.exp ε - 1) ^ 2 / (2 * k) * k := mul_le_mul_of_nonneg_left (criticalMk_bounds hk).2 (by positivity)
        _ = n * (Real.exp ε - 1) ^ 2 / 2 := by field_simp
        _ ≤ _ := by linarith
    have h5 : (1:ℝ) / 2 ≤ Real.log k := by
      have := Real.log_le_log (by norm_num) hkr
      linarith [Real.log_two_gt_d9]
    have : 0 ≤ 401 * k * vErr ε n := by positivity
    linarith
  exact ⟨toReal_abs_le hl (hls.trans hu) he le_rfl hpos, toReal_abs_le (hl.trans hls) hu he le_rfl hpos⟩

lemma vErr_ratio {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hb : Tendsto (fun n : ℕ => (n:ℝ) * (Real.exp (ε n) - 1) ^ 2) atTop (𝓝 0)) (C : ℝ) :
    Tendsto (fun n : ℕ => C * vErr (ε n) n / (n * (Real.exp (ε n) - 1) ^ 2)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ => Real.sqrt (n * (Real.exp (ε n) - 1) ^ 2)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hb; rwa [Real.sqrt_zero] at this
  have hδ : Tendsto (fun n => Real.exp (ε n) - 1) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hsq
    · linarith [Real.one_lt_exp_iff.mpr (hε n)]
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
      exact Real.le_sqrt_of_sq_le (le_mul_of_one_le_left (sq_nonneg _) hnr)
  have h := (hδ.add hsq).const_mul C
  rw [add_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hδ0 : 0 < Real.exp (ε n) - 1 := by linarith [Real.one_lt_exp_iff.mpr (hε n)]
  rw [vErr_eq]
  have : (n:ℝ) * (Real.exp (ε n) - 1) ^ 2 ≠ 0 := by positivity
  generalize Real.sqrt (n * (Real.exp (ε n) - 1) ^ 2) = t
  field_simp

/-- **Theorem 6(2), attainment of the sharp coefficient.** -/
theorem vanishing_attain_iff (hk : 2 ≤ k) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hb : Tendsto (fun n : ℕ => (n:ℝ) * (Real.exp (ε n) - 1) ^ 2) atTop (𝓝 0))
    {m : ℕ → ℕ} (Q : ∀ n, DMC (Fin k) (Fin (m n))) (hQ : ∀ n, IsEpsLDP (ε n) (Q n)) :
    Tendsto (fun n : ℕ => (Real.log k - (minimaxRisk (Q n) n).toReal) / (n * (Real.exp (ε n) - 1) ^ 2)) atTop
      (𝓝 (criticalMk k / (2 * k))) ↔
    Tendsto (fun n => (GM (Q n) (Real.exp (ε n) - 1)).trace) atTop (𝓝 (criticalMk k)) := by
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨C, hC, h⟩ := vanishing_uniform hk
  have hdiff : Tendsto (fun n : ℕ => (Real.log k - (minimaxRisk (Q n) n).toReal) / (n * (Real.exp (ε n) - 1) ^ 2) -
      (GM (Q n) (Real.exp (ε n) - 1)).trace / (2 * k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (vErr_ratio hε hb C)
    filter_upwards [eventually_gt_atTop 0, hb.eventually_le_const (by norm_num : (0:ℝ) < 1 / 4)] with n hn hb1
    have h1 := (h n (ε n) hn (hε n) hb1 (m n) (Q n) (hQ n)).2
    have hδ0 : 0 < Real.exp (ε n) - 1 := by linarith [Real.one_lt_exp_iff.mpr (hε n)]
    have hb0 : 0 < (n:ℝ) * (Real.exp (ε n) - 1) ^ 2 := mul_pos (by exact_mod_cast hn) (pow_pos hδ0 2)
    rw [Real.norm_eq_abs, le_div_iff₀ hb0]
    refine le_trans (le_of_eq ?_) h1
    generalize (n:ℝ) * (Real.exp (ε n) - 1) ^ 2 = b at *
    nth_rewrite 2 [← abs_of_pos hb0]
    rw [← abs_mul, ← abs_neg]
    congr 1; field_simp; ring
  constructor
  · intro h1
    have := ((h1.sub hdiff).const_mul (2 * (k:ℝ)))
    rw [sub_zero, mul_div_cancel₀ _ (by positivity : (2 * (k:ℝ)) ≠ 0)] at this
    refine this.congr fun n => ?_
    rw [sub_sub_cancel, mul_div_cancel₀ _ (by positivity : (2 * (k:ℝ)) ≠ 0)]
  · intro h1
    have := hdiff.add (h1.div_const (2 * (k:ℝ)))
    rw [zero_add] at this
    exact this.congr fun n => by ring

end Main

/-! ### Binary membership mechanisms -/

section Mem
variable {ε : ℝ}

/-- Limit score matrix `Π 1_S 1_Sᵀ Π`. -/
noncomputable def memG (S : Finset (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.vecMulVec (fun i => (if i ∈ S then (1:ℝ) else 0) - S.card / k) fun i => (if i ∈ S then (1:ℝ) else 0) - S.card / k

lemma memCh_ldp (S : Finset (Fin k)) (hε : 0 ≤ ε) : IsEpsLDP ε (memCh S ε) := by
  intro x x' b
  have h1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have h0 := Real.exp_pos ε
  simp only [memCh]
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  split_ifs <;> nlinarith

lemma GM_memCh (hk : 1 ≤ k) (S : Finset (Fin k)) (hε : 0 < ε) :
    GM (memCh S ε) (Real.exp ε - 1) = ((1 / (Real.exp ε + 1)) * (1 / (1 + (Real.exp ε - 1) * (S.card / k)) +
      1 / (1 + (Real.exp ε - 1) * (1 - S.card / k)))) • memG S := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hE := Real.one_lt_exp_iff.mpr hε
  have hδ : 0 < Real.exp ε - 1 := by linarith
  have hc : (1:ℝ) / (Real.exp ε + 1) ≠ 0 := by positivity
  have hcard : ((Sᶜ.card : ℕ) : ℝ) / k = 1 - S.card / k := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using S.card_le_univ)]; field_simp
  obtain ⟨a1, a2⟩ := pat_score (Q := memCh S ε) hk hδ (y := true) hc S fun i => by
    simp only [memCh]; by_cases h : i ∈ S <;> simp [h] <;> ring
  obtain ⟨b1, b2⟩ := pat_score (Q := memCh S ε) hk hδ (y := false) hc Sᶜ fun i => by
    simp only [memCh]; by_cases h : i ∈ S <;> simp [h] <;> ring
  rw [hcard] at b1 b2
  have hsk : (S.card : ℝ) / k ≤ 1 := (div_le_one hkr).mpr (by exact_mod_cast (by simpa using S.card_le_univ))
  have p1 : 0 < 1 + (Real.exp ε - 1) * ((S.card:ℝ) / k) := by positivity
  have p2 : 0 < 1 + (Real.exp ε - 1) * (1 - (S.card:ℝ) / k) := by
    have := mul_nonneg hδ.le (by linarith : 0 ≤ 1 - (S.card:ℝ) / k); linarith
  ext i j
  simp only [GM, Matrix.of_apply, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul, memG, Matrix.vecMulVec_apply]
  rw [a1, b1, a2, a2, b2, b2]
  have e : ∀ l : Fin k, (if l ∈ Sᶜ then (1:ℝ) else 0) = 1 - if l ∈ S then 1 else 0 := fun l => by
    by_cases h : l ∈ S <;> simp [h]
  rw [e, e]
  generalize (if i ∈ S then (1:ℝ) else 0) = u
  generalize (if j ∈ S then (1:ℝ) else 0) = v
  have hE1 : Real.exp ε + 1 ≠ 0 := by positivity
  generalize Real.exp ε + 1 = e1 at *
  generalize Real.exp ε - 1 = d at *
  generalize (S.card:ℝ) / k = r at *
  generalize h1 : 1 + d * r = D1 at *
  generalize h2 : 1 + d * (1 - r) = D2 at *
  field_simp; ring

lemma memG_trace (hk : 1 ≤ k) (S : Finset (Fin k)) : (memG S).trace = (S.card:ℝ) * (k - S.card) / k := by
  rw [← (critical_indicator_proj_norm_sq hk S).1]
  simp only [Matrix.trace, Matrix.diag_apply, memG, Matrix.vecMulVec_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma GM_memCh_tendsto (hk : 1 ≤ k) (S : Finset (Fin k)) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hδ : Tendsto (fun n => Real.exp (ε n) - 1) atTop (𝓝 0)) :
    Tendsto (fun n => GM (memCh S (ε n)) (Real.exp (ε n) - 1)) atTop (𝓝 (memG S)) := by
  simp only [GM_memCh hk S (hε _)]
  have h1 : Tendsto (fun d : ℝ => (1 / (d + 2)) * (1 / (1 + d * ((S.card:ℝ) / k)) + 1 / (1 + d * (1 - (S.card:ℝ) / k)))) (𝓝 0) (𝓝 1) := by
    have hf : ∀ c : ℝ, Tendsto (fun d : ℝ => 1 / (1 + d * c)) (𝓝 0) (𝓝 (1 / (1 + 0 * c))) := fun c =>
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_id.mul_const c)) (by norm_num)
    have hg : Tendsto (fun d : ℝ => 1 / (d + 2)) (𝓝 0) (𝓝 (1 / (0 + 2))) :=
      tendsto_const_nhds.div (tendsto_id.add_const 2) (by norm_num)
    have h := hg.mul ((hf ((S.card:ℝ) / k)).add (hf (1 - (S.card:ℝ) / k)))
    have e : (1:ℝ) / (0 + 2) * (1 / (1 + 0 * ((S.card:ℝ) / k)) + 1 / (1 + 0 * (1 - (S.card:ℝ) / k))) = 1 := by norm_num
    rwa [e] at h
  have h2 := (h1.comp hδ).smul_const (memG S)
  rw [one_smul] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp]
  congr 3; ring

lemma memG_rank_le (S : Finset (Fin k)) : (memG S).rank ≤ 1 := Matrix.rank_vecMulVec_le _ _

end Mem

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
