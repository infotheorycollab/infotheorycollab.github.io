import InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersionSupport.Achievability

/-!
# The rate-distortion function up to and just above the critical distortion
-/

open scoped BigOperators Real
open Finset InfoTheory.Known.MarkovSource InfoTheory.Bridge

namespace InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion

lemma probDist_ext {α : Type*} [Fintype α] {P R : ProbDist α} (h : P.pmf = R.pmf) : P = R := by
  obtain ⟨f, _, _⟩ := P
  obtain ⟨g, _, _⟩ := R
  subst h
  rfl

/-- Entropy is at most cross entropy, in nats. -/
lemma entropy_le_cross {α : Type*} [Fintype α] (P : ProbDist α) (R : α → ℝ) (hR : ∀ a, 0 < R a)
    (hsum : ∑ a, R a ≤ 1) :
    shannonEntropy P * Real.log 2 ≤ ∑ a, P.pmf a * (-Real.log (R a)) := by
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h := Known.gibbs_sum univ P.pmf R (fun a _ => (hR a).le) (fun a _ _ => hR a)
    (by rw [P.sum_one]; exact hsum)
  have e : ∑ a, (if P.pmf a ≤ 0 then 0 else P.pmf a * Real.log (P.pmf a / R a)) =
      ∑ a, P.pmf a * (-Real.log (R a)) - shannonEntropy P * Real.log 2 := by
    rw [shannonEntropy, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    unfold negPLogP log2
    split_ifs with h0
    · rw [le_antisymm h0 (P.nonneg a)]; ring
    · rw [Real.log_div (by linarith) (hR a).ne']; field_simp; ring
  linarith

set_option maxHeartbeats 1000000 in
/-- **From a code to a test channel.** -/
theorem code_rate {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 ≤ D)
    {M : ℕ} (hM : 0 < M) (c : Fin M → Word n) :
    Real.log 2 * rateDistortion (bsmsBlock p h0 h1 n) (hammingAvg n) D ≤
      Real.log 2 + Real.log M + failProb p n D c * (n * Real.log 2) := by
  classical
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hMR
  set P := bsmsBlock p h0 h1 n with hP
  have hP0 : ∀ x, 0 ≤ P.pmf x := P.nonneg
  let enc : Word n → Word n := fun x =>
    if h : ∃ m, (hammingDist x (c m) : ℝ) ≤ n * D then c h.choose else x
  let J : ProbDist (Word n × Word n) := P.map fun x => (x, enc x)
  have hfst : J.fst = P := by
    have : ∀ x, J.fst.pmf x = P.pmf x := by
      intro x
      simp only [J, ProbDist.fst, ProbDist.map, Prod.mk.injEq]
      rw [sum_comm, sum_eq_single x]
      · simp
      · intro x' _ hne; exact sum_eq_zero fun b _ => by simp [hne]
      · intro h'; exact absurd (mem_univ _) h'
    exact probDist_ext (funext this)
  have hdist : ∑ xy : Word n × Word n, J.pmf xy * (hammingAvg n).dist xy.1 xy.2 ≤ D := by
    simp only [J]
    rw [sum_map_mul]
    calc ∑ x, P.pmf x * (hammingAvg n).dist x (enc x) ≤ ∑ x, P.pmf x * D := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hP0 x)
          change (hammingDist x (enc x) : ℝ) / n ≤ D
          rw [div_le_iff₀ hnR]
          by_cases h : ∃ m, (hammingDist x (c m) : ℝ) ≤ n * D
          · simp only [enc, dif_pos h]; linarith [h.choose_spec]
          · simp only [enc, dif_neg h, hammingDist_self]; simp; positivity
      _ = D := by rw [← sum_mul, P.sum_one, one_mul]
  have hrd : rateDistortion P (hammingAvg n) D ≤ mutualInfo J :=
    csInf_le ⟨0, by rintro r ⟨Q', -, -, rfl⟩; exact Bridge.mutualInfo_nonneg Q'⟩ ⟨J, hfst, hdist, rfl⟩
  have hI := Known.mutualInfo_le_entropy_snd J
  -- reference law
  let R : Word n → ℝ := fun y =>
    1 / 2 * ((∑ m, if c m = y then (1 : ℝ) else 0) / M) + 1 / 2 * (1 / 2 ^ n)
  have hR1 : ∀ y, 1 / 2 * (1 / 2 ^ n) ≤ R y := by
    intro y
    have : 0 ≤ 1 / 2 * ((∑ m, if c m = y then (1 : ℝ) else 0) / M) := by positivity
    simp only [R]; linarith
  have hRpos : ∀ y, 0 < R y := fun y => lt_of_lt_of_le (by positivity) (hR1 y)
  have hRc : ∀ m, 1 / 2 * (1 / (M : ℝ)) ≤ R (c m) := by
    intro m
    have h2 : (1 : ℝ) ≤ ∑ m', if c m' = c m then (1 : ℝ) else 0 := by
      refine le_trans (by simp) (single_le_sum (f := fun m' => if c m' = c m then (1 : ℝ) else 0)
        (fun m' _ => by split_ifs <;> norm_num) (mem_univ m))
    have h3 : 1 / (M : ℝ) ≤ (∑ m', if c m' = c m then (1 : ℝ) else 0) / M := by gcongr
    have h4 : (0 : ℝ) ≤ 1 / 2 * (1 / 2 ^ n) := by positivity
    simp only [R]; linarith
  have hRs : ∑ y, R y ≤ 1 := by
    simp only [R]
    rw [sum_add_distrib, ← mul_sum, ← sum_div, sum_comm]
    simp only [sum_ite_eq, mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_bool]
    push_cast
    have : (M : ℝ) ≠ 0 := by positivity
    field_simp
    norm_num
  have hcross := entropy_le_cross J.snd R hRpos hRs
  have hpush : ∑ y, J.snd.pmf y * (-Real.log (R y)) = ∑ x, P.pmf x * (-Real.log (R (enc x))) := by
    have := sum_map_mul (fun x => (x, enc x)) P (fun xy : Word n × Word n => -Real.log (R xy.2))
    rw [← this, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [ProbDist.snd, J, sum_mul]
  have hx : ∀ x, -Real.log (R (enc x)) ≤ Real.log 2 + Real.log M +
      (if ∀ m, (n : ℝ) * D < hammingDist x (c m) then n * Real.log 2 else 0) := by
    intro x
    by_cases h : ∃ m, (hammingDist x (c m) : ℝ) ≤ n * D
    · have hne : ¬ ∀ m, (n : ℝ) * D < hammingDist x (c m) := by push Not; exact h
      rw [if_neg hne]
      simp only [enc, dif_pos h]
      have := Real.log_le_log (by positivity) (hRc h.choose)
      rw [Real.log_mul (by norm_num) (by positivity), one_div, one_div, Real.log_inv,
        Real.log_inv] at this
      linarith
    · have hall : ∀ m, (n : ℝ) * D < hammingDist x (c m) := by push Not at h; exact h
      rw [if_pos hall]
      have := Real.log_le_log (by positivity) (hR1 (enc x))
      rw [Real.log_mul (by norm_num) (by positivity), one_div, one_div, Real.log_inv,
        Real.log_inv, Real.log_pow] at this
      linarith
  have hfinal : ∑ x, P.pmf x * (-Real.log (R (enc x))) ≤
      Real.log 2 + Real.log M + failProb p n D c * (n * Real.log 2) := by
    calc _ ≤ ∑ x, P.pmf x * (Real.log 2 + Real.log M +
          (if ∀ m, (n : ℝ) * D < hammingDist x (c m) then n * Real.log 2 else 0)) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hx x) (hP0 x)
      _ = _ := by
          simp_rw [mul_add _ (Real.log 2 + Real.log M)]
          rw [sum_add_distrib, ← sum_mul, P.sum_one, one_mul, failProb, sum_mul]
          congr 1
          refine sum_congr rfl fun x _ => ?_
          split_ifs
          · rfl
          · simp
  have h5 := mul_le_mul_of_nonneg_right (hrd.trans hI) hl2.le
  rw [hpush] at hcross
  linarith

/-- With `M = 0` every word fails. -/
lemma Mstar_pos {p : ℝ} {n : ℕ} {D ε : ℝ} (hD : 0 ≤ D) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    0 < Mstar p n D ε := by
  obtain ⟨c, hc⟩ := Mstar_spec (p := p) (n := n) hD hε0
  by_contra h
  have h2 : Mstar p n D ε = 0 := by omega
  have : IsEmpty (Fin (Mstar p n D ε)) := by rw [h2]; infer_instance
  have h3 : failProb p n D c = 1 := by
    rw [failProb, ← bsmsPmf_sum p n]
    exact sum_congr rfl fun x _ => if_pos fun m => (this.false m).elim
  linarith

/-- The Shannon lower bound in nats. -/
theorem slb_nats {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {D : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ 1 / 2) :
    Real.binEntropy p - Real.binEntropy D ≤ Rnat p h0 h1 D := by
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h := mul_le_mul_of_nonneg_left (shannon_lower_bound h0 h1 hD0 hD) hl2.le
  rw [Known.binaryEntropy_eq_binEntropy h0 h1,
    Known.binaryEntropy_eq_binEntropy hD0 (by linarith)] at h
  refine le_trans (le_of_eq ?_) h
  field_simp

set_option maxHeartbeats 1000000 in
/-- Operational upper bound on the rate-distortion function. -/
theorem Rnat_le {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {d₀ : ℝ} (h0 : 0 < d₀)
    (h1 : d₀ ≤ criticalDistortion p) {D : ℝ} (hD0 : d₀ ≤ D)
    (hD1 : D ≤ criticalDistortion p + δ₀ p d₀) :
    Rnat p hp0.le (by linarith) D ≤ Real.binEntropy p - Real.binEntropy D +
      C₇ p d₀ * (max 0 (D - criticalDistortion p)) ^ 2 := by
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hDpos : 0 < D := by linarith
  refine le_of_forall_pos_le_add fun η hη => ?_
  set ε := min (1 / 2) (η / (2 * Real.log 2)) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hεη : ε * Real.log 2 ≤ η / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (η / (2 * Real.log 2))) hl2.le
    rwa [show η / (2 * Real.log 2) * Real.log 2 = η / 2 by field_simp] at this
  obtain ⟨K, hK0, n₀, hach⟩ := achievability hp0 hp hε0 h0 h1
  set B := Real.sqrt (V p) * |Qinv ε| + 1 with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨n₁, hn1⟩ := exists_nat_ge (((Real.log 2 + K + B) / (η / 2)) ^ 2)
  set n := max (max n₀ n₁) 1 with hn
  have hnn0 : n₀ ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have hnn1 : n₁ ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hnpos : 0 < n := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hsn1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact_mod_cast hnpos
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnR.le
  have hA := hach n hnn0 D hD0 hD1 ε le_rfl (by linarith)
  obtain ⟨c, hc⟩ := Mstar_spec (p := p) (n := n) (D := D) (ε := ε) hDpos.le hε0.le
  have hM := Mstar_pos (p := p) (n := n) hDpos.le hε0.le (by linarith : ε < 1)
  have hR := code_rate hp0.le (by linarith : p ≤ 1) hnpos hDpos.le hM c
  have hbl := mul_le_mul_of_nonneg_left
    (rateDistortion_le_block hp0.le (by linarith : p ≤ 1) D hnpos) hl2.le
  have hf := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (n : ℝ) * Real.log 2)
  set m := (max 0 (D - criticalDistortion p)) ^ 2 with hm
  have hlog : Real.log n / 2 ≤ Real.sqrt n := by
    have := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt n by linarith)
    rw [Real.log_sqrt hnR.le] at this; linarith
  have hsV : Real.sqrt (n * V p) * Qinv ε ≤ Real.sqrt n * (Real.sqrt (V p) * |Qinv ε|) := by
    rw [Real.sqrt_mul hnR.le, mul_assoc]
    gcongr
    exact le_abs_self _
  have hbig : Real.sqrt n * (Real.log 2 + K + B) ≤ n * (η / 2) := by
    have h2 := Real.le_sqrt_of_sq_le (hn1.trans (by exact_mod_cast hnn1 : (n₁ : ℝ) ≤ n))
    rw [div_le_iff₀ (by positivity)] at h2
    calc _ ≤ Real.sqrt n * (Real.sqrt n * (η / 2)) := by gcongr
      _ = _ := by rw [← mul_assoc, hsq]
  have hsm : Real.log 2 + K ≤ Real.sqrt n * (Real.log 2 + K) :=
    le_mul_of_one_le_left (by positivity) hsn1
  have hexp : Real.sqrt n * (Real.log 2 + K + B) = Real.sqrt n * (Real.log 2 + K) +
      Real.sqrt n * (Real.sqrt (V p) * |Qinv ε|) + Real.sqrt n := by rw [hB]; ring
  have hεn := mul_le_mul_of_nonneg_left hεη hnR.le
  have htot : Real.log 2 * rateDistortion (bsmsBlock p hp0.le (by linarith) n) (hammingAvg n) D ≤
      n * (Real.binEntropy p - Real.binEntropy D + C₇ p d₀ * m + η) := by
    rw [Lexp] at hA
    have e1 : ε * (n * Real.log 2) = n * (ε * Real.log 2) := by ring
    have e2 : C₇ p d₀ * (n * m) = n * (C₇ p d₀ * m) := by ring
    rw [e1] at hf
    rw [e2] at hA
    have e3 : n * (Real.binEntropy p - Real.binEntropy D + C₇ p d₀ * m + η) =
      n * (Real.binEntropy p - Real.binEntropy D) + n * (C₇ p d₀ * m) + n * (η / 2) +
        n * (η / 2) := by ring
    rw [e3]
    linarith
  refine hbl.trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hnR]
  linarith

/-- **`R(D) = h(p) - h(D)` for `0 ≤ D ≤ D_c`** (Gray). -/
theorem gray_formula {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : D ≤ criticalDistortion p) :
    Rnat p hp0.le (by linarith) D = Real.binEntropy p - Real.binEntropy D := by
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hDh := criticalDistortion_lt_half hp0 hp
  refine le_antisymm ?_ (slb_nats _ _ hD0 (by linarith))
  rcases hD0.eq_or_lt with h | h
  · subst h
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨m, hm⟩ := exists_nat_ge (Real.log 2 / η)
    have h1 := rateDistortion_le_block hp0.le (by linarith : p ≤ 1) 0 (Nat.succ_pos m)
    have h2 := rateDistortion_le_shannonEntropy (bsmsBlock p hp0.le (by linarith) (m + 1))
      (hammingAvg (m + 1)) (D := 0) (fun x => ⟨x, by simp [hammingAvg]⟩)
    rw [entropy_bsmsBlock, Known.binaryEntropy_eq_binEntropy hp0.le (by linarith)] at h2
    have hmR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (div_le_div_of_nonneg_right h2 hmR.le)) hl2.le
    refine h3.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hmR, Real.binEntropy_zero]
    have h4 : 0 ≤ Real.binEntropy p := Real.binEntropy_nonneg hp0.le (by linarith)
    rw [div_le_iff₀ hη] at hm
    have h5 : Real.log 2 * (1 + m * (Real.binEntropy p / Real.log 2)) =
      Real.log 2 + m * Real.binEntropy p := by field_simp
    rw [h5]; push_cast
    nlinarith
  · have hδ : 0 ≤ δ₀ p D := le_min (by positivity) (by linarith [Dc_lt hp0 hp])
    have := Rnat_le hp0 hp h hD le_rfl (by linarith)
    rw [max_eq_left (by linarith)] at this
    simpa using this

end InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion
