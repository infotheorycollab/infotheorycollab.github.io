import InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersionSupport.Shell
import InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersionSupport.Converse

/-!
# Achievability
-/

open scoped BigOperators Real
open Finset InfoTheory.Known.MarkovSource

namespace InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion

/-- The transition count has atoms of size at most `C₂/√n`. -/
lemma source_atom {p d₀ : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (h0 : 0 < d₀)
    (h1 : d₀ ≤ criticalDistortion p) {n : ℕ} (hn : 3 ≤ n) (f : ℕ) :
    ∑ x : Word n, (if trans x = f then bsmsPmf p n x else 0) ≤ C₂ d₀ / Real.sqrt n := by
  have hd : d₀ < 1 / 2 := lt_of_le_of_lt h1 (criticalDistortion_lt_half hp0 hp)
  have hA := (A_nonneg_iff hp0 hp hd).2 h1
  have e : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
  have hde : d₀ * Real.exp (-1) ≤ d₀ := mul_le_of_le_one_right h0.le e
  have h := count_given_path hp0 hp hA h0 hd.le (d' := d₀) (by linarith) (by linarith) hn
    (fun _ => 1) (fun _ => zero_le_one) f
  simp only [one_mul] at h
  rw [bsmsPmf_sum, mul_one] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun x _ => ?_
  rw [sum_hx hp hd (by omega) x]

/-- `exp(-c e^u) ≤ e^{-u}/c`. -/
lemma exp_exp_le {c : ℝ} (hc : 0 < c) (u : ℝ) :
    Real.exp (-(c * Real.exp u)) ≤ Real.exp (-u) / c := by
  have h := Real.add_one_le_exp (c * Real.exp u)
  have hpos : 0 < c * Real.exp u := by positivity
  rw [Real.exp_neg, Real.exp_neg, ← one_div, ← one_div, div_div, div_le_div_iff₀ (Real.exp_pos _)
    (by positivity)]
  nlinarith

/-- The constant `C₉`. -/
noncomputable def C₉ (p d₀ : ℝ) : ℝ :=
  6 * C₂ d₀ * (2 / τ p d₀ + 1 / (1 - Real.exp (-(slope p / (4 * C₇ p d₀))))) +
    C₂ d₀ / cst p d₀ * (1 / (1 - Real.exp (-(slope p / 2))))

lemma τ_pos {p d₀ : ℝ} (hp : 0 < p) (h0 : 0 < d₀) : 0 < τ p d₀ := by
  unfold τ; positivity

lemma one_sub_exp_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-x) := by
  have : Real.exp (-x) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  linarith

lemma C₉_nonneg {p d₀ : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (h0 : 0 < d₀) (h1 : d₀ < 1) :
    0 ≤ C₉ p d₀ := by
  have a := slope_pos hp0 hp
  have b := C₇_pos hp0 h0 h1
  have c := C₂_pos h0
  have e := cst_pos p d₀
  have f := τ_pos hp0 h0
  have g := one_sub_exp_pos (show 0 < slope p / (4 * C₇ p d₀) by positivity)
  have h := one_sub_exp_pos (show 0 < slope p / 2 by positivity)
  unfold C₉; positivity

set_option maxHeartbeats 2000000 in
/-- **Codes from the posterior shell bound.** -/
theorem code_exists {p d₀ : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (h0 : 0 < d₀)
    (h1 : d₀ ≤ criticalDistortion p) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ D d, d₀ ≤ d → d ≤ criticalDistortion p → ∀ k : ℕ,
      (k : ℝ) ≤ n * D → |(k : ℝ) - n * d| ≤ n * (p * d₀ / 8) + 1 → ∀ (b : ℝ) (M : ℕ),
      Real.sqrt n * wt d n k * Real.exp (b + C₇ p d₀ * (((k : ℝ) - n * d) ^ 2 / n)) ≤ M →
      ∃ c : Fin M → Word n, failProb p n D c ≤ tail p n b + C₉ p d₀ / Real.sqrt n := by
  classical
  obtain ⟨n₀, hn03, hsh⟩ := posterior_shell hp0 hp h0
  refine ⟨n₀, hn03, fun n hn D d hd0 hdc k hkD hk b M hM => ?_⟩
  have hn3 : 3 ≤ n := hn03.trans hn
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnR
  have hd : d < 1 / 2 := lt_of_le_of_lt hdc (criticalDistortion_lt_half hp0 hp)
  have hdpos : 0 < d := by linarith
  have hA := (A_nonneg_iff hp0 hp hd).2 hdc
  have ha := slope_pos hp0 hp
  have h7 := C₇_pos hp0 h0 (by linarith : d₀ < 1)
  have h2 := C₂_pos h0
  have hc := cst_pos p d₀
  have hτ := τ_pos hp0 h0
  have hP : ∀ x : Word n, 0 < bsmsPmf p n x := fun x => bsmsPmf_pos hp0 (by linarith) x
  have hinfo : ∀ x : Word n, info p n x = infF p n (trans x) := fun x =>
    info_eq hp0 (by linarith) hnpos x
  have hwk := wt_pos hdpos (by linarith : d < 1) n k
  have hR0 : ∀ y : Word n, 0 ≤ Qlaw p d y := fun y => Qlaw_nonneg hA y
  obtain ⟨c, hcode⟩ := random_coding hp0.le (by linarith) D (fun y : Word n => Qlaw p d y) hR0
    (sum_Qlaw n) M
  refine ⟨c, hcode.trans ?_⟩
  let g : ℕ → ℝ := fun f => b - infF p n f
  let tf : ℕ → ℝ := fun f => max 0 (min (τ p d₀ * n) (g f / (2 * C₇ p d₀)))
  have htf0 : ∀ f, 0 ≤ tf f := fun f => le_max_left _ _
  have htf1 : ∀ f, tf f ≤ τ p d₀ * n := fun f => max_le (by positivity) (min_le_left _ _)
  choose E hE1 hE2 using fun f => hsh n hn d hd0 hdc (tf f) (htf0 f) (htf1 f)
  let S := (range n).filter fun f : ℕ => infF p n f ≤ b
  have hgS : ∀ f ∈ S, 0 ≤ g f := fun f hf => sub_nonneg.2 (mem_filter.1 hf).2
  -- pointwise bound
  have hpt : ∀ x : Word n, bsmsPmf p n x *
      Real.exp (-(M * ∑ y, if (hammingDist x y : ℝ) ≤ n * D then Qlaw p d y else 0)) ≤
      (if b < info p n x then bsmsPmf p n x else 0) +
      ∑ f ∈ S, ((if trans x = f ∧ x ∈ E f then bsmsPmf p n x else 0) +
        Real.exp (-(g f / 2)) / cst p d₀ * (if trans x = f then bsmsPmf p n x else 0)) := by
    intro x
    have hQ0 : 0 ≤ ∑ y, (if (hammingDist x y : ℝ) ≤ n * D then Qlaw p d y else 0) :=
      sum_nonneg fun y _ => by split_ifs <;> simp [hR0]
    have hexp1 : Real.exp (-(M * ∑ y, if (hammingDist x y : ℝ) ≤ n * D then Qlaw p d y else 0))
        ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (M : ℝ) * ∑ y, (if (hammingDist x y : ℝ) ≤ n * D then Qlaw p d y else 0) := by
        positivity
      linarith
    have hP1 := mul_le_of_le_one_right (hP x).le hexp1
    have hnn : ∀ f ∈ S, 0 ≤ (if trans x = f ∧ x ∈ E f then bsmsPmf p n x else 0) +
        Real.exp (-(g f / 2)) / cst p d₀ * (if trans x = f then bsmsPmf p n x else 0) := by
      intro f _
      have := (hP x).le
      split_ifs <;> positivity
    by_cases hb : b < info p n x
    · rw [if_pos hb]
      have := sum_nonneg hnn
      linarith
    · rw [if_neg hb, zero_add]
      push Not at hb
      have hfS : trans x ∈ S :=
        mem_filter.2 ⟨mem_range.2 (trans_lt hnpos x), by rw [← hinfo]; exact hb⟩
      refine le_trans ?_ (single_le_sum hnn hfS)
      simp only [true_and, if_true]
      by_cases hxE : x ∈ E (trans x)
      · rw [if_pos hxE]
        have : 0 ≤ Real.exp (-(g (trans x) / 2)) / cst p d₀ * bsmsPmf p n x := by
          have := (hP x).le; positivity
        linarith
      · rw [if_neg hxE, zero_add]
        have hpk := hE2 (trans x) k hk x hxE
        set f := trans x with hf
        have hg0 : 0 ≤ g f := hgS f hfS
        have hCt : C₇ p d₀ * tf f ≤ g f / 2 := by
          have : tf f ≤ g f / (2 * C₇ p d₀) := max_le (by positivity) (min_le_right _ _)
          have := mul_le_mul_of_nonneg_left this h7.le
          rwa [show C₇ p d₀ * (g f / (2 * C₇ p d₀)) = g f / 2 by field_simp] at this
        -- ball probability
        have hball : postK p d n k x * bsmsPmf p n x / wt d n k ≤
            ∑ y, (if (hammingDist x y : ℝ) ≤ n * D then Qlaw p d y else 0) := by
          rw [postK, div_mul_cancel₀ _ (hP x).ne', div_le_iff₀ hwk, sum_mul]
          refine sum_le_sum fun y _ => ?_
          by_cases hy : hammingDist x y = k
          · rw [if_pos hy, sum_h_jointW, hy, if_pos hkD]
          · rw [if_neg hy]
            split_ifs
            · exact mul_nonneg (hR0 y) hwk.le
            · simp
        have hMQ : cst p d₀ * Real.exp (g f / 2) ≤
            M * ∑ y, (if (hammingDist x y : ℝ) ≤ n * D then Qlaw p d y else 0) := by
          have hPe : bsmsPmf p n x = Real.exp (-infF p n f) := by
            rw [← hinfo, exp_neg_info hp0 (by linarith)]
          calc cst p d₀ * Real.exp (g f / 2)
              ≤ cst p d₀ * Real.exp (g f - C₇ p d₀ * tf f) := by
                gcongr; linarith
            _ = Real.sqrt n * wt d n k *
                  Real.exp (b + C₇ p d₀ * (((k : ℝ) - n * d) ^ 2 / n)) *
                (cst p d₀ / Real.sqrt n *
                  Real.exp (-(C₇ p d₀ * (tf f + ((k : ℝ) - n * d) ^ 2 / n))) *
                  bsmsPmf p n x / wt d n k) := by
                rw [hPe, show g f - C₇ p d₀ * tf f =
                  (b + C₇ p d₀ * (((k : ℝ) - n * d) ^ 2 / n)) +
                  (-(C₇ p d₀ * (tf f + ((k : ℝ) - n * d) ^ 2 / n))) + (-infF p n f) by
                    simp only [g]; ring, Real.exp_add, Real.exp_add]
                field_simp
            _ ≤ M * (postK p d n k x * bsmsPmf p n x / wt d n k) := by
                have := (hP x).le
                gcongr
            _ ≤ _ := by gcongr
        rw [mul_comm (Real.exp (-(g f / 2)) / cst p d₀)]
        refine mul_le_mul_of_nonneg_left ?_ (hP x).le
        exact (Real.exp_le_exp.2 (neg_le_neg hMQ)).trans (exp_exp_le hc _)
  refine (sum_le_sum fun x _ => hpt x).trans ?_
  rw [sum_add_distrib, sum_comm]
  refine add_le_add le_rfl ?_
  -- sum over transition counts
  have hterm : ∀ f ∈ S, ∑ x : Word n, ((if trans x = f ∧ x ∈ E f then bsmsPmf p n x else 0) +
        Real.exp (-(g f / 2)) / cst p d₀ * (if trans x = f then bsmsPmf p n x else 0)) ≤
      6 * C₂ d₀ / Real.sqrt n * (Real.exp (-(τ p d₀ * n / 2)) +
        Real.exp (-(slope p / (4 * C₇ p d₀) * (lev p n b - f)))) +
      C₂ d₀ / cst p d₀ / Real.sqrt n * Real.exp (-(slope p / 2 * (lev p n b - f))) := by
    intro f hf
    rw [sum_add_distrib, ← mul_sum]
    have hgl : g f = slope p * (lev p n b - f) := by
      have := infF_sub_lev ha n b f
      simp only [g]; linarith
    refine add_le_add ((hE1 f f).trans ?_) ?_
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have htval : tf f = min (τ p d₀ * n) (g f / (2 * C₇ p d₀)) :=
        max_eq_right (le_min (by positivity) (div_nonneg (hgS f hf) (by positivity)))
      rw [htval]
      rcases le_total (τ p d₀ * n) (g f / (2 * C₇ p d₀)) with hc1 | hc1
      · rw [min_eq_left hc1]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [min_eq_right hc1]
        refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (Real.exp_pos _).le)
        rw [hgl]; congr 1; field_simp; ring
    · refine (mul_le_mul_of_nonneg_left (source_atom hp0 hp h0 h1 hn3 f) (by positivity)).trans
        (le_of_eq ?_)
      rw [hgl, show slope p * (lev p n b - f) / 2 = slope p / 2 * (lev p n b - f) by ring]
      ring
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
  have hlevS : ∀ f ∈ S, (f : ℝ) ≤ lev p n b := by
    intro f hf
    have h3 := infF_sub_lev ha n b f
    have h4 := (mem_filter.1 hf).2
    have : slope p * ((f : ℝ) - lev p n b) ≤ 0 := by linarith
    have := nonpos_of_mul_nonpos_right this ha
    linarith
  have L1 := lattice_down (show 0 < slope p / (4 * C₇ p d₀) by positivity) S _ hlevS
  have L2 := lattice_down (show 0 < slope p / 2 by positivity) S _ hlevS
  have L0 : (S.card : ℝ) * Real.exp (-(τ p d₀ * n / 2)) ≤ 2 / τ p d₀ := by
    have hcard : (S.card : ℝ) ≤ n := by
      exact_mod_cast (card_filter_le _ _).trans (by simp)
    have h5 := Real.add_one_le_exp (τ p d₀ * n / 2)
    calc (S.card : ℝ) * Real.exp (-(τ p d₀ * n / 2)) ≤ n * Real.exp (-(τ p d₀ * n / 2)) := by
          gcongr
      _ = n / Real.exp (τ p d₀ * n / 2) := by rw [Real.exp_neg]; rfl
      _ ≤ 2 / τ p d₀ := by
          rw [div_le_div_iff₀ (Real.exp_pos _) hτ]; nlinarith
  calc _ ≤ 6 * C₂ d₀ / Real.sqrt n *
        (2 / τ p d₀ + 1 / (1 - Real.exp (-(slope p / (4 * C₇ p d₀))))) +
        C₂ d₀ / cst p d₀ / Real.sqrt n * (1 / (1 - Real.exp (-(slope p / 2)))) := by
        gcongr
    _ = _ := by unfold C₉; ring

/-- Concavity: the tangent of `h` at `d` lies above `h`. -/
lemma binEntropy_tangent {d D : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hD0 : 0 < D) (hD1 : D < 1) :
    Real.binEntropy D ≤ Real.binEntropy d + (D - d) * slope d := by
  have h1 : 0 < 1 - d := by linarith
  have h2 : 0 < 1 - D := by linarith
  have e1 := Real.log_le_sub_one_of_pos (div_pos hd0 hD0)
  have e2 := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div hd0.ne' hD0.ne'] at e1
  rw [Real.log_div h1.ne' h2.ne'] at e2
  have m1 := mul_le_mul_of_nonneg_left e1 hD0.le
  have m2 := mul_le_mul_of_nonneg_left e2 h2.le
  have k1 : D * (d / D - 1) = d - D := by field_simp
  have k2 : (1 - D) * ((1 - d) / (1 - D) - 1) = D - d := by field_simp; ring
  rw [k1] at m1
  rw [k2] at m2
  rw [slope, Real.log_div h1.ne' hd0.ne', Real.binEntropy, Real.binEntropy, Real.log_inv,
    Real.log_inv, Real.log_inv, Real.log_inv]
  linarith

/-- The exponent of the code size, relative to `-n h(D)`. -/
lemma log_wt_le {d D d₀ : ℝ} (h0 : 0 < d₀) (hd0 : d₀ ≤ d) (hd : d < 1 / 2) (hdD : d ≤ D)
    (hD : D < 1) {n k : ℕ} (hkn : k ≤ n) (hk : (n : ℝ) * D - 1 ≤ k) :
    Real.log (wt d n k) ≤ -(n * Real.binEntropy D) + slope d₀ := by
  have hdpos : 0 < d := by linarith
  have ht := mul_le_mul_of_nonneg_left (binEntropy_tangent hdpos (by linarith : d < 1)
    (by linarith : 0 < D) hD) (Nat.cast_nonneg (α := ℝ) n)
  rw [log_wt' hdpos (by linarith) hkn]
  have hs := slope_pos hdpos hd
  have hs2 := slope_anti h0 hd0 (by linarith)
  have : ((n : ℝ) * D - k) * slope d ≤ 1 * slope d :=
    mul_le_mul_of_nonneg_right (by linarith) hs.le
  nlinarith

/-- Bounds on `k = ⌊nD⌋` relative to `d = min(D, D_c)`. -/
lemma floor_facts {p D d₀ : ℝ} (hp0 : 0 < p) (h0 : 0 < d₀) (hD0 : d₀ ≤ D) (hD1 : D ≤ 1)
    (hD : D ≤ criticalDistortion p + p * d₀ / 8) {n : ℕ}
    (hn : 0 < n) :
    ((⌊(n : ℝ) * D⌋₊ : ℕ) : ℝ) ≤ n * D ∧ (n : ℝ) * D - 1 ≤ (⌊(n : ℝ) * D⌋₊ : ℕ) ∧
      ⌊(n : ℝ) * D⌋₊ ≤ n ∧
      |((⌊(n : ℝ) * D⌋₊ : ℕ) : ℝ) - n * min D (criticalDistortion p)| ≤ n * (p * d₀ / 8) + 1 ∧
      (((⌊(n : ℝ) * D⌋₊ : ℕ) : ℝ) - n * min D (criticalDistortion p)) ^ 2 / n ≤
        n * (max 0 (D - criticalDistortion p)) ^ 2 + 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnD : 0 ≤ (n : ℝ) * D := by have : 0 < D := by linarith
                                   positivity
  have a1 := Nat.floor_le hnD
  have a2 := (Nat.lt_floor_add_one ((n : ℝ) * D)).le
  set k := ⌊(n : ℝ) * D⌋₊
  have a3 : k ≤ n := by
    have : (k : ℝ) ≤ n := a1.trans (by nlinarith)
    exact_mod_cast this
  set m := max 0 (D - criticalDistortion p) with hm
  have hm0 : 0 ≤ m := le_max_left _ _
  have hD' : D - min D (criticalDistortion p) = m := by
    rcases le_total D (criticalDistortion p) with h | h
    · rw [min_eq_left h, hm, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, hm, max_eq_right (by linarith)]
  have hnm : (n : ℝ) * D - n * min D (criticalDistortion p) = n * m := by rw [← hD']; ring
  have hnm0 : 0 ≤ n * m := by positivity
  refine ⟨a1, by linarith, a3, ?_, ?_⟩
  · have h : n * m ≤ n * (p * d₀ / 8) :=
      mul_le_mul_of_nonneg_left (max_le (by positivity) (by linarith)) hnR.le
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [div_le_iff₀ hnR]
    have b1 : -1 ≤ (k : ℝ) - n * min D (criticalDistortion p) := by linarith
    have b2 : (k : ℝ) - n * min D (criticalDistortion p) ≤ n * m := by linarith
    have : ((k : ℝ) - n * min D (criticalDistortion p)) ^ 2 ≤ (n * m) ^ 2 + 1 := by
      rcases le_total 0 ((k : ℝ) - n * min D (criticalDistortion p)) with h | h
      · nlinarith
      · nlinarith [sq_nonneg (n * m)]
    have e : (n * m ^ 2 + 1) * n = (n * m) ^ 2 + n := by ring
    rw [e]; linarith

set_option maxHeartbeats 1000000 in
/-- **Achievability** up to `D_c + δ₀`, uniform in `ε ∈ [ε₀, 1-ε₀]`, with penalty
`C₇ n (D-D_c)₊²`, where `C₇ = 6/(p d₀ (1-d₀))`. -/
theorem achievability {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {ε₀ : ℝ} (hε : 0 < ε₀) {d₀ : ℝ}
    (h0 : 0 < d₀) (h1 : d₀ ≤ criticalDistortion p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ D, d₀ ≤ D → D ≤ criticalDistortion p + δ₀ p d₀ →
      ∀ ε, ε₀ ≤ ε → ε ≤ 1 - ε₀ → Real.log (Mstar p n D ε) ≤
        Lexp p n D ε + K + C₇ p d₀ * (n * (max 0 (D - criticalDistortion p)) ^ 2) := by
  have hDp := Dc_lt hp0 hp
  have hDh := criticalDistortion_lt_half hp0 hp
  have h7 := C₇_pos hp0 h0 (by linarith : d₀ < 1)
  obtain ⟨n₁, hn1, hcode⟩ := code_exists hp0 hp h0 h1
  obtain ⟨β, hβ, N, hN2, hN⟩ := score_quantiles hp0 hp hε
    (C₉_nonneg hp0 hp h0 (by linarith : d₀ < 1))
  set e₁ := (p + criticalDistortion p) / 2 with he1
  set γ := Real.binEntropy p - Real.binEntropy e₁ with hγ
  have hγ0 : 0 < γ := by
    have := Real.binEntropy_strictMonoOn (a := e₁) (b := p) ⟨by linarith, by norm_num; linarith⟩
      ⟨hp0.le, by norm_num; linarith⟩ (by linarith)
    linarith
  set c1 := Real.sqrt (V p) * Zb ε₀ with hc1
  have hc10 : 0 ≤ c1 := mul_nonneg (Real.sqrt_nonneg _) (Zb_nonneg _)
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨n₂, hn2⟩ := exists_nat_ge (((2 * c1 + Real.log 2) / γ) ^ 2)
  have hs0 := slope_pos h0 (by linarith : d₀ < 1 / 2)
  refine ⟨2 * Real.log 2 + c1 + β + slope d₀ + C₇ p d₀, by positivity,
    max (max n₁ N) n₂, fun n hn D hD0 hD1 ε hε1 hε2 => ?_⟩
  have hnn1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnN : N ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnn2 : n₂ ≤ n := (le_max_right _ _).trans hn
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hsn1 : 1 ≤ Real.sqrt n := by
    rw [Real.one_le_sqrt]; exact_mod_cast hnpos
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnR.le
  have hδ1 : δ₀ p d₀ ≤ p * d₀ / 8 := min_le_left _ _
  have hδ2 : δ₀ p d₀ ≤ (p - criticalDistortion p) / 2 := min_le_right _ _
  have hDe : D ≤ e₁ := by rw [he1]; linarith
  have hDpos : 0 < D := by linarith
  obtain ⟨f1, f2, f3, f4, f5⟩ := floor_facts hp0 h0 hD0 (by linarith) (by linarith) hnpos
  set k := ⌊(n : ℝ) * D⌋₊
  set d := min D (criticalDistortion p) with hd
  set v := ((k : ℝ) - n * d) ^ 2 / n with hv
  set m := n * (max 0 (D - criticalDistortion p)) ^ 2 with hm
  have hm0 : 0 ≤ m := by positivity
  have hd0 : d₀ ≤ d := le_min hD0 h1
  have hdc : d ≤ criticalDistortion p := min_le_right _ _
  set b := mu p n + sig p n * Qinv ε + β with hb
  have hwk := wt_pos (by linarith : 0 < d) (by linarith : d < 1) n k
  set y := Real.sqrt n * wt d n k * Real.exp (b + C₇ p d₀ * v) with hy
  have hy0 : 0 < y := by have : 0 < Real.sqrt n := by linarith
                         positivity
  obtain ⟨c, hc⟩ := hcode n hnn1 D d hd0 hdc k f1 f4 b ⌈y⌉₊ (Nat.le_ceil y)
  have hfail : failProb p n D c ≤ ε := by
    have := (hN n hnN ε hε1 hε2).1
    linarith
  have hMle := Mstar_le c hfail
  -- the exponent
  set U := Real.log n / 2 - n * Real.binEntropy D + slope d₀ + b + C₇ p d₀ * (m + 1) with hU
  have hlogy : Real.log y ≤ U := by
    rw [hy, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (by positivity) hwk.ne', Real.log_sqrt hnR.le]
    have h3 := log_wt_le h0 hd0 (by linarith : d < 1 / 2) (min_le_left _ _) (by linarith : D < 1)
      f3 f2
    have h4 := mul_le_mul_of_nonneg_left f5 h7.le
    linarith
  have hcs := abs_le.1 (centre_shift hp0 hp hnpos (Qinv ε))
  have hz := abs_Qinv_le hε hε1 hε2
  have hz2 : Real.sqrt (V p) * |Qinv ε| ≤ c1 :=
    mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)
  have hU0 : 0 ≤ U := by
    have h5 : -(Real.sqrt n * c1) ≤ Real.sqrt (n * V p) * Qinv ε := by
      rw [Real.sqrt_mul hnR.le, mul_assoc]
      have : -c1 ≤ Real.sqrt (V p) * Qinv ε := by
        have := mul_le_mul_of_nonneg_left (neg_abs_le (Qinv ε)) (Real.sqrt_nonneg (V p))
        linarith
      nlinarith [Real.sqrt_nonneg n]
    have h6 : (2 * c1 + Real.log 2) ≤ Real.sqrt n * γ := by
      have h1 := Real.le_sqrt_of_sq_le (hn2.trans (by exact_mod_cast hnn2 : (n₂ : ℝ) ≤ n))
      rwa [div_le_iff₀ hγ0] at h1
    have h7' : Real.sqrt n * (2 * c1 + Real.log 2) ≤ n * γ := by
      calc _ ≤ Real.sqrt n * (Real.sqrt n * γ) := by gcongr
        _ = _ := by rw [← mul_assoc, hsq]
    have h8 : Real.binEntropy D ≤ Real.binEntropy e₁ :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hDpos.le, by norm_num; linarith⟩
        ⟨by linarith, by norm_num; linarith⟩ hDe
    have h9 := mul_le_mul_of_nonneg_left h8 hnR.le
    have h10 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have h11 : 0 ≤ C₇ p d₀ * (m + 1) := by positivity
    have h12 : c1 + Real.log 2 ≤ Real.sqrt n * (c1 + Real.log 2) :=
      le_mul_of_one_le_left (by linarith) hsn1
    have h13 : n * γ = n * Real.binEntropy p - n * Real.binEntropy e₁ := by rw [hγ]; ring
    have h14 : Real.sqrt n * (2 * c1 + Real.log 2) =
      Real.sqrt n * c1 + Real.sqrt n * (c1 + Real.log 2) := by ring
    rw [hU, hb]
    linarith [hcs.1]
  have hM2 : ((Mstar p n D ε : ℕ) : ℝ) ≤ 2 * Real.exp U := by
    have g1 : ((Mstar p n D ε : ℕ) : ℝ) ≤ (⌈y⌉₊ : ℕ) := by exact_mod_cast hMle
    have g2 := (Nat.ceil_lt_add_one hy0.le).le
    have g3 : y ≤ Real.exp U := by rw [← Real.exp_log hy0]; exact Real.exp_le_exp.2 hlogy
    have g4 := Real.one_le_exp hU0
    linarith
  have hfinal : Real.log (Mstar p n D ε) ≤ Real.log 2 + U := by
    rcases Nat.eq_zero_or_pos (Mstar p n D ε) with h | h
    · rw [h]; simp; linarith
    · have := Real.log_le_log (by exact_mod_cast h) hM2
      rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
  refine hfinal.trans ?_
  rw [hU, hb, Lexp]
  have := hcs.2
  linarith

end InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion
