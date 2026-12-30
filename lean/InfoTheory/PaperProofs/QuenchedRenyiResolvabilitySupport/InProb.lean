import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.StrictSep
import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.Identity

/-!
# Convergence in probability above the quenched threshold, and `R_qu = D_α` criteria

* `devProb_le` (Markov): `P(D_α ≥ ε) ≤ E[D_α]/ε`.
* `conv_in_prob` (Corollary 1(1)): for `R > R_qu`, `D_α(Q_{C_n}‖P_Y^{⊗n}) → 0` in probability.
* `remark6_counterexample` (Corollary 1(2)): on `I₂` with `P = (1/16, 15/16)`, `α = 3`,
  `R = 37/20`, the normalized divergence `(1/n) D_3` does not converge in probability to
  `[D_3(P_XY‖P_X P_Y) - R]_+ > 3/20`.
* `Rqu_eq_Djoint_of_le`, `Rqu_eq_Djoint_of_const` (Theorem 4(4)).
-/

open scoped BigOperators Topology
open Finset Real Filter

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Rényi divergence `D_α(Q_C ‖ P_Y^{⊗n})` of the output law induced by the codebook `c`. -/
noncomputable def codeDiv (P : X → ℝ) (W : X → Y → ℝ) (α R : ℝ) (n : ℕ)
    (c : Fin (Msize R n) → (Fin n → X)) : ℝ :=
  renyiDiv α (codeOut (prodW W n) c) (outLaw (prodP P n) (prodW W n))

/-- `P_{C_n}(D_α(Q_{C_n} ‖ P_Y^{⊗n}) ≥ ε)` for the i.i.d. ensemble with `M = ⌈2^{nR}⌉`. -/
noncomputable def devProb (P : X → ℝ) (W : X → Y → ℝ) (α R : ℝ) (n : ℕ) (ε : ℝ) : ℝ :=
  iidExp (prodP P n) (Msize R n) (fun c => if ε ≤ codeDiv P W α R n c then 1 else 0)

section Prob

variable (P : X → ℝ) (hP : ∀ x, 0 < P x) (hP1 : ∑ x, P x = 1)
  (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x, ∑ y, W x y = 1)
  (hν : ∀ y, 0 < outLaw P W y)

include hP hP1 hW hW1 hν

theorem codeDiv_nonneg {α : ℝ} (hα : 1 < α) (R : ℝ) (n : ℕ)
    (c : Fin (Msize R n) → (Fin n → X)) : 0 ≤ codeDiv P W α R n c :=
  renyiDiv_nonneg (prodP P n) (prodP_nonneg P (fun x => (hP x).le) n) (prodP_sum P hP1 n)
    (prodW W n) (prodW_nonneg W hW n) (prodW_sum W hW1 n) (prod_outLaw_pos P W hν n) hα
    (Msize_pos R n) c

theorem qseq_nonneg {α : ℝ} (hα : 1 < α) (R : ℝ) (n : ℕ) : 0 ≤ qseq P W α R n :=
  iidExp_nonneg (prodP P n) (prodP_nonneg P (fun x => (hP x).le) n) (Msize R n)
    (fun c => codeDiv_nonneg P hP hP1 W hW hW1 hν hα R n c)

theorem devProb_nonneg (α R : ℝ) (n : ℕ) (ε : ℝ) : 0 ≤ devProb P W α R n ε := by
  unfold devProb
  apply iidExp_nonneg (prodP P n) (prodP_nonneg P (fun x => (hP x).le) n) (Msize R n)
  intro c
  split_ifs <;> norm_num

/-- Markov's inequality: `P(D_α ≥ ε) ≤ E[D_α]/ε`. -/
theorem devProb_le {α : ℝ} (hα : 1 < α) (R : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    devProb P W α R n ε ≤ qseq P W α R n / ε := by
  have hP0 : ∀ x, 0 ≤ P x := fun x => (hP x).le
  rw [le_div_iff₀ hε]
  have hpt : ∀ c : Fin (Msize R n) → (Fin n → X),
      ε * (if ε ≤ codeDiv P W α R n c then (1:ℝ) else 0) ≤ codeDiv P W α R n c := by
    intro c
    split_ifs with h
    · linarith
    · rw [mul_zero]; exact codeDiv_nonneg P hP hP1 W hW hW1 hν hα R n c
  have hm := iidExp_mono (prodP P n) (prodP_nonneg P hP0 n) (Msize R n) hpt
  rw [iidExp_const_mul] at hm
  have e : devProb P W α R n ε * ε = ε * iidExp (prodP P n) (Msize R n)
      (fun c => if ε ≤ codeDiv P W α R n c then (1:ℝ) else 0) := by
    unfold devProb; ring
  rw [e]
  exact hm

/-- If the exponent is positive, the expected divergence tends to zero. -/
theorem qseq_tendsto_zero {α R : ℝ} (hα : 2 ≤ α) (hR : 0 ≤ R) (hE : 0 < Eiid P W α R) :
    Tendsto (qseq P W α R) atTop (𝓝 0) := by
  obtain ⟨C, K, -, -, hU⟩ := qseq_upper P hP hP1 W hW hW1 hν hα hR
  obtain ⟨E, hEdef⟩ : ∃ E, E = Eiid P W α R := ⟨_, rfl⟩
  rw [← hEdef] at hU hE
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (2:ℝ) ^ (-E) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := by rw [hr]; exact rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hpow : ∀ n : ℕ, (2:ℝ) ^ (-((n:ℝ) * E)) = r ^ n := by
    intro n
    rw [hr, ← rpow_natCast, ← rpow_mul (by norm_num)]
    congr 1; ring
  have h1 : Tendsto (fun n : ℕ => (n:ℝ) ^ 1 * r ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0 hr1
  have h0 : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hb0 : Tendsto (fun n : ℕ => C * (r ^ n + K * ((n:ℝ) ^ 1 * r ^ n))) atTop
      (𝓝 (C * (0 + K * 0))) := (h0.add (h1.const_mul K)).const_mul C
  rw [mul_zero, add_zero, mul_zero] at hb0
  have hb : Tendsto (fun n : ℕ => C * (1 + n * K) * (2:ℝ) ^ (-((n:ℝ) * E))) atTop (𝓝 0) := by
    refine hb0.congr fun n => ?_
    rw [hpow n, pow_one]; ring
  have hlow : ∀ n, (fun _ : ℕ => (0:ℝ)) n ≤ qseq P W α R n := fun n =>
    qseq_nonneg P hP hP1 W hW hW1 hν (by linarith) R n
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb hlow hU

/-- If the exponent is positive, `D_α(Q_{C_n}‖P_Y^{⊗n}) → 0` in probability. -/
theorem devProb_tendsto_zero {α R : ℝ} (hα : 2 ≤ α) (hR : 0 ≤ R) (hE : 0 < Eiid P W α R)
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n => devProb P W α R n ε) atTop (𝓝 0) := by
  have hq := (qseq_tendsto_zero P hP hP1 W hW hW1 hν hα hR hE).div_const ε
  rw [zero_div] at hq
  have hlo : ∀ n, (fun _ : ℕ => (0:ℝ)) n ≤ devProb P W α R n ε := fun n =>
    devProb_nonneg P hP hP1 W hW hW1 hν α R n ε
  have hhi : ∀ n, devProb P W α R n ε ≤ qseq P W α R n / ε := fun n =>
    devProb_le P hP hP1 W hW hW1 hν (by linarith) R n hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq hlo hhi

/-- Corollary 1(1): above the quenched threshold, the divergence tends to zero in probability. -/
theorem conv_in_prob {α R : ℝ} (hα : 2 ≤ α) (hR : 0 ≤ R) (h : Rqu P W α < R) {ε : ℝ}
    (hε : 0 < ε) : Tendsto (fun n => devProb P W α R n ε) atTop (𝓝 0) :=
  devProb_tendsto_zero P hP hP1 W hW hW1 hν hα hR (threshold_pos P hP hP1 W hW hW1 hν hα h) hε

/-- If the exponent is positive, `(1/n) D_α` does not concentrate near any `c₀ > 0`. -/
theorem not_conv_in_prob {α R : ℝ} (hα : 2 ≤ α) (hR : 0 ≤ R) (hE : 0 < Eiid P W α R)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Tendsto (fun n : ℕ => iidExp (prodP P n) (Msize R n)
      (fun c => if |codeDiv P W α R n c / n - c₀| < c₀ / 2 then 1 else 0)) atTop (𝓝 0) := by
  have hP0 : ∀ x, 0 ≤ P x := fun x => (hP x).le
  have hd := devProb_tendsto_zero P hP hP1 W hW hW1 hν hα hR hE (ε := c₀ / 2) (by linarith)
  have hpt : ∀ n : ℕ, ∀ c : Fin (Msize R n) → (Fin n → X),
      (if |codeDiv P W α R n c / n - c₀| < c₀ / 2 then (1:ℝ) else 0) ≤
        (if c₀ / 2 ≤ codeDiv P W α R n c then 1 else 0) := by
    intro n c
    by_cases h1 : |codeDiv P W α R n c / n - c₀| < c₀ / 2
    · have hx := (abs_lt.mp h1).1
      have h2 : c₀ / 2 ≤ codeDiv P W α R n c := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          simp only [Nat.cast_zero, div_zero] at hx
          linarith
        · have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
          have hx0 := codeDiv_nonneg P hP hP1 W hW hW1 hν (α := α) (by linarith) R n c
          have h3 : c₀ / 2 < codeDiv P W α R n c / n := by linarith
          rw [lt_div_iff₀ (by linarith)] at h3
          nlinarith
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h1]
      split_ifs <;> norm_num
  have hlo : ∀ n : ℕ, (fun _ : ℕ => (0:ℝ)) n ≤ iidExp (prodP P n) (Msize R n)
      (fun c => if |codeDiv P W α R n c / n - c₀| < c₀ / 2 then 1 else 0) := by
    intro n
    apply iidExp_nonneg (prodP P n) (prodP_nonneg P hP0 n) (Msize R n)
    intro c
    split_ifs <;> norm_num
  have hhi : ∀ n : ℕ, iidExp (prodP P n) (Msize R n)
      (fun c => if |codeDiv P W α R n c / n - c₀| < c₀ / 2 then 1 else 0) ≤
        devProb P W α R n (c₀ / 2) := fun n =>
    iidExp_mono (prodP P n) (prodP_nonneg P hP0 n) (Msize R n) (hpt n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd hlo hhi

/-- Theorem 4(4): if `log₂ a_α(x) ≤ α D_α(P_XY‖P_X P_Y)` for every `x`, then `R_qu = D_α`. -/
theorem Rqu_eq_Djoint_of_le {α : ℝ} (hα : 2 ≤ α)
    (h : ∀ x, Real.logb 2 (aMom P W α x) ≤ α * Djoint P W α) :
    Rqu P W α = Djoint P W α := by
  apply le_antisymm (threshold_sandwich P hP hP1 W hW hW1 hν hα).2.2
  by_contra hlt
  push_neg at hlt
  have h1 := (strict_sep_iff P hP hP1 W hW hW1 hν hα).mp hlt
  have h2 : hfun P W α (tilt P W α 1) ≤ α * Djoint P W α := by
    unfold hfun
    calc ∑ x, tilt P W α 1 x * Real.logb 2 (aMom P W α x)
        ≤ ∑ x, tilt P W α 1 x * (α * Djoint P W α) :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (h x) (tilt_pos P hP hP1 W hW hW1 hν hα 1 x).le
      _ = α * Djoint P W α := by
          rw [← Finset.sum_mul, tilt_sum P hP hP1 W hW hW1 hν hα 1, one_mul]
  linarith

/-- Theorem 4(4), constant moments: if `a_α` is constant then `R_qu = D_α`. -/
theorem Rqu_eq_Djoint_of_const {α : ℝ} (hα : 2 ≤ α) {c : ℝ} (hc : ∀ x, aMom P W α x = c) :
    Rqu P W α = Djoint P W α := by
  apply Rqu_eq_Djoint_of_le P hP hP1 W hW hW1 hν hα
  intro x
  have hD := Djoint_nonneg P hP hP1 W hW hW1 hν hα
  have hZ : Zf P W α 1 = c := by unfold Zf; simp [hc, ← Finset.sum_mul, hP1]
  have hDj : Djoint P W α * (α - 1) = Real.logb 2 c := by
    unfold Djoint; rw [hZ]; field_simp [show α - 1 ≠ 0 by linarith]
  rw [hc x, ← hDj]
  nlinarith

end Prob

/-- Corollary 1(2): on `I₂` with `P = (1/16, 15/16)`, `α = 3` and `R = 37/20`, the
probability that `(1/n) D_3(Q_{C_n}‖P_Y^{⊗n})` lies within `c₀/2` of
`c₀ = D_3(P_XY‖P_X P_Y) - R > 3/20` tends to zero. -/
theorem remark6_counterexample :
    3 / 20 < Djoint (binP (1 / 16)) idW 3 - 37 / 20 ∧
      0 < Eiid (binP (1 / 16)) idW 3 (37 / 20) ∧
      Tendsto (fun n : ℕ => iidExp (prodP (binP (1 / 16)) n) (Msize (37 / 20) n)
        (fun c => if |codeDiv (binP (1 / 16)) idW 3 (37 / 20) n c / n -
            (Djoint (binP (1 / 16)) idW 3 - 37 / 20)| <
          (Djoint (binP (1 / 16)) idW 3 - 37 / 20) / 2 then 1 else 0)) atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := sep_decay
  refine ⟨h2, by linarith, ?_⟩
  exact not_conv_in_prob (binP (1 / 16)) (binP_pos q16_0 q16_1) (binP_sum q16_0 q16_1) idW
    idW_nonneg idW_sum (id_outLaw_pos q16_0 q16_1) (by norm_num) (by norm_num) (by linarith)
    (by linarith)

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
