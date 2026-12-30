import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.UniformConverse

/-! # Operational definitions and the finite-blocklength converse -/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

/-- Power constraint on every codeword: at most `n P`, or exactly `n P`. -/
inductive PowerRule | atMost | exactly
/-- Error criterion: average or maximal over the messages. -/
inductive ErrorRule | average | maximal

/-- The power constraint for one codeword. -/
def PowerRule.Holds (r : PowerRule) {n : ℕ} (P : ℝ) (x : Fin n → ℝ) : Prop :=
  match r with
  | .atMost => ∑ i, x i ^ 2 ≤ n * P
  | .exactly => ∑ i, x i ^ 2 = n * P

/-- The reliability requirement for a code. -/
def ErrorRule.Holds (e : ErrorRule) (μH : Measure ℝ) {n M : ℕ} (enc : Fin M → Fin n → ℝ)
    (dec : (Fin n → ℝ × ℝ) → Fin M) (ε : ℝ) : Prop :=
  match e with
  | .average => avgError μH enc dec ≤ ε
  | .maximal => ∀ m, errorProb μH enc dec m ≤ ε

/-- `M` messages can be sent in `n` uses under the given power and error rules.  The decoder sees
all gains and all outputs. -/
def Achievable (μH : Measure ℝ) (P ε : ℝ) (r : PowerRule) (e : ErrorRule) (n M : ℕ) : Prop :=
  ∃ (enc : Fin M → Fin n → ℝ) (dec : (Fin n → ℝ × ℝ) → Fin M), Measurable dec ∧
    (∀ m, r.Holds P (enc m)) ∧ e.Holds μH enc dec ε

/-- Largest code size. -/
noncomputable def Mstar (μH : Measure ℝ) (P ε : ℝ) (r : PowerRule) (e : ErrorRule) (n : ℕ) : ℕ :=
  sSup {M | Achievable μH P ε r e n M}

/-- Capacity in nats per use. -/
noncomputable def capacity (μH : Measure ℝ) (P : ℝ) : ℝ := ∫ h, cfun P h ∂μH
/-- Dispersion in squared nats per use. -/
noncomputable def dispersion (μH : Measure ℝ) (P : ℝ) : ℝ := disp μH P (cfun P)

lemma PowerRule.Holds.le {r : PowerRule} {n : ℕ} {P : ℝ} {x : Fin n → ℝ} (h : r.Holds P x) :
    ∑ i, x i ^ 2 ≤ n * P := by
  cases r
  · exact h
  · exact le_of_eq h

variable {μH : Measure ℝ} [IsProbabilityMeasure μH]

lemma ErrorRule.Holds.avg {e : ErrorRule} {n M : ℕ} (hM : 1 ≤ M) {enc : Fin M → Fin n → ℝ}
    {dec : (Fin n → ℝ × ℝ) → Fin M} {ε : ℝ} (h : e.Holds μH enc dec ε) :
    avgError μH enc dec ≤ ε := by
  cases e
  · exact h
  · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    rw [avgError, div_le_iff₀ hM']
    calc _ ≤ ∑ _m : Fin M, ε := Finset.sum_le_sum fun m _ => h m
      _ = _ := by simp; ring

lemma isTrunc_self {P : ℝ} (hP : 0 < P) (hc3 : Integrable (fun h => cfun P h ^ 3) μH) :
    IsTrunc μH P (cfun P) (∫ h, cfun P h ^ 3 ∂μH) :=
  ⟨measurable_cfun P, cfun_nonneg hP, fun _ => le_refl _, hc3, le_refl _⟩

/-- Consequence of the uniform tail bound for every code, with any truncation. -/
theorem converse_core {P : ℝ} (hP : 0 < P) (hH : μH {0} < 1)
    (hc2 : Integrable (fun h => cfun P h ^ 2) μH) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ K c κ0 : ℝ, 0 ≤ K ∧ 0 < c ∧ 0 < κ0 ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n, N ≤ n →
      ∀ c' κ, IsTrunc μH P c' κ → κ ≤ κ0 * √n → ∀ t, 0 ≤ t → ∀ r e M, 1 ≤ M →
        Achievable μH P ε r e n M →
        M * (c * min 1 ((1 + t) / √n) - n * μH.real {h | c' h ≠ cfun P h}) ≤
          2 * Real.exp (n * (∫ h, c' h ∂μH) + √(n * disp μH P c') * quantile ε +
            K * (1 + κ) + t) := by
  obtain ⟨A, lam, K, c, κ0, hK, hc, hκ0, N, hN2, hN⟩ := uniform_tail hP hH hc2 (quantile ε)
  refine ⟨K, c, κ0, hK, hc, hκ0, N, hN2, fun n hn c' κ hct hκ t ht r e M hM hach => ?_⟩
  obtain ⟨hmass, htail⟩ := hN n hn
  obtain ⟨enc, dec, hdec, hpow, herr⟩ := hach
  choose k hk using fun m => htail (enc m) (hpow m).le
  have h := code_converse (μH := μH) (r := fun k o => ENNReal.ofReal (refK μH P A lam n k o))
    (fun k => (measurable_refMix _ _ _ _ _ _ _ _).ennreal_ofReal) hmass enc hdec k
    (U := fun m => blockU μH P A lam (k m) (enc m)) (fun m => measurable_blockU _ _ _ _ _)
    (fun m o => blockU_dominates hP (hN2.trans hn) (k m) (hpow m).le o)
    (a := n * (∫ h, c' h ∂μH) + √(n * disp μH P c') * quantile ε + K * (1 + κ) + t) (ε := ε)
    (δ := c * min 1 ((1 + t) / √n) - n * μH.real {h | c' h ≠ cfun P h})
    (fun m => by
      have h2 := hk m c' κ hct hκ t ht
      rw [Phi_quantile h0 h1] at h2
      linarith) (herr.avg hM)
  simpa using h

/-- **Third-order converse**, uniform over all codebooks. -/
theorem converse_third {P : ℝ} (hP : 0 < P) (hH : μH {0} < 1)
    (hc3 : Integrable (fun h => cfun P h ^ 3) μH) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ (K : ℝ) (N : ℕ), ∀ n, N ≤ n → ∀ r e M, 1 ≤ M → Achievable μH P ε r e n M →
      Real.log M ≤ n * capacity μH P + √(n * dispersion μH P) * quantile ε +
        Real.log n / 2 + K := by
  have ht := isTrunc_self hP hc3
  obtain ⟨K, c, κ0, hK, hc, hκ0, N, hN2, hN⟩ := converse_core hP hH ht.int2 h0 h1
  set κ := ∫ h, cfun P h ^ 3 ∂μH with hκ
  obtain ⟨N1, hN1⟩ := exists_nat_ge ((κ / κ0) ^ 2)
  refine ⟨K * (1 + κ) + Real.log 2 - Real.log c, max N N1, fun n hn r e M hM hach => ?_⟩
  have hn2 : 2 ≤ n := hN2.trans ((le_max_left _ _).trans hn)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsn1 : 1 ≤ √(n : ℝ) := by rw [Real.le_sqrt' (by norm_num)]; linarith
  have hκn : κ ≤ κ0 * √n := by
    have h2 : (κ / κ0) ^ 2 ≤ n := hN1.trans (by exact_mod_cast (le_max_right _ _).trans hn)
    have h3 := Real.le_sqrt_of_sq_le h2
    rwa [div_le_iff₀ hκ0, mul_comm] at h3
  have h := hN n ((le_max_left _ _).trans hn) _ κ ht hκn 0 le_rfl r e M hM hach
  have hz : μH.real {h | cfun P h ≠ cfun P h} = 0 := by simp
  have hmin : min 1 ((1 + 0) / √(n : ℝ)) = 1 / √n := by
    rw [add_zero, min_eq_right]; rwa [div_le_one hsn]
  rw [hz, hmin, mul_zero, sub_zero, add_zero] at h
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_mul hM'.ne' (by positivity), Real.log_mul hc.ne' (by positivity),
    Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv,
    Real.log_sqrt (by linarith)] at h2
  unfold capacity dispersion
  linarith

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
