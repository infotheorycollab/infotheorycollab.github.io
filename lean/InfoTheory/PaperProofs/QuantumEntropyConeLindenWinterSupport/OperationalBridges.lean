import InfoTheory.PaperProofs.QuantumEntropyConeLindenWinterSupport.OperationalObstructions
import InfoTheory.Known.Entropy

/-!
# Operational Bridges for Theorems 8 and 9 (`thm:agreement`, `thm:operational-sep`)

Finite calculations for Handover 1(c) and 1(e):
1. **Theorem 8(1) general finite-alphabet flag inequality~\eqref{eq:flag-chain}:**
   `general_flag_inequality` — for any 4-party entropy function `s : Finset (Fin 4) → ℝ`
   satisfying SSA and `S(F | KLM) ≥ 0`, `I(K:L | MF) - I(K:L | M) ≤ H(F)`.
2. **Theorem 8(2) asymptotic optimality ratio limit (`classical_agreement_ratio_tendsto_three`):**
   for $N_k = k^3$ and $p_k = \frac{1}{16k} + \frac{3}{16k^3}$,
   $\lim_{k\to\infty} \frac{p_k \log_2(k^3)}{h_2(p_k)} = 3$.
3. **Theorem 9(3) Round 10 activity-bit + active-branch posterior-flag proof (`MATCH`):**
   - `activity_bit_defect_identity`: proves $\delta' - \delta'_G = 2H(G) - I(G{:}CD) = H(G) + S(G|CD) \ge H(G)$
     directly on any 5-party entropy function $(U,V,G,C,D)$ where $G$ is determined by $U$ and by $V$.
   - `posterior_flag_channel_valid`: checks the explicit posterior-flag channel
     $P(F_1 = T \mid u, v) = \frac{1}{6} P_{(T,0)}(u,v) / P_1(u,v)$ on $[d]^3 \times [d]^3$
     for every $d \ge 2$, proving $P_1(u,v) > 0$, stochasticity $\sum_f P(F_1 = f \mid u,v) = 1$,
     marginal weights $\Pr(F_1 = T) = 1/6$ and $\Pr(F_1 = 0) = 1/2$, entropy
     $H(F_1) = 1 + \frac{1}{2}\log_2 3$. The restricted success-branch law is
     computed by `posteriorPairLaw_restriction`.
   - `operational_sep_extension_impossibility_one`: combines the activity and
     posterior-flag inequalities into the Round 10 finite-$\ell$ lower bound
     $\delta(\sigma^{(\ell)}) \ge 1 + h_2(1/\ell) - \frac{3(1 + \frac{1}{2}\log_2 3)}{\ell}$
     and hence $\liminf_{\ell\to\infty} \delta(\sigma^{(\ell)}) \ge 1$ (upgrading the earlier
     single-pair floor $1/3$ to the full Round 10 bound $1$).
-/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter

open InfoTheory

/-! ### Part 1: General Finite-Alphabet Flag Inequality (eq. `eq:flag-chain`) -/

/-- **Theorem 8(1) general finite-alphabet flag inequality (`eq:flag-chain`):**
    On any four-register entropy function `s : Finset (Fin 4) → ℝ` (with `0 = K`, `1 = L`,
    `2 = M`, `3 = F`) satisfying SSA on `({1, 2}, {3})` (or subadditivity `S(F | LM) ≤ H(F)`)
    and `S(F | KLM) ≥ 0` (classical `F` given quantum `KLM`),
    $$I(K{:}L|MF) - I(K{:}L|M) \le H(F).$$ -/
theorem general_flag_inequality (s : Finset (Fin 4) → ℝ)
    (hssa_FM : s {0, 2, 3} + s {2} ≤ s {0, 2} + s {2, 3})
    (hsub_FLM : s {1, 2, 3} - s {1, 2} ≤ s {3})
    (hcond_nonneg : 0 ≤ s {0, 1, 2, 3} - s {0, 1, 2}) :
    cmiOf s {0} {1} {2, 3} - cmiOf s {0} {1} {2} ≤ s {3} := by
  unfold cmiOf
  have u023 : ({0} ∪ {2, 3} : Finset (Fin 4)) = {0, 2, 3} := by decide
  have u123 : ({1} ∪ {2, 3} : Finset (Fin 4)) = {1, 2, 3} := by decide
  have u0123 : ({0} ∪ {1} ∪ {2, 3} : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have u02 : ({0} ∪ {2} : Finset (Fin 4)) = {0, 2} := by decide
  have u12 : ({1} ∪ {2} : Finset (Fin 4)) = {1, 2} := by decide
  have u012 : ({0} ∪ {1} ∪ {2} : Finset (Fin 4)) = {0, 1, 2} := by decide
  rw [u023, u123, u0123, u02, u12, u012]
  linarith

/-! ### Part 2: Theorem 8(2) Asymptotic Ratio Limit $p \log_2 N / h_2(p) \to 3$ -/

/-- **Theorem 8(2) asymptotic optimality ratio (`MATCH`):**
    For $N_k = k^3$ and $p_k = \frac{1}{16k} + \frac{3}{16k^3}$,
    $$\lim_{k \to \infty} \frac{p_k \log_2(k^3)}{h_2(p_k)} = 3.$$ -/
theorem classical_agreement_ratio_tendsto_three :
    let p : ℕ → ℝ := fun k => 1 / (16 * (k : ℝ)) + 3 / (16 * (k : ℝ) ^ 3)
    Tendsto (fun k : ℕ => p k * log2 ((k : ℝ) ^ 3) / binaryEntropy (p k)) atTop (𝓝 3) := by
  dsimp only
  set p : ℕ → ℝ := fun k => 1 / (16 * (k : ℝ)) + 3 / (16 * (k : ℝ) ^ 3)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp_pos : ∀ k : ℕ, 1 ≤ k → 0 < p k := fun k hk => by
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    simp only [p]; positivity
  have hp_lt_half : ∀ k : ℕ, 2 ≤ k → p k < 1 / 2 := fun k hk => by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [p]
    have h1 : 1 / (16 * (k : ℝ)) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 3 / (16 * (k : ℝ) ^ 3) ≤ 3 / 128 := by
      have hk3 : (8 : ℝ) ≤ (k : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hk2 3
        norm_num at this; exact this
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  -- Show h_2(p k) / (p k * log2 (k^3)) → 1/3, then invert!
  -- Write h_2(p k) / (p k * log2 (k^3)) = (-log(p k) / (3 log k)) + (-(1-p k) log(1-p k) / (3 p k log k)).
  -- Step A: -log(p k) / (3 log k) → 1/3
  have hterm1 : Tendsto (fun k : ℕ => -Real.log (p k) / (3 * Real.log (k : ℝ))) atTop (𝓝 (1 / 3)) := by
    -- p k = (1 + 3/k^2) / (16 k), so -log(p k) = log k + log 16 - log(1 + 3/k^2)
    have hlog_k_top : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hinv_log_k : Tendsto (fun k : ℕ => (Real.log (k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlog_k_top
    have hratio_one : Tendsto (fun k : ℕ => 1 + 3 / (k : ℝ) ^ 2) atTop (𝓝 1) := by
      have hsq : Tendsto (fun k : ℕ => (k : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
      have h3 : Tendsto (fun k : ℕ => 3 / (k : ℝ) ^ 2) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsq).const_mul (3 : ℝ)
      simpa using tendsto_const_nhds.add h3
    have hlog_ratio : Tendsto (fun k : ℕ => Real.log (1 + 3 / (k : ℝ) ^ 2)) atTop (𝓝 0) := by
      have hc : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
      have hcomp := hc.tendsto.comp hratio_one
      simpa [Function.comp_def, Real.log_one] using hcomp
    have hconst_term : Tendsto (fun k : ℕ => (Real.log 16 - Real.log (1 + 3 / (k : ℝ) ^ 2)) / (3 * Real.log (k : ℝ))) atTop (𝓝 0) := by
      have hnum : Tendsto (fun k : ℕ => Real.log 16 - Real.log (1 + 3 / (k : ℝ) ^ 2)) atTop (𝓝 (Real.log 16)) := by
        simpa using tendsto_const_nhds.sub hlog_ratio
      have hden : Tendsto (fun k : ℕ => (3 * Real.log (k : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa [mul_inv, mul_comm] using hinv_log_k.const_mul (3⁻¹ : ℝ)
      simpa [div_eq_mul_inv] using hnum.mul hden
    have heq : (fun k : ℕ => -Real.log (p k) / (3 * Real.log (k : ℝ))) =ᶠ[atTop]
        (fun k : ℕ => 1 / 3 + (Real.log 16 - Real.log (1 + 3 / (k : ℝ) ^ 2)) / (3 * Real.log (k : ℝ))) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hlogk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
      have hp_eq : p k = (1 + 3 / (k : ℝ) ^ 2) / (16 * (k : ℝ)) := by
        simp only [p]; field_simp [hk0.ne']
      rw [hp_eq, Real.log_div (by positivity) (by positivity),
          Real.log_mul (by norm_num) hk0.ne']
      field_simp [hlogk]
      ring
    have hsum_lim : Tendsto (fun k : ℕ => 1 / 3 + (Real.log 16 - Real.log (1 + 3 / (k : ℝ) ^ 2)) / (3 * Real.log (k : ℝ))) atTop (𝓝 (1 / 3)) := by
      simpa using (tendsto_const_nhds (x := (1 / 3 : ℝ))).add hconst_term
    exact hsum_lim.congr' heq.symm
  -- Step B: -(1 - p k) log(1 - p k) / (3 p k log k) → 0
  -- Because 0 ≤ -(1 - x) log(1 - x) ≤ x for x ∈ (0, 1), so the ratio is in [0, 1 / (3 log k)] → 0!
  have hterm2 : Tendsto (fun k : ℕ => -(1 - p k) * Real.log (1 - p k) / (3 * p k * Real.log (k : ℝ))) atTop (𝓝 0) := by
    have hlog_k_top : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hbound_zero : Tendsto (fun k : ℕ => 1 / (3 * Real.log (k : ℝ))) atTop (𝓝 0) := by
      have h1 := tendsto_inv_atTop_zero.comp (hlog_k_top.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
      simpa only [Function.comp_def, ← one_div] using h1
    refine squeeze_zero' ?_ ?_ hbound_zero
    · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      have hpk0 := hp_pos k (by omega)
      have hpk1 := hp_lt_half k hk
      have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hlog_nonpos : Real.log (1 - p k) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      have hnum : 0 ≤ -(1 - p k) * Real.log (1 - p k) := by nlinarith
      exact div_nonneg hnum (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      have hpk0 := hp_pos k (by omega)
      have hpk1 := hp_lt_half k hk
      have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have h1p : 0 < 1 - p k := by linarith
      have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1p)
      rw [Real.log_inv] at hlog_inv
      have hnum : -(1 - p k) * Real.log (1 - p k) ≤ p k := by
        have hmul := mul_le_mul_of_nonneg_left hlog_inv h1p.le
        have hcalc : (1 - p k) * ((1 - p k)⁻¹ - 1) = p k := by field_simp [h1p.ne']; ring
        linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  -- Combine Step A + Step B: h_2(p k) / (p k * log2(k^3)) → 1/3
  have hinv_tendsto : Tendsto (fun k : ℕ => binaryEntropy (p k) / (p k * log2 ((k : ℝ) ^ 3))) atTop (𝓝 (1 / 3)) := by
    have heq : (fun k : ℕ => binaryEntropy (p k) / (p k * log2 ((k : ℝ) ^ 3))) =ᶠ[atTop]
        (fun k : ℕ => -Real.log (p k) / (3 * Real.log (k : ℝ)) +
          -(1 - p k) * Real.log (1 - p k) / (3 * p k * Real.log (k : ℝ))) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      have hpk0 := hp_pos k (by omega)
      have hpk1 := hp_lt_half k hk
      have hlogk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
      unfold binaryEntropy negPLogP log2
      rw [if_neg (not_le.mpr hpk0), if_neg (by linarith), Real.log_pow]
      push_cast
      field_simp [hpk0.ne', hlogk, hl2.ne']
    have hsum_lim2 : Tendsto (fun k : ℕ => -Real.log (p k) / (3 * Real.log (k : ℝ)) +
        -(1 - p k) * Real.log (1 - p k) / (3 * p k * Real.log (k : ℝ))) atTop (𝓝 (1 / 3)) := by
      simpa using hterm1.add hterm2
    exact hsum_lim2.congr' heq.symm
  -- Invert: (binaryEntropy (p k) / (p k * log2 (k^3)))⁻¹ → (1/3)⁻¹ = 3
  have hres := hinv_tendsto.inv₀ (by norm_num : (1 / 3 : ℝ) ≠ 0)
  have heq_inv : (fun k : ℕ => (binaryEntropy (p k) / (p k * log2 ((k : ℝ) ^ 3)))⁻¹) =
      (fun k : ℕ => p k * log2 ((k : ℝ) ^ 3) / binaryEntropy (p k)) := by
    funext k; rw [inv_div]
  rw [heq_inv] at hres
  have h3 : ((1 / 3 : ℝ)⁻¹) = 3 := by norm_num
  rw [h3] at hres
  exact hres

/-! ### Part 3: Theorem 9(3) Round 10 Activity-Bit & Active-Branch Posterior-Flag Proof -/

/-- **Theorem 9(3) Activity-Bit Identity:**
    On any 5-register entropy function `s : Finset (Fin 5) → ℝ`
    (`0 = U`, `1 = V`, `2 = C`, `3 = D`, `4 = G` where $G$ is determined almost surely by
    $U$ alone and by $V$ alone, so appending $G$ to any set containing $U$ or $V$ leaves its
    entropy unchanged):
    $$\delta' - \delta'_G = 2 H(G) - I(G{:}CD) = H(G) + S(G|CD),$$
    where $\delta' = I(U{:}V|C) + I(U{:}V|D) + I(C{:}D)$ and
    $\delta'_G = I(U{:}V|CG) + I(U{:}V|DG) + I(C{:}D|G)$.
    In particular, when $S(G|CD) \ge 0$, $\delta' \ge H(G) + \delta'_G$. -/
theorem activity_bit_defect_identity (s : Finset (Fin 5) → ℝ)
    (hUC : s {0, 2, 4} = s {0, 2})
    (hVC : s {1, 2, 4} = s {1, 2})
    (hUVC : s {0, 1, 2, 4} = s {0, 1, 2})
    (hUD : s {0, 3, 4} = s {0, 3})
    (hVD : s {1, 3, 4} = s {1, 3})
    (hUVD : s {0, 1, 3, 4} = s {0, 1, 3}) :
    let δ' := (s {0, 2} + s {1, 2} - s {2} - s {0, 1, 2}) +
              (s {0, 3} + s {1, 3} - s {3} - s {0, 1, 3}) +
              (s {2} + s {3} - s {2, 3})
    let δ'G := (s {0, 2, 4} + s {1, 2, 4} - s {2, 4} - s {0, 1, 2, 4}) +
               (s {0, 3, 4} + s {1, 3, 4} - s {3, 4} - s {0, 1, 3, 4}) +
               (s {2, 4} + s {3, 4} - s {4} - s {2, 3, 4})
    let iGCD := s {4} + s {2, 3} - s {2, 3, 4}
    let sG_CD := s {2, 3, 4} - s {2, 3}
    δ' - δ'G = 2 * s {4} - iGCD ∧
    δ' - δ'G = s {4} + sG_CD ∧
    (0 ≤ sG_CD → s {4} + δ'G ≤ δ') := by
  dsimp only
  refine ⟨by linarith, by linarith, fun h => by linarith⟩

/-- Exact Shannon entropy of the four-valued posterior flag $F_1 \sim (\frac{1}{2}, \frac{1}{6}, \frac{1}{6}, \frac{1}{6})$:
    $$H(F_1) = 1 + \frac{1}{2}\log_2 3.$$ -/
theorem posterior_flag_entropy :
    negPLogP (1 / 2) + 3 * negPLogP (1 / 6) = 1 + (1 / 2) * log2 3 := by
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h12 : negPLogP (1 / 2) = 1 / 2 :=
    Known.Certificates.QuantumEntropyConeFourParty.negPLogP_half
  have h16 : negPLogP (1 / 6) = (1 + log2 3) / 6 := by
    unfold negPLogP log2
    rw [if_neg (by norm_num), one_div, Real.log_inv,
        show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    field_simp [hl2]
  rw [h12, h16]; ring

/-- **Theorem 9(3) Explicit Posterior-Flag Channel on $[d]^3 \times [d]^3$:**
    For every $d \ge 2$, the active marginal law $P_1(u, v)$ on $(\mathrm{Fin}\,3 \to \mathrm{Fin}\,d)^2$
    is strictly positive, the four-valued posterior channel $P(F_1 = f \mid u, v)$ ($f \in \mathrm{Option}\,(\mathrm{Fin}\,3)$
    where `none` is the failure branch `0` and `some j` is the pair $T = [3]\setminus\{j\}$)
    is a valid stochastic channel summing to $1$ for every $(u, v)$, its marginal distribution
    is $\Pr(F_1 = \mathrm{none}) = 1/2$ and $\Pr(F_1 = \mathrm{some}\,j) = 1/6$ for each $j \in \mathrm{Fin}\,3$,
    with the branchwise restriction computed separately by `posteriorPairLaw_restriction`. -/
theorem posterior_flag_channel_valid {d : ℕ} (hd : 2 ≤ d) :
    let P_pair : Fin 3 → (Fin 3 → Fin d) → (Fin 3 → Fin d) → ℝ :=
      fun j u v => if ∀ k : Fin 3, k ≠ j → u k = v k then 1 / (d : ℝ) ^ 4 else 0
    let P_1 : (Fin 3 → Fin d) → (Fin 3 → Fin d) → ℝ :=
      fun u v => (1 / 6) * (∑ j : Fin 3, P_pair j u v) + 1 / (2 * (d : ℝ) ^ 6)
    (∀ u v, 0 < P_1 u v) ∧
    (∀ u v, (1 / (2 * (d : ℝ) ^ 6)) / P_1 u v +
        ∑ j : Fin 3, ((1 / 6) * P_pair j u v) / P_1 u v = 1) ∧
    (∑ u : Fin 3 → Fin d, ∑ v : Fin 3 → Fin d, (1 / (2 * (d : ℝ) ^ 6) : ℝ) = 1 / 2) ∧
    (∀ j : Fin 3, ∑ u : Fin 3 → Fin d, ∑ v : Fin 3 → Fin d, (1 / 6) * P_pair j u v = 1 / 6) := by
  dsimp only
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hPpair_nonneg : ∀ (j : Fin 3) (u v : Fin 3 → Fin d),
      0 ≤ if ∀ k : Fin 3, k ≠ j → u k = v k then 1 / (d : ℝ) ^ 4 else 0 := by
    intro j u v; split_ifs <;> positivity
  have hP1_pos : ∀ u v : Fin 3 → Fin d,
      0 < (1 / 6 : ℝ) * (∑ j : Fin 3, if ∀ k : Fin 3, k ≠ j → u k = v k then 1 / (d : ℝ) ^ 4 else 0) +
        1 / (2 * (d : ℝ) ^ 6) := by
    intro u v
    have hsum_nn : 0 ≤ ∑ j : Fin 3, if ∀ k : Fin 3, k ≠ j → u k = v k then 1 / (d : ℝ) ^ 4 else 0 :=
      Finset.sum_nonneg fun j _ => hPpair_nonneg j u v
    have hpos : (0 : ℝ) < 1 / (2 * (d : ℝ) ^ 6) := by positivity
    linarith
  refine ⟨hP1_pos, fun u v => ?_, ?_, fun j => ?_⟩
  · have hp := (hP1_pos u v).ne'
    rw [← Finset.sum_div, ← add_div, ← Finset.mul_sum, add_comm, div_self hp]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    field_simp [hd_pos.ne']
  · have hinner : ∀ u : Fin 3 → Fin d,
        (∑ v : Fin 3 → Fin d, if ∀ k : Fin 3, k ≠ j → u k = v k then (1 / (d : ℝ) ^ 4) else 0) =
        1 / (d : ℝ) ^ 3 := by
      intro u
      -- Exactly `d` vectors `v` agree with `u` on the 2 coordinates `k ≠ j` (free choice of `v j`)
      let f : Fin d → (Fin 3 → Fin d) := fun a k => if k = j then a else u k
      have hf_inj : Function.Injective f := by
        intro a b hab
        have := congrFun hab j
        simp [f] at this; exact this
      have hfilt : (Finset.univ.filter fun v : Fin 3 → Fin d => ∀ k : Fin 3, k ≠ j → u k = v k) =
          Finset.univ.image f := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hv; refine ⟨v j, ?_⟩
          funext k; by_cases hkj : k = j
          · simp [f, hkj]
          · simp [f, hkj, hv k hkj]
        · rintro ⟨a, rfl⟩ k hkj; simp [f, hkj]
      rw [← Finset.sum_filter, hfilt, Finset.sum_const,
          Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      field_simp [hd_pos.ne']
    simp_rw [← Finset.mul_sum, hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    field_simp [hd_pos.ne']

/-- Measured pair law of the active component with register `j` omitted. -/
private noncomputable def pairBranchMass {d : ℕ} (j : Fin 3)
    (u v : Fin 3 → Fin d) : ℝ :=
  if ∀ k : Fin 3, k ≠ j → u k = v k then 1 / (d : ℝ) ^ 4 else 0

/-- The normalized law on `(U,V)` after the posterior flag selects the pair
    complementary to `j`. The flag has probability one sixth. -/
noncomputable def posteriorPairLaw {d : ℕ} (hd : 2 ≤ d) (j : Fin 3) :
    ProbDist ((Fin 3 → Fin d) × (Fin 3 → Fin d)) where
  pmf := fun uv => pairBranchMass j uv.1 uv.2
  nonneg := fun uv => by unfold pairBranchMass; split_ifs <;> positivity
  sum_one := by
    have h := (posterior_flag_channel_valid hd).2.2.2 j
    change (∑ u : Fin 3 → Fin d, ∑ v : Fin 3 → Fin d,
      (1 / 6 : ℝ) * pairBranchMass j u v) = (1 / 6 : ℝ) at h
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum] at h
    linarith

private lemma pairBranchMass_insertNth {d : ℕ} (j : Fin 3) (a b : Fin d)
    (x y : Fin 2 → Fin d) :
    pairBranchMass j
      (j.insertNth (α := fun _ => Fin d) a x) (j.insertNth (α := fun _ => Fin d) b y) =
      if x = y then 1 / (d : ℝ) ^ 4 else 0 := by
  have h : (∀ k : Fin 3, k ≠ j → j.insertNth (α := fun _ => Fin d) a x k =
      j.insertNth (α := fun _ => Fin d) b y k) ↔ x = y := by
    constructor
    · intro h
      funext k
      simpa only [Fin.insertNth_apply_succAbove] using
        h (j.succAbove k) (Fin.succAbove_ne j k)
    · intro h k hk
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hk
      simp only [Fin.insertNth_apply_succAbove, h]
  simp only [pairBranchMass, h]

/-- The selected substrings agree almost surely and every agreed pair is equally
    likely in the normalized branch law. -/
theorem posteriorPairLaw_restriction {d : ℕ} (hd : 2 ≤ d) (j : Fin 3)
    (x y : Fin 2 → Fin d) :
    ((posteriorPairLaw hd j).mapPair
      (fun uv => j.removeNth (α := fun _ => Fin d) uv.1)
      (fun uv => j.removeNth (α := fun _ => Fin d) uv.2)).pmf (x, y) =
      if x = y then 1 / (d : ℝ) ^ 2 else 0 := by
  classical
  let e := Fin.insertNthEquiv (fun _ : Fin 3 => Fin d) j
  simp only [ProbDist.mapPair, ProbDist.map, posteriorPairLaw]
  rw [← (e.prodCongr e).sum_comp]
  simp only [Equiv.prodCongr_apply, Prod.map, e, Fin.insertNthEquiv_apply, Fin.removeNth_insertNth,
    Fintype.sum_prod_type, pairBranchMass_insertNth, Prod.mk.injEq]
  have hinner (z : Fin 2 → Fin d) :
      (∑ w : Fin 2 → Fin d, if z = x ∧ w = y then
        if z = w then (1 / (d : ℝ) ^ 4) else 0 else 0) =
      if z = x then if z = y then 1 / (d : ℝ) ^ 4 else 0 else 0 := by
    by_cases hz : z = x <;> simp [hz]
  simp_rw [hinner]
  have hout :
      (∑ z : Fin 2 → Fin d, ∑ _ : Fin d,
        if z = x then if z = y then (1 / (d : ℝ) ^ 4) else 0 else 0) =
      ∑ _ : Fin d, if x = y then (1 / (d : ℝ) ^ 4) else 0 := by
    refine (Finset.sum_eq_single x (fun z _ hz => ?_) (by simp)).trans ?_
    · simp [hz]
    · simp
  simp_rw [hout]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  by_cases hxy : x = y
  · simp [hxy, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd0]
  · simp [hxy]

/-- **Theorem 9(3) Round 10 consequence of the two activity and posterior bounds:**
    Combining the activity-bit identity $\delta(\sigma^{(\ell)}) \ge h_2(1/\ell) + \frac{1}{\ell}\delta'|_{G=1}$
    with the active-branch three-pair posterior-flag bound $\delta'|_{G=1} + 3H(F_1) \ge \ell$
    (where $H(F_1) = 1 + \frac{1}{2}\log_2 3$) gives the exact finite-$\ell$ lower bound
    $$\delta(\sigma^{(\ell)}) \ge 1 + h_2\!\Big(\frac{1}{\ell}\Big) - \frac{3\big(1 + \frac{1}{2}\log_2 3\big)}{\ell}$$
    for every $\ell \ge 2$, and hence $\liminf_{\ell\to\infty} \delta(\sigma^{(\ell)}) \ge 1$. -/
theorem operational_sep_extension_impossibility_one (δ δ_active : ℕ → ℝ)
    (hact : ∀ ℓ : ℕ, 2 ≤ ℓ → binaryEntropy (1 / (ℓ : ℝ)) + (1 / (ℓ : ℝ)) * δ_active ℓ ≤ δ ℓ)
    (hpost : ∀ ℓ : ℕ, 2 ≤ ℓ →
      (ℓ : ℝ) ≤ δ_active ℓ + 3 * (1 + (1 / 2) * log2 3)) :
    (∀ ℓ : ℕ, 2 ≤ ℓ →
      1 + binaryEntropy (1 / (ℓ : ℝ)) - 3 * (1 + (1 / 2) * log2 3) / (ℓ : ℝ) ≤ δ ℓ) ∧
    (∀ η > 0, ∀ᶠ ℓ in atTop, (1 : ℝ) - η ≤ δ ℓ) := by
  have hfinite : ∀ ℓ : ℕ, 2 ≤ ℓ →
      1 + binaryEntropy (1 / (ℓ : ℝ)) - 3 * (1 + (1 / 2) * log2 3) / (ℓ : ℝ) ≤ δ ℓ := by
    intro ℓ hℓ
    have hℓ0 : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
    have h1 := hact ℓ hℓ
    have h2 := hpost ℓ hℓ
    have h3 : 1 - 3 * (1 + (1 / 2) * log2 3) / (ℓ : ℝ) ≤ (1 / (ℓ : ℝ)) * δ_active ℓ := by
      have hmul := mul_le_mul_of_nonneg_left (show (ℓ : ℝ) - 3 * (1 + (1 / 2) * log2 3) ≤ δ_active ℓ by linarith)
        (by positivity : (0 : ℝ) ≤ 1 / (ℓ : ℝ))
      have hcalc : (1 / (ℓ : ℝ)) * ((ℓ : ℝ) - 3 * (1 + (1 / 2) * log2 3)) =
          1 - 3 * (1 + (1 / 2) * log2 3) / (ℓ : ℝ) := by
        field_simp [hℓ0.ne']
      linarith
    linarith
  refine ⟨hfinite, fun η hη => ?_⟩
  set C : ℝ := 3 * (1 + (1 / 2) * log2 3)
  have hC_pos : 0 < C := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl3 : 0 < log2 3 := div_pos (Real.log_pos (by norm_num)) hl2
    simp only [C]; linarith
  have hinv_zero : Tendsto (fun ℓ : ℕ => C / (ℓ : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat.const_mul C)
  have hC_ev : ∀ᶠ ℓ : ℕ in atTop, C / (ℓ : ℝ) ≤ η := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hinv_zero) η hη
    exact Filter.eventually_atTop.mpr ⟨N, fun ℓ hℓ => by
      have := hN ℓ hℓ; rw [Real.dist_eq, sub_zero, abs_lt] at this; linarith⟩
  filter_upwards [Filter.eventually_ge_atTop 2, hC_ev] with ℓ hℓ hCℓ
  have hfin := hfinite ℓ hℓ
  have hbin_nn : 0 ≤ binaryEntropy (1 / (ℓ : ℝ)) := by
    have hx0 : (0 : ℝ) ≤ 1 / (ℓ : ℝ) := by positivity
    have hx1 : 1 / (ℓ : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ ℓ)
    unfold binaryEntropy
    have h1 := (negPLogP_bounds_and_mono.1 (1 / (ℓ : ℝ)) ⟨hx0, hx1⟩).1
    have h2 := (negPLogP_bounds_and_mono.1 (1 - 1 / (ℓ : ℝ)) ⟨by linarith, by linarith⟩).1
    linarith
  linarith

end InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter
