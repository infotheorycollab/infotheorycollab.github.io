import InfoTheory.PaperProofs.QuantumEntropyConeLindenWinterSupport.TangentCone
import Mathlib.Analysis.Convex.Caratheodory

/-!
# Tangent-Cone and Superpolynomial-Dimension Bridges (Theorems 5 and 6)

Analytic and combinatorial deductions for Theorems 5 and 6:
1. **Theorem 5(1) union bound forcing $\epsilon_n \to 0$ (`union_bound_infidelity_tendsto_zero`):**
   if $s_{\{i\}}(\psi_n) \to 0$ for every $i \in \mathrm{Fin}\,N$, then
   $\sum_{i=1}^N (1 - 2^{-s_{\{i\}}(\psi_n)}) \to 0$. The application assumes the bound of this sum on $\epsilon_n$.
2. **Theorem 5(1) converse overlap bound (`ghz_converse_overlap_maximizer`):**
   for $0 < \epsilon < 1$ with $\sqrt{\epsilon}\sqrt{\binom{N}{2}} \le \frac{1}{2}\sqrt{1-\epsilon}$
   and every $q \in [0, 1]$,
   $\sqrt{1-\epsilon}\sqrt{1-q} + \sqrt{\epsilon}\sqrt{\binom{N}{2}}\,q \le \sqrt{1-\epsilon}$,
   the scalar estimate used when checking product-overlap maximality for $|\psi_\epsilon\rangle =
   \sqrt{1-\epsilon}|0^{\otimes N}\rangle + \sqrt{\epsilon}\sum_{|J|\ge 2}\sqrt{p_J}|1_J 0_{J^c}\rangle$.
3. **Theorem 5(1) compactness of $G = \mathrm{conv}\{g_J : |J| \ge 2\}$ (`isCompact_ghzHull`):**
   proves that the finite convex hull $G \subset (\mathrm{Finset}\,(\mathrm{Fin}\,N) \to \mathbb{R})$
   is compact.
4. **Theorem 5(2) tensor-power dimension bound & limit (`sharpness_dim_bound_and_limit`):**
   for every $\beta > 0$ and $m(\epsilon) = \lfloor \frac{\beta}{2\log_2 3} \log_2(1/\epsilon) \rfloor$:
   - for all sufficiently small $\epsilon > 0$, $1 + 3^{m(\epsilon)} \le \epsilon^{-\beta}$,
   - for every $T$, $\frac{h_2(\epsilon) g_{[5]}(T) + \epsilon m(\epsilon) s_T}{\epsilon \log_2(1/\epsilon)}
     \to g_{[5]}(T) + \frac{\beta}{2\log_2 3} s_T$ as $\epsilon \to 0^+$.
-/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter

open InfoTheory

/-- **Theorem 5(1) union bound forcing $\epsilon_n \to 0$:**
    If $s_i(n) \to 0$ for each $i \in \mathrm{Fin}\,N$ and
    $0 \le \epsilon_n \le \sum_{i : \mathrm{Fin}\,N} (1 - 2^{-s_i(n)})$, then $\epsilon_n \to 0$. -/
theorem union_bound_infidelity_tendsto_zero {N : ℕ}
    (s : Fin N → ℕ → ℝ) (ε : ℕ → ℝ)
    (hε0 : ∀ n, 0 ≤ ε n)
    (hε_ub : ∀ n, ε n ≤ ∑ i : Fin N, (1 - (2 : ℝ) ^ (-s i n)))
    (hs_zero : ∀ i : Fin N, Tendsto (s i) atTop (𝓝 0)) :
    Tendsto ε atTop (𝓝 0) := by
  have hsum_zero : Tendsto (fun n => ∑ i : Fin N, (1 - (2 : ℝ) ^ (-s i n))) atTop (𝓝 0) := by
    have hterm : ∀ i : Fin N, Tendsto (fun n => 1 - (2 : ℝ) ^ (-s i n)) atTop (𝓝 0) := by
      intro i
      have hneg : Tendsto (fun n => -s i n) atTop (𝓝 0) := by simpa using (hs_zero i).neg
      have hpow : Tendsto (fun n => (2 : ℝ) ^ (-s i n)) atTop (𝓝 1) := by
        have hc : ContinuousAt (fun x : ℝ => (2 : ℝ) ^ x) 0 :=
          Real.continuousAt_const_rpow (by norm_num)
        simpa [Function.comp_def, Real.rpow_zero] using hc.tendsto.comp hneg
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
    have hgen : ∀ S : Finset (Fin N), Tendsto (fun n => ∑ i ∈ S, (1 - (2 : ℝ) ^ (-s i n))) atTop (𝓝 0) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp [tendsto_const_nhds]
      | cons a s ha ih =>
        simp_rw [Finset.sum_cons]
        simpa using (hterm a).add ih
    exact hgen Finset.univ
  exact squeeze_zero hε0 hε_ub hsum_zero

/-- **Theorem 5(1) converse product-overlap maximizer bound:**
    For $0 \le \epsilon < 1$, $M \ge 0$ (standing for $\binom{N}{2}$) with
    $\sqrt{\epsilon}\sqrt{M} \le \frac{1}{2}\sqrt{1-\epsilon}$, and every $q \in [0, 1]$,
    $$\sqrt{1-\epsilon}\sqrt{1-q} + \sqrt{\epsilon}\sqrt{M}\,q \le \sqrt{1-\epsilon}.$$ -/
theorem ghz_converse_overlap_maximizer {ε M q : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hM0 : 0 ≤ M)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hsmall : Real.sqrt ε * Real.sqrt M ≤ (1 / 2) * Real.sqrt (1 - ε)) :
    Real.sqrt (1 - ε) * Real.sqrt (1 - q) + Real.sqrt ε * Real.sqrt M * q ≤ Real.sqrt (1 - ε) := by
  have hsqrt_le : Real.sqrt (1 - q) ≤ 1 - q / 2 := by
    have h1 : 0 ≤ 1 - q / 2 := by linarith
    have h2 : 1 - q ≤ (1 - q / 2) ^ 2 := by nlinarith
    calc Real.sqrt (1 - q) ≤ Real.sqrt ((1 - q / 2) ^ 2) := Real.sqrt_le_sqrt h2
      _ = 1 - q / 2 := Real.sqrt_sq h1
  have hs1ε : 0 ≤ Real.sqrt (1 - ε) := Real.sqrt_nonneg _
  nlinarith

/-- **Theorem 5(1) compactness of $G = \mathrm{conv}\{g_J : J \subseteq [N], |J| \ge 2\}$:**
    The convex hull of the finite set of $N$-party GHZ cut generators is compact. -/
theorem isCompact_ghzHull (N : ℕ) :
    IsCompact (convexHull ℝ ((Finset.univ.filter fun J : Finset (Fin N) => 2 ≤ J.card).image
      (fun J => (ghzCut J : Finset (Fin N) → ℝ)) : Set (Finset (Fin N) → ℝ))) :=
  (Finset.finite_toSet _).isCompact_convexHull (𝕜 := ℝ)

/-- **Theorem 5(2) tensor-power dimension bound and scalar limit:**
    For every $\beta > 0$, setting $m(\epsilon) = \lfloor \frac{\beta}{2\log_2 3}\log_2(1/\epsilon) \rfloor$:
    1. For all sufficiently small $\epsilon > 0$, $1 + 3^{m(\epsilon)} \le \epsilon^{-\beta}$.
    2. For any $g_T, s_T \in \mathbb{R}$, as $\epsilon \to 0^+$,
       $$\frac{h_2(\epsilon) g_T + \epsilon m(\epsilon) s_T}{\epsilon \log_2(1/\epsilon)}
         \longrightarrow g_T + \frac{\beta}{2\log_2 3} s_T.$$ -/
theorem sharpness_dim_bound_and_limit {β : ℝ} (hβ : 0 < β) (gT sT : ℝ) :
    let m : ℝ → ℕ := fun ε => Nat.floor ((β / (2 * log2 3)) * log2 (1 / ε))
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 + (3 : ℝ) ^ (m ε) ≤ ε ^ (-β)) ∧
    Tendsto (fun ε : ℝ => (binaryEntropy ε * gT + ε * (m ε : ℝ) * sT) / (ε * log2 (1 / ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 (gT + (β / (2 * log2 3)) * sT)) := by
  dsimp only
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < log2 3 := div_pos (Real.log_pos (by norm_num)) hl2
  set c : ℝ := β / (2 * log2 3)
  have hc : 0 < c := by positivity
  set m : ℝ → ℕ := fun ε => Nat.floor (c * log2 (1 / ε))
  constructor
  · -- Part 1: 1 + 3^(m ε) ≤ ε^(-β) for ε ∈ (0, 2^(-2/β))
    -- Because 3^(m ε) ≤ 3^((β/(2 log2 3)) * log2(1/ε)) = 2^((β/2) log2(1/ε)) = ε^(-β/2),
    -- and for ε^(-β/2) ≥ 2 (i.e. ε ≤ 2^(-2/β)), 1 + ε^(-β/2) ≤ 2 ε^(-β/2) ≤ (ε^(-β/2))^2 = ε^(-β)!
    have hδ : 0 < (2 : ℝ) ^ (-(2 / β)) := Real.rpow_pos_of_pos (by norm_num) _
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε0, hε_lt⟩
    have hε1 : ε < 1 := by
      have hlt1 : (2 : ℝ) ^ (-(2 / β)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hβ])
      exact lt_trans hε_lt hlt1
    have hlog_inv_pos : 0 < log2 (1 / ε) := by
      unfold log2; exact div_pos (Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hε0).mpr hε1)) hl2
    have hm_le : (m ε : ℝ) ≤ c * log2 (1 / ε) := Nat.floor_le (mul_nonneg hc.le hlog_inv_pos.le)
    have h3m : (3 : ℝ) ^ (m ε) ≤ ε ^ (-(β / 2)) := by
      have h1 : (3 : ℝ) ^ (m ε) = (3 : ℝ) ^ (m ε : ℝ) := (Real.rpow_natCast 3 (m ε)).symm
      rw [h1]
      calc (3 : ℝ) ^ (m ε : ℝ)
          ≤ (3 : ℝ) ^ (c * log2 (1 / ε)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le
        _ = ε ^ (-(β / 2)) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
                Real.rpow_def_of_pos hε0]
            congr 1
            simp only [c, log2]
            rw [one_div, Real.log_inv]
            have hl3ne : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
            field_simp [hl2.ne', hl3ne]
    -- Show 2 ≤ ε ^ (-(β / 2))
    have h2le : (2 : ℝ) ≤ ε ^ (-(β / 2)) := by
      have hinv : ε ^ (-(β / 2)) = (ε⁻¹) ^ (β / 2) := by
        rw [Real.rpow_neg hε0.le, Real.inv_rpow hε0.le]
      have hlt_inv : (2 : ℝ) ^ (2 / β) ≤ ε⁻¹ := by
        have h1 : ((2 : ℝ) ^ (-(2 / β)))⁻¹ ≤ ε⁻¹ :=
          inv_anti₀ hε0 hε_lt.le
        rwa [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg] at h1
      rw [hinv]
      calc (2 : ℝ) = ((2 : ℝ) ^ (2 / β)) ^ (β / 2) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            have hexp : (2 / β) * (β / 2) = 1 := by field_simp [hβ.ne']
            rw [hexp, Real.rpow_one]
        _ ≤ (ε⁻¹) ^ (β / 2) := Real.rpow_le_rpow (by positivity) hlt_inv (by positivity)
    have hsq : ε ^ (-β) = (ε ^ (-(β / 2))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
      congr 1; push_cast; ring
    rw [hsq]
    nlinarith
  · -- Part 2: limit (h_2(ε) gT + ε m(ε) sT) / (ε log2(1/ε)) → gT + c * sT as ε → 0^+
    -- Split into (binaryEntropy ε / (ε log2(1/ε))) * gT + (m ε / log2(1/ε)) * sT
    have hlog_top : Tendsto (fun ε : ℝ => log2 (1 / ε)) (𝓝[>] (0 : ℝ)) atTop := by
      have hinv_top : Tendsto (fun ε : ℝ => (1 : ℝ) / ε) (𝓝[>] (0 : ℝ)) atTop := by
        simpa [one_div] using tendsto_inv_nhdsGT_zero
      have hln_top : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] (0 : ℝ)) atTop :=
        Real.tendsto_log_atTop.comp hinv_top
      have hdiv : (fun ε : ℝ => log2 (1 / ε)) = (fun ε : ℝ => (Real.log 2)⁻¹ * Real.log (1 / ε)) := by
        funext ε; unfold log2; ring
      rw [hdiv]
      exact hln_top.const_mul_atTop (inv_pos.mpr hl2)
    have hinv_log_zero : Tendsto (fun ε : ℝ => (log2 (1 / ε))⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlog_top
    -- Term 1: binaryEntropy ε / (ε log2(1/ε)) → 1
    have hterm1 : Tendsto (fun ε : ℝ => binaryEntropy ε / (ε * log2 (1 / ε))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      -- binaryEntropy ε = ε log2(1/ε) + negPLogP(1 - ε), and 0 ≤ negPLogP(1 - ε) ≤ ε / ln 2
      -- so binaryEntropy ε / (ε log2(1/ε)) = 1 + negPLogP(1 - ε) / (ε log2(1/ε)),
      -- where 0 ≤ negPLogP(1 - ε) / (ε log2(1/ε)) ≤ 1 / (ln 2 * log2(1/ε)) → 0!
      have hrem_zero : Tendsto (fun ε : ℝ => negPLogP (1 - ε) / (ε * log2 (1 / ε))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hub : Tendsto (fun ε : ℝ => (Real.log 2)⁻¹ * (log2 (1 / ε))⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using hinv_log_zero.const_mul (Real.log 2)⁻¹
        refine squeeze_zero' ?_ ?_ hub
        · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε ⟨hε0, hε1⟩
          have hlogp : 0 < log2 (1 / ε) := by
            unfold log2; exact div_pos (Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hε0).mpr (by linarith))) hl2
          have hnn := (negPLogP_bounds_and_mono.1 (1 - ε) ⟨by linarith, by linarith⟩).1
          exact div_nonneg hnn (mul_pos hε0 hlogp).le
        · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε ⟨hε0, hε1⟩
          have hlogp : 0 < log2 (1 / ε) := by
            unfold log2; exact div_pos (Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hε0).mpr (by linarith))) hl2
          have h1ε : 0 < 1 - ε := by linarith
          have hpart2 : negPLogP (1 - ε) ≤ ε / Real.log 2 := by
            unfold negPLogP log2
            rw [if_neg (by linarith)]
            have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1ε)
            rw [Real.log_inv] at hlog
            have hmul := mul_le_mul_of_nonneg_left hlog h1ε.le
            have hrhs : (1 - ε) * ((1 - ε)⁻¹ - 1) = ε := by field_simp [h1ε.ne']; ring
            have hlhs : -(1 - ε) * (Real.log (1 - ε) / Real.log 2) =
                ((1 - ε) * (-Real.log (1 - ε))) / Real.log 2 := by ring
            rw [hlhs]
            exact div_le_div_of_nonneg_right (by linarith) hl2.le
          have hdiv := div_le_div_of_nonneg_right hpart2 (mul_pos hε0 hlogp).le
          have hrhs : ε / Real.log 2 / (ε * log2 (1 / ε)) = (Real.log 2)⁻¹ * (log2 (1 / ε))⁻¹ := by
            field_simp [hε0.ne', hl2.ne', hlogp.ne']
          linarith
      have heq : (fun ε : ℝ => binaryEntropy ε / (ε * log2 (1 / ε))) =ᶠ[𝓝[>] (0 : ℝ)]
          (fun ε : ℝ => 1 + negPLogP (1 - ε) / (ε * log2 (1 / ε))) := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε ⟨hε0, hε1⟩
        have hlogp : 0 < log2 (1 / ε) := by
          unfold log2; exact div_pos (Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hε0).mpr (by linarith))) hl2
        unfold binaryEntropy
        have h1 : negPLogP ε = ε * log2 (1 / ε) := by
          unfold negPLogP log2
          rw [if_neg (not_le.mpr hε0), one_div, Real.log_inv]; ring
        rw [h1, add_div, div_self (mul_pos hε0 hlogp).ne']
      have h1lim : Tendsto (fun ε : ℝ => 1 + negPLogP (1 - ε) / (ε * log2 (1 / ε))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hrem_zero
      exact h1lim.congr' heq.symm
    -- Term 2: m ε / log2(1/ε) → c
    have hterm2 : Tendsto (fun ε : ℝ => (m ε : ℝ) / log2 (1 / ε)) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
      have hlo : Tendsto (fun ε : ℝ => c - (log2 (1 / ε))⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
        simpa using (tendsto_const_nhds (x := c)).sub hinv_log_zero
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε ⟨hε0, hε1⟩
        have hlogp : 0 < log2 (1 / ε) := by
          unfold log2; exact div_pos (Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hε0).mpr (by linarith))) hl2
        have hfl : c * log2 (1 / ε) - 1 < (m ε : ℝ) := by
          have := Nat.lt_floor_add_one (c * log2 (1 / ε)); linarith
        rw [le_div_iff₀ hlogp]
        have hcalc : (c - (log2 (1 / ε))⁻¹) * log2 (1 / ε) = c * log2 (1 / ε) - 1 := by
          field_simp [hlogp.ne']
        linarith
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε ⟨hε0, hε1⟩
        have hlogp : 0 < log2 (1 / ε) := by
          unfold log2; exact div_pos (Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hε0).mpr (by linarith))) hl2
        rw [div_le_iff₀ hlogp]
        exact Nat.floor_le (mul_nonneg hc.le hlogp.le)
    have hcomb : Tendsto (fun ε : ℝ => (binaryEntropy ε / (ε * log2 (1 / ε))) * gT +
        ((m ε : ℝ) / log2 (1 / ε)) * sT) (𝓝[>] (0 : ℝ)) (𝓝 (gT + c * sT)) := by
      simpa using (hterm1.mul_const gT).add (hterm2.mul_const sT)
    refine hcomb.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε ⟨hε0, hε1⟩
    have hlogp : 0 < log2 (1 / ε) := by
      unfold log2; exact div_pos (Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hε0).mpr (by linarith))) hl2
    simp only [m]
    field_simp [hε0.ne', hlogp.ne']

end InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter
