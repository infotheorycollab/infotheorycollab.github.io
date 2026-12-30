import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.ConstantsCert
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.OneUseConverse
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.RepetitionBound
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.FiniteBlockOrdering
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.QuantumDpi
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.SpectralTools
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Thresholds
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.CitedInputs
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem1Weak
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Lemma1Mixed
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem1Strict
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem2Full
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.OpLogMono
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem3Full
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem4Full
import Lean

/-!
# Finite-Block Thresholds of the Generalized Amplitude Damping Channel

Top-level Lean 4 formalization assembling the channel thresholds, Lemma 1, Theorems 1–4,
Appendices A–C, and Section VI certified examples of
`paper/thermal-damping-separation/main.tex` directly on `Core/Quantum.lean`'s
`coherentInfoN`, `coherentInfoRegN`, and `quantumCapacity`:

- **Thresholds (`Thresholds`, `QuantumDpi`, `SpectralTools`)**:
  `Qn n g p` (`= Real.log 2 * coherentInfoRegN (gadcCh g p) n`, in nats),
  `Qcap g p` (`= Real.log 2 * quantumCapacity (gadcCh g p)`, in nats),
  data-processing monotonicity in damping `g`, direct proof of antidegradability
  (`Qn = Qcap = 0`) for `g ≥ 1/2` (KSW Prop. 2), compactness/continuity attainment of the
  finite-block threshold `γ_n(p) = min { g : Q_n(g,p) = 0 }`, and `γ*(p) = sup_n γ_n(p)`.
- **Lemma 1 (`lem:mixed`, `Lemma1Mixed`)**:
  uniform near-purity exclusion via Choi lower bound and Cauchy interlacing, yielding a strictly
  mixed `n`-qubit input `ρ` with `I_c(ρ; A_{γ_n(p), p}^{⊗ n}) = 0` at every `n ≥ 1` and
  `p ∈ (0, 1/2]`.
- **Theorem 1 (`thm:finite`, `Theorem1Weak`, `Theorem1Strict`, `CitedInputs`)**:
  - Weak temperature ordering of `Q_n`, `Q`, `γ_n`, `γ*`, plus the log-odds modulus
    `0 ≤ ℓ(γ(p)) - ℓ(γ(q)) ≤ ln(q/p)` and continuity on `(0, 1/2]` for both `γ_n` and `γ*`
    (completely unconditional).
  - Strict temperature ordering `Q_n(g, q) < Q_n(g, p)` (whenever `Q_n(g, q) > 0`) and
    `0 < γ_n(q) < γ_n(p) < 1/2` for every `n ≥ 1` and `0 < p < q ≤ 1/2`, parametrized by the
    explicit cited hypothesis `CitedInputs.HjpwSsaEquality` (Hayden–Jozsa–Petz–Winter, Thm. 6,
    with proved non-vacuity witness `CitedInputs.hasHjpwDecomposition_of_product`).
- **Theorem 2 (`thm:one`, `Theorem2Full`, `OneUseConverse`)**:
  exact binary-law entropy formula `I_c = F(D) - F(d_1) - F(d_2)` for every mixed 1-qubit input,
  diagonal optimality & uniqueness, fixed-`K` bath monotonicity (largest at `p = 1/2`),
  continuity & strict decrease of `K_cut` on `(0, 1/2]` with `K_cut(1/2) = K_0`, and universal
  sharp cutoff `K_0 ∈ (5.6479, 5.6482)` (completely unconditional).
- **Theorem 3 (`thm:rep`, `Theorem3Full`, `OpLogMono`, `RepetitionBound`)**:
  exact operator-level proof of inequality (12)
  `ln 2 · I_c(ρ_n; A_{g,p}^{⊗ n}) ≥ A_E(x)^n / (16 √n) - A_B(x)^n` for every even `n ≥ 2`
  (proving operator monotonicity of `log` and the Audenaert et al. classical testing comparison
  directly, with no external axioms), and positivity `Q(g, p) > 0` whenever
  `(1 - 2 g) √(a (1 - a)) > 2 h`.
- **Theorem 4 (`thm:gap`, `Theorem4Full`, `ConstantsCert`)**:
  uniform separation `γ_1(p) ≤ g_{K_0}(p) < g_5(p) ≤ γ*(p) ≤ 1/2` (strict `γ_1 < g_{K_0}` for
  `p < 1/2`), `Q_1(g, p) = 0 < Q(g, p)` on `[g_{K_0}(p), g_5(p))`, certified width
  `≥ 4 (2/5 - g_0) p (1 - p) > 0.033 p (1 - p)`, and the unconditional limit
  `lim_{p ↓ 0} γ*(p) = 1/2` (no pinch hypothesis).
- **Section VI certified examples (`section6_certified_examples`)**:
  at `(p, g) = (0.1, 0.45)`, `Q_1 = 0` and `Q_1700 > 2^(-287)` (in nats, hence `Q > 0`);
  at `(p, g) = (0.1, 0.46)`, `Q > 0`.
-/

open scoped Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.ThermalDampingSeparation

open InfoTheory InfoTheory.Bridge
open InfoTheory.Known.Certificates.QuantumCapacitySingleLetter
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.ConstantsCert
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.OneUseConverse
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.RepetitionBound
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.FiniteBlockOrdering
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.QuantumDpi
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.SpectralTools
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Thresholds
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.CitedInputs
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem1Weak
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Lemma1Mixed
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem1Strict
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem2Full
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.OpLogMono
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem3Full
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem4Full

/-- **Lemma 1 (`lem:mixed`) — Mixed optimizer at every finite first zero:**
for every `n ≥ 1` and `p ∈ (0, 1/2]`, there exists a strictly mixed `n`-qubit density matrix `ρ`
(largest eigenvalue `< 1`) with `I_c(ρ; A_{γ_n(p), p}^{⊗ n}) = 0`. -/
theorem lemma1_mixed_optimizer {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    ∃ ρ : DensityMatrix (2 ^ n),
      sortedEigvals ρ.posSemidef.isHermitian ⟨0, by positivity⟩ < 1 ∧
      coherentInfoN (gadcCh (gammaN n p) p) n ρ = 0 :=
  lemma1_mixed_at_threshold hn hp0 hp1

/-- **Theorem 1 (`thm:finite`), Part 1 — Weak temperature ordering, log-odds modulus, and continuity:**
unconditional on `(0, 1/2]` for every finite block length `n ≥ 1` and for the regularized
capacity `Q` and threshold `γ* = sup_n γ_n`. -/
theorem theorem1_weak_order_and_modulus :
    (∀ {n : ℕ} {g p q : ℝ}, 0 < n → 0 ≤ g → g ≤ 1 → 0 < p → p < q → q ≤ 1 / 2 →
      Qn n g q ≤ Qn n g p) ∧
    (∀ {g p q : ℝ}, 0 ≤ g → g ≤ 1 → 0 < p → p < q → q ≤ 1 / 2 →
      Qcap g q ≤ Qcap g p) ∧
    (∀ {n : ℕ} {p q : ℝ}, 0 < n → 0 < p → p < q → q ≤ 1 / 2 →
      gammaN n q ≤ gammaN n p) ∧
    (∀ {p q : ℝ}, 0 < p → p < q → q ≤ 1 / 2 →
      gammaStar q ≤ gammaStar p) ∧
    (∀ {n : ℕ}, 0 < n →
      (∀ p q, 0 < p → p < q → q ≤ 1 / 2 →
        0 ≤ ThermalDampingSeparationSupport.FiniteBlockOrdering.logOdds (gammaN n p) -
              ThermalDampingSeparationSupport.FiniteBlockOrdering.logOdds (gammaN n q) ∧
        ThermalDampingSeparationSupport.FiniteBlockOrdering.logOdds (gammaN n p) -
          ThermalDampingSeparationSupport.FiniteBlockOrdering.logOdds (gammaN n q) ≤
          Real.log (q / p)) ∧
      ContinuousOn (gammaN n) (Set.Ioc (0 : ℝ) (1 / 2))) ∧
    ((∀ p q, 0 < p → p < q → q ≤ 1 / 2 →
        0 ≤ ThermalDampingSeparationSupport.FiniteBlockOrdering.logOdds (gammaStar p) -
              ThermalDampingSeparationSupport.FiniteBlockOrdering.logOdds (gammaStar q) ∧
        ThermalDampingSeparationSupport.FiniteBlockOrdering.logOdds (gammaStar p) -
          ThermalDampingSeparationSupport.FiniteBlockOrdering.logOdds (gammaStar q) ≤
          Real.log (q / p)) ∧
      ContinuousOn gammaStar (Set.Ioc (0 : ℝ) (1 / 2))) :=
  ⟨fun hn hg0 hg1 hp0 hpq hq1 => Qn_antitone_p hn hg0 hg1 hp0 hpq hq1,
   fun hg0 hg1 hp0 hpq hq1 => Qcap_antitone_p hg0 hg1 hp0 hpq hq1,
   fun hn hp0 hpq hq1 => gammaN_antitone_p hn hp0 hpq hq1,
   fun hp0 hpq hq1 => gammaStar_antitone_p hp0 hpq hq1,
   fun hn => gammaN_logOdds_modulus_and_continuity hn,
   gammaStar_logOdds_modulus_and_continuity⟩

/-- **Theorem 1 (`thm:finite`), Part 2 — Strict temperature ordering at every finite block length:**
assuming `CitedInputs.HjpwSsaEquality` (Hayden–Jozsa–Petz–Winter, Thm. 6), for every `n ≥ 1` and
`0 < p < q ≤ 1/2`:
1. `Q_n(g, q) < Q_n(g, p)` whenever `0 < g < 1` and `Q_n(g, q) > 0`;
2. `0 < γ_n(q) < γ_n(p) < 1/2`. -/
theorem theorem1_strict_temperature_order (hHjpw : HjpwSsaEquality) {n : ℕ} (hn : 0 < n)
    {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q ≤ 1 / 2) :
    (∀ {g : ℝ}, 0 < g → g < 1 → 0 < Qn n g q → Qn n g q < Qn n g p) ∧
    (0 < gammaN n q ∧ gammaN n q < gammaN n p ∧ gammaN n p < 1 / 2) :=
  ⟨fun hg0 hg1 hpos => Qn_strict_antitone_p hHjpw hn hg0 hg1 hp0 hpq hq1 hpos,
   gammaN_strict_antitone_p hHjpw hn hp0 hpq hq1⟩

/-- **Theorem 2 (`thm:one`) — One-use diagonal optimality, fixed-`K` ordering, and universal cutoff `K_0`:**
completely unconditional. -/
theorem theorem2_one_use_converse :
    (∀ {g p : ℝ}, 0 < g → g < 1 → 0 < p → p ≤ 1 / 2 →
      (∃ x : ℝ, ∃ hx0 : 0 ≤ x, ∃ hx1 : x ≤ 1,
        Real.log 2 * coherentInfoN (gadcCh g p) 1 (diagState x hx0 hx1) = Qn 1 g p) ∧
      (0 < Qn 1 g p → ∀ ρ : DensityMatrix 2,
        Real.log 2 * coherentInfoN (gadcCh g p) 1 ρ = Qn 1 g p → ρ.mat 0 1 = 0)) ∧
    (∀ {K : ℝ}, 0 < K →
      (∀ p q : ℝ, 0 < p → p < q → q ≤ 1 / 2 →
        Qn 1 (gOfK K p) p ≤ Qn 1 (gOfK K q) q ∧
        (0 < Qn 1 (gOfK K p) p → Qn 1 (gOfK K p) p < Qn 1 (gOfK K q) q)) ∧
      (∀ p : ℝ, 0 < p → p ≤ 1 / 2 →
        let u := gOfK K (1 / 2)
        let qu := (1 - Real.sqrt (1 - u)) / 2
        Qn 1 (gOfK K p) p ≤ Qn 1 u (1 / 2) ∧
        Qn 1 u (1 / 2) = max 0 (Real.log 2 - 2 * hb qu))) ∧
    (gammaN 1 (1 / 2) = g0 ∧
      Kcut (1 / 2) = K0 ∧
      ContinuousOn Kcut (Set.Ioc (0 : ℝ) (1 / 2)) ∧
      StrictAntiOn Kcut (Set.Ioc (0 : ℝ) (1 / 2)) ∧
      (∀ p K : ℝ, 0 < p → p ≤ 1 / 2 → 0 < K → K ≤ K0 → Qn 1 (gOfK K p) p = 0) ∧
      (∀ K : ℝ, K0 < K → 0 < Qn 1 (gOfK K (1 / 2)) (1 / 2))) :=
  ⟨fun hg0 hg1 hp0 hp1 => theorem2_diagonal_optimality hg0 hg1 hp0 hp1,
   fun hK => theorem2_fixed_K_ordering hK,
   theorem2_Kcut_and_universal_cutoff⟩

/-- **Theorem 3 (`thm:rep`) — Finite-block repetition bound `(eq:rep)` and capacity positivity:**
for every `0 < g < 1`, `0 < p < 1`, `0 < x < 1`, and positive even `n`:
1. `A_E(g, p, x)^n / (16 √n) - A_B(g, p, x)^n ≤ ln 2 · I_c(ρ_n; A_{g,p}^{⊗ n})`;
2. whenever `g < 1/2` and `2 h < (1 - 2 g) √(a (1 - a))`, `0 < Q(g, p)`. -/
theorem theorem3_repetition_bound {g p : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ {x : ℝ} {n : ℕ}, 0 < x → x < 1 → 0 < n → Even n →
      ∀ (hx0 : 0 ≤ x) (hx1 : x ≤ 1),
      affinityE g p x ^ n / (16 * Real.sqrt n) - affinityB g p x ^ n ≤
        Real.log 2 * coherentInfoN (gadcCh g p) n (repState n x hx0 hx1)) ∧
    (g < 1 / 2 →
      2 * (g ^ 2 * (p * (1 - p))) < (1 - 2 * g) * Real.sqrt (g * (1 - p) * (1 - g * (1 - p))) →
      0 < Qcap g p) :=
  ⟨fun hx0 hx1 hn_pos hn_even _ _ =>
    (theorem3_repetition_code hg0 hg1 hp0 hp1).1 hx0 hx1 hn_pos hn_even,
   (theorem3_repetition_code hg0 hg1 hp0 hp1).2⟩

/-- **Theorem 4 (`thm:gap`), Part 1 — Uniform separation window and certified width:**
for every `0 < p ≤ 1/2`:
1. `γ_1(p) ≤ g_{K_0}(p) < g_5(p) ≤ γ*(p) ≤ 1/2`, with `γ_1(p) < g_{K_0}(p)` for `p < 1/2`;
2. `Q_1(g, p) = 0 < Q(g, p)` for every `g ∈ [g_{K_0}(p), g_5(p))`;
3. `4 (2/5 - g_0) p (1 - p) ≤ g_5(p) - g_{K_0}(p)` and
   `(33/1000) p (1 - p) < g_5(p) - g_{K_0}(p)`. -/
theorem theorem4_uniform_separation {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    gammaN 1 p ≤ gOfK K0 p ∧
    (p < 1 / 2 → gammaN 1 p < gOfK K0 p) ∧
    gOfK K0 p < gOfK 5 p ∧
    gOfK 5 p ≤ gammaStar p ∧
    gammaStar p ≤ 1 / 2 ∧
    (∀ g : ℝ, gOfK K0 p ≤ g → g < gOfK 5 p → Qn 1 g p = 0 ∧ 0 < Qcap g p) ∧
    4 * (2 / 5 - g0) * (p * (1 - p)) ≤ gOfK 5 p - gOfK K0 p ∧
    (33 / 1000 : ℝ) * (p * (1 - p)) < gOfK 5 p - gOfK K0 p :=
  theorem4_uniform_separation_full hp0 hp1

/-- **Theorem 4 (`thm:gap`), Part 2 — Unconditional continuous extension `lim_{p ↓ 0} γ*(p) = 1/2`:**
proved directly for `Thresholds.gammaStar` with no external pinch hypothesis. -/
theorem theorem4_limit_at_zero :
    Tendsto gammaStar (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) :=
  theorem4_limit_at_zero_full

/-- Helper: general lower bound on `Qn n g p` from Theorem 3's repetition bound (in nats),
avoiding eager kernel reduction of `2 ^ n` for large concrete `n` such as `n = 1700`. -/
private lemma rep_lower_bound_Qn {g p x : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hx0 : 0 < x) (hx1 : x < 1)
    {n : ℕ} (hn_pos : 0 < n) (hn_even : Even n) :
    (affinityE g p x ^ n / (16 * Real.sqrt (n : ℝ)) - affinityB g p x ^ n) / (n : ℝ) ≤
      Qn n g p := by
  have hrep := (theorem3_repetition_code hg0 hg1 hp0 hp1).1 hx0 hx1 hn_pos hn_even
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : coherentInfoN (gadcCh g p) n (repState n x hx0.le hx1.le) / (n : ℝ) ≤
      coherentInfoRegN (gadcCh g p) n := le_coherentInfoRegN (gadcCh g p) hn_pos _
  rw [Qn_eq_coherentInfoRegN hg0.le hg1.le hp0.le hp1.le,
    ← gadcCh_eq hg0.le hg1.le hp0.le hp1.le]
  calc (affinityE g p x ^ n / (16 * Real.sqrt (n : ℝ)) - affinityB g p x ^ n) / (n : ℝ)
      ≤ (Real.log 2 * coherentInfoN (gadcCh g p) n (repState n x hx0.le hx1.le)) / (n : ℝ) :=
        div_le_div_of_nonneg_right hrep hn'.le
    _ = Real.log 2 * (coherentInfoN (gadcCh g p) n (repState n x hx0.le hx1.le) / (n : ℝ)) :=
        mul_div_assoc _ _ _
    _ ≤ Real.log 2 * coherentInfoRegN (gadcCh g p) n :=
        mul_le_mul_of_nonneg_left hle hlog2.le

/-- **Section VI certified examples:**
1. At `(p, g) = (1/10, 9/20)`: `Q_1 = 0`, `Q_1700 > 2^(-287)` (in nats), and `Q > 0`.
2. At `(p, g) = (1/10, 46/100)`: `Q > 0`. -/
theorem section6_certified_examples {n : ℕ} (hn : n = 1700) {k : ℤ} (hk : k = -287) :
    (Qn 1 (9 / 20) (1 / 10) = 0 ∧
      (2 : ℝ) ^ k < Qn n (9 / 20) (1 / 10) ∧
      0 < Qcap (9 / 20) (1 / 10)) ∧
    0 < Qcap (46 / 100) (1 / 10) := by
  have h1 := finite_example_1700_cert hn hk
  have h2 := pointwise_example_046_cert
  dsimp only at h1 h2
  have hK_le : Kparam (9 / 20) (1 / 10) ≤ K0 := h1.2.1.le
  have hK_pos : 0 < Kparam (9 / 20) (1 / 10) := by linarith [h1.1]
  have hQ1_zero : Qn 1 (9 / 20) (1 / 10) = 0 := by
    have hg_eq : gOfK (Kparam (9 / 20) (1 / 10)) (1 / 10) = 9 / 20 :=
      gOfK_Kparam (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← hg_eq]
    exact theorem2_Kcut_and_universal_cutoff.2.2.2.2.1 (1 / 10) (Kparam (9 / 20) (1 / 10))
      (by norm_num) (by norm_num) hK_pos hK_le
  have hn_pos : 0 < n := by omega
  have hn_even : Even n := ⟨850, by omega⟩
  have hrep_le := rep_lower_bound_Qn (g := 9 / 20) (p := 1 / 10) (x := 9 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn_pos hn_even
  have hnum : (2 : ℝ) ^ k <
      (affinityE (9 / 20) (1 / 10) (9 / 10) ^ n / (16 * Real.sqrt (n : ℝ)) -
        affinityB (9 / 20) (1 / 10) (9 / 10) ^ n) / (n : ℝ) := by
    simpa [affinityE, affinityB, repS] using h1.2.2.2.2.2.2
  have hQn_gt : (2 : ℝ) ^ k < Qn n (9 / 20) (1 / 10) := lt_of_lt_of_le hnum hrep_le
  have hQcap_45 : 0 < Qcap (9 / 20) (1 / 10) := by
    have hpos_n : 0 < Qn n (9 / 20) (1 / 10) := lt_trans (by positivity) hQn_gt
    exact lt_of_lt_of_le hpos_n (Qn_le_Qcap hn_pos _ _)
  have hQcap_46 : 0 < Qcap (46 / 100) (1 / 10) :=
    (theorem3_repetition_code (g := 46 / 100) (p := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num) h2
  exact ⟨⟨hQ1_zero, hQn_gt, hQcap_45⟩, hQcap_46⟩

end InfoTheory.PaperProofs.ThermalDampingSeparation

/-! ## Standard Axiom Guard -/

section AxiomGuard
open Lean Elab Command

run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    -- Channel model & exact certificates
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel.gadc_applyMat,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel.gadc_bitflip,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel.gadc_convex_mix,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel.gadc_comp_fixed_bath,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel.gadc_ground_postproc,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel.gadcChoi_sub_smul_posSemidef,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.ConstantsCert.K0_bounds_and_width_const,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.ConstantsCert.uniform_width_lower_bound,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.ConstantsCert.finite_example_1700_cert,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.ConstantsCert.pointwise_example_046_cert,
    -- Item 1: Thresholds, DPI, antidegradability at g ≥ 1/2
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.QuantumDpi.gadc_antidegradable_of_ge_half,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Thresholds.Qn_antitone_g,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Thresholds.Qcap_antitone_g,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Thresholds.Qn_eq_zero_of_ge_half,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Thresholds.Qcap_eq_zero_of_ge_half,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Thresholds.exists_maximizer_Qn,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Thresholds.gammaN_mem_and_eq_zero,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Thresholds.gammaStar_eq_sSup_gammaN,
    -- Cited external input non-vacuity witness
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.CitedInputs.hasHjpwDecomposition_of_product,
    -- Item 2: Weak order, log-odds modulus & continuity
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem1Weak.Qn_antitone_p,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem1Weak.Qcap_antitone_p,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem1Weak.gammaN_antitone_p,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem1Weak.gammaStar_antitone_p,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem1Weak.gammaN_logOdds_modulus_and_continuity,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem1Weak.gammaStar_logOdds_modulus_and_continuity,
    -- Item 3: Lemma 1 & Theorem 1 strictness
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Lemma1Mixed.lemma1_mixed_at_threshold,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem1Strict.Qn_strict_antitone_p,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem1Strict.gammaN_strict_antitone_p,
    -- Item 4: Theorem 2 (one-use converse, diagonal optimality, fixed-K, K_cut & K_0)
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem2Full.gadc_one_use_coherentInfo_eq_F,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem2Full.theorem2_diagonal_optimality,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem2Full.theorem2_fixed_K_ordering,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem2Full.theorem2_Kcut_and_universal_cutoff,
    -- Item 5: Theorem 3 (operator log monotonicity, inequality (12), Q > 0)
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.OpLogMono.matLog_mono,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem3Full.theorem3_repetition_code,
    -- Item 6: Theorem 4 (uniform separation & unconditional limit at p = 0)
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem4Full.theorem4_uniform_separation_full,
    ``InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem4Full.theorem4_limit_at_zero_full,
    -- Top-level paper declarations
    ``InfoTheory.PaperProofs.ThermalDampingSeparation.lemma1_mixed_optimizer,
    ``InfoTheory.PaperProofs.ThermalDampingSeparation.theorem1_weak_order_and_modulus,
    ``InfoTheory.PaperProofs.ThermalDampingSeparation.theorem1_strict_temperature_order,
    ``InfoTheory.PaperProofs.ThermalDampingSeparation.theorem2_one_use_converse,
    ``InfoTheory.PaperProofs.ThermalDampingSeparation.theorem3_repetition_bound,
    ``InfoTheory.PaperProofs.ThermalDampingSeparation.theorem4_uniform_separation,
    ``InfoTheory.PaperProofs.ThermalDampingSeparation.theorem4_limit_at_zero,
    ``InfoTheory.PaperProofs.ThermalDampingSeparation.section6_certified_examples
  ]
  for nm in targets do
    let axs ← Lean.collectAxioms nm
    for ax in axs do
      if !allowed.contains ax then
        throwError "Disallowed axiom `{ax}` in `{nm}`"
  logInfo m!"ThermalDampingSeparation: all {targets.length} target theorems verified (standard axioms only)."

end AxiomGuard
