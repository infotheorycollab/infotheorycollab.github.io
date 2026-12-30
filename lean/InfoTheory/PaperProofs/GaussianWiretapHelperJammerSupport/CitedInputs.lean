import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.Params
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.GaussianMGF

/-!
# Operational Model and Cited Literature Inputs

Per §1.6 of the manuscript standards, this file defines the operational secrecy
capacity interface for the canonical Gaussian wiretap channel with an independent
helping jammer:
`Y_i = X_i + (1 + d) J_i + N_i`, `E_i = X_i + J_i + τ N'_i`,
with power budgets `(P, Q)` (`P, Q > 0`), `τ ≥ 0`, `d ∈ ℝ`.

Genuinely external published theorems cited in `references.bib` are packaged as
explicit hypothesis structures (zero custom `axiom` declarations), together with
proved non-vacuity witnesses:

1. `SatoFanoInput`:
   - Sato's noise-coupling + Fano + Gaussian max-entropy multi-letter converse
     (Sato 1978, *IEEE T-IT* 24(3); Tang–Liu–Spasojević–Poor 2011, *IEEE T-IT* 57(5));
   - Helper-genie main-channel bound `C_s ≤ C(P)` (Wyner 1975; Cover & Thomas);
   - Parallel Gaussian wiretap converse after orthogonal diagonalization of `K_J`
     (Leung-Yan-Cheong & Hellman 1978, *IEEE T-IT* 24(4); Csiszár & Körner 1978).
2. `StrongSecrecyResolvabilityInput`:
   - Memoryless-helper strong-secrecy random coding via exponential moments
     (Han & Verdú 1993; Hayashi 2011; Bloch & Laneman 2013);
   - General finite-support discrete lattice channel bound (chain rule, Fano's
     inequality for integer rounding, Gaussian differential entropy KL identity
     `I(U; tU + N) = (t²/2) Var(U) - D`, Gibbs `D ≥ 0`, and `D ≤ χ²`;
     Cover & Thomas Ch. 2, 8);
   - Bursty jointly Gaussian helper achievability;
   - Gaussian MAC strong-secrecy channel resolvability
     (Steinberg 1998; Pierrot & Bloch 2011; Tang–Liu–Spasojević–Poor 2011).

All paper-own algebra, inequalities, truncated-Poisson splitting, Gaussian MGF,
Lagrange dual, and asymptotic expansions are proved from first principles outside
this file.
-/

noncomputable section

open Real MeasureTheory Filter Topology BigOperators

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer

/-! ### General Finite-Support Discrete Distribution & Gaussian Mixture Definitions -/

/-- Mean `E[T]` of a discrete distribution `p` supported on `{0, …, m}`. -/
def discMean (m : ℕ) (p : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (k : ℝ) * p k

/-- Variance `Var(T) = E[(T - E[T])²]` of a discrete distribution `p` on `{0, …, m}`. -/
def discVar (m : ℕ) (p : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), ((k : ℝ) - discMean m p) ^ 2 * p k

/-- Marginal PMF `Pr(A + B = s)` for independent `A, B` on `{0, …, m}`. -/
def sumPMF (m : ℕ) (pA pB : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ b ∈ Finset.range (m + 1), if b ≤ s ∧ s - b ≤ m then pA (s - b) * pB b else 0

/-- Conditional PMF `Pr(B = b | A + B = s)` for independent `A, B` on `{0, …, m}`. -/
def condPMF (m : ℕ) (pA pB : ℕ → ℝ) (s b : ℕ) : ℝ :=
  if b ≤ s ∧ s - b ≤ m then pA (s - b) * pB b / sumPMF m pA pB s else 0

/-- Conditional mean `E[B | A + B = s]`. -/
def condMean (m : ℕ) (pA pB : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ b ∈ Finset.range (m + 1), (b : ℝ) * condPMF m pA pB s b

/-- Conditional variance `Var(B | A + B = s)`. -/
def condVar (m : ℕ) (pA pB : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ b ∈ Finset.range (m + 1), ((b : ℝ) - condMean m pA pB s) ^ 2 * condPMF m pA pB s b

/-- Pearson `χ²` divergence `χ²(P_{t U + N} || N(0, 1))` for a finite discrete
input `(w, u)` on `S` passed through `W = t U + N` (`N ~ N(0, 1)`). -/
def gaussMixtureChiSq (S : Finset ℕ) (w u : ℕ → ℝ) (t : ℝ) : ℝ :=
  (∑ b ∈ S, ∑ b' ∈ S, w b * w b' *
    ∫ y : ℝ, gaussPdf 1 (y - t * u b) * gaussPdf 1 (y - t * u b') / gaussPdf 1 y) - 1

/-- A sequence of `(P, Q)` power-constrained codes at rate `R` for the canonical
wiretap channel `(P, Q, τ, d)` with a discrete sum `U^n = X^n + J^n`, recording
the blocklength-`n` decoding error `Pe n`, eavesdropper leakage `I_ME n = I(M; E^n)`,
noiseless-sum leakage `I_MU n = I(M; U^n)`, conditional leakage
`I_MU_given_E n = I(M; U^n | E^n)`, and discrete conditional entropies
`H_U_given_E n = H(U^n | E^n)`, `H_U_given_ME n = H(U^n | M, E^n)`. -/
structure DiscreteSumCodeSeq (P Q τ d R : ℝ) where
  Pe : ℕ → ℝ
  I_ME : ℕ → ℝ
  I_MU : ℕ → ℝ
  I_MU_given_E : ℕ → ℝ
  H_U_given_E : ℕ → ℝ
  H_U_given_ME : ℕ → ℝ
  /-- Nonnegativity of mutual information `I(M; U^n) ≥ 0`. -/
  I_MU_nonneg : ∀ n, 0 ≤ I_MU n
  /-- Nonnegativity of discrete conditional entropy `H(U^n | M, E^n) ≥ 0`. -/
  H_U_given_ME_nonneg : ∀ n, 0 ≤ H_U_given_ME n
  /-- Chain rule + data processing:
  `I(M; U^n) ≤ I(M; U^n, E^n) = I(M; E^n) + I(M; U^n | E^n)`. -/
  chain_rule : ∀ n, I_MU n ≤ I_ME n + I_MU_given_E n
  /-- Conditional mutual information identity for discrete `U^n`:
  `I(M; U^n | E^n) = H(U^n | E^n) - H(U^n | M, E^n)`. -/
  cmi_def : ∀ n, I_MU_given_E n = H_U_given_E n - H_U_given_ME n
  /-- Vanishing decoding error `Pe(n) → 0`. -/
  decoding_error_tendsto : Tendsto Pe atTop (nhds 0)
  /-- Weak secrecy against `E^n`: `(1/n) I(M; E^n) → 0`. -/
  weak_secrecy_E : Tendsto (fun n : ℕ => I_ME n / (n : ℝ)) atTop (nhds 0)
  /-- Vanishing discrete-sum equivocation: `(1/n) H(U^n | E^n) → 0`. -/
  sum_equivocation_zero : Tendsto (fun n : ℕ => H_U_given_E n / (n : ℝ)) atTop (nhds 0)

/-! ### Operational Model and Cited Literature Structures -/

/-- Operational secrecy capacities (in nats per channel use) of the canonical
Gaussian wiretap channel with an independent helping jammer:
* `C_s_weak P Q τ d`: weak-secrecy capacity;
* `C_s_strong P Q τ d`: strong-secrecy capacity (`≤ C_s_weak`);
* `C_G_weak P Q τ d`, `C_G_strong P Q τ d`: weak/strong secrecy capacities when
  the helper `J^n` is restricted to a single jointly Gaussian random vector
  (Definition 1 of `main.tex`).
The noiseless-sum capacity `C_0(d)` is `C_s_weak P Q 0 d` (and `C_s_strong P Q 0 d`). -/
structure WiretapHelperModel where
  C_s_weak : ℝ → ℝ → ℝ → ℝ → ℝ
  C_s_strong : ℝ → ℝ → ℝ → ℝ → ℝ
  C_G_weak : ℝ → ℝ → ℝ → ℝ → ℝ
  C_G_strong : ℝ → ℝ → ℝ → ℝ → ℝ
  /-- Abstract predicate stating that `(EX2, EJ2, I_AY, I_AE)` arises from a genuine
  single-letter law (`A` and `J` independent of each other and of the channel noises,
  `X = φ(A)`, `E[X²] = EX2`, `E[J²] = EJ2`,
  `E[X⁴] < ∞`, finite exponential moment `ψ(s) < ∞` with `ψ'(0^+) = I_AE`,
  `I(A; Y) = I_AY`, `I(A; E) = I_AE`) on the canonical channel `(P, Q, τ, d)`. -/
  ValidMemorylessLaw : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop
  /-- Abstract predicate stating that `(Pe, I_ME, I_MU)` arises from an operational
  `(P, Q)` power-constrained code sequence at rate `R` on `(P, Q, τ, d)` with
  `U^n = X^n + J^n`. -/
  ValidCodeSeq : ℝ → ℝ → ℝ → ℝ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → Prop
  strong_le_weak : ∀ P Q τ d, 0 < P → 0 < Q → 0 ≤ τ →
    C_s_strong P Q τ d ≤ C_s_weak P Q τ d
  strong_nonneg : ∀ P Q τ d, 0 < P → 0 < Q → 0 ≤ τ →
    0 ≤ C_s_strong P Q τ d
  CG_strong_le_weak : ∀ P Q τ d, 0 < P → 0 < Q → 0 < τ →
    C_G_strong P Q τ d ≤ C_G_weak P Q τ d
  CG_strong_nonneg : ∀ P Q τ d, 0 < P → 0 < Q → 0 < τ →
    0 ≤ C_G_strong P Q τ d
  /-- Definitional converse for the noiseless-sum weak-secrecy capacity `C_0(d)`:
  any valid `(P, Q)` power-constrained code sequence at rate `R` with vanishing
  decoding error (`Pe n → 0`) and weak secrecy against `U^n = X^n + J^n`
  (`(1/n) I(M; U^n) → 0`) satisfies `R ≤ C_s_weak P Q 0 d`. -/
  weak_secrecy_noiseless_rate_le :
    ∀ {P Q τ d R : ℝ} {Pe I_ME I_MU : ℕ → ℝ},
      0 < P → 0 < Q → 0 ≤ τ →
      ValidCodeSeq P Q τ d R Pe I_ME I_MU →
      Tendsto Pe atTop (nhds 0) →
      Tendsto (fun n : ℕ => I_MU n / (n : ℝ)) atTop (nhds 0) →
      R ≤ C_s_weak P Q 0 d

/-- Classical converse inputs from published literature:
1. Sato (1978) noise-coupling + Fano + Gaussian max-entropy multi-letter bound;
2. Helper-genie main-channel bound `C_s ≤ C(P)`;
3. Parallel Gaussian wiretap converse after orthogonal diagonalization of `K_J`
   (Leung-Yan-Cheong & Hellman 1978; Csiszár & Körner 1978). -/
structure SatoFanoInput (M : WiretapHelperModel) where
  /-- For any `P, Q > 0`, `τ ≥ 0`, `d ∈ ℝ`, `ρ ∈ (-1, 1)` (with `ρ = 0` when `τ = 0`),
  `k ∈ ℝ`, and `ε > 0`, any weak-secrecy capacity is bounded by a finite-blocklength
  coordinate average of Gaussian max-entropy terms with average powers `≤ P, Q`. -/
  sato_multiletter :
    ∀ {P Q τ d ρ k ε : ℝ}, 0 < P → 0 < Q → 0 ≤ τ →
      -1 < ρ → ρ < 1 → (τ = 0 → ρ = 0) → 0 < ε →
      ∃ (n : ℕ) (p q : Fin n → ℝ), 0 < n ∧
        (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧
        (∑ i, p i) / (n : ℝ) ≤ P ∧ (∑ i, q i) / (n : ℝ) ≤ Q ∧
        M.C_s_weak P Q τ d ≤
          (1 / (n : ℝ)) * ∑ i : Fin n,
            (1 / 2) * Real.log
              (((1 - k) ^ 2 * p i + (1 + d - k) ^ 2 * q i +
                1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2) / (1 - ρ ^ 2)) + ε
  /-- Helper-genie main-channel converse: `I(M; Y^n) ≤ I(X^n; X^n + N^n) ≤ n C(P)`. -/
  main_channel_bound :
    ∀ {P Q τ d : ℝ}, 0 < P → 0 < Q → 0 ≤ τ →
      M.C_s_weak P Q τ d ≤ C P
  /-- Parallel-channel converse for a single jointly Gaussian helper vector `J^n`
  after mean centering and orthogonal diagonalization `K_J = U diag(q_1, ..., q_n) U^T`:
  for every `ε > 0`, there exist `n ≥ 1` and coordinate powers `p_i, q_i ≥ 0`
  averaging to `≤ P, Q` such that
  `C_G_weak ≤ (1/n) ∑_i [C(p_i / (1 + (1+d)^2 q_i)) - C(p_i / (τ^2 + q_i))]_+ + ε`. -/
  gaussian_helper_parallel :
    ∀ {P Q τ d ε : ℝ}, 0 < P → 0 < Q → 0 < τ → τ < 1 → 0 < ε →
      ∃ (n : ℕ) (p q : Fin n → ℝ), 0 < n ∧
        (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧
        (∑ i, p i) / (n : ℝ) ≤ P ∧ (∑ i, q i) / (n : ℝ) ≤ Q ∧
        M.C_G_weak P Q τ d ≤
          (1 / (n : ℝ)) * ∑ i : Fin n,
            max (C (p i / (1 + (1 + d) ^ 2 * q i)) - C (p i / (τ ^ 2 + q i))) 0 + ε

/-- Classical strong-secrecy channel-resolvability and textbook Gaussian-channel
achievability inputs (Cover & Thomas; Han & Verdú 1993; Steinberg 1998;
Hayashi 2011; Bloch & Laneman 2013; Pierrot & Bloch 2011). -/
structure StrongSecrecyResolvabilityInput (M : WiretapHelperModel) where
  /-- Memoryless-helper strong-secrecy achievability (Lemma 2(1)):
  for any valid single-letter law `(EX2, EJ2, I_AY, I_AE)` with strict power slack
  `EX2 < P`, `EJ2 < Q`, every rate `R < max (I_AY - I_AE) 0` is achievable with
  strong secrecy. -/
  memoryless_strong_secrecy :
    ∀ {P Q τ d EX2 EJ2 I_AY I_AE : ℝ}, 0 < P → 0 < Q → 0 ≤ τ →
      M.ValidMemorylessLaw P Q τ d EX2 EJ2 I_AY I_AE →
      EX2 < P → EJ2 < Q →
      (∀ R, R < max (I_AY - I_AE) 0 → R ≤ M.C_s_strong P Q τ d)
  /-- Textbook finite-support additive-Gaussian channel bound (chain rule + Fano's
  inequality for integer rounding of `K = A + B` + exact Gaussian KL identity
  `I(U; tU + N) = (t²/2) Var(U) - D(P_{tU+N} || N(0,1))` + Gibbs `D ≥ 0` + `D ≤ χ²`):
  for ANY independent finite-support PMFs `pA, pB` on `{0, …, m}` (`m ≥ 1`) with
  `X = L (A - E A)`, `J = r L (B - E B)` (`L, r > 0`), `r = 1` if `τ = 0`,
  and `|t_Y| m ≤ 1/4`, there
  exist `I_AY, I_AE` realizing a valid memoryless law `(L² Var(A), (rL)² Var(B), I_AY, I_AE)`
  such that for every `pe ∈ [2 ∫_{x ≥ L/4} φ(x) dx, 1/2]`,
  `((t_Y² - t_E²) / 2) E[U²] - E_K[χ²(P_{t_Y U + N | K} || N(0, 1))] - (h₂(pe) + pe ln(2m)) ≤ I_AY - I_AE`,
  where `U = L (B - E[B | K])`. -/
  finite_lattice_coarse_sum_bound :
    ∀ {P Q τ d L r : ℝ} {m : ℕ} {pA pB : ℕ → ℝ},
      0 < P → 0 < Q → 0 ≤ τ → 1 ≤ m → 0 < L → 0 < r → (τ = 0 → r = 1) →
      (∀ k ∈ Finset.range (m + 1), 0 ≤ pA k) →
      (∑ k ∈ Finset.range (m + 1), pA k = 1) →
      (∀ k ∈ Finset.range (m + 1), 0 ≤ pB k) →
      (∑ k ∈ Finset.range (m + 1), pB k = 1) →
      let t_Y := (1 + d) * r - 1
      let t_E := if τ = 0 then 0 else (r - 1) / τ
      |t_Y| * (m : ℝ) ≤ 1 / 4 →
      ∃ I_AY I_AE : ℝ,
        M.ValidMemorylessLaw P Q τ d (L ^ 2 * discVar m pA) ((r * L) ^ 2 * discVar m pB)
          I_AY I_AE ∧
        ∀ pe : ℝ, 2 * (∫ x in Set.Ici (L / 4), gaussPdf 1 x) ≤ pe → pe ≤ 1 / 2 →
          ((t_Y ^ 2 - t_E ^ 2) / 2) *
            (L ^ 2 * ∑ s ∈ Finset.range (2 * m + 1), sumPMF m pA pB s * condVar m pA pB s) -
          (∑ s ∈ Finset.range (2 * m + 1), sumPMF m pA pB s *
            gaussMixtureChiSq (Finset.range (m + 1)) (condPMF m pA pB s)
              (fun b => L * ((b : ℝ) - condMean m pA pB s)) t_Y) -
          (binaryEntropy pe + pe * Real.log (2 * (m : ℝ))) ≤ I_AY - I_AE
  /-- Bursty jointly Gaussian helper achievability on an active fraction `α ∈ (0, 1)`
  with active powers `p, q > 0` satisfying `α p ≤ P`, `α q ≤ Q`:
  every rate `≤ α * [C(p / (1 + (1+d)^2 q)) - C(p / (τ^2 + q))]_+` is achievable
  with strong secrecy by a single jointly Gaussian helper vector `J^n`. -/
  bursty_gaussian_achievable :
    ∀ {P Q τ d α p q : ℝ}, 0 < P → 0 < Q → 0 < τ → τ < 1 →
      0 < α → α < 1 → 0 < p → 0 < q → α * p ≤ P → α * q ≤ Q →
      α * max (C (p / (1 + (1 + d) ^ 2 * q)) - C (p / (τ ^ 2 + q))) 0 ≤
        M.C_G_strong P Q τ d
  /-- Gaussian MAC strong-secrecy resolvability (Lemma 2(2), eqs. (6)–(7)):
  if `τ > 0`, `0 < p < P`, `0 < q < Q`, and positive `(R, R', R_H)` satisfy the
  six strict MAC resolvability and decoding inequalities, then `R ≤ C_s_strong`. -/
  gaussian_mac_resolvability :
    ∀ {P Q τ d p q R R' R_H : ℝ}, 0 < P → 0 < Q → 0 < τ →
      0 < p → p < P → 0 < q → q < Q →
      0 < R → 0 < R' → 0 < R_H →
      C (p / (τ ^ 2 + q)) < R' →
      C (q / (τ ^ 2 + p)) < R_H →
      C ((p + q) / τ ^ 2) < R' + R_H →
      R + R' < C p →
      R_H < C ((1 + d) ^ 2 * q) →
      R + R' + R_H < C (p + (1 + d) ^ 2 * q) →
      R ≤ M.C_s_strong P Q τ d

/-! ### Elementary Properties of General Finite-Support Discrete Laws -/

lemma sumPMF_nonneg {m : ℕ} {pA pB : ℕ → ℝ}
    (hpA : ∀ k ∈ Finset.range (m + 1), 0 ≤ pA k)
    (hpB : ∀ k ∈ Finset.range (m + 1), 0 ≤ pB k) (s : ℕ) :
    0 ≤ sumPMF m pA pB s := by
  unfold sumPMF
  apply Finset.sum_nonneg; intro b hb
  split_ifs with h
  · exact mul_nonneg (hpA (s - b) (Finset.mem_range.mpr (by omega))) (hpB b hb)
  · exact le_rfl

lemma condPMF_nonneg_of_mem {m : ℕ} {pA pB : ℕ → ℝ}
    (hpA : ∀ k ∈ Finset.range (m + 1), 0 ≤ pA k)
    (hpB : ∀ k ∈ Finset.range (m + 1), 0 ≤ pB k) {s b : ℕ}
    (hb : b ∈ Finset.range (m + 1)) :
    0 ≤ condPMF m pA pB s b := by
  unfold condPMF
  split_ifs with h
  · exact div_nonneg
      (mul_nonneg (hpA (s - b) (Finset.mem_range.mpr (by omega))) (hpB b hb))
      (sumPMF_nonneg hpA hpB s)
  · exact le_rfl

lemma condPMF_sum_one {m : ℕ} {pA pB : ℕ → ℝ} {s : ℕ} (hs : sumPMF m pA pB s ≠ 0) :
    ∑ b ∈ Finset.range (m + 1), condPMF m pA pB s b = 1 := by
  unfold condPMF
  have hrew : ∀ b ∈ Finset.range (m + 1),
      (if b ≤ s ∧ s - b ≤ m then pA (s - b) * pB b / sumPMF m pA pB s else 0) =
      (if b ≤ s ∧ s - b ≤ m then pA (s - b) * pB b else 0) / sumPMF m pA pB s := by
    intro b _; split_ifs <;> simp
  rw [Finset.sum_congr rfl hrew, ← Finset.sum_div]
  exact div_self hs

lemma sumPMF_mul_condPMF {m : ℕ} {pA pB : ℕ → ℝ}
    (hpA : ∀ k ∈ Finset.range (m + 1), 0 ≤ pA k)
    (hpB : ∀ k ∈ Finset.range (m + 1), 0 ≤ pB k)
    (s : ℕ) {b : ℕ} (hb : b ∈ Finset.range (m + 1)) :
    sumPMF m pA pB s * condPMF m pA pB s b =
      if b ≤ s ∧ s - b ≤ m then pA (s - b) * pB b else 0 := by
  unfold condPMF
  by_cases hs : sumPMF m pA pB s = 0
  · rw [hs, zero_mul]
    split_ifs with h
    · have hterm := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.range (m + 1))
        (f := fun b' => if b' ≤ s ∧ s - b' ≤ m then pA (s - b') * pB b' else 0)
        (fun b' hb' => by
          split_ifs with h'
          · exact mul_nonneg (hpA (s - b') (Finset.mem_range.mpr (by omega))) (hpB b' hb')
          · exact le_rfl)
      have h0 := (hterm.mp hs) b hb
      simpa [h] using h0.symm
    · rfl
  · split_ifs with h
    · exact mul_div_cancel₀ _ hs
    · ring

lemma condVar_nonneg {m : ℕ} {pA pB : ℕ → ℝ}
    (hpA : ∀ k ∈ Finset.range (m + 1), 0 ≤ pA k)
    (hpB : ∀ k ∈ Finset.range (m + 1), 0 ≤ pB k) (s : ℕ) :
    0 ≤ condVar m pA pB s := by
  unfold condVar
  exact Finset.sum_nonneg fun b hb => mul_nonneg (sq_nonneg _) (condPMF_nonneg_of_mem hpA hpB hb)

/-- Law of total variance inequality for `K = A + B`:
`E[Var(B | A + B)] = E[Var(A | A + B)] ≤ Var(A)`. -/
lemma expected_condVar_le_discVar {m : ℕ} {pA pB : ℕ → ℝ}
    (hpA : ∀ k ∈ Finset.range (m + 1), 0 ≤ pA k)
    (hpB : ∀ k ∈ Finset.range (m + 1), 0 ≤ pB k)
    (hsumB : ∑ k ∈ Finset.range (m + 1), pB k = 1) :
    ∑ s ∈ Finset.range (2 * m + 1), sumPMF m pA pB s * condVar m pA pB s ≤ discVar m pA := by
  set μA := discMean m pA
  -- Step 1: For every s, sumPMF s * condVar s ≤ sumPMF s * ∑ b, (b - (s - μA))² * condPMF s b
  have hstep1 : ∀ s ∈ Finset.range (2 * m + 1),
      sumPMF m pA pB s * condVar m pA pB s ≤
        ∑ b ∈ Finset.range (m + 1),
          if b ≤ s ∧ s - b ≤ m then (((s - b : ℕ) : ℝ) - μA) ^ 2 * (pA (s - b) * pB b) else 0 := by
    intro s _
    by_cases hs : sumPMF m pA pB s = 0
    · rw [hs, zero_mul]
      apply Finset.sum_nonneg; intro b hb
      split_ifs with h
      · exact mul_nonneg (sq_nonneg _)
          (mul_nonneg (hpA (s - b) (Finset.mem_range.mpr (by omega))) (hpB b hb))
      · exact le_rfl
    · have hw1 := condPMF_sum_one (m := m) (pA := pA) (pB := pB) hs
      set c := (s : ℝ) - μA
      -- Variance minimizes MSE: ∑ (b - μ_s)² w_b ≤ ∑ (b - c)² w_b
      have hmse : condVar m pA pB s ≤
          ∑ b ∈ Finset.range (m + 1), ((b : ℝ) - c) ^ 2 * condPMF m pA pB s b := by
        unfold condVar
        have hdiff : ∑ b ∈ Finset.range (m + 1), ((b : ℝ) - c) ^ 2 * condPMF m pA pB s b -
            ∑ b ∈ Finset.range (m + 1), ((b : ℝ) - condMean m pA pB s) ^ 2 * condPMF m pA pB s b =
            (condMean m pA pB s - c) ^ 2 := by
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ b ∈ Finset.range (m + 1),
              ((b : ℝ) - c) ^ 2 * condPMF m pA pB s b -
              ((b : ℝ) - condMean m pA pB s) ^ 2 * condPMF m pA pB s b =
              2 * (condMean m pA pB s - c) * ((b : ℝ) * condPMF m pA pB s b) +
              (c ^ 2 - (condMean m pA pB s) ^ 2) * condPMF m pA pB s b := by
            intro b _; ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, hw1]
          change 2 * (condMean m pA pB s - c) * condMean m pA pB s +
            (c ^ 2 - (condMean m pA pB s) ^ 2) * 1 = (condMean m pA pB s - c) ^ 2
          ring
        nlinarith [sq_nonneg (condMean m pA pB s - c)]
      have hmul := mul_le_mul_of_nonneg_left hmse (sumPMF_nonneg hpA hpB s)
      rw [Finset.mul_sum] at hmul
      refine hmul.trans_eq ?_
      apply Finset.sum_congr rfl; intro b hb
      rw [show sumPMF m pA pB s * (((b : ℝ) - c) ^ 2 * condPMF m pA pB s b) =
        ((b : ℝ) - c) ^ 2 * (sumPMF m pA pB s * condPMF m pA pB s b) by ring,
        sumPMF_mul_condPMF hpA hpB s hb]
      split_ifs with h
      · have hcast : ((b : ℝ) - c) ^ 2 = (((s - b : ℕ) : ℝ) - μA) ^ 2 := by
          dsimp [c]; rw [Nat.cast_sub h.1]; ring
        rw [hcast]
      · ring
  have hsum1 := Finset.sum_le_sum hstep1
  rw [Finset.sum_comm] at hsum1
  -- Step 2: Evaluate inner sum over s ∈ range (2*m + 1) for each b ∈ range (m + 1)
  have hinner : ∀ b ∈ Finset.range (m + 1),
      (∑ s ∈ Finset.range (2 * m + 1),
        if b ≤ s ∧ s - b ≤ m then (((s - b : ℕ) : ℝ) - μA) ^ 2 * (pA (s - b) * pB b) else 0) =
      pB b * discVar m pA := by
    intro b hb
    have hbm : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [← Finset.sum_filter]
    have hbij : ∑ s ∈ (Finset.range (2 * m + 1)).filter (fun s => b ≤ s ∧ s - b ≤ m),
        (((s - b : ℕ) : ℝ) - μA) ^ 2 * (pA (s - b) * pB b) =
        ∑ a ∈ Finset.range (m + 1), (((a : ℝ) - μA) ^ 2 * (pA a * pB b)) := by
      apply Finset.sum_bij (fun s _ => s - b)
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢; omega
      · intro s1 hs1 s2 hs2 heq
        simp only [Finset.mem_filter] at hs1 hs2; omega
      · intro a ha
        have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        refine ⟨a + b, ?_, Nat.add_sub_cancel a b⟩
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro s _; rfl
    rw [hbij]
    unfold discVar
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; ring
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, hsumB, one_mul] at hsum1
  exact hsum1

/-- Nonnegativity of `gaussMixtureChiSq` for any PMF `w` on `S`:
`χ²(P_{t U + N} || N(0, 1)) ≥ 0`. -/
lemma gaussMixtureChiSq_nonneg (S : Finset ℕ) (w u : ℕ → ℝ) (t : ℝ)
    (hw : ∀ b ∈ S, 0 ≤ w b) (hw1 : ∑ b ∈ S, w b = 1) :
    0 ≤ gaussMixtureChiSq S w u t := by
  unfold gaussMixtureChiSq
  have hsq_pos : 0 < Real.sqrt (2 * Real.pi * 1) := Real.sqrt_pos.mpr (by positivity)
  have hint_pair : ∀ b b' : ℕ,
      Integrable (fun y : ℝ =>
        gaussPdf 1 (y - t * u b) * gaussPdf 1 (y - t * u b') / gaussPdf 1 y) volume := by
    intro b b'
    have hpoint : ∀ y : ℝ,
        gaussPdf 1 (y - t * u b) * gaussPdf 1 (y - t * u b') / gaussPdf 1 y =
        (Real.exp (t ^ 2 * u b * u b') * (Real.sqrt (2 * Real.pi * 1))⁻¹) *
          Real.exp (-(1 / 2 : ℝ) * (y - t * (u b + u b')) ^ 2) := by
      intro y; unfold gaussPdf
      have h1 : (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(y - t * u b) ^ 2 / (2 * 1)) *
          ((Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(y - t * u b') ^ 2 / (2 * 1))) /
          ((Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-y ^ 2 / (2 * 1))) =
          (Real.sqrt (2 * Real.pi * 1))⁻¹ *
            (Real.exp (-(y - t * u b) ^ 2 / (2 * 1)) * Real.exp (-(y - t * u b') ^ 2 / (2 * 1)) /
              Real.exp (-y ^ 2 / (2 * 1))) := by
        field_simp [hsq_pos.ne', (Real.exp_pos _).ne']
      rw [h1, ← Real.exp_add, ← Real.exp_sub]
      have hexp : -(y - t * u b) ^ 2 / (2 * 1) + -(y - t * u b') ^ 2 / (2 * 1) - -y ^ 2 / (2 * 1) =
          t ^ 2 * u b * u b' + -(1 / 2 : ℝ) * (y - t * (u b + u b')) ^ 2 := by ring
      rw [hexp, Real.exp_add]; ring
    simp_rw [hpoint]
    exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right _).const_mul _
  have hint_g : Integrable (fun y : ℝ => gaussPdf 1 y) volume := by
    have hrew : (fun y : ℝ => gaussPdf 1 y) =
        fun y : ℝ => (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
      ext y; unfold gaussPdf; congr 2; ring
    rw [hrew]
    exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have hnorm_g : ∫ y : ℝ, gaussPdf 1 y = 1 := by
    unfold gaussPdf
    rw [integral_const_mul]
    have hrew : (fun y : ℝ => Real.exp (-y ^ 2 / (2 * 1))) =
        fun y : ℝ => Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by ext y; congr 1; ring
    rw [hrew, integral_gaussian (1 / 2 : ℝ)]
    have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi * 1 := by ring
    rw [hpi]
    exact inv_mul_cancel₀ hsq_pos.ne'
  have hint_fsum : ∀ (T : Finset ℕ) (F : ℕ → ℝ → ℝ),
      (∀ i ∈ T, Integrable (F i) volume) →
      Integrable (fun y : ℝ => ∑ i ∈ T, F i y) volume ∧
      ∫ y : ℝ, (∑ i ∈ T, F i y) = ∑ i ∈ T, ∫ y : ℝ, F i y := by
    intro T F hF
    classical
    induction T using Finset.induction_on with
    | empty => simp [integrable_zero]
    | @insert a s ha ih =>
      have hFa : Integrable (F a) volume := hF a (Finset.mem_insert_self a s)
      have hFs := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
      refine ⟨?_, ?_⟩
      · have heq : (fun y : ℝ => ∑ i ∈ insert a s, F i y) = fun y => F a y + ∑ i ∈ s, F i y := by
          ext y; exact Finset.sum_insert ha
        rw [heq]; exact hFa.add hFs.1
      · have heq : (fun y : ℝ => ∑ i ∈ insert a s, F i y) = fun y => F a y + ∑ i ∈ s, F i y := by
          ext y; exact Finset.sum_insert ha
        rw [heq, integral_add hFa hFs.1, hFs.2, Finset.sum_insert ha]
  -- Rewrite double sum of integrals as integral of (∑ w b φ(y - t u b))² / φ(y)
  have hsum_int :
      (∑ b ∈ S, ∑ b' ∈ S, w b * w b' *
        ∫ y : ℝ, gaussPdf 1 (y - t * u b) * gaussPdf 1 (y - t * u b') / gaussPdf 1 y) =
      ∫ y : ℝ, (∑ b ∈ S, w b * gaussPdf 1 (y - t * u b)) ^ 2 / gaussPdf 1 y := by
    have hpull : ∀ b ∈ S,
        (∑ b' ∈ S, w b * w b' *
          ∫ y : ℝ, gaussPdf 1 (y - t * u b) * gaussPdf 1 (y - t * u b') / gaussPdf 1 y) =
        ∫ y : ℝ, ∑ b' ∈ S, w b * w b' *
          (gaussPdf 1 (y - t * u b) * gaussPdf 1 (y - t * u b') / gaussPdf 1 y) := by
      intro b _
      simp_rw [← integral_const_mul]
      exact (hint_fsum S _ fun b' _ => (hint_pair b b').const_mul _).2.symm
    rw [Finset.sum_congr rfl hpull,
      ← (hint_fsum S _ fun b _ => (hint_fsum S _ fun b' _ => (hint_pair b b').const_mul _).1).2]
    congr 1; ext y
    rw [sq, Finset.sum_mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro b' _; ring
  rw [hsum_int]
  -- Pointwise: 2 f(y) - g(y) ≤ f(y)² / g(y) since (f(y) - g(y))² / g(y) ≥ 0
  have hint_f_pair := hint_fsum S (fun b y => w b * gaussPdf 1 (y - t * u b))
    fun b _ => (hint_g.comp_sub_right _).const_mul _
  have hint_f : Integrable (fun y : ℝ => ∑ b ∈ S, w b * gaussPdf 1 (y - t * u b)) volume :=
    hint_f_pair.1
  have hint_lhs : Integrable (fun y : ℝ =>
      2 * (∑ b ∈ S, w b * gaussPdf 1 (y - t * u b)) - gaussPdf 1 y) volume :=
    (hint_f.const_mul 2).sub hint_g
  have hint_rhs : Integrable (fun y : ℝ =>
      (∑ b ∈ S, w b * gaussPdf 1 (y - t * u b)) ^ 2 / gaussPdf 1 y) volume := by
    have heq : (fun y : ℝ => (∑ b ∈ S, w b * gaussPdf 1 (y - t * u b)) ^ 2 / gaussPdf 1 y) =
        fun y : ℝ => ∑ b ∈ S, ∑ b' ∈ S, w b * w b' *
          (gaussPdf 1 (y - t * u b) * gaussPdf 1 (y - t * u b') / gaussPdf 1 y) := by
      ext y; rw [sq, Finset.sum_mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro b' _; ring
    rw [heq]
    exact (hint_fsum S _ fun b _ => (hint_fsum S _ fun b' _ => (hint_pair b b').const_mul _).1).1
  have hle : ∫ y : ℝ, (2 * (∑ b ∈ S, w b * gaussPdf 1 (y - t * u b)) - gaussPdf 1 y) ≤
      ∫ y : ℝ, (∑ b ∈ S, w b * gaussPdf 1 (y - t * u b)) ^ 2 / gaussPdf 1 y := by
    apply integral_mono hint_lhs hint_rhs
    intro y
    have hg : 0 < gaussPdf 1 y := by unfold gaussPdf; positivity
    rw [le_div_iff₀ hg]
    nlinarith [sq_nonneg ((∑ b ∈ S, w b * gaussPdf 1 (y - t * u b)) - gaussPdf 1 y)]
  have hlhs_val : ∫ y : ℝ, (2 * (∑ b ∈ S, w b * gaussPdf 1 (y - t * u b)) - gaussPdf 1 y) = 1 := by
    rw [integral_sub (hint_f.const_mul 2) hint_g, integral_const_mul, hint_f_pair.2, hnorm_g]
    have hterm : ∀ b ∈ S, ∫ y : ℝ, w b * gaussPdf 1 (y - t * u b) = w b := by
      intro b _
      rw [integral_const_mul, integral_sub_right_eq_self (fun y => gaussPdf 1 y) (t * u b),
        hnorm_g, mul_one]
    rw [Finset.sum_congr rfl hterm, hw1]
    ring
  linarith

/-! ### Non-Vacuity Sanity Witnesses -/

/-- Non-vacuity witness for `WiretapHelperModel`: the identically-zero capacity model
satisfies all structural axioms of `WiretapHelperModel`. -/
def zeroWiretapHelperModel : WiretapHelperModel where
  C_s_weak := fun _ _ _ _ => 0
  C_s_strong := fun _ _ _ _ => 0
  C_G_weak := fun _ _ _ _ => 0
  C_G_strong := fun _ _ _ _ => 0
  ValidMemorylessLaw := fun _ _ _ _ _ _ I_AY I_AE => I_AY ≤ I_AE
  ValidCodeSeq := fun _ _ _ _ R _ _ _ => R ≤ 0
  strong_le_weak := fun _ _ _ _ _ _ _ => le_rfl
  strong_nonneg := fun _ _ _ _ _ _ _ => le_rfl
  CG_strong_le_weak := fun _ _ _ _ _ _ _ => le_rfl
  CG_strong_nonneg := fun _ _ _ _ _ _ _ => le_rfl
  weak_secrecy_noiseless_rate_le := fun _ _ _ hvalid _ _ => hvalid

/-- Non-vacuity witness for `SatoFanoInput`: `zeroWiretapHelperModel` satisfies
every field of `SatoFanoInput` (with `n = 1`, `p = 0`, `q = 0`). -/
theorem satoFanoInput_nonvacuous : Nonempty (SatoFanoInput zeroWiretapHelperModel) := by
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · intro P Q τ d ρ k ε hP hQ hτ hρ1 hρ2 _ hε
    refine ⟨1, fun _ => 0, fun _ => 0, Nat.one_pos, fun _ => le_rfl, fun _ => le_rfl,
      by simp [hP.le], by simp [hQ.le], ?_⟩
    simp only [zeroWiretapHelperModel, Fin.sum_univ_one, Nat.cast_one, one_div, inv_one, one_mul,
      mul_zero, zero_add]
    have hnum : 1 - ρ ^ 2 ≤ 1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2 := by
      nlinarith [sq_nonneg (k * τ - ρ)]
    have hden : 0 < 1 - ρ ^ 2 := by nlinarith
    have hge1 : 1 ≤ (1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2) / (1 - ρ ^ 2) :=
      (one_le_div hden).mpr hnum
    have hlog : 0 ≤ Real.log ((1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2) / (1 - ρ ^ 2)) :=
      Real.log_nonneg hge1
    linarith
  · intro P Q τ d hP _ _
    exact C_nonneg hP.le
  · intro P Q τ d ε hP hQ _ _ hε
    refine ⟨1, fun _ => 0, fun _ => 0, Nat.one_pos, fun _ => le_rfl, fun _ => le_rfl,
      by simp [hP.le], by simp [hQ.le], ?_⟩
    simp [zeroWiretapHelperModel, C_zero, hε.le]

/-- Non-vacuity witness for `StrongSecrecyResolvabilityInput`: the upper-envelope
model `C_s_strong = C_s_weak = C_G_strong = C_G_weak = P / 2` satisfies all four
achievability axioms (since `C(P) ≤ P / 2` and `E[U²] ≤ E[X²]`). -/
def halfPowerWiretapHelperModel : WiretapHelperModel where
  C_s_weak := fun P _ _ _ => P / 2
  C_s_strong := fun P _ _ _ => P / 2
  C_G_weak := fun P _ _ _ => P / 2
  C_G_strong := fun P _ _ _ => P / 2
  ValidMemorylessLaw := fun _ _ _ _ EX2 _ I_AY I_AE => I_AY ≤ EX2 / 2 ∧ 0 ≤ I_AE
  ValidCodeSeq := fun P _ _ _ R _ _ _ => R ≤ P / 2
  strong_le_weak := fun _ _ _ _ _ _ _ => le_rfl
  strong_nonneg := fun _ _ _ _ hP _ _ => by linarith
  CG_strong_le_weak := fun _ _ _ _ _ _ _ => le_rfl
  CG_strong_nonneg := fun _ _ _ _ hP _ _ => by linarith
  weak_secrecy_noiseless_rate_le := fun _ _ _ hvalid _ _ => hvalid

theorem strongSecrecyResolvabilityInput_nonvacuous :
    Nonempty (StrongSecrecyResolvabilityInput halfPowerWiretapHelperModel) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩⟩
  · intro P Q τ d EX2 EJ2 I_AY I_AE hP _ _ ⟨hAY, hAE⟩ hX _ R hR
    dsimp [halfPowerWiretapHelperModel]
    have hmax : max (I_AY - I_AE) 0 ≤ P / 2 := max_le (by linarith) (by linarith)
    linarith
  · intro P Q τ d L r m pA pB _ _ _ hm hL _ _ hpA _ hpB hsumB t_Y t_E htYm
    refine ⟨(L ^ 2 * discVar m pA) / 2, 0, ⟨le_rfl, le_rfl⟩, ?_⟩
    intro pe hpe_ge _
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have htY_le1 : |t_Y| ≤ 1 := by nlinarith [abs_nonneg t_Y]
    have htY2_le1 : t_Y ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t_Y]
    have hEU2_nn : 0 ≤ L ^ 2 * ∑ s ∈ Finset.range (2 * m + 1),
        sumPMF m pA pB s * condVar m pA pB s :=
      mul_nonneg (sq_nonneg L)
        (Finset.sum_nonneg fun s _ =>
          mul_nonneg (sumPMF_nonneg hpA hpB s) (condVar_nonneg hpA hpB s))
    have hEU2_le : L ^ 2 * ∑ s ∈ Finset.range (2 * m + 1),
        sumPMF m pA pB s * condVar m pA pB s ≤ L ^ 2 * discVar m pA :=
      mul_le_mul_of_nonneg_left (expected_condVar_le_discVar hpA hpB hsumB) (sq_nonneg L)
    have hChi_nn : 0 ≤ ∑ s ∈ Finset.range (2 * m + 1), sumPMF m pA pB s *
        gaussMixtureChiSq (Finset.range (m + 1)) (condPMF m pA pB s)
          (fun b => L * ((b : ℝ) - condMean m pA pB s)) t_Y := by
      apply Finset.sum_nonneg; intro s _
      by_cases hs : sumPMF m pA pB s = 0
      · rw [hs, zero_mul]
      · exact mul_nonneg (sumPMF_nonneg hpA hpB s)
          (gaussMixtureChiSq_nonneg _ _ _ _
            (fun b hb => condPMF_nonneg_of_mem hpA hpB hb) (condPMF_sum_one hs))
    have hpe_nn : 0 ≤ pe := by
      have hint_nn : 0 ≤ ∫ x in Set.Ici (L / 4), gaussPdf 1 x :=
        setIntegral_nonneg measurableSet_Ici fun x _ => by unfold gaussPdf; positivity
      linarith
    have hHf_nn : 0 ≤ binaryEntropy pe + pe * Real.log (2 * (m : ℝ)) := by
      have h1 := binaryEntropy_nonneg pe
      have h2 : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
      positivity
    nlinarith [sq_nonneg t_E]
  · intro P Q τ d α p q hP _ hτ _ hα0 _ hp0 hq0 hαp _
    dsimp [halfPowerWiretapHelperModel]
    have hB : 1 ≤ 1 + (1 + d) ^ 2 * q := by nlinarith [sq_nonneg (1 + d)]
    have hpB : p / (1 + (1 + d) ^ 2 * q) ≤ p := div_le_self hp0.le hB
    have hpB_nn : 0 ≤ p / (1 + (1 + d) ^ 2 * q) := by positivity
    have h1 : C (p / (1 + (1 + d) ^ 2 * q)) ≤ p / 2 :=
      (C_le_C (by linarith) hpB).trans (C_le_half_mul (by linarith))
    have h2 : 0 ≤ C (p / (τ ^ 2 + q)) := C_nonneg (by positivity)
    have hmax : max (C (p / (1 + (1 + d) ^ 2 * q)) - C (p / (τ ^ 2 + q))) 0 ≤ p / 2 :=
      max_le (by linarith) (by linarith)
    nlinarith
  · intro P Q τ d p q R R' R_H hP _ _ hp0 hpP _ _ _ hR' _ _ _ _ hRR' _ _
    dsimp [halfPowerWiretapHelperModel]
    have h1 : C p ≤ C P := C_le_C (by linarith) hpP.le
    have h2 : C P ≤ P / 2 := C_le_half_mul (by linarith)
    linarith

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer
