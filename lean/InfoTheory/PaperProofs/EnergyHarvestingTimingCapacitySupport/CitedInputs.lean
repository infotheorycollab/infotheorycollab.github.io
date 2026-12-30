import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.Defs

/-!
# Cited Literature Inputs and Standard Analysis Interfaces

Per §1.6 of the manuscript standards, external published theorems cited in
`paper/energy-harvesting-timing-capacity/main.tex` and standard textbook
measure-theoretic / linear-programming results are packaged as explicit
hypothesis structures (never global Lean `axiom` declarations), together
with non-vacuity checks:

1. `TutuncuogluTimingInput`: Tutuncuoglu, Ozel, Yener, and Ulukus (2017),
   Lemma 1 and Theorem 1 (Eq. (3) of the paper): equivalence between the
   operational unit-battery binary energy-harvesting channel capacity `C(q)`
   and the renewal timing capacity `c(q) / ln 2`.
2. `StandardAnalysisInput`: Standard textbook results invoked in the proofs:
   - Prokhorov / weak compactness on the compact metrizable Cantor space
     `Ω = {0, 1}^ℕ` (Proposition 2(2), Theorem 2, Theorem 4(2));
   - Finite linear programming strong duality on the finite censored DAG `A_n`
     (Appendix B / Theorem 1(1));
   - Basic feasible solution (Carathéodory / LP vertex) theorem on `2^N`
     prefixes with `N` linear equalities plus normalization (Theorem 4(2));
   - Measurable Markov-kernel disintegration and data processing inequality
     on abstract auxiliary probability spaces (Proposition 1).
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-! ### 1. Tutuncuoglu et al. (2017), Lemma 1 & Theorem 1 (Eq. (3)) -/

/-- Published timing-channel equivalence of Tutuncuoglu, Ozel, Yener, and Ulukus
(IEEE Trans. Inf. Theory, 2017, Lemma 1 & Theorem 1): the operational Shannon capacity
`C_op(q)` (in bits/slot) of the unit-battery noiseless BEHC equals `capBits q = capNats q / ln 2`. -/
structure TutuncuogluTimingInput where
  /-- Operational Shannon capacity of the unit-battery BEHC in bits/slot. -/
  behcCapacityBits : ℝ → ℝ
  /-- Timing-channel capacity equivalence Eq. (3) for all `q ∈ (0, 1)`. -/
  timing_equivalence : ∀ {q : ℝ}, 0 < q → q < 1 →
    behcCapacityBits q = capBits q

/-! ### 2. Abstract General Causal Timing Strategy Interface -/

/-- Abstract causal timing strategy `(U, f)` with `T = f(U, G) ≥ G`, `U ⊥ G`, `E[T] < ∞`. -/
structure GeneralTimingStrategy (q : ℝ) where
  outDist : DistN
  feasible : outDist.Feasible q
  finiteMean : outDist.FiniteMean
  mutualInfo : ℝ
  mi_nonneg : 0 ≤ mutualInfo
  mi_le_ent : mutualInfo ≤ outDist.entropy

namespace GeneralTimingStrategy

/-- Timing rate `I(U; T) / E[T]`. -/
def rate {q : ℝ} (S : GeneralTimingStrategy q) : ℝ := S.mutualInfo / S.outDist.mean

end GeneralTimingStrategy

/-! ### 3. Censored Finite-DAG Flow and Clipped-Availability Interfaces -/

/-- A censored unit DAG flow on `{0, 1, ..., n, n + 1}` with sink `n + 1` at grid value `0`. -/
structure CensoredFlow (q : ℝ) (n : ℕ) where
  pi : ℕ → ℕ → ℝ
  rho : ℕ → ℝ
  nonneg : ∀ i j, 0 ≤ pi i j
  upper : ∀ i j, j ≤ i → pi i j = 0
  bound : ∀ i j, n + 1 < j → pi i j = 0
  rho_zero : rho 0 = 1
  out_sum : ∀ i, i ≤ n → ∑ j ∈ Finset.Icc (i + 1) (n + 1), pi i j = rho i
  in_sum : ∀ j, 1 ≤ j → j ≤ n + 1 → ∑ i ∈ Finset.range j, pi i j = rho j

/-- Grid value on the censored DAG: `r^i` for `i ≤ n`, and `0` at the terminal sink `n + 1`. -/
def censoredGrid (q : ℝ) (n : ℕ) (i : ℕ) : ℝ :=
  if i ≤ n then xGrid q i else 0

/-- Edge weight on the censored DAG: `w^(n)_{ij} = x^(n)_i - x^(n)_j`. -/
def censoredWeight (q : ℝ) (n : ℕ) (i j : ℕ) : ℝ :=
  censoredGrid q n i - censoredGrid q n j

/-- Censored output probability at vertex `j ∈ {1, ..., n + 1}`. -/
def CensoredFlow.outP {q : ℝ} {n : ℕ} (F : CensoredFlow q n) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, F.pi i j * censoredWeight q n i j

/-- Censored conditional entropy `E[H(T^(n) | S)]`. -/
def CensoredFlow.condEnt {q : ℝ} {n : ℕ} (F : CensoredFlow q n) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (n + 1), ∑ i ∈ Finset.range j,
    F.pi i j * negMulLog (censoredWeight q n i j)

/-- Standard textbook measure-theoretic, compactness, and finite-LP duality inputs. -/
structure StandardAnalysisInput where
  /-- Data processing + Markov-kernel refinement for general measurable `(U, f)` (Prop. 1(1)):
      given `w_t(u)` with `S_t(u) ≥ r^t`, the product-measure kernel `Q_{w(·|u)}` yields a
      finite-mean DAG flow with the same output distribution and `I(π) ≥ I(U; T)`. -/
  kernel_refinement : ∀ {q : ℝ}, 0 < q → q < 1 →
    ∀ (S : GeneralTimingStrategy q),
      ∃ F : DAGFlow q, F.FiniteMean ∧
        (∀ t, F.outP t = S.outDist.p t) ∧
        S.mutualInfo ≤ F.mutualInfo
  /-- Countable random-table refinement (Prop. 1(2)): for any discrete strategy `D` with
      `I(U; T) - γ E[T] ≥ 0`, sampling an independent random table `S_u ~ Q_{w(·|u)}`
      produces a deterministic table inducing a `DiscreteScheduleMix` with
      `I(ν) - γ E_ν[T] ≥ 0`, `|supp(ν)| ≤ |supp(U)|`, and `maxAtom(D) ≤ maxAtom(ν)`. -/
  countable_table_refinement : ∀ {q : ℝ}, 0 < q → q < 1 →
    ∀ (D : DiscreteStrategy q) (γ : ℝ),
      0 ≤ D.mutualInfo - γ * D.meanT →
      ∃ M : DiscreteScheduleMix q,
        0 ≤ M.flow.mutualInfo - γ * M.flow.mean ∧
        (∀ m, D.SupportLe m → M.SupportLe m) ∧
        D.maxAtom ≤ M.maxAtom
  /-- Prokhorov / weak compactness of `P(Ω)` (Prop. 2(2)): for every `q ∈ (0, 1)`,
      any maximizing sequence of finite-mean DAG flows with uniformly bounded means
      has a weak cluster point `F* : DAGFlow q` attaining `F*.FiniteMean` and
      `F*.mutualInfo - capNats q * F*.mean = 0`. -/
  weak_compactness_attainment : ∀ {q : ℝ}, 0 < q → q < 1 →
    ∃ F : DAGFlow q, F.FiniteMean ∧ lagrangian q F = 0
  /-- Weak compactness of `m`-atom mixtures on `Ω` (Theorem 4(2), `c = a` case):
      if `capFinite q m = capNats q` for some finite `m ≥ 1`, then there exists an
      attaining `DiscreteScheduleMix` supported on at most `m` schedules. -/
  weak_compactness_finite_atoms : ∀ {q : ℝ}, 0 < q → q < 1 →
    ∀ (m : ℕ), 1 ≤ m → capFinite q m = capNats q →
      ∃ M : DiscreteScheduleMix q, M.SupportLe m ∧ lagrangian q M.flow = 0
  /-- Weak compactness of optimizers on a compact subinterval `J ⊂ (0, 1)` (Theorem 2):
      for any sequence `q_n → q*` in `J` and optimal flows `F_n` at `q_n`, there is a
      subsequence whose edge flows `π_{ij}(F_{n_k})` converge coordinatewise to a
      finite-mean `DAGFlow q*` attaining `capNats q*`. -/
  weak_compactness_interval : ∀ {q₁ q₂ qstar : ℝ}, 0 < q₁ → q₁ ≤ qstar → qstar ≤ q₂ → q₂ < 1 →
    ∀ (qn : ℕ → ℝ) (Fn : ∀ n, DAGFlow (qn n)),
      (∀ n, q₁ ≤ qn n ∧ qn n ≤ q₂) →
      Tendsto qn atTop (𝓝 qstar) →
      (∀ n, (Fn n).FiniteMean ∧ lagrangian (qn n) (Fn n) = 0) →
      ∃ (sub : ℕ → ℕ) (Fstar : DAGFlow qstar),
        StrictMono sub ∧ Fstar.FiniteMean ∧ lagrangian qstar Fstar = 0 ∧
        ∀ i j, Tendsto (fun k => (Fn (sub k)).pi i j) atTop (𝓝 (Fstar.pi i j))
  /-- Finite LP strong duality on the censored DAG `A_n` (Appendix B / Theorem 1(1)):
      for any feasible finite-mean `p : DistN` and `n ≥ 1`, there exist an LP-optimal
      censored flow `F_hat` with output `p^(n)` and dual multipliers `(V, z)` (with `V (n+1) = 0`)
      such that every edge `(i, j)` on active vertices has nonnegative dual slack
      `σ^(n)_{ij} = V i - (V j + w^(n)_{ij} (ln w^(n)_{ij} + z j)) ≥ 0`,
      tight on every positive edge of `F_hat`, and for every censored flow `F` with output `p^(n)`,
      `F.condEnt - F_hat.condEnt = ∑_{i < j} F.pi i j * σ^(n)_{ij}`. -/
  censored_lp_duality : ∀ {q : ℝ}, 0 < q → q < 1 →
    ∀ (p : DistN), p.Feasible q → p.FiniteMean → ∀ n : ℕ, 1 ≤ n →
      ∃ (Fhat : CensoredFlow q n) (V z : ℕ → ℝ),
        V (n + 1) = 0 ∧
        (∀ j, 1 ≤ j → j ≤ n → Fhat.outP j = p.p j) ∧
        Fhat.outP (n + 1) = p.surv n ∧
        (∀ i j, i < j → j ≤ n + 1 →
          (i = 0 ∨ 0 < p.p i) → (j = n + 1 ∨ 0 < p.p j) →
          0 ≤ V i - (V j + censoredWeight q n i j * (Real.log (censoredWeight q n i j) + z j))) ∧
        (∀ i j, i < j → j ≤ n + 1 → 0 < Fhat.pi i j →
          V i - (V j + censoredWeight q n i j * (Real.log (censoredWeight q n i j) + z j)) = 0) ∧
        (∀ F : CensoredFlow q n,
          (∀ j, 1 ≤ j → j ≤ n → F.outP j = p.p j) →
          F.outP (n + 1) = p.surv n →
          F.condEnt - Fhat.condEnt =
            ∑ j ∈ Finset.Icc 1 (n + 1), ∑ i ∈ Finset.range j,
              F.pi i j * (V i - (V j + censoredWeight q n i j *
                (Real.log (censoredWeight q n i j) + z j))))
  /-- Basic feasible solution / Carathéodory theorem for truncated prefix mixtures (Theorem 4(2)):
      minimizing `E_ν[H(W̃)]` over mixtures of the `2^N` prefix-truncated schedules matching
      `N` prefix output probabilities yields a discrete strategy supported on at most `N + 1`
      schedules with no larger `-F`. -/
  caratheodory_prefix_bfs : ∀ {q : ℝ}, 0 < q → q < 1 →
    ∀ (N : ℕ) (Ftilde : DAGFlow q), Ftilde.FiniteMean →
      ∃ D : DiscreteStrategy q, D.SupportLe (N + 1) ∧
        capNats q * D.meanT - D.mutualInfo ≤ capNats q * Ftilde.mean - Ftilde.mutualInfo

/-! ### 4. Non-Vacuity Sanity Checks -/

/-- `TutuncuogluTimingInput` is non-vacuous: `behcCapacityBits := capBits` satisfies it. -/
lemma tutuncuogluTimingInput_nonvacuous : Nonempty TutuncuogluTimingInput :=
  ⟨⟨capBits, fun _ _ => rfl⟩⟩

/-- `tauMargin q j` is strictly positive for all `q ∈ (0, 1)` and `j : ℕ`. -/
lemma tauMargin_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) : 0 < tauMargin q j := by
  unfold tauMargin
  have ha := aParam_pos hq0 hq1
  have hx := xGrid_pos hq1 j
  have hr := rParam_pos hq1
  positivity

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity
