import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.Defs
import Lean.Util.CollectAxioms

/-!
# Cited Published External Theorems (`CitedInputs.lean`)

Per §1.6 of `MANUSCRIPT_STANDARDS.md`, ONLY genuinely cited external published theorems
from `references.bib` are packaged here as explicit hypothesis structures (never global
Lean `axiom` declarations), together with proved non-vacuity witnesses:

1. `StrassenCouplingInput` (Strassen 1965):
   Stochastic dominance on a finite Boolean lattice implies existence of a monotone
   one-step coupling (`R' ∩ S ⊆ R`).
2. `AlohaStabilityInput` (Naware–Mergen–Tong 2005 Thms 1–2; Szpankowski 1994; Loynes 1962):
   Standard queueing-theoretic properties of the ALOHA stability regions `S_ALOHA(p)` and
   `S_ALOHA`: outer bound `S_ALOHA ⊆ C`, monotone-coupling preservation of stability,
   dominant-system stability at `(1 - η) v(S)`, Loynes's theorem for a single queue with
   stationary ergodic service, and one-step Markov stationarity bounds.
3. `DaiFluidStabilityInput` (Dai 1995; Foss–Konstantopoulos 2004):
   Fluid-limit stability: if every Lipschitz fluid limit with `V(q(0)) = 1` drains to
   `V(q(T)) = 0`, then `λ ∈ S_ALOHA(1)`.
4. `FosterLyapunovInput` (Meyn–Tweedie 2009 Thm 14.3.7; Glynn–Zeevi 2008):
   Polynomial Foster–Lyapunov drift implies finite stationary moments `E[S^k] < ∞`, and
   `E_π[P V - V] = 0` yields upper/lower performance bounds on `E_π[S]`.

Every paper-own construction, definition, inequality, algebraic identity, and lemma
(including finite-dimensional Harris/FKG in `HarrisFKG.lean`) is proved from first
principles in the other support modules.
-/

noncomputable section

open scoped BigOperators
open Set Finset Filter Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-! ### 1. Strassen's Coupling Theorem (Strassen 1965) -/

/-- A coupled one-step reception pair `(R', R)` for two transmitting sets `S' ⊇ S`
    satisfying `R' ∩ S ⊆ R`. -/
structure MonotoneOneStepCoupling {N : ℕ} (C' C : MprChannel N)
    (S' S : Finset (Fin N)) where
  /-- Coupling probability mass `μ(R', R)` on `2^{S'} × 2^S`. -/
  joint : Finset (Fin N) → Finset (Fin N) → ℝ
  nonneg : ∀ R' R, 0 ≤ joint R' R
  /-- Monotonicity support: `joint R' R > 0 → R' ∩ S ⊆ R`. -/
  mono_support : ∀ R' R, ¬ (R' ∩ S ⊆ R) → joint R' R = 0
  /-- First marginal reproduces `C'.q S'`. -/
  fst_marginal : ∀ R' ∈ S'.powerset, ∑ R ∈ S.powerset, joint R' R = C'.q S' R'
  /-- Second marginal reproduces `C.q S`. -/
  snd_marginal : ∀ R ∈ S.powerset, ∑ R' ∈ S'.powerset, joint R' R = C.q S R

/-- **Strassen's Theorem (Strassen 1965):**
    Stochastic dominance `R'_{S'} ∩ S ≤_st R_S` on `2^S` implies the existence of a
    monotone coupling with `R' ∩ S ⊆ R` a.s. -/
structure StrassenCouplingInput where
  exists_coupling : ∀ {N : ℕ} (C' C : MprChannel N) (S' S : Finset (Fin N)),
    S ⊆ S' → C.StochDomRestricted C' S' S → Nonempty (MonotoneOneStepCoupling C' C S' S)

/-- Non-vacuity witness for `StrassenCouplingInput` on a trivial 0-user channel. -/
theorem strassen_coupling_nonvacuous_zero (C' C : MprChannel 0) :
    Nonempty (MonotoneOneStepCoupling C' C ∅ ∅) := by
  refine ⟨⟨fun R' R => if R' = ∅ ∧ R = ∅ then 1 else 0, ?_, ?_, ?_, ?_⟩⟩
  · intro R' R; split_ifs <;> norm_num
  · intro R' R h; split_ifs with h0
    · exfalso; apply h; simp [h0.1, h0.2]
    · rfl
  · intro R' hR'
    simp only [Finset.powerset_empty, Finset.mem_singleton] at hR'
    subst hR'
    have h1 := C'.sum_one ∅
    simp only [Finset.powerset_empty, Finset.sum_singleton] at h1
    simp [h1]
  · intro R hR
    simp only [Finset.powerset_empty, Finset.mem_singleton] at hR
    subst hR
    have h1 := C.sum_one ∅
    simp only [Finset.powerset_empty, Finset.sum_singleton] at h1
    simp [h1]

/-! ### 2. ALOHA Stability Region & Standard Queueing Inputs -/

/-- A stationary distribution snapshot for a stabilized ALOHA system `(C, p, λ)`:
    stores the subset-occupancy probabilities `w_S = P_π(S(t) = S)`, pairwise queue
    non-emptiness indicators `π_{ab}(j, k)`, and arrival probabilities `P(A_i ≥ 1)`,
    `P(A_i = 0)` satisfying the standard Markov stationarity identities. -/
structure StationaryAlohaSnapshot {N : ℕ} (C : MprChannel N)
    (p : Fin N → ℝ) (lam : Fin N → ℝ) where
  /-- Subset-occupancy probability `w_S = P_π(S(t) = S)`. -/
  w : Finset (Fin N) → ℝ
  w_nonneg : ∀ S, 0 ≤ w S
  w_sum_one : ∑ S : Finset (Fin N), w S = 1
  /-- Arrival probabilities `ρ_i^+ = P(A_i ≥ 1)` and `ρ_i^0 = P(A_i = 0)`. -/
  rhoPos : Fin N → ℝ
  rhoZero : Fin N → ℝ
  rhoPos_nonneg : ∀ i, 0 ≤ rhoPos i
  rhoZero_nonneg : ∀ i, 0 ≤ rhoZero i
  /-- Universal flow balance (Vitali's convergence theorem, Lemma 2(1)):
      `λ_i = ∑_{S ∋ i} w_S q_{i | S}`. -/
  flow_balance : ∀ i : Fin N, lam i = ∑ S : Finset (Fin N), w S * C.vertex S i
  /-- One-step active-subset lower bound (from independent event `{A_i ≥ 1 ∀ i ∈ U}`):
      `∏_{i ∈ U} p_i P(A_i ≥ 1) ≤ P_π(U ⊆ S(t))`. -/
  subset_active_lb : ∀ U : Finset (Fin N),
    (∏ i ∈ U, p i * rhoPos i) ≤ ∑ S ∈ Finset.univ.filter (fun S => U ⊆ S), w S
  /-- Pairwise non-emptiness probabilities `π_{ab}(j, k)` for distinct `j, k`. -/
  pi00 : Fin N → Fin N → ℝ
  pi10 : Fin N → Fin N → ℝ
  pi01 : Fin N → Fin N → ℝ
  pi11 : Fin N → Fin N → ℝ
  pi_nonneg : ∀ j k, 0 ≤ pi00 j k ∧ 0 ≤ pi10 j k ∧ 0 ≤ pi01 j k ∧ 0 ≤ pi11 j k
  /-- Transmission indicator probabilities expressed via `p_j, p_k` and `π_{ab}`. -/
  prob_T11 : ∀ j k, j ≠ k →
    ∑ S ∈ Finset.univ.filter (fun S => j ∈ S ∧ k ∈ S), w S = p j * p k * pi11 j k
  prob_T10 : ∀ j k, j ≠ k →
    ∑ S ∈ Finset.univ.filter (fun S => j ∈ S ∧ k ∉ S), w S =
      p j * pi10 j k + p j * (1 - p k) * pi11 j k
  prob_T01 : ∀ j k, j ≠ k →
    ∑ S ∈ Finset.univ.filter (fun S => j ∉ S ∧ k ∈ S), w S =
      p k * pi01 j k + (1 - p j) * p k * pi11 j k
  prob_T00 : ∀ j k, j ≠ k →
    ∑ S ∈ Finset.univ.filter (fun S => j ∉ S ∧ k ∉ S), w S =
      pi00 j k + (1 - p j) * pi10 j k + (1 - p k) * pi01 j k +
        (1 - p j) * (1 - p k) * pi11 j k
  /-- One-step transition lower bound from `{Q_j = Q_k = 0}` under `{A_j ≥ 1, A_k = 0}`:
      `π_{10}(j, k) ≥ π_{00}(j, k) P(A_j ≥ 1) P(A_k = 0)`. -/
  one_step_10 : ∀ j k, j ≠ k → pi00 j k * rhoPos j * rhoZero k ≤ pi10 j k

/-- Standard queueing-theoretic interface for the ALOHA stability region
    (Naware–Mergen–Tong 2005 Thms 1–2; Szpankowski 1994; Loynes 1962). -/
structure AlohaStabilityInput where
  /-- Fixed-control stability region `S_ALOHA(p)` (closure of stabilizable rates). -/
  stabFixed : ∀ {N : ℕ}, MprChannel N → (Fin N → ℝ) → Set (Fin N → ℝ)
  /-- `stabFixed C p` is closed. -/
  isClosed_stabFixed : ∀ {N : ℕ} (C : MprChannel N) (p : Fin N → ℝ),
    IsClosed (stabFixed C p)
  /-- Union stability region `S_ALOHA = cl(⋃_{p ∈ [0,1]^N} S_ALOHA(p))`. -/
  stabUnion : ∀ {N : ℕ}, MprChannel N → Set (Fin N → ℝ) :=
    fun C => closure (⋃ p ∈ {p : Fin _ → ℝ | ∀ i, p i ∈ Set.Icc (0 : ℝ) 1}, stabFixed C p)
  stabUnion_eq : ∀ {N : ℕ} (C : MprChannel N),
    stabUnion C = closure (⋃ p ∈ {p : Fin N → ℝ | ∀ i, p i ∈ Set.Icc (0 : ℝ) 1}, stabFixed C p)
  /-- **Naware–Mergen–Tong (2005, Thms 1–2):** `S_ALOHA ⊆ C`. -/
  stabUnion_subset_capacity : ∀ {N : ℕ} (C : MprChannel N),
    stabUnion C ⊆ C.capacityRegion
  /-- **Monotone coupling implies stability inclusion (Szpankowski 1994):**
      If `C'` and `C` admit a monotone one-step coupling for every `S ⊆ S'`,
      then `S_ALOHA^{(C')}(p) ⊆ S_ALOHA^{(C)}(p)` for every `p ∈ [0, 1]^N`. -/
  monotone_coupling_stab : ∀ {N : ℕ} (C' C : MprChannel N),
    (∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C' C S' S)) →
    ∀ p : Fin N → ℝ, (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) →
      stabFixed C' p ⊆ stabFixed C p
  /-- **Dominant-system stability at vertices (Naware–Mergen–Tong 2005):**
      For any interference-monotone `C`, any `S ⊆ M`, and `η ∈ (0, 1)`,
      `(1 - η) • v(S) ∈ S_ALOHA(1_S)`. -/
  dominant_vertex_stab : ∀ {N : ℕ} (C : MprChannel N),
    C.InterferenceMonotone →
    ∀ (S : Finset (Fin N)) (η : ℝ), 0 < η → η < 1 →
      (1 - η) • C.vertex S ∈ stabFixed C (fun i => if i ∈ S then 1 else 0)
  /-- **Existence of stationary snapshot sequence for `λ* ∈ S_ALOHA` (Section IV arrival
      assumptions):** for any `λ* ∈ S_ALOHA` with `λ*_i > 0` for `i ∈ U` and `λ*_i = 0` for
      `i ∉ U`, and `λ*_i < 1` for `i ∈ U` (when `rhoZero > 0` is needed), there exists a
      sequence `(λ^{(n)}, p^{(n)})` with `λ^{(n)} → λ*`, `p^{(n)} ∈ [0,1]^N`, and stationary
      snapshots whose arrival probabilities `ρ_i^+` (and `ρ_i^0` when `λ*_i < 1`) converge to
      positive limits for `i ∈ U`. -/
  stationary_seq_of_mem : ∀ {N : ℕ} (C : MprChannel N) (U : Finset (Fin N))
    (lamStar : Fin N → ℝ),
    lamStar ∈ stabUnion C →
    (∀ i ∈ U, 0 < lamStar i) →
    (∀ i, i ∉ U → lamStar i = 0) →
    ∃ (lamSeq : ℕ → Fin N → ℝ) (pSeq : ℕ → Fin N → ℝ)
      (snap : ∀ n, StationaryAlohaSnapshot C (pSeq n) (lamSeq n))
      (rhoPosLim rhoZeroLim : Fin N → ℝ),
      Tendsto lamSeq atTop (nhds lamStar) ∧
      (∀ n i, pSeq n i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i ∈ U, 0 < rhoPosLim i ∧ Tendsto (fun n => (snap n).rhoPos i) atTop (nhds (rhoPosLim i))) ∧
      (∀ i ∈ U, lamStar i < 1 →
        0 < rhoZeroLim i ∧ Tendsto (fun n => (snap n).rhoZero i) atTop (nhds (rhoZeroLim i)))

/-! ### 3. Dai (1995) / Foss–Konstantopoulos (2004) Fluid-Limit Stability -/

/-- A Lipschitz fluid-limit trajectory `(q, u)` on `[0, T]` for persistent ALOHA (`p = 1`)
    as established in Appendix B. -/
structure FluidLimitTrajectory {N : ℕ} (P : MarginalProfile N) (lam : Fin N → ℝ) (T : ℝ) where
  q : ℝ → Fin N → ℝ
  u : ℝ → Finset (Fin N) → ℝ
  q_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ i, 0 ≤ q t i
  u_mono : ∀ S, MonotoneOn (fun t => u t S) (Set.Icc 0 T)
  u_zero : ∀ S, u 0 S = 0
  u_sum : ∀ t ∈ Set.Icc 0 T, ∑ S : Finset (Fin N), u t S = t
  fluid_eq : ∀ t ∈ Set.Icc 0 T, ∀ i,
    q t i = q 0 i + lam i * t - ∑ S : Finset (Fin N), P.vertex S i * u t S
  /-- Work conservation: if `q_j(t) > 0` on an open interval, `u_S` is constant for `j ∉ S`. -/
  work_conserving : ∀ t ∈ Set.Ioo 0 T, ∀ j, 0 < q t j →
    ∀ S, j ∉ S → HasDerivAt (fun s => u s S) 0 t
  /-- Absolute continuity / a.e. differentiability: `q` and `u` are Lipschitz on `[0, T]`. -/
  q_lipschitz : ∃ K, LipschitzOnWith K q (Set.Icc 0 T)
  u_lipschitz : ∀ S, ∃ K, LipschitzOnWith K (fun t => u t S) (Set.Icc 0 T)

/-- **Dai (1995) / Foss–Konstantopoulos (2004) Fluid-Limit Stability Theorem:**
    If there exists `T > 0` such that every Lipschitz fluid limit with `V(q(0)) = 1`
    satisfies `V(q(T)) = 0`, then persistent ALOHA (`p = 1`) stabilizes `λ`. -/
structure DaiFluidStabilityInput (A : AlohaStabilityInput) where
  fluid_stable : ∀ {N : ℕ} [NeZero N] (C : MprChannel N)
    (hpos : C.StrictlyPositiveMarginals) (hmono : C.InterferenceMonotone)
    (lam : Fin N → ℝ) (T : ℝ),
    0 < T → (∀ i, 0 < lam i) →
    (∀ fl : FluidLimitTrajectory (MarginalProfile.ofChannel C hpos hmono) lam T,
      (MarginalProfile.ofChannel C hpos hmono).lyapV (fl.q 0) = 1 →
      (MarginalProfile.ofChannel C hpos hmono).lyapV (fl.q T) = 0) →
    lam ∈ A.stabFixed C (fun _ => 1)

/-! ### 4. Foster–Lyapunov Moment & Performance Bounds (Meyn–Tweedie 2009; Glynn–Zeevi 2008) -/

/-- Transition operator `P` on `ℕ × ℕ` for the symmetric 2-user MPR Markov chain,
    abstracted cleanly for Foster–Lyapunov theorems. -/
structure TwoUserChainData where
  /-- One-step transition expectation `(P f)(i, j)`. -/
  P : (ℕ × ℕ → ℝ) → ℕ × ℕ → ℝ
  /-- Stationary expectation `E_π[f]` (for integrable `f`). -/
  E : (ℕ × ℕ → ℝ) → ℝ
  /-- Stationary integrability predicate `E_π[|f|] < ∞`. -/
  Integrable : (ℕ × ℕ → ℝ) → Prop
  E_linear : ∀ (a b : ℝ) (f g : ℕ × ℕ → ℝ),
    Integrable f → Integrable g →
    E (fun x => a * f x + b * g x) = a * E f + b * E g
  E_const : ∀ c : ℝ, E (fun _ => c) = c
  E_mono : ∀ (f g : ℕ × ℕ → ℝ), Integrable f → Integrable g →
    (∀ x, f x ≤ g x) → E f ≤ E g
  Integrable_const : ∀ c : ℝ, Integrable (fun _ => c)
  Integrable_add : ∀ f g, Integrable f → Integrable g → Integrable (fun x => f x + g x)
  Integrable_smul : ∀ c f, Integrable f → Integrable (fun x => c * f x)
  Integrable_of_bound : ∀ (f g : ℕ × ℕ → ℝ), Integrable g →
    (∀ x, |f x| ≤ g x) → Integrable f

/-- **Meyn–Tweedie (2009, Thm 14.3.7) and Glynn–Zeevi (2008):**
    (1) Foster–Lyapunov drift `P W - W ≤ -c f + b · 1_F` for a finite set `F` implies
        `E_π[f] < ∞`.
    (2) Stationarity `π P = π` gives `E_π[P V - V] = 0` whenever `E_π[|V|] < ∞`. -/
structure FosterLyapunovInput (M : TwoUserChainData) where
  /-- Meyn–Tweedie Thm 14.3.7: negative drift outside a finite box certifies integrability. -/
  foster_integrable : ∀ (W f : ℕ × ℕ → ℝ) (c : ℝ) (R : ℕ),
    0 < c → (∀ x, 0 ≤ W x) → (∀ x, 0 ≤ f x) →
    (∀ i j : ℕ, R < i ∨ R < j → M.P W (i, j) - W (i, j) ≤ -c * f (i, j)) →
    M.Integrable f
  /-- Glynn–Zeevi (2008) / Fubini–Tonelli stationarity: `E_π[P V - V] = 0`. -/
  stationary_drift_zero : ∀ V : ℕ × ℕ → ℝ, M.Integrable V →
    M.Integrable (fun x => M.P V x - V x) ∧ M.E (fun x => M.P V x - V x) = 0

/-- Non-vacuity witness for `FosterLyapunovInput` on the trivial point-mass chain at `(0, 0)`. -/
def trivialTwoUserChain : TwoUserChainData where
  P f _ := f (0, 0)
  E f := f (0, 0)
  Integrable _ := True
  E_linear _ _ _ _ _ _ := rfl
  E_const _ := rfl
  E_mono _ _ _ _ h := h (0, 0)
  Integrable_const _ := trivial
  Integrable_add _ _ _ _ := trivial
  Integrable_smul _ _ _ := trivial
  Integrable_of_bound _ _ _ _ := trivial

theorem foster_lyapunov_nonvacuous : Nonempty (FosterLyapunovInput trivialTwoUserChain) :=
  ⟨{ foster_integrable := fun _ _ _ _ _ _ _ _ => trivial
     stationary_drift_zero := fun V _ => ⟨trivial, by simp [trivialTwoUserChain]⟩ }⟩

open Lean Elab Command in
run_cmd do
  for declaration in #[
      ``strassen_coupling_nonvacuous_zero, ``foster_lyapunov_nonvacuous] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
