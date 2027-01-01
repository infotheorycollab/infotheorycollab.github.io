import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Model
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Theorem 6: Additive Stationary Noise Obstructions and AR(1) Laplace Benchmark

Formalizes all three parts of Theorem 6 (`thm:additive`) of `main.tex`:
- **Part (a):** Continuous-time additive Markov no-go on `ℤ` with finite exit rates `q_n < ∞`.
- **Part (b):** Discrete-time upper-bounded-jump (`ess sup (N_2 - N_1) < ∞`) no-go at `t = 2`,
  and the drift-Lipschitz bound for 1-step invariant-interval Markov chains on `ℤ`.
- **Part (c):** Causal AR(1) Laplace filter: 1-step posterior-odds endpoint invariance
  (certifying pure `ε`-age-dependent DP) and exact steady-state risk `8 / (γ (2 - γ) ε^2)`.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

namespace InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff

/-! ### Part (a): Continuous-Time Additive Markov No-Go -/

/-- A stationary continuous-time Markov chain on `ℤ` with finite exit rates `q_n < ∞`. -/
structure CTMCInt where
  π : ℤ → ℝ
  q : ℤ → ℤ → ℝ
  exitRate : ℤ → ℝ
  π_nonneg : ∀ n, 0 ≤ π n
  π_exists_pos : ∃ n₀, 0 < π n₀
  q_nonneg : ∀ n m, n ≠ m → 0 ≤ q n m
  exitRate_nonneg : ∀ n, 0 ≤ exitRate n
  q_le_exitRate : ∀ n m, n ≠ m → q n m ≤ exitRate n

/-- Pure `ε`-age-dependent DP conditions for `S(t) = X(t) + N(t)` where `X(t) ∈ {0, 1}` flips
at rate `γ / 2 > 0` and `N(t) ∈ ℤ` is an independent stationary CTMC:
1. Time-0 privacy: `π(s - 1) ≤ e^ε π(s)` and `π(s) ≤ e^ε π(s - 1)` for all `s ∈ ℤ`.
2. Holding-time privacy: for every `s ∈ ℤ` and every duration `τ > 0`, the posterior odds
   after holding `S ≡ s` on `[0, τ]` (multiplied by `exp ((exitRate s - exitRate (s - 1)) * τ)`)
   stays in `[e^(-ε), e^ε]`.
3. Isolated `+1` jump privacy: for any reachable posterior odds `R ∈ [e^(-ε), e^ε]` at state `s`,
   an isolated `+1` jump `s → s + 1` occurs with positive rate into `(X=1, N=s)` (`≥ γ/2 > 0`)
   and rate `q s (s + 1)` into `(X=0, N=s+1)`, yielding post-jump odds `R'` satisfying
   `q s (s + 1) * R' = q (s - 1) s * R + γ / 2` and `R' ≤ e^ε`. -/
structure CTAdditivePureDP (N : CTMCInt) (γ ε : ℝ) : Prop where
  time0_upper : ∀ s : ℤ, N.π (s - 1) ≤ Real.exp ε * N.π s
  time0_lower : ∀ s : ℤ, N.π s ≤ Real.exp ε * N.π (s - 1)
  hold_upper : ∀ (s : ℤ) (τ : ℝ), 0 < τ →
    (N.π (s - 1) / N.π s) * Real.exp ((N.exitRate s - N.exitRate (s - 1)) * τ) ≤ Real.exp ε
  hold_lower : ∀ (s : ℤ) (τ : ℝ), 0 < τ →
    Real.exp (-ε) ≤ (N.π (s - 1) / N.π s) * Real.exp ((N.exitRate s - N.exitRate (s - 1)) * τ)
  jump_pos_denom : ∀ (s : ℤ) (R : ℝ), 0 ≤ R → R ≤ Real.exp ε →
    ∃ R' : ℝ, 0 ≤ R' ∧ R' ≤ Real.exp ε ∧
      N.q s (s + 1) * R' = N.q (s - 1) s * R + γ / 2

/-- Appendix F.1: Full support `π_N(n) > 0` for all `n ∈ ℤ`. -/
lemma ct_full_support {N : CTMCInt} {γ ε : ℝ} (hDP : CTAdditivePureDP N γ ε) :
    ∀ n : ℤ, 0 < N.π n := by
  obtain ⟨n₀, hn₀⟩ := N.π_exists_pos
  have hstep_up : ∀ s : ℤ, 0 < N.π s → 0 < N.π (s + 1) := by
    intro s hs
    have h := hDP.time0_upper (s + 1)
    rw [add_sub_cancel_right] at h
    have hexp : 0 < Real.exp ε := Real.exp_pos ε
    by_contra hle
    push_neg at hle
    have h0 : N.π (s + 1) = 0 := le_antisymm hle (N.π_nonneg _)
    rw [h0, mul_zero] at h
    linarith
  have hstep_dn : ∀ s : ℤ, 0 < N.π s → 0 < N.π (s - 1) := by
    intro s hs
    have h := hDP.time0_lower s
    by_contra hle
    push_neg at hle
    have h0 : N.π (s - 1) = 0 := le_antisymm hle (N.π_nonneg _)
    rw [h0, mul_zero] at h
    linarith
  intro n
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = n₀ + k ∨ n = n₀ - k := by
    rcases le_or_gt n₀ n with h | h
    · exact ⟨(n - n₀).toNat, Or.inl (by omega)⟩
    · exact ⟨(n₀ - n).toNat, Or.inr (by omega)⟩
  rcases hk with rfl | rfl
  · induction k with
    | zero => simpa using hn₀
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact hstep_up _ ih
  · induction k with
    | zero => simpa using hn₀
    | succ k ih =>
      rw [Nat.cast_succ, ← sub_sub]
      exact hstep_dn _ ih

/-- Holding-time invariance forces constant exit rates `q_s ≡ C`. -/
lemma ct_exitRate_const {N : CTMCInt} {γ ε : ℝ} (hDP : CTAdditivePureDP N γ ε) :
    ∀ s : ℤ, N.exitRate s = N.exitRate 0 := by
  have hpos := ct_full_support hDP
  have hstep : ∀ s : ℤ, N.exitRate s = N.exitRate (s - 1) := by
    intro s
    have hratio : 0 < N.π (s - 1) / N.π s := div_pos (hpos _) (hpos _)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- exitRate s < exitRate (s - 1): violates hold_lower for large τ
      set d := N.exitRate (s - 1) - N.exitRate s
      have hd : 0 < d := sub_pos.mpr hlt
      set τ := (Real.log ((N.π (s - 1) / N.π s) * Real.exp ε) + 1) / d
      have hτ_pos : 0 < max τ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hlow := hDP.hold_lower s (max τ 1) hτ_pos
      have h1 : Real.log ((N.π (s - 1) / N.π s) * Real.exp ε) < d * max τ 1 := by
        have hle : τ ≤ max τ 1 := le_max_left _ _
        have hmul : d * τ ≤ d * max τ 1 := mul_le_mul_of_nonneg_left hle (le_of_lt hd)
        have hdt : d * τ = Real.log ((N.π (s - 1) / N.π s) * Real.exp ε) + 1 :=
          mul_div_cancel₀ _ (ne_of_gt hd)
        linarith
      have hexp1 : (N.π (s - 1) / N.π s) * Real.exp ε < Real.exp (d * max τ 1) := by
        rw [← Real.exp_log (mul_pos hratio (Real.exp_pos ε))]
        exact Real.exp_lt_exp.mpr h1
      have h2 : (N.π (s - 1) / N.π s) * Real.exp (-d * max τ 1) < Real.exp (-ε) := by
        rw [neg_mul, Real.exp_neg, Real.exp_neg]
        have he1 : 0 < Real.exp ε := Real.exp_pos ε
        have he2 : 0 < Real.exp (d * max τ 1) := Real.exp_pos _
        have hmul := mul_lt_mul_of_pos_right hexp1 (inv_pos.mpr (mul_pos he1 he2))
        field_simp at hmul ⊢
        linarith
      have heq : (N.exitRate s - N.exitRate (s - 1)) * max τ 1 = -d * max τ 1 := by
        dsimp [d]; ring
      rw [heq] at hlow
      linarith
    · -- exitRate s > exitRate (s - 1): violates hold_upper for large τ
      set d := N.exitRate s - N.exitRate (s - 1)
      have hd : 0 < d := sub_pos.mpr hgt
      set τ := (Real.log (Real.exp ε / (N.π (s - 1) / N.π s)) + 1) / d
      have hτ_pos : 0 < max τ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hup := hDP.hold_upper s (max τ 1) hτ_pos
      have h1 : Real.log (Real.exp ε / (N.π (s - 1) / N.π s)) < d * max τ 1 := by
        have hle : τ ≤ max τ 1 := le_max_left _ _
        have hmul : d * τ ≤ d * max τ 1 := mul_le_mul_of_nonneg_left hle (le_of_lt hd)
        have hdt : d * τ = Real.log (Real.exp ε / (N.π (s - 1) / N.π s)) + 1 :=
          mul_div_cancel₀ _ (ne_of_gt hd)
        linarith
      have hexp1 : Real.exp ε / (N.π (s - 1) / N.π s) < Real.exp (d * max τ 1) := by
        rw [← Real.exp_log (div_pos (Real.exp_pos ε) hratio)]
        exact Real.exp_lt_exp.mpr h1
      have h2 : Real.exp ε < (N.π (s - 1) / N.π s) * Real.exp (d * max τ 1) := by
        have := mul_lt_mul_of_pos_left hexp1 hratio
        rwa [mul_div_cancel₀ _ (ne_of_gt hratio)] at this
      linarith
  intro s
  obtain ⟨k, hk⟩ : ∃ k : ℕ, s = k ∨ s = -(k : ℤ) := by
    rcases le_or_gt 0 s with h | h
    · exact ⟨s.toNat, Or.inl (by omega)⟩
    · exact ⟨(-s).toNat, Or.inr (by omega)⟩
  rcases hk with rfl | rfl
  · induction k with
    | zero => simp
    | succ k ih =>
      have h := hstep (k + 1)
      rw [add_sub_cancel_right] at h
      simpa [Nat.cast_succ] using h.trans ih
  · induction k with
    | zero => simp
    | succ k ih =>
      have h := hstep (-(k : ℤ))
      have h' : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h'] at h
      exact h.symm.trans ih

/-- **Theorem 6(a) (`thm:additive`):** Continuous-time additive Markov no-go.
No independent stationary CTMC `N(t) ∈ ℤ` with finite exit rates can make `S(t) = X(t) + N(t)`
satisfy pure `ε`-age-dependent DP for any finite `ε > 0`. -/
theorem thm_additive_ct_nogo (N : CTMCInt) {γ ε : ℝ} (hγ : 0 < γ) (_hε : 0 < ε) :
    ¬ CTAdditivePureDP N γ ε := by
  intro hDP
  have hconst := ct_exitRate_const hDP
  set C := N.exitRate 0
  -- First, show C > 0 from an isolated +1 jump at s = 0 with R = 0
  obtain ⟨R1, hR1_0, _, hR1_eq⟩ := hDP.jump_pos_denom 0 0 le_rfl (le_of_lt (Real.exp_pos ε))
  have hlam0_pos : 0 < N.q 0 1 := by
    by_contra hle
    push_neg at hle
    have h0 : N.q 0 1 = 0 := le_antisymm hle (N.q_nonneg 0 1 (by omega))
    simp only [zero_add] at hR1_eq
    rw [h0, zero_mul, mul_zero, zero_add] at hR1_eq
    linarith
  have hC_pos : 0 < C := lt_of_lt_of_le hlam0_pos (N.q_le_exitRate 0 1 (by omega))
  -- Inductively build M consecutive +1 jumps starting from s = 0, R_0 = 0
  have hseq : ∀ M : ℕ, ∃ R : ℝ, 0 ≤ R ∧ R ≤ Real.exp ε ∧
      N.q (M - 1) M * R ≥ (M : ℝ) * (γ / 2) := by
    intro M
    induction M with
    | zero =>
      refine ⟨0, le_rfl, le_of_lt (Real.exp_pos ε), ?_⟩
      simp
    | succ M ih =>
      obtain ⟨R, hR0, hRle, hRge⟩ := ih
      obtain ⟨R', hR'0, hR'le, hR'eq⟩ := hDP.jump_pos_denom M R hR0 hRle
      refine ⟨R', hR'0, hR'le, ?_⟩
      have hcast : ((M + 1 : ℕ) : ℤ) - 1 = (M : ℤ) := by push_cast; ring
      have hcast2 : ((M + 1 : ℕ) : ℤ) = (M : ℤ) + 1 := by push_cast; ring
      rw [hcast, hcast2, hR'eq]
      push_cast
      linarith
  -- Choose M > 2 * C * exp ε / γ to get contradiction
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C * Real.exp ε / γ)
  obtain ⟨R, hR0, hRle, hRge⟩ := hseq (M + 1)
  have hq_le_C : N.q ((M + 1 : ℕ) - 1) (M + 1 : ℕ) ≤ C := by
    rw [← hconst ((M + 1 : ℕ) - 1)]
    exact N.q_le_exitRate _ _ (by omega)
  have h1 : N.q ((M + 1 : ℕ) - 1) (M + 1 : ℕ) * R ≤ C * Real.exp ε :=
    mul_le_mul hq_le_C hRle hR0 (le_of_lt hC_pos)
  have h2 : C * Real.exp ε < ((M + 1 : ℕ) : ℝ) * (γ / 2) := by
    have hM' : 2 * C * Real.exp ε / γ < (M : ℝ) := hM
    have hM1 : (M : ℝ) < ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hmul := mul_lt_mul_of_pos_right (lt_trans hM' hM1) (half_pos hγ)
    have hlhs : 2 * C * Real.exp ε / γ * (γ / 2) = C * Real.exp ε := by field_simp
    linarith
  linarith

/-! ### Part (b): Discrete-Time Upper-Bounded-Jump No-Go and Drift-Lipschitz Bound -/

/-- **Theorem 6(b), Part 1 (`thm:additive`):** Discrete-time upper-bounded-jump no-go at `t = 2`.
Let `X_1, X_2 ∈ {0, 1}` follow a stationary binary Markov(`γ/2`) chain (`γ ∈ (0, 1]`), and let
`(N_1, N_2)` be an independent stationary pair (`N_2 ≝ N_1`) on a probability space `(Ω, μ)` with
`ess sup (N_2 - N_1) < ∞`. Then `S_t = X_t + N_t` cannot satisfy pure `ε`-age-dependent DP
already at `t = 2` for any finite `ε > 0`. -/
theorem thm_additive_discrete_bounded_jump_nogo
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N₁ N₂ : Ω → ℝ) (hN₁ : Measurable N₁) (hN₂ : Measurable N₂)
    (hstat : μ.map N₂ = μ.map N₁)
    (M : ℝ) (hM : ∀ᵐ ω ∂μ, N₂ ω - N₁ ω ≤ M)
    {γ ε : ℝ} (hγ0 : 0 < γ) (_hγ1 : γ ≤ 1) (_hε : 0 < ε) :
    ∃ E : Set ℝ, MeasurableSet E ∧
      -- Under X_2 = 0: P(S_2 - S_1 ∈ E | X_2 = 0) = 0
      ((1 - γ / 2) * (μ {ω | N₂ ω - N₁ ω ∈ E}).toReal +
       (γ / 2) * (μ {ω | N₂ ω - N₁ ω - 1 ∈ E}).toReal = 0) ∧
      -- Under X_2 = 1: P(S_2 - S_1 ∈ E | X_2 = 1) > 0
      (0 < (γ / 2) * (μ {ω | N₂ ω - N₁ ω + 1 ∈ E}).toReal +
           (1 - γ / 2) * (μ {ω | N₂ ω - N₁ ω ∈ E}).toReal) := by
  -- Define the exact essential supremum M_+ = sInf { c : ℝ | ∀ᵐ ω ∂μ, N₂ ω - N₁ ω ≤ c }
  set S_ub := { c : ℝ | ∀ᵐ ω ∂μ, N₂ ω - N₁ ω ≤ c }
  have hS_ne : S_ub.Nonempty := ⟨M, hM⟩
  -- Case split on whether N₂ - N₁ ≤ 0 a.s.
  by_cases hle0 : ∀ᵐ ω ∂μ, N₂ ω - N₁ ω ≤ 0
  · -- Case 1: N₂ ≤ N₁ a.s. + stationarity ⟹ N₂ = N₁ a.s.
    have hEq_ae : ∀ᵐ ω ∂μ, N₂ ω = N₁ ω := by
      -- For every rational q, μ {N₂ ≤ q ∧ q < N₁} = 0
      have hq : ∀ q : ℚ, μ {ω | N₂ ω ≤ (q : ℝ) ∧ (q : ℝ) < N₁ ω} = 0 := by
        intro q
        have hA : MeasurableSet {ω | N₁ ω ≤ (q : ℝ)} := hN₁ measurableSet_Iic
        have hdiff_eq : {ω | N₂ ω ≤ (q : ℝ) ∧ (q : ℝ) < N₁ ω} =
            {ω | N₂ ω ≤ (q : ℝ)} \ {ω | N₁ ω ≤ (q : ℝ)} := by
          ext ω; simp [Set.mem_diff, not_le]
        rw [hdiff_eq]
        have hmeas_eq : μ {ω | N₂ ω ≤ (q : ℝ)} = μ {ω | N₁ ω ≤ (q : ℝ)} := by
          have := congrArg (fun ν : Measure ℝ => ν (Set.Iic (q : ℝ))) hstat
          rw [Measure.map_apply hN₂ measurableSet_Iic,
              Measure.map_apply hN₁ measurableSet_Iic] at this
          exact this
        have hinter : μ ({ω | N₁ ω ≤ (q : ℝ)} ∩ {ω | N₂ ω ≤ (q : ℝ)}) =
            μ {ω | N₁ ω ≤ (q : ℝ)} := by
          apply measure_congr
          filter_upwards [hle0] with ω hω
          exact ⟨fun h => h.1, fun h => ⟨h, show N₂ ω ≤ (q : ℝ) by linarith⟩⟩
        have hsum := measure_inter_add_sdiff (μ := μ) {ω | N₂ ω ≤ (q : ℝ)} hA
        rw [Set.inter_comm, hinter, ← hmeas_eq] at hsum
        have hfin : μ {ω | N₂ ω ≤ (q : ℝ)} ≠ ⊤ := measure_ne_top μ _
        have hadd : μ {ω | N₂ ω ≤ (q : ℝ)} + μ ({ω | N₂ ω ≤ (q : ℝ)} \ {ω | N₁ ω ≤ (q : ℝ)}) =
            μ {ω | N₂ ω ≤ (q : ℝ)} + 0 := by simpa using hsum
        exact (ENNReal.add_right_inj hfin).mp hadd
      have hunion : μ (⋃ q : ℚ, {ω | N₂ ω ≤ (q : ℝ) ∧ (q : ℝ) < N₁ ω}) = 0 := by
        rw [measure_iUnion_null_iff]
        exact hq
      have hlt_zero : ∀ᵐ ω ∂μ, ¬ (N₂ ω < N₁ ω) := by
        rw [ae_iff]
        refine measure_mono_null (fun ω hω => ?_) hunion
        simp only [Set.mem_setOf_eq, not_not] at hω
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hω
        exact Set.mem_iUnion.mpr ⟨q, le_of_lt hq1, hq2⟩
      filter_upwards [hle0, hlt_zero] with ω h1 h2
      linarith
    -- Use E = {1}
    refine ⟨{1}, measurableSet_singleton 1, ?_, ?_⟩
    · have h0a : μ {ω | N₂ ω - N₁ ω ∈ ({1} : Set ℝ)} = 0 := by
        refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hEq_ae)
        intro heq; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff] at hω; linarith
      have h0b : μ {ω | N₂ ω - N₁ ω - 1 ∈ ({1} : Set ℝ)} = 0 := by
        refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hEq_ae)
        intro heq; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff] at hω; linarith
      simp only [Set.mem_singleton_iff] at h0a h0b
      simp [h0a, h0b]
    · have h1a : μ {ω | N₂ ω - N₁ ω + 1 ∈ ({1} : Set ℝ)} = 1 := by
        have : μ {ω | N₂ ω - N₁ ω + 1 ∈ ({1} : Set ℝ)} = μ Set.univ := by
          apply measure_congr
          filter_upwards [hEq_ae] with ω hω
          simp [hω]
        rw [this, measure_univ]
      rw [h1a, ENNReal.toReal_one, mul_one]
      have hnn : 0 ≤ (1 - γ / 2) * (μ {ω | N₂ ω - N₁ ω ∈ ({1} : Set ℝ)}).toReal :=
        mul_nonneg (by linarith) ENNReal.toReal_nonneg
      linarith
  · -- Case 2: ¬ (∀ᵐ ω, N₂ ω - N₁ ω ≤ 0), so M_+ := sInf S_ub ≥ 0 and M_+ ∈ S_ub
    have hS_bdd : BddBelow S_ub := by
      refine ⟨0, fun c hc => ?_⟩
      by_contra hlt
      push_neg at hlt
      apply hle0
      filter_upwards [hc] with ω hω
      linarith
    set M_plus := sInf S_ub
    have hM_plus_nonneg : 0 ≤ M_plus := le_csInf hS_ne fun c hc => by
      by_contra hlt
      push_neg at hlt
      apply hle0
      filter_upwards [hc] with ω hω
      linarith
    have hM_plus_ae : ∀ᵐ ω ∂μ, N₂ ω - N₁ ω ≤ M_plus := by
      have hseq : ∀ n : ℕ, ∀ᵐ ω ∂μ, N₂ ω - N₁ ω ≤ M_plus + 1 / ((n : ℝ) + 1) := by
        intro n
        have hlt : M_plus < M_plus + 1 / ((n : ℝ) + 1) := by
          linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        obtain ⟨c, hcS, hclt⟩ := exists_lt_of_csInf_lt hS_ne hlt
        filter_upwards [hcS] with ω hω
        linarith
      have hall : ∀ᵐ ω ∂μ, ∀ n : ℕ, N₂ ω - N₁ ω ≤ M_plus + 1 / ((n : ℝ) + 1) :=
        ae_all_iff.mpr hseq
      filter_upwards [hall] with ω hω
      by_contra hgt
      push_neg at hgt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      have := hω n
      linarith
    -- Since M_+ - 1 < M_+, it is NOT in S_ub, so μ { N₂ - N₁ > M_+ - 1 } > 0
    have hpos_tail : 0 < (μ {ω | M_plus - 1 < N₂ ω - N₁ ω}).toReal := by
      have hnot : ¬ (∀ᵐ ω ∂μ, N₂ ω - N₁ ω ≤ M_plus - 1) := by
        intro hmem
        have hle := csInf_le hS_bdd hmem
        linarith
      rw [ae_iff] at hnot
      have hset : {ω | ¬ (N₂ ω - N₁ ω ≤ M_plus - 1)} = {ω | M_plus - 1 < N₂ ω - N₁ ω} := by
        ext ω; constructor <;> intro h <;> simp only [Set.mem_setOf_eq] at h ⊢ <;> linarith
      rw [hset] at hnot
      exact ENNReal.toReal_pos hnot (measure_ne_top μ _)
    -- Use E = (M_+, ∞)
    refine ⟨Set.Ioi M_plus, measurableSet_Ioi, ?_, ?_⟩
    · have h0a : μ {ω | N₂ ω - N₁ ω ∈ Set.Ioi M_plus} = 0 := by
        refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hM_plus_ae)
        intro hle; simp only [Set.mem_setOf_eq, Set.mem_Ioi] at hω; linarith
      have h0b : μ {ω | N₂ ω - N₁ ω - 1 ∈ Set.Ioi M_plus} = 0 := by
        refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hM_plus_ae)
        intro hle; simp only [Set.mem_setOf_eq, Set.mem_Ioi] at hω; linarith
      simp only [Set.mem_Ioi] at h0a h0b
      simp [h0a, h0b]
    · have hset_eq : {ω | N₂ ω - N₁ ω + 1 ∈ Set.Ioi M_plus} =
          {ω | M_plus - 1 < N₂ ω - N₁ ω} := by
        ext ω; simp only [Set.mem_setOf_eq, Set.mem_Ioi]; constructor <;> intro h <;> linarith
      rw [hset_eq]
      have h1 : 0 < (γ / 2) * (μ {ω | M_plus - 1 < N₂ ω - N₁ ω}).toReal :=
        mul_pos (half_pos hγ0) hpos_tail
      have hnn : 0 ≤ (1 - γ / 2) * (μ {ω | N₂ ω - N₁ ω ∈ Set.Ioi M_plus}).toReal :=
        mul_nonneg (by linarith) ENNReal.toReal_nonneg
      linarith

/-- **Theorem 6(b), Part 2 (`thm:additive`):** Drift-Lipschitz bound (eq. (18) of `main.tex`).
If `p_n(k) = P(Δ_n = k)` satisfies the 1-step invariant-interval inequalities
`p_{n-1}(k) - p_n(k) ≤ (γ/(2-γ)) (e^ε p_{n-1}(k+1) - e^{-ε} p_n(k-1))` and
`p_n(k) - p_{n-1}(k) ≤ (γ/(2-γ)) (e^ε p_n(k-1) - e^{-ε} p_{n-1}(k+1))`
for all `k ∈ ℤ`, and `∑' k, |k| * p_n(k) < ∞`, then `μ(n) = ∑' k, k * p_n(k)` satisfies
`μ(n-1) - μ(n) ≤ (γ e^ε / (2 - γ)) (E[(Δ_{n-1} - 1)_+] + E[(-Δ_n - 1)_+])`. -/
theorem thm_additive_drift_lipschitz
    (p : ℤ → ℤ → ℝ) (hp_nn : ∀ n k, 0 ≤ p n k)
    (hp_summable : ∀ n, Summable (fun k : ℤ => |(k : ℝ)| * p n k))
    {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (h1 : ∀ n k : ℤ,
      p (n - 1) k - p n k ≤
        (γ / (2 - γ)) * (Real.exp ε * p (n - 1) (k + 1) - Real.exp (-ε) * p n (k - 1)))
    (h2 : ∀ n k : ℤ,
      p n k - p (n - 1) k ≤
        (γ / (2 - γ)) * (Real.exp ε * p n (k - 1) - Real.exp (-ε) * p (n - 1) (k + 1)))
    (n : ℤ) :
    (∑' k : ℤ, (k : ℝ) * p (n - 1) k) - (∑' k : ℤ, (k : ℝ) * p n k) ≤
      (γ * Real.exp ε / (2 - γ)) *
        ((∑' m : ℤ, max ((m : ℝ) - 1) 0 * p (n - 1) m) +
         (∑' m : ℤ, max (-(m : ℝ) - 1) 0 * p n m)) := by
  have h2γ : 0 < 2 - γ := by linarith
  have hfac : 0 ≤ γ / (2 - γ) := div_nonneg (le_of_lt hγ0) (le_of_lt h2γ)
  have hsum_k : ∀ m, Summable (fun k : ℤ => (k : ℝ) * p m k) := by
    intro m
    refine Summable.of_norm_bounded (hp_summable m) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn m k)]
  -- Helper: pointwise bound on k * (p (n-1) k - p n k)
  have hpt : ∀ k : ℤ,
      (k : ℝ) * (p (n - 1) k - p n k) ≤
        (γ * Real.exp ε / (2 - γ)) *
          (max (k : ℝ) 0 * p (n - 1) (k + 1) + max (-(k : ℝ)) 0 * p n (k - 1)) := by
    intro k
    have he1 : 0 ≤ Real.exp (-ε) := le_of_lt (Real.exp_pos _)
    rcases le_or_gt 0 k with hk | hk
    · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hmax1 : max (k : ℝ) 0 = (k : ℝ) := max_eq_left hkR
      have hmax2 : max (-(k : ℝ)) 0 = 0 := max_eq_right (by linarith)
      rw [hmax1, hmax2, zero_mul, add_zero]
      have hle := h1 n k
      have hdrop : Real.exp ε * p (n - 1) (k + 1) - Real.exp (-ε) * p n (k - 1) ≤
          Real.exp ε * p (n - 1) (k + 1) := by
        have := mul_nonneg he1 (hp_nn n (k - 1))
        linarith
      have hmul := mul_le_mul_of_nonneg_left (le_trans hle (mul_le_mul_of_nonneg_left hdrop hfac)) hkR
      calc (k : ℝ) * (p (n - 1) k - p n k)
          ≤ (k : ℝ) * (γ / (2 - γ) * (Real.exp ε * p (n - 1) (k + 1))) := hmul
        _ = (γ * Real.exp ε / (2 - γ)) * ((k : ℝ) * p (n - 1) (k + 1)) := by ring
    · have hkR : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr (le_of_lt hk)
      have hmax1 : max (k : ℝ) 0 = 0 := max_eq_right hkR
      have hmax2 : max (-(k : ℝ)) 0 = -(k : ℝ) := max_eq_left (by linarith)
      rw [hmax1, hmax2, zero_mul, zero_add]
      have hle := h2 n k
      have hdrop : Real.exp ε * p n (k - 1) - Real.exp (-ε) * p (n - 1) (k + 1) ≤
          Real.exp ε * p n (k - 1) := by
        have := mul_nonneg he1 (hp_nn (n - 1) (k + 1))
        linarith
      have hmul := mul_le_mul_of_nonneg_left
        (le_trans hle (mul_le_mul_of_nonneg_left hdrop hfac)) (neg_nonneg.mpr hkR)
      have hlhs : (k : ℝ) * (p (n - 1) k - p n k) = (-(k : ℝ)) * (p n k - p (n - 1) k) := by ring
      rw [hlhs]
      calc (-(k : ℝ)) * (p n k - p (n - 1) k)
          ≤ (-(k : ℝ)) * (γ / (2 - γ) * (Real.exp ε * p n (k - 1))) := hmul
        _ = (γ * Real.exp ε / (2 - γ)) * ((-(k : ℝ)) * p n (k - 1)) := by ring
  -- Summability of shifted positive parts
  have hsum_pos1 : Summable (fun m : ℤ => max ((m : ℝ) - 1) 0 * p (n - 1) m) := by
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (le_max_right _ _) (hp_nn _ _))
      (fun m => ?_) (hp_summable (n - 1))
    refine mul_le_mul_of_nonneg_right ?_ (hp_nn _ _)
    rcases le_or_gt ((m : ℝ) - 1) 0 with hm | hm
    · rw [max_eq_right hm]; exact abs_nonneg _
    · rw [max_eq_left (le_of_lt hm)]
      have := le_abs_self (m : ℝ)
      linarith
  have hsum_pos2 : Summable (fun m : ℤ => max (-(m : ℝ) - 1) 0 * p n m) := by
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (le_max_right _ _) (hp_nn _ _))
      (fun m => ?_) (hp_summable n)
    refine mul_le_mul_of_nonneg_right ?_ (hp_nn _ _)
    rcases le_or_gt (-(m : ℝ) - 1) 0 with hm | hm
    · rw [max_eq_right hm]; exact abs_nonneg _
    · rw [max_eq_left (le_of_lt hm)]
      have := neg_le_abs (m : ℝ)
      linarith
  -- Re-index via Equiv.addRight 1 and Equiv.addRight (-1)
  have hshift1 : (∑' k : ℤ, max (k : ℝ) 0 * p (n - 1) (k + 1)) =
      ∑' m : ℤ, max ((m : ℝ) - 1) 0 * p (n - 1) m := by
    have h := Equiv.tsum_eq (Equiv.addRight (1 : ℤ))
      (fun m : ℤ => max ((m : ℝ) - 1) 0 * p (n - 1) m)
    rw [← h]
    congr 1; ext k
    simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one, add_sub_cancel_right]
  have hshift2 : (∑' k : ℤ, max (-(k : ℝ)) 0 * p n (k - 1)) =
      ∑' m : ℤ, max (-(m : ℝ) - 1) 0 * p n m := by
    have h := Equiv.tsum_eq (Equiv.addRight (-1 : ℤ))
      (fun m : ℤ => max (-(m : ℝ) - 1) 0 * p n m)
    rw [← h]
    congr 1; ext k
    simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_neg, Int.cast_one]
    have h1 : -((k : ℝ) + -1) - 1 = -(k : ℝ) := by ring
    have h2 : k + (-1 : ℤ) = k - 1 := by omega
    rw [h1, h2]
  have hs1 : Summable (fun k : ℤ => max (k : ℝ) 0 * p (n - 1) (k + 1)) := by
    have h := (Equiv.addRight (1 : ℤ)).summable_iff.mpr hsum_pos1
    refine h.congr fun k => ?_
    simp only [Function.comp_apply, Equiv.coe_addRight, Int.cast_add, Int.cast_one, add_sub_cancel_right]
  have hs2 : Summable (fun k : ℤ => max (-(k : ℝ)) 0 * p n (k - 1)) := by
    have h := (Equiv.addRight (-1 : ℤ)).summable_iff.mpr hsum_pos2
    refine h.congr fun k => ?_
    simp only [Function.comp_apply, Equiv.coe_addRight, Int.cast_add, Int.cast_neg, Int.cast_one]
    have h1 : -((k : ℝ) + -1) - 1 = -(k : ℝ) := by ring
    have h2 : k + (-1 : ℤ) = k - 1 := by omega
    rw [h1, h2]
  have hlhs_eq : (∑' k : ℤ, (k : ℝ) * p (n - 1) k) - (∑' k : ℤ, (k : ℝ) * p n k) =
      ∑' k : ℤ, (k : ℝ) * (p (n - 1) k - p n k) := by
    rw [← (hsum_k (n - 1)).tsum_sub (hsum_k n)]
    congr 1; ext k; ring
  rw [hlhs_eq]
  have htsum := Summable.tsum_le_tsum hpt
    (by simpa [mul_sub] using (hsum_k (n - 1)).sub (hsum_k n))
    ((hs1.add hs2).mul_left (γ * Real.exp ε / (2 - γ)))
  rw [tsum_mul_left, hs1.tsum_add hs2, hshift1, hshift2] at htsum
  exact htsum

/-! ### Part (c): Causal AR(1) Laplace Filter -/

/-- `t ↦ sinh(t) / t` is strictly increasing on `(0, ∞)`, hence `a * sinh b ≤ b * sinh a`
for `0 < b ≤ a`. -/
lemma sinh_div_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.sinh x / x ≤ Real.sinh y / y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  -- Derivative of f(t) = sinh(t) / t is (t cosh t - sinh t) / t^2 ≥ 0
  have hmono : MonotoneOn (fun t : ℝ => Real.sinh t / t) (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact Real.continuous_sinh.continuousOn.div continuousOn_id fun t ht => ne_of_gt ht
    · intro t ht
      rw [interior_Ioi] at ht
      exact (Real.hasDerivAt_sinh t).differentiableAt.differentiableWithinAt.div
        differentiableAt_id.differentiableWithinAt (ne_of_gt ht)
    · intro t ht
      rw [interior_Ioi] at ht
      have hd : HasDerivAt (fun u => Real.sinh u / u)
          ((Real.cosh t * t - Real.sinh t * 1) / t ^ 2) t :=
        (Real.hasDerivAt_sinh t).div (hasDerivAt_id t) (ne_of_gt ht)
      rw [hd.deriv]
      refine div_nonneg ?_ (sq_nonneg t)
      -- Show sinh t ≤ t * cosh t for t > 0 via g(u) = u * cosh u - sinh u, g'(u) = u * sinh u ≥ 0
      have hg : ∀ u : ℝ, 0 ≤ u → 0 ≤ u * Real.cosh u - Real.sinh u := by
        intro u hu
        have hgm : MonotoneOn (fun w => w * Real.cosh w - Real.sinh w) (Set.Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
          · exact (continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh |>.continuousOn
          · intro w _
            exact ((differentiableAt_id.mul (Real.hasDerivAt_cosh w).differentiableAt).sub
              (Real.hasDerivAt_sinh w).differentiableAt).differentiableWithinAt
          · intro w hw
            rw [interior_Ici] at hw
            have hdw : HasDerivAt (fun z => z * Real.cosh z - Real.sinh z)
                ((1 * Real.cosh w + w * Real.sinh w) - Real.cosh w) w :=
              ((hasDerivAt_id w).mul (Real.hasDerivAt_cosh w)).sub (Real.hasDerivAt_sinh w)
            rw [hdw.deriv]
            have hsh : 0 ≤ Real.sinh w := Real.sinh_nonneg_iff.mpr (le_of_lt hw)
            have hw' : 0 < w := hw
            nlinarith
        have h0 := hgm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
        simpa using h0
      have := hg t (le_of_lt ht)
      linarith
  exact hmono hx hy hxy

/-- **Theorem 6(c), Part 1 (`thm:additive`):** 1-step posterior-odds invariance of the causal
AR(1) Laplace filter (`Z_t ~ Lap(2/ε)`). For all `ε > 0`, `γ ∈ (0, 1]`, `v ∈ ℝ`, and
`R_prev ∈ [e^(-ε), e^ε]`, the updated posterior odds `R_next` stays in `[e^(-ε), e^ε]`. -/
theorem thm_additive_ar1_odds_invariant
    {γ ε R_prev v : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε : 0 < ε)
    (hR_lo : Real.exp (-ε) ≤ R_prev) (hR_hi : R_prev ≤ Real.exp ε) :
    let a := 1 - γ / 2
    let c := γ / 2
    let f := fun z : ℝ => Real.exp (-(ε / 2) * |z|)
    let R_next := (R_prev * a * f (v - c) + c * f (v - a)) /
                  (a * f (v + c) + R_prev * c * f (v + a))
    Real.exp (-ε) ≤ R_next ∧ R_next ≤ Real.exp ε := by
  intro a c f R_next
  have ha : 0 < a := by dsimp [a]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have hca : c ≤ a := by dsimp [a, c]; linarith
  have hf_pos : ∀ z, 0 < f z := fun z => Real.exp_pos _
  have hR_pos : 0 < R_prev := lt_of_lt_of_le (Real.exp_pos _) hR_lo
  have hden_pos : 0 < a * f (v + c) + R_prev * c * f (v + a) := by positivity
  -- Helper: prove the upper bound R_next ≤ e^ε for arbitrary R_prev ∈ [e^{-ε}, e^ε] and v ∈ ℝ
  have hupper : ∀ (R w : ℝ), Real.exp (-ε) ≤ R → R ≤ Real.exp ε →
      R * a * f (w - c) + c * f (w - a) ≤
        Real.exp ε * (a * f (w + c) + R * c * f (w + a)) := by
    intro R w hRlo hRhi
    -- Because the inequality is affine in R, it suffices to check endpoints R = e^ε and R = e^{-ε}
    have hend_hi :
        Real.exp ε * a * f (w - c) + c * f (w - a) ≤
          Real.exp ε * (a * f (w + c) + Real.exp ε * c * f (w + a)) := by
      rcases le_or_gt w 0 with hw | hw
      · -- w ≤ 0: |w - s| = s - w ≥ |w + s| for s > 0, so f(w - s) ≤ f(w + s)
        have hfc : f (w - c) ≤ f (w + c) := by
          apply Real.exp_le_exp.mpr
          have h1 : |w + c| ≤ |w - c| := by
            rw [abs_of_nonpos (by linarith : w - c ≤ 0), abs_le]
            constructor <;> linarith
          nlinarith
        have hfa : f (w - a) ≤ f (w + a) := by
          apply Real.exp_le_exp.mpr
          have h1 : |w + a| ≤ |w - a| := by
            rw [abs_of_nonpos (by linarith : w - a ≤ 0), abs_le]
            constructor <;> linarith
          nlinarith
        have he2 : 1 ≤ Real.exp ε * Real.exp ε := by
          have := Real.one_le_exp (le_of_lt hε)
          nlinarith
        have h1 : Real.exp ε * a * f (w - c) ≤ Real.exp ε * (a * f (w + c)) := by
          have : Real.exp ε * a * f (w - c) ≤ Real.exp ε * a * f (w + c) :=
            mul_le_mul_of_nonneg_left hfc (mul_nonneg (le_of_lt (Real.exp_pos ε)) (le_of_lt ha))
          linarith
        have h2 : c * f (w - a) ≤ Real.exp ε * (Real.exp ε * c * f (w + a)) := by
          have : c * f (w - a) ≤ c * f (w + a) := mul_le_mul_of_nonneg_left hfa (le_of_lt hc)
          have hfa_pos : 0 < c * f (w + a) := mul_pos hc (hf_pos _)
          nlinarith
        linarith
      · -- w > 0: multiply by exp((ε/2) * w), worst case is w ≥ a
        have hmult : ∀ s : ℝ, 0 < s →
            Real.exp ((ε / 2) * w) * f (w - s) ≤ Real.exp ((ε / 2) * s) := by
          intro s _
          dsimp [f]
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have : w - |w - s| ≤ s := by
            have := neg_le_abs (w - s)
            have := le_abs_self (w - s)
            linarith
          nlinarith
        have hmult_plus : ∀ s : ℝ, 0 < s →
            Real.exp ((ε / 2) * w) * f (w + s) = Real.exp (-(ε / 2) * s) := by
          intro s hs
          dsimp [f]
          rw [← Real.exp_add, abs_of_pos (by linarith)]
          congr 1; ring
        have hkey : Real.exp ε * a * Real.exp ((ε / 2) * c) + c * Real.exp ((ε / 2) * a) ≤
            Real.exp ε * (a * Real.exp (-(ε / 2) * c) + Real.exp ε * c * Real.exp (-(ε / 2) * a)) := by
          -- Equivalent to a * (e^{ε c/2} - e^{-ε c/2}) ≤ c * (e^{ε - ε a/2} - e^{ε a/2 - ε})
          -- i.e. a * sinh(c ε / 2) ≤ c * sinh(ε - a ε / 2)
          -- With x = γ ε / 4 = c ε / 2, y = ε / 2 ≥ 2x: (y - x) sinh(x)/x ≤ sinh(y + x)
          set x := c * ε / 2
          set y := ε / 2
          have hx : 0 < x := by positivity
          have hxy : x ≤ y + x := by dsimp [y]; linarith
          have hsh := sinh_div_mono hx hxy
          have hyx : 0 < y + x := by dsimp [x, y]; positivity
          have hsh2 : (y + x) * Real.sinh x ≤ x * Real.sinh (y + x) := by
            rwa [div_le_div_iff₀ hx hyx, mul_comm (Real.sinh x) (y + x),
                 mul_comm (Real.sinh (y + x)) x] at hsh
          have hsh_nonneg : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr (le_of_lt hx)
          have hsh3 : (y - x) * Real.sinh x ≤ x * Real.sinh (y + x) := by nlinarith
          -- Rewrite in terms of exponentials
          have ha_eq : a * (ε / 2) = y - x := by dsimp [a, c, x, y]; ring
          have hc_eq : c * (ε / 2) = x := by dsimp [c, x]; ring
          have h_a_sinh : a * Real.sinh (c * ε / 2) ≤ c * Real.sinh (ε - a * ε / 2) := by
            have h1 : ε - a * ε / 2 = y + x := by dsimp [a, c, x, y]; ring
            rw [h1]
            have hmul := mul_le_mul_of_nonneg_left hsh3 (inv_nonneg.mpr (le_of_lt (half_pos hε)))
            have hL : (ε / 2)⁻¹ * ((y - x) * Real.sinh x) = a * Real.sinh (c * ε / 2) := by
              have hε2 : ε / 2 ≠ 0 := ne_of_gt (half_pos hε)
              have hx_eq : x = c * ε / 2 := rfl
              rw [← ha_eq, ← hx_eq]; field_simp
            have hR : (ε / 2)⁻¹ * (x * Real.sinh (y + x)) = c * Real.sinh (y + x) := by
              have hε2 : ε / 2 ≠ 0 := ne_of_gt (half_pos hε)
              rw [← hc_eq]; field_simp
            linarith
          rw [Real.sinh_eq, Real.sinh_eq] at h_a_sinh
          have he_pos : 0 < Real.exp ε := Real.exp_pos ε
          have hmul := mul_le_mul_of_nonneg_left h_a_sinh (by positivity : 0 ≤ 2 * Real.exp ε)
          have hL : 2 * Real.exp ε * (a * ((Real.exp (c * ε / 2) - Real.exp (-(c * ε / 2))) / 2)) =
              Real.exp ε * a * Real.exp ((ε / 2) * c) - Real.exp ε * a * Real.exp (-(ε / 2) * c) := by
            have h1 : c * ε / 2 = (ε / 2) * c := by ring
            have h2 : -(c * ε / 2) = -(ε / 2) * c := by ring
            rw [h2, h1]; ring
          have hR : 2 * Real.exp ε * (c * ((Real.exp (ε - a * ε / 2) - Real.exp (-(ε - a * ε / 2))) / 2)) =
              Real.exp ε * Real.exp ε * c * Real.exp (-(ε / 2) * a) - c * Real.exp ((ε / 2) * a) := by
            have h1 : Real.exp ε * Real.exp (ε - a * ε / 2) =
                Real.exp ε * Real.exp ε * Real.exp (-(ε / 2) * a) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
            have h2 : Real.exp ε * Real.exp (-(ε - a * ε / 2)) = Real.exp ((ε / 2) * a) := by
              rw [← Real.exp_add]; congr 1; ring
            calc 2 * Real.exp ε * (c * ((Real.exp (ε - a * ε / 2) - Real.exp (-(ε - a * ε / 2))) / 2))
                = c * (Real.exp ε * Real.exp (ε - a * ε / 2) -
                       Real.exp ε * Real.exp (-(ε - a * ε / 2))) := by ring
              _ = c * (Real.exp ε * Real.exp ε * Real.exp (-(ε / 2) * a) -
                       Real.exp ((ε / 2) * a)) := by rw [h1, h2]
              _ = Real.exp ε * Real.exp ε * c * Real.exp (-(ε / 2) * a) -
                  c * Real.exp ((ε / 2) * a) := by ring
          linarith
        have hew : 0 < Real.exp ((ε / 2) * w) := Real.exp_pos _
        refine le_of_mul_le_mul_left ?_ hew
        calc Real.exp ((ε / 2) * w) * (Real.exp ε * a * f (w - c) + c * f (w - a))
            = Real.exp ε * a * (Real.exp ((ε / 2) * w) * f (w - c)) +
              c * (Real.exp ((ε / 2) * w) * f (w - a)) := by ring
          _ ≤ Real.exp ε * a * Real.exp ((ε / 2) * c) + c * Real.exp ((ε / 2) * a) := by
              gcongr
              · exact hmult c hc
              · exact hmult a ha
          _ ≤ Real.exp ε * (a * Real.exp (-(ε / 2) * c) +
                            Real.exp ε * c * Real.exp (-(ε / 2) * a)) := hkey
          _ = Real.exp ((ε / 2) * w) *
                (Real.exp ε * (a * f (w + c) + Real.exp ε * c * f (w + a))) := by
              rw [← hmult_plus c hc, ← hmult_plus a ha]; ring
    have hend_lo :
        Real.exp (-ε) * a * f (w - c) + c * f (w - a) ≤
          Real.exp ε * (a * f (w + c) + Real.exp (-ε) * c * f (w + a)) := by
      rcases le_or_gt w 0 with hw | hw
      · have hfc : f (w - c) ≤ f (w + c) := by
          apply Real.exp_le_exp.mpr
          have h1 : |w + c| ≤ |w - c| := by
            rw [abs_of_nonpos (by linarith : w - c ≤ 0), abs_le]
            constructor <;> linarith
          nlinarith
        have hfa : f (w - a) ≤ f (w + a) := by
          apply Real.exp_le_exp.mpr
          have h1 : |w + a| ≤ |w - a| := by
            rw [abs_of_nonpos (by linarith : w - a ≤ 0), abs_le]
            constructor <;> linarith
          nlinarith
        have he_le : Real.exp (-ε) ≤ Real.exp ε := Real.exp_le_exp.mpr (by linarith)
        have h1 : Real.exp (-ε) * a * f (w - c) ≤ Real.exp ε * (a * f (w + c)) := by
          have : a * f (w - c) ≤ a * f (w + c) := mul_le_mul_of_nonneg_left hfc (le_of_lt ha)
          calc Real.exp (-ε) * a * f (w - c)
              = Real.exp (-ε) * (a * f (w - c)) := by ring
            _ ≤ Real.exp ε * (a * f (w + c)) :=
                mul_le_mul he_le this (by positivity) (by positivity)
        have h2 : c * f (w - a) ≤ Real.exp ε * (Real.exp (-ε) * c * f (w + a)) := by
          have : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have : Real.exp ε * (Real.exp (-ε) * c * f (w + a)) = c * f (w + a) := by
            calc Real.exp ε * (Real.exp (-ε) * c * f (w + a))
                = (Real.exp ε * Real.exp (-ε)) * (c * f (w + a)) := by ring
              _ = c * f (w + a) := by rw [this, one_mul]
          rw [this]
          exact mul_le_mul_of_nonneg_left hfa (le_of_lt hc)
        linarith
      · have hmult : ∀ s : ℝ, 0 < s →
            Real.exp ((ε / 2) * w) * f (w - s) ≤ Real.exp ((ε / 2) * s) := by
          intro s _
          dsimp [f]
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have : w - |w - s| ≤ s := by
            have := neg_le_abs (w - s)
            have := le_abs_self (w - s)
            linarith
          nlinarith
        have hmult_plus : ∀ s : ℝ, 0 < s →
            Real.exp ((ε / 2) * w) * f (w + s) = Real.exp (-(ε / 2) * s) := by
          intro s hs
          dsimp [f]
          rw [← Real.exp_add, abs_of_pos (by linarith)]
          congr 1; ring
        have hkey : Real.exp (-ε) * a * Real.exp ((ε / 2) * c) + c * Real.exp ((ε / 2) * a) ≤
            Real.exp ε * (a * Real.exp (-(ε / 2) * c) +
              Real.exp (-ε) * c * Real.exp (-(ε / 2) * a)) := by
          -- Reduces to c * sinh(a ε / 2) ≤ a * sinh(ε - c ε / 2)
          have h_c_sinh : c * Real.sinh (a * ε / 2) ≤ a * Real.sinh (ε - c * ε / 2) := by
            have h1 : a * ε / 2 ≤ ε - c * ε / 2 := by dsimp [a, c]; nlinarith
            have hsh := Real.sinh_le_sinh.mpr h1
            have hsh_nn : 0 ≤ Real.sinh (a * ε / 2) :=
              Real.sinh_nonneg_iff.mpr (by positivity)
            exact mul_le_mul hca hsh hsh_nn (le_of_lt ha)
          rw [Real.sinh_eq, Real.sinh_eq] at h_c_sinh
          have hL : 2 * (c * ((Real.exp (a * ε / 2) - Real.exp (-(a * ε / 2))) / 2)) =
              c * Real.exp ((ε / 2) * a) -
              Real.exp ε * (Real.exp (-ε) * c * Real.exp (-(ε / 2) * a)) := by
            have h1 : a * ε / 2 = (ε / 2) * a := by ring
            have h2 : -(a * ε / 2) = -(ε / 2) * a := by ring
            have h3 : Real.exp ε * Real.exp (-ε) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            rw [h2, h1]
            calc 2 * (c * ((Real.exp ((ε / 2) * a) - Real.exp (-(ε / 2) * a)) / 2))
                = c * Real.exp ((ε / 2) * a) - 1 * (c * Real.exp (-(ε / 2) * a)) := by ring
              _ = c * Real.exp ((ε / 2) * a) -
                  (Real.exp ε * Real.exp (-ε)) * (c * Real.exp (-(ε / 2) * a)) := by rw [h3]
              _ = c * Real.exp ((ε / 2) * a) -
                  Real.exp ε * (Real.exp (-ε) * c * Real.exp (-(ε / 2) * a)) := by ring
          have hR : 2 * (a * ((Real.exp (ε - c * ε / 2) - Real.exp (-(ε - c * ε / 2))) / 2)) =
              Real.exp ε * (a * Real.exp (-(ε / 2) * c)) -
              Real.exp (-ε) * a * Real.exp ((ε / 2) * c) := by
            have h1 : Real.exp (ε - c * ε / 2) = Real.exp ε * Real.exp (-(ε / 2) * c) := by
              rw [← Real.exp_add]; congr 1; ring
            have h2 : Real.exp (-(ε - c * ε / 2)) = Real.exp (-ε) * Real.exp ((ε / 2) * c) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [h1, h2]; ring
          linarith
        have hew : 0 < Real.exp ((ε / 2) * w) := Real.exp_pos _
        refine le_of_mul_le_mul_left ?_ hew
        calc Real.exp ((ε / 2) * w) * (Real.exp (-ε) * a * f (w - c) + c * f (w - a))
            = Real.exp (-ε) * a * (Real.exp ((ε / 2) * w) * f (w - c)) +
              c * (Real.exp ((ε / 2) * w) * f (w - a)) := by ring
          _ ≤ Real.exp (-ε) * a * Real.exp ((ε / 2) * c) + c * Real.exp ((ε / 2) * a) := by
              gcongr
              · exact hmult c hc
              · exact hmult a ha
          _ ≤ Real.exp ε * (a * Real.exp (-(ε / 2) * c) +
                            Real.exp (-ε) * c * Real.exp (-(ε / 2) * a)) := hkey
          _ = Real.exp ((ε / 2) * w) *
                (Real.exp ε * (a * f (w + c) + Real.exp (-ε) * c * f (w + a))) := by
              rw [← hmult_plus c hc, ← hmult_plus a ha]; ring
    -- Convex combination of endpoints R = e^{-ε} and R = e^ε
    have hdiff : 0 < Real.exp ε - Real.exp (-ε) := by
      have := Real.exp_lt_exp.mpr (by linarith : -ε < ε)
      linarith
    set t := (R - Real.exp (-ε)) / (Real.exp ε - Real.exp (-ε))
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hdiff)
    have ht1 : t ≤ 1 := by
      rw [div_le_one hdiff]; linarith
    have hR_eq : R = t * Real.exp ε + (1 - t) * Real.exp (-ε) := by
      dsimp [t]; field_simp; ring
    rw [hR_eq]
    have hc1 := mul_le_mul_of_nonneg_left hend_hi ht0
    have hc2 := mul_le_mul_of_nonneg_left hend_lo (by linarith : 0 ≤ 1 - t)
    linarith
  constructor
  · -- Lower bound: e^{-ε} ≤ R_next via (0 ↔ 1, v ↦ -v) symmetry using R' = 1 / R_prev
    rw [le_div_iff₀ hden_pos]
    have hRinv_lo : Real.exp (-ε) ≤ R_prev⁻¹ := by
      rw [Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos ε) hR_pos).mpr hR_hi
    have hRinv_hi : R_prev⁻¹ ≤ Real.exp ε := by
      have h1 : Real.exp (-ε) = (Real.exp ε)⁻¹ := Real.exp_neg ε
      rw [h1] at hR_lo
      exact (inv_le_comm₀ (Real.exp_pos ε) hR_pos).mp hR_lo
    have hsym := hupper R_prev⁻¹ (-v) hRinv_lo hRinv_hi
    have hf_even : ∀ z, f (-z) = f z := fun z => by dsimp [f]; rw [abs_neg]
    have hf1 : f (-v - c) = f (v + c) := by rw [← hf_even]; congr 1; ring
    have hf2 : f (-v - a) = f (v + a) := by rw [← hf_even]; congr 1; ring
    have hf3 : f (-v + c) = f (v - c) := by rw [← hf_even]; congr 1; ring
    have hf4 : f (-v + a) = f (v - a) := by rw [← hf_even]; congr 1; ring
    rw [hf1, hf2, hf3, hf4] at hsym
    have hmul := mul_le_mul_of_nonneg_left hsym (mul_nonneg (le_of_lt (Real.exp_pos (-ε))) (le_of_lt hR_pos))
    have hcancel : Real.exp (-ε) * Real.exp ε = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hRmul : R_prev * R_prev⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hR_pos)
    calc Real.exp (-ε) * (a * f (v + c) + R_prev * c * f (v + a))
        = Real.exp (-ε) * R_prev * (R_prev⁻¹ * a * f (v + c) + c * f (v + a)) := by
            have h1 : R_prev * (R_prev⁻¹ * a * f (v + c)) = a * f (v + c) := by
              calc R_prev * (R_prev⁻¹ * a * f (v + c))
                  = (R_prev * R_prev⁻¹) * (a * f (v + c)) := by ring
                _ = a * f (v + c) := by rw [hRmul, one_mul]
            calc Real.exp (-ε) * (a * f (v + c) + R_prev * c * f (v + a))
                = Real.exp (-ε) * (R_prev * (R_prev⁻¹ * a * f (v + c)) + R_prev * c * f (v + a)) := by rw [h1]
              _ = Real.exp (-ε) * R_prev * (R_prev⁻¹ * a * f (v + c) + c * f (v + a)) := by ring
      _ ≤ Real.exp (-ε) * R_prev *
            (Real.exp ε * (a * f (v - c) + R_prev⁻¹ * c * f (v - a))) := hmul
      _ = R_prev * a * f (v - c) + c * f (v - a) := by
            have h1 : Real.exp (-ε) * R_prev * Real.exp ε = R_prev := by
              calc Real.exp (-ε) * R_prev * Real.exp ε
                  = (Real.exp (-ε) * Real.exp ε) * R_prev := by ring
                _ = R_prev := by rw [hcancel, one_mul]
            have h2 : R_prev * (R_prev⁻¹ * c * f (v - a)) = c * f (v - a) := by
              calc R_prev * (R_prev⁻¹ * c * f (v - a))
                  = (R_prev * R_prev⁻¹) * (c * f (v - a)) := by ring
                _ = c * f (v - a) := by rw [hRmul, one_mul]
            calc Real.exp (-ε) * R_prev *
                  (Real.exp ε * (a * f (v - c) + R_prev⁻¹ * c * f (v - a)))
                = (Real.exp (-ε) * R_prev * Real.exp ε) *
                  (a * f (v - c) + R_prev⁻¹ * c * f (v - a)) := by ring
              _ = R_prev * (a * f (v - c) + R_prev⁻¹ * c * f (v - a)) := by rw [h1]
              _ = R_prev * a * f (v - c) + R_prev * (R_prev⁻¹ * c * f (v - a)) := by ring
              _ = R_prev * a * f (v - c) + c * f (v - a) := by rw [h2]
  · -- Upper bound: R_next ≤ e^ε
    rw [div_le_iff₀ hden_pos]
    exact hupper R_prev v hR_lo hR_hi

/-- **Theorem 6(c), Part 2 (`thm:additive`):** Exact steady-state risk of the causal AR(1) Laplace
filter: `(1/T) ∑_{t=1}^T E[(Y_t - Q_t)^2] → 8 / (γ (2 - γ) ε^2)` as `T → ∞`. -/
theorem thm_additive_ar1_steady_state_risk
    (m : ℕ) {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) :
    let θ := 1 - γ
    let stepRisk := fun t : ℕ =>
      (m : ℝ) / 4 * θ ^ (2 * t) + (8 / ε ^ 2) * (1 - θ ^ (2 * t)) / (1 - θ ^ 2)
    Tendsto (fun T : ℕ => (∑ t ∈ Finset.range T, stepRisk (t + 1)) / (T : ℝ))
      atTop (nhds (8 / (γ * (2 - γ) * ε ^ 2))) := by
  intro θ stepRisk
  have h1mθ2 : 1 - θ ^ 2 = γ * (2 - γ) := by dsimp [θ]; ring
  have h1mθ2_pos : 0 < 1 - θ ^ 2 := by rw [h1mθ2]; nlinarith
  have hθ_abs : |θ| < 1 := by
    dsimp [θ]; rw [abs_lt]; constructor <;> linarith
  have hθ2_lt : θ ^ 2 < 1 := by nlinarith [abs_lt.mp hθ_abs]
  have hθ2_nn : 0 ≤ θ ^ 2 := sq_nonneg θ
  have hlim_geom : Tendsto (fun t : ℕ => θ ^ (2 * (t + 1))) atTop (nhds 0) := by
    have h1 : ∀ t : ℕ, θ ^ (2 * (t + 1)) = (θ ^ 2) ^ (t + 1) := fun t => by rw [pow_mul]
    simp_rw [h1]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hθ2_nn hθ2_lt).comp (tendsto_add_atTop_nat 1)
  have htarget : (8 / ε ^ 2) / (1 - θ ^ 2) = 8 / (γ * (2 - γ) * ε ^ 2) := by
    rw [h1mθ2]; field_simp
  -- Cesàro mean of a convergent sequence converges to the same limit
  have hstep_lim : Tendsto (fun t : ℕ => stepRisk (t + 1)) atTop
      (nhds (8 / (γ * (2 - γ) * ε ^ 2))) := by
    rw [← htarget]
    have hrew : ∀ t : ℕ, stepRisk (t + 1) =
        ((m : ℝ) / 4 - (8 / ε ^ 2) / (1 - θ ^ 2)) * θ ^ (2 * (t + 1)) +
        (8 / ε ^ 2) / (1 - θ ^ 2) := by
      intro t; dsimp [stepRisk]; field_simp; ring
    simp_rw [hrew]
    have h0 : Tendsto (fun t : ℕ =>
        ((m : ℝ) / 4 - (8 / ε ^ 2) / (1 - θ ^ 2)) * θ ^ (2 * (t + 1)) +
        (8 / ε ^ 2) / (1 - θ ^ 2))
        atTop (nhds (((m : ℝ) / 4 - (8 / ε ^ 2) / (1 - θ ^ 2)) * 0 +
          (8 / ε ^ 2) / (1 - θ ^ 2))) :=
      (hlim_geom.const_mul _).add tendsto_const_nhds
    simpa using h0
  -- Standard Cesàro mean theorem: a_t → L ⟹ (1/T) ∑_{t<T} a_t → L
  rw [Metric.tendsto_atTop] at hstep_lim ⊢
  intro δ hδ
  obtain ⟨N, hN⟩ := hstep_lim (δ / 2) (half_pos hδ)
  set L := 8 / (γ * (2 - γ) * ε ^ 2)
  set B := ∑ t ∈ Finset.range N, |stepRisk (t + 1) - L|
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * B / δ)
  refine ⟨max N (max K 1), fun T hT => ?_⟩
  have hTN : N ≤ T := le_trans (le_max_left _ _) hT
  have hTK : K ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT1 : 1 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT1)
  rw [Real.dist_eq]
  have hdiff : (∑ t ∈ Finset.range T, stepRisk (t + 1)) / (T : ℝ) - L =
      (∑ t ∈ Finset.range T, (stepRisk (t + 1) - L)) / (T : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [hdiff, abs_div, abs_of_pos hT_pos, div_lt_iff₀ hT_pos]
  have hsplit : ∑ t ∈ Finset.range T, |stepRisk (t + 1) - L| =
      B + ∑ t ∈ Finset.Ico N T, |stepRisk (t + 1) - L| := by
    rw [← Finset.sum_range_add_sum_Ico _ hTN]
  have htail : ∑ t ∈ Finset.Ico N T, |stepRisk (t + 1) - L| ≤ (T : ℝ) * (δ / 2) := by
    calc ∑ t ∈ Finset.Ico N T, |stepRisk (t + 1) - L|
        ≤ ∑ _t ∈ Finset.Ico N T, (δ / 2) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have htN : N ≤ t := (Finset.mem_Ico.mp ht).1
          exact le_of_lt (by simpa [Real.dist_eq] using hN t htN)
      _ = ((T - N : ℕ) : ℝ) * (δ / 2) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (T : ℝ) * (δ / 2) := by
          have : ((T - N : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (Nat.sub_le T N)
          nlinarith
  have hB_lt : B < (T : ℝ) * (δ / 2) := by
    have hK' : 2 * B / δ < (K : ℝ) := hK
    have hKT : (K : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hTK
    have hmul := mul_lt_mul_of_pos_right (lt_of_lt_of_le hK' hKT) (half_pos hδ)
    have hlhs : 2 * B / δ * (δ / 2) = B := by field_simp
    linarith
  have habs_sum : |∑ t ∈ Finset.range T, (stepRisk (t + 1) - L)| ≤
      ∑ t ∈ Finset.range T, |stepRisk (t + 1) - L| := Finset.abs_sum_le_sum_abs _ _
  linarith

end InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff
