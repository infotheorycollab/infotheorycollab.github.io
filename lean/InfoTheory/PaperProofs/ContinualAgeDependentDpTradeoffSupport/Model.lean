import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Condexp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.LiminfLimsup

/-!
# Core Model Definitions for Continual Age-Dependent Differential Privacy

Defines finite-state stationary Markov chains `(P, π)`, the binary Markov(`γ/2`) specialization,
causal mechanisms via measurable Markov kernels, single-snapshot / fresh-or-hold / symmetric
count-only fresh-or-hold subclasses, history-conditioned `(ε, δ)`-age-dependent DP, hockey-stick
divergence `H_{e^ε}`, and long-run Bayes squared risk quantities `D_m`, `D_m_gen`, `D_m_stat`,
`S_m`, `S_m_fresh`, and `S_m_sym_fresh`.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

namespace InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff

/-! ### 1. Finite-State Stationary Markov Chains -/

/-- A stationary finite-state Markov chain `(P, π)` with strictly positive stationary distribution
`π(x) > 0` on a finite state space `S`. -/
structure MarkovChain (S : Type*) [Fintype S] [DecidableEq S] where
  P : S → S → ℝ
  π : S → ℝ
  P_nonneg : ∀ x y, 0 ≤ P x y
  P_sum_one : ∀ x, ∑ y, P x y = 1
  π_pos : ∀ x, 0 < π x
  π_sum_one : ∑ x, π x = 1
  stationary : ∀ y, ∑ x, π x * P x y = π y

namespace MarkovChain

variable {S : Type*} [Fintype S] [DecidableEq S]

lemma π_nonneg (mc : MarkovChain S) (x : S) : 0 ≤ mc.π x :=
  le_of_lt (mc.π_pos x)

lemma π_le_one (mc : MarkovChain S) (x : S) : mc.π x ≤ 1 := by
  have h := Finset.single_le_sum (fun y _ => mc.π_nonneg y) (Finset.mem_univ x)
  linarith [mc.π_sum_one]

lemma P_le_one (mc : MarkovChain S) (x y : S) : mc.P x y ≤ 1 := by
  have h := Finset.single_le_sum (fun z _ => mc.P_nonneg x z) (Finset.mem_univ y)
  linarith [mc.P_sum_one x]

/-- Minimum stationary probability `π_min = min_{x ∈ S} π(x)` (for nonempty `S`). -/
noncomputable def piMin [Nonempty S] (mc : MarkovChain S) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty mc.π

lemma piMin_pos [Nonempty S] (mc : MarkovChain S) : 0 < mc.piMin := by
  rw [piMin, Finset.lt_inf'_iff]
  intro x _
  exact mc.π_pos x

lemma piMin_le [Nonempty S] (mc : MarkovChain S) (x : S) : mc.piMin ≤ mc.π x :=
  Finset.inf'_le mc.π (Finset.mem_univ x)

/-- Stationary mean `E_π[f]`. -/
def mean (mc : MarkovChain S) (f : S → ℝ) : ℝ :=
  ∑ x, mc.π x * f x

/-- Stationary variance `Var_π(f)`. -/
def variance (mc : MarkovChain S) (f : S → ℝ) : ℝ :=
  ∑ x, mc.π x * (f x - mc.mean f) ^ 2

lemma variance_nonneg (mc : MarkovChain S) (f : S → ℝ) : 0 ≤ mc.variance f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (mc.π_nonneg x) (sq_nonneg _)

/-- Query range `Δ_f = max f - min f`. -/
noncomputable def queryRange [Nonempty S] (f : S → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f - Finset.univ.inf' Finset.univ_nonempty f

omit [DecidableEq S] in
lemma queryRange_nonneg [Nonempty S] (f : S → ℝ) : 0 ≤ queryRange f := by
  unfold queryRange
  obtain ⟨x⟩ := ‹Nonempty S›
  have h1 : Finset.univ.inf' Finset.univ_nonempty f ≤ f x := Finset.inf'_le f (Finset.mem_univ x)
  have h2 : f x ≤ Finset.univ.sup' Finset.univ_nonempty f := Finset.le_sup' f (Finset.mem_univ x)
  linarith

omit [DecidableEq S] in
lemma abs_sub_le_queryRange [Nonempty S] (f : S → ℝ) (x y : S) :
    |f x - f y| ≤ queryRange f := by
  unfold queryRange
  have hx1 := Finset.inf'_le f (Finset.mem_univ x)
  have hx2 := Finset.le_sup' f (Finset.mem_univ x)
  have hy1 := Finset.inf'_le f (Finset.mem_univ y)
  have hy2 := Finset.le_sup' f (Finset.mem_univ y)
  rw [abs_le]
  constructor <;> linarith

/-- Probability of a single-user trajectory `x : Fin (T + 1) → S` under `(P, π)`. -/
def trajProb (mc : MarkovChain S) (T : ℕ) (x : Fin (T + 1) → S) : ℝ :=
  mc.π (x 0) * ∏ t : Fin T, mc.P (x t.castSucc) (x t.succ)

lemma trajProb_nonneg (mc : MarkovChain S) (T : ℕ) (x : Fin (T + 1) → S) :
    0 ≤ mc.trajProb T x :=
  mul_nonneg (mc.π_nonneg _) (Finset.prod_nonneg fun _ _ => mc.P_nonneg _ _)

lemma sum_trajProb_eq_one (mc : MarkovChain S) :
    ∀ T : ℕ, ∑ x : Fin (T + 1) → S, mc.trajProb T x = 1 := by
  intro T
  induction T with
  | zero =>
    have h : ∑ x : Fin 1 → S, mc.trajProb 0 x = ∑ s : S, mc.π s := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _ _ fun x => ?_
      simp [trajProb]
    rw [h, mc.π_sum_one]
  | succ T ih =>
    let heq : (Fin (T + 2) → S) ≃ (Fin (T + 1) → S) × S :=
      { toFun := fun x => (fun i => x i.castSucc, x (Fin.last (T + 1)))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun x => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · exact Fin.snoc_last _ _
          · exact Fin.snoc_castSucc _ _ j
        right_inv := fun p => by
          ext i
          · simp [Fin.snoc_castSucc]
          · simp [Fin.snoc_last] }
    rw [Fintype.sum_equiv heq _ (fun p => mc.trajProb T p.1 * mc.P (p.1 (Fin.last T)) p.2) ?_]
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, mc.P_sum_one, mul_one]
      exact ih
    · intro x
      dsimp only [heq, Equiv.coe_fn_mk, trajProb]
      rw [Fin.prod_univ_castSucc, ← mul_assoc]
      rfl

/-- Marginal of `trajProb` at the final time `Fin.last T` equals `π b`. -/
lemma sum_trajProb_last (mc : MarkovChain S) :
    ∀ (T : ℕ) (b : S),
      ∑ x : Fin (T + 1) → S, (if x (Fin.last T) = b then mc.trajProb T x else 0) = mc.π b := by
  intro T
  induction T with
  | zero =>
    intro b
    have h : ∑ x : Fin 1 → S, (if x (Fin.last 0) = b then mc.trajProb 0 x else 0) =
        ∑ s : S, (if s = b then mc.π s else 0) := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _ _ fun x => ?_
      simp [trajProb, Fin.last]
    rw [h, Finset.sum_ite_eq' Finset.univ b mc.π]
    simp
  | succ T ih =>
    intro b
    let heq : (Fin (T + 2) → S) ≃ (Fin (T + 1) → S) × S :=
      { toFun := fun x => (fun i => x i.castSucc, x (Fin.last (T + 1)))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun x => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · exact Fin.snoc_last _ _
          · exact Fin.snoc_castSucc _ _ j
        right_inv := fun p => by
          ext i
          · simp [Fin.snoc_castSucc]
          · simp [Fin.snoc_last] }
    rw [Fintype.sum_equiv heq _
      (fun p => if p.2 = b then mc.trajProb T p.1 * mc.P (p.1 (Fin.last T)) p.2 else 0) ?_]
    · rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_ite_eq' Finset.univ b, Finset.mem_univ, ite_true]
      have hgroup : ∑ x : Fin (T + 1) → S, mc.trajProb T x * mc.P (x (Fin.last T)) b =
          ∑ a : S, (∑ x : Fin (T + 1) → S, if x (Fin.last T) = a then mc.trajProb T x else 0) *
            mc.P a b := by
        simp_rw [Finset.sum_mul, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_ite_eq Finset.univ (x (Fin.last T))]
        simp
      rw [hgroup]
      simp_rw [ih]
      exact mc.stationary b
    · intro x
      dsimp only [heq, Equiv.coe_fn_mk, trajProb]
      rw [Fin.prod_univ_castSucc]
      split_ifs
      · rw [← mul_assoc]; rfl
      · rfl

/-- Multi-user trajectory probability for `m` independent copies of `(P, π)`. -/
def popTrajProb (mc : MarkovChain S) (m T : ℕ) (X : Fin m → Fin (T + 1) → S) : ℝ :=
  ∏ i : Fin m, mc.trajProb T (X i)

lemma popTrajProb_nonneg (mc : MarkovChain S) (m T : ℕ) (X : Fin m → Fin (T + 1) → S) :
    0 ≤ mc.popTrajProb m T X :=
  Finset.prod_nonneg fun i _ => mc.trajProb_nonneg T (X i)

lemma sum_popTrajProb_eq_one (mc : MarkovChain S) (m T : ℕ) :
    ∑ X : Fin m → Fin (T + 1) → S, mc.popTrajProb m T X = 1 := by
  unfold popTrajProb
  rw [← Fintype.prod_sum]
  simp [mc.sum_trajProb_eq_one T]

end MarkovChain

/-! ### 2. Binary Markov(`γ/2`) Chain and Standard Notation -/

/-- The primary binary stationary Markov chain on `Bool` with flip probability `γ / 2`. -/
noncomputable def binaryChain (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : MarkovChain Bool where
  P b b' := if b = b' then 1 - γ / 2 else γ / 2
  π _ := 1 / 2
  P_nonneg b b' := by split_ifs <;> linarith
  P_sum_one b := by cases b <;> simp <;> ring
  π_pos _ := by norm_num
  π_sum_one := by norm_num
  stationary b := by cases b <;> (simp; ring)

/-- Indicator `Bool → ℝ` mapping `true ↦ 1`, `false ↦ 0`. -/
def boolToReal (b : Bool) : ℝ := if b then 1 else 0

/-- Active count `Q_t = ∑_{i=1}^m f(X_i(t))`. -/
def popQuery {S : Type*} {m T : ℕ} (f : S → ℝ) (X : Fin m → Fin (T + 1) → S)
    (t : Fin (T + 1)) : ℝ :=
  ∑ i : Fin m, f (X i t)

/-- Binary active count `Q_t = ∑_{i=1}^m X_i(t)`. -/
def binaryCount {m T : ℕ} (X : Fin m → Fin (T + 1) → Bool) (t : Fin (T + 1)) : ℝ :=
  popQuery boolToReal X t

/-- `v_h = (1 - (1 - γ)^(2h)) / 4`. -/
noncomputable def vH (γ : ℝ) (h : ℕ) : ℝ :=
  (1 - (1 - γ) ^ (2 * h)) / 4

/-- `log_+(x) = max(0, log x)`. -/
noncomputable def logPlus (x : ℝ) : ℝ :=
  max 0 (Real.log x)

/-! ### 3. Causal Mechanisms and Transcript Kernels -/

/-- Restrict a population trajectory `X : Fin m → Fin (T + 1) → S` to times `0, ..., k`. -/
def restrictTraj {S : Type*} {m T : ℕ} (k : ℕ) (hk : k ≤ T)
    (X : Fin m → Fin (T + 1) → S) : Fin m → Fin (k + 1) → S :=
  fun i s => X i ⟨s.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ s.2) hk)⟩

/-- Replace user `i`'s trajectory in `h : Fin m → Fin (k + 1) → S` by `x_i`. -/
def updateUser {S : Type*} {m k : ℕ} (i : Fin m) (x_i : Fin (k + 1) → S)
    (h : Fin m → Fin (k + 1) → S) : Fin m → Fin (k + 1) → S :=
  Function.update h i x_i

/-- A causal mechanism for `m` users over horizon `T` on state space `S` is a sequence of
measurable Markov kernels `K_t(· | X(0:t+1), Y_{1:t})` for `t : Fin T`. -/
structure CausalMechanism (S : Type*) [MeasurableSpace S] (m T : ℕ) where
  K : (t : Fin T) → Kernel ((Fin m → Fin (t.1 + 2) → S) × (Fin t.1 → ℝ)) ℝ
  isMarkov : ∀ t : Fin T, IsMarkovKernel (K t)

namespace CausalMechanism

variable {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S] {m T : ℕ}

instance (M : CausalMechanism S m T) (t : Fin T) : IsMarkovKernel (M.K t) :=
  M.isMarkov t

/-- Append a new scalar release `y` to a transcript prefix `y_prev : Fin k → ℝ`. -/
def snocReal {k : ℕ} (p : (Fin k → ℝ) × ℝ) : Fin (k + 1) → ℝ :=
  Fin.snoc p.1 p.2

lemma measurable_snocReal {k : ℕ} : Measurable (@snocReal k) := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [snocReal] using measurable_snd
  · simp only [snocReal, Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

omit [DiscreteMeasurableSpace S] in
lemma measurable_restrictTraj {k : ℕ} (hk : k ≤ T) :
    Measurable (@restrictTraj S m T k hk) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun s => ?_
  exact (measurable_pi_apply _).comp (measurable_pi_apply i)

/-- Prefix transcript kernel `P(Y_{1:k} ∈ · | X(0:k))` for `k ≤ T`. -/
noncomputable def prefixKernel (M : CausalMechanism S m T) :
    (k : ℕ) → (hk : k ≤ T) → Kernel (Fin m → Fin (k + 1) → S) (Fin k → ℝ)
  | 0, _ => Kernel.deterministic (fun _ => Fin.elim0) measurable_const
  | k + 1, hk =>
    let prev : Kernel (Fin m → Fin (k + 2) → S) (Fin k → ℝ) :=
      (prefixKernel M k (Nat.le_of_succ_le hk)).comap
        (restrictTraj k (Nat.le_succ k)) (measurable_restrictTraj (Nat.le_succ k))
    let step : Kernel ((Fin m → Fin (k + 2) → S) × (Fin k → ℝ)) ℝ :=
      M.K ⟨k, hk⟩
    (prev ⊗ₖ step).map snocReal

instance prefixKernel_isMarkov (M : CausalMechanism S m T) :
    ∀ (k : ℕ) (hk : k ≤ T), IsMarkovKernel (M.prefixKernel k hk)
  | 0, _ => by unfold prefixKernel; infer_instance
  | k + 1, hk => by
    unfold prefixKernel
    have := prefixKernel_isMarkov M k (Nat.le_of_succ_le hk)
    have := M.isMarkov ⟨k, hk⟩
    exact Kernel.IsMarkovKernel.map _ measurable_snocReal

/-- Full horizon transcript kernel `P(Y_{1:T} ∈ · | X(0:T))`. -/
noncomputable def transcriptKernel (M : CausalMechanism S m T) :
    Kernel (Fin m → Fin (T + 1) → S) (Fin T → ℝ) :=
  M.prefixKernel T le_rfl

instance transcriptKernel_isMarkov (M : CausalMechanism S m T) :
    IsMarkovKernel M.transcriptKernel :=
  M.prefixKernel_isMarkov T le_rfl

/-- Conditional distribution of `Y_{1:t+1}` given `X_i(t+1) = b` and `X_{-i}(0:t+1) = h`. -/
noncomputable def condLaw [Fintype S] [DecidableEq S]
    (mc : MarkovChain S) (M : CausalMechanism S m T)
    (t : Fin T) (i : Fin m) (h : Fin m → Fin (t.1 + 2) → S) (b : S) :
    Measure (Fin (t.1 + 1) → ℝ) :=
  ∑ x_i : Fin (t.1 + 2) → S,
    if x_i (Fin.last (t.1 + 1)) = b then
      ENNReal.ofReal (mc.trajProb (t.1 + 1) x_i / mc.π b) •
        M.prefixKernel (t.1 + 1) t.2 (updateUser i x_i h)
    else 0

lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma condLaw_univ [Fintype S] [DecidableEq S]
    (mc : MarkovChain S) (M : CausalMechanism S m T)
    (t : Fin T) (i : Fin m) (h : Fin m → Fin (t.1 + 2) → S) (b : S) :
    M.condLaw mc t i h b Set.univ = 1 := by
  unfold condLaw
  rw [measure_finset_sum_apply]
  have hterm : ∀ x_i : Fin (t.1 + 2) → S,
      (if x_i (Fin.last (t.1 + 1)) = b then
        ENNReal.ofReal (mc.trajProb (t.1 + 1) x_i / mc.π b) •
          M.prefixKernel (t.1 + 1) t.2 (updateUser i x_i h)
      else 0) Set.univ =
      ENNReal.ofReal (if x_i (Fin.last (t.1 + 1)) = b then
        mc.trajProb (t.1 + 1) x_i / mc.π b else 0) := by
    intro x_i
    split_ifs with hx
    · simp [measure_univ]
    · simp
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · have hsum : ∑ x_i : Fin (t.1 + 2) → S,
        (if x_i (Fin.last (t.1 + 1)) = b then mc.trajProb (t.1 + 1) x_i / mc.π b else 0) =
        (∑ x_i : Fin (t.1 + 2) → S,
          if x_i (Fin.last (t.1 + 1)) = b then mc.trajProb (t.1 + 1) x_i else 0) / mc.π b := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x_i _ => ?_
      split_ifs <;> simp
    rw [hsum, mc.sum_trajProb_last (t.1 + 1) b, div_self (ne_of_gt (mc.π_pos b)), ENNReal.ofReal_one]
  · intro x_i _
    split_ifs
    · exact div_nonneg (mc.trajProb_nonneg _ _) (mc.π_nonneg _)
    · exact le_rfl

instance condLaw_isProbabilityMeasure [Fintype S] [DecidableEq S]
    (mc : MarkovChain S) (M : CausalMechanism S m T)
    (t : Fin T) (i : Fin m) (h : Fin m → Fin (t.1 + 2) → S) (b : S) :
    IsProbabilityMeasure (M.condLaw mc t i h b) :=
  ⟨M.condLaw_univ mc t i h b⟩

end CausalMechanism

/-! ### 4. Hockey-Stick Divergence and History-Conditioned `(ε, δ)`-Age-Dependent DP -/

/-- Hockey-stick divergence `H_E(μ ‖ ν) = sup_{B measurable} (μ(B) - E · ν(B))` for probability
measures `μ, ν`. -/
noncomputable def hockeyStick {α : Type*} [MeasurableSpace α]
    (E : ℝ) (μ ν : Measure α) : ℝ :=
  sSup { r : ℝ | ∃ B : Set α, MeasurableSet B ∧ r = (μ B).toReal - E * (ν B).toReal }

lemma hockeyStick_nonneg {α : Type*} [MeasurableSpace α]
    (E : ℝ) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    0 ≤ hockeyStick E μ ν := by
  unfold hockeyStick
  refine le_csSup ?_ ⟨∅, MeasurableSet.empty, by simp⟩
  refine ⟨(μ Set.univ).toReal + |E| * (ν Set.univ).toReal, ?_⟩
  rintro r ⟨B, _, rfl⟩
  have h1 : (μ B).toReal ≤ (μ Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (Set.subset_univ B))
  have h2 : -(E * (ν B).toReal) ≤ |E| * (ν Set.univ).toReal := by
    have hν0 : 0 ≤ (ν B).toReal := ENNReal.toReal_nonneg
    have hν1 : (ν B).toReal ≤ (ν Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top ν Set.univ) (measure_mono (Set.subset_univ B))
    calc -(E * (ν B).toReal) ≤ |E| * (ν B).toReal := by
            have := neg_le_abs E
            nlinarith
      _ ≤ |E| * (ν Set.univ).toReal := mul_le_mul_of_nonneg_left hν1 (abs_nonneg E)
  linarith

lemma hockeyStick_le_iff {α : Type*} [MeasurableSpace α]
    (E δ : ℝ) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hockeyStick E μ ν ≤ δ ↔
      ∀ B : Set α, MeasurableSet B → (μ B).toReal ≤ E * (ν B).toReal + δ := by
  unfold hockeyStick
  have hne : { r : ℝ | ∃ B : Set α, MeasurableSet B ∧ r = (μ B).toReal - E * (ν B).toReal }.Nonempty :=
    ⟨0, ∅, MeasurableSet.empty, by simp⟩
  have hbdd : BddAbove { r : ℝ | ∃ B : Set α, MeasurableSet B ∧ r = (μ B).toReal - E * (ν B).toReal } := by
    refine ⟨(μ Set.univ).toReal + |E| * (ν Set.univ).toReal, ?_⟩
    rintro r ⟨B, _, rfl⟩
    have h1 : (μ B).toReal ≤ (μ Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (Set.subset_univ B))
    have hν0 : 0 ≤ (ν B).toReal := ENNReal.toReal_nonneg
    have hν1 : (ν B).toReal ≤ (ν Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top ν Set.univ) (measure_mono (Set.subset_univ B))
    have h2 : -(E * (ν B).toReal) ≤ |E| * (ν Set.univ).toReal := by
      calc -(E * (ν B).toReal) ≤ |E| * (ν B).toReal := by have := neg_le_abs E; nlinarith
        _ ≤ |E| * (ν Set.univ).toReal := mul_le_mul_of_nonneg_left hν1 (abs_nonneg E)
    linarith
  rw [csSup_le_iff hbdd hne]
  constructor
  · intro h B hB
    have h' := h _ ⟨B, hB, rfl⟩
    linarith
  · rintro h r ⟨B, hB, rfl⟩
    have h' := h B hB
    linarith

/-- Data processing inequality for `hockeyStick` under measurable maps. -/
lemma hockeyStick_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (E : ℝ) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : α → β} (hg : Measurable g) :
    hockeyStick E (μ.map g) (ν.map g) ≤ hockeyStick E μ ν := by
  have : IsFiniteMeasure (μ.map g) := Measure.isFiniteMeasure_map μ g
  have : IsFiniteMeasure (ν.map g) := Measure.isFiniteMeasure_map ν g
  rw [hockeyStick_le_iff]
  intro B hB
  rw [Measure.map_apply hg hB, Measure.map_apply hg hB]
  have hle := (hockeyStick_le_iff E (hockeyStick E μ ν) μ ν).mp le_rfl (g ⁻¹' B) (hg hB)
  exact hle

/-- History-conditioned `(ε, δ)`-age-dependent differential privacy (eq. (1) of `main.tex`). -/
def SatisfiesADP {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (mc : MarkovChain S) {m T : ℕ} (M : CausalMechanism S m T) (ε δ : ℝ) : Prop :=
  ∀ (t : Fin T) (i : Fin m) (h : Fin m → Fin (t.1 + 2) → S),
    (∀ j : Fin m, j ≠ i → 0 < mc.trajProb (t.1 + 1) (h j)) →
    ∀ (b b' : S) (B : Set (Fin (t.1 + 1) → ℝ)), MeasurableSet B →
      (M.condLaw mc t i h b B).toReal ≤
        Real.exp ε * (M.condLaw mc t i h b' B).toReal + δ

lemma satisfiesADP_iff_hockeyStick {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (mc : MarkovChain S) {m T : ℕ} (M : CausalMechanism S m T) (ε δ : ℝ) :
    SatisfiesADP mc M ε δ ↔
      ∀ (t : Fin T) (i : Fin m) (h : Fin m → Fin (t.1 + 2) → S),
        (∀ j : Fin m, j ≠ i → 0 < mc.trajProb (t.1 + 1) (h j)) →
        ∀ (b b' : S),
          hockeyStick (Real.exp ε) (M.condLaw mc t i h b) (M.condLaw mc t i h b') ≤ δ := by
  constructor
  · intro hADP t i h hh b b'
    rw [hockeyStick_le_iff]
    exact hADP t i h hh b b'
  · intro hHS t i h hh b b' B hB
    exact (hockeyStick_le_iff _ _ _ _).mp (hHS t i h hh b b') B hB

/-! ### 5. Single-Snapshot Subclasses -/

/-- General adaptive single-snapshot mechanism: at each step `t`, chooses `s_t ∈ {0, ..., t+1}`
measurably from `Y_{1:t}` and releases via `K_snap(· | X(s_t), Y_{1:t})`. -/
def IsSingleSnapshot {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {m T : ℕ} (M : CausalMechanism S m T) : Prop :=
  ∀ t : Fin T,
    ∃ (s : (Fin t.1 → ℝ) → Fin (t.1 + 2))
      (K_snap : Kernel ((Fin m → S) × (Fin t.1 → ℝ)) ℝ),
      Measurable s ∧ IsMarkovKernel K_snap ∧
      ∀ (X : Fin m → Fin (t.1 + 2) → S) (y : Fin t.1 → ℝ),
        M.K t (X, y) = K_snap (fun i => X i (s y), y)

/-- Fresh-or-hold mechanism: at each step `t`, measurably from `Y_{1:t}`, either queries `X(t+1)`
or holds/post-processes `Y_{1:t}` without accessing `X`. -/
def IsFreshOrHold {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {m T : ℕ} (M : CausalMechanism S m T) : Prop :=
  ∀ t : Fin T,
    ∃ (isFresh : (Fin t.1 → ℝ) → Bool)
      (K_fresh : Kernel ((Fin m → S) × (Fin t.1 → ℝ)) ℝ)
      (K_hold : Kernel (Fin t.1 → ℝ) ℝ),
      Measurable isFresh ∧ IsMarkovKernel K_fresh ∧ IsMarkovKernel K_hold ∧
      ∀ (X : Fin m → Fin (t.1 + 2) → S) (y : Fin t.1 → ℝ),
        M.K t (X, y) =
          if isFresh y then K_fresh (fun i => X i (Fin.last (t.1 + 1)), y) else K_hold y

/-- Active-user count of a binary vector `x : Fin m → Bool`. -/
def countBool {m : ℕ} (x : Fin m → Bool) : Fin (m + 1) :=
  ⟨(Finset.univ.filter fun i => x i = true).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩

/-- Symmetric (count-only) fresh-or-hold mechanism on binary users. -/
def IsSymmetricFreshOrHold {m T : ℕ} (M : CausalMechanism Bool m T) : Prop :=
  ∀ t : Fin T,
    ∃ (isFresh : (Fin t.1 → ℝ) → Bool)
      (K_cnt : Kernel (Fin (m + 1) × (Fin t.1 → ℝ)) ℝ)
      (K_hold : Kernel (Fin t.1 → ℝ) ℝ),
      Measurable isFresh ∧ IsMarkovKernel K_cnt ∧ IsMarkovKernel K_hold ∧
      ∀ (X : Fin m → Fin (t.1 + 2) → Bool) (y : Fin t.1 → ℝ),
        M.K t (X, y) =
          if isFresh y then K_cnt (countBool (fun i => X i (Fin.last (t.1 + 1))), y)
          else K_hold y

lemma IsSymmetricFreshOrHold.toFreshOrHold {m T : ℕ} {M : CausalMechanism Bool m T}
    (h : IsSymmetricFreshOrHold M) : IsFreshOrHold M := by
  intro t
  obtain ⟨isFresh, K_cnt, K_hold, hf, hKc, hKh, hEq⟩ := h t
  have hcount : Measurable (fun p : (Fin m → Bool) × (Fin t.1 → ℝ) => countBool p.1) :=
    (measurable_of_countable countBool).comp measurable_fst
  refine ⟨isFresh,
    K_cnt.comap (fun p => (countBool p.1, p.2)) (Measurable.prodMk hcount measurable_snd),
    K_hold, hf, inferInstance, hKh, fun X y => ?_⟩
  simpa [Kernel.comap_apply] using hEq X y

lemma IsFreshOrHold.toSingleSnapshot {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {m T : ℕ} {M : CausalMechanism S m T}
    (h : IsFreshOrHold M) : IsSingleSnapshot M := by
  intro t
  obtain ⟨isFresh, K_fresh, K_hold, hf, hKf, hKh, hEq⟩ := h t
  let hHold : Kernel ((Fin m → S) × (Fin t.1 → ℝ)) ℝ :=
    K_hold.comap Prod.snd measurable_snd
  have hs : MeasurableSet {p : (Fin m → S) × (Fin t.1 → ℝ) | isFresh p.2 = true} :=
    (hf.comp measurable_snd) (measurableSet_singleton true)
  let K_snap : Kernel ((Fin m → S) × (Fin t.1 → ℝ)) ℝ :=
    Kernel.piecewise (hs := hs) K_fresh hHold
  refine ⟨fun _ => Fin.last (t.1 + 1), K_snap, measurable_const, inferInstance, fun X y => ?_⟩
  simp only [K_snap, Kernel.piecewise_apply, Set.mem_ofPred_eq, hHold, Kernel.comap_apply]
  exact hEq X y

/-! ### 6. Long-Run Bayes Squared Risk and Optimal Risk Quantities -/

/-- Step-`t` expected squared error `E[(Y_t - Q_t)^2]` in `ℝ≥0∞`. -/
noncomputable def stepMSE {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (mc : MarkovChain S) (f : S → ℝ) {m T : ℕ} (M : CausalMechanism S m T) (t : Fin T) : ℝ≥0∞ :=
  ∑ X : Fin m → Fin (T + 1) → S,
    ENNReal.ofReal (mc.popTrajProb m T X) *
      ∫⁻ Y, ENNReal.ofReal ((Y t - popQuery f X t.succ) ^ 2) ∂(M.transcriptKernel X)

/-- Time-averaged Bayes squared risk `(1/T) ∑_{t=1}^T E[(Y_t - Q_t)^2]` in `ℝ≥0∞`. -/
noncomputable def avgRiskENNReal {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (mc : MarkovChain S) (f : S → ℝ) {m T : ℕ} (M : CausalMechanism S m T) : ℝ≥0∞ :=
  (∑ t : Fin T, stepMSE mc f M t) / (T : ℝ≥0∞)

/-- Horizon-`T` infimum risk over a mechanism class `C` satisfying `(ε, δ)`-ADP. -/
noncomputable def horizonInfRisk {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (mc : MarkovChain S) (f : S → ℝ) (m T : ℕ) (ε δ : ℝ)
    (C : CausalMechanism S m T → Prop) : ℝ≥0∞ :=
  ⨅ (M : CausalMechanism S m T) (_ : SatisfiesADP mc M ε δ) (_ : C M), avgRiskENNReal mc f M

/-- Optimal long-run Bayes squared risk `D_m(ε, δ, P, f)` (eq. (2) of `main.tex`). -/
noncomputable def D_m_gen {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (mc : MarkovChain S) (f : S → ℝ) (m : ℕ) (ε δ : ℝ) : ℝ :=
  (Filter.liminf (fun T : ℕ => horizonInfRisk mc f m (T + 1) ε δ (fun _ => True)) atTop).toReal

/-- Optimal long-run Bayes squared risk `D_m(ε, δ, γ)` in the binary model. -/
noncomputable def D_m (m : ℕ) (ε δ γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : ℝ :=
  D_m_gen (binaryChain γ hγ0 hγ1) boolToReal m ε δ

/-- Optimal static single-release Bayes squared risk `D_m^{stat}(ε, δ)` in the binary model.
Equivalent to `T = 1` with `γ = 1` (i.i.d. `Bern(1/2)`). -/
noncomputable def D_m_stat (m : ℕ) (ε δ : ℝ) : ℝ :=
  (horizonInfRisk (binaryChain 1 one_pos le_rfl) boolToReal m 1 ε δ (fun _ => True)).toReal

/-- Optimal general single-snapshot risk `S_m(ε, δ, γ)` in the binary model. -/
noncomputable def S_m (m : ℕ) (ε δ γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : ℝ :=
  (Filter.liminf
    (fun T : ℕ => horizonInfRisk (binaryChain γ hγ0 hγ1) boolToReal m (T + 1) ε δ IsSingleSnapshot)
    atTop).toReal

/-- Optimal fresh-or-hold risk `S_m^{fresh}(ε, δ, γ)` in the binary model. -/
noncomputable def S_m_fresh (m : ℕ) (ε δ γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : ℝ :=
  (Filter.liminf
    (fun T : ℕ => horizonInfRisk (binaryChain γ hγ0 hγ1) boolToReal m (T + 1) ε δ IsFreshOrHold)
    atTop).toReal

/-- Optimal symmetric (count-only) fresh-or-hold risk `S_m^{sym-fresh}(ε, δ, γ)`. -/
noncomputable def S_m_sym_fresh (m : ℕ) (ε δ γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : ℝ :=
  (Filter.liminf
    (fun T : ℕ =>
      horizonInfRisk (binaryChain γ hγ0 hγ1) boolToReal m (T + 1) ε δ IsSymmetricFreshOrHold)
    atTop).toReal

/-- The trivial zero mechanism releasing `Y_t = 0` deterministically at every step. -/
noncomputable def zeroMechanism (S : Type*) [MeasurableSpace S] (m T : ℕ) :
    CausalMechanism S m T where
  K _ := Kernel.deterministic (fun _ => (0 : ℝ)) measurable_const
  isMarkov _ := inferInstance

lemma zeroMechanism_satisfiesADP {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (mc : MarkovChain S) (m T : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    SatisfiesADP mc (zeroMechanism S m T) ε δ := by
  intro t i h _ b b' B hB
  have hprefix : ∀ (k : ℕ) (hk : k ≤ T) (X : Fin m → Fin (k + 1) → S),
      (zeroMechanism S m T).prefixKernel k hk X = Measure.dirac (fun _ => (0 : ℝ)) := by
    intro k hk
    induction k with
    | zero =>
      intro X
      simp only [CausalMechanism.prefixKernel, Kernel.deterministic_apply]
      congr 1
      exact Subsingleton.elim _ _
    | succ k ih =>
      intro X
      ext A hA
      have := (zeroMechanism S m T).isMarkov ⟨k, hk⟩
      have := (zeroMechanism S m T).prefixKernel_isMarkov k (Nat.le_of_succ_le hk)
      simp only [CausalMechanism.prefixKernel]
      rw [Kernel.map_apply' _ CausalMechanism.measurable_snocReal _ hA,
        Kernel.compProd_apply (CausalMechanism.measurable_snocReal hA),
        Kernel.comap_apply, ih (Nat.le_of_succ_le hk), lintegral_dirac]
      simp only [zeroMechanism, Kernel.deterministic_apply]
      have hsnoc : CausalMechanism.snocReal ((fun _ : Fin k => (0 : ℝ)), (0 : ℝ)) =
          (fun _ : Fin (k + 1) => (0 : ℝ)) := by
        ext j
        refine Fin.lastCases ?_ (fun l => ?_) j
        · exact Fin.snoc_last _ _
        · exact Fin.snoc_castSucc _ _ l
      have hmeas_pre : MeasurableSet ((Prod.mk (fun _ : Fin k => (0 : ℝ))) ⁻¹' (CausalMechanism.snocReal ⁻¹' A)) :=
        (CausalMechanism.measurable_snocReal.comp (measurable_const.prodMk measurable_id)) hA
      rw [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hmeas_pre]
      have hmem : ((0 : ℝ) ∈ (Prod.mk (fun _ : Fin k => (0 : ℝ))) ⁻¹' (CausalMechanism.snocReal ⁻¹' A)) ↔
          ((fun _ : Fin (k + 1) => (0 : ℝ)) ∈ A) := by
        simp only [Set.mem_preimage, hsnoc]
      by_cases hA0 : (fun _ : Fin (k + 1) => (0 : ℝ)) ∈ A
      · rw [Set.indicator_of_mem (hmem.mpr hA0), Set.indicator_of_mem hA0]; rfl
      · rw [Set.indicator_of_notMem (mt hmem.mp hA0), Set.indicator_of_notMem hA0]
  have hcond : ∀ c : S,
      (zeroMechanism S m T).condLaw mc t i h c = Measure.dirac (fun _ => (0 : ℝ)) := by
    intro c
    ext A hA
    unfold CausalMechanism.condLaw
    rw [CausalMechanism.measure_finset_sum_apply]
    have hterm : ∀ x_i : Fin (t.1 + 2) → S,
        (if x_i (Fin.last (t.1 + 1)) = c then
          ENNReal.ofReal (mc.trajProb (t.1 + 1) x_i / mc.π c) •
            (zeroMechanism S m T).prefixKernel (t.1 + 1) t.2 (updateUser i x_i h)
        else 0) A =
        ENNReal.ofReal (if x_i (Fin.last (t.1 + 1)) = c then
          mc.trajProb (t.1 + 1) x_i / mc.π c else 0) *
          Measure.dirac (fun _ => (0 : ℝ)) A := by
      intro x_i
      split_ifs with hx
      · simp [hprefix]
      · simp
    simp_rw [hterm, ← Finset.sum_mul]
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · have hsum : ∑ x_i : Fin (t.1 + 2) → S,
          (if x_i (Fin.last (t.1 + 1)) = c then mc.trajProb (t.1 + 1) x_i / mc.π c else 0) =
          (∑ x_i : Fin (t.1 + 2) → S,
            if x_i (Fin.last (t.1 + 1)) = c then mc.trajProb (t.1 + 1) x_i else 0) / mc.π c := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x_i _ => by split_ifs <;> simp
      rw [hsum, mc.sum_trajProb_last (t.1 + 1) c, div_self (ne_of_gt (mc.π_pos c)),
        ENNReal.ofReal_one, one_mul]
    · intro x_i _
      split_ifs
      · exact div_nonneg (mc.trajProb_nonneg _ _) (mc.π_nonneg _)
      · exact le_rfl
  rw [hcond b, hcond b']
  have h1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have h2 : 0 ≤ (Measure.dirac (fun _ : Fin (t.1 + 1) => (0 : ℝ)) B).toReal := ENNReal.toReal_nonneg
  nlinarith

end InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff
