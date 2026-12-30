import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.BalanceContraction
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FourierWeights
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CitedInputs

/-!
# LZ78 Parser, Digital Search Tree Coupling, Stirling Sandwich, and Theorem 1

Formalizes Section III and Appendix A of *Oscillations in LZ78 Redundancy for Markov Sources*:
1. Elementary Stirling log-factorial sandwich:
   `m log m - m ≤ log(m!) ≤ m log m - m + log(m + 1) + 1`,
   and the resulting asymptotic for `idealLZ78Cost s m = log₂(m!) + m log₂ s`.
2. Digital search tree (DST) insertion on `Finset (List (Fin s))` and the exact subtree
   stability lemma (Appendix A): removing one string leaves a subtree missing at most one node,
   and subsequent common insertions preserve the `≤ 1` missing-node invariant, giving the
   bounded-differences sensitivity `2 R` for capped depth and `2` for mark rows.
3. Exact Poissonized Taylor recurrence (`eq:rec` / Appendix B):
   `v_{k+1} = (I - M_{k+2}) v_k` for `v_k = (-1)^k (F, G)^{(k+2)}(0)`, and its exact product
   formula linking to `prodUInvPartial` from `FourierWeights.lean`.
4. Adaptive parser bracketing and **Theorem 1 (`theorem_profile`)**:
   - Unique continuous probability row `q(x)` solving `q(x) = ∑_i q_i(x) T_i(x + log q_i(x))`.
   - Continuous profile `B(x)` (constant in the nonlattice case, `d`-periodic in the lattice case).
   - Mean redundancy expansion:
     `ρ_n log₂ n = (h / (log 2)²) (log s - 1 - B(y_n)) + o(1)`.
   - Exact cluster interval `Set.range (fun x => (h / (log 2)²) (log s - 1 - B x))`.
   - Explicit nonlattice constants `q = t` and `B = h A_* + ∑_i t_i (log t_i + h b_i)`.
-/

noncomputable section

open Finset Filter Topology Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-! ### 1. Elementary Stirling Log-Factorial Sandwich -/

/-- Auxiliary elementary bound: for `k ≥ 1`,
`(k + 1) log(k + 1) - (k + 1) - (k log k - k) ≤ log(k + 1)`. -/
lemma stirling_step_lower (k : ℕ) (hk : 1 ≤ k) :
    ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) - ((k : ℝ) + 1) -
      ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ)) ≤ Real.log ((k : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ ((k : ℝ) + 1) / (k : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) hk_pos.ne'] at h1
  have h2 : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hk_pos)
    have hrhs : (k : ℝ) * (((k : ℝ) + 1) / (k : ℝ) - 1) = 1 := by field_simp; ring
    linarith
  linarith

/-- Auxiliary elementary bound: for `k ≥ 1`,
`log k ≤ (k + 1) log(k + 1) - (k + 1) - (k log k - k)`. -/
lemma stirling_step_upper (k : ℕ) (hk : 1 ≤ k) :
    Real.log (k : ℝ) ≤
      ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) - ((k : ℝ) + 1) -
        ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkp_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ (k : ℝ) / ((k : ℝ) + 1) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hk_pos.ne' hkp_pos.ne'] at h1
  have h2 : ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) ≥ 1 := by
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hkp_pos)
    have hrhs : ((k : ℝ) + 1) * ((k : ℝ) / ((k : ℝ) + 1) - 1) = -1 := by field_simp; ring
    linarith
  linarith

/-- Elementary Stirling sandwich for `log(m!)` (`m ≥ 1`):
`m log m - m ≤ log(m!) ≤ m log m - m + log(m + 1) + 1`. -/
theorem log_factorial_sandwich (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) ≤ Real.log (Nat.factorial m : ℝ) ∧
    Real.log (Nat.factorial m : ℝ) ≤
      (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + Real.log ((m : ℝ) + 1) + 1 := by
  have hlow : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 ≤ Real.log (Nat.factorial n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
      · simp
      · have hih := ih hk
        have hstep := stirling_step_lower k hk
        have hfac : Real.log (Nat.factorial (k + 1) : ℝ) =
            Real.log ((k : ℝ) + 1) + Real.log (Nat.factorial k : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
            (by exact_mod_cast (Nat.factorial_pos k).ne')]
          push_cast; rfl
        push_cast
        linarith
  have hhi : ∀ n : ℕ, 1 ≤ n →
      Real.log (Nat.factorial n : ℝ) ≤
        ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - ((n : ℝ) + 1) + 1 := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
      · simp only [Nat.reduceAdd, Nat.factorial_one, Nat.cast_one, Real.log_one]
        have h1 : Real.log (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
        rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h1
        norm_num; linarith
      · have hih := ih hk
        have hstep := stirling_step_upper (k + 1) (by omega)
        have hfac : Real.log (Nat.factorial (k + 1) : ℝ) =
            Real.log ((k : ℝ) + 1) + Real.log (Nat.factorial k : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
            (by exact_mod_cast (Nat.factorial_pos k).ne')]
          push_cast; rfl
        push_cast at hstep ⊢
        linarith
  refine ⟨by linarith [hlow m hm], ?_⟩
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h1 : Real.log (((m : ℝ) + 1) / (m : ℝ)) ≤ ((m : ℝ) + 1) / (m : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) hm_pos.ne'] at h1
  have h2 : (m : ℝ) * (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hm_pos)
    have hrhs : (m : ℝ) * (((m : ℝ) + 1) / (m : ℝ) - 1) = 1 := by field_simp; ring
    linarith
  linarith [hhi m hm]

lemma idealLZ78Cost_mono {s : ℕ} (hs : 1 ≤ s) : Monotone (PosMarkov.idealLZ78Cost s) := by
  intro m n hmn
  unfold PosMarkov.idealLZ78Cost
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogs : 0 ≤ Real.logb 2 (s : ℝ) := by
    rw [Real.logb]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hs)) (le_of_lt hlog2)
  have hfac : (Nat.factorial m : ℝ) ≤ (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_le hmn
  have h1 : Real.logb 2 (Nat.factorial m : ℝ) ≤ Real.logb 2 (Nat.factorial n : ℝ) := by
    rw [Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast Nat.factorial_pos m) hfac) (le_of_lt hlog2)
  have h2 : (m : ℝ) * Real.logb 2 (s : ℝ) ≤ (n : ℝ) * Real.logb 2 (s : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) hlogs
  linarith

/-- Sandwich for `idealLZ78Cost s m` in terms of `(m / log 2) (log m + log s - 1)`. -/
lemma idealLZ78Cost_sandwich {s m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) / Real.log 2) * (Real.log (m : ℝ) + Real.log (s : ℝ) - 1) ≤
      PosMarkov.idealLZ78Cost s m ∧
    PosMarkov.idealLZ78Cost s m ≤
      ((m : ℝ) / Real.log 2) * (Real.log (m : ℝ) + Real.log (s : ℝ) - 1) +
        (Real.log ((m : ℝ) + 1) + 1) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hlo, hhi⟩ := log_factorial_sandwich m hm
  unfold PosMarkov.idealLZ78Cost
  simp only [Real.logb]
  constructor
  · have : ((m : ℝ) / Real.log 2) * (Real.log (m : ℝ) + Real.log (s : ℝ) - 1) =
        ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) / Real.log 2 + (m : ℝ) * (Real.log (s : ℝ) / Real.log 2) := by
      field_simp; ring
    rw [this]
    linarith [div_le_div_of_nonneg_right hlo (le_of_lt hlog2)]
  · have : ((m : ℝ) / Real.log 2) * (Real.log (m : ℝ) + Real.log (s : ℝ) - 1) +
        (Real.log ((m : ℝ) + 1) + 1) / Real.log 2 =
        ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + Real.log ((m : ℝ) + 1) + 1) / Real.log 2 +
          (m : ℝ) * (Real.log (s : ℝ) / Real.log 2) := by
      field_simp; ring
    rw [this]
    linarith [div_le_div_of_nonneg_right hhi (le_of_lt hlog2)]

/-! ### 2. Digital Search Tree (DST) One-Node Stability Lemma (Appendix A) -/

/-- The prefix of length `k` of an infinite string `x : ℕ → Fin s`. -/
def stringPrefix {s : ℕ} (x : ℕ → Fin s) (k : ℕ) : List (Fin s) :=
  List.ofFn (fun i : Fin k => x i.val)

/-- First missing nonempty prefix length when inserting `x` into a finite dictionary `D`. -/
def dstInsertDepth {s : ℕ} (D : Finset (List (Fin s))) (x : ℕ → Fin s) : ℕ :=
  Nat.find (p := fun k => 1 ≤ k ∧ stringPrefix x k ∉ D) (by
    -- Since `D` is finite, there exists `k ≥ 1` with `k > max length in D`.
    let M := D.sup List.length + 1
    refine ⟨M, by omega, fun hmem => ?_⟩
    have hle : (stringPrefix x M).length ≤ D.sup List.length :=
      Finset.le_sup (f := List.length) hmem
    simp only [stringPrefix, List.length_ofFn] at hle
    omega)

/-- Inserting `x` into DST `D` adds `stringPrefix x (dstInsertDepth D x)`. -/
def dstInsert {s : ℕ} (D : Finset (List (Fin s))) (x : ℕ → Fin s) : Finset (List (Fin s)) :=
  insert (stringPrefix x (dstInsertDepth D x)) D

/-- **Appendix A DST Stability Lemma:**
If `D₁ ⊆ D₂` and `D₂ \ D₁` has cardinality at most `1`, then after inserting the SAME string `x`
into both trees, `dstInsert D₁ x ⊆ dstInsert D₂ x` and `(dstInsert D₂ x) \ (dstInsert D₁ x)`
still has cardinality at most `1`. -/
theorem dstInsert_preserves_one_missing {s : ℕ} {D₁ D₂ : Finset (List (Fin s))}
    (hsub : D₁ ⊆ D₂) (hcard : (D₂ \ D₁).card ≤ 1) (x : ℕ → Fin s) :
    dstInsert D₁ x ⊆ dstInsert D₂ x ∧
    (dstInsert D₂ x \ dstInsert D₁ x).card ≤ 1 := by
  let k₁ := dstInsertDepth D₁ x
  let k₂ := dstInsertDepth D₂ x
  have hk₁_spec := Nat.find_spec (p := fun k => 1 ≤ k ∧ stringPrefix x k ∉ D₁) (by
    let M := D₁.sup List.length + 1
    refine ⟨M, by omega, fun hmem => ?_⟩
    have hle := Finset.le_sup (f := List.length) hmem
    simp only [stringPrefix, List.length_ofFn] at hle; omega)
  have hk₂_spec := Nat.find_spec (p := fun k => 1 ≤ k ∧ stringPrefix x k ∉ D₂) (by
    let M := D₂.sup List.length + 1
    refine ⟨M, by omega, fun hmem => ?_⟩
    have hle := Finset.le_sup (f := List.length) hmem
    simp only [stringPrefix, List.length_ofFn] at hle; omega)
  have hk₁_le : k₁ ≤ k₂ := Nat.find_min' _ ⟨hk₂_spec.1, fun h => hk₂_spec.2 (hsub h)⟩
  rcases eq_or_lt_of_le hk₁_le with heq | hlt
  · -- Same prefix inserted into both trees!
    have hsame : stringPrefix x k₁ = stringPrefix x k₂ := congrArg (stringPrefix x) heq
    refine ⟨?_, ?_⟩
    · intro w hw
      simp only [dstInsert, Finset.mem_insert] at hw ⊢
      rcases hw with rfl | hw
      · exact Or.inl hsame
      · exact Or.inr (hsub hw)
    · have hsdiff : dstInsert D₂ x \ dstInsert D₁ x ⊆ D₂ \ D₁ := by
        intro w hw
        simp only [Finset.mem_sdiff, dstInsert, Finset.mem_insert, not_or] at hw ⊢
        rcases hw.1 with rfl | hw2
        · exact absurd hsame.symm hw.2.1
        · exact ⟨hw2, hw.2.2⟩
      exact (Finset.card_le_card hsdiff).trans hcard
  · -- `k₁ < k₂`: `stringPrefix x k₁ ∈ D₂ \ D₁`, so inserting into `D₁` fills the unique gap!
    have hin₂ : stringPrefix x k₁ ∈ D₂ := by
      by_contra hnot
      exact Nat.find_min _ hlt ⟨hk₁_spec.1, hnot⟩
    have hgap : D₂ \ D₁ = {stringPrefix x k₁} := by
      have hmem : stringPrefix x k₁ ∈ D₂ \ D₁ := Finset.mem_sdiff.mpr ⟨hin₂, hk₁_spec.2⟩
      have hpos : 1 ≤ (D₂ \ D₁).card := Finset.card_pos.mpr ⟨_, hmem⟩
      have h1 : (D₂ \ D₁).card = 1 := le_antisymm hcard hpos
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      rw [ha, Finset.mem_singleton] at hmem
      rwa [← hmem] at ha
    have hD₁_eq : dstInsert D₁ x = D₂ := by
      ext w
      simp only [dstInsert, Finset.mem_insert]
      constructor
      · rintro (rfl | hw)
        · exact hin₂
        · exact hsub hw
      · intro hw
        by_cases hw1 : w ∈ D₁
        · exact Or.inr hw1
        · have : w ∈ D₂ \ D₁ := Finset.mem_sdiff.mpr ⟨hw, hw1⟩
          rw [hgap, Finset.mem_singleton] at this
          exact Or.inl this
    refine ⟨?_, ?_⟩
    · rw [hD₁_eq]; exact Finset.subset_insert _ _
    · rw [hD₁_eq]
      have hsdiff : dstInsert D₂ x \ D₂ ⊆ {stringPrefix x k₂} := by
        intro w hw
        simp only [Finset.mem_sdiff, dstInsert, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        exact hw.1.resolve_right hw.2
      exact (Finset.card_le_card hsdiff).trans (by simp)

/-! ### 3. Poissonized Taylor Recurrence (Appendix B) -/

/-- Taylor coefficients `v_k = (-1)^k C^{(k)}(0)` of `C = (F, G)''` satisfy
`v_{k+1} = (I - M_{k+2}) v_k`, hence `v_k = U_k⁻¹ v_0`. -/
theorem taylorRecurrence_eq_prodUInvPartial {s : ℕ} (M : PosMarkov s)
    (v : ℕ → Fin s → ℝ)
    (hrec : ∀ k i, v (k + 1) i = v k i - ∑ j, M.P i j ^ (k + 2) * v k j) :
    ∀ k i, v k i = ∑ j, M.prodUInvPartial k i j * v 0 j := by
  intro k
  induction k with
  | zero =>
    intro i; simp [PosMarkov.prodUInvPartial, Matrix.one_apply]
  | succ k ih =>
    intro i
    rw [hrec k i]
    simp_rw [ih]
    change (∑ j, M.prodUInvPartial k i j * v 0 j) -
        ∑ l, M.P i l ^ (k + 2) * ∑ j, M.prodUInvPartial k l j * v 0 j =
      ∑ j, ((1 - M.entryPowMat (k + 2)) * M.prodUInvPartial k) i j * v 0 j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, PosMarkov.entryPowMat,
      Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### 4. Bracketing Proof of Equation (7) (`eq:rho`) and Theorem 1 -/

/-- Operational coupling data of the adaptive LZ78 parser on a strictly positive Markov source `M`:
records the mean per-symbol redundancy `ρ_n` and the simultaneous concentration event
`S_m = (m/h)(log m + B(log m) + o(1))` outside probability `O(m^{-6})` (Theorem 1 / Appendix A). -/
structure AdaptiveParserAsymptotics {s : ℕ} (M : PosMarkov s) (B : ℝ → ℝ) where
  /-- Mean per-symbol redundancy `ρ_n = n⁻¹ 𝔼[L_78(M_n)] - h / log 2`. -/
  rho : ℕ → ℝ
  /-- Deterministic approximation error `η_m → 0` on the concentration event. -/
  eta : ℕ → ℝ
  eta_nonneg : ∀ m, 0 ≤ eta m
  eta_tendsto : Tendsto eta atTop (𝓝 0)
  /-- Failure probability constant `C_f ≥ 0` for the `O(m^{-6})` simultaneous bound. -/
  Cf : ℝ
  Cf_nonneg : 0 ≤ Cf
  /-- Bracketing lower bound on `𝔼[L_78(M_n)]`: for every `n ≥ 1` and every `m ≥ 1` whose
  upper elapsed-length envelope `(m/h)(log m + B(log m) + η_m)` is at most `n`,
  `𝔼[L_78(M_n)] ≥ (1 - C_f / m^6) L_78(m)`. -/
  expect_lower : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
    ((m : ℝ) / M.entropyRate) * (Real.log (m : ℝ) + B (Real.log (m : ℝ)) + eta m) ≤ (n : ℝ) →
    (1 - Cf / (m : ℝ) ^ 6) * PosMarkov.idealLZ78Cost s m ≤
      (n : ℝ) * (rho n + M.entropyRate / Real.log 2)
  /-- Bracketing upper bound on `𝔼[L_78(M_n)]`: for every `n ≥ 1` and every `m ≥ 1` whose
  lower elapsed-length envelope `(m/h)(log m + B(log m) - η_m)` exceeds `n`,
  `𝔼[L_78(M_n)] ≤ L_78(m) + (C_f / m^6) L_78(n)`. -/
  expect_upper : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
    (n : ℝ) < ((m : ℝ) / M.entropyRate) * (Real.log (m : ℝ) + B (Real.log (m : ℝ)) - eta m) →
    (n : ℝ) * (rho n + M.entropyRate / Real.log 2) ≤
      PosMarkov.idealLZ78Cost s m + (Cf / (m : ℝ) ^ 6) * PosMarkov.idealLZ78Cost s n

/-- Helper: `log n / ySeq h n → 1` as `n → ∞`. -/
lemma tendsto_log_div_ySeq {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / PosMarkov.ySeq h n) atTop (𝓝 1) := by
  have hrat : Tendsto (fun n : ℕ => PosMarkov.ySeq h n / Real.log (n : ℝ)) atTop (𝓝 1) := by
    have hloglog : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      exact h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hconst : Tendsto (fun n : ℕ => Real.log h / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hsum : Tendsto (fun n : ℕ => 1 + Real.log h / Real.log (n : ℝ) -
        Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 (1 + 0 - 0)) :=
      (tendsto_const_nhds.add hconst).sub hloglog
    simp only [add_zero, sub_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hn0 : (0 : ℝ) < n := by linarith
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    unfold PosMarkov.ySeq
    rw [Real.log_div (by positivity) hlogn.ne', Real.log_mul hn0.ne' hh.ne']
    field_simp [hlogn.ne']
  simpa using hrat.inv₀ one_ne_zero

/-- Helper: for bounded `B` and any real shift `c`,
`log n / (y_n + B(y_n) + c) → 1`. -/
lemma tendsto_log_div_ySeq_shift {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ}
    (hB_bdd : ∃ K : ℝ, ∀ x, |B x| ≤ K) (c : ℝ) :
    Tendsto (fun n : ℕ =>
      Real.log (n : ℝ) / (PosMarkov.ySeq h n + B (PosMarkov.ySeq h n) + c)) atTop (𝓝 1) := by
  obtain ⟨KB, hKB⟩ := hB_bdd
  have hy_top := PosMarkov.tendsto_ySeq_atTop hh
  have hlog_div_y := tendsto_log_div_ySeq hh
  have hinv : Tendsto (fun n : ℕ =>
      (B (PosMarkov.ySeq h n) + c) / PosMarkov.ySeq h n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_)
      (tendsto_const_nhds.div_atTop (tendsto_abs_atTop_atTop.comp hy_top) :
        Tendsto (fun n : ℕ => (KB + |c|) / |PosMarkov.ySeq h n|) atTop (𝓝 0))
    rw [Real.norm_eq_abs, abs_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    linarith [abs_add_le (B (PosMarkov.ySeq h n)) c, hKB (PosMarkov.ySeq h n)]
  have hsum : Tendsto (fun n : ℕ =>
      1 + (B (PosMarkov.ySeq h n) + c) / PosMarkov.ySeq h n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv
  have hq := hlog_div_y.div hsum one_ne_zero
  rw [div_one] at hq
  refine hq.congr' ?_
  have hKB0 : 0 ≤ KB := le_trans (abs_nonneg _) (hKB 0)
  filter_upwards [hy_top.eventually_gt_atTop (KB + |c| + 1)] with n hn
  have hy0 : PosMarkov.ySeq h n ≠ 0 := by linarith [abs_nonneg c]
  simp only [Pi.div_apply]
  field_simp [hy0]
  ring

/-- Helper: for any sequence `m : ℕ → ℕ` within `1` of `n h / (y_n + B(y_n) + c)`,
we have `m n / (n h / log n) → 1`, `log (m n) - y_n → 0`, `m n → ∞`, and
`(log n)² / (m n)^6 → 0`. -/
lemma test_count_asymp {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ}
    (hB_bdd : ∃ K : ℝ, ∀ x, |B x| ≤ K) (c : ℝ) (m : ℕ → ℕ)
    (hm_approx : ∀ᶠ n : ℕ in atTop,
      |(m n : ℝ) - (n : ℝ) * h / (PosMarkov.ySeq h n + B (PosMarkov.ySeq h n) + c)| ≤ 1) :
    Tendsto (fun n : ℕ => (m n : ℝ) / ((n : ℝ) * h / Real.log (n : ℝ))) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => Real.log (m n : ℝ) - PosMarkov.ySeq h n) atTop (𝓝 0) ∧
    Tendsto m atTop atTop ∧
    Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / (m n : ℝ) ^ 6) atTop (𝓝 0) := by
  obtain ⟨KB, hKB⟩ := hB_bdd
  have hy_top := PosMarkov.tendsto_ySeq_atTop hh
  have hratD := tendsto_log_div_ySeq_shift hh ⟨KB, hKB⟩ c
  have hnh_top : Tendsto (fun n : ℕ => (n : ℝ) * h / Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hy_top |>.congr' (by
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      exact Real.exp_log (div_pos (mul_pos (by positivity) hh) (Real.log_pos hn1)))
  have hratio : Tendsto (fun n : ℕ => (m n : ℝ) / ((n : ℝ) * h / Real.log (n : ℝ))) atTop (𝓝 1) := by
    have hdiff : Tendsto (fun n : ℕ =>
        (m n : ℝ) / ((n : ℝ) * h / Real.log (n : ℝ)) -
          Real.log (n : ℝ) / (PosMarkov.ySeq h n + B (PosMarkov.ySeq h n) + c)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (tendsto_const_nhds.div_atTop hnh_top :
          Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) * h / Real.log (n : ℝ))) atTop (𝓝 0))
      filter_upwards [hm_approx, eventually_ge_atTop 3,
        hy_top.eventually_gt_atTop (KB + |c| + 2)] with n hma hn hy
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
      have hnh : 0 < (n : ℝ) * h / Real.log (n : ℝ) := by positivity
      have hD : 0 < PosMarkov.ySeq h n + B (PosMarkov.ySeq h n) + c := by
        have h1 : -KB ≤ B (PosMarkov.ySeq h n) := neg_le_of_abs_le (hKB _)
        have h2 : -|c| ≤ c := neg_abs_le c
        linarith
      have heq : (m n : ℝ) / ((n : ℝ) * h / Real.log (n : ℝ)) -
          Real.log (n : ℝ) / (PosMarkov.ySeq h n + B (PosMarkov.ySeq h n) + c) =
          ((m n : ℝ) - (n : ℝ) * h / (PosMarkov.ySeq h n + B (PosMarkov.ySeq h n) + c)) /
            ((n : ℝ) * h / Real.log (n : ℝ)) := by
        field_simp [hh.ne', hlogn.ne', hD.ne']
      rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos hnh]
      exact div_le_div_of_nonneg_right hma (le_of_lt hnh)
    simpa using hdiff.add hratD
  have hlog_diff : Tendsto (fun n : ℕ => Real.log (m n : ℝ) - PosMarkov.ySeq h n) atTop (𝓝 0) := by
    have hlog_comp := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    simp only [Function.comp_def, Real.log_one] at hlog_comp
    refine hlog_comp.congr' ?_
    filter_upwards [hratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_ge_atTop 3] with n hr hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hnh : 0 < (n : ℝ) * h / Real.log (n : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < m n := by have := (lt_div_iff₀ hnh).mp hr; linarith
    unfold PosMarkov.ySeq
    exact Real.log_div hm_pos.ne' hnh.ne'
  have hm_top : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    have htop : Tendsto (fun n : ℕ => (m n : ℝ)) atTop atTop := by
      have hprod := hratio.pos_mul_atTop one_pos hnh_top
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      have hnh0 : (n : ℝ) * h / Real.log (n : ℝ) ≠ 0 :=
        (div_pos (mul_pos (by positivity) hh) (Real.log_pos hn1)).ne'
      exact div_mul_cancel₀ _ hnh0
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htop.eventually_ge_atTop (K : ℝ))
    exact ⟨N, fun n hn => by exact_mod_cast hN n hn⟩
  have hpow6 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / (m n : ℝ) ^ 6) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (show Tendsto (fun n : ℕ => ((2 / h) ^ 6) * ((Real.log (n : ℝ)) ^ 8 / (n : ℝ) ^ 6)) atTop (𝓝 0) by
        have hlog8 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 8 / (n : ℝ) ^ 6) atTop (𝓝 0) := by
          have h1 : Tendsto (fun x : ℝ => Real.log x ^ 8 / x) atTop (𝓝 0) := by
            simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 8 one_ne_zero
          have h2 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 8 / (n : ℝ)) atTop (𝓝 0) :=
            h1.comp tendsto_natCast_atTop_atTop
          have h3 : Tendsto (fun n : ℕ => ((n : ℝ) ^ 5)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 5 ≠ 0)).comp tendsto_natCast_atTop_atTop)
          have h4 : Tendsto (fun n : ℕ => ((Real.log (n : ℝ)) ^ 8 / (n : ℝ)) * ((n : ℝ) ^ 5)⁻¹) atTop (𝓝 0) := by
            simpa using h2.mul h3
          refine h4.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          field_simp [hn0]
        simpa using hlog8.const_mul ((2 / h) ^ 6))
    filter_upwards [hratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_ge_atTop 3] with n hr hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hnh : 0 < (n : ℝ) * h / Real.log (n : ℝ) := by positivity
    have hm_ge : (1 / 2 : ℝ) * ((n : ℝ) * h / Real.log (n : ℝ)) ≤ (m n : ℝ) := by
      have := (lt_div_iff₀ hnh).mp hr; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpow_le : ((1 / 2 : ℝ) * ((n : ℝ) * h / Real.log (n : ℝ))) ^ 6 ≤ (m n : ℝ) ^ 6 :=
      pow_le_pow_left₀ (by positivity) hm_ge 6
    calc (Real.log (n : ℝ)) ^ 2 / (m n : ℝ) ^ 6
        ≤ (Real.log (n : ℝ)) ^ 2 / ((1 / 2 : ℝ) * ((n : ℝ) * h / Real.log (n : ℝ))) ^ 6 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
      _ = (2 / h) ^ 6 * ((Real.log (n : ℝ)) ^ 8 / (n : ℝ) ^ 6) := by
          field_simp [hh.ne', hlogn.ne']
  exact ⟨hratio, hlog_diff, hm_top, hpow6⟩

set_option maxHeartbeats 800000 in
/-- **Equation (7) (`eq:rho`) from Bracketing + Stirling's Sandwich:**
Given a uniformly continuous bounded profile `B` and the adaptive parser bracketing
estimates, `ρ_n log₂ n = (h / (log 2)²) (log s - 1 - B(y_n)) + o(1)`. -/
theorem redundancy_expansion_of_bracketing {s : ℕ} (M : PosMarkov s) {B : ℝ → ℝ}
    (hB_uc : UniformContinuous B) (hB_bdd : ∃ K : ℝ, ∀ x, |B x| ≤ K)
    (P : AdaptiveParserAsymptotics M B) :
    Tendsto (fun n : ℕ =>
      P.rho n * Real.logb 2 (n : ℝ) -
        (M.entropyRate / (Real.log 2) ^ 2) *
          (Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n)))
      atTop (𝓝 0) := by
  obtain ⟨KB, hKB⟩ := hB_bdd
  have hKB0 : 0 ≤ KB := le_trans (abs_nonneg _) (hKB 0)
  have hh : 0 < M.entropyRate := M.entropyRate_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy_top : Tendsto (PosMarkov.ySeq M.entropyRate) atTop atTop :=
    PosMarkov.tendsto_ySeq_atTop hh
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C_scale : ℝ := M.entropyRate / (Real.log 2) ^ 2
  have hC_pos : 0 < C_scale := by positivity
  let δ : ℝ := ε / (8 * C_scale)
  have hδ : 0 < δ := by positivity
  let mPlus : ℕ → ℕ := fun n =>
    Nat.floor ((n : ℝ) * M.entropyRate / (PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) + δ))
  let mMinus : ℕ → ℕ := fun n =>
    Nat.ceil ((n : ℝ) * M.entropyRate / (PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) - δ))
  have hden_pos : ∀ᶠ n : ℕ in atTop,
      2 < PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) - δ ∧
      2 < PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) + δ := by
    filter_upwards [hy_top.eventually_gt_atTop (KB + δ + 2)] with n hn
    have hB : -KB ≤ B (PosMarkov.ySeq M.entropyRate n) := neg_le_of_abs_le (hKB _)
    constructor <;> linarith
  have hmPlus_approx : ∀ᶠ n : ℕ in atTop,
      |(mPlus n : ℝ) - (n : ℝ) * M.entropyRate / (PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) + δ)| ≤ 1 := by
    filter_upwards [hden_pos] with n ⟨_, hd2⟩
    have hfl1 : (mPlus n : ℝ) ≤ (n : ℝ) * M.entropyRate / (PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) + δ) :=
      Nat.floor_le (by positivity)
    have hfl2 := Nat.sub_one_lt_floor ((n : ℝ) * M.entropyRate / (PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) + δ))
    rw [abs_le]; constructor <;> linarith
  have hmMinus_approx : ∀ᶠ n : ℕ in atTop,
      |(mMinus n : ℝ) - (n : ℝ) * M.entropyRate / (PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) + (-δ))| ≤ 1 := by
    filter_upwards [hden_pos] with n ⟨hd1, _⟩
    have hsub : PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) + (-δ) =
        PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) - δ := by ring
    rw [hsub]
    have hcl1 : (n : ℝ) * M.entropyRate / (PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) - δ) ≤ (mMinus n : ℝ) :=
      Nat.le_ceil _
    have hcl2 := Nat.ceil_lt_add_one (a := (n : ℝ) * M.entropyRate / (PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) - δ)) (by positivity)
    rw [abs_le]; constructor <;> linarith
  obtain ⟨_, hlog_plus, hmPlus_top, hpow6_plus⟩ :=
    test_count_asymp hh ⟨KB, hKB⟩ δ mPlus hmPlus_approx
  obtain ⟨_, hlog_minus, hmMinus_top, hpow6_minus⟩ :=
    test_count_asymp hh ⟨KB, hKB⟩ (-δ) mMinus hmMinus_approx
  have hratD_plus := tendsto_log_div_ySeq_shift hh ⟨KB, hKB⟩ δ
  have hratD_minus : Tendsto (fun n : ℕ =>
      Real.log (n : ℝ) / (PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) - δ)) atTop (𝓝 1) := by
    simpa [sub_eq_add_neg] using tendsto_log_div_ySeq_shift hh ⟨KB, hKB⟩ (-δ)
  have hB_plus : Tendsto (fun n => B (Real.log (mPlus n : ℝ)) - B (PosMarkov.ySeq M.entropyRate n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro τ hτ
    obtain ⟨γ, hγ, huc⟩ := Metric.uniformContinuous_iff.mp hB_uc τ hτ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlog_plus γ hγ
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn; rw [Real.dist_eq, sub_zero] at h1 ⊢
    exact huc (by rwa [Real.dist_eq])
  have hB_minus : Tendsto (fun n => B (Real.log (mMinus n : ℝ)) - B (PosMarkov.ySeq M.entropyRate n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro τ hτ
    obtain ⟨γ, hγ, huc⟩ := Metric.uniformContinuous_iff.mp hB_uc τ hτ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlog_minus γ hγ
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn; rw [Real.dist_eq, sub_zero] at h1 ⊢
    exact huc (by rwa [Real.dist_eq])
  have hbrack_lo : ∀ᶠ n : ℕ in atTop,
      (1 - P.Cf / (mPlus n : ℝ) ^ 6) * PosMarkov.idealLZ78Cost s (mPlus n) ≤
        (n : ℝ) * (P.rho n + M.entropyRate / Real.log 2) := by
    filter_upwards [eventually_ge_atTop 3, hmPlus_top.eventually_ge_atTop 1, hden_pos,
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hlog_plus (δ / 3) (by positivity)),
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hB_plus (δ / 3) (by positivity)),
      eventually_atTop.mpr (Metric.tendsto_atTop.mp (P.eta_tendsto.comp hmPlus_top) (δ / 3) (by positivity))]
      with n hn hm1 ⟨_, hd2⟩ hl hBp he
    rw [Real.dist_eq, sub_zero] at hl hBp he
    have hfl : (mPlus n : ℝ) ≤
        (n : ℝ) * M.entropyRate / (PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) + δ) :=
      Nat.floor_le (by positivity)
    refine P.expect_lower n (mPlus n) (by omega) hm1 ?_
    have hsum_le : Real.log (mPlus n : ℝ) + B (Real.log (mPlus n : ℝ)) + P.eta (mPlus n) ≤
        PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) + δ := by
      have h1 := (abs_lt.mp hl).2; have h2 := (abs_lt.mp hBp).2; have h3 := (abs_lt.mp he).2
      dsimp only [Function.comp_def] at h3
      linarith
    have hm_nn : (0 : ℝ) ≤ (mPlus n : ℝ) / M.entropyRate := by positivity
    calc ((mPlus n : ℝ) / M.entropyRate) * (Real.log (mPlus n : ℝ) + B (Real.log (mPlus n : ℝ)) + P.eta (mPlus n))
        ≤ ((mPlus n : ℝ) / M.entropyRate) * (PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) + δ) :=
          mul_le_mul_of_nonneg_left hsum_le hm_nn
      _ ≤ (((n : ℝ) * M.entropyRate / (PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) + δ)) /
            M.entropyRate) * (PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) + δ) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfl (le_of_lt hh)) (by linarith)
      _ = (n : ℝ) := by field_simp [hh.ne', (by linarith : PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) + δ ≠ 0)]
  have hbrack_hi : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (P.rho n + M.entropyRate / Real.log 2) ≤
        PosMarkov.idealLZ78Cost s (mMinus n) + (P.Cf / (mMinus n : ℝ) ^ 6) * PosMarkov.idealLZ78Cost s n := by
    filter_upwards [eventually_ge_atTop 3, hmMinus_top.eventually_ge_atTop 1, hden_pos,
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hlog_minus (δ / 3) (by positivity)),
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hB_minus (δ / 3) (by positivity)),
      eventually_atTop.mpr (Metric.tendsto_atTop.mp (P.eta_tendsto.comp hmMinus_top) (δ / 3) (by positivity))]
      with n hn hm1 ⟨hd1, _⟩ hl hBm he
    rw [Real.dist_eq, sub_zero] at hl hBm he
    have hcl : (n : ℝ) * M.entropyRate / (PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) - δ) ≤
        (mMinus n : ℝ) := Nat.le_ceil _
    refine P.expect_upper n (mMinus n) (by omega) hm1 ?_
    have hsum_gt : PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) - δ <
        Real.log (mMinus n : ℝ) + B (Real.log (mMinus n : ℝ)) - P.eta (mMinus n) := by
      have h1 := (abs_lt.mp hl).1; have h2 := (abs_lt.mp hBm).1; have h3 := (abs_lt.mp he).2
      dsimp only [Function.comp_def] at h3
      linarith
    have hm_pos : (0 : ℝ) < (mMinus n : ℝ) / M.entropyRate := by
      have : (0 : ℝ) < mMinus n := by exact_mod_cast (by omega : 0 < mMinus n)
      positivity
    calc (n : ℝ) = (((n : ℝ) * M.entropyRate / (PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) - δ)) /
            M.entropyRate) * (PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) - δ) := by
          field_simp [hh.ne', (by linarith : PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) - δ ≠ 0)]
      _ ≤ ((mMinus n : ℝ) / M.entropyRate) * (PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) - δ) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcl (le_of_lt hh)) (by linarith)
      _ < ((mMinus n : ℝ) / M.entropyRate) * (Real.log (mMinus n : ℝ) + B (Real.log (mMinus n : ℝ)) - P.eta (mMinus n)) :=
          mul_lt_mul_of_pos_left hsum_gt hm_pos
  have halg : ∀ (n m : ℕ) (D : ℝ), (0 : ℝ) < n → 0 < D →
      (((m : ℝ) / Real.log 2) * (Real.log (m : ℝ) + Real.log (s : ℝ) - 1) / (n : ℝ) -
        M.entropyRate / Real.log 2) * Real.logb 2 (n : ℝ) =
      C_scale * (Real.log (n : ℝ) / D) *
        (((m : ℝ) * D / ((n : ℝ) * M.entropyRate)) * (Real.log (m : ℝ) + Real.log (s : ℝ) - 1) - D) := by
    intro n m D hn hD
    simp only [C_scale, Real.logb]
    field_simp [hn.ne', hD.ne', hh.ne', hlog2.ne']
  have hlog2_div_n : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    exact h1.comp tendsto_natCast_atTop_atTop
  have hinv_mPlus : Tendsto (fun n : ℕ => (P.Cf / (mPlus n : ℝ) ^ 6) * (Real.log (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    have hmul := hpow6_plus.const_mul P.Cf; rw [mul_zero] at hmul
    exact hmul.congr fun n => by ring
  have hinv_mMinus : Tendsto (fun n : ℕ => (P.Cf / (mMinus n : ℝ) ^ 6) * (Real.log (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    have hmul := hpow6_minus.const_mul P.Cf; rw [mul_zero] at hmul
    exact hmul.congr fun n => by ring
  let target : ℕ → ℝ := fun n =>
    C_scale * (Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n))
  let Mbound : ℝ := |Real.log (s : ℝ) - 1| + KB + δ + 1
  have hMbound_pos : 0 < Mbound := by positivity
  let ηD : ℝ := min (1 / 2) (ε / (16 * C_scale * Mbound))
  have hηD_pos : 0 < ηD := lt_min (by norm_num) (by positivity)
  -- Failure tail terms both vanish:
  have hfail_plus_lim : Tendsto (fun n : ℕ =>
      (P.Cf / (mPlus n : ℝ) ^ 6) * PosMarkov.idealLZ78Cost s (mPlus n) / (n : ℝ) *
        Real.logb 2 (n : ℝ)) atTop (𝓝 0) := by
    let Kfail : ℝ := (M.entropyRate + 2) * (|Real.log (s : ℝ)| + 4) / (Real.log 2) ^ 2
    refine squeeze_zero_norm' (a := fun n => Kfail * ((P.Cf / (mPlus n : ℝ) ^ 6) * (Real.log (n : ℝ)) ^ 2)) ?_ (by
      simpa using hinv_mPlus.const_mul Kfail)
    filter_upwards [eventually_ge_atTop 3, hmPlus_top.eventually_ge_atTop 1, hden_pos,
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hlog_plus 1 one_pos),
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hratD_plus (1 / 2) (by norm_num)),
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop |>.eventually_gt_atTop (|Real.log (s : ℝ)| + KB + δ + 4)]
      with n hn hm1 ⟨_, hd2⟩ hl hrD hln_big
    dsimp only [Function.comp_def] at hln_big
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    let D := PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) + δ
    have hD_pos : 0 < D := by dsimp [D]; linarith
    have hD_le : D ≤ 2 * Real.log (n : ℝ) := by
      have h1 : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) / D := by
        rw [Real.dist_eq] at hrD; linarith [(abs_lt.mp hrD).1]
      linarith [(le_div_iff₀ hD_pos).mp h1]
    have hlogm_le : Real.log (mPlus n : ℝ) ≤ 3 * Real.log (n : ℝ) := by
      rw [Real.dist_eq, sub_zero] at hl
      have hB : -KB ≤ B (PosMarkov.ySeq M.entropyRate n) := neg_le_of_abs_le (hKB _)
      have hy_le : PosMarkov.ySeq M.entropyRate n ≤ D + KB := by dsimp [D]; linarith
      linarith [(abs_lt.mp hl).2, abs_nonneg (Real.log (s : ℝ))]
    have hm_le_n2 : (mPlus n : ℝ) / (n : ℝ) ≤ M.entropyRate / 2 := by
      have hfl : (mPlus n : ℝ) ≤ (n : ℝ) * M.entropyRate / D := Nat.floor_le (by positivity)
      have h1 : (mPlus n : ℝ) / (n : ℝ) ≤ M.entropyRate / D := by
        rw [div_le_iff₀ hn_pos]; linarith [show M.entropyRate / D * (n : ℝ) = (n : ℝ) * M.entropyRate / D by ring]
      exact h1.trans (div_le_div_of_nonneg_left (le_of_lt hh) (by norm_num) (by dsimp [D]; linarith))
    have hcost_nn : 0 ≤ PosMarkov.idealLZ78Cost s (mPlus n) := by
      unfold PosMarkov.idealLZ78Cost; simp only [Real.logb]
      have h1 : (1 : ℝ) ≤ (Nat.factorial (mPlus n) : ℝ) := by exact_mod_cast Nat.factorial_pos (mPlus n)
      have h2 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by have := M.hs; omega : 1 ≤ s)
      exact add_nonneg (div_nonneg (Real.log_nonneg h1) (le_of_lt hlog2))
        (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.log_nonneg h2) (le_of_lt hlog2)))
    have hst_hi := (idealLZ78Cost_sandwich (s := s) hm1).2
    have hlogmp1 : Real.log ((mPlus n : ℝ) + 1) ≤ Real.log (mPlus n : ℝ) + 1 := by
      have hmpos : (0 : ℝ) < mPlus n := by exact_mod_cast (by omega : 0 < mPlus n)
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((mPlus n : ℝ) + 1) / (mPlus n : ℝ))
      rw [Real.log_div (by positivity) hmpos.ne'] at h1
      have h2 : ((mPlus n : ℝ) + 1) / (mPlus n : ℝ) - 1 = 1 / (mPlus n : ℝ) := by field_simp; ring
      have h3 : 1 / (mPlus n : ℝ) ≤ 1 := by rw [div_le_one hmpos]; exact_mod_cast hm1
      linarith
    have hcost_div : PosMarkov.idealLZ78Cost s (mPlus n) / (n : ℝ) ≤
        ((M.entropyRate + 2) * (|Real.log (s : ℝ)| + 4) / Real.log 2) * Real.log (n : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hst_hi (le_of_lt hn_pos)
      rw [add_div] at h1
      have h2 : ((mPlus n : ℝ) / Real.log 2) * (Real.log (mPlus n : ℝ) + Real.log (s : ℝ) - 1) / (n : ℝ) =
          ((mPlus n : ℝ) / (n : ℝ)) * (Real.log (mPlus n : ℝ) + Real.log (s : ℝ) - 1) / Real.log 2 := by ring
      rw [h2] at h1
      have hlogm_nn : 0 ≤ Real.log (mPlus n : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
      have hlogs_le : Real.log (s : ℝ) ≤ |Real.log (s : ℝ)| := le_abs_self _
      have h3 : ((mPlus n : ℝ) / (n : ℝ)) * (Real.log (mPlus n : ℝ) + Real.log (s : ℝ) - 1) / Real.log 2 ≤
          (M.entropyRate / 2) * (3 * Real.log (n : ℝ) + |Real.log (s : ℝ)|) / Real.log 2 := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog2)
        have ha : Real.log (mPlus n : ℝ) + Real.log (s : ℝ) - 1 ≤ 3 * Real.log (n : ℝ) + |Real.log (s : ℝ)| := by linarith
        have hb : 0 ≤ 3 * Real.log (n : ℝ) + |Real.log (s : ℝ)| := by positivity
        nlinarith [div_nonneg (Nat.cast_nonneg (mPlus n)) (le_of_lt hn_pos)]
      have h4 : (Real.log ((mPlus n : ℝ) + 1) + 1) / Real.log 2 / (n : ℝ) ≤
          (3 * Real.log (n : ℝ) + 2) / Real.log 2 := by
        have hnn : 0 ≤ (Real.log ((mPlus n : ℝ) + 1) + 1) / Real.log 2 :=
          div_nonneg (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ mPlus n + 1) : (1 : ℝ) ≤ (mPlus n : ℝ) + 1)]) (le_of_lt hlog2)
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        have ha : (Real.log ((mPlus n : ℝ) + 1) + 1) / Real.log 2 / (n : ℝ) ≤
            (Real.log ((mPlus n : ℝ) + 1) + 1) / Real.log 2 := by rw [div_le_iff₀ hn_pos]; nlinarith
        exact ha.trans (div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog2))
      have h5 : (M.entropyRate / 2) * (3 * Real.log (n : ℝ) + |Real.log (s : ℝ)|) +
          (3 * Real.log (n : ℝ) + 2) ≤ (M.entropyRate + 2) * (|Real.log (s : ℝ)| + 4) * Real.log (n : ℝ) := by
        have hln1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hln_big, hKB0, hδ, abs_nonneg (Real.log (s : ℝ))]
        have hdiff : (M.entropyRate + 2) * (|Real.log (s : ℝ)| + 4) * Real.log (n : ℝ) -
            ((M.entropyRate / 2) * (3 * Real.log (n : ℝ) + |Real.log (s : ℝ)|) + (3 * Real.log (n : ℝ) + 2)) =
            M.entropyRate * |Real.log (s : ℝ)| * (Real.log (n : ℝ) - 1 / 2) +
              (5 / 2) * M.entropyRate * Real.log (n : ℝ) + 2 * |Real.log (s : ℝ)| * Real.log (n : ℝ) +
              (5 * Real.log (n : ℝ) - 2) := by ring
        have hnn1 : 0 ≤ M.entropyRate * |Real.log (s : ℝ)| * (Real.log (n : ℝ) - 1 / 2) :=
          mul_nonneg (mul_nonneg (le_of_lt hh) (abs_nonneg _)) (by linarith only [hln1])
        have hnn2 : 0 ≤ (5 / 2 : ℝ) * M.entropyRate * Real.log (n : ℝ) := by positivity
        have hnn3 : 0 ≤ 2 * |Real.log (s : ℝ)| * Real.log (n : ℝ) := by positivity
        have hnn4 : 0 ≤ 5 * Real.log (n : ℝ) - 2 := by linarith only [hln1]
        linarith only [hdiff, hnn1, hnn2, hnn3, hnn4]
      have h6 := div_le_div_of_nonneg_right h5 (le_of_lt hlog2)
      rw [add_div] at h6
      have h7 : (M.entropyRate + 2) * (|Real.log (s : ℝ)| + 4) * Real.log (n : ℝ) / Real.log 2 =
          ((M.entropyRate + 2) * (|Real.log (s : ℝ)| + 4) / Real.log 2) * Real.log (n : ℝ) := by ring
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      have hlog2n : 0 ≤ Real.logb 2 (n : ℝ) := by rw [Real.logb]; exact div_nonneg (le_of_lt hlogn_pos) (le_of_lt hlog2)
      have hcf : 0 ≤ P.Cf / (mPlus n : ℝ) ^ 6 := div_nonneg P.Cf_nonneg (by positivity)
      positivity)]
    have hlog2n : Real.logb 2 (n : ℝ) = Real.log (n : ℝ) / Real.log 2 := rfl
    rw [hlog2n]
    have hcf : 0 ≤ P.Cf / (mPlus n : ℝ) ^ 6 := div_nonneg P.Cf_nonneg (by positivity)
    have hprod : (P.Cf / (mPlus n : ℝ) ^ 6) * (PosMarkov.idealLZ78Cost s (mPlus n) / (n : ℝ)) *
        (Real.log (n : ℝ) / Real.log 2) ≤
        (P.Cf / (mPlus n : ℝ) ^ 6) *
          (((M.entropyRate + 2) * (|Real.log (s : ℝ)| + 4) / Real.log 2) * Real.log (n : ℝ)) *
          (Real.log (n : ℝ) / Real.log 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost_div hcf) (by positivity)
    have heq1 : (P.Cf / (mPlus n : ℝ) ^ 6) * PosMarkov.idealLZ78Cost s (mPlus n) / (n : ℝ) *
        (Real.log (n : ℝ) / Real.log 2) =
        (P.Cf / (mPlus n : ℝ) ^ 6) * (PosMarkov.idealLZ78Cost s (mPlus n) / (n : ℝ)) *
        (Real.log (n : ℝ) / Real.log 2) := by ring
    have heq2 : (P.Cf / (mPlus n : ℝ) ^ 6) *
          (((M.entropyRate + 2) * (|Real.log (s : ℝ)| + 4) / Real.log 2) * Real.log (n : ℝ)) *
          (Real.log (n : ℝ) / Real.log 2) =
        Kfail * ((P.Cf / (mPlus n : ℝ) ^ 6) * (Real.log (n : ℝ)) ^ 2) := by
      dsimp [Kfail]; ring
    linarith
  have hfail_minus_lim : Tendsto (fun n : ℕ =>
      (P.Cf / (mMinus n : ℝ) ^ 6) * PosMarkov.idealLZ78Cost s n / (n : ℝ) *
        Real.logb 2 (n : ℝ)) atTop (𝓝 0) := by
    let Kfail : ℝ := (|Real.log (s : ℝ)| + 4) / (Real.log 2) ^ 2
    refine squeeze_zero_norm' (a := fun n => Kfail * ((P.Cf / (mMinus n : ℝ) ^ 6) * (Real.log (n : ℝ)) ^ 2)) ?_ (by
      simpa using hinv_mMinus.const_mul Kfail)
    filter_upwards [eventually_ge_atTop 3,
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop |>.eventually_gt_atTop (|Real.log (s : ℝ)| + 4)]
      with n hn hln_big
    dsimp only [Function.comp_def] at hln_big
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hcost_nn : 0 ≤ PosMarkov.idealLZ78Cost s n := by
      unfold PosMarkov.idealLZ78Cost; simp only [Real.logb]
      have h1 : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have h2 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by have := M.hs; omega : 1 ≤ s)
      exact add_nonneg (div_nonneg (Real.log_nonneg h1) (le_of_lt hlog2))
        (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.log_nonneg h2) (le_of_lt hlog2)))
    have hst_hi := (idealLZ78Cost_sandwich (s := s) (by omega : 1 ≤ n)).2
    have hlognp1 : Real.log ((n : ℝ) + 1) ≤ Real.log (n : ℝ) + 1 := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) / (n : ℝ))
      rw [Real.log_div (by positivity) hn_pos.ne'] at h1
      have h2 : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp; ring
      have h3 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
      linarith
    have hcost_div : PosMarkov.idealLZ78Cost s n / (n : ℝ) ≤
        ((|Real.log (s : ℝ)| + 4) / Real.log 2) * Real.log (n : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hst_hi (le_of_lt hn_pos)
      rw [add_div] at h1
      have h2 : ((n : ℝ) / Real.log 2) * (Real.log (n : ℝ) + Real.log (s : ℝ) - 1) / (n : ℝ) =
          (Real.log (n : ℝ) + Real.log (s : ℝ) - 1) / Real.log 2 := by field_simp [hn_pos.ne']
      rw [h2] at h1
      have h3 : (Real.log ((n : ℝ) + 1) + 1) / Real.log 2 / (n : ℝ) ≤
          (Real.log (n : ℝ) + 2) / Real.log 2 := by
        have hnn : 0 ≤ (Real.log ((n : ℝ) + 1) + 1) / Real.log 2 :=
          div_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)]) (le_of_lt hlog2)
        have ha : (Real.log ((n : ℝ) + 1) + 1) / Real.log 2 / (n : ℝ) ≤
            (Real.log ((n : ℝ) + 1) + 1) / Real.log 2 := by rw [div_le_iff₀ hn_pos]; nlinarith
        exact ha.trans (div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog2))
      have hlogs_le : Real.log (s : ℝ) ≤ |Real.log (s : ℝ)| := le_abs_self _
      have h4 : (Real.log (n : ℝ) + Real.log (s : ℝ) - 1) + (Real.log (n : ℝ) + 2) ≤
          (|Real.log (s : ℝ)| + 4) * Real.log (n : ℝ) := by
        have : 0 ≤ |Real.log (s : ℝ)| := abs_nonneg _
        nlinarith
      have h5 := div_le_div_of_nonneg_right h4 (le_of_lt hlog2)
      rw [add_div] at h5
      have h6 : (|Real.log (s : ℝ)| + 4) * Real.log (n : ℝ) / Real.log 2 =
          ((|Real.log (s : ℝ)| + 4) / Real.log 2) * Real.log (n : ℝ) := by ring
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      have hlog2n : 0 ≤ Real.logb 2 (n : ℝ) := by rw [Real.logb]; exact div_nonneg (le_of_lt hlogn_pos) (le_of_lt hlog2)
      have hcf : 0 ≤ P.Cf / (mMinus n : ℝ) ^ 6 := div_nonneg P.Cf_nonneg (by positivity)
      positivity)]
    have hlog2n : Real.logb 2 (n : ℝ) = Real.log (n : ℝ) / Real.log 2 := rfl
    rw [hlog2n]
    have hcf : 0 ≤ P.Cf / (mMinus n : ℝ) ^ 6 := div_nonneg P.Cf_nonneg (by positivity)
    have hprod : (P.Cf / (mMinus n : ℝ) ^ 6) * (PosMarkov.idealLZ78Cost s n / (n : ℝ)) *
        (Real.log (n : ℝ) / Real.log 2) ≤
        (P.Cf / (mMinus n : ℝ) ^ 6) * (((|Real.log (s : ℝ)| + 4) / Real.log 2) * Real.log (n : ℝ)) *
          (Real.log (n : ℝ) / Real.log 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost_div hcf) (by positivity)
    have heq1 : (P.Cf / (mMinus n : ℝ) ^ 6) * PosMarkov.idealLZ78Cost s n / (n : ℝ) *
        (Real.log (n : ℝ) / Real.log 2) =
        (P.Cf / (mMinus n : ℝ) ^ 6) * (PosMarkov.idealLZ78Cost s n / (n : ℝ)) *
        (Real.log (n : ℝ) / Real.log 2) := by ring
    have heq2 : (P.Cf / (mMinus n : ℝ) ^ 6) * (((|Real.log (s : ℝ)| + 4) / Real.log 2) * Real.log (n : ℝ)) *
          (Real.log (n : ℝ) / Real.log 2) =
        Kfail * ((P.Cf / (mMinus n : ℝ) ^ 6) * (Real.log (n : ℝ)) ^ 2) := by
      dsimp [Kfail]; ring
    linarith
  -- Now prove both `target n - ε < P.rho n * log₂ n` and `P.rho n * log₂ n < target n + ε` eventually!
  have hlow_ev : ∀ᶠ n : ℕ in atTop,
      target n - ε < P.rho n * Real.logb 2 (n : ℝ) := by
    filter_upwards [hbrack_lo, eventually_ge_atTop 3, hmPlus_top.eventually_ge_atTop 1, hden_pos,
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hlog_plus δ hδ),
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hratD_plus ηD hηD_pos),
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hlog2_div_n (ε * M.entropyRate / (64 * C_scale * (|Real.log (s : ℝ)| + 5))) (by positivity)),
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hfail_plus_lim (ε / 4) (by positivity)),
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop |>.eventually_gt_atTop (|Real.log (s : ℝ)| + KB + δ + 4),
      hy_top.eventually_gt_atTop (δ + 2)]
      with n hlo hn hm1 ⟨_, hd2⟩ hl hrD hln2 hfail hln_big hy_big
    dsimp only [Function.comp_def] at hln_big
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    let D := PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) + δ
    have hD_pos : 0 < D := by dsimp [D]; linarith
    have hm_ge : (n : ℝ) * M.entropyRate / D - 1 ≤ (mPlus n : ℝ) := le_of_lt (Nat.sub_one_lt_floor _)
    have hst := (idealLZ78Cost_sandwich (s := s) hm1).1
    have hrho_ge : (((mPlus n : ℝ) / Real.log 2) * (Real.log (mPlus n : ℝ) + Real.log (s : ℝ) - 1) / (n : ℝ) -
        M.entropyRate / Real.log 2) * Real.logb 2 (n : ℝ) -
        (P.Cf / (mPlus n : ℝ) ^ 6) * PosMarkov.idealLZ78Cost s (mPlus n) / (n : ℝ) * Real.logb 2 (n : ℝ) ≤
        P.rho n * Real.logb 2 (n : ℝ) := by
      have hlog2n_nn : 0 ≤ Real.logb 2 (n : ℝ) := by
        rw [Real.logb]; exact div_nonneg (le_of_lt hlogn_pos) (le_of_lt hlog2)
      have h1 : (PosMarkov.idealLZ78Cost s (mPlus n) -
          (P.Cf / (mPlus n : ℝ) ^ 6) * PosMarkov.idealLZ78Cost s (mPlus n)) / (n : ℝ) -
          M.entropyRate / Real.log 2 ≤ P.rho n := by
        have hdiv := div_le_div_of_nonneg_right hlo (le_of_lt hn_pos)
        rw [mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
        have hsub : (1 - P.Cf / (mPlus n : ℝ) ^ 6) * PosMarkov.idealLZ78Cost s (mPlus n) =
            PosMarkov.idealLZ78Cost s (mPlus n) - (P.Cf / (mPlus n : ℝ) ^ 6) * PosMarkov.idealLZ78Cost s (mPlus n) := by ring
        rw [hsub] at hdiv; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hlog2n_nn
      have h3 : ((mPlus n : ℝ) / Real.log 2) * (Real.log (mPlus n : ℝ) + Real.log (s : ℝ) - 1) / (n : ℝ) ≤
          PosMarkov.idealLZ78Cost s (mPlus n) / (n : ℝ) :=
        div_le_div_of_nonneg_right hst (le_of_lt hn_pos)
      rw [sub_div] at h2
      nlinarith
    rw [halg n (mPlus n) D hn_pos hD_pos] at hrho_ge
    rw [Real.dist_eq, sub_zero] at hl hln2 hfail
    rw [Real.dist_eq] at hrD
    have hfail_lt : (P.Cf / (mPlus n : ℝ) ^ 6) * PosMarkov.idealLZ78Cost s (mPlus n) / (n : ℝ) *
        Real.logb 2 (n : ℝ) < ε / 4 := (abs_lt.mp hfail).2
    have hrat_lo : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) / D := by
      have : ηD ≤ 1 / 2 := min_le_left _ _
      linarith [(abs_lt.mp hrD).1]
    have hrat_hi : Real.log (n : ℝ) / D ≤ 3 / 2 := by
      have : ηD ≤ 1 / 2 := min_le_left _ _
      linarith [(abs_lt.mp hrD).2]
    have hD_le : D ≤ 2 * Real.log (n : ℝ) := by linarith [(le_div_iff₀ hD_pos).mp hrat_lo]
    have hlogm_le : Real.log (mPlus n : ℝ) + Real.log (s : ℝ) - 1 ≤ (|Real.log (s : ℝ)| + 5) * Real.log (n : ℝ) := by
      have hB : -KB ≤ B (PosMarkov.ySeq M.entropyRate n) := neg_le_of_abs_le (hKB _)
      have hy_le : PosMarkov.ySeq M.entropyRate n ≤ D + KB := by dsimp [D]; linarith
      have hlogs_le : Real.log (s : ℝ) ≤ |Real.log (s : ℝ)| := le_abs_self _
      have : 0 ≤ |Real.log (s : ℝ)| := abs_nonneg _
      nlinarith [(abs_lt.mp hl).2]
    have hlogm_nn : 0 ≤ Real.log (mPlus n : ℝ) + Real.log (s : ℝ) - 1 := by
      have h1 : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg (by exact_mod_cast (by have := M.hs; omega : 1 ≤ s))
      have h2 : 0 ≤ Real.log (mPlus n : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
      have hB : B (PosMarkov.ySeq M.entropyRate n) ≤ KB := le_of_abs_le (hKB _)
      linarith [(abs_lt.mp hl).1]
    have hr_ge : 1 - D / ((n : ℝ) * M.entropyRate) ≤ (mPlus n : ℝ) * D / ((n : ℝ) * M.entropyRate) := by
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm_ge (le_of_lt hD_pos)) (by positivity : (0 : ℝ) ≤ (n : ℝ) * M.entropyRate)
      have hlhs : ((n : ℝ) * M.entropyRate / D - 1) * D / ((n : ℝ) * M.entropyRate) =
          1 - D / ((n : ℝ) * M.entropyRate) := by field_simp [hD_pos.ne', hn_pos.ne', hh.ne']
      linarith
    have hrem_small : (D / ((n : ℝ) * M.entropyRate)) * (Real.log (mPlus n : ℝ) + Real.log (s : ℝ) - 1) <
        ε / (8 * C_scale) := by
      have h1 : (D / ((n : ℝ) * M.entropyRate)) * (Real.log (mPlus n : ℝ) + Real.log (s : ℝ) - 1) ≤
          (2 * (|Real.log (s : ℝ)| + 5) / M.entropyRate) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by
        have ha : D * (Real.log (mPlus n : ℝ) + Real.log (s : ℝ) - 1) ≤
            (2 * Real.log (n : ℝ)) * ((|Real.log (s : ℝ)| + 5) * Real.log (n : ℝ)) :=
          mul_le_mul hD_le hlogm_le hlogm_nn (by positivity)
        have hb := div_le_div_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ (n : ℝ) * M.entropyRate)
        convert hb using 1 <;> ring
      have h2 : (Real.log (n : ℝ)) ^ 2 / (n : ℝ) < ε * M.entropyRate / (64 * C_scale * (|Real.log (s : ℝ)| + 5)) :=
        (abs_lt.mp hln2).2
      have h3 : (2 * (|Real.log (s : ℝ)| + 5) / M.entropyRate) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) <
          (2 * (|Real.log (s : ℝ)| + 5) / M.entropyRate) *
            (ε * M.entropyRate / (64 * C_scale * (|Real.log (s : ℝ)| + 5))) :=
        mul_lt_mul_of_pos_left h2 (by positivity)
      have h4 : (2 * (|Real.log (s : ℝ)| + 5) / M.entropyRate) *
          (ε * M.entropyRate / (64 * C_scale * (|Real.log (s : ℝ)| + 5))) = ε / (32 * C_scale) := by
        field_simp [hh.ne', hC_pos.ne', (by positivity : |Real.log (s : ℝ)| + 5 ≠ 0)]; ring
      have h5 : ε / (32 * C_scale) < ε / (8 * C_scale) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    have hbracket : (Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n)) - 2 * δ - ε / (8 * C_scale) <
        ((mPlus n : ℝ) * D / ((n : ℝ) * M.entropyRate)) * (Real.log (mPlus n : ℝ) + Real.log (s : ℝ) - 1) - D := by
      have h1 : (1 - D / ((n : ℝ) * M.entropyRate)) * (Real.log (mPlus n : ℝ) + Real.log (s : ℝ) - 1) ≤
          ((mPlus n : ℝ) * D / ((n : ℝ) * M.entropyRate)) * (Real.log (mPlus n : ℝ) + Real.log (s : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hr_ge hlogm_nn
      dsimp [D] at h1 ⊢
      linarith [(abs_lt.mp hl).1]
    -- Multiply by `C_scale * (log n / D)` and compare with `target n`:
    have hdiff_rat : C_scale * |Real.log (n : ℝ) / D - 1| * |Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n)| <
        ε / 8 := by
      have hB_abs : |Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n)| ≤ Mbound := by
        have := hKB (PosMarkov.ySeq M.entropyRate n)
        have htri := abs_sub (Real.log (s : ℝ) - 1) (B (PosMarkov.ySeq M.entropyRate n))
        dsimp [Mbound]; linarith
      have h1 : |Real.log (n : ℝ) / D - 1| < ε / (16 * C_scale * Mbound) :=
        lt_of_lt_of_le hrD (min_le_right _ _)
      have h2 : C_scale * |Real.log (n : ℝ) / D - 1| * Mbound <
          C_scale * (ε / (16 * C_scale * Mbound)) * Mbound := by
        refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h1 hC_pos) hMbound_pos
      have h3 : C_scale * (ε / (16 * C_scale * Mbound)) * Mbound = ε / 16 := by
        field_simp [hC_pos.ne', hMbound_pos.ne']
      have h4 : C_scale * |Real.log (n : ℝ) / D - 1| * |Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n)| ≤
          C_scale * |Real.log (n : ℝ) / D - 1| * Mbound :=
        mul_le_mul_of_nonneg_left hB_abs (by positivity)
      linarith
    have hCδ : C_scale * (2 * δ) = ε / 4 := by dsimp [δ]; field_simp [hC_pos.ne']; ring
    have hprod_lo : C_scale * (Real.log (n : ℝ) / D) *
        ((Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n)) - 2 * δ - ε / (8 * C_scale)) <
        C_scale * (Real.log (n : ℝ) / D) *
        (((mPlus n : ℝ) * D / ((n : ℝ) * M.entropyRate)) * (Real.log (mPlus n : ℝ) + Real.log (s : ℝ) - 1) - D) :=
      mul_lt_mul_of_pos_left hbracket (by positivity)
    have hsplit : C_scale * (Real.log (n : ℝ) / D) *
        ((Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n)) - 2 * δ - ε / (8 * C_scale)) =
        target n + C_scale * (Real.log (n : ℝ) / D - 1) *
          (Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n)) -
          (Real.log (n : ℝ) / D) * (C_scale * (2 * δ) + ε / 8) := by
      dsimp [target]; field_simp [hC_pos.ne']; ring
    have hterm_ge : -C_scale * |Real.log (n : ℝ) / D - 1| * |Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n)| ≤
        C_scale * (Real.log (n : ℝ) / D - 1) * (Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n)) := by
      have h1 := neg_abs_le ((Real.log (n : ℝ) / D - 1) * (Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n)))
      rw [abs_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hC_pos)
      linarith
    have hrat_mul : (Real.log (n : ℝ) / D) * (ε / 4 + ε / 8) ≤ (3 / 2 : ℝ) * (ε / 4 + ε / 8) :=
      mul_le_mul_of_nonneg_right hrat_hi (by positivity)
    rw [hsplit, hCδ] at hprod_lo
    linarith
  have hup_ev : ∀ᶠ n : ℕ in atTop,
      P.rho n * Real.logb 2 (n : ℝ) < target n + ε := by
    filter_upwards [hbrack_hi, eventually_ge_atTop 3, hmMinus_top.eventually_ge_atTop 1, hden_pos,
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hlog_minus δ hδ),
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hratD_minus ηD hηD_pos),
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hlog2_div_n (ε * M.entropyRate * (Real.log 2) ^ 2 / (64 * (C_scale * (Real.log 2) ^ 2 + 1) * (|Real.log (s : ℝ)| + 5))) (by positivity)),
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hfail_minus_lim (ε / 4) (by positivity)),
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop |>.eventually_gt_atTop (|Real.log (s : ℝ)| + KB + δ + 4),
      hy_top.eventually_gt_atTop (δ + 2)]
      with n hhi hn hm1 ⟨hd1, _⟩ hl hrD hln2 hfail hln_big hy_big
    dsimp only [Function.comp_def] at hln_big
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    let D := PosMarkov.ySeq M.entropyRate n + B (PosMarkov.ySeq M.entropyRate n) - δ
    have hD_pos : 0 < D := by dsimp [D]; linarith
    have hm_le : (mMinus n : ℝ) ≤ (n : ℝ) * M.entropyRate / D + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hst := (idealLZ78Cost_sandwich (s := s) hm1).2
    have hrho_le : P.rho n * Real.logb 2 (n : ℝ) ≤
        (((mMinus n : ℝ) / Real.log 2) * (Real.log (mMinus n : ℝ) + Real.log (s : ℝ) - 1) / (n : ℝ) -
          M.entropyRate / Real.log 2) * Real.logb 2 (n : ℝ) +
        ((Real.log ((mMinus n : ℝ) + 1) + 1) / Real.log 2) / (n : ℝ) * Real.logb 2 (n : ℝ) +
        (P.Cf / (mMinus n : ℝ) ^ 6) * PosMarkov.idealLZ78Cost s n / (n : ℝ) * Real.logb 2 (n : ℝ) := by
      have hlog2n_nn : 0 ≤ Real.logb 2 (n : ℝ) := by
        rw [Real.logb]; exact div_nonneg (le_of_lt hlogn_pos) (le_of_lt hlog2)
      have h1 : P.rho n ≤ PosMarkov.idealLZ78Cost s (mMinus n) / (n : ℝ) +
          (P.Cf / (mMinus n : ℝ) ^ 6) * PosMarkov.idealLZ78Cost s n / (n : ℝ) -
          M.entropyRate / Real.log 2 := by
        have hdiv := div_le_div_of_nonneg_right hhi (le_of_lt hn_pos)
        rw [mul_div_cancel_left₀ _ hn_pos.ne', add_div] at hdiv
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hlog2n_nn
      have h3 := div_le_div_of_nonneg_right hst (le_of_lt hn_pos)
      rw [add_div] at h3
      nlinarith
    rw [halg n (mMinus n) D hn_pos hD_pos] at hrho_le
    rw [Real.dist_eq, sub_zero] at hl hln2 hfail
    rw [Real.dist_eq] at hrD
    have hfail_lt : (P.Cf / (mMinus n : ℝ) ^ 6) * PosMarkov.idealLZ78Cost s n / (n : ℝ) *
        Real.logb 2 (n : ℝ) < ε / 4 := (abs_lt.mp hfail).2
    have hrat_lo : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) / D := by
      have : ηD ≤ 1 / 2 := min_le_left _ _; linarith [(abs_lt.mp hrD).1]
    have hrat_hi : Real.log (n : ℝ) / D ≤ 3 / 2 := by
      have : ηD ≤ 1 / 2 := min_le_left _ _; linarith [(abs_lt.mp hrD).2]
    have hD_le : D ≤ 2 * Real.log (n : ℝ) := by linarith [(le_div_iff₀ hD_pos).mp hrat_lo]
    have hlogm_le : Real.log (mMinus n : ℝ) + Real.log (s : ℝ) - 1 ≤ (|Real.log (s : ℝ)| + 5) * Real.log (n : ℝ) := by
      have hB : -KB ≤ B (PosMarkov.ySeq M.entropyRate n) := neg_le_of_abs_le (hKB _)
      have hy_le : PosMarkov.ySeq M.entropyRate n ≤ D + KB + δ := by dsimp [D]; linarith
      have hlogs_le : Real.log (s : ℝ) ≤ |Real.log (s : ℝ)| := le_abs_self _
      have : 0 ≤ |Real.log (s : ℝ)| := abs_nonneg _
      nlinarith [(abs_lt.mp hl).2]
    have hlogm_nn : 0 ≤ Real.log (mMinus n : ℝ) + Real.log (s : ℝ) - 1 := by
      have h1 : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg (by exact_mod_cast (by have := M.hs; omega : 1 ≤ s))
      have h2 : 0 ≤ Real.log (mMinus n : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
      have hB : B (PosMarkov.ySeq M.entropyRate n) ≤ KB := le_of_abs_le (hKB _)
      linarith [(abs_lt.mp hl).1]
    have hr_le : (mMinus n : ℝ) * D / ((n : ℝ) * M.entropyRate) ≤ 1 + D / ((n : ℝ) * M.entropyRate) := by
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm_le (le_of_lt hD_pos)) (by positivity : (0 : ℝ) ≤ (n : ℝ) * M.entropyRate)
      have hrhs : ((n : ℝ) * M.entropyRate / D + 1) * D / ((n : ℝ) * M.entropyRate) =
          1 + D / ((n : ℝ) * M.entropyRate) := by field_simp [hD_pos.ne', hn_pos.ne', hh.ne']
      linarith
    have hrem_small : (D / ((n : ℝ) * M.entropyRate)) * (Real.log (mMinus n : ℝ) + Real.log (s : ℝ) - 1) <
        ε / (16 * C_scale) := by
      have h1 : (D / ((n : ℝ) * M.entropyRate)) * (Real.log (mMinus n : ℝ) + Real.log (s : ℝ) - 1) ≤
          (2 * (|Real.log (s : ℝ)| + 5) / M.entropyRate) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by
        have ha : D * (Real.log (mMinus n : ℝ) + Real.log (s : ℝ) - 1) ≤
            (2 * Real.log (n : ℝ)) * ((|Real.log (s : ℝ)| + 5) * Real.log (n : ℝ)) :=
          mul_le_mul hD_le hlogm_le hlogm_nn (by positivity)
        have hb := div_le_div_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ (n : ℝ) * M.entropyRate)
        convert hb using 1 <;> ring
      have h2 : (Real.log (n : ℝ)) ^ 2 / (n : ℝ) <
          ε * M.entropyRate * (Real.log 2) ^ 2 / (64 * (C_scale * (Real.log 2) ^ 2 + 1) * (|Real.log (s : ℝ)| + 5)) :=
        (abs_lt.mp hln2).2
      have h3 : (2 * (|Real.log (s : ℝ)| + 5) / M.entropyRate) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) <
          (2 * (|Real.log (s : ℝ)| + 5) / M.entropyRate) *
            (ε * M.entropyRate * (Real.log 2) ^ 2 / (64 * (C_scale * (Real.log 2) ^ 2 + 1) * (|Real.log (s : ℝ)| + 5))) :=
        mul_lt_mul_of_pos_left h2 (by positivity)
      have h4 : (2 * (|Real.log (s : ℝ)| + 5) / M.entropyRate) *
          (ε * M.entropyRate * (Real.log 2) ^ 2 / (64 * (C_scale * (Real.log 2) ^ 2 + 1) * (|Real.log (s : ℝ)| + 5))) ≤
          ε / (32 * C_scale) := by
        have hpos1 : 0 < C_scale * (Real.log 2) ^ 2 + 1 := by positivity
        have hpos2 : 0 < |Real.log (s : ℝ)| + 5 := by positivity
        have heq : (2 * (|Real.log (s : ℝ)| + 5) / M.entropyRate) *
            (ε * M.entropyRate * (Real.log 2) ^ 2 / (64 * (C_scale * (Real.log 2) ^ 2 + 1) * (|Real.log (s : ℝ)| + 5))) =
            ε * (Real.log 2) ^ 2 / (32 * (C_scale * (Real.log 2) ^ 2 + 1)) := by
          field_simp [hh.ne', hpos1.ne', hpos2.ne']; ring
        rw [heq]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : 0 ≤ ε * (Real.log 2) ^ 2 := by positivity
        have h32 : ε * (Real.log 2) ^ 2 * (32 * C_scale) ≤ ε * (32 * (C_scale * (Real.log 2) ^ 2 + 1)) := by
          have : ε * (32 * (C_scale * (Real.log 2) ^ 2 + 1)) - ε * (Real.log 2) ^ 2 * (32 * C_scale) = 32 * ε := by ring
          linarith only [this, hε]
        exact h32
      have h5 : ε / (32 * C_scale) < ε / (16 * C_scale) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have : ε * (32 * C_scale) - ε * (16 * C_scale) = 16 * ε * C_scale := by ring
        have : 0 < 16 * ε * C_scale := by positivity
        linarith only [this, ‹ε * (32 * C_scale) - ε * (16 * C_scale) = 16 * ε * C_scale›]
      linarith only [h1, h3, h4, h5]
    have hstir_small : ((Real.log ((mMinus n : ℝ) + 1) + 1) / Real.log 2) / (n : ℝ) * Real.logb 2 (n : ℝ) < ε / 8 := by
      have hmpos : (0 : ℝ) < mMinus n := by exact_mod_cast (by omega : 0 < mMinus n)
      have hlogmp1 : Real.log ((mMinus n : ℝ) + 1) ≤ Real.log (mMinus n : ℝ) + 1 := by
        have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((mMinus n : ℝ) + 1) / (mMinus n : ℝ))
        rw [Real.log_div (by positivity) hmpos.ne'] at h1
        have h2 : ((mMinus n : ℝ) + 1) / (mMinus n : ℝ) - 1 = 1 / (mMinus n : ℝ) := by field_simp; ring
        have h3 : 1 / (mMinus n : ℝ) ≤ 1 := by rw [div_le_one hmpos]; exact_mod_cast hm1
        linarith
      have hlogm_only : Real.log (mMinus n : ℝ) + 2 ≤ (|Real.log (s : ℝ)| + 5) * Real.log (n : ℝ) := by
        have hB : -KB ≤ B (PosMarkov.ySeq M.entropyRate n) := neg_le_of_abs_le (hKB _)
        have hy_le : PosMarkov.ySeq M.entropyRate n ≤ D + KB + δ := by dsimp [D]; linarith
        have : 0 ≤ |Real.log (s : ℝ)| := abs_nonneg _
        nlinarith [(abs_lt.mp hl).2]
      have h1 : ((Real.log ((mMinus n : ℝ) + 1) + 1) / Real.log 2) / (n : ℝ) * Real.logb 2 (n : ℝ) ≤
          ((|Real.log (s : ℝ)| + 5) / (Real.log 2) ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by
        have hlog2n : Real.logb 2 (n : ℝ) = Real.log (n : ℝ) / Real.log 2 := rfl
        rw [hlog2n]
        have ha : (Real.log ((mMinus n : ℝ) + 1) + 1) * Real.log (n : ℝ) ≤
            ((|Real.log (s : ℝ)| + 5) * Real.log (n : ℝ)) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlogn_pos)
        have hb := div_le_div_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ (n : ℝ) * (Real.log 2) ^ 2)
        convert hb using 1 <;> ring
      have h2 : (Real.log (n : ℝ)) ^ 2 / (n : ℝ) <
          ε * M.entropyRate * (Real.log 2) ^ 2 / (64 * (C_scale * (Real.log 2) ^ 2 + 1) * (|Real.log (s : ℝ)| + 5)) :=
        (abs_lt.mp hln2).2
      have h3 : ((|Real.log (s : ℝ)| + 5) / (Real.log 2) ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) <
          ((|Real.log (s : ℝ)| + 5) / (Real.log 2) ^ 2) *
            (ε * M.entropyRate * (Real.log 2) ^ 2 / (64 * (C_scale * (Real.log 2) ^ 2 + 1) * (|Real.log (s : ℝ)| + 5))) :=
        mul_lt_mul_of_pos_left h2 (by positivity)
      have h4 : ((|Real.log (s : ℝ)| + 5) / (Real.log 2) ^ 2) *
          (ε * M.entropyRate * (Real.log 2) ^ 2 / (64 * (C_scale * (Real.log 2) ^ 2 + 1) * (|Real.log (s : ℝ)| + 5))) ≤
          ε / 64 := by
        have hpos1 : 0 < C_scale * (Real.log 2) ^ 2 + 1 := by positivity
        have hpos2 : 0 < |Real.log (s : ℝ)| + 5 := by positivity
        have heq : ((|Real.log (s : ℝ)| + 5) / (Real.log 2) ^ 2) *
            (ε * M.entropyRate * (Real.log 2) ^ 2 / (64 * (C_scale * (Real.log 2) ^ 2 + 1) * (|Real.log (s : ℝ)| + 5))) =
            ε * M.entropyRate / (64 * (M.entropyRate + 1)) := by
          have hCeq : C_scale * (Real.log 2) ^ 2 = M.entropyRate := by
            dsimp [C_scale]; field_simp [hlog2.ne']
          rw [hCeq]
          field_simp [hlog2.ne', hpos2.ne', (by positivity : M.entropyRate + 1 ≠ 0)]
        rw [heq]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : ε * (64 * (M.entropyRate + 1)) - ε * M.entropyRate * 64 = 64 * ε := by ring
        linarith only [this, hε]
      have h5 : ε / 64 < ε / 8 := by linarith only [hε]
      linarith only [h1, h3, h4, h5]
    have hbracket : ((mMinus n : ℝ) * D / ((n : ℝ) * M.entropyRate)) * (Real.log (mMinus n : ℝ) + Real.log (s : ℝ) - 1) - D <
        (Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n)) + 2 * δ + ε / (16 * C_scale) := by
      have h1 : ((mMinus n : ℝ) * D / ((n : ℝ) * M.entropyRate)) * (Real.log (mMinus n : ℝ) + Real.log (s : ℝ) - 1) ≤
          (1 + D / ((n : ℝ) * M.entropyRate)) * (Real.log (mMinus n : ℝ) + Real.log (s : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hr_le hlogm_nn
      dsimp [D] at h1 ⊢
      linarith [(abs_lt.mp hl).2]
    have hdiff_rat : C_scale * |Real.log (n : ℝ) / D - 1| * |Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n)| <
        ε / 8 := by
      have hB_abs : |Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n)| ≤ Mbound := by
        have := hKB (PosMarkov.ySeq M.entropyRate n)
        have htri := abs_sub (Real.log (s : ℝ) - 1) (B (PosMarkov.ySeq M.entropyRate n))
        dsimp [Mbound]; linarith
      have h1 : |Real.log (n : ℝ) / D - 1| < ε / (16 * C_scale * Mbound) :=
        lt_of_lt_of_le hrD (min_le_right _ _)
      have h2 : C_scale * |Real.log (n : ℝ) / D - 1| * Mbound <
          C_scale * (ε / (16 * C_scale * Mbound)) * Mbound :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h1 hC_pos) hMbound_pos
      have h3 : C_scale * (ε / (16 * C_scale * Mbound)) * Mbound = ε / 16 := by
        field_simp [hC_pos.ne', hMbound_pos.ne']
      have h4 : C_scale * |Real.log (n : ℝ) / D - 1| * |Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n)| ≤
          C_scale * |Real.log (n : ℝ) / D - 1| * Mbound :=
        mul_le_mul_of_nonneg_left hB_abs (by positivity)
      linarith
    have hCδ : C_scale * (2 * δ) = ε / 4 := by dsimp [δ]; field_simp [hC_pos.ne']; ring
    have hprod_hi : C_scale * (Real.log (n : ℝ) / D) *
        (((mMinus n : ℝ) * D / ((n : ℝ) * M.entropyRate)) * (Real.log (mMinus n : ℝ) + Real.log (s : ℝ) - 1) - D) <
        C_scale * (Real.log (n : ℝ) / D) *
        ((Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n)) + 2 * δ + ε / (16 * C_scale)) :=
      mul_lt_mul_of_pos_left hbracket (by positivity)
    have hsplit : C_scale * (Real.log (n : ℝ) / D) *
        ((Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n)) + 2 * δ + ε / (16 * C_scale)) =
        target n + C_scale * (Real.log (n : ℝ) / D - 1) *
          (Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n)) +
          (Real.log (n : ℝ) / D) * (C_scale * (2 * δ) + ε / 16) := by
      dsimp [target]; field_simp [hC_pos.ne']; ring
    have hterm_le : C_scale * (Real.log (n : ℝ) / D - 1) * (Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n)) ≤
        C_scale * |Real.log (n : ℝ) / D - 1| * |Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n)| := by
      have h1 := le_abs_self ((Real.log (n : ℝ) / D - 1) * (Real.log (s : ℝ) - 1 - B (PosMarkov.ySeq M.entropyRate n)))
      rw [abs_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hC_pos)
      linarith
    have hrat_mul : (Real.log (n : ℝ) / D) * (ε / 4 + ε / 16) ≤ (3 / 2 : ℝ) * (ε / 4 + ε / 16) :=
      mul_le_mul_of_nonneg_right hrat_hi (by positivity)
    rw [hsplit, hCδ] at hprod_hi
    linarith only [hrho_le, hprod_hi, hterm_le, hdiff_rat, hrat_mul, hstir_small, hfail_lt, hε]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlow_ev.and hup_ev)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hlo, hhi⟩ := hN n hn
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

/-! ### 5. Theorem 1 (`th:profile`): Complete Redundancy Profile and Cluster Interval -/

/-- Helper: every continuous `d`-periodic (`d > 0`) function on `ℝ` is uniformly continuous
and bounded. -/
lemma uniformContinuous_and_bdd_of_periodic {f : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hf : Continuous f) (hper : ∀ x, f (x + d) = f x) :
    UniformContinuous f ∧ ∃ K : ℝ, ∀ x, |f x| ≤ K := by
  have hper_int : ∀ (k : ℤ) (x : ℝ), f (x + k * d) = f x := by
    intro k x
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have : x + ↑(n + 1 : ℤ) * d = (x + (n : ℤ) * d) + d := by push_cast; ring
      rw [this, hper, ih]
    | pred n ih =>
      have : x + ↑((-n : ℤ) - 1) * d + d = x + (-n : ℤ) * d := by push_cast; ring
      rw [← hper, this, ih]
  have hred : ∀ x : ℝ, ∃ y ∈ Set.Icc 0 d, f x = f y := by
    intro x
    let k : ℤ := ⌊x / d⌋
    refine ⟨x - k * d, ⟨?_, ?_⟩, ?_⟩
    · linarith [(le_div_iff₀ hd).mp (Int.floor_le (x / d))]
    · linarith [(div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x / d))]
    · have : x - (k : ℝ) * d = x + ((-k : ℤ) : ℝ) * d := by push_cast; ring
      rw [this, hper_int]
  -- Boundedness on `[0, d]`:
  have hbdd : ∃ K : ℝ, ∀ x, |f x| ≤ K := by
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := d)).exists_bound_of_continuousOn hf.continuousOn
    refine ⟨K, fun x => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hred x
    rw [hxy]
    simpa [Real.norm_eq_abs] using hK y hy
  -- Uniform continuity on `[-d, 2d]` extends to all of `ℝ` by `d`-periodicity:
  have huc_comp : UniformContinuousOn f (Set.Icc (-d) (2 * d)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuous_iff]
  refine ⟨fun ε hε => ?_, hbdd⟩
  obtain ⟨δ0, hδ0, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc_comp ε hε
  refine ⟨min δ0 d, lt_min hδ0 hd, fun x y hxy => ?_⟩
  let k : ℤ := ⌊x / d⌋
  let x' := x - (k : ℝ) * d
  let y' := y - (k : ℝ) * d
  have hx' : x' ∈ Set.Icc (-d) (2 * d) := by
    have h1 : 0 ≤ x' := by linarith [(le_div_iff₀ hd).mp (Int.floor_le (x / d))]
    have h2 : x' ≤ d := by linarith [(div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x / d))]
    exact ⟨by linarith, by linarith⟩
  have hdist' : dist x' y' < min δ0 d := by
    simpa [Real.dist_eq, x', y'] using hxy
  have hy' : y' ∈ Set.Icc (-d) (2 * d) := by
    have h1 : 0 ≤ x' := by linarith [(le_div_iff₀ hd).mp (Int.floor_le (x / d))]
    have h2 : x' ≤ d := by linarith [(div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x / d))]
    rw [Real.dist_eq, abs_lt] at hdist'
    have hlt_d : min δ0 d ≤ d := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  have hfx : f x' = f x := by
    have : x' = x + ((-k : ℤ) : ℝ) * d := by dsimp [x']; push_cast; ring
    rw [this, hper_int]
  have hfy : f y' = f y := by
    have : y' = y + ((-k : ℤ) : ℝ) * d := by dsimp [y']; push_cast; ring
    rw [this, hper_int]
  rw [← hfx, ← hfy]
  exact hmod x' hx' y' hy' (lt_of_lt_of_le hdist' (min_le_left _ _))

/-- **Theorem 1 (`th:profile`) — General Markov Redundancy Profile and Cluster Interval:**
For every strictly positive stochastic matrix `M : PosMarkov s` (`s ≥ 2`), continuous
asymptotic profiles `(A_i, T_i)` (constant in the nonlattice case, `d`-periodic in the lattice
case) satisfying the `ε`-floor mark increment property, and the adaptive parser bracketing
estimates:
1. There is a unique continuous probability row `q(x)` solving `q(x) = ∑_i q_i(x) T_i(x + log q_i(x))`,
   and the redundancy profile `B(x) = ∑_i q_i(x) (log q_i(x) + h A_i(x + log q_i(x)))` is
   continuous and shares the constancy/periodicity of `(A_i, T_i)`.
2. `ρ_n log₂ n = (h / (log 2)²) (log s - 1 - B(y_n)) + o(1)` with `y_n = log(n h / log n)`.
3. The set of subsequential limits (cluster set) of `ρ_n log₂ n` equals the full closed interval
   `Set.range (fun x => (h / (log 2)²) (log s - 1 - B x))`.
4. In the nonlattice case (`T_i ≡ t`, `A_i ≡ A_* + b_i`), `q(x) = t` and
   `B(x) = h A_* + ∑_i t_i (log t_i + h b_i)` are explicit constants, so `ρ_n log₂ n` converges. -/
theorem theorem_profile {s : ℕ} (M : PosMarkov s)
    {A : Fin s → ℝ → ℝ} {T : Fin s → ℝ → (Fin s → ℝ)}
    (hA : ∀ i, Continuous (A i)) (hT : M.MarkProfileHyp T)
    (hper_or_const :
      (∃ (Astar : ℝ) (t : Fin s → ℝ), (∀ i x, A i x = Astar + M.fundCol i) ∧ (∀ i x, T i x = t)) ∨
      (∃ d : ℝ, 0 < d ∧ (∀ i x, A i (x + d) = A i x) ∧ (∀ i x, T i (x + d) = T i x)))
    (P : AdaptiveParserAsymptotics M (M.profileB hT A)) :
    let q := M.balanceFixedPoint hT
    let B := M.profileB hT A
    let F : ℝ → ℝ := fun x => (M.entropyRate / (Real.log 2) ^ 2) * (Real.log (s : ℝ) - 1 - B x)
    Continuous q ∧ Continuous B ∧
    (∀ x, PosMarkov.IsProbVec (q x) ∧ PosMarkov.balanceMap T x (q x) = q x) ∧
    Tendsto (fun n : ℕ => P.rho n * Real.logb 2 (n : ℝ) - F (PosMarkov.ySeq M.entropyRate n))
      atTop (𝓝 0) ∧
    { L : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k => P.rho (φ k) * Real.logb 2 ((φ k : ℕ) : ℝ)) atTop (𝓝 L) } =
      Set.range F ∧
    Set.range F = Set.Icc (sInf (Set.range F)) (sSup (Set.range F)) := by
  intro q B F
  have hq_cont : Continuous q := M.continuous_balanceFixedPoint hT
  have hB_cont : Continuous B := M.continuous_profileB hT hA
  have hF_cont : Continuous F := by
    dsimp [F]; exact continuous_const.mul (continuous_const.sub hB_cont)
  -- Unify constant case as `1`-periodic so we get uniform continuity, boundedness, and cluster set!
  have hex_per : ∃ d : ℝ, 0 < d ∧ ∀ x, B (x + d) = B x := by
    rcases hper_or_const with ⟨Astar, t, hAc, hTc⟩ | ⟨d, hd, hAp, hTp⟩
    · refine ⟨1, one_pos, fun x => ?_⟩
      dsimp [B]
      rw [M.profileB_nonlattice hT hTc hAc (x + 1), M.profileB_nonlattice hT hTc hAc x]
    · exact ⟨d, hd, fun x => M.profileB_periodic hT hTp hAp x⟩
  obtain ⟨d, hd, hBper⟩ := hex_per
  obtain ⟨hB_uc, hB_bdd⟩ := uniformContinuous_and_bdd_of_periodic hd hB_cont hBper
  have hexp := redundancy_expansion_of_bracketing M hB_uc hB_bdd P
  have hFper : ∀ x, F (x + d) = F x := fun x => by dsimp [F]; rw [hBper x]
  have hcluster := PosMarkov.clusterSet_periodic_eq_range hd hF_cont hFper
    (PosMarkov.tendsto_ySeq_atTop M.entropyRate_pos)
    (PosMarkov.tendsto_ySeq_diff_zero M.entropyRate_pos) hexp
  have hcluster_eq :
      { L : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun k => P.rho (φ k) * Real.logb 2 ((φ k : ℕ) : ℝ)) atTop (𝓝 L) } =
      { L : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun k => F (PosMarkov.ySeq M.entropyRate (φ k)) +
            (P.rho (φ k) * Real.logb 2 ((φ k : ℕ) : ℝ) - F (PosMarkov.ySeq M.entropyRate (φ k))))
            atTop (𝓝 L) } := by
    ext L; simp only [Set.mem_setOf_eq, add_sub_cancel]
  exact ⟨hq_cont, hB_cont,
    fun x => ⟨M.balanceFixedPoint_isProbVec hT x, M.balanceFixedPoint_eq hT x⟩,
    hexp, hcluster_eq.trans hcluster, PosMarkov.range_periodic_eq_Icc hd hF_cont hFper⟩

end InfoTheory.PaperProofs.MarkovLz78Oscillations

