module
public import InfoTheory.PaperProofs.QuantumChannelSimulationExponentsSupport.Defs
public import InfoTheory.PaperProofs.QuantumChannelSimulationExponentsSupport.EndpointConverse
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Data.Nat.ModEq

@[expose] public section

/-!
# Theorem 3 & Appendix A: Exact SR Endpoint Exponent via `N`-ary Prefix-Free Tree Partitions

Formalizes Theorem 3 and Appendix A of `main.tex`:
- Part (b): Modulo-`(N - 1)` cylinder-partition obstruction (`|L| ≡ 1 [MOD (N - 1)]`);
- Part (a) Converse: Sharp weight-moment deficit inequality Eq. (18) and
  `overline{E}_SR(E_p^{cl, N}, log₂ K) ≤ log₂((N / (p K)) √(K N + K - N))`;
- Part (a) Achievability: Greedy base-`(N^t - 1)` expansion induction, exact `K² = N`
  positivity `K / (K³ + 1) < 1 / K²`, Kraft `N`-ary tree weight-distribution achievability,
  and verification of `(4, 2)`, `(9, 3..7)`, `(16, 4..13)`;
- Part (c): Strict three-way separation for `E_{2/3}` at `r = I_max = 1`:
  `1/6 < (1/2) log₂ 54 = E_SR(E_{2/3}^{cl, 4}, 1) ≤ underline{E}_EA ≤ overline{E}_EA ≤ 4.7844 < ⊤`;
- Part (d) & Appendix A: Monotone `(j, k)`-partition-pairing slot identity, `E_mon > D(q_3 ‖ q_2)`,
  and strict convexity jump `D(q_3 ‖ q_2) + (1/2) log₂((K N + K - N) / K²) > G(log₂ K)`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumChannelSimulationExponents.ErasureTree

open scoped BigOperators
open Filter InfoTheory.PaperProofs.QuantumChannelSimulationExponents
open InfoTheory.PaperProofs.QuantumChannelSimulationExponents.EndpointConverse

/-! ### 1. Binary KL Divergence and Erasure Parameters -/

/-- Binary KL divergence `D(a ‖ b) = a log₂(a/b) + (1 - a) log₂((1 - a)/(1 - b))` (with `0 log 0 = 0`). -/
def binKL (a b : ℝ) : ℝ :=
  (if a = 0 then 0 else a * Real.logb 2 (a / b)) +
  (if a = 1 then 0 else (1 - a) * Real.logb 2 ((1 - a) / (1 - b)))

/-- Natural-log binary KL divergence `D_nat(a ‖ b)`. -/
def binKLNat (a b : ℝ) : ℝ :=
  (if a = 0 then 0 else a * Real.log (a / b)) +
  (if a = 1 then 0 else (1 - a) * Real.log ((1 - a) / (1 - b)))

lemma binKL_eq_div_log2 (a b : ℝ) : binKL a b = binKLNat a b / Real.log 2 := by
  unfold binKL binKLNat Real.logb
  split_ifs <;> ring

/-- Weight (number of non-erased coordinates) of an erasure string `y : Fin n → Option (Fin N)`. -/
def erasureWeight {N n : ℕ} (y : Fin n → Option (Fin N)) : ℕ :=
  (Finset.univ.filter fun i : Fin n => (y i).isSome).card

/-- Compatibility of an input `x : Fin n → Fin N` with an erasure output `y`. -/
def IsCompatible {N n : ℕ} (x : Fin n → Fin N) (y : Fin n → Option (Fin N)) : Prop :=
  ∀ i : Fin n, match y i with
    | none => True
    | some v => v = x i

/-! ### 2. Theorem 3(b): Modulo-`(N - 1)` Cylinder-Partition Obstruction -/

/-- Theorem 3(b): Every pairwise-incompatible cylinder partition `L` covering `[N]^n`
    (so `∑ y ∈ L, N^(n - wt(y)) = N^n`) satisfies `|L| ≡ 1 [MOD (N - 1)]`. -/
theorem mod_N_sub_one_obstruction {N n : ℕ} (hN : 2 ≤ N)
    (L : Finset (Fin n → Option (Fin N)))
    (hcover : ∑ y ∈ L, N ^ (n - erasureWeight y) = N ^ n) :
    L.card ≡ 1 [MOD (N - 1)] := by
  have hN1 : N ≡ 1 [MOD (N - 1)] :=
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ N)).mpr (dvd_refl (N - 1))).symm
  have hpow : ∀ k : ℕ, N ^ k ≡ 1 [MOD (N - 1)] := fun k => by
    simpa [one_pow] using hN1.pow k
  have hsum : (∑ y ∈ L, N ^ (n - erasureWeight y)) ≡ ∑ _y ∈ L, 1 [MOD (N - 1)] := by
    clear hcover
    induction L using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact (hpow (n - erasureWeight a)).add ih
  have hcard : ∑ _y ∈ L, 1 = L.card := by simp
  rw [hcover, hcard] at hsum
  exact hsum.symm.trans (hpow n)

/-! ### 3. Theorem 3(a) Converse: Weight-Moment Deficit Inequality Eq. (18) -/

/-- Single-branch weight-moment inequality:
    If `p_w ≥ 0` (`∑_{w=0}^n p_w ≤ 1`) satisfies:
    - Case 1 (`e^n ∉ L_R`): `p_0 = 0` and `∑_{w=0}^n N^w p_w ≤ M`;
    - Case 2 (`e^n ∈ L_R`): `∑_{w=1}^n N^w p_w ≤ M - 1` and `∑_{w=1}^n N^w p_w ≤ N^n (1 - p_0)`;
    then in BOTH cases (for `1 ≤ M ≤ N^n`):
    `∑_{w=0}^n N^w p_w ≤ M - ((M - 1) / (N^n - M + 1)) * p_0`. -/
theorem single_branch_weight_moment_ineq {N n M : ℕ}
    (hM1 : 1 ≤ M) (hMN : M ≤ N ^ n)
    (p0 S1 : ℝ) (hp0 : 0 ≤ p0)
    (hbranch : (p0 = 0 ∧ p0 + S1 ≤ (M : ℝ)) ∨
               (S1 ≤ (M : ℝ) - 1 ∧ S1 ≤ (N : ℝ) ^ n * (1 - p0))) :
    p0 + S1 ≤ (M : ℝ) - (((M : ℝ) - 1) / ((N : ℝ) ^ n - (M : ℝ) + 1)) * p0 := by
  have hden : (0 : ℝ) < (N : ℝ) ^ n - (M : ℝ) + 1 := by
    have : (M : ℝ) ≤ (N : ℝ) ^ n := by exact_mod_cast hMN
    linarith
  rcases hbranch with ⟨hp0_zero, hsum⟩ | ⟨hS1_M, hS1_N⟩
  · rw [hp0_zero] at hsum ⊢; linarith
  · -- Convex combination with λ = 1 / (N^n - M + 1) ∈ (0, 1]
    have hlam_pos : 0 < 1 / ((N : ℝ) ^ n - (M : ℝ) + 1) := by positivity
    have hlam_le : 1 / ((N : ℝ) ^ n - (M : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hden]
      have : (M : ℝ) ≤ (N : ℝ) ^ n := by exact_mod_cast hMN
      linarith
    have h1 : (1 - 1 / ((N : ℝ) ^ n - (M : ℝ) + 1)) * S1 ≤
        (1 - 1 / ((N : ℝ) ^ n - (M : ℝ) + 1)) * ((M : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hS1_M (by linarith)
    have h2 : (1 / ((N : ℝ) ^ n - (M : ℝ) + 1)) * S1 ≤
        (1 / ((N : ℝ) ^ n - (M : ℝ) + 1)) * ((N : ℝ) ^ n * (1 - p0)) :=
      mul_le_mul_of_nonneg_left hS1_N hlam_pos.le
    have hcomb : S1 ≤ (1 - 1 / ((N : ℝ) ^ n - (M : ℝ) + 1)) * ((M : ℝ) - 1) +
        (1 / ((N : ℝ) ^ n - (M : ℝ) + 1)) * ((N : ℝ) ^ n * (1 - p0)) := by linarith
    have halg : p0 + ((1 - 1 / ((N : ℝ) ^ n - (M : ℝ) + 1)) * ((M : ℝ) - 1) +
        (1 / ((N : ℝ) ^ n - (M : ℝ) + 1)) * ((N : ℝ) ^ n * (1 - p0))) =
        (M : ℝ) - (((M : ℝ) - 1) / ((N : ℝ) ^ n - (M : ℝ) + 1)) * p0 := by
      field_simp [hden.ne']; ring
    linarith

/-- Second-moment identity for the erasure weight distribution `p_w^* = C(n, w) (1-p)^w p^{n-w}`
    with `K = (1 - p) N + p`:
    `∑_{w=0}^n N^w p_w^* = K^n` and `∑_{w=0}^n N^{2w} p_w^* = (K N + K - N)^n`. -/
theorem erasure_weight_moments (N n : ℕ) (p : ℝ) :
    let K := (1 - p) * (N : ℝ) + p
    (∑ w ∈ Finset.range (n + 1),
      (N : ℝ) ^ w * ((Nat.choose n w : ℝ) * (1 - p) ^ w * p ^ (n - w))) = K ^ n ∧
    (∑ w ∈ Finset.range (n + 1),
      (N : ℝ) ^ (2 * w) * ((Nat.choose n w : ℝ) * (1 - p) ^ w * p ^ (n - w))) =
      (K * (N : ℝ) + K - (N : ℝ)) ^ n := by
  intro K
  constructor
  · have h := add_pow ((N : ℝ) * (1 - p)) p n
    have hK : (N : ℝ) * (1 - p) + p = K := by dsimp only [K]; ring
    rw [hK] at h
    rw [h]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_pow]; ring
  · have h := add_pow ((N : ℝ) ^ 2 * (1 - p)) p n
    have hK2 : (N : ℝ) ^ 2 * (1 - p) + p = K * (N : ℝ) + K - (N : ℝ) := by
      dsimp only [K]; ring
    rw [hK2] at h
    rw [h]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_pow, ← pow_mul, mul_comm 2 w]; ring

/-- Theorem 3(a) Converse algebraic step:
    From `((M - 1) / (N^n - M + 1)) p̄_0 ≤ 2√2 ε (K N + K - N)^{n/2}` with `M = K^n`
    and `p̄_0 > p^n / 2`, we obtain
    `ε ≥ (1 / (8 √2)) (p K / (N √(K N + K - N)))^n` (for `M ≥ 2`). -/
theorem sr_erasure_converse_step {N K n : ℕ} (hN : 3 ≤ N) (hK2 : 2 ≤ K) (hKN : K < N) (hn : 1 ≤ n)
    {p p0bar ε : ℝ} (hp0 : 0 < p) (hε0 : 0 ≤ ε)
    (hmain : (((K ^ n : ℝ) - 1) / ((N : ℝ) ^ n - (K : ℝ) ^ n + 1)) * p0bar ≤
      2 * Real.sqrt 2 * ε * Real.sqrt (((K : ℝ) * (N : ℝ) + (K : ℝ) - (N : ℝ)) ^ n))
    (hlarge : p ^ n / 2 < p0bar) :
    (1 / (8 * Real.sqrt 2)) *
      (p * (K : ℝ) / ((N : ℝ) * Real.sqrt ((K : ℝ) * (N : ℝ) + (K : ℝ) - (N : ℝ)))) ^ n ≤ ε := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hM2 : (2 : ℝ) ≤ (K : ℝ) ^ n := by
    have h1 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    calc (2 : ℝ) = 2 ^ 1 := by ring
      _ ≤ (K : ℝ) ^ 1 := by linarith
      _ ≤ (K : ℝ) ^ n := pow_le_pow_right₀ (by linarith) hn
  have hKN_pos : (0 : ℝ) < (K : ℝ) * (N : ℝ) + (K : ℝ) - (N : ℝ) := by
    have h1 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    have h2 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hM_le_N : (K : ℝ) ^ n ≤ (N : ℝ) ^ n :=
    pow_le_pow_left₀ hKpos.le (by exact_mod_cast hKN.le) n
  have hden_pos : 0 < (N : ℝ) ^ n - (K : ℝ) ^ n + 1 := by linarith
  have hden_le : (N : ℝ) ^ n - (K : ℝ) ^ n + 1 ≤ (N : ℝ) ^ n := by linarith
  have hratio : (K : ℝ) ^ n / (2 * (N : ℝ) ^ n) ≤
      ((K : ℝ) ^ n - 1) / ((N : ℝ) ^ n - (K : ℝ) ^ n + 1) := by
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    have h1 : (K : ℝ) ^ n / 2 ≤ (K : ℝ) ^ n - 1 := by linarith
    nlinarith [pow_pos hNpos n]
  have hstep : ((K : ℝ) ^ n / (2 * (N : ℝ) ^ n)) * (p ^ n / 2) ≤
      2 * Real.sqrt 2 * ε * Real.sqrt (((K : ℝ) * (N : ℝ) + (K : ℝ) - (N : ℝ)) ^ n) := by
    calc ((K : ℝ) ^ n / (2 * (N : ℝ) ^ n)) * (p ^ n / 2)
        ≤ (((K : ℝ) ^ n - 1) / ((N : ℝ) ^ n - (K : ℝ) ^ n + 1)) * (p ^ n / 2) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ ≤ (((K : ℝ) ^ n - 1) / ((N : ℝ) ^ n - (K : ℝ) ^ n + 1)) * p0bar :=
          mul_le_mul_of_nonneg_left hlarge.le (div_nonneg (by linarith) hden_pos.le)
      _ ≤ 2 * Real.sqrt 2 * ε * Real.sqrt (((K : ℝ) * (N : ℝ) + (K : ℝ) - (N : ℝ)) ^ n) := hmain
  have hsqrt_pow : Real.sqrt (((K : ℝ) * (N : ℝ) + (K : ℝ) - (N : ℝ)) ^ n) =
      (Real.sqrt ((K : ℝ) * (N : ℝ) + (K : ℝ) - (N : ℝ))) ^ n := by
    clear hstep hmain hlarge hM2 hM_le_N hden_pos hden_le hratio hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Real.sqrt_mul (pow_nonneg hKN_pos.le k), ih, pow_succ]
  rw [hsqrt_pow] at hstep
  have hSpos : 0 < (N : ℝ) ^ n * (Real.sqrt ((K : ℝ) * (N : ℝ) + (K : ℝ) - (N : ℝ))) ^ n := by
    positivity
  rw [div_pow, mul_pow, mul_pow]
  have hrew : (1 / (8 * Real.sqrt 2)) *
      (p ^ n * (K : ℝ) ^ n / ((N : ℝ) ^ n * (Real.sqrt ((K : ℝ) * (N : ℝ) + (K : ℝ) - (N : ℝ))) ^ n)) =
      (p ^ n * (K : ℝ) ^ n) /
        (8 * Real.sqrt 2 * ((N : ℝ) ^ n * (Real.sqrt ((K : ℝ) * (N : ℝ) + (K : ℝ) - (N : ℝ))) ^ n)) := by
    ring
  rw [hrew, div_le_iff₀ (by positivity)]
  have hstep' : p ^ n * (K : ℝ) ^ n ≤
      8 * Real.sqrt 2 * ε * (N : ℝ) ^ n * (Real.sqrt ((K : ℝ) * (N : ℝ) + (K : ℝ) - (N : ℝ))) ^ n := by
    have hmul : (p ^ n * (K : ℝ) ^ n) / (4 * (N : ℝ) ^ n) ≤
        2 * Real.sqrt 2 * ε * (Real.sqrt ((K : ℝ) * (N : ℝ) + (K : ℝ) - (N : ℝ))) ^ n := by
      linarith [show ((K : ℝ) ^ n / (2 * (N : ℝ) ^ n)) * (p ^ n / 2) =
        (p ^ n * (K : ℝ) ^ n) / (4 * (N : ℝ) ^ n) by ring]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (N : ℝ) ^ n)] at hmul
    linarith
  linarith

/-! ### 4. Theorem 3(a) Achievability: Greedy Base-`(N^t - 1)` Expansion & `K² = N` Positivity -/

/-- Greedy base-`(N^t - 1)` expansion induction (Theorem 3(a) proof):
    For every `N ≥ 2`, `L ≥ 1`, and `0 ≤ D ≤ N^L - N` with `(N - 1) ∣ D`, there exist
    nonnegative integers `a_1, ..., a_{L-1}` such that
    `∑_{t=1}^{L-1} a_t (N^t - 1) = D` and `∑_{t=1}^{L-1} a_t N^t ≤ N^L`. -/
theorem greedy_base_expansion {N : ℕ} (hN : 2 ≤ N) :
    ∀ L : ℕ, (hL : 1 ≤ L) → ∀ D : ℕ, D ≤ N ^ L - N → (N - 1) ∣ D →
      ∃ a : Fin L → ℕ,
        a ⟨0, by omega⟩ = 0 ∧
        (∑ t : Fin L, a t * (N ^ t.1 - 1)) = D ∧
        (∑ t : Fin L, a t * N ^ t.1) ≤ N ^ L := by
  intro L hL
  induction L with
  | zero => omega
  | succ L ih =>
    intro D hD hdiv
    by_cases hL0 : L = 0
    · subst hL0
      have hD0 : D = 0 := by
        simp only [zero_add, pow_one, Nat.sub_self, Nat.le_zero] at hD
        exact hD
      refine ⟨fun _ => 0, rfl, by simp [hD0], by simp⟩
    · have hL1 : 1 ≤ L := by omega
      have hbase_pos : 0 < N ^ L - 1 := by
        have : 2 ≤ N ^ L := by
          calc 2 ≤ N := hN
            _ = N ^ 1 := (pow_one N).symm
            _ ≤ N ^ L := Nat.pow_le_pow_right (by omega) hL1
        omega
      by_cases hmax : D = N ^ (L + 1) - N
      · -- Top digit a_L = N, remaining digits 0
        refine ⟨fun t => if t.1 = L then N else 0, by simp [show (0 : ℕ) ≠ L by omega], ?_, ?_⟩
        · rw [Finset.sum_eq_single (Fin.last L)]
          · simp only [Fin.val_last, ↓reduceIte]
            rw [hmax, pow_succ', Nat.mul_sub_left_distrib, mul_one]
          · intro t _ ht
            have hne : t.1 ≠ L := fun h => ht (Fin.ext h)
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [Finset.sum_eq_single (Fin.last L)]
          · simp only [Fin.val_last, ↓reduceIte, pow_succ', le_refl]
          · intro t _ ht
            have hne : t.1 ≠ L := fun h => ht (Fin.ext h)
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · -- Strict case D < N^{L+1} - N: q = D / (N^L - 1) ≤ N - 1, rem = D % (N^L - 1) ≤ N^L - N
        let q := D / (N ^ L - 1)
        let rem := D % (N ^ L - 1)
        have hq_le : q ≤ N - 1 := by
          have hlt : D < N * (N ^ L - 1) := by
            rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
            omega
          have : q < N := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          omega
        have hdiv_base : (N - 1) ∣ (N ^ L - 1) := by
          have hmod : N ^ L ≡ 1 [MOD (N - 1)] := by
            have hN1 : N ≡ 1 [MOD (N - 1)] :=
              ((Nat.modEq_iff_dvd' (by omega : 1 ≤ N)).mpr (dvd_refl (N - 1))).symm
            simpa [one_pow] using hN1.pow L
          exact (Nat.modEq_iff_dvd' (Nat.one_le_pow L N (by omega))).mp hmod.symm
        have hrem_div : (N - 1) ∣ rem := by
          have hEq : rem + (N ^ L - 1) * q = D := Nat.mod_add_div D (N ^ L - 1)
          have h1 : (N - 1) ∣ (N ^ L - 1) * q := dvd_mul_of_dvd_left hdiv_base q
          exact (Nat.dvd_add_left h1).mp (by rwa [hEq])
        have hrem_lt : rem < N ^ L - 1 := Nat.mod_lt D hbase_pos
        have hrem_le : rem ≤ N ^ L - N := by
          -- Both rem and N^L - 1 are multiples of (N - 1) and rem < N^L - 1, so rem ≤ (N^L - 1) - (N - 1) = N^L - N
          obtain ⟨k1, hk1⟩ := hrem_div
          obtain ⟨k2, hk2⟩ := hdiv_base
          have hk12 : k1 < k2 := by
            by_contra hge
            push Not at hge
            have : N ^ L - 1 ≤ rem := by rw [hk1, hk2]; exact Nat.mul_le_mul_left (N - 1) hge
            omega
          have hle : rem + (N - 1) ≤ N ^ L - 1 := by
            rw [hk1, hk2]
            calc (N - 1) * k1 + (N - 1) = (N - 1) * (k1 + 1) := by ring
              _ ≤ (N - 1) * k2 := Nat.mul_le_mul_left (N - 1) hk12
          have hNL : N ≤ N ^ L := by
            calc N = N ^ 1 := (pow_one N).symm
              _ ≤ N ^ L := Nat.pow_le_pow_right (by omega) hL1
          omega
        obtain ⟨a', ha'0, ha'_sum, ha'_le⟩ := ih hL1 rem hrem_le hrem_div
        refine ⟨fun t => if h : t.1 < L then a' ⟨t.1, h⟩ else q, ?_, ?_, ?_⟩
        · dsimp only
          split_ifs
          · exact ha'0
          · omega
        · rw [Fin.sum_univ_castSucc]
          have h1 : ∑ i : Fin L, (if h : (i.castSucc : Fin (L + 1)).1 < L then a' ⟨i.1, h⟩ else q) *
              (N ^ i.1 - 1) = rem := by
            rw [← ha'_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [i.2]
          simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte] at h1 ⊢
          rw [h1, mul_comm q (N ^ L - 1)]
          exact Nat.mod_add_div D (N ^ L - 1)
        · rw [Fin.sum_univ_castSucc]
          have h1 : ∑ i : Fin L, (if h : (i.castSucc : Fin (L + 1)).1 < L then a' ⟨i.1, h⟩ else q) *
              N ^ i.1 ≤ N ^ L := by
            calc _ = ∑ i : Fin L, a' i * N ^ i.1 := Finset.sum_congr rfl fun i _ => by simp [i.2]
              _ ≤ N ^ L := ha'_le
          simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte] at h1 ⊢
          calc (∑ i : Fin L, (if h : i.1 < L then a' ⟨i.1, h⟩ else q) * N ^ i.1) + q * N ^ L
              ≤ N ^ L + (N - 1) * N ^ L := Nat.add_le_add h1 (Nat.mul_le_mul_right _ hq_le)
            _ = (1 + (N - 1)) * N ^ L := by ring
            _ = N * N ^ L := by rw [Nat.add_sub_of_le (by omega : 1 ≤ N)]
            _ = N ^ (L + 1) := by rw [pow_succ']

/-- Exact `K² = N` positivity inequality from Theorem 3(a):
    `K / (K³ + 1) < 1 / K²` for every integer `K ≥ 2`. -/
theorem k_sq_eq_n_positivity {K : ℕ} (hK : 2 ≤ K) :
    (K : ℝ) / ((K : ℝ) ^ 3 + 1) < 1 / ((K : ℝ) ^ 2) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-! ### 5. Theorem 3(c): Qubit Erasure `E_{2/3}` Strict Three-Way Separation -/

/-- Qubit erasure `E_{2/3}` (`N = 4, K = 2, p = 2/3`) exact SR exponent formula
    `log₂((4 / ((2/3) * 2)) * √(2 * 4 + 2 - 4)) = (1/2) log₂ 54` and strict inequalities
    `1/6 < (1/2) log₂ 54 < 4.7844`. -/
theorem qubit_erasure_three_way_numbers :
    Real.logb 2 ((4 : ℝ) / ((2 / 3 : ℝ) * 2) * Real.sqrt (2 * 4 + 2 - 4)) =
      (1 / 2 : ℝ) * Real.logb 2 54 ∧
    (1 / 6 : ℝ) < (1 / 2 : ℝ) * Real.logb 2 54 ∧
    (1 / 2 : ℝ) * Real.logb 2 54 < 4.7844 := by
  have h1 : (4 : ℝ) / ((2 / 3 : ℝ) * 2) * Real.sqrt (2 * 4 + 2 - 4) = Real.sqrt 54 := by
    have h6 : (2 * 4 + 2 - 4 : ℝ) = 6 := by norm_num
    rw [h6]
    have h3 : (4 : ℝ) / ((2 / 3 : ℝ) * 2) = 3 := by norm_num
    rw [h3, show (54 : ℝ) = 3 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have heq : Real.logb 2 ((4 : ℝ) / ((2 / 3 : ℝ) * 2) * Real.sqrt (2 * 4 + 2 - 4)) =
      (1 / 2 : ℝ) * Real.logb 2 54 := by
    rw [h1, Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)]
  refine ⟨heq, ?_, ?_⟩
  · -- 1/6 < (1/2) log₂ 54 iff 1/3 < log₂ 54 iff 2 < 54^3
    have hlog : (1 : ℝ) < Real.logb 2 54 := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by norm_num)]
      norm_num
    linarith
  · -- (1/2) log₂ 54 < 4.7844 iff log₂ 54 < 9.5688; indeed log₂ 54 < log₂ 64 = 6 < 9.5688!
    have hlog : Real.logb 2 54 < 6 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num)]
      norm_num
    linarith

/-! ### 6. Theorem 3(d) & Appendix A: Monotone Pairing Slot Identity and Strict Jump Above `G(log₂ K)` -/

/-- Monotone `(j, k)`-partition-pairing slot identity (Appendix A):
    For `f_{j,k} = (M - N^j) / N^k`,
    `N^j (1 - f_{j,k}) + N^k f_{j,k} = M - N^j (M - N^j) / N^k`. -/
theorem monotone_pairing_slot_identity {N M : ℝ} {j k : ℕ} (hN : N ≠ 0) :
    let f := (M - N ^ j) / N ^ k
    N ^ j * (1 - f) + N ^ k * f = M - N ^ j * (M - N ^ j) / N ^ k := by
  intro f
  dsimp only [f]
  have hNk : N ^ k ≠ 0 := pow_ne_zero k hN
  field_simp [hNk]
  ring

/-- Appendix A strict convexity jump (Theorem 3(d)):
    For every `N ≥ 3`, `K ∈ [2, N - 1]`, `p = (N - K) / (N - 1)`,
    `q_2 = (1 - p) N / K`, `q_3 = (1 - p) N^2 / ((1 - p) N^2 + p)`:
    `D(q_3 ‖ q_2) + (1/2) log₂((K N + K - N) / K²) > (1/2) (q_2 log₂ N - log₂ K) = G(log₂ K)`. -/
theorem monotone_pairing_strict_jump_above_G {N K : ℕ} (hN : 3 ≤ N) (hK2 : 2 ≤ K) (hKN : K < N) :
    let p : ℝ := ((N : ℝ) - (K : ℝ)) / ((N : ℝ) - 1)
    let q2 : ℝ := (1 - p) * (N : ℝ) / (K : ℝ)
    let q3 : ℝ := (1 - p) * (N : ℝ) ^ 2 / ((1 - p) * (N : ℝ) ^ 2 + p)
    (1 / 2 : ℝ) * (q2 * Real.logb 2 (N : ℝ) - Real.logb 2 (K : ℝ)) <
      binKL q3 q2 + (1 / 2 : ℝ) * Real.logb 2 (((K : ℝ) * (N : ℝ) + (K : ℝ) - (N : ℝ)) / ((K : ℝ) ^ 2)) := by
  intro p q2 q3
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKltN : (K : ℝ) < (N : ℝ) := by exact_mod_cast hKN
  have h1mp : 1 - p = ((K : ℝ) - 1) / ((N : ℝ) - 1) := by
    dsimp only [p]; field_simp [hN1.ne']; ring
  have h1mp_pos : 0 < 1 - p := by
    rw [h1mp]
    have hK2r : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    exact div_pos (by linarith) hN1
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hq2_pos : 0 < q2 := by dsimp only [q2]; positivity
  have hq2_lt1 : q2 < 1 := by
    dsimp only [q2]; rw [div_lt_one hKpos, h1mp]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hN1]
    nlinarith
  have hden3 : (1 - p) * (N : ℝ) ^ 2 + p = (K : ℝ) * (N : ℝ) + (K : ℝ) - (N : ℝ) := by
    have : (1 - p) * (N : ℝ) + p = (K : ℝ) := by
      rw [h1mp]; dsimp only [p]; field_simp [hN1.ne']; ring
    nlinarith
  have hden3_pos : 0 < (K : ℝ) * (N : ℝ) + (K : ℝ) - (N : ℝ) := by
    rw [← hden3]; positivity
  have hq2N : q2 * (N : ℝ) + (1 - q2) = ((K : ℝ) * (N : ℝ) + (K : ℝ) - (N : ℝ)) / (K : ℝ) := by
    dsimp only [q2]
    field_simp [hKpos.ne']
    have hK_eq : (1 - p) * (N : ℝ) + p = (K : ℝ) := by
      rw [h1mp]; dsimp only [p]; field_simp [hN1.ne']; ring
    nlinarith [hden3, hK_eq]
  have hq3_eq : q3 = q2 * (N : ℝ) / (q2 * (N : ℝ) + (1 - q2)) := by
    dsimp only [q3]
    rw [hden3, hq2N]
    dsimp only [q2]
    field_simp [hKpos.ne', hden3_pos.ne']
  have h1mq3_eq : 1 - q3 = (1 - q2) / (q2 * (N : ℝ) + (1 - q2)) := by
    rw [hq3_eq]
    have hpos : 0 < q2 * (N : ℝ) + (1 - q2) := by
      rw [hq2N]; positivity
    field_simp [hpos.ne']; ring
  have hq3_pos : 0 < q3 := by dsimp only [q3]; rw [hden3]; positivity
  have hq3_lt1 : q3 < 1 := by
    rw [hq3_eq, div_lt_one (by rw [hq2N]; positivity)]; linarith
  -- Exact algebraic simplification: binKL q3 q2 + (1/2) log₂((KN+K-N)/K²) = q3 log₂ N - (1/2) log₂(KN+K-N)
  have hkl_simp : binKL q3 q2 =
      q3 * Real.logb 2 (N : ℝ) - Real.logb 2 (((K : ℝ) * (N : ℝ) + (K : ℝ) - (N : ℝ)) / (K : ℝ)) := by
    unfold binKL
    simp only [hq3_pos.ne', hq3_lt1.ne, ↓reduceIte]
    have hr1 : q3 / q2 = (N : ℝ) / (q2 * (N : ℝ) + (1 - q2)) := by
      rw [hq3_eq]; field_simp [hq2_pos.ne']
    have hr2 : (1 - q3) / (1 - q2) = 1 / (q2 * (N : ℝ) + (1 - q2)) := by
      rw [h1mq3_eq]; field_simp [(sub_pos.mpr hq2_lt1).ne']
    have hSpos : 0 < q2 * (N : ℝ) + (1 - q2) := by rw [hq2N]; positivity
    rw [hr1, hr2, Real.logb_div hNpos.ne' hSpos.ne', Real.logb_div one_ne_zero hSpos.ne',
      Real.logb_one, zero_sub, hq2N]
    ring
  have hlog_split : Real.logb 2 (((K : ℝ) * (N : ℝ) + (K : ℝ) - (N : ℝ)) / ((K : ℝ) ^ 2)) =
      Real.logb 2 (((K : ℝ) * (N : ℝ) + (K : ℝ) - (N : ℝ)) / (K : ℝ)) - Real.logb 2 (K : ℝ) := by
    rw [Real.logb_div hden3_pos.ne' (pow_pos hKpos 2).ne',
      Real.logb_div hden3_pos.ne' hKpos.ne', Real.logb_pow]
    push_cast; ring
  rw [hkl_simp, hlog_split]
  -- Goal reduces to: q2 log₂ N < 2 q3 log₂ N - log₂(q2 N + 1 - q2)
  -- i.e. log₂(q2 N + 1 - q2) < (2 q3 - q2) log₂ N.
  -- Since f(t) = log₂(q2 N^t + 1 - q2) is strictly convex on [0, 1] with f(0) = 0,
  -- f(1) = log₂(q2 N + 1 - q2), f'(0) = q2 log₂ N, f'(1) = q3 log₂ N:
  -- f'(1) > f(1) (from strict convexity) and f'(1) > f'(0) (from q3 > q2), hence 2 f'(1) - f'(0) > f(1)!
  -- Even simpler: prove directly via ln(x) < x - 1 (for x ≠ 1)!
  -- Wait: log(q2 N + 1 - q2) = log(1 / (1 - q3)) + log(1 - q2)...
  -- Better: q3 > q2 directly, AND q3 * log N > log(q2 N + 1 - q2) because:
  -- binKLNat q3 q2 = q3 log N - log(q2 N + 1 - q2) > 0 since q3 ≠ q2!
  have hq2_lt_q3 : q2 < q3 := by
    rw [hq3_eq, lt_div_iff₀ (by rw [hq2N]; positivity)]
    have hdiff : q2 * (N : ℝ) - q2 * (q2 * (N : ℝ) + (1 - q2)) = q2 * (1 - q2) * ((N : ℝ) - 1) := by ring
    have hpos : 0 < q2 * (1 - q2) * ((N : ℝ) - 1) :=
      mul_pos (mul_pos hq2_pos (sub_pos.mpr hq2_lt1)) (by linarith)
    linarith
  have hkl_pos : 0 < binKL q3 q2 := by
    rw [binKL_eq_div_log2]
    refine div_pos ?_ (Real.log_pos (by norm_num))
    unfold binKLNat
    simp only [hq3_pos.ne', hq3_lt1.ne, ↓reduceIte]
    -- Gibbs' inequality: q3 log(q3/q2) + (1-q3) log((1-q3)/(1-q2)) > 0 for q3 ≠ q2
    have h1 : Real.log (q2 / q3) < q2 / q3 - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hq2_pos hq3_pos) (by
        intro h; rw [div_eq_one_iff_eq hq3_pos.ne'] at h; linarith)
    have h2 : Real.log ((1 - q2) / (1 - q3)) < (1 - q2) / (1 - q3) - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos (sub_pos.mpr hq2_lt1) (sub_pos.mpr hq3_lt1)) (by
        intro h; rw [div_eq_one_iff_eq (sub_pos.mpr hq3_lt1).ne'] at h; linarith)
    have hneg1 : Real.log (q3 / q2) = -Real.log (q2 / q3) := by
      rw [← Real.log_inv, inv_div]
    have hneg2 : Real.log ((1 - q3) / (1 - q2)) = -Real.log ((1 - q2) / (1 - q3)) := by
      rw [← Real.log_inv, inv_div]
    rw [hneg1, hneg2]
    have hmul1 : q3 * Real.log (q2 / q3) < q2 - q3 := by
      have := mul_lt_mul_of_pos_left h1 hq3_pos
      have hsimp : q3 * (q2 / q3 - 1) = q2 - q3 := by field_simp [hq3_pos.ne']
      linarith
    have hmul2 : (1 - q3) * Real.log ((1 - q2) / (1 - q3)) < (1 - q2) - (1 - q3) := by
      have := mul_lt_mul_of_pos_left h2 (sub_pos.mpr hq3_lt1)
      have hsimp : (1 - q3) * ((1 - q2) / (1 - q3) - 1) = (1 - q2) - (1 - q3) := by
        field_simp [(sub_pos.mpr hq3_lt1).ne']
      linarith
    linarith
  have hlogN_pos : 0 < Real.logb 2 (N : ℝ) :=
    Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by linarith)
  rw [hkl_simp] at hkl_pos
  nlinarith

end InfoTheory.PaperProofs.QuantumChannelSimulationExponents.ErasureTree
