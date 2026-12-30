import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.Channel

/-!
# The Finite-State Window Dual Bound (Lemma 2)

This module defines code lengths `CodeLength k` satisfying Kraft's inequality,
the expected code length `g_ell`, the window potential `h` and one-step transition
operator `T_op`, the window dual functional `rho_k(ℓ, h)` and optimal value `rho_k_star`,
and proves **Lemma 2 (Window dual bound)** (`lem:window`):
`I(X^n; Y^n) / n ≤ ρ_k(ℓ, h) + (k - 1 + max h - min h) / n` and `C_TD ≤ ρ_k^*`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Finite-Vector Window Helpers -/

/-- Drop the last coordinate of `v : Fin k → Bool` to obtain `Fin (k - 1) → Bool`. -/
def vecInit {k : ℕ} (v : Fin k → Bool) : Fin (k - 1) → Bool :=
  fun i => v ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le k 1)⟩

/-- Drop the first coordinate of `v : Fin k → Bool` to obtain `Fin (k - 1) → Bool`. -/
def vecTail {k : ℕ} (v : Fin k → Bool) : Fin (k - 1) → Bool :=
  fun i => v ⟨i.1 + 1, by omega⟩

/-- Append a bit `b` to `v : Fin (k - 1) → Bool` to obtain `Fin k → Bool` (for `1 ≤ k`). -/
def vecSnoc {k : ℕ} (hk : 1 ≤ k) (v : Fin (k - 1) → Bool) (b : Bool) : Fin k → Bool :=
  fun i => if h : i.1 < k - 1 then v ⟨i.1, h⟩ else b

lemma vecSnoc_init {k : ℕ} (hk : 1 ≤ k) (v : Fin k → Bool) :
    vecSnoc hk (vecInit v) (v ⟨k - 1, by omega⟩) = v := by
  funext i
  unfold vecSnoc vecInit
  by_cases h : i.1 < k - 1
  · simp [h]
  · simp only [h, ↓reduceDIte]
    have hi : i = ⟨k - 1, by omega⟩ := Fin.ext (by have hi2 := i.2; dsimp only; omega)
    rw [hi]

lemma vecInit_snoc {k : ℕ} (hk : 1 ≤ k) (v : Fin (k - 1) → Bool) (b : Bool) :
    vecInit (vecSnoc hk v b) = v := by
  funext i
  simp [vecInit, vecSnoc, i.2]

lemma vecSnoc_last {k : ℕ} (hk : 1 ≤ k) (v : Fin (k - 1) → Bool) (b : Bool) :
    vecSnoc hk v b ⟨k - 1, by omega⟩ = b := by
  simp [vecSnoc]

/-- Extract a length-`k` contiguous slice starting at offset `u` (with `u + k ≤ n`). -/
def vecSlice {n k : ℕ} (v : Fin n → Bool) (u : ℕ) (hu : u + k ≤ n) : Fin k → Bool :=
  fun i => v ⟨u + i.1, by omega⟩

/-- Prefix of length `m ≤ n`. -/
def vecPrefix {n m : ℕ} (v : Fin n → Bool) (hm : m ≤ n) : Fin m → Bool :=
  fun i => v ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩

/-! ### 2. Code Lengths, Potentials, and `ρ_k` -/

/-- A code length `ℓ : {0,1}^k → [0, ∞)` satisfying Kraft's inequality at every
`(k-1)`-bit context (`eq:kraft`). -/
structure CodeLength (k : ℕ) (hk : 1 ≤ k) where
  val : (Fin k → Bool) → ℝ
  nonneg : ∀ y, 0 ≤ val y
  kraft : ∀ y' : Fin (k - 1) → Bool,
    (2 : ℝ) ^ (-val (vecSnoc hk y' false)) + (2 : ℝ) ^ (-val (vecSnoc hk y' true)) ≤ 1

/-- Expected code length `g_ℓ(b, x^k) = ∑_{y^k} W_k(y^k | b, x^k) ℓ(y^k)`. -/
noncomputable def gEll {k : ℕ} {hk : 1 ≤ k} (ℓ : CodeLength k hk)
    (b : Bool) (x : Fin k → Bool) : ℝ :=
  ∑ y : Fin k → Bool, (channelOutDist b x).pmf y * ℓ.val y

/-- One-step transition operator `(Th)(b, x^k) = E[h(S_1, x_2^k) | S_0 = b, X_1 = x_1]`. -/
noncomputable def T_op {k : ℕ} (hk : 1 ≤ k)
    (h : Bool × (Fin (k - 1) → Bool) → ℝ) (b : Bool) (x : Fin k → Bool) : ℝ :=
  if b = x ⟨0, by omega⟩ then
    h (b, vecTail x)
  else
    (1 / 2 : ℝ) * h (false, vecTail x) + (1 / 2 : ℝ) * h (true, vecTail x)

/-- Single-window bracket value in `(eq:rho)`. -/
noncomputable def rhoBracket {k : ℕ} {hk : 1 ≤ k} (ℓ : CodeLength k hk)
    (h : Bool × (Fin (k - 1) → Bool) → ℝ) (b : Bool) (x : Fin k → Bool) : ℝ :=
  gEll ℓ b x - (if b ≠ x ⟨0, by omega⟩ then (1 : ℝ) else 0) +
    T_op hk h b x - h (b, vecInit x)

/-- Window-`k` dual objective `ρ_k(ℓ, h) = max_{b, x^k} rhoBracket ℓ h b x` (`eq:rho`). -/
noncomputable def rho_k {k : ℕ} {hk : 1 ≤ k} (ℓ : CodeLength k hk)
    (h : Bool × (Fin (k - 1) → Bool) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun bx : Bool × (Fin k → Bool) =>
    rhoBracket ℓ h bx.1 bx.2)

lemma rhoBracket_le_rho_k {k : ℕ} {hk : 1 ≤ k} (ℓ : CodeLength k hk)
    (h : Bool × (Fin (k - 1) → Bool) → ℝ) (b : Bool) (x : Fin k → Bool) :
    rhoBracket ℓ h b x ≤ rho_k ℓ h :=
  Finset.le_sup' (fun bx : Bool × (Fin k → Bool) => rhoBracket ℓ h bx.1 bx.2)
    (Finset.mem_univ (b, x))

/-- Constant-word floor (Remark 1(ii)): `ρ_k(ℓ, h) ≥ ℓ(0^k) ≥ 0`. -/
lemma rho_k_ge_allZero {k : ℕ} {hk : 1 ≤ k} (ℓ : CodeLength k hk)
    (h : Bool × (Fin (k - 1) → Bool) → ℝ) :
    ℓ.val (fun _ => false) ≤ rho_k ℓ h := by
  have hle := rhoBracket_le_rho_k ℓ h false (fun _ => false)
  have hzero : gEll ℓ false (fun _ => false) = ℓ.val (fun _ => false) := by
    unfold gEll
    have hout : ∀ c : Fin k → Bool, trapdoorOut false (fun _ => false) c = (fun _ => false) := by
      intro c
      have hst : ∀ t : Fin (k + 1), stateAt false (fun _ => false) c t = false := by
        intro t
        induction t using Fin.induction with
        | zero => rfl
        | succ i ih => rw [stateAt_succ, ih, trapdoorStep_same]
      funext t
      rw [trapdoorOut, hst t.castSucc, trapdoorStep_same]
    have hpmf : ∀ y : Fin k → Bool,
        (channelOutDist false (fun _ => false)).pmf y =
          if y = (fun _ => false) then 1 else 0 := by
      intro y
      unfold channelOutDist ProbDist.map
      simp_rw [hout]
      by_cases hy : y = (fun _ => false)
      · subst hy; simp [(coinDist k).sum_one]
      · have hne : (fun _ : Fin k => false) ≠ y := Ne.symm hy
        simp [hy, hne]
    simp_rw [hpmf]
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro y _ hy; simp [hy]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hT : T_op hk h false (fun _ => false) = h (false, fun _ => false) := by
    unfold T_op
    have htail : vecTail (fun _ : Fin k => false) = (fun _ : Fin (k - 1) => false) := rfl
    simp [htail]
  have hinit : vecInit (fun _ : Fin k => false) = (fun _ => false) := rfl
  unfold rhoBracket at hle
  rw [hzero, hT, hinit] at hle
  simpa using hle

lemma rho_k_nonneg {k : ℕ} {hk : 1 ≤ k} (ℓ : CodeLength k hk)
    (h : Bool × (Fin (k - 1) → Bool) → ℝ) :
    0 ≤ rho_k ℓ h :=
  le_trans (ℓ.nonneg _) (rho_k_ge_allZero ℓ h)

/-- Optimal window-`k` dual value `ρ_k^* = inf_{ℓ, h} ρ_k(ℓ, h)` (`eq:rhokstar`). -/
noncomputable def rho_k_star (k : ℕ) (hk : 1 ≤ k) : ℝ :=
  sInf { r : ℝ | ∃ (ℓ : CodeLength k hk) (h : Bool × (Fin (k - 1) → Bool) → ℝ),
    r = rho_k ℓ h }

/-! ### 3. Gibbs' Inequality for Kraft Code Lengths -/

/-- Elementary Gibbs inequality for a binary sub-probability `2^{-a} + 2^{-b} ≤ 1`:
`p * a + (1 - p) * b ≥ h_2(p)` (or in general for nonnegative `p₀, p₁` with `p₀ + p₁ = s`). -/
lemma binary_gibbs_kraft {p₀ p₁ a b : ℝ} (hp0 : 0 ≤ p₀) (hp1 : 0 ≤ p₁)
    (hkraft : (2 : ℝ) ^ (-a) + (2 : ℝ) ^ (-b) ≤ 1) :
    negPLogP p₀ + negPLogP p₁ - negPLogP (p₀ + p₁) ≤ p₀ * a + p₁ * b := by
  by_cases hs : p₀ + p₁ ≤ 0
  · have h0 : p₀ = 0 := by linarith
    have h1 : p₁ = 0 := by linarith
    simp [h0, h1, negPLogP]
  · have hspos : 0 < p₀ + p₁ := lt_of_not_ge hs
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    -- Use `ln(x) ≤ x - 1` applied to `2^{-a} / (p₀ / s)` and `2^{-b} / (p₁ / s)`
    have hterm : ∀ (p l : ℝ), 0 ≤ p →
        p * (Real.log (p / (p₀ + p₁)) - Real.log ((2 : ℝ) ^ (-l))) ≥
          p - (p₀ + p₁) * (2 : ℝ) ^ (-l) := by
      intro p l hp
      by_cases hp0' : p = 0
      · subst hp0'
        have hpow : (0 : ℝ) < (2 : ℝ) ^ (-l) := Real.rpow_pos_of_pos (by norm_num) _
        nlinarith
      · have hppos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0')
        have hpow : (0 : ℝ) < (2 : ℝ) ^ (-l) := Real.rpow_pos_of_pos (by norm_num) _
        have harg : 0 < (p₀ + p₁) * (2 : ℝ) ^ (-l) / p := by positivity
        have hle := Real.log_le_sub_one_of_pos harg
        rw [Real.log_div (by positivity) (ne_of_gt hppos),
            Real.log_mul (ne_of_gt hspos) (ne_of_gt hpow)] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hppos)
        rw [mul_sub, mul_sub, mul_div_cancel₀ _ (ne_of_gt hppos), mul_one] at hmul
        rw [Real.log_div (ne_of_gt hppos) (ne_of_gt hspos)]
        linarith
    have hA := hterm p₀ a hp0
    have hB := hterm p₁ b hp1
    have hsum : p₀ * (Real.log (p₀ / (p₀ + p₁)) - Real.log ((2 : ℝ) ^ (-a))) +
        p₁ * (Real.log (p₁ / (p₀ + p₁)) - Real.log ((2 : ℝ) ^ (-b))) ≥ 0 := by
      have : (p₀ - (p₀ + p₁) * (2 : ℝ) ^ (-a)) + (p₁ - (p₀ + p₁) * (2 : ℝ) ^ (-b)) =
          (p₀ + p₁) * (1 - ((2 : ℝ) ^ (-a) + (2 : ℝ) ^ (-b))) := by ring
      have hnn : 0 ≤ (p₀ + p₁) * (1 - ((2 : ℝ) ^ (-a) + (2 : ℝ) ^ (-b))) :=
        mul_nonneg (le_of_lt hspos) (by linarith)
      linarith
    -- Convert `Real.log (2 ^ (-l)) = -l * Real.log 2` and divide by `Real.log 2`
    have hpowA : Real.log ((2 : ℝ) ^ (-a)) = -a * Real.log 2 := by
      rw [Real.log_rpow (by norm_num)]
    have hpowB : Real.log ((2 : ℝ) ^ (-b)) = -b * Real.log 2 := by
      rw [Real.log_rpow (by norm_num)]
    rw [hpowA, hpowB] at hsum
    have hnp : ∀ p : ℝ, 0 ≤ p →
        negPLogP p = -p * Real.log p / Real.log 2 := by
      intro p hp
      by_cases h : p = 0
      · subst h; simp [negPLogP]
      · have hpos : 0 < p := lt_of_le_of_ne hp (Ne.symm h)
        unfold negPLogP log2
        rw [if_neg (not_le.mpr hpos)]
        ring
    rw [hnp p₀ hp0, hnp p₁ hp1, hnp (p₀ + p₁) (le_of_lt hspos)]
    have hrewrite :
        p₀ * (Real.log (p₀ / (p₀ + p₁)) - -a * Real.log 2) +
        p₁ * (Real.log (p₁ / (p₀ + p₁)) - -b * Real.log 2) =
        (p₀ * a + p₁ * b) * Real.log 2 -
          (-p₀ * Real.log p₀ + -p₁ * Real.log p₁ - -(p₀ + p₁) * Real.log (p₀ + p₁)) := by
      by_cases h0 : p₀ = 0 <;> by_cases h1 : p₁ = 0
      · subst h0; subst h1; linarith
      · subst h0
        have hp1pos : 0 < p₁ := lt_of_le_of_ne hp1 (Ne.symm h1)
        simp [Real.log_div (ne_of_gt hp1pos) (ne_of_gt hspos)]
        ring
      · subst h1
        have hp0pos : 0 < p₀ := lt_of_le_of_ne hp0 (Ne.symm h0)
        simp [Real.log_div (ne_of_gt hp0pos) (ne_of_gt hspos)]
        ring
      · have hp0pos : 0 < p₀ := lt_of_le_of_ne hp0 (Ne.symm h0)
        have hp1pos : 0 < p₁ := lt_of_le_of_ne hp1 (Ne.symm h1)
        rw [Real.log_div (ne_of_gt hp0pos) (ne_of_gt hspos),
            Real.log_div (ne_of_gt hp1pos) (ne_of_gt hspos)]
        ring
    rw [hrewrite] at hsum
    have hdiv := div_nonneg hsum (le_of_lt hlog2)
    have hgoal : (p₀ * a + p₁ * b) -
        (-p₀ * Real.log p₀ / Real.log 2 + -p₁ * Real.log p₁ / Real.log 2 -
          -(p₀ + p₁) * Real.log (p₀ + p₁) / Real.log 2) ≥ 0 := by
      have hne : Real.log 2 ≠ 0 := ne_of_gt hlog2
      calc (p₀ * a + p₁ * b) -
          (-p₀ * Real.log p₀ / Real.log 2 + -p₁ * Real.log p₁ / Real.log 2 -
            -(p₀ + p₁) * Real.log (p₀ + p₁) / Real.log 2)
        = ((p₀ * a + p₁ * b) * Real.log 2 -
            (-p₀ * Real.log p₀ + -p₁ * Real.log p₁ - -(p₀ + p₁) * Real.log (p₀ + p₁))) /
            Real.log 2 := by field_simp [hne]
        _ ≥ 0 := hdiv
    linarith

/-- Conditional entropy `H(Y_k | Y_1^{k-1})` is bounded above by `E[ℓ(Y_1^k)]` for any
Kraft code length `ℓ ∈ L_k`. -/
theorem condEntropy_le_expected_codeLength {k : ℕ} {hk : 1 ≤ k}
    (Q : ProbDist (Fin k → Bool)) (ℓ : CodeLength k hk) :
    shannonEntropy Q - shannonEntropy (Q.map vecInit) ≤
      ∑ y : Fin k → Bool, Q.pmf y * ℓ.val y := by
  classical
  -- Group sums by `y' = vecInit y : Fin (k - 1) → Bool`
  let e : (Fin (k - 1) → Bool) × Bool ≃ (Fin k → Bool) :=
    { toFun := fun p => vecSnoc hk p.1 p.2
      invFun := fun y => (vecInit y, y ⟨k - 1, by omega⟩)
      left_inv := fun ⟨y', b⟩ => Prod.ext (vecInit_snoc hk y' b) (vecSnoc_last hk y' b)
      right_inv := fun y => vecSnoc_init hk y }
  have hinit_pmf : ∀ y' : Fin (k - 1) → Bool,
      (Q.map vecInit).pmf y' = Q.pmf (vecSnoc hk y' false) + Q.pmf (vecSnoc hk y' true) := by
    intro y'
    unfold ProbDist.map; dsimp only
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single y']
    · simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, vecInit_snoc, ↓reduceIte]
      ring
    · intro y'' _ hne
      apply Finset.sum_eq_zero; intro b _
      simp [e, vecInit_snoc, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hHQ : shannonEntropy Q =
      ∑ y' : Fin (k - 1) → Bool,
        (negPLogP (Q.pmf (vecSnoc hk y' false)) + negPLogP (Q.pmf (vecSnoc hk y' true))) := by
    unfold shannonEntropy
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y' _ => ?_
    simp [e, Fintype.sum_bool, add_comm]
  have hEL : (∑ y : Fin k → Bool, Q.pmf y * ℓ.val y) =
      ∑ y' : Fin (k - 1) → Bool,
        (Q.pmf (vecSnoc hk y' false) * ℓ.val (vecSnoc hk y' false) +
         Q.pmf (vecSnoc hk y' true) * ℓ.val (vecSnoc hk y' true)) := by
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y' _ => ?_
    simp [e, Fintype.sum_bool, add_comm]
  rw [hHQ, hEL]
  unfold shannonEntropy
  simp_rw [hinit_pmf]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y' _ => ?_
  exact binary_gibbs_kraft (Q.nonneg _) (Q.nonneg _) (ℓ.kraft y')

/-! ### 4. Markov / Window Decomposition of the Trapdoor Channel -/

/-- Output slice `Y_u^{u+k-1}` equals running the channel from `S_u` on `X_u^{u+k-1}`
with coins `C_u^{u+k-1}`. -/
lemma trapdoorOut_slice {n k : ℕ} (s₀ : Bool) (x c : Fin n → Bool)
    (u : ℕ) (hu : u + k ≤ n) :
    vecSlice (trapdoorOut s₀ x c) u hu =
      trapdoorOut (stateAt s₀ x c ⟨u, by omega⟩) (vecSlice x u hu) (vecSlice c u hu) := by
  have hst : ∀ t : Fin (k + 1),
      stateAt s₀ x c ⟨u + t.1, by omega⟩ =
        stateAt (stateAt s₀ x c ⟨u, by omega⟩) (vecSlice x u hu) (vecSlice c u hu) t := by
    intro t
    induction t using Fin.induction with
    | zero => simp [stateAt_zero]
    | succ i ih =>
      have h1 : (⟨u + i.succ.1, by omega⟩ : Fin (n + 1)) = (⟨u + i.1, by omega⟩ : Fin n).succ := by
        ext; simp [Fin.val_succ, Nat.add_assoc]
      rw [h1, stateAt_succ, stateAt_succ]
      have hcast : (⟨u + i.1, by omega⟩ : Fin n).castSucc = ⟨u + i.castSucc.1, by omega⟩ := rfl
      rw [hcast, ih]
      rfl
  funext i
  unfold vecSlice trapdoorOut
  have hcast : (⟨u + i.1, by omega⟩ : Fin n).castSucc = ⟨u + i.castSucc.1, by omega⟩ := rfl
  rw [hcast, hst i.castSucc]
  rfl

/-- Expectation of `ℓ(Y_u^{u+k-1})` conditioned on `X^n = x^n` equals
`∑_{c} coinDist(c) * g_ℓ(S_u, x_u^{u+k-1})`. -/
lemma expected_codeLength_slice {n k : ℕ} {hk : 1 ≤ k} (ℓ : CodeLength k hk)
    (s₀ : Bool) (x : Fin n → Bool) (u : ℕ) (hu : u + k ≤ n) :
    (∑ c : Fin n → Bool, (coinDist n).pmf c * ℓ.val (vecSlice (trapdoorOut s₀ x c) u hu)) =
      ∑ c : Fin n → Bool, (coinDist n).pmf c *
        gEll ℓ (stateAt s₀ x c ⟨u, by omega⟩) (vecSlice x u hu) := by
  classical
  -- Split coins `Fin n → Bool` into `(c_in : Fin k → Bool)` on `[u, u+k)` and `c_out` outside `[u, u+k)`.
  let inRange : Fin n → Prop := fun i => u ≤ i.1 ∧ i.1 < u + k
  let e : (Fin n → Bool) ≃ ((Fin k → Bool) × ({ i : Fin n // ¬ inRange i } → Bool)) :=
    { toFun := fun c => (vecSlice c u hu, fun i => c i.1)
      invFun := fun p i =>
        if h : inRange i then p.1 ⟨i.1 - u, by omega⟩ else p.2 ⟨i, h⟩
      left_inv := fun c => by
        funext i
        by_cases h : inRange i
        · simp [h, vecSlice, Nat.add_sub_cancel' h.1]
        · simp [h]
      right_inv := fun ⟨c1, c2⟩ => by
        apply Prod.ext
        · funext i
          have h : inRange ⟨u + i.1, by omega⟩ := ⟨Nat.le_add_right u i.1, Nat.add_lt_add_left i.2 u⟩
          simp [vecSlice, h]
        · funext ⟨i, hi⟩
          simp [hi] }
  have hstate_indep : ∀ (c1 c1' : Fin k → Bool) (c2 : { i : Fin n // ¬ inRange i } → Bool),
      stateAt s₀ x (e.symm (c1, c2)) ⟨u, by omega⟩ =
        stateAt s₀ x (e.symm (c1', c2)) ⟨u, by omega⟩ := by
    intro c1 c1' c2
    apply stateAt_eq_of_coins_lt
    intro i hi
    have hnot : ¬ inRange i := fun h => Nat.not_le_of_gt hi h.1
    simp [e, hnot]
  have hcard_out : Fintype.card { i : Fin n // ¬ inRange i } = n - k := by
    have hin : Fintype.card { i : Fin n // inRange i } = k := by
      let ek : { i : Fin n // inRange i } ≃ Fin k :=
        { toFun := fun i => ⟨i.1.1 - u, by omega⟩
          invFun := fun j => ⟨⟨u + j.1, by omega⟩, ⟨Nat.le_add_right u j.1, Nat.add_lt_add_left j.2 u⟩⟩
          left_inv := fun ⟨⟨i, hi⟩, ⟨h1, h2⟩⟩ => by ext; simp [Nat.add_sub_cancel' h1]
          right_inv := fun ⟨j, hj⟩ => by ext; simp }
      rw [Fintype.card_congr ek, Fintype.card_fin]
    have htot := Fintype.card_subtype_compl inRange
    rw [Fintype.card_fin, hin] at htot
    exact htot
  have hpmf_split : ∀ c1 c2,
      (coinDist n).pmf (e.symm (c1, c2)) =
        (coinDist k).pmf c1 * ((1 / 2 : ℝ) ^ (n - k)) := by
    intro c1 c2
    rw [coinDist_pmf, coinDist_pmf, ← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
  conv_rhs => rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun c2 _ => ?_
  set s := stateAt s₀ x (e.symm (fun _ => false, c2)) ⟨u, by omega⟩
  have hs : ∀ c1, stateAt s₀ x (e.symm (c1, c2)) ⟨u, by omega⟩ = s := fun c1 =>
    hstate_indep c1 (fun _ => false) c2
  have hslice_c : ∀ c1, vecSlice (e.symm (c1, c2)) u hu = c1 := by
    intro c1
    funext i
    have h : inRange ⟨u + i.1, by omega⟩ := ⟨Nat.le_add_right u i.1, Nat.add_lt_add_left i.2 u⟩
    simp [vecSlice, e, h]
  simp_rw [trapdoorOut_slice, hs, hslice_c, hpmf_split]
  -- Now factor out `(1/2)^(n-k)` and evaluate both sides
  have hL : (∑ c1 : Fin k → Bool,
      (coinDist k).pmf c1 * (1 / 2 : ℝ) ^ (n - k) *
        ℓ.val (trapdoorOut s (vecSlice x u hu) c1)) =
      (1 / 2 : ℝ) ^ (n - k) * gEll ℓ s (vecSlice x u hu) := by
    unfold gEll channelOutDist ProbDist.map; dsimp only
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c1 _ => ?_
    rw [Finset.mul_sum]
    rw [Finset.sum_eq_single (trapdoorOut s (vecSlice x u hu) c1)]
    · simp; ring
    · intro y _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (∑ c1 : Fin k → Bool,
      (coinDist k).pmf c1 * (1 / 2 : ℝ) ^ (n - k) * gEll ℓ s (vecSlice x u hu)) =
      (1 / 2 : ℝ) ^ (n - k) * gEll ℓ s (vecSlice x u hu) := by
    have : ∀ c1 : Fin k → Bool,
        (coinDist k).pmf c1 * (1 / 2 : ℝ) ^ (n - k) * gEll ℓ s (vecSlice x u hu) =
        (coinDist k).pmf c1 * ((1 / 2 : ℝ) ^ (n - k) * gEll ℓ s (vecSlice x u hu)) := fun _ => by ring
    simp_rw [this, ← Finset.sum_mul, (coinDist k).sum_one, one_mul]
  rw [hL, hR]

/-- Expectation of `h(S_{u+1}, x_{u+1}^{u+k-1})` equals expectation of `(Th)(S_u, x_u^{u+k-1})`. -/
lemma expected_potential_step {n k : ℕ} {hk : 1 ≤ k}
    (h : Bool × (Fin (k - 1) → Bool) → ℝ)
    (s₀ : Bool) (x : Fin n → Bool) (u : ℕ) (hu : u + k ≤ n) :
    (∑ c : Fin n → Bool, (coinDist n).pmf c *
        h (stateAt s₀ x c ⟨u + 1, by omega⟩, vecTail (vecSlice x u hu))) =
      ∑ c : Fin n → Bool, (coinDist n).pmf c *
        T_op hk h (stateAt s₀ x c ⟨u, by omega⟩) (vecSlice x u hu) := by
  let t : Fin n := ⟨u, by omega⟩
  -- Average over toggling coin `c t`
  have hsplit : ∀ f : (Fin n → Bool) → ℝ,
      ∑ c : Fin n → Bool, f c =
        (1 / 2 : ℝ) * ∑ c : Fin n → Bool, (f (Function.update c t false) + f (Function.update c t true)) := by
    intro f
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun c => Function.update c t (!(c t))
        invFun := fun c => Function.update c t (!(c t))
        left_inv := fun c => by funext j; by_cases hjt : j = t <;> simp [Function.update, hjt]
        right_inv := fun c => by funext j; by_cases hjt : j = t <;> simp [Function.update, hjt] }
    have h1 : ∑ c : Fin n → Bool, (f c + f (e c)) = 2 * ∑ c : Fin n → Bool, f c := by
      rw [Finset.sum_add_distrib, Fintype.sum_equiv e _ _ (fun _ => rfl)]; ring
    have h2 : ∀ c : Fin n → Bool,
        f c + f (e c) = f (Function.update c t false) + f (Function.update c t true) := by
      intro c
      cases hc : c t
      · have hA : Function.update c t false = c := Function.update_eq_self_iff.mpr hc.symm
        have hB : e c = Function.update c t true := by simp [e, hc]
        rw [hA, hB]
      · have hA : Function.update c t true = c := Function.update_eq_self_iff.mpr hc.symm
        have hB : e c = Function.update c t false := by simp [e, hc]
        rw [hA, hB, add_comm]
    simp_rw [← h2, h1]; ring
  rw [hsplit]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsucc_eq : (⟨u + 1, by omega⟩ : Fin (n + 1)) = t.succ := rfl
  have hcast_eq : (⟨u, by omega⟩ : Fin (n + 1)) = t.castSucc := rfl
  rw [hsucc_eq, stateAt_succ, stateAt_succ, stateAt_update_self, stateAt_update_self, hcast_eq]
  unfold T_op
  have hvs : vecSlice x u hu ⟨0, by omega⟩ = x t := by simp [vecSlice, t]
  rw [hvs]
  simp only [coinDist_pmf, Function.update_self]
  cases stateAt s₀ x c t.castSucc <;> cases x t <;> simp [trapdoorStep] <;> ring

/-! ### 5. Chain Rule Upper Bound for `H(Y^n)` via Window Code Lengths -/

/-- Conditioning reduces entropy for `H(Y_t | Y_0^{t-1}) ≤ H(Y_t | Y_{t-k+1}^{t-1})`. -/
lemma entropy_prefix_step_le_slice {n k : ℕ} {hk : 1 ≤ k}
    (Q : ProbDist (Fin n → Bool)) (u : ℕ) (hu : u + k ≤ n) :
    shannonEntropy (Q.map (fun y => vecPrefix y hu)) -
      shannonEntropy (Q.map (fun y => vecPrefix y (by omega : u + k - 1 ≤ n))) ≤
      shannonEntropy (Q.map (fun y => vecSlice y u hu)) -
        shannonEntropy ((Q.map (fun y => vecSlice y u hu)).map vecInit) := by
  -- Use strong subadditivity `condMutualInfo_nonneg` for
  -- `A = Y_0^{u-1}` (prefix before slice), `B = Y_{u+k-1}` (last bit), `C = Y_u^{u+k-2}` (slice init).
  -- Actually `H(B | A, C) ≤ H(B | C)`, i.e. `H(A, B, C) - H(A, C) ≤ H(B, C) - H(C)`!
  let fA : (Fin n → Bool) → (Fin u → Bool) := fun y => vecPrefix y (by omega)
  let fB : (Fin n → Bool) → Bool := fun y => y ⟨u + k - 1, by omega⟩
  let fC : (Fin n → Bool) → (Fin (k - 1) → Bool) := fun y => vecInit (vecSlice y u hu)
  let P3 : ProbDist ((Fin u → Bool) × Bool × (Fin (k - 1) → Bool)) :=
    Q.map (fun y => (fA y, fB y, fC y))
  have hcmi := condMutualInfo_nonneg P3
  unfold condMutualInfo at hcmi; dsimp only at hcmi
  -- Identify the 4 terms of `condMutualInfo P3` with our 4 entropies via bijections
  have hP3 : shannonEntropy P3 = shannonEntropy (Q.map (fun y => vecPrefix y hu)) := by
    let e : ((Fin u → Bool) × Bool × (Fin (k - 1) → Bool)) ≃ (Fin (u + k) → Bool) :=
      { toFun := fun ⟨a, b, c⟩ i =>
          if h1 : i.1 < u then a ⟨i.1, h1⟩
          else if h2 : i.1 < u + k - 1 then c ⟨i.1 - u, by omega⟩
          else b
        invFun := fun v =>
          (fun i => v ⟨i.1, by omega⟩,
           v ⟨u + k - 1, by omega⟩,
           fun j => v ⟨u + j.1, by omega⟩)
        left_inv := fun ⟨a, b, c⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · funext i; simp [i.2]
          · have h1 : ¬ (u + k - 1 < u) := by omega
            have h2 : ¬ (u + k - 1 < u + k - 1) := lt_irrefl _
            simp [h1, h2]
          · funext j
            have h1 : ¬ (u + j.1 < u) := by omega
            have h2 : u + j.1 < u + k - 1 := by omega
            simp [h1, h2]
        right_inv := fun v => by
          funext i
          by_cases h1 : i.1 < u
          · simp [h1]
          · by_cases h2 : i.1 < u + k - 1
            · simp only [h1, h2, ↓reduceDIte]
              have : u + (i.1 - u) = i.1 := by omega
              congr 1; exact Fin.ext this
            · simp only [h1, h2, ↓reduceDIte]
              have : u + k - 1 = i.1 := by omega
              congr 1; exact Fin.ext this }
    rw [← shannonEntropy_map_equiv e P3]
    congr 1
    rw [map_comp_eq]
    congr 1
    funext y i
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk, fA, fB, fC, vecPrefix, vecInit, vecSlice]
    by_cases h1 : i.1 < u
    · simp [h1]
    · by_cases h2 : i.1 < u + k - 1
      · simp only [h1, h2, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
      · simp only [h1, h2, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; have := i.2; omega
  have hPxz : shannonEntropy (P3.map (fun t => (t.1, t.2.2))) =
      shannonEntropy (Q.map (fun y => vecPrefix y (by omega : u + k - 1 ≤ n))) := by
    let e : ((Fin u → Bool) × (Fin (k - 1) → Bool)) ≃ (Fin (u + k - 1) → Bool) :=
      { toFun := fun ⟨a, c⟩ i =>
          if h1 : i.1 < u then a ⟨i.1, h1⟩ else c ⟨i.1 - u, by omega⟩
        invFun := fun v =>
          (fun i => v ⟨i.1, by omega⟩, fun j => v ⟨u + j.1, by omega⟩)
        left_inv := fun ⟨a, c⟩ => by
          apply Prod.ext
          · funext i; simp [i.2]
          · funext j; dsimp only; have h1 : ¬ (u + j.1 < u) := by omega
            simp only [h1, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun v => by
          funext i
          by_cases h1 : i.1 < u
          · simp [h1]
          · simp only [h1, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
    rw [← shannonEntropy_map_equiv e]
    congr 1
    rw [map_comp_eq, map_comp_eq]
    congr 1
    funext y i
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk, fA, fC, vecPrefix, vecInit, vecSlice]
    by_cases h1 : i.1 < u
    · simp [h1]
    · simp only [h1, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
  have hPyz : shannonEntropy (P3.map (fun t => (t.2.1, t.2.2))) =
      shannonEntropy (Q.map (fun y => vecSlice y u hu)) := by
    let e : (Bool × (Fin (k - 1) → Bool)) ≃ (Fin k → Bool) :=
      { toFun := fun ⟨b, c⟩ => vecSnoc hk c b
        invFun := fun v => (v ⟨k - 1, by omega⟩, vecInit v)
        left_inv := fun ⟨b, c⟩ => Prod.ext (vecSnoc_last hk c b) (vecInit_snoc hk c b)
        right_inv := fun v => vecSnoc_init hk v }
    rw [← shannonEntropy_map_equiv e]
    congr 1
    rw [map_comp_eq, map_comp_eq]
    congr 1
    funext y
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk, fB, fC]
    have hlast : y ⟨u + k - 1, by omega⟩ = vecSlice y u hu ⟨k - 1, by omega⟩ := by
      unfold vecSlice; congr 1; apply Fin.ext; dsimp only; omega
    rw [hlast, vecSnoc_init]
  have hPz : shannonEntropy (P3.map (fun t => t.2.2)) =
      shannonEntropy ((Q.map (fun y => vecSlice y u hu)).map vecInit) := by
    congr 1
    rw [map_comp_eq, map_comp_eq]
    rfl
  rw [hP3, hPxz, hPyz, hPz] at hcmi
  linarith

/-- Telescoping upper bound on `H(Y^n)` via Kraft code length `ℓ ∈ L_k`:
`H(Y^n) ≤ (k - 1) + ∑_{u=0}^{n-k} E[ℓ(Y_u^{u+k-1})]`. -/
lemma entropy_le_prefix_add_codeLength {n k : ℕ} {hk : 1 ≤ k} (hn : k ≤ n)
    (Q : ProbDist (Fin n → Bool)) (ℓ : CodeLength k hk) :
    shannonEntropy Q ≤ ((k - 1 : ℕ) : ℝ) +
      ∑ u : Fin (n - k + 1),
        ∑ y : Fin n → Bool, Q.pmf y * ℓ.val (vecSlice y u.1 (by omega)) := by
  -- Prove by induction on `m` (from `k - 1` to `n`) that
  -- `H(Y^{m}) ≤ H(Y^{k-1}) + ∑_{u=0}^{m-k} E[ℓ(Y_u^{u+k-1})]`
  have hbase : shannonEntropy (Q.map (fun y => vecPrefix y (by omega : k - 1 ≤ n))) ≤
      ((k - 1 : ℕ) : ℝ) := by
    have h1 := shannonEntropy_le_log2_card (Q.map (fun y => vecPrefix y (by omega : k - 1 ≤ n)))
    have hcard : log2 (Fintype.card (Fin (k - 1) → Bool) : ℝ) = ((k - 1 : ℕ) : ℝ) := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, log2]
      rw [Real.log_pow]
      have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      exact mul_div_cancel_right₀ ((k - 1 : ℕ) : ℝ) hlog2
    linarith
  have hind : ∀ d : ℕ, (hd : d ≤ n - k + 1) →
      shannonEntropy (Q.map (fun y => vecPrefix y (by omega : (k - 1) + d ≤ n))) ≤
        shannonEntropy (Q.map (fun y => vecPrefix y (by omega : k - 1 ≤ n))) +
          ∑ u ∈ Finset.range d,
            if hu : u + k ≤ n then
              ∑ y : Fin n → Bool, Q.pmf y * ℓ.val (vecSlice y u hu)
            else 0 := by
    intro d
    induction d with
    | zero =>
      intro _
      simp
    | succ d ih =>
      intro hd
      have hstep := entropy_prefix_step_le_slice (hk := hk) Q d (by omega : d + k ≤ n)
      have hgibbs := condEntropy_le_expected_codeLength
        (Q.map (fun y => vecSlice y d (by omega : d + k ≤ n))) ℓ
      have hE : (∑ y : Fin k → Bool,
          (Q.map (fun y => vecSlice y d (by omega : d + k ≤ n))).pmf y * ℓ.val y) =
          ∑ y : Fin n → Bool, Q.pmf y * ℓ.val (vecSlice y d (by omega : d + k ≤ n)) := by
        classical
        unfold ProbDist.map
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single (vecSlice y d (by omega : d + k ≤ n))]
        · simp
        · intro y' _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hprev := ih (Nat.le_of_succ_le hd)
      have hEq1 : shannonEntropy (Q.map (fun y => vecPrefix y (by omega : (k - 1) + (d + 1) ≤ n))) =
          shannonEntropy (Q.map (fun y => vecPrefix y (by omega : d + k ≤ n))) := by
        have hlen : (k - 1) + (d + 1) = d + k := by omega
        let e : (Fin ((k - 1) + (d + 1)) → Bool) ≃ (Fin (d + k) → Bool) :=
          Equiv.arrowCongr (finCongr hlen) (Equiv.refl Bool)
        rw [← shannonEntropy_map_equiv e]
        congr 1; rw [map_comp_eq]; congr 1
      have hEq2 : shannonEntropy (Q.map (fun y => vecPrefix y (by omega : (k - 1) + d ≤ n))) =
          shannonEntropy (Q.map (fun y => vecPrefix y (by omega : d + k - 1 ≤ n))) := by
        have hlen : (k - 1) + d = d + k - 1 := by omega
        let e : (Fin ((k - 1) + d) → Bool) ≃ (Fin (d + k - 1) → Bool) :=
          Equiv.arrowCongr (finCongr hlen) (Equiv.refl Bool)
        rw [← shannonEntropy_map_equiv e]
        congr 1; rw [map_comp_eq]; congr 1
      rw [Finset.sum_range_succ, dif_pos (by omega : d + k ≤ n)]
      rw [hEq1]
      rw [hEq2] at hprev
      linarith
  have hfull := hind (n - k + 1) le_rfl
  have htop : shannonEntropy (Q.map (fun y => vecPrefix y (by omega : (k - 1) + (n - k + 1) ≤ n))) =
      shannonEntropy Q := by
    have hlen : (k - 1) + (n - k + 1) = n := by omega
    let e : (Fin ((k - 1) + (n - k + 1)) → Bool) ≃ (Fin n → Bool) :=
      Equiv.arrowCongr (finCongr hlen) (Equiv.refl Bool)
    rw [← shannonEntropy_map_equiv e]
    congr 1
    rw [map_comp_eq]
    have hid : e ∘ (fun y => vecPrefix y (by omega : (k - 1) + (n - k + 1) ≤ n)) = id := by
      funext y i; simp [e, vecPrefix]
    rw [hid]
    classical
    apply probDist_ext; intro y
    unfold ProbDist.map
    dsimp only
    rw [Finset.sum_eq_single y]
    · simp
    · intro y' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [htop] at hfull
  have hsum_eq : (∑ u ∈ Finset.range (n - k + 1),
      if hu : u + k ≤ n then
        ∑ y : Fin n → Bool, Q.pmf y * ℓ.val (vecSlice y u hu)
      else 0) =
      ∑ u : Fin (n - k + 1),
        ∑ y : Fin n → Bool, Q.pmf y * ℓ.val (vecSlice y u.1 (by omega)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [dif_pos (by omega)]
  rw [hsum_eq] at hfull
  linarith

/-! ### 6. Lemma 2: Window Dual Bound (`lem:window`) -/

/-- **Lemma 2 (Window dual bound):** For `k ≥ 2`, `ℓ ∈ L_k`, `h ∈ ℝ^{2^k}`, `s₀ ∈ {0,1}`,
`n ≥ k`, and any input law `P_{X^n}`,
`(1/n) I(X^n; Y^n) ≤ ρ_k(ℓ, h) + (k - 1 + max h - min h) / n`. -/
theorem lemma_window_dual {k : ℕ} (hk : 2 ≤ k)
    (ℓ : CodeLength k (by omega)) (h : Bool × (Fin (k - 1) → Bool) → ℝ)
    (s₀ : Bool) {n : ℕ} (hn : k ≤ n) (P_X : ProbDist (Fin n → Bool)) :
    (1 / (n : ℝ)) * mutualInfo (channelJointDist s₀ P_X) ≤
      rho_k ℓ h +
        (((k - 1 : ℕ) : ℝ) +
          Finset.univ.sup' Finset.univ_nonempty h -
          Finset.univ.inf' Finset.univ_nonempty h) / (n : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hn_pos : 0 < n := by omega
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  -- Step 1: `I(X^n; Y^n) = H(Y^n) - H(Y^n | X^n)`
  have hI_eq : mutualInfo (channelJointDist s₀ P_X) =
      shannonEntropy (channelJointDist s₀ P_X).snd -
        condEntropy ((channelJointDist s₀ P_X).map Prod.swap) := by
    unfold mutualInfo condEntropy
    rw [shannonEntropy_swap, snd_map_swap]
    ring
  -- Step 2: Upper bound `H(Y^n)` via `entropy_le_prefix_add_codeLength`
  have hHY := entropy_le_prefix_add_codeLength (hk := hk1) hn (channelJointDist s₀ P_X).snd ℓ
  -- Rewrite `E[ℓ(Y_u^{u+k-1})]` as expectation over `(x, c)`
  have hE_pull : ∀ u : Fin (n - k + 1),
      (∑ y : Fin n → Bool, (channelJointDist s₀ P_X).snd.pmf y * ℓ.val (vecSlice y u.1 (by omega))) =
        ∑ x : Fin n → Bool, P_X.pmf x *
          ∑ c : Fin n → Bool, (coinDist n).pmf c *
            gEll ℓ (stateAt s₀ x c ⟨u.1, by omega⟩) (vecSlice x u.1 (by omega)) := by
    intro u
    classical
    unfold channelJointDist ProbDist.snd ProbDist.map ProbDist.prod
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ x0 : Fin n → Bool,
        ∑ y : Fin n → Bool,
          (∑ xc : (Fin n → Bool) × (Fin n → Bool),
            if (xc.1, trapdoorOut s₀ xc.1 xc.2) = (x0, y) then P_X.pmf xc.1 * (coinDist n).pmf xc.2 else 0) *
            ℓ.val (vecSlice y u.1 (by omega)) =
        P_X.pmf x0 *
          ∑ c : Fin n → Bool, (coinDist n).pmf c *
            ℓ.val (vecSlice (trapdoorOut s₀ x0 c) u.1 (by omega)) := by
      intro x0
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x0]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single (trapdoorOut s₀ x0 c)]
        · simp; ring
        · intro y _ hne; simp [Ne.symm hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro x' _ hne
        apply Finset.sum_eq_zero; intro c _
        apply Finset.sum_eq_zero; intro y _
        have : (x', trapdoorOut s₀ x' c) ≠ (x0, y) := fun h => hne (congrArg Prod.fst h)
        simp [this]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    refine Finset.sum_congr rfl fun x0 _ => ?_
    simp_rw [← Finset.sum_mul]
    rw [h1 x0, expected_codeLength_slice]
  simp_rw [hE_pull] at hHY
  -- Step 3: Lower bound `H(Y^n | X^n)` by restricting the sum to `u ∈ [0, n - k]`
  have hHcond : condEntropy ((channelJointDist s₀ P_X).map Prod.swap) ≥
      ∑ u : Fin (n - k + 1),
        ∑ x : Fin n → Bool, P_X.pmf x *
          ∑ c : Fin n → Bool, (coinDist n).pmf c *
            (if stateAt s₀ x c ⟨u.1, by omega⟩ ≠ x ⟨u.1, by omega⟩ then (1 : ℝ) else 0) := by
    rw [lemma_belief_inputLaw]
    have hterm : ∀ t : Fin n,
        ∑ x : Fin n → Bool, P_X.pmf x * |boolToReal (x t) - belief s₀ x t.castSucc| =
          ∑ x : Fin n → Bool, P_X.pmf x *
            ∑ c : Fin n → Bool, (coinDist n).pmf c *
              (if stateAt s₀ x c t.castSucc ≠ x t then (1 : ℝ) else 0) := by
      intro t
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      rw [← mismatch_prob_eq_abs_sub_belief]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> ring
    simp_rw [hterm]
    -- Embed `Fin (n - k + 1)` into `Fin n`
    let emb : Fin (n - k + 1) ↪ Fin n :=
      ⟨fun u => ⟨u.1, by omega⟩, fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩
    have hsub : Finset.univ.map emb ⊆ Finset.univ := Finset.subset_univ _
    have hnn : ∀ t : Fin n,
        0 ≤ ∑ x : Fin n → Bool, P_X.pmf x *
          ∑ c : Fin n → Bool, (coinDist n).pmf c *
            (if stateAt s₀ x c t.castSucc ≠ x t then (1 : ℝ) else 0) := by
      intro t
      refine Finset.sum_nonneg fun x _ => mul_nonneg (P_X.nonneg x) ?_
      refine Finset.sum_nonneg fun c _ => mul_nonneg ((coinDist n).nonneg c) ?_
      split_ifs <;> norm_num
    calc ∑ u : Fin (n - k + 1),
          ∑ x : Fin n → Bool, P_X.pmf x *
            ∑ c : Fin n → Bool, (coinDist n).pmf c *
              (if stateAt s₀ x c ⟨u.1, by omega⟩ ≠ x ⟨u.1, by omega⟩ then (1 : ℝ) else 0)
        = ∑ t ∈ Finset.univ.map emb,
            ∑ x : Fin n → Bool, P_X.pmf x *
              ∑ c : Fin n → Bool, (coinDist n).pmf c *
                (if stateAt s₀ x c t.castSucc ≠ x t then (1 : ℝ) else 0) := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ t : Fin n,
            ∑ x : Fin n → Bool, P_X.pmf x *
              ∑ c : Fin n → Bool, (coinDist n).pmf c *
                (if stateAt s₀ x c t.castSucc ≠ x t then (1 : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hnn t)
  -- Step 4: Telescoping potential sum for each `x : Fin n → Bool`
  set hMax := Finset.univ.sup' Finset.univ_nonempty h
  set hMin := Finset.univ.inf' Finset.univ_nonempty h
  have hper_x : ∀ x : Fin n → Bool,
      ∑ u : Fin (n - k + 1),
        ∑ c : Fin n → Bool, (coinDist n).pmf c *
          (gEll ℓ (stateAt s₀ x c ⟨u.1, by omega⟩) (vecSlice x u.1 (by omega)) -
           (if stateAt s₀ x c ⟨u.1, by omega⟩ ≠ x ⟨u.1, by omega⟩ then (1 : ℝ) else 0)) ≤
        ((n - k + 1 : ℕ) : ℝ) * rho_k ℓ h + (hMax - hMin) := by
    intro x
    -- Define `σ(u, c) = (S_u, x_u^{u+k-2})` for `0 ≤ u ≤ n - k + 1`
    let σ : (u : ℕ) → (u + (k - 1) ≤ n) → (Fin n → Bool) → Bool × (Fin (k - 1) → Bool) :=
      fun u hu c => (stateAt s₀ x c ⟨u, by omega⟩, vecSlice x u hu)
    -- Add telescoping `E[h(σ(u+1))] - E[h(σ(u))]` to each term `u`
    have htel :
        ∑ u : Fin (n - k + 1),
          ((∑ c : Fin n → Bool, (coinDist n).pmf c * h (σ (u.1 + 1) (by omega) c)) -
           (∑ c : Fin n → Bool, (coinDist n).pmf c * h (σ u.1 (by omega) c))) =
        (∑ c : Fin n → Bool, (coinDist n).pmf c * h (σ (n - k + 1) (by omega) c)) -
        (∑ c : Fin n → Bool, (coinDist n).pmf c * h (σ 0 (by omega) c)) := by
      let φ : ℕ → ℝ := fun u =>
        if hu : u + (k - 1) ≤ n then
          ∑ c : Fin n → Bool, (coinDist n).pmf c * h (σ u hu c)
        else 0
      have hsum : (∑ u : Fin (n - k + 1),
          ((∑ c : Fin n → Bool, (coinDist n).pmf c * h (σ (u.1 + 1) (by omega) c)) -
           (∑ c : Fin n → Bool, (coinDist n).pmf c * h (σ u.1 (by omega) c)))) =
          ∑ u ∈ Finset.range (n - k + 1), (φ (u + 1) - φ u) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp [φ, show u.1 + 1 + (k - 1) ≤ n by omega, show u.1 + (k - 1) ≤ n by omega]
      rw [hsum, Finset.sum_range_sub φ (n - k + 1)]
      have h1 : n - k + 1 + (k - 1) ≤ n := by omega
      have h2 : 0 + (k - 1) ≤ n := by omega
      simp only [φ, h1, h2, ↓reduceDIte]
    have htel_ge : -(hMax - hMin) ≤
        (∑ c : Fin n → Bool, (coinDist n).pmf c * h (σ (n - k + 1) (by omega) c)) -
        (∑ c : Fin n → Bool, (coinDist n).pmf c * h (σ 0 (by omega) c)) := by
      have h1 : hMin ≤ ∑ c : Fin n → Bool, (coinDist n).pmf c * h (σ (n - k + 1) (by omega) c) := by
        calc hMin = ∑ c : Fin n → Bool, (coinDist n).pmf c * hMin := by
              rw [← Finset.sum_mul, (coinDist n).sum_one, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun c _ =>
              mul_le_mul_of_nonneg_left (Finset.inf'_le h (Finset.mem_univ _)) ((coinDist n).nonneg c)
      have h2 : ∑ c : Fin n → Bool, (coinDist n).pmf c * h (σ 0 (by omega) c) ≤ hMax := by
        calc _ ≤ ∑ c : Fin n → Bool, (coinDist n).pmf c * hMax :=
              Finset.sum_le_sum fun c _ =>
                mul_le_mul_of_nonneg_left (Finset.le_sup' h (Finset.mem_univ _)) ((coinDist n).nonneg c)
          _ = hMax := by rw [← Finset.sum_mul, (coinDist n).sum_one, one_mul]
      linarith
    have hbound_u : ∀ u : Fin (n - k + 1),
        (∑ c : Fin n → Bool, (coinDist n).pmf c *
          (gEll ℓ (stateAt s₀ x c ⟨u.1, by omega⟩) (vecSlice x u.1 (by omega)) -
           (if stateAt s₀ x c ⟨u.1, by omega⟩ ≠ x ⟨u.1, by omega⟩ then (1 : ℝ) else 0))) +
        ((∑ c : Fin n → Bool, (coinDist n).pmf c * h (σ (u.1 + 1) (by omega) c)) -
         (∑ c : Fin n → Bool, (coinDist n).pmf c * h (σ u.1 (by omega) c))) ≤
        rho_k ℓ h := by
      intro u
      have hstep_h : (∑ c : Fin n → Bool, (coinDist n).pmf c * h (σ (u.1 + 1) (by omega) c)) =
          ∑ c : Fin n → Bool, (coinDist n).pmf c *
            T_op hk1 h (stateAt s₀ x c ⟨u.1, by omega⟩) (vecSlice x u.1 (by omega)) := by
        have htail_eq : vecSlice x (u.1 + 1) (by omega : u.1 + 1 + (k - 1) ≤ n) =
            vecTail (vecSlice x u.1 (by omega : u.1 + k ≤ n)) := by
          funext i; unfold vecSlice vecTail; congr 1; apply Fin.ext; dsimp only; omega
        have hrew : (∑ c : Fin n → Bool, (coinDist n).pmf c * h (σ (u.1 + 1) (by omega) c)) =
            ∑ c : Fin n → Bool, (coinDist n).pmf c *
              h (stateAt s₀ x c ⟨u.1 + 1, by omega⟩, vecTail (vecSlice x u.1 (by omega : u.1 + k ≤ n))) := by
          refine Finset.sum_congr rfl fun c _ => by unfold σ; rw [htail_eq]
        rw [hrew]
        exact expected_potential_step (hk := hk1) h s₀ x u.1 (by omega)
      rw [hstep_h]
      have hcomb :
          (∑ c : Fin n → Bool, (coinDist n).pmf c *
            (gEll ℓ (stateAt s₀ x c ⟨u.1, by omega⟩) (vecSlice x u.1 (by omega)) -
             (if stateAt s₀ x c ⟨u.1, by omega⟩ ≠ x ⟨u.1, by omega⟩ then (1 : ℝ) else 0))) +
          ((∑ c : Fin n → Bool, (coinDist n).pmf c *
            T_op hk1 h (stateAt s₀ x c ⟨u.1, by omega⟩) (vecSlice x u.1 (by omega))) -
           (∑ c : Fin n → Bool, (coinDist n).pmf c * h (σ u.1 (by omega) c))) =
          ∑ c : Fin n → Bool, (coinDist n).pmf c *
            rhoBracket ℓ h (stateAt s₀ x c ⟨u.1, by omega⟩) (vecSlice x u.1 (by omega)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hinit_eq : vecInit (vecSlice x u.1 (by omega : u.1 + k ≤ n)) =
            vecSlice x u.1 (by omega : u.1 + (k - 1) ≤ n) := rfl
        have hx0 : vecSlice x u.1 (by omega : u.1 + k ≤ n) ⟨0, by omega⟩ = x ⟨u.1, by omega⟩ := by
          unfold vecSlice; simp
        unfold rhoBracket σ
        rw [hinit_eq, hx0]
        ring
      rw [hcomb]
      calc ∑ c : Fin n → Bool, (coinDist n).pmf c *
            rhoBracket ℓ h (stateAt s₀ x c ⟨u.1, by omega⟩) (vecSlice x u.1 (by omega))
          ≤ ∑ c : Fin n → Bool, (coinDist n).pmf c * rho_k ℓ h :=
            Finset.sum_le_sum fun c _ =>
              mul_le_mul_of_nonneg_left (rhoBracket_le_rho_k ℓ h _ _) ((coinDist n).nonneg c)
        _ = rho_k ℓ h := by rw [← Finset.sum_mul, (coinDist n).sum_one, one_mul]
    have hsum_bound := Finset.sum_le_sum (s := Finset.univ) fun u _ => hbound_u u
    rw [Finset.sum_add_distrib, htel, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum_bound
    linarith
  -- Step 5: Average `hper_x` over `P_X` and combine with `hHY` and `hHcond`
  have havg :
      (∑ u : Fin (n - k + 1),
        ∑ x : Fin n → Bool, P_X.pmf x *
          ∑ c : Fin n → Bool, (coinDist n).pmf c *
            gEll ℓ (stateAt s₀ x c ⟨u.1, by omega⟩) (vecSlice x u.1 (by omega))) -
      (∑ u : Fin (n - k + 1),
        ∑ x : Fin n → Bool, P_X.pmf x *
          ∑ c : Fin n → Bool, (coinDist n).pmf c *
            (if stateAt s₀ x c ⟨u.1, by omega⟩ ≠ x ⟨u.1, by omega⟩ then (1 : ℝ) else 0)) ≤
      ((n - k + 1 : ℕ) : ℝ) * rho_k ℓ h + (hMax - hMin) := by
    rw [← Finset.sum_sub_distrib]
    have hswap :
        (∑ u : Fin (n - k + 1),
          ((∑ x : Fin n → Bool, P_X.pmf x *
              ∑ c : Fin n → Bool, (coinDist n).pmf c *
                gEll ℓ (stateAt s₀ x c ⟨u.1, by omega⟩) (vecSlice x u.1 (by omega))) -
           (∑ x : Fin n → Bool, P_X.pmf x *
              ∑ c : Fin n → Bool, (coinDist n).pmf c *
                (if stateAt s₀ x c ⟨u.1, by omega⟩ ≠ x ⟨u.1, by omega⟩ then (1 : ℝ) else 0)))) =
        ∑ x : Fin n → Bool, P_X.pmf x *
          ∑ u : Fin (n - k + 1),
            ∑ c : Fin n → Bool, (coinDist n).pmf c *
              (gEll ℓ (stateAt s₀ x c ⟨u.1, by omega⟩) (vecSlice x u.1 (by omega)) -
               (if stateAt s₀ x c ⟨u.1, by omega⟩ ≠ x ⟨u.1, by omega⟩ then (1 : ℝ) else 0)) := by
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]
    rw [hswap]
    calc _ ≤ ∑ x : Fin n → Bool, P_X.pmf x *
              (((n - k + 1 : ℕ) : ℝ) * rho_k ℓ h + (hMax - hMin)) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hper_x x) (P_X.nonneg x)
      _ = ((n - k + 1 : ℕ) : ℝ) * rho_k ℓ h + (hMax - hMin) := by
            rw [← Finset.sum_mul, P_X.sum_one, one_mul]
  -- Since `ρ_k(ℓ, h) ≥ 0` and `n - k + 1 ≤ n`, `(n - k + 1) * ρ_k ≤ n * ρ_k`
  have hnk : ((n - k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - k + 1 ≤ n)
  have hrho_nn : 0 ≤ rho_k ℓ h := rho_k_nonneg ℓ h
  have hI_le : mutualInfo (channelJointDist s₀ P_X) ≤
      (n : ℝ) * rho_k ℓ h + (((k - 1 : ℕ) : ℝ) + hMax - hMin) := by
    have hmul : ((n - k + 1 : ℕ) : ℝ) * rho_k ℓ h ≤ (n : ℝ) * rho_k ℓ h :=
      mul_le_mul_of_nonneg_right hnk hrho_nn
    linarith
  have hdiv := div_le_div_of_nonneg_right hI_le (le_of_lt hnr)
  have hne : (n : ℝ) ≠ 0 := ne_of_gt hnr
  calc (1 / (n : ℝ)) * mutualInfo (channelJointDist s₀ P_X)
      = mutualInfo (channelJointDist s₀ P_X) / (n : ℝ) := by ring
    _ ≤ ((n : ℝ) * rho_k ℓ h + (((k - 1 : ℕ) : ℝ) + hMax - hMin)) / (n : ℝ) := hdiv
    _ = rho_k ℓ h + (((k - 1 : ℕ) : ℝ) + hMax - hMin) / (n : ℝ) := by field_simp [hne]

/-- **Lemma 2 (corollary):** `C_TD ≤ ρ_k(ℓ, h)` for every `(ℓ, h)` and hence `C_TD ≤ ρ_k^*`. -/
theorem C_TD_le_rho_k {k : ℕ} (hk : 2 ≤ k)
    (ℓ : CodeLength k (by omega)) (h : Bool × (Fin (k - 1) → Bool) → ℝ) :
    C_TD ≤ rho_k ℓ h := by
  set M := ((k - 1 : ℕ) : ℝ) +
    Finset.univ.sup' Finset.univ_nonempty h -
    Finset.univ.inf' Finset.univ_nonempty h
  -- For every `n ≥ k`, `C_n false n ≤ rho_k ℓ h + M / n`
  have hCn : ∀ n : ℕ, k ≤ n → C_n false n ≤ rho_k ℓ h + M / (n : ℝ) := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    unfold C_n
    rw [if_neg hn0]
    have hne : ({ r : ℝ | ∃ Q : ProbDist (Fin n → Bool),
        r = mutualInfo (channelJointDist false Q) }).Nonempty :=
      ⟨mutualInfo (channelJointDist false ProbDist.uniform), ProbDist.uniform, rfl⟩
    have hsup : sSup { r : ℝ | ∃ Q : ProbDist (Fin n → Bool),
        r = mutualInfo (channelJointDist false Q) } ≤
        (n : ℝ) * (rho_k ℓ h + M / (n : ℝ)) := by
      apply csSup_le hne
      rintro r ⟨Q, rfl⟩
      have hle := lemma_window_dual hk ℓ h false hn Q
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hnr)
      rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hnr), one_mul] at hmul
      exact hmul
    calc (1 / (n : ℝ)) * sSup _ ≤ (1 / (n : ℝ)) * ((n : ℝ) * (rho_k ℓ h + M / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hsup (by positivity)
      _ = rho_k ℓ h + M / (n : ℝ) := by
          rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hnr), one_mul]
  -- Take `limsup` as `n → ∞`
  unfold C_TD
  have hbd_ge : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n => C_n false n) :=
    (Filter.isBoundedUnder_of (⟨0, fun n => C_n_nonneg false n⟩ : ∃ b, ∀ n, b ≤ C_n false n)).isCoboundedUnder_le
  -- For any `ε > 0`, eventually `C_n false n ≤ rho_k ℓ h + ε`
  apply le_of_forall_pos_le_add
  intro ε hε
  apply Filter.limsup_le_of_le hbd_ge
  rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := exists_nat_gt (max (|M| / ε) (k : ℝ))
  refine ⟨max k N, fun n hn => ?_⟩
  have hkn : k ≤ n := le_trans (le_max_left _ _) hn
  have hNn : N ≤ n := le_trans (le_max_right _ _) hn
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMdiv : M / (n : ℝ) ≤ ε := by
    have h1 : |M| / ε < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN (by exact_mod_cast hNn))
    have h2 : |M| < (n : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    have h3 : M ≤ |M| := le_abs_self M
    exact (div_le_iff₀ hnr).mpr (by linarith)
  linarith [hCn n hkn]

theorem C_TD_le_rho_k_star {k : ℕ} (hk : 2 ≤ k) :
    C_TD ≤ rho_k_star k (by omega) := by
  unfold rho_k_star
  apply le_csInf
  · -- Nonempty: constant code length `1` and potential `0`
    let ℓ₀ : CodeLength k (by omega) :=
      { val := fun _ => 1
        nonneg := fun _ => by norm_num
        kraft := fun _ => by norm_num }
    exact ⟨rho_k ℓ₀ (fun _ => 0), ℓ₀, (fun _ => 0), rfl⟩
  · rintro r ⟨ℓ, h, rfl⟩
    exact C_TD_le_rho_k hk ℓ h

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
