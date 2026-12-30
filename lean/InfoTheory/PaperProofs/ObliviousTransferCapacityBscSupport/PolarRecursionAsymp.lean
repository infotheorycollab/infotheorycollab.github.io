import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.RaoPrabhakaranExact

/-!
# Exact Second-Order Deficit of the Polarized Interactive Recursion (Theorem 2)

Formalizes Suda–Watanabe eq. (11) (`R_SW k p`) for dyadic block lengths `m = 2^k` and proves
Theorem 2 (`thm:sw-asymp`):
`sup_{k ≥ 1} R_{2^k}^{SW}(p) = h(p) - ½ p log₂(log₂(1/p)) + O(p)` as `p ↓ 0`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ObliviousTransferCapacityBsc

local instance : Std.Commutative xor := ⟨Bool.xor_comm⟩
local instance : Std.Associative xor := ⟨Bool.xor_assoc⟩

/-! ### Part 1: Unary Entropy Bound and Polar Transform `G_m` -/

/-- **Unary prefix code entropy bound**: for any distribution `P` on `Fin L`,
    `H(P) ≤ ∑ j : Fin L, P.pmf j * ((j.1 + 1) : ℝ)`.
    Proved directly by Gibbs' inequality against the sub-probability `q_j = 2^{-(j+1)}`. -/
lemma shannonEntropy_le_unary_expect {L : ℕ} (P : ProbDist (Fin L)) :
    shannonEntropy P ≤ ∑ j : Fin L, P.pmf j * ((j.1 + 1 : ℕ) : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- ∑_{j < L} 2^{-(j+1)} = 1 - 2^{-L} ≤ 1
  have hkraft : ∑ j : Fin L, ((2 : ℝ) ^ (j.1 + 1))⁻¹ ≤ 1 := by
    induction L with
    | zero => simp
    | succ n ih =>
      have hgeom : ∀ N : ℕ, ∑ i ∈ Finset.range N, ((1 / 2 : ℝ) ^ (i + 1)) = 1 - (1 / 2 : ℝ) ^ N := by
        intro N
        induction N with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, ihk]; ring
      have hsum : (∑ j : Fin (n + 1), ((2 : ℝ) ^ (j.1 + 1))⁻¹) =
          ∑ i ∈ Finset.range (n + 1), ((1 / 2 : ℝ) ^ (i + 1)) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => ((2 : ℝ) ^ (i + 1))⁻¹)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [one_div, inv_pow]
      rw [hsum, hgeom (n + 1)]
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
      linarith
  -- Gibbs inequality: for each j, -p_j ln p_j - p_j (j+1) ln 2 = p_j ln(2^{-(j+1)} / p_j) ≤ 2^{-(j+1)} - p_j
  have hterm : ∀ j : Fin L,
      negPLogP (P.pmf j) - P.pmf j * ((j.1 + 1 : ℕ) : ℝ) ≤
        (((2 : ℝ) ^ (j.1 + 1))⁻¹ - P.pmf j) / Real.log 2 := by
    intro j
    by_cases hp : P.pmf j ≤ 0
    · have hp0 : P.pmf j = 0 := le_antisymm hp (P.nonneg j)
      simp only [hp0, negPLogP, le_refl, ↓reduceIte, zero_mul, sub_zero]
      positivity
    · have hp_pos : 0 < P.pmf j := lt_of_not_ge hp
      have hq_pos : (0 : ℝ) < ((2 : ℝ) ^ (j.1 + 1))⁻¹ := by positivity
      have hln := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      have hmul := mul_le_mul_of_nonneg_left hln (le_of_lt hp_pos)
      have hrhs : P.pmf j * (((2 : ℝ) ^ (j.1 + 1))⁻¹ / P.pmf j - 1) =
          ((2 : ℝ) ^ (j.1 + 1))⁻¹ - P.pmf j := by
        field_simp [ne_of_gt hp_pos]
      rw [hrhs] at hmul
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hlog2_pos)
      have hlhs : P.pmf j * Real.log (((2 : ℝ) ^ (j.1 + 1))⁻¹ / P.pmf j) / Real.log 2 =
          negPLogP (P.pmf j) - P.pmf j * ((j.1 + 1 : ℕ) : ℝ) := by
        unfold negPLogP log2
        rw [if_neg (not_le.mpr hp_pos), Real.log_div (ne_of_gt hq_pos) (ne_of_gt hp_pos),
            Real.log_inv, Real.log_pow]
        field_simp [ne_of_gt hlog2_pos]
        ring
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, P.sum_one] at hsum
  have hnonpos : (∑ j : Fin L, ((2 : ℝ) ^ (j.1 + 1))⁻¹ - 1) / Real.log 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hlog2_pos)
  unfold shannonEntropy
  linarith

/-- Polar transform entry `(G_{2^k})_{r, c} = 1` iff `bits(c) ⊆ bits(r)` (0-based indexing). -/
def polarEntry (r c : ℕ) : Bool :=
  (r &&& c) == c

/-- Parity inner product `⟨g_c, e⟩` over `𝔽₂` for column `c` of `G_{2^k}`. -/
def polarParity {k : ℕ} (c : ℕ) (e : Fin (2 ^ k) → Bool) : Bool :=
  Finset.univ.fold xor false fun r : Fin (2 ^ k) => if polarEntry r.1 c then e r else false

/-- Column `0` (`g_1` in 1-based indexing) is the all-ones vector. -/
lemma polarEntry_zero (r : ℕ) : polarEntry r 0 = true := by
  simp [polarEntry]

/-- Parity of column `0` is the parity of Hamming weight (`odd (hammingWt e)`). -/
lemma polarParity_zero_eq_odd {k : ℕ} (e : Fin (2 ^ k) → Bool) :
    polarParity 0 e = decide (Odd (PassiveOTProtocol.hammingWt e)) := by
  unfold polarParity PassiveOTProtocol.hammingWt
  simp only [polarEntry_zero, ↓reduceIte]
  -- Both sides count `e r = true` mod 2
  have hfold : ∀ (s : Finset (Fin (2 ^ k))),
      s.fold xor false (fun r => e r) = decide (Odd (s.filter (fun r => e r = true)).card) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.fold_insert ha, ih, Finset.filter_insert]
      cases hea : e a
      · simp [hea]
      · have hnotmem : a ∉ t.filter (fun r => e r = true) := fun h => ha (Finset.mem_filter.mp h).1
        rw [if_pos rfl, Bool.true_xor, Finset.card_insert_of_notMem hnotmem]
        cases hodd : decide (Odd (t.filter (fun r => e r = true)).card)
        · have hne : ¬ Odd (t.filter (fun r => e r = true)).card := by simpa using hodd
          have hev : Even (t.filter (fun r => e r = true)).card := Nat.not_odd_iff_even.mp hne
          have hsucc : Odd ((t.filter (fun r => e r = true)).card + 1) := hev.add_one
          simp [hsucc]
        · have ho : Odd (t.filter (fun r => e r = true)).card := by simpa using hodd
          have hsucc : ¬ Odd ((t.filter (fun r => e r = true)).card + 1) := by
            rw [Nat.not_odd_iff_even]; exact ho.add_one
          simp [hsucc]
  exact hfold Finset.univ

/-- `polarParity c` is `false` on the all-zeros vector `0^m`. -/
lemma polarParity_zero_vec {k : ℕ} (c : ℕ) :
    polarParity c (fun _ : Fin (2 ^ k) => false) = false := by
  unfold polarParity
  have h : ∀ (s : Finset (Fin (2 ^ k))),
      s.fold xor false (fun r => if polarEntry r.1 c then false else false) = false := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih => rw [Finset.fold_insert ha, ih]; simp
  exact h Finset.univ

/-- Nested polar subspace `C_t = {e | ∀ c < t, ⟨g_c, e⟩ = 0}` (with `t = 0` giving all of `𝔽₂^m`). -/
def inPolarSubspace {k : ℕ} (t : ℕ) (e : Fin (2 ^ k) → Bool) : Bool :=
  decide (∀ c < t, polarParity c e = false)

lemma inPolarSubspace_iff {k : ℕ} {t : ℕ} {e : Fin (2 ^ k) → Bool} :
    inPolarSubspace t e = true ↔ ∀ c < t, polarParity c e = false := by
  simp [inPolarSubspace]

lemma inPolarSubspace_zero {k : ℕ} (e : Fin (2 ^ k) → Bool) :
    inPolarSubspace 0 e = true := by
  simp [inPolarSubspace]

lemma inPolarSubspace_succ {k : ℕ} (t : ℕ) (e : Fin (2 ^ k) → Bool) :
    inPolarSubspace (t + 1) e = (inPolarSubspace t e && !polarParity t e) := by
  apply Bool.eq_iff_iff.mpr
  simp only [inPolarSubspace_iff, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · intro h
    exact ⟨fun c hc => h c (Nat.lt_succ_of_lt hc), h t (Nat.lt_succ_self t)⟩
  · rintro ⟨h1, h2⟩ c hc
    by_cases hlt : c < t
    · exact h1 c hlt
    · have : c = t := by omega
      subst this; exact h2

lemma inPolarSubspace_zero_vec {k : ℕ} (t : ℕ) :
    inPolarSubspace t (fun _ : Fin (2 ^ k) => false) = true := by
  simp [inPolarSubspace, polarParity_zero_vec]

/-! ### Part 2: Suda–Watanabe eq. (11) Definitions and Exact Telescoping Identity -/

/-- Noise probability `Pr(E ∈ C_t)` under `E ~ Bern(p)^{2^k}`. -/
noncomputable def polarSubspaceProb (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) : ℝ :=
  ∑ e : Fin (2 ^ k) → Bool,
    if inPolarSubspace t e = true then (PassiveOTProtocol.iidBernoulli p hp0 hp1 (2 ^ k)).pmf e else 0

lemma polarSubspaceProb_pos (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (t : ℕ) :
    0 < polarSubspaceProb k p hp0 (le_of_lt hp1) t := by
  unfold polarSubspaceProb
  have h0_mem : inPolarSubspace t (fun _ : Fin (2 ^ k) => false) = true := inPolarSubspace_zero_vec t
  have hle := Finset.single_le_sum
    (f := fun e : Fin (2 ^ k) → Bool =>
      if inPolarSubspace t e = true then (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf e else 0)
    (fun e _ => by split_ifs; exact (PassiveOTProtocol.iidBernoulli _ _ _ _).nonneg e; exact le_rfl)
    (Finset.mem_univ (fun _ : Fin (2 ^ k) => false))
  rw [if_pos h0_mem] at hle
  have hpos : 0 < (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf (fun _ => false) := by
    unfold PassiveOTProtocol.iidBernoulli ProbDist.bernoulli
    dsimp only
    exact Finset.prod_pos fun _ _ => by simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  linarith

/-- Conditional noise distribution `P(E | E ∈ C_t)`. -/
noncomputable def polarCondDist (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (t : ℕ) :
    ProbDist (Fin (2 ^ k) → Bool) where
  pmf := fun e =>
    if inPolarSubspace t e = true then
      (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf e /
        polarSubspaceProb k p hp0 (le_of_lt hp1) t
    else 0
  nonneg := fun e => by
    split_ifs
    · exact div_nonneg ((PassiveOTProtocol.iidBernoulli _ _ _ _).nonneg e)
        (le_of_lt (polarSubspaceProb_pos k hp0 hp1 t))
    · exact le_rfl
  sum_one := by
    have hdiv : ∀ e : Fin (2 ^ k) → Bool,
        (if inPolarSubspace t e = true then
          (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf e /
            polarSubspaceProb k p hp0 (le_of_lt hp1) t else 0) =
        (if inPolarSubspace t e = true then
          (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf e else 0) /
          polarSubspaceProb k p hp0 (le_of_lt hp1) t := by
      intro e; split_ifs <;> simp
    simp_rw [hdiv, ← Finset.sum_div]
    exact div_self (ne_of_gt (polarSubspaceProb_pos k hp0 hp1 t))

/-- Conditional hit probability `p_t = Pr(⟨g_{t-1}, E⟩ = 1 | E ∈ C_{t-1})` (indexed by `t : ℕ`,
    corresponding to step `t + 1` in 1-based notation, i.e., column `t` conditioned on `C_t`). -/
noncomputable def polarHitProb (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (t : ℕ) : ℝ :=
  ∑ e : Fin (2 ^ k) → Bool,
    if polarParity t e = true then (polarCondDist k p hp0 hp1 t).pmf e else 0

/-- Conditional noise entropy `H_{t, 0} = H(E | E ∈ C_t)`. -/
noncomputable def polarH0 (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (t : ℕ) : ℝ :=
  shannonEntropy (polarCondDist k p hp0 hp1 t)

/-- Conditional noise entropy on a hit `H_{t+1, 1} = H(E | E ∈ C_t, ⟨g_t, E⟩ = 1)`
    (defined as `0` if `polarHitProb k p t = 0`). -/
noncomputable def polarH1 (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (t : ℕ) : ℝ :=
  let pt := polarHitProb k p hp0 hp1 t
  if hpt : 0 < pt then
    shannonEntropy
      { pmf := fun e => if polarParity t e = true then (polarCondDist k p hp0 hp1 t).pmf e / pt else 0
        nonneg := fun e => by
          split_ifs
          · exact div_nonneg ((polarCondDist k p hp0 hp1 t).nonneg e) (le_of_lt hpt)
          · exact le_rfl
        sum_one := by
          have hdiv : ∀ e, (if polarParity t e = true then (polarCondDist k p hp0 hp1 t).pmf e / pt else 0) =
              (if polarParity t e = true then (polarCondDist k p hp0 hp1 t).pmf e else 0) / pt := by
            intro e; split_ifs <;> simp
          simp_rw [hdiv, ← Finset.sum_div]
          exact div_self (ne_of_gt hpt) }
  else 0

/-- Survival factor `S_t = ∏_{i < t} (1 - 2 p_{i+1})`. -/
noncomputable def polarSurvival (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (t : ℕ) : ℝ :=
  ∏ i ∈ Finset.range t, (1 - 2 * polarHitProb k p hp0 hp1 i)

/-- Stopping index `L_stop = max {L ≤ 2^k - 1 | ∀ i < L, p_{i+1} ≤ 1/2}`. -/
noncomputable def polarLStop (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) : ℕ :=
  (Finset.range (2 ^ k)).filter
    (fun L => ∀ i < L, polarHitProb k p hp0 hp1 i ≤ 1 / 2)
  |>.sup id

/-- Suda–Watanabe (2025) eq. (11) passive OT lower bound `R_{2^k}^{SW}(p)`. -/
noncomputable def R_SW (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) : ℝ :=
  let L := polarLStop k p hp0 hp1
  (1 / ((2 ^ k : ℕ) : ℝ)) *
    ∑ t ∈ Finset.range L,
      polarSurvival k p hp0 hp1 t * polarHitProb k p hp0 hp1 t *
        (polarH1 k p hp0 hp1 t - polarH0 k p hp0 hp1 (t + 1))

/-- Exact chain-rule identity at step `t`:
    `H_{t, 0} = h(p_{t+1}) + p_{t+1} H_{t+1, 1} + (1 - p_{t+1}) H_{t+1, 0}`. -/
lemma polar_chain_rule (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (t : ℕ) :
    polarH0 k p hp0 hp1 t =
      binaryEntropy (polarHitProb k p hp0 hp1 t) +
      polarHitProb k p hp0 hp1 t * polarH1 k p hp0 hp1 t +
      (1 - polarHitProb k p hp0 hp1 t) * polarH0 k p hp0 hp1 (t + 1) := by
  let Q := polarCondDist k p hp0 hp1 t
  set pt := polarHitProb k p hp0 hp1 t
  have hpt0 : 0 ≤ pt := Finset.sum_nonneg fun e _ => by split_ifs; exact Q.nonneg e; exact le_rfl
  have hpt1 : pt < 1 := by
    have h0_false : polarParity t (fun _ : Fin (2 ^ k) => false) = false := polarParity_zero_vec t
    have h0_pos : 0 < Q.pmf (fun _ => false) := by
      unfold Q polarCondDist; dsimp only
      rw [if_pos (inPolarSubspace_zero_vec t)]
      refine div_pos ?_ (polarSubspaceProb_pos k hp0 hp1 t)
      unfold PassiveOTProtocol.iidBernoulli ProbDist.bernoulli; dsimp only
      exact Finset.prod_pos fun _ _ => by simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    have hcomp : pt + (∑ e : Fin (2 ^ k) → Bool, if polarParity t e = false then Q.pmf e else 0) = 1 := by
      dsimp only [pt, polarHitProb]
      rw [← Finset.sum_add_distrib, ← Q.sum_one]
      refine Finset.sum_congr rfl fun e _ => by cases polarParity t e <;> simp [Q]
    have hge : Q.pmf (fun _ => false) ≤
        ∑ e : Fin (2 ^ k) → Bool, if polarParity t e = false then Q.pmf e else 0 := by
      have h := Finset.single_le_sum
        (f := fun e => if polarParity t e = false then Q.pmf e else 0)
        (fun e _ => by split_ifs; exact Q.nonneg e; exact le_rfl)
        (Finset.mem_univ (fun _ : Fin (2 ^ k) => false))
      rwa [if_pos h0_false] at h
    linarith
  have h1mpt_pos : 0 < 1 - pt := by linarith
  -- Relationship between polarSubspaceProb (t+1) and polarSubspaceProb t:
  have hprob_succ : polarSubspaceProb k p hp0 (le_of_lt hp1) (t + 1) =
      (1 - pt) * polarSubspaceProb k p hp0 (le_of_lt hp1) t := by
    have hPt_pos : 0 < polarSubspaceProb k p hp0 (le_of_lt hp1) t := polarSubspaceProb_pos k hp0 hp1 t
    have h1 : 1 - pt = ∑ e : Fin (2 ^ k) → Bool, if polarParity t e = false then Q.pmf e else 0 := by
      have hcomp : pt + (∑ e : Fin (2 ^ k) → Bool, if polarParity t e = false then Q.pmf e else 0) = 1 := by
        dsimp only [pt, polarHitProb]
        rw [← Finset.sum_add_distrib, ← Q.sum_one]
        refine Finset.sum_congr rfl fun e _ => by cases polarParity t e <;> simp [Q]
      linarith
    rw [h1, Finset.sum_mul]
    unfold polarSubspaceProb
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [inPolarSubspace_succ]
    unfold Q polarCondDist; dsimp only
    by_cases hsub : inPolarSubspace t e = true
    · by_cases hpar : polarParity t e = false
      · simp only [hsub, hpar, Bool.not_false, Bool.and_true, ↓reduceIte]
        change (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf e =
          (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf e /
            polarSubspaceProb k p hp0 (le_of_lt hp1) t * polarSubspaceProb k p hp0 (le_of_lt hp1) t
        exact (div_mul_cancel₀ _ (ne_of_gt hPt_pos)).symm
      · have hpar' : polarParity t e = true := by cases h : polarParity t e <;> simp_all
        simp [hsub, hpar']
    · simp [hsub]
  -- Conditional distribution of E given polarParity t E = false is polarCondDist (t+1)
  have hQ0_eq : ∀ e : Fin (2 ^ k) → Bool,
      (polarCondDist k p hp0 hp1 (t + 1)).pmf e =
        if polarParity t e = false then Q.pmf e / (1 - pt) else 0 := by
    intro e
    unfold Q polarCondDist; dsimp only
    rw [inPolarSubspace_succ, hprob_succ]
    by_cases hsub : inPolarSubspace t e = true
    · by_cases hpar : polarParity t e = false
      · simp only [hsub, hpar, Bool.not_false, Bool.and_true, ↓reduceIte]
        rw [div_div, mul_comm]
      · have hpar' : polarParity t e = true := by cases h : polarParity t e <;> simp_all
        simp [hsub, hpar']
    · simp [hsub]
  -- Split H(Q) into polarParity t e = true and polarParity t e = false
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hsplit : shannonEntropy Q =
      (∑ e : Fin (2 ^ k) → Bool, if polarParity t e = true then negPLogP (Q.pmf e) else 0) +
      (∑ e : Fin (2 ^ k) → Bool, if polarParity t e = false then negPLogP (Q.pmf e) else 0) := by
    unfold shannonEntropy
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => by cases polarParity t e <;> simp
  -- Evaluate the false part: negPLogP (1 - pt) + (1 - pt) * H0 (t+1)
  have hfalse_part :
      (∑ e : Fin (2 ^ k) → Bool, if polarParity t e = false then negPLogP (Q.pmf e) else 0) =
        negPLogP (1 - pt) + (1 - pt) * polarH0 k p hp0 hp1 (t + 1) := by
    unfold polarH0 shannonEntropy
    simp_rw [hQ0_eq, Finset.mul_sum]
    have hterm : ∀ e : Fin (2 ^ k) → Bool,
        (1 - pt) * negPLogP (if polarParity t e = false then Q.pmf e / (1 - pt) else 0) =
          (if polarParity t e = false then negPLogP (Q.pmf e) else 0) +
            (if polarParity t e = false then Q.pmf e * log2 (1 - pt) else 0) := by
      intro e
      by_cases hpar : polarParity t e = false
      · simp only [hpar, ↓reduceIte]
        by_cases he0 : Q.pmf e ≤ 0
        · have he : Q.pmf e = 0 := le_antisymm he0 (Q.nonneg e)
          simp [he, negPLogP]
        · have hepos : 0 < Q.pmf e := lt_of_not_ge he0
          unfold negPLogP log2
          rw [if_neg (not_le.mpr (div_pos hepos h1mpt_pos)), if_neg (not_le.mpr hepos),
              Real.log_div (ne_of_gt hepos) (ne_of_gt h1mpt_pos)]
          field_simp [ne_of_gt h1mpt_pos, hlog2]; ring
      · simp [hpar, negPLogP]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsum_false : ∑ e : Fin (2 ^ k) → Bool, (if polarParity t e = false then Q.pmf e * log2 (1 - pt) else 0) =
        (1 - pt) * log2 (1 - pt) := by
      have h1 : ∀ e, (if polarParity t e = false then Q.pmf e * log2 (1 - pt) else 0) =
          (if polarParity t e = false then Q.pmf e else 0) * log2 (1 - pt) := fun e => by split_ifs <;> simp
      simp_rw [h1, ← Finset.sum_mul]
      congr 1
      have hcomp : pt + (∑ e : Fin (2 ^ k) → Bool, if polarParity t e = false then Q.pmf e else 0) = 1 := by
        dsimp only [pt, polarHitProb]
        rw [← Finset.sum_add_distrib, ← Q.sum_one]
        refine Finset.sum_congr rfl fun e _ => by cases polarParity t e <;> simp [Q]
      linarith
    rw [hsum_false]
    unfold negPLogP
    rw [if_neg (not_le.mpr h1mpt_pos)]
    ring
  -- Evaluate the true part: negPLogP pt + pt * H1 t
  have htrue_part :
      (∑ e : Fin (2 ^ k) → Bool, if polarParity t e = true then negPLogP (Q.pmf e) else 0) =
        negPLogP pt + pt * polarH1 k p hp0 hp1 t := by
    by_cases hpt_pos : 0 < pt
    · unfold polarH1
      rw [dif_pos hpt_pos]
      unfold shannonEntropy
      dsimp only
      rw [Finset.mul_sum]
      have hterm : ∀ e : Fin (2 ^ k) → Bool,
          pt * negPLogP (if polarParity t e = true then Q.pmf e / pt else 0) =
            (if polarParity t e = true then negPLogP (Q.pmf e) else 0) +
              (if polarParity t e = true then Q.pmf e * log2 pt else 0) := by
        intro e
        by_cases hpar : polarParity t e = true
        · simp only [hpar, ↓reduceIte]
          by_cases he0 : Q.pmf e ≤ 0
          · have he : Q.pmf e = 0 := le_antisymm he0 (Q.nonneg e)
            simp [he, negPLogP]
          · have hepos : 0 < Q.pmf e := lt_of_not_ge he0
            unfold negPLogP log2
            rw [if_neg (not_le.mpr (div_pos hepos hpt_pos)), if_neg (not_le.mpr hepos),
                Real.log_div (ne_of_gt hepos) (ne_of_gt hpt_pos)]
            field_simp [ne_of_gt hpt_pos, hlog2]; ring
        · simp [hpar, negPLogP]
      rw [Finset.sum_congr rfl fun e _ => hterm e, Finset.sum_add_distrib]
      have hsum_true : ∑ e : Fin (2 ^ k) → Bool, (if polarParity t e = true then Q.pmf e * log2 pt else 0) =
          pt * log2 pt := by
        have h1 : ∀ e, (if polarParity t e = true then Q.pmf e * log2 pt else 0) =
            (if polarParity t e = true then Q.pmf e else 0) * log2 pt := fun e => by split_ifs <;> simp
        rw [Finset.sum_congr rfl fun e _ => h1 e, ← Finset.sum_mul]; rfl
      rw [hsum_true]
      unfold negPLogP
      rw [if_neg (not_le.mpr hpt_pos)]
      ring
    · have hpt_zero : pt = 0 := le_antisymm (not_lt.mp hpt_pos) hpt0
      rw [hpt_zero]
      simp only [negPLogP, le_refl, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases hpar : polarParity t e = true
      · rw [if_pos hpar]
        have hle : Q.pmf e ≤ pt := by
          have h := Finset.single_le_sum
            (f := fun e' => if polarParity t e' = true then Q.pmf e' else 0)
            (fun e' _ => by split_ifs; exact Q.nonneg e'; exact le_rfl) (Finset.mem_univ e)
          rwa [if_pos hpar] at h
        have he0 : Q.pmf e = 0 := le_antisymm (by linarith) (Q.nonneg e)
        simp [he0, negPLogP]
      · rw [if_neg hpar]
  unfold polarH0 binaryEntropy
  dsimp only [Q, polarH0] at hsplit hfalse_part htrue_part
  linarith

/-- `H_{0, 0} = 2^k * h(p)`. -/
lemma polarH0_zero (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    polarH0 k p hp0 hp1 0 = ((2 ^ k : ℕ) : ℝ) * binaryEntropy p := by
  have hprob0 : polarSubspaceProb k p hp0 (le_of_lt hp1) 0 = 1 := by
    unfold polarSubspaceProb
    simp only [inPolarSubspace_zero, ↓reduceIte]
    exact (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).sum_one
  have hdist0 : polarCondDist k p hp0 hp1 0 = PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k) := by
    refine probDist_ext fun e => ?_
    unfold polarCondDist
    simp [inPolarSubspace_zero, hprob0]
  unfold polarH0
  rw [hdist0]
  -- Shannon entropy of iidBernoulli p n is n * h(p)
  have hiid : ∀ n : ℕ,
      shannonEntropy (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) n) =
        (n : ℝ) * binaryEntropy p := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      exact shannonEntropy_eq_zero_of_card_le_one _ (by simp)
    | succ m ihm =>
      -- Factor Fin (m+1) → Bool ≃ Bool × (Fin m → Bool)
      let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
        { toFun := fun v => (v 0, fun i => v i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun v => by funext i; refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun ⟨b, w⟩ => by simp }
      have hmap : (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (m + 1)).map e =
          (ProbDist.bernoulli p hp0 (le_of_lt hp1)).prod
            (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) m) := by
        refine probDist_ext fun ⟨b, w⟩ => ?_
        unfold ProbDist.map; dsimp only
        rw [Finset.sum_eq_single (e.symm (b, w))]
        · simp only [Equiv.apply_symm_apply, ↓reduceIte]
          unfold PassiveOTProtocol.iidBernoulli ProbDist.prod
          dsimp only [e]
          rw [Fin.prod_univ_succ]
          simp
        · intro v _ hv
          have : e v ≠ (b, w) := fun h => hv (by rw [← h, Equiv.symm_apply_apply])
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← shannonEntropy_map_equiv e, hmap, shannonEntropy_prod, ihm]
      have hB : shannonEntropy (ProbDist.bernoulli p hp0 (le_of_lt hp1)) = binaryEntropy p := by
        unfold shannonEntropy binaryEntropy ProbDist.bernoulli; simp
      rw [hB]; push_cast; ring
  exact hiid (2 ^ k)

/-- **Exact Telescoping Deficit Identity (eq. (24))**:
    `m h(p) - m R_m^{SW}(p) = ∑_{t < L_stop} S_t (h(p_{t+1}) + 2 p_{t+1} H_{t+1, 0}) + S_{L_stop} H_{L_stop, 0}`. -/
theorem polar_deficit_identity (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    let m : ℝ := ((2 ^ k : ℕ) : ℝ)
    let L := polarLStop k p hp0 hp1
    m * binaryEntropy p - m * R_SW k p hp0 hp1 =
      (∑ t ∈ Finset.range L,
        polarSurvival k p hp0 hp1 t *
          (binaryEntropy (polarHitProb k p hp0 hp1 t) +
            2 * polarHitProb k p hp0 hp1 t * polarH0 k p hp0 hp1 (t + 1))) +
      polarSurvival k p hp0 hp1 L * polarH0 k p hp0 hp1 L := by
  dsimp only
  have hm_ne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
  unfold R_SW
  rw [← mul_assoc, mul_one_div_cancel hm_ne, one_mul, ← polarH0_zero k hp0 hp1]
  -- Prove by induction on any L : ℕ
  have htele : ∀ L : ℕ,
      polarH0 k p hp0 hp1 0 -
        ∑ t ∈ Finset.range L,
          polarSurvival k p hp0 hp1 t * polarHitProb k p hp0 hp1 t *
            (polarH1 k p hp0 hp1 t - polarH0 k p hp0 hp1 (t + 1)) =
      (∑ t ∈ Finset.range L,
        polarSurvival k p hp0 hp1 t *
          (binaryEntropy (polarHitProb k p hp0 hp1 t) +
            2 * polarHitProb k p hp0 hp1 t * polarH0 k p hp0 hp1 (t + 1))) +
      polarSurvival k p hp0 hp1 L * polarH0 k p hp0 hp1 L := by
    intro L
    induction L with
    | zero => simp [polarSurvival]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hS_succ : polarSurvival k p hp0 hp1 (n + 1) =
          polarSurvival k p hp0 hp1 n * (1 - 2 * polarHitProb k p hp0 hp1 n) := by
        unfold polarSurvival; rw [Finset.prod_range_succ]
      have hcr := polar_chain_rule k hp0 hp1 n
      rw [hS_succ]
      have hstep : polarSurvival k p hp0 hp1 n * polarH0 k p hp0 hp1 n -
          polarSurvival k p hp0 hp1 n * polarHitProb k p hp0 hp1 n *
            (polarH1 k p hp0 hp1 n - polarH0 k p hp0 hp1 (n + 1)) =
          polarSurvival k p hp0 hp1 n *
            (binaryEntropy (polarHitProb k p hp0 hp1 n) +
              2 * polarHitProb k p hp0 hp1 n * polarH0 k p hp0 hp1 (n + 1)) +
          polarSurvival k p hp0 hp1 n * (1 - 2 * polarHitProb k p hp0 hp1 n) *
            polarH0 k p hp0 hp1 (n + 1) := by
        rw [hcr]; ring
      linarith
  exact htele (polarLStop k p hp0 hp1)

/-! ### Part 3: Uniform Lower Bound on the Deficit (All `k ≥ 1`) -/

/-- Exact formula `p_1 = Pr(wt(E) odd) = (1 - (1 - 2p)^m) / 2`. -/
lemma polarHitProb_zero (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    polarHitProb k p hp0 hp1 0 = (1 - (1 - 2 * p) ^ (2 ^ k)) / 2 := by
  have hprob0 : polarSubspaceProb k p hp0 (le_of_lt hp1) 0 = 1 := by
    unfold polarSubspaceProb; simp [inPolarSubspace_zero]
    exact (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).sum_one
  have hdist0 : polarCondDist k p hp0 hp1 0 = PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k) := by
    refine probDist_ext fun e => by unfold polarCondDist; simp [inPolarSubspace_zero, hprob0]
  unfold polarHitProb
  rw [hdist0]
  -- General identity for any n: ∑_{e : Fin n → Bool} iid(e) * (-1)^{wt(e)} = (1 - 2p)^n
  have hparity : ∀ n : ℕ,
      (∑ e : Fin n → Bool,
        if decide (Odd (PassiveOTProtocol.hammingWt e)) = true then
          (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) n).pmf e else 0) =
      (1 - (1 - 2 * p) ^ n) / 2 := by
    intro n
    have hsign : (∑ e : Fin n → Bool,
        (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) n).pmf e *
          (if decide (Odd (PassiveOTProtocol.hammingWt e)) = true then (-1 : ℝ) else 1)) =
        (1 - 2 * p) ^ n := by
      have hterm : ∀ e : Fin n → Bool,
          (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) n).pmf e *
            (if decide (Odd (PassiveOTProtocol.hammingWt e)) = true then (-1 : ℝ) else 1) =
          ∏ i : Fin n, (ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf (e i) *
            (if e i = true then (-1 : ℝ) else 1) := by
        intro e
        unfold PassiveOTProtocol.iidBernoulli
        dsimp only
        rw [Finset.prod_mul_distrib]
        congr 1
        have hprod_neg : (∏ i : Fin n, if e i = true then (-1 : ℝ) else 1) =
            (-1 : ℝ) ^ (PassiveOTProtocol.hammingWt e) := by
          unfold PassiveOTProtocol.hammingWt
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        rw [hprod_neg]
        by_cases hodd : Odd (PassiveOTProtocol.hammingWt e)
        · simp [hodd, Odd.neg_one_pow hodd]
        · have hev : Even (PassiveOTProtocol.hammingWt e) := Nat.not_odd_iff_even.mp hodd
          simp [hodd, Even.neg_one_pow hev]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) =>
        (ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf b * (if b = true then (-1 : ℝ) else 1))]
      have h1 : ∀ _i : Fin n, (∑ b : Bool, (ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf b *
          (if b = true then (-1 : ℝ) else 1)) = 1 - 2 * p := fun _ => by
        simp [ProbDist.bernoulli]; ring
      rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsum1 : (∑ e : Fin n → Bool,
        (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) n).pmf e) = 1 :=
      (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) n).sum_one
    have hdiff : (∑ e : Fin n → Bool,
        (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) n).pmf e) -
      (∑ e : Fin n → Bool,
        (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) n).pmf e *
          (if decide (Odd (PassiveOTProtocol.hammingWt e)) = true then (-1 : ℝ) else 1)) =
      2 * ∑ e : Fin n → Bool,
        if decide (Odd (PassiveOTProtocol.hammingWt e)) = true then
          (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) n).pmf e else 0 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    linarith
  have hcongr : (∑ e : Fin (2 ^ k) → Bool,
      if polarParity 0 e = true then (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf e else 0) =
    ∑ e : Fin (2 ^ k) → Bool,
      if decide (Odd (PassiveOTProtocol.hammingWt e)) = true then
        (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf e else 0 :=
    Finset.sum_congr rfl fun e _ => by rw [polarParity_zero_eq_odd]
  rw [hcongr]
  exact hparity (2 ^ k)

/-- Elementary inequality: for `p ∈ [0, 1/2]` and `m : ℕ`,
    `m * p / (1 + 2 * m * p) ≤ (1 - (1 - 2 * p)^m) / 2 ≤ m * p`. -/
lemma odd_weight_prob_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (m : ℕ) :
    (m : ℝ) * p / (1 + 2 * (m : ℝ) * p) ≤ (1 - (1 - 2 * p) ^ m) / 2 ∧
    (1 - (1 - 2 * p) ^ m) / 2 ≤ (m : ℝ) * p := by
  constructor
  · have h1 : (1 - 2 * p) ^ m ≤ Real.exp (-2 * (m : ℝ) * p) := by
      have hbase : 1 - 2 * p ≤ Real.exp (-2 * p) := by linarith [Real.add_one_le_exp (-2 * p)]
      have hpow := pow_le_pow_left₀ (by linarith) hbase m
      rw [← Real.exp_nat_mul] at hpow
      convert hpow using 2; ring
    have h2 : Real.exp (-2 * (m : ℝ) * p) ≤ (1 + 2 * (m : ℝ) * p)⁻¹ := by
      have hpos : 0 < 1 + 2 * (m : ℝ) * p := by positivity
      have he : Real.exp (-2 * (m : ℝ) * p) = (Real.exp (2 * (m : ℝ) * p))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [he]
      exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (2 * (m : ℝ) * p)])
    have h3 : 1 - (1 + 2 * (m : ℝ) * p)⁻¹ = 2 * (m : ℝ) * p / (1 + 2 * (m : ℝ) * p) := by
      have hpos : (1 + 2 * (m : ℝ) * p) ≠ 0 := ne_of_gt (by positivity)
      field_simp [hpos]; ring
    have h4 : (1 - (1 + 2 * (m : ℝ) * p)⁻¹) / 2 ≤ (1 - (1 - 2 * p) ^ m) / 2 := by linarith
    have h5 : 2 * (m : ℝ) * p / (1 + 2 * (m : ℝ) * p) / 2 = (m : ℝ) * p / (1 + 2 * (m : ℝ) * p) := by ring
    linarith
  · -- Bernoulli's inequality: 1 - 2 m p ≤ (1 - 2 p)^m
    have hbern : 1 - 2 * (m : ℝ) * p ≤ (1 - 2 * p) ^ m := by
      induction m with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        push_cast
        have h1 : 0 ≤ 1 - 2 * p := by linarith
        nlinarith [sq_nonneg p]
    linarith

/-- Exact log-likelihood identity for `H_{t, 0}` on any subspace `C_t` (for `t ≥ 0`):
    `H_{t, 0} = E[wt(E) | E ∈ C_t] log₂((1-p)/p) + m log₂(1/(1-p)) + log₂ Pr(E ∈ C_t)`. -/
lemma polarH0_eq_expected_wt (k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (t : ℕ) :
    polarH0 k p (le_of_lt hp0) hp1 t =
      (∑ e : Fin (2 ^ k) → Bool, (polarCondDist k p (le_of_lt hp0) hp1 t).pmf e *
        (PassiveOTProtocol.hammingWt e : ℝ)) * log2 ((1 - p) / p) +
      ((2 ^ k : ℕ) : ℝ) * log2 (1 / (1 - p)) +
      log2 (polarSubspaceProb k p (le_of_lt hp0) (le_of_lt hp1) t) := by
  have hPt_pos : 0 < polarSubspaceProb k p (le_of_lt hp0) (le_of_lt hp1) t :=
    polarSubspaceProb_pos k (le_of_lt hp0) hp1 t
  have h1mp : 0 < 1 - p := by linarith
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  -- For any e, iidBernoulli(e) = p^{wt(e)} * (1 - p)^{m - wt(e)}
  have hiid_wt : ∀ e : Fin (2 ^ k) → Bool,
      (PassiveOTProtocol.iidBernoulli p (le_of_lt hp0) (le_of_lt hp1) (2 ^ k)).pmf e =
        p ^ (PassiveOTProtocol.hammingWt e) * (1 - p) ^ (2 ^ k - PassiveOTProtocol.hammingWt e) := by
    intro e
    unfold PassiveOTProtocol.iidBernoulli ProbDist.bernoulli PassiveOTProtocol.hammingWt
    dsimp only
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (2 ^ k) => e i = true)]
    congr 1
    · rw [Finset.prod_congr rfl (fun i hi => by rw [if_pos (Finset.mem_filter.mp hi).2]),
          Finset.prod_const]
    · rw [Finset.prod_congr rfl (fun i hi => by rw [if_neg (Finset.mem_filter.mp hi).2]),
          Finset.prod_const]
      congr 1
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ k))))
        (p := fun i : Fin (2 ^ k) => e i = true)
      simp only [Finset.card_univ, Fintype.card_fin] at hadd
      omega
  -- Compute negPLogP for each e ∈ C_t
  have hterm : ∀ e : Fin (2 ^ k) → Bool,
      negPLogP ((polarCondDist k p (le_of_lt hp0) hp1 t).pmf e) =
        (polarCondDist k p (le_of_lt hp0) hp1 t).pmf e *
          ((PassiveOTProtocol.hammingWt e : ℝ) * log2 ((1 - p) / p) +
            ((2 ^ k : ℕ) : ℝ) * log2 (1 / (1 - p)) +
            log2 (polarSubspaceProb k p (le_of_lt hp0) (le_of_lt hp1) t)) := by
    intro e
    by_cases hsub : inPolarSubspace t e = true
    · have he_pos : 0 < (polarCondDist k p (le_of_lt hp0) hp1 t).pmf e := by
        unfold polarCondDist; dsimp only
        rw [if_pos hsub, hiid_wt e]
        positivity
      unfold negPLogP
      rw [if_neg (not_le.mpr he_pos)]
      have hlog_eq : -log2 ((polarCondDist k p (le_of_lt hp0) hp1 t).pmf e) =
          (PassiveOTProtocol.hammingWt e : ℝ) * log2 ((1 - p) / p) +
          ((2 ^ k : ℕ) : ℝ) * log2 (1 / (1 - p)) +
          log2 (polarSubspaceProb k p (le_of_lt hp0) (le_of_lt hp1) t) := by
        unfold polarCondDist; dsimp only
        rw [if_pos hsub, hiid_wt e]
        unfold log2
        rw [Real.log_div (by positivity) (ne_of_gt hPt_pos),
            Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow,
            Real.log_div (ne_of_gt h1mp) (ne_of_gt hp0),
            one_div, Real.log_inv]
        have hle : PassiveOTProtocol.hammingWt e ≤ 2 ^ k := by
          unfold PassiveOTProtocol.hammingWt
          simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin (2 ^ k))) (fun i => e i = true)
        rw [Nat.cast_sub hle]
        field_simp [hlog2]; ring
      linarith [congrArg ((polarCondDist k p (le_of_lt hp0) hp1 t).pmf e * ·) hlog_eq]
    · have he0 : (polarCondDist k p (le_of_lt hp0) hp1 t).pmf e = 0 := by
        unfold polarCondDist; dsimp only; rw [if_neg hsub]
      rw [he0]; simp [negPLogP]
  unfold polarH0 shannonEntropy
  simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    (polarCondDist k p (le_of_lt hp0) hp1 t).sum_one, one_mul]
  congr 1; congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => by ring

/-- Exact expected Hamming weight conditioned on even weight (`E ∈ C_1`):
    `E[wt(E) | wt(E) even] = m p (1 - (1 - 2p)^{m-1}) / (2 (1 - p_1))`. -/
lemma expected_wt_given_even (k : ℕ) (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (∑ e : Fin (2 ^ k) → Bool,
        (polarCondDist k p hp0 hp1 1).pmf e * (PassiveOTProtocol.hammingWt e : ℝ)) =
      ((2 ^ k : ℕ) : ℝ) * p * (1 - (1 - 2 * p) ^ (2 ^ k - 1)) /
        (2 * (1 - polarHitProb k p hp0 hp1 0)) := by
  have hm_pos : 0 < 2 ^ k := by positivity
  have hp1_val : polarSubspaceProb k p hp0 (le_of_lt hp1) 1 = 1 - polarHitProb k p hp0 hp1 0 := by
    have hprob0 : polarSubspaceProb k p hp0 (le_of_lt hp1) 0 = 1 := by
      unfold polarSubspaceProb; simp [inPolarSubspace_zero]
      exact (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).sum_one
    have hcomp : polarSubspaceProb k p hp0 (le_of_lt hp1) 1 + polarHitProb k p hp0 hp1 0 = 1 := by
      unfold polarSubspaceProb polarHitProb polarCondDist; dsimp only
      simp only [inPolarSubspace_zero, hprob0, div_one, ↓reduceIte, inPolarSubspace_succ, Bool.true_and]
      rw [← Finset.sum_add_distrib]
      calc (∑ x : Fin (2 ^ k) → Bool,
            ((if (!polarParity 0 x) = true then (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf x else 0) +
              if polarParity 0 x = true then (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf x else 0))
          = ∑ x : Fin (2 ^ k) → Bool, (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf x :=
            Finset.sum_congr rfl fun e _ => by cases polarParity 0 e <;> simp
        _ = 1 := (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).sum_one
    linarith
  have h1mp1_pos : 0 < 1 - polarHitProb k p hp0 hp1 0 := by
    rw [← hp1_val]; exact polarSubspaceProb_pos k hp0 hp1 1
  -- Compute ∑_{e : wt(e) even} iid(e) * wt(e) = ∑_i Pr(e_i = true, wt(e_{\i}) odd)
  have hnum : (∑ e : Fin (2 ^ k) → Bool,
      if inPolarSubspace 1 e = true then
        (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf e *
          (PassiveOTProtocol.hammingWt e : ℝ)
      else 0) =
    ((2 ^ k : ℕ) : ℝ) * p * ((1 - (1 - 2 * p) ^ (2 ^ k - 1)) / 2) := by
    have hwt : ∀ e : Fin (2 ^ k) → Bool, (PassiveOTProtocol.hammingWt e : ℝ) =
        ∑ i : Fin (2 ^ k), if e i = true then (1 : ℝ) else 0 := by
      intro e; unfold PassiveOTProtocol.hammingWt; simp [Finset.sum_ite]
    have h1 : ∀ e : Fin (2 ^ k) → Bool,
        (if inPolarSubspace 1 e = true then
          (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf e *
            (PassiveOTProtocol.hammingWt e : ℝ) else 0) =
        ∑ i : Fin (2 ^ k),
          if inPolarSubspace 1 e = true ∧ e i = true then
            (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf e else 0 := by
      intro e
      by_cases hsub : inPolarSubspace 1 e = true
      · rw [if_pos hsub, hwt e, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all
      · rw [if_neg hsub]
        symm; exact Finset.sum_eq_zero fun i _ => by simp [hsub]
    simp_rw [h1]
    rw [Finset.sum_comm]
    -- For each coordinate i, the sum equals p * (1 - (1 - 2p)^(2^k - 1)) / 2
    have hcoord : ∀ i : Fin (2 ^ k),
        (∑ e : Fin (2 ^ k) → Bool,
          if inPolarSubspace 1 e = true ∧ e i = true then
            (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf e else 0) =
        p * ((1 - (1 - 2 * p) ^ (2 ^ k - 1)) / 2) := by
      intro i
      -- Bijection between {e | e i = true} and Fin (2^k - 1) → Bool
      let m1 := 2 ^ k - 1
      have hm_eq : m1 + 1 = 2 ^ k := Nat.sub_add_cancel hm_pos
      -- Even simpler: compute ∑_{e : e i = true} iid(e) * (1 + (-1)^{wt(e)}) / 2 directly!
      have hterm_even : ∀ e : Fin (2 ^ k) → Bool,
          (if inPolarSubspace 1 e = true ∧ e i = true then
            (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf e else 0) =
          (1 / 2 : ℝ) * (if e i = true then
            (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf e else 0) +
          (1 / 2 : ℝ) * (if e i = true then
            (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf e *
              (-1 : ℝ) ^ (PassiveOTProtocol.hammingWt e) else 0) := by
        intro e
        have hsub_iff : inPolarSubspace 1 e = true ↔ ¬ Odd (PassiveOTProtocol.hammingWt e) := by
          rw [inPolarSubspace_succ, inPolarSubspace_zero, Bool.true_and, polarParity_zero_eq_odd]
          simp
        by_cases hei : e i = true
        · by_cases hodd : Odd (PassiveOTProtocol.hammingWt e)
          · have hsub : ¬ (inPolarSubspace 1 e = true) := fun h => hsub_iff.mp h hodd
            rw [if_neg (fun h => hsub h.1), if_pos hei, if_pos hei, Odd.neg_one_pow hodd]; ring
          · have hsub : inPolarSubspace 1 e = true := hsub_iff.mpr hodd
            have hev : Even (PassiveOTProtocol.hammingWt e) := Nat.not_odd_iff_even.mp hodd
            simp only [hei, hsub, and_self, ↓reduceIte, Even.neg_one_pow hev]; ring
        · simp [hei]
      simp_rw [hterm_even, Finset.sum_add_distrib, ← Finset.mul_sum]
      -- First sum = p
      have hs1 : (∑ e : Fin (2 ^ k) → Bool,
          if e i = true then (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf e else 0) = p := by
        have hprod : ∀ e : Fin (2 ^ k) → Bool,
            (if e i = true then (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf e else 0) =
            ∏ j : Fin (2 ^ k), if j = i then
              (if e j = true then (ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf true else 0)
            else (ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf (e j) := by
          intro e
          unfold PassiveOTProtocol.iidBernoulli; dsimp only
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have hrest : (∏ j ∈ Finset.univ.erase i, if j = i then
              (if e j = true then (ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf true else 0)
            else (ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf (e j)) =
              ∏ j ∈ Finset.univ.erase i, (ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf (e j) :=
            Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]
          rw [hrest]; by_cases hei : e i = true <;> simp [hei]
        simp_rw [hprod]
        have hps := (Fintype.prod_sum (fun j b => if j = i then
          (if b = true then (ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf true else 0)
          else (ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf b)).symm
        rw [hps, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have ha : (∑ b : Bool, if i = i then (if b = true then (ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf true else 0) else (ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf b) = p := by
          simp [Fintype.sum_bool, ProbDist.bernoulli]
        have hb : (∏ j ∈ Finset.univ.erase i, ∑ b : Bool, if j = i then (if b = true then (ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf true else 0) else (ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf b) = 1 :=
          Finset.prod_eq_one fun j hj => by simp only [if_neg (Finset.ne_of_mem_erase hj)]; exact (ProbDist.bernoulli _ _ _).sum_one
        rw [ha, hb, mul_one]
      -- Second sum = -p * (1 - 2p)^(2^k - 1)
      have hs2 : (∑ e : Fin (2 ^ k) → Bool,
          if e i = true then
            (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf e *
              (-1 : ℝ) ^ (PassiveOTProtocol.hammingWt e) else 0) =
          -p * (1 - 2 * p) ^ (2 ^ k - 1) := by
        have hprod : ∀ e : Fin (2 ^ k) → Bool,
            (if e i = true then
              (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf e *
                (-1 : ℝ) ^ (PassiveOTProtocol.hammingWt e) else 0) =
            ∏ j : Fin (2 ^ k), if j = i then
              (if e j = true then -(ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf true else 0)
            else (ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf (e j) * (if e j = true then (-1 : ℝ) else 1) := by
          intro e
          have hneg : (-1 : ℝ) ^ (PassiveOTProtocol.hammingWt e) =
              ∏ j : Fin (2 ^ k), if e j = true then (-1 : ℝ) else 1 := by
            unfold PassiveOTProtocol.hammingWt
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          unfold PassiveOTProtocol.iidBernoulli; dsimp only
          rw [hneg, ← Finset.prod_mul_distrib]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have hrest : (∏ j ∈ Finset.univ.erase i, if j = i then
              (if e j = true then -(ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf true else 0)
            else (ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf (e j) * (if e j = true then (-1 : ℝ) else 1)) =
              ∏ j ∈ Finset.univ.erase i,
                (ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf (e j) * (if e j = true then (-1 : ℝ) else 1) :=
            Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]
          rw [hrest]
          by_cases hei : e i = true
          · simp only [hei, ↓reduceIte]; ring
          · simp [hei]
        simp_rw [hprod]
        have hps := (Fintype.prod_sum (fun j b => if j = i then
          (if b = true then -(ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf true else 0)
          else (ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf b * (if b = true then (-1 : ℝ) else 1))).symm
        rw [hps, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have ha : (∑ b : Bool, if i = i then (if b = true then -(ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf true else 0)
            else (ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf b * (if b = true then (-1 : ℝ) else 1)) = -p := by
          simp [Fintype.sum_bool, ProbDist.bernoulli]
        have hb : (∏ j ∈ Finset.univ.erase i,
            ∑ b : Bool, if j = i then (if b = true then -(ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf true else 0)
            else (ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf b * (if b = true then (-1 : ℝ) else 1)) =
            (1 - 2 * p) ^ (2 ^ k - 1) := by
          have h1 : ∀ j ∈ Finset.univ.erase i,
              (∑ b : Bool, if j = i then (if b = true then -(ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf true else 0)
              else (ProbDist.bernoulli p hp0 (le_of_lt hp1)).pmf b * (if b = true then (-1 : ℝ) else 1)) =
              1 - 2 * p := fun j hj => by
            simp [if_neg (Finset.ne_of_mem_erase hj), Fintype.sum_bool, ProbDist.bernoulli]; ring
          rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
        rw [ha, hb]
      rw [hs1, hs2]; ring
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- Divide hnum by polarSubspaceProb 1 = 1 - p_1
  have hdiv : (∑ e : Fin (2 ^ k) → Bool,
      (polarCondDist k p hp0 hp1 1).pmf e * (PassiveOTProtocol.hammingWt e : ℝ)) =
      (∑ e : Fin (2 ^ k) → Bool,
        if inPolarSubspace 1 e = true then
          (PassiveOTProtocol.iidBernoulli p hp0 (le_of_lt hp1) (2 ^ k)).pmf e *
            (PassiveOTProtocol.hammingWt e : ℝ) else 0) /
        (1 - polarHitProb k p hp0 hp1 0) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold polarCondDist; dsimp only
    rw [hp1_val]
    split_ifs <;> ring
  rw [hdiv, hnum]
  field_simp [ne_of_gt h1mp1_pos]

set_option maxHeartbeats 800000 in
/-- **Theorem 2 (Lower Bound on Deficit, uniform over all `k ≥ 1`)**:
    There exists a universal constant `C > 0` such that for all `p ∈ (0, 1/4]` and all `k ≥ 1`,
    `h(p) - R_{2^k}^{SW}(p) ≥ ½ p log₂(log₂(1/p)) - C p`. -/
theorem polar_deficit_lower_bound :
    ∃ C : ℝ, ∀ {p : ℝ} (hp0 : 0 < p) (hp4 : p ≤ 1 / 4), ∀ k : ℕ, 1 ≤ k →
      binaryEntropy p - R_SW k p (le_of_lt hp0) (by linarith) ≥
        (1 / 2 : ℝ) * p * log2 (log2 (1 / p)) - C * p := by
  refine ⟨10, ?_⟩
  intro p hp0 hp4 k hk
  have hp0' : 0 ≤ p := le_of_lt hp0
  have hp1 : p < 1 := by linarith
  have hp1' : p ≤ 1 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (0.6932 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  set m : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hm_ge2 : (2 : ℝ) ≤ m := by
    dsimp only [m]
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact_mod_cast this
  have hm_pos : 0 < m := by linarith
  set x : ℝ := m * p
  have hx_pos : 0 < x := mul_pos hm_pos hp0
  set Lp : ℝ := log2 (1 / p)
  have hLp_ge2 : 2 ≤ Lp := by
    dsimp only [Lp]; unfold log2
    rw [le_div_iff₀ hlog2_pos]
    have h4 : (4 : ℝ) ≤ 1 / p := by rw [le_div_iff₀ hp0]; linarith
    have : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; push_cast; ring
    linarith [Real.log_le_log (by norm_num) h4]
  set p1 := polarHitProb k p hp0' hp1 0
  have hp1_eq : p1 = (1 - (1 - 2 * p) ^ (2 ^ k)) / 2 := polarHitProb_zero k hp0' hp1
  have hp1_bounds := odd_weight_prob_bounds hp0' (by linarith) (2 ^ k)
  have hp1_le_half : p1 ≤ 1 / 2 := by
    rw [hp1_eq]
    have : 0 ≤ (1 - 2 * p) ^ (2 ^ k) := pow_nonneg (by linarith) _
    linarith
  have hp1_nonneg : 0 ≤ p1 := by
    rw [hp1_eq]
    have : (1 - 2 * p) ^ (2 ^ k) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  -- Since p1 ≤ 1/2 and 1 < 2^k, L_stop ≥ 1
  have hL_ge1 : 1 ≤ polarLStop k p hp0' hp1 := by
    unfold polarLStop
    have h1_mem : 1 ∈ (Finset.range (2 ^ k)).filter
        (fun L => ∀ i < L, polarHitProb k p hp0' hp1 i ≤ 1 / 2) := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by
        have hm2 : 2 ≤ 2 ^ k := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        omega, ?_⟩
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0; exact hp1_le_half
    exact Finset.le_sup (f := id) h1_mem
  -- From polar_deficit_identity, all terms are nonnegative, so deficit ≥ (h(p1) + 2 p1 H_{1,0}) / m
  have hdef_id := polar_deficit_identity k hp0' hp1
  have hS_nn : ∀ t ≤ polarLStop k p hp0' hp1, 0 ≤ polarSurvival k p hp0' hp1 t := by
    intro t ht
    unfold polarSurvival
    refine Finset.prod_nonneg fun i hi => ?_
    have hi_lt : i < polarLStop k p hp0' hp1 := lt_of_lt_of_le (Finset.mem_range.mp hi) ht
    -- Any i < L_stop satisfies p_i ≤ 1/2
    have hL_mem : polarLStop k p hp0' hp1 ∈ (Finset.range (2 ^ k)).filter
        (fun L => ∀ j < L, polarHitProb k p hp0' hp1 j ≤ 1 / 2) := by
      unfold polarLStop
      have hne : ((Finset.range (2 ^ k)).filter
          (fun L => ∀ j < L, polarHitProb k p hp0' hp1 j ≤ 1 / 2)).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by positivity), fun j hj => by omega⟩⟩
      obtain ⟨L0, hL0_mem, hL0_eq⟩ := Finset.exists_mem_eq_sup _ hne id
      rw [hL0_eq]; exact hL0_mem
    have hpi := (Finset.mem_filter.mp hL_mem).2 i hi_lt
    linarith
  have hterm_nn : ∀ t ∈ Finset.range (polarLStop k p hp0' hp1),
      0 ≤ polarSurvival k p hp0' hp1 t *
        (binaryEntropy (polarHitProb k p hp0' hp1 t) +
          2 * polarHitProb k p hp0' hp1 t * polarH0 k p hp0' hp1 (t + 1)) := by
    intro t ht
    have ht_lt : t < polarLStop k p hp0' hp1 := Finset.mem_range.mp ht
    refine mul_nonneg (hS_nn t (le_of_lt ht_lt)) (add_nonneg ?_ ?_)
    · have hpt0 : 0 ≤ polarHitProb k p hp0' hp1 t :=
        Finset.sum_nonneg fun e _ => by split_ifs; exact (polarCondDist _ _ _ _ _).nonneg e; exact le_rfl
      have hpt1 : polarHitProb k p hp0' hp1 t ≤ 1 := by
        calc polarHitProb k p hp0' hp1 t ≤ ∑ e, (polarCondDist k p hp0' hp1 t).pmf e :=
              Finset.sum_le_sum fun e _ => by split_ifs; exact le_rfl; exact (polarCondDist _ _ _ _ _).nonneg e
          _ = 1 := (polarCondDist _ _ _ _ _).sum_one
      exact binaryEntropy_nonneg _ hpt0 hpt1
    · have hpt0 : 0 ≤ polarHitProb k p hp0' hp1 t :=
        Finset.sum_nonneg fun e _ => by split_ifs; exact (polarCondDist _ _ _ _ _).nonneg e; exact le_rfl
      exact mul_nonneg (by linarith) (shannonEntropy_nonneg _)
  have h0_le : binaryEntropy p1 + 2 * p1 * polarH0 k p hp0' hp1 1 ≤
      m * binaryEntropy p - m * R_SW k p hp0' hp1 := by
    rw [hdef_id]
    have hres_nn : 0 ≤ polarSurvival k p hp0' hp1 (polarLStop k p hp0' hp1) *
        polarH0 k p hp0' hp1 (polarLStop k p hp0' hp1) :=
      mul_nonneg (hS_nn _ le_rfl) (shannonEntropy_nonneg _)
    have h0_mem : 0 ∈ Finset.range (polarLStop k p hp0' hp1) := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum hterm_nn h0_mem
    have hS0 : polarSurvival k p hp0' hp1 0 = 1 := by simp [polarSurvival]
    rw [hS0, one_mul] at hsingle
    linarith
  -- Lower bound H_{1, 0} / m
  have hH10_lb : polarH0 k p hp0' hp1 1 / m ≥
      (1 / 4 : ℝ) * p * min x 1 * Lp - 4 * p := by
    have hH10_eq := polarH0_eq_expected_wt k hp0 hp1 1
    have hEwt := expected_wt_given_even k hk hp0' hp1
    rw [hEwt] at hH10_eq
    have hp1_prob : polarSubspaceProb k p hp0' hp1' 1 = 1 - p1 := by
      have hprob0 : polarSubspaceProb k p hp0' hp1' 0 = 1 := by
        unfold polarSubspaceProb; simp [inPolarSubspace_zero]
        exact (PassiveOTProtocol.iidBernoulli p hp0' hp1' (2 ^ k)).sum_one
      have hcomp : polarSubspaceProb k p hp0' hp1' 1 + p1 = 1 := by
        dsimp only [p1]
        unfold polarSubspaceProb polarHitProb polarCondDist
        simp only [inPolarSubspace_zero, hprob0, div_one, ↓reduceIte, inPolarSubspace_succ, Bool.true_and]
        rw [← Finset.sum_add_distrib, ← (PassiveOTProtocol.iidBernoulli p hp0' hp1' (2 ^ k)).sum_one]
        refine Finset.sum_congr rfl fun e _ => by cases polarParity 0 e <;> simp
      linarith
    rw [hp1_prob] at hH10_eq
    -- Bound log2 (1 - p1) ≥ -3 * m * p
    have hlog1mp1 : -3 * m * p ≤ log2 (1 - p1) := by
      have h1 : -3 * p1 ≤ log2 (1 - p1) := by
        unfold log2
        have h1mp1 : (1 / 2 : ℝ) ≤ 1 - p1 := by linarith
        have hln : -(p1 / (1 - p1)) ≤ Real.log (1 - p1) := by
          have h := Real.log_le_sub_one_of_pos (div_pos one_pos (by linarith : 0 < 1 - p1))
          rw [one_div, Real.log_inv] at h
          have : (1 - p1)⁻¹ - 1 = p1 / (1 - p1) := by field_simp [ne_of_gt (by linarith : 0 < 1 - p1)]; ring
          linarith
        have hdiv : -(p1 / (1 - p1)) ≥ -2 * p1 := by
          have : p1 / (1 - p1) ≤ 2 * p1 := by rw [div_le_iff₀ (by linarith)]; nlinarith
          linarith
        rw [le_div_iff₀ hlog2_pos]
        nlinarith
      have hp1_le_x : p1 ≤ m * p := by rw [hp1_eq]; exact hp1_bounds.2
      linarith
    -- Bound m * log2(1 / (1 - p)) ≥ 0
    have hm_log_nn : 0 ≤ m * log2 (1 / (1 - p)) := by
      refine mul_nonneg (le_of_lt hm_pos) ?_
      unfold log2
      refine div_nonneg (Real.log_nonneg ?_) (le_of_lt hlog2_pos)
      rw [one_le_div (by linarith : 0 < 1 - p)]; linarith
    -- Bound E[wt | even] ≥ m * p * (x / 2) / (1 + x)
    have hEwt_lb : m * p * ((x / 2) / (1 + x)) ≤
        m * p * (1 - (1 - 2 * p) ^ (2 ^ k - 1)) / (2 * (1 - p1)) := by
      have hm1_ge : m / 2 ≤ ((2 ^ k - 1 : ℕ) : ℝ) := by
        have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [Nat.cast_sub h2, Nat.cast_one]
        dsimp only [m]; linarith
      have hob := (odd_weight_prob_bounds hp0' (by linarith) (2 ^ k - 1)).1
      set u := ((2 ^ k - 1 : ℕ) : ℝ) * p
      have hu_ge : x / 2 ≤ u := by dsimp only [u, x]; nlinarith
      have hfrac_mono : (x / 2) / (1 + x) ≤ u / (1 + 2 * u) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hob' : u / (1 + 2 * u) ≤ (1 - (1 - 2 * p) ^ (2 ^ k - 1)) / 2 := by
        dsimp only [u]; convert hob using 2; ring
      have h1 : (x / 2) / (1 + x) ≤ (1 - (1 - 2 * p) ^ (2 ^ k - 1)) / 2 := le_trans hfrac_mono hob'
      have h2 : (1 - (1 - 2 * p) ^ (2 ^ k - 1)) / 2 ≤
          (1 - (1 - 2 * p) ^ (2 ^ k - 1)) / (2 * (1 - p1)) := by
        have hnum_nn : 0 ≤ 1 - (1 - 2 * p) ^ (2 ^ k - 1) := by
          have : (1 - 2 * p) ^ (2 ^ k - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          linarith
        rw [div_le_div_iff₀ (by norm_num) (by linarith : 0 < 2 * (1 - p1))]
        nlinarith
      have h3 : (x / 2) / (1 + x) ≤ (1 - (1 - 2 * p) ^ (2 ^ k - 1)) / (2 * (1 - p1)) := le_trans h1 h2
      have hmul := mul_le_mul_of_nonneg_left h3 (mul_nonneg (le_of_lt hm_pos) hp0')
      linarith [mul_div_assoc (m * p) (1 - (1 - 2 * p) ^ (2 ^ k - 1)) (2 * (1 - p1))]
    -- Bound log2((1 - p) / p) ≥ Lp - 1
    have hlog_ratio : Lp - 1 ≤ log2 ((1 - p) / p) := by
      dsimp only [Lp]; unfold log2
      rw [Real.log_div one_ne_zero (ne_of_gt hp0),
          Real.log_div (ne_of_gt (by linarith)) (ne_of_gt hp0), Real.log_one]
      have h1mp : Real.log (1 - p) ≥ -Real.log 2 := by
        have : (1 / 2 : ℝ) ≤ 1 - p := by linarith
        have h := Real.log_le_log (by norm_num) this
        rw [one_div, Real.log_inv] at h; exact h
      have hdiv : -1 ≤ Real.log (1 - p) / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos]; linarith
      have h1 : (Real.log (1 - p) - Real.log p) / Real.log 2 =
          (-Real.log p) / Real.log 2 + Real.log (1 - p) / Real.log 2 := by ring
      have h2 : (0 - Real.log p) / Real.log 2 = (-Real.log p) / Real.log 2 := by ring
      linarith
    have hlog_ratio_pos : 0 < log2 ((1 - p) / p) := by linarith
    have hmin_le : (1 / 4 : ℝ) * min x 1 ≤ (x / 2) / (1 + x) := by
      rw [le_div_iff₀ (by positivity : 0 < 1 + x)]
      by_cases hx1 : x ≤ 1
      · rw [min_eq_left hx1]; nlinarith
      · rw [min_eq_right (le_of_not_ge hx1)]; nlinarith
    have hterm1 : (1 / 4 : ℝ) * m * p * min x 1 * (Lp - 1) ≤
        m * p * (1 - (1 - 2 * p) ^ (2 ^ k - 1)) / (2 * (1 - p1)) * log2 ((1 - p) / p) := by
      have ha : (1 / 4 : ℝ) * m * p * min x 1 ≤ m * p * ((x / 2) / (1 + x)) := by
        have := mul_le_mul_of_nonneg_left hmin_le (mul_nonneg (le_of_lt hm_pos) hp0')
        linarith
      have hb : (1 / 4 : ℝ) * m * p * min x 1 ≤
          m * p * (1 - (1 - 2 * p) ^ (2 ^ k - 1)) / (2 * (1 - p1)) := le_trans ha hEwt_lb
      have hc : 0 ≤ (1 / 4 : ℝ) * m * p * min x 1 := by
        have : 0 ≤ min x 1 := le_min (le_of_lt hx_pos) zero_le_one
        positivity
      exact mul_le_mul hb hlog_ratio (by linarith) (le_trans hc hb)
    have hmin_le1 : min x 1 ≤ 1 := min_le_right x 1
    have hH10_tot : m * ((1 / 4 : ℝ) * p * min x 1 * Lp - 4 * p) ≤ polarH0 k p hp0' hp1 1 := by
      have : (1 / 4 : ℝ) * m * p * min x 1 ≤ m * p := by nlinarith
      linarith
    exact (le_div_iff₀ hm_pos).mpr (by linarith)
  -- Helper: (1/6) u - (1/2) log2 u ≥ -2 for all u > 0
  have hopt_u : ∀ u : ℝ, 0 < u → (1 / 2 : ℝ) * log2 u - (1 / 6 : ℝ) * u ≤ 2 := by
    intro u hu
    have hln := Real.log_le_sub_one_of_pos (div_pos hu (by norm_num : (0 : ℝ) < 3))
    rw [Real.log_div (ne_of_gt hu) (by norm_num)] at hln
    have hln3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have hlog_u : Real.log u ≤ u / 3 + 1 := by linarith
    unfold log2
    have hdiv : Real.log u / Real.log 2 ≤ (u / 3 + 1) / Real.log 2 :=
      div_le_div_of_nonneg_right hlog_u (le_of_lt hlog2_pos)
    have hc_pos : 0 < Real.log 2 / 3 := div_pos hlog2_pos (by norm_num)
    have hln2 := Real.log_le_sub_one_of_pos (mul_pos hu hc_pos)
    rw [Real.log_mul (ne_of_gt hu) (ne_of_gt hc_pos)] at hln2
    have hln_inv : -Real.log (Real.log 2 / 3) ≤ 3 / Real.log 2 - 1 := by
      have h := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 3) hlog2_pos)
      rw [Real.log_div (by norm_num) (ne_of_gt hlog2_pos)] at h
      rw [Real.log_div (ne_of_gt hlog2_pos) (by norm_num)]
      linarith
    have hlog_u2 : Real.log u ≤ u * Real.log 2 / 3 + 3 / Real.log 2 - 2 := by linarith
    have hdiv2 : Real.log u / Real.log 2 ≤ u / 3 + (3 / Real.log 2 - 2) / Real.log 2 := by
      rw [div_le_iff₀ hlog2_pos]
      have : (u / 3 + (3 / Real.log 2 - 2) / Real.log 2) * Real.log 2 =
          u * Real.log 2 / 3 + 3 / Real.log 2 - 2 := by
        field_simp [ne_of_gt hlog2_pos]; ring
      linarith
    have hconst : (3 / Real.log 2 - 2) / Real.log 2 ≤ 4 := by
      rw [div_le_iff₀ hlog2_pos]
      have : 3 / Real.log 2 < 4.33 := by rw [div_lt_iff₀ hlog2_pos]; linarith
      nlinarith
    linarith
  -- Split on x > 1 vs x ≤ 1
  have hdef_div : (binaryEntropy p1 + 2 * p1 * polarH0 k p hp0' hp1 1) / m ≤
      binaryEntropy p - R_SW k p hp0' hp1 := by
    rw [div_le_iff₀ hm_pos]; linarith
  by_cases hx1 : 1 < x
  · -- Case x > 1: 2 p1 ≥ 2/3, so 2 p1 H_{1,0} / m ≥ (1/6) p Lp - 4 p
    have hp1_ge : 1 / 3 ≤ p1 := by
      rw [hp1_eq]
      have h1 : x / (1 + 2 * x) ≤ (1 - (1 - 2 * p) ^ (2 ^ k)) / 2 := by
        dsimp only [x, m]; convert hp1_bounds.1 using 2; ring
      have h2 : 1 / 3 ≤ x / (1 + 2 * x) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      exact le_trans h2 h1
    have hmin_eq : min x 1 = 1 := min_eq_right (le_of_lt hx1)
    rw [hmin_eq, mul_one] at hH10_lb
    have hH10_nn : 0 ≤ polarH0 k p hp0' hp1 1 / m := div_nonneg (shannonEntropy_nonneg _) (le_of_lt hm_pos)
    have h2p1_H : (2 / 3 : ℝ) * ((1 / 4 : ℝ) * p * Lp - 4 * p) ≤ 2 * p1 * (polarH0 k p hp0' hp1 1 / m) := by
      by_cases hpos : 0 ≤ (1 / 4 : ℝ) * p * Lp - 4 * p
      · exact mul_le_mul (by linarith) hH10_lb hpos (by linarith)
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_ge hpos))
          (mul_nonneg (by linarith) hH10_nn)
    have hopt := mul_le_mul_of_nonneg_left (hopt_u Lp (by linarith)) (le_of_lt hp0)
    have hh_nn : 0 ≤ binaryEntropy p1 / m :=
      div_nonneg (binaryEntropy_nonneg p1 hp1_nonneg (by linarith)) (le_of_lt hm_pos)
    have hsplit : (binaryEntropy p1 + 2 * p1 * polarH0 k p hp0' hp1 1) / m =
        binaryEntropy p1 / m + 2 * p1 * (polarH0 k p hp0' hp1 1 / m) := by ring
    linarith [hdef_div, h2p1_H, hh_nn, hsplit, hopt]
  · -- Case x ≤ 1: 2 p1 ≥ (2/3) x, and h(p1)/m ≥ p log2(1/x) - p
    have hx_le1 : x ≤ 1 := le_of_not_gt hx1
    have hmin_eq : min x 1 = x := min_eq_left hx_le1
    rw [hmin_eq] at hH10_lb
    have hp1_ge : x / 3 ≤ p1 := by
      rw [hp1_eq]
      have h1 : x / (1 + 2 * x) ≤ (1 - (1 - 2 * p) ^ (2 ^ k)) / 2 := by
        dsimp only [x, m]; convert hp1_bounds.1 using 2; ring
      have h2 : x / 3 ≤ x / (1 + 2 * x) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
      exact le_trans h2 h1
    have hH10_nn : 0 ≤ polarH0 k p hp0' hp1 1 / m := div_nonneg (shannonEntropy_nonneg _) (le_of_lt hm_pos)
    have h2p1_H : (1 / 6 : ℝ) * p * x ^ 2 * Lp - 4 * p ≤ 2 * p1 * (polarH0 k p hp0' hp1 1 / m) := by
      have h1 : (2 / 3 : ℝ) * x * ((1 / 4 : ℝ) * p * x * Lp - 4 * p) ≤
          2 * p1 * (polarH0 k p hp0' hp1 1 / m) := by
        by_cases hpos : 0 ≤ (1 / 4 : ℝ) * p * x * Lp - 4 * p
        · exact mul_le_mul (by linarith [hp1_ge]) hH10_lb hpos (by linarith [hp1_nonneg])
        · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hpos))
            (mul_nonneg (by linarith [hp1_nonneg]) hH10_nn)
      have h2 : (2 / 3 : ℝ) * x * (4 * p) ≤ 4 * p := by
        have h3 : (2 / 3 : ℝ) * x ≤ 1 := by linarith [hx_le1]
        have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 4 * p)
        linarith
      have hring : (2 / 3 : ℝ) * x * ((1 / 4 : ℝ) * p * x * Lp - 4 * p) =
          (1 / 6 : ℝ) * p * x ^ 2 * Lp - (2 / 3 : ℝ) * x * (4 * p) := by ring
      linarith [h1, h2, hring]
    -- Lower bound h(p1) / m ≥ p * log2(1 / x) - 2 * p
    have hp1_pos : 0 < p1 := by linarith
    have hp1_le_x : p1 ≤ x := by rw [hp1_eq]; exact hp1_bounds.2
    have hhp1_lb : p * log2 (1 / x) - 2 * p ≤ binaryEntropy p1 / m := by
      have h1 : p1 * log2 (1 / p1) ≤ binaryEntropy p1 := by
        unfold binaryEntropy negPLogP log2
        rw [if_neg (not_le.mpr hp1_pos), if_neg (not_le.mpr (by linarith : 0 < 1 - p1)),
            one_div, Real.log_inv]
        have hnn : 0 ≤ -(1 - p1) * (Real.log (1 - p1) / Real.log 2) := by
          have : Real.log (1 - p1) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
          have : Real.log (1 - p1) / Real.log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg this (le_of_lt hlog2_pos)
          nlinarith
        have hring : p1 * (-Real.log p1 / Real.log 2) = -p1 * (Real.log p1 / Real.log 2) := by ring
        linarith
      have hlog_ge : log2 (1 / x) ≤ log2 (1 / p1) := by
        unfold log2
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog2_pos)
        exact Real.log_le_log (div_pos one_pos hx_pos) (div_le_div_of_nonneg_left zero_le_one hp1_pos hp1_le_x)
      have hlog_nn : 0 ≤ log2 (1 / x) := by
        unfold log2
        exact div_nonneg (Real.log_nonneg ((one_le_div hx_pos).mpr hx_le1)) (le_of_lt hlog2_pos)
      have hp1_lb2 : x / (1 + 2 * x) ≤ p1 := by
        rw [hp1_eq]; dsimp only [x, m]; convert hp1_bounds.1 using 2; ring
      have h2 : (x / (1 + 2 * x)) * log2 (1 / x) ≤ binaryEntropy p1 :=
        le_trans (mul_le_mul hp1_lb2 hlog_ge hlog_nn (le_of_lt hp1_pos)) h1
      -- Bound x * log2(1 / x) ≤ 1 for x ∈ (0, 1]
      have hxlogx : x * log2 (1 / x) ≤ 1 := by
        have h1' : x * (-Real.log x) ≤ 1 / 2 := by
          have hln := Real.log_le_sub_one_of_pos (div_pos one_pos (by positivity : 0 < 2 * x))
          rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hx_pos)] at hln
          have hmul := mul_le_mul_of_nonneg_left hln (le_of_lt hx_pos)
          have hsimp : x * ((2 * x)⁻¹ - 1) = 1 / 2 - x := by field_simp [ne_of_gt hx_pos]
          have hring : x * -(Real.log 2 + Real.log x) = x * -Real.log x - x * Real.log 2 := by ring
          have hxl : x * Real.log 2 ≤ x := by
            have := mul_le_mul_of_nonneg_left (by linarith [hlog2_lt] : Real.log 2 ≤ 1) (le_of_lt hx_pos)
            linarith [this]
          linarith [hmul, hsimp, hring, hxl]
        unfold log2; rw [one_div, Real.log_inv]
        have : x * (-Real.log x / Real.log 2) = (x * (-Real.log x)) / Real.log 2 := by ring
        rw [this, div_le_one hlog2_pos]; linarith
      have h5 : x * log2 (1 / x) - 2 * x ≤ (x / (1 + 2 * x)) * log2 (1 / x) := by
        have hdiff : x * log2 (1 / x) - (x / (1 + 2 * x)) * log2 (1 / x) =
            2 * x * (x * log2 (1 / x)) / (1 + 2 * x) := by
          field_simp [ne_of_gt (by positivity : 0 < 1 + 2 * x)]; ring
        have hle1 : 2 * x * (x * log2 (1 / x)) / (1 + 2 * x) ≤ 2 * x * 1 / 1 := by
          refine div_le_div₀ (by positivity) (by nlinarith) one_pos (by linarith)
        linarith
      have h6 : m * (p * log2 (1 / x) - 2 * p) ≤ binaryEntropy p1 := by
        have : m * (p * log2 (1 / x) - 2 * p) = x * log2 (1 / x) - 2 * x := by dsimp only [x]; ring
        linarith
      exact (le_div_iff₀ hm_pos).mpr (by linarith)
    -- Now combine log2(1/x) + (1/6) x^2 Lp = (1/2) log2 Lp - (1/2) log2(x^2 Lp) + (1/6) x^2 Lp ≥ (1/2) log2 Lp - 2
    have hopt := hopt_u (x ^ 2 * Lp) (by positivity)
    have hlog_comb : log2 (1 / x) = (1 / 2 : ℝ) * log2 Lp - (1 / 2 : ℝ) * log2 (x ^ 2 * Lp) := by
      unfold log2
      rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt (sq_pos_of_pos hx_pos)) (ne_of_gt (by linarith)),
          Real.log_pow]
      push_cast; ring
    have hsplit : (binaryEntropy p1 + 2 * p1 * polarH0 k p hp0' hp1 1) / m =
        binaryEntropy p1 / m + 2 * p1 * (polarH0 k p hp0' hp1 1 / m) := by ring
    nlinarith

/-! ### Part 4: Matching Upper Bound and Theorem 2 (`thm:sw-asymp`) -/

/-- For a weight-2 vector `e` with `e r₁ = true`, `e r₂ = true`, `r₁ ≠ r₂`,
    `polarParity c e = xor (polarEntry r₁.1 c) (polarEntry r₂.1 c)`. -/
lemma polarParity_weight2 {k : ℕ} {e : Fin (2 ^ k) → Bool} {r₁ r₂ : Fin (2 ^ k)}
    (hne : r₁ ≠ r₂) (h1 : e r₁ = true) (h2 : e r₂ = true)
    (hother : ∀ r : Fin (2 ^ k), r ≠ r₁ → r ≠ r₂ → e r = false) (c : ℕ) :
    polarParity c e = xor (polarEntry r₁.1 c) (polarEntry r₂.1 c) := by
  unfold polarParity
  rw [← Finset.insert_erase (Finset.mem_univ r₁),
      Finset.fold_insert (Finset.notMem_erase r₁ _)]
  have hr2_mem : r₂ ∈ Finset.univ.erase r₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩
  rw [← Finset.insert_erase hr2_mem,
      Finset.fold_insert (Finset.notMem_erase r₂ _)]
  have hrest : ((Finset.univ.erase r₁).erase r₂).fold xor false
      (fun r : Fin (2 ^ k) => if polarEntry r.1 c then e r else false) = false := by
    have h0 : ∀ (s : Finset (Fin (2 ^ k))), (∀ r ∈ s, r ≠ r₁ ∧ r ≠ r₂) →
        s.fold xor false (fun r => if polarEntry r.1 c then e r else false) = false := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.fold_insert ha, ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))]
        have ha' := hs a (Finset.mem_insert_self a t)
        rw [hother a ha'.1 ha'.2]
        simp
    exact h0 _ (fun r hr => ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
      (Finset.mem_erase.mp hr).1⟩)
  rw [hrest, h1, h2]
  cases polarEntry r₁.1 c <;> cases polarEntry r₂.1 c <;> rfl

/-- Bitwise characterization of `polarEntry r c`: `polarEntry r c = true` iff
    every bit set in `c` is also set in `r`. -/
lemma polarEntry_eq_true_iff (r c : ℕ) :
    polarEntry r c = true ↔ ∀ i : ℕ, c.testBit i = true → r.testBit i = true := by
  unfold polarEntry
  rw [beq_iff_eq]
  constructor
  · intro h i hci
    have := congrArg (fun n => Nat.testBit n i) h
    rw [Nat.testBit_and, hci, Bool.and_true] at this
    exact this
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and]
    cases hci : c.testBit i
    · simp
    · simp [h i hci]

/-- Least significant bit where two distinct indices `r₁, r₂ : Fin (2^k)` differ. -/
noncomputable def lsbDiff {k : ℕ} (r₁ r₂ : Fin (2 ^ k)) (hne : r₁ ≠ r₂) : ℕ :=
  Nat.find (show ∃ i : ℕ, r₁.1.testBit i ≠ r₂.1.testBit i by
    by_contra h; push_neg at h
    exact hne (Fin.ext (Nat.eq_of_testBit_eq h)))

lemma lsbDiff_lt {k : ℕ} {r₁ r₂ : Fin (2 ^ k)} (hne : r₁ ≠ r₂) :
    lsbDiff r₁ r₂ hne < k := by
  by_contra hge; push_neg at hge
  have hspec := Nat.find_spec (show ∃ i : ℕ, r₁.1.testBit i ≠ r₂.1.testBit i by
    by_contra h; push_neg at h
    exact hne (Fin.ext (Nat.eq_of_testBit_eq h)))
  have h1 : r₁.1.testBit (lsbDiff r₁ r₂ hne) = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le r₁.2 (Nat.pow_le_pow_right (by norm_num) hge))
  have h2 : r₂.1.testBit (lsbDiff r₁ r₂ hne) = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le r₂.2 (Nat.pow_le_pow_right (by norm_num) hge))
  have heq : (r₁.1).testBit (lsbDiff r₁ r₂ hne) = (r₂.1).testBit (lsbDiff r₁ r₂ hne) := by rw [h1, h2]
  exact hspec heq

/-- **Weight-2 first-hit theorem**: if `e` has weight 2 supported on `{r₁, r₂}` with `j = lsbDiff r₁ r₂`,
    then `polarParity c e = false` for all `c < 2^j`, and `polarParity (2^j) e = true`. -/
lemma polarParity_weight2_first_hit {k : ℕ} {e : Fin (2 ^ k) → Bool} {r₁ r₂ : Fin (2 ^ k)}
    (hne : r₁ ≠ r₂) (h1 : e r₁ = true) (h2 : e r₂ = true)
    (hother : ∀ r : Fin (2 ^ k), r ≠ r₁ → r ≠ r₂ → e r = false) :
    let j := lsbDiff r₁ r₂ hne
    (∀ c < 2 ^ j, polarParity c e = false) ∧ polarParity (2 ^ j) e = true := by
  dsimp only
  set j := lsbDiff r₁ r₂ hne
  have hspec : r₁.1.testBit j ≠ r₂.1.testBit j :=
    Nat.find_spec (show ∃ i : ℕ, r₁.1.testBit i ≠ r₂.1.testBit i by
      by_contra h; push_neg at h; exact hne (Fin.ext (Nat.eq_of_testBit_eq h)))
  have hmin : ∀ i < j, r₁.1.testBit i = r₂.1.testBit i := fun i hi => by
    have hnot := Nat.find_min (show ∃ i : ℕ, r₁.1.testBit i ≠ r₂.1.testBit i by
      by_contra h; push_neg at h; exact hne (Fin.ext (Nat.eq_of_testBit_eq h))) hi
    exact not_not.mp hnot
  constructor
  · intro c hc
    rw [polarParity_weight2 hne h1 h2 hother c]
    have heq : polarEntry r₁.1 c = polarEntry r₂.1 c := by
      cases hpe1 : polarEntry r₁.1 c
      · symm; rw [Bool.eq_false_iff]; intro hpe2
        have h' := (polarEntry_eq_true_iff r₂.1 c).mp hpe2
        have h1' : polarEntry r₁.1 c = true := (polarEntry_eq_true_iff r₁.1 c).mpr fun i hci => by
          have hij : i < j := by
            by_contra hge; push_neg at hge
            have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hge))
            rw [hci] at this; cases this
          rw [hmin i hij]; exact h' i hci
        rw [h1'] at hpe1; cases hpe1
      · symm; rw [polarEntry_eq_true_iff]
        have h' := (polarEntry_eq_true_iff r₁.1 c).mp hpe1
        intro i hci
        have hij : i < j := by
          by_contra hge; push_neg at hge
          have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hge))
          rw [hci] at this; cases this
        rw [← hmin i hij]; exact h' i hci
    rw [heq]; cases polarEntry r₂.1 c <;> rfl
  · rw [polarParity_weight2 hne h1 h2 hother (2 ^ j)]
    have hpe : ∀ r : ℕ, polarEntry r (2 ^ j) = r.testBit j := by
      intro r
      cases hr : r.testBit j
      · rw [Bool.eq_false_iff]; intro h
        have := (polarEntry_eq_true_iff r (2 ^ j)).mp h j (by simp [Nat.testBit_two_pow])
        rw [hr] at this; cases this
      · rw [polarEntry_eq_true_iff]
        intro i hi
        rw [Nat.testBit_two_pow] at hi
        have hij : j = i := by simpa using hi
        subst hij; exact hr
    rw [hpe r₁.1, hpe r₂.1]
    cases h1b : r₁.1.testBit j <;> cases h2b : r₂.1.testBit j <;> simp_all

/-- For `k ≥ 2`, every nonzero vector in `C_{2^k - 1}` has Hamming weight at least `4`. -/
lemma polarSubspace_last_wt_ge4 {k : ℕ} (hk : 2 ≤ k) {e : Fin (2 ^ k) → Bool}
    (hsub : inPolarSubspace (2 ^ k - 1) e = true) (hne0 : e ≠ fun _ => false) :
    4 ≤ PassiveOTProtocol.hammingWt e := by
  have hm_ge4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hall : ∀ c < 2 ^ k - 1, polarParity c e = false := inPolarSubspace_iff.mp hsub
  -- Even weight from c = 0
  have heven : Even (PassiveOTProtocol.hammingWt e) := by
    have h0 := hall 0 (by omega)
    rw [polarParity_zero_eq_odd] at h0
    exact Nat.not_odd_iff_even.mp (by simpa using h0)
  -- Weight ≠ 0 since e ≠ 0
  have hwt_pos : 0 < PassiveOTProtocol.hammingWt e := by
    by_contra h0; push_neg at h0
    unfold PassiveOTProtocol.hammingWt at h0
    have hcard0 : (Finset.univ.filter (fun i : Fin (2 ^ k) => e i = true)).card = 0 := by omega
    rw [Finset.card_eq_zero] at hcard0
    apply hne0; funext i
    cases hi : e i
    · rfl
    · have : i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) => e i = true) := by simp [hi]
      rw [hcard0] at this; cases this
  -- Weight ≠ 2 by polarParity_weight2_first_hit
  have hwt_ne2 : PassiveOTProtocol.hammingWt e ≠ 2 := by
    intro hwt2
    have hcard2 : (Finset.univ.filter (fun i : Fin (2 ^ k) => e i = true)).card = 2 := hwt2
    obtain ⟨r₁, r₂, hne, hset⟩ := Finset.card_eq_two.mp hcard2
    have h1m : r₁ ∈ Finset.univ.filter (fun i : Fin (2 ^ k) => e i = true) :=
      hset.symm ▸ Finset.mem_insert_self r₁ {r₂}
    have h2m : r₂ ∈ Finset.univ.filter (fun i : Fin (2 ^ k) => e i = true) :=
      hset.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)
    have h1 : e r₁ = true := (Finset.mem_filter.mp h1m).2
    have h2 : e r₂ = true := (Finset.mem_filter.mp h2m).2
    have hother : ∀ r : Fin (2 ^ k), r ≠ r₁ → r ≠ r₂ → e r = false := by
      intro r hr1 hr2
      cases hr : e r
      · rfl
      · have hmem : r ∈ ({r₁, r₂} : Finset (Fin (2 ^ k))) := hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> contradiction
    have hhit := (polarParity_weight2_first_hit hne h1 h2 hother).2
    have hj_lt : lsbDiff r₁ r₂ hne < k := lsbDiff_lt hne
    have hpow_lt : 2 ^ lsbDiff r₁ r₂ hne < 2 ^ k - 1 := by
      have h1' : 2 ^ lsbDiff r₁ r₂ hne ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 2 * 2 ^ (k - 1) = 2 ^ k := by
        rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      omega
    have hfalse := hall (2 ^ lsbDiff r₁ r₂ hne) hpow_lt
    rw [hhit] at hfalse; cases hfalse
  rcases heven with ⟨q, hq⟩
  omega

/-- Moment bounds on `iidBernoulli p m`:
    - `Pr(wt(E) ≥ 2) ≤ (m p)²` and `E[wt(E) · 1{wt(E) ≥ 2}] ≤ (m p)²`
    - `Pr(wt(E) ≥ 4) ≤ (m p)⁴` and `E[wt(E) · 1{wt(E) ≥ 4}] ≤ (m p)⁴`. -/
lemma iidBernoulli_wt_ge2_bounds (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ e : Fin m → Bool, if 2 ≤ PassiveOTProtocol.hammingWt e then
      (PassiveOTProtocol.iidBernoulli p hp0 hp1 m).pmf e else 0) ≤ ((m : ℝ) * p) ^ 2 ∧
    (∑ e : Fin m → Bool, if 2 ≤ PassiveOTProtocol.hammingWt e then
      (PassiveOTProtocol.iidBernoulli p hp0 hp1 m).pmf e * (PassiveOTProtocol.hammingWt e : ℝ) else 0) ≤
      ((m : ℝ) * p) ^ 2 := by
  let Q := PassiveOTProtocol.iidBernoulli p hp0 hp1 m
  -- Expected number of ordered pairs of distinct 1-bits is m*(m-1)*p^2 ≤ (m*p)^2
  have hpair_exp :
      (∑ e : Fin m → Bool, Q.pmf e *
        (∑ i : Fin m, ∑ j : Fin m, if i ≠ j ∧ e i = true ∧ e j = true then (1 : ℝ) else 0)) ≤
      ((m : ℝ) * p) ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin m,
        (∑ e : Fin m → Bool, ∑ j : Fin m, Q.pmf e * (if i ≠ j ∧ e i = true ∧ e j = true then (1 : ℝ) else 0)) =
        ∑ j : Fin m, if i ≠ j then p ^ 2 else 0 := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i ≠ j
      · rw [if_pos hij]
        have hprod : ∀ e : Fin m → Bool,
            Q.pmf e * (if i ≠ j ∧ e i = true ∧ e j = true then (1 : ℝ) else 0) =
            ∏ r : Fin m, if r = i ∨ r = j then
              (if e r = true then (ProbDist.bernoulli p hp0 hp1).pmf true else 0)
            else (ProbDist.bernoulli p hp0 hp1).pmf (e r) := by
          intro e
          by_cases hboth : e i = true ∧ e j = true
          · rw [if_pos ⟨hij, hboth⟩, mul_one]
            unfold Q PassiveOTProtocol.iidBernoulli; dsimp only
            refine Finset.prod_congr rfl fun r _ => ?_
            by_cases hr : r = i ∨ r = j
            · rw [if_pos hr]
              rcases hr with rfl | rfl <;> simp [hboth.1, hboth.2]
            · rw [if_neg hr]
          · rw [if_neg (fun h => hboth h.2), mul_zero]
            symm
            by_cases hi : e i = true
            · have hj : e j ≠ true := fun h => hboth ⟨hi, h⟩
              refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
              simp [hj]
            · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
              simp [hi]
        simp_rw [hprod]
        have hps := (Fintype.prod_sum (fun r b => if r = i ∨ r = j then
          (if b = true then (ProbDist.bernoulli p hp0 hp1).pmf true else 0)
          else (ProbDist.bernoulli p hp0 hp1).pmf b)).symm
        rw [hps]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
        have ha : (∑ b : Bool, if i = i ∨ i = j then (if b = true then (ProbDist.bernoulli p hp0 hp1).pmf true else 0) else (ProbDist.bernoulli p hp0 hp1).pmf b) = p := by
          simp [Fintype.sum_bool, ProbDist.bernoulli]
        have hb : (∑ b : Bool, if j = i ∨ j = j then (if b = true then (ProbDist.bernoulli p hp0 hp1).pmf true else 0) else (ProbDist.bernoulli p hp0 hp1).pmf b) = p := by
          simp [Fintype.sum_bool, ProbDist.bernoulli]
        have hc : (∏ r ∈ (Finset.univ.erase i).erase j,
            ∑ b : Bool, if r = i ∨ r = j then (if b = true then (ProbDist.bernoulli p hp0 hp1).pmf true else 0) else (ProbDist.bernoulli p hp0 hp1).pmf b) = 1 :=
          Finset.prod_eq_one fun r hr => by
            have hne1 : r ≠ j := (Finset.mem_erase.mp hr).1
            have hne2 : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            simp only [hne1, hne2, or_self, ↓reduceIte]
            exact (ProbDist.bernoulli p hp0 hp1).sum_one
        rw [ha, hb, hc, mul_one, sq]
      · simp [hij]
    simp_rw [h1]
    calc ∑ i : Fin m, ∑ j : Fin m, (if i ≠ j then p ^ 2 else 0)
        ≤ ∑ _i : Fin m, ∑ _j : Fin m, p ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by split_ifs; exact le_rfl; exact sq_nonneg p
      _ = ((m : ℝ) * p) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Pointwise: for wt(e) ≥ 2, 1 ≤ wt(e) ≤ ∑_{i ≠ j} 1{e i ∧ e j} = wt(e) * (wt(e) - 1)
  have hpt : ∀ e : Fin m → Bool,
      (∑ i : Fin m, ∑ j : Fin m, if i ≠ j ∧ e i = true ∧ e j = true then (1 : ℝ) else 0) =
      (PassiveOTProtocol.hammingWt e : ℝ) * ((PassiveOTProtocol.hammingWt e : ℝ) - 1) := by
    intro e
    set S := Finset.univ.filter (fun i : Fin m => e i = true)
    have h1 : (∑ i : Fin m, ∑ j : Fin m, if i ≠ j ∧ e i = true ∧ e j = true then (1 : ℝ) else 0) =
        ∑ i ∈ S, ∑ j ∈ S.erase i, (1 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : e i = true
      · rw [if_pos hi]
        have h2 : (∑ j ∈ S.erase i, (1 : ℝ)) =
            ∑ j : Fin m, if j ∈ S.erase i then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext j; simp
        rw [h2]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : (i ≠ j ∧ e i = true ∧ e j = true) ↔ j ∈ S.erase i := by
          simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, hi, ne_comm]
        by_cases hc : i ≠ j ∧ e i = true ∧ e j = true
        · rw [if_pos hc, if_pos (hiff.mp hc)]
        · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
      · rw [if_neg hi]; exact Finset.sum_eq_zero fun j _ => by simp [hi]
    rw [h1]
    have hcard : ∀ i ∈ S, (∑ _j ∈ S.erase i, (1 : ℝ)) = (S.card : ℝ) - 1 := by
      intro i hi
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hi,
          Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi⟩), Nat.cast_one]
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, nsmul_eq_mul]
    rfl
  constructor
  · refine le_trans ?_ hpair_exp
    refine Finset.sum_le_sum fun e _ => ?_
    rw [hpt e]
    by_cases hw : 2 ≤ PassiveOTProtocol.hammingWt e
    · rw [if_pos hw]
      have hw' : (2 : ℝ) ≤ (PassiveOTProtocol.hammingWt e : ℝ) := by exact_mod_cast hw
      have hge1 : (1 : ℝ) ≤ (PassiveOTProtocol.hammingWt e : ℝ) * ((PassiveOTProtocol.hammingWt e : ℝ) - 1) := by nlinarith
      calc Q.pmf e = Q.pmf e * 1 := (mul_one _).symm
        _ ≤ Q.pmf e * _ := mul_le_mul_of_nonneg_left hge1 (Q.nonneg e)
    · rw [if_neg hw]
      have hnn : 0 ≤ (PassiveOTProtocol.hammingWt e : ℝ) * ((PassiveOTProtocol.hammingWt e : ℝ) - 1) := by
        have hlt : PassiveOTProtocol.hammingWt e ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlt with h0 | h1
        · simp [h0]
        · simp [h1]
      exact mul_nonneg (Q.nonneg e) hnn
  · refine le_trans ?_ hpair_exp
    refine Finset.sum_le_sum fun e _ => ?_
    rw [hpt e]
    by_cases hw : 2 ≤ PassiveOTProtocol.hammingWt e
    · rw [if_pos hw]
      have hw' : (2 : ℝ) ≤ (PassiveOTProtocol.hammingWt e : ℝ) := by exact_mod_cast hw
      exact mul_le_mul_of_nonneg_left (by nlinarith) (Q.nonneg e)
    · rw [if_neg hw]
      have hnn : 0 ≤ (PassiveOTProtocol.hammingWt e : ℝ) * ((PassiveOTProtocol.hammingWt e : ℝ) - 1) := by
        have hlt : PassiveOTProtocol.hammingWt e ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlt with h0 | h1
        · simp [h0]
        · simp [h1]
      exact mul_nonneg (Q.nonneg e) hnn

/-- Fourth-moment bound on `iidBernoulli p m`:
    `Pr(wt(E) ≥ 4) ≤ (m p)⁴` and `E[wt(E) · 1{wt(E) ≥ 4}] ≤ (m p)⁴`. -/
lemma iidBernoulli_wt_ge4_bounds (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ e : Fin m → Bool, if 4 ≤ PassiveOTProtocol.hammingWt e then
      (PassiveOTProtocol.iidBernoulli p hp0 hp1 m).pmf e else 0) ≤ ((m : ℝ) * p) ^ 4 ∧
    (∑ e : Fin m → Bool, if 4 ≤ PassiveOTProtocol.hammingWt e then
      (PassiveOTProtocol.iidBernoulli p hp0 hp1 m).pmf e * (PassiveOTProtocol.hammingWt e : ℝ) else 0) ≤
      ((m : ℝ) * p) ^ 4 := by
  let Q := PassiveOTProtocol.iidBernoulli p hp0 hp1 m
  -- For any 4 distinct indices (i1, i2, i3, i4), Pr(e i1 = e i2 = e i3 = e i4 = true) = p^4
  let dist4 : Fin m → Fin m → Fin m → Fin m → Prop :=
    fun i1 i2 i3 i4 => i1 ≠ i2 ∧ i1 ≠ i3 ∧ i1 ≠ i4 ∧ i2 ≠ i3 ∧ i2 ≠ i4 ∧ i3 ≠ i4
  have h4_exp :
      (∑ e : Fin m → Bool, Q.pmf e *
        (∑ i1 : Fin m, ∑ i2 : Fin m, ∑ i3 : Fin m, ∑ i4 : Fin m,
          if dist4 i1 i2 i3 i4 ∧ e i1 = true ∧ e i2 = true ∧ e i3 = true ∧ e i4 = true
          then (1 : ℝ) else 0)) ≤ ((m : ℝ) * p) ^ 4 := by
    have hswap :
        (∑ e : Fin m → Bool, Q.pmf e *
          (∑ i1 : Fin m, ∑ i2 : Fin m, ∑ i3 : Fin m, ∑ i4 : Fin m,
            if dist4 i1 i2 i3 i4 ∧ e i1 = true ∧ e i2 = true ∧ e i3 = true ∧ e i4 = true
            then (1 : ℝ) else 0)) =
        ∑ i1 : Fin m, ∑ i2 : Fin m, ∑ i3 : Fin m, ∑ i4 : Fin m,
          ∑ e : Fin m → Bool,
            if dist4 i1 i2 i3 i4 ∧ e i1 = true ∧ e i2 = true ∧ e i3 = true ∧ e i4 = true
            then Q.pmf e else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i1 _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i2 _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i3 _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i4 _ => ?_
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    rw [hswap]
    have hterm : ∀ i1 i2 i3 i4 : Fin m,
        (∑ e : Fin m → Bool,
          if dist4 i1 i2 i3 i4 ∧ e i1 = true ∧ e i2 = true ∧ e i3 = true ∧ e i4 = true
          then Q.pmf e else 0) ≤ p ^ 4 := by
      intro i1 i2 i3 i4
      by_cases hd : dist4 i1 i2 i3 i4
      · have hprod : ∀ e : Fin m → Bool,
            (if dist4 i1 i2 i3 i4 ∧ e i1 = true ∧ e i2 = true ∧ e i3 = true ∧ e i4 = true
             then Q.pmf e else 0) =
            ∏ r : Fin m, if r = i1 ∨ r = i2 ∨ r = i3 ∨ r = i4 then
              (if e r = true then (ProbDist.bernoulli p hp0 hp1).pmf true else 0)
            else (ProbDist.bernoulli p hp0 hp1).pmf (e r) := by
          intro e
          simp only [hd, true_and]
          by_cases hall : e i1 = true ∧ e i2 = true ∧ e i3 = true ∧ e i4 = true
          · rw [if_pos hall]
            unfold Q PassiveOTProtocol.iidBernoulli; dsimp only
            refine Finset.prod_congr rfl fun r _ => ?_
            by_cases hr : r = i1 ∨ r = i2 ∨ r = i3 ∨ r = i4
            · rw [if_pos hr]
              rcases hr with rfl | rfl | rfl | rfl <;> simp [hall.1, hall.2.1, hall.2.2.1, hall.2.2.2]
            · rw [if_neg hr]
          · rw [if_neg hall]; symm
            by_cases h1 : e i1 = true
            · by_cases h2 : e i2 = true
              · by_cases h3 : e i3 = true
                · have h4 : e i4 ≠ true := fun h => hall ⟨h1, h2, h3, h⟩
                  exact Finset.prod_eq_zero (Finset.mem_univ i4) (by simp [h4])
                · exact Finset.prod_eq_zero (Finset.mem_univ i3) (by simp [h3])
              · exact Finset.prod_eq_zero (Finset.mem_univ i2) (by simp [h2])
            · exact Finset.prod_eq_zero (Finset.mem_univ i1) (by simp [h1])
        simp_rw [hprod]
        have hps := (Fintype.prod_sum (fun r b => if r = i1 ∨ r = i2 ∨ r = i3 ∨ r = i4 then
          (if b = true then (ProbDist.bernoulli p hp0 hp1).pmf true else 0)
          else (ProbDist.bernoulli p hp0 hp1).pmf b)).symm
        rw [hps]
        let S4 : Finset (Fin m) := {i1, i2, i3, i4}
        have hcard4 : S4.card = 4 := by
          rcases hd with ⟨h12, h13, h14, h23, h24, h34⟩
          simp [S4, Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]
        rw [← Finset.prod_subset (Finset.subset_univ S4) (fun r _ hr => by
          have hnot : ¬ (r = i1 ∨ r = i2 ∨ r = i3 ∨ r = i4) := by
            simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
            tauto
          simp only [hnot, ↓reduceIte]
          exact (ProbDist.bernoulli p hp0 hp1).sum_one)]
        have hS4 : ∀ r ∈ S4,
            (∑ b : Bool, if r = i1 ∨ r = i2 ∨ r = i3 ∨ r = i4 then
              (if b = true then (ProbDist.bernoulli p hp0 hp1).pmf true else 0)
            else (ProbDist.bernoulli p hp0 hp1).pmf b) = p := by
          intro r hr
          have hmem : r = i1 ∨ r = i2 ∨ r = i3 ∨ r = i4 := by
            simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hr; tauto
          simp [hmem, Fintype.sum_bool, ProbDist.bernoulli]
        rw [Finset.prod_congr rfl hS4, Finset.prod_const, hcard4]
      · simp only [hd, false_and, ↓reduceIte, Finset.sum_const_zero]
        positivity
    calc _ ≤ ∑ _i1 : Fin m, ∑ _i2 : Fin m, ∑ _i3 : Fin m, ∑ _i4 : Fin m, p ^ 4 :=
          Finset.sum_le_sum fun i1 _ => Finset.sum_le_sum fun i2 _ =>
            Finset.sum_le_sum fun i3 _ => Finset.sum_le_sum fun i4 _ => hterm i1 i2 i3 i4
      _ = ((m : ℝ) * p) ^ 4 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Pointwise: for wt(e) ≥ 4, 1 ≤ wt(e) ≤ wt(e)*(wt(e)-1)*(wt(e)-2)*(wt(e)-3)
  have hpt : ∀ e : Fin m → Bool,
      (∑ i1 : Fin m, ∑ i2 : Fin m, ∑ i3 : Fin m, ∑ i4 : Fin m,
        if dist4 i1 i2 i3 i4 ∧ e i1 = true ∧ e i2 = true ∧ e i3 = true ∧ e i4 = true
        then (1 : ℝ) else 0) ≥
      if 4 ≤ PassiveOTProtocol.hammingWt e then (PassiveOTProtocol.hammingWt e : ℝ) else 0 := by
    intro e
    by_cases hw : 4 ≤ PassiveOTProtocol.hammingWt e
    · rw [if_pos hw]
      set S := Finset.univ.filter (fun i : Fin m => e i = true)
      have hS4 : 4 ≤ S.card := hw
      -- For each i1 ∈ S, there are at least 3 choices for i2 ∈ S \ {i1}, 2 for i3, 1 for i4
      have hge : (S.card : ℝ) ≤
          ∑ i1 ∈ S, ∑ i2 : Fin m, ∑ i3 : Fin m, ∑ i4 : Fin m,
            if dist4 i1 i2 i3 i4 ∧ e i1 = true ∧ e i2 = true ∧ e i3 = true ∧ e i4 = true
            then (1 : ℝ) else 0 := by
        calc (S.card : ℝ) = ∑ _i1 ∈ S, (1 : ℝ) := by simp
          _ ≤ _ := by
            refine Finset.sum_le_sum fun i1 hi1 => ?_
            have hcard1 : 3 ≤ (S.erase i1).card := by
              rw [Finset.card_erase_of_mem hi1]; omega
            obtain ⟨i2, hi2⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase i1).card)
            have hcard2 : 2 ≤ ((S.erase i1).erase i2).card := by
              rw [Finset.card_erase_of_mem hi2]; omega
            obtain ⟨i3, hi3⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase i1).erase i2).card)
            have hcard3 : 1 ≤ (((S.erase i1).erase i2).erase i3).card := by
              rw [Finset.card_erase_of_mem hi3]; omega
            obtain ⟨i4, hi4⟩ := Finset.card_pos.mp (by omega : 0 < (((S.erase i1).erase i2).erase i3).card)
            have h1e : e i1 = true := (Finset.mem_filter.mp hi1).2
            have h2e : e i2 = true := (Finset.mem_filter.mp (Finset.mem_erase.mp hi2).2).2
            have h3e : e i3 = true := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi3).2).2).2
            have h4e : e i4 = true := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi4).2).2).2).2
            have hd4 : dist4 i1 i2 i3 i4 := by
              have h21 : i2 ≠ i1 := (Finset.mem_erase.mp hi2).1
              have h32 : i3 ≠ i2 := (Finset.mem_erase.mp hi3).1
              have h31 : i3 ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi3).2).1
              have h43 : i4 ≠ i3 := (Finset.mem_erase.mp hi4).1
              have h42 : i4 ≠ i2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi4).2).1
              have h41 : i4 ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi4).2).2).1
              exact ⟨h21.symm, h31.symm, h41.symm, h32.symm, h42.symm, h43.symm⟩
            have hterm1 : (1 : ℝ) ≤
                ∑ i4' : Fin m, if dist4 i1 i2 i3 i4' ∧ e i1 = true ∧ e i2 = true ∧ e i3 = true ∧ e i4' = true
                then (1 : ℝ) else 0 := by
              have hle := Finset.single_le_sum
                (f := fun i4' : Fin m => if dist4 i1 i2 i3 i4' ∧ e i1 = true ∧ e i2 = true ∧ e i3 = true ∧ e i4' = true then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i4)
              rwa [if_pos ⟨hd4, h1e, h2e, h3e, h4e⟩] at hle
            have hterm2 : (1 : ℝ) ≤
                ∑ i3' : Fin m, ∑ i4' : Fin m,
                  if dist4 i1 i2 i3' i4' ∧ e i1 = true ∧ e i2 = true ∧ e i3' = true ∧ e i4' = true
                  then (1 : ℝ) else 0 :=
              le_trans hterm1 (Finset.single_le_sum
                (f := fun i3' : Fin m => ∑ i4' : Fin m, if dist4 i1 i2 i3' i4' ∧ e i1 = true ∧ e i2 = true ∧ e i3' = true ∧ e i4' = true then (1 : ℝ) else 0)
                (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i3))
            exact le_trans hterm2 (Finset.single_le_sum
              (f := fun i2' : Fin m => ∑ i3' : Fin m, ∑ i4' : Fin m, if dist4 i1 i2' i3' i4' ∧ e i1 = true ∧ e i2' = true ∧ e i3' = true ∧ e i4' = true then (1 : ℝ) else 0)
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
              (Finset.mem_univ i2))
      exact le_trans hge (Finset.sum_le_univ_sum_of_nonneg fun _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    · rw [if_neg hw]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  constructor
  · refine le_trans ?_ h4_exp
    refine Finset.sum_le_sum fun e _ => ?_
    have h := hpt e
    by_cases hw : 4 ≤ PassiveOTProtocol.hammingWt e
    · rw [if_pos hw] at h ⊢
      have h1 : (1 : ℝ) ≤ (PassiveOTProtocol.hammingWt e : ℝ) := by
        have : (4 : ℝ) ≤ (PassiveOTProtocol.hammingWt e : ℝ) := by exact_mod_cast hw
        linarith
      calc Q.pmf e = Q.pmf e * 1 := (mul_one _).symm
        _ ≤ Q.pmf e * _ := mul_le_mul_of_nonneg_left (le_trans h1 h) (Q.nonneg e)
    · rw [if_neg hw] at h ⊢
      exact mul_nonneg (Q.nonneg e) h
  · refine le_trans ?_ h4_exp
    refine Finset.sum_le_sum fun e _ => ?_
    have h := hpt e
    by_cases hw : 4 ≤ PassiveOTProtocol.hammingWt e
    · rw [if_pos hw] at h ⊢
      exact mul_le_mul_of_nonneg_left h (Q.nonneg e)
    · rw [if_neg hw] at h ⊢
      exact mul_nonneg (Q.nonneg e) h

/-- Grouping/Jensen upper bound for `negPLogP`: for any finite set `S` and nonneg weights `w`,
    with `W = ∑ a ∈ S, w a`, `∑ a ∈ S, negPLogP (w a) ≤ negPLogP W + W * log2 S.card`. -/
lemma sum_negPLogP_le {α : Type*} [DecidableEq α] (S : Finset α) (w : α → ℝ)
    (hw : ∀ a ∈ S, 0 ≤ w a) :
    ∑ a ∈ S, negPLogP (w a) ≤ negPLogP (∑ a ∈ S, w a) + (∑ a ∈ S, w a) * log2 (S.card : ℝ) := by
  set W := ∑ a ∈ S, w a
  have hW0 : 0 ≤ W := Finset.sum_nonneg hw
  by_cases hW : W = 0
  · have hwa0 : ∀ a ∈ S, w a = 0 := fun a ha =>
      le_antisymm (by have := Finset.single_le_sum hw ha; linarith) (hw a ha)
    have hsum0 : ∑ a ∈ S, negPLogP (w a) = 0 :=
      Finset.sum_eq_zero fun a ha => by simp [hwa0 a ha, negPLogP]
    rw [hsum0, hW]; simp [negPLogP]
  · have hWpos : 0 < W := lt_of_le_of_ne hW0 (Ne.symm hW)
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    let Q : ProbDist { a // a ∈ S } :=
      { pmf := fun x => w x.1 / W
        nonneg := fun x => div_nonneg (hw x.1 x.2) (le_of_lt hWpos)
        sum_one := by
          rw [← Finset.sum_div, Finset.univ_eq_attach, Finset.sum_attach S w]
          exact div_self (ne_of_gt hWpos) }
    haveI : Nonempty { a // a ∈ S } := by
      obtain ⟨a, ha, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hW
      exact ⟨⟨a, ha⟩⟩
    have hQle : shannonEntropy Q ≤ log2 (S.card : ℝ) := by
      have h := shannonEntropy_le_log2_card Q
      rwa [Fintype.card_coe] at h
    have hsplit : W * shannonEntropy Q = (∑ a ∈ S, negPLogP (w a)) - negPLogP W := by
      unfold shannonEntropy
      rw [Finset.mul_sum, Finset.univ_eq_attach]
      have hterm : ∀ x : { a // a ∈ S },
          W * negPLogP (Q.pmf x) = negPLogP (w x.1) + w x.1 * log2 W := by
        intro x
        by_cases hx0 : w x.1 ≤ 0
        · have hx : w x.1 = 0 := le_antisymm hx0 (hw x.1 x.2)
          simp [Q, hx, negPLogP]
        · have hxpos : 0 < w x.1 := lt_of_not_ge hx0
          unfold negPLogP log2 Q; dsimp only
          rw [if_neg (not_le.mpr (div_pos hxpos hWpos)), if_neg (not_le.mpr hxpos),
              Real.log_div (ne_of_gt hxpos) (ne_of_gt hWpos)]
          field_simp [ne_of_gt hWpos, hlog2]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [Finset.sum_attach S (fun a => negPLogP (w a)), Finset.sum_attach S w]
      have hnW : negPLogP W = -W * log2 W := by unfold negPLogP; rw [if_neg (not_le.mpr hWpos)]
      rw [hnW]; dsimp only [W]; ring
    nlinarith

/-- Helper: `negPLogP u ≤ u * log2 (1 / u)` for `u ∈ [0, 1]`, and `negPLogP u ≤ (1 - u) / ln 2`?
    Actually for `u ∈ (0, 1]`, `negPLogP u = u * log2 (1 / u)`. Also `negPLogP (1 - v) ≤ 2 * v / ln 2`
    for `v ∈ [0, 1/2]`. -/
lemma negPLogP_one_sub_le {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2) :
    negPLogP (1 - v) ≤ 2 * v / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1mv : 0 < 1 - v := by linarith
  unfold negPLogP log2
  rw [if_neg (not_le.mpr h1mv)]
  have hln : -Real.log (1 - v) ≤ 2 * v := by
    have h := Real.log_le_sub_one_of_pos (div_pos one_pos h1mv)
    rw [one_div, Real.log_inv] at h
    have hdiv : (1 - v)⁻¹ - 1 ≤ 2 * v := by
      have : (1 - v)⁻¹ - 1 = v / (1 - v) := by field_simp [ne_of_gt h1mv]; ring
      rw [this, div_le_iff₀ h1mv]; nlinarith
    linarith
  have hmul : -(1 - v) * Real.log (1 - v) ≤ 2 * v := by nlinarith
  have := div_le_div_of_nonneg_right hmul (le_of_lt hlog2_pos)
  linarith [mul_div_assoc (-(1 - v)) (Real.log (1 - v)) (Real.log 2)]

/-- Helper: for `u ≥ 64`, `log2 u ≤ Real.sqrt u`. -/
lemma log2_le_sqrt_of_ge_64 {u : ℝ} (hu : 64 ≤ u) : log2 u ≤ Real.sqrt u := by
  have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hu_pos : 0 < u := by linarith
  have hsqrt_ge8 : (8 : ℝ) ≤ Real.sqrt u := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_le_sqrt (by linarith)
  -- ln u = 4 ln(u^{1/4}) ≤ 4 (u^{1/4} - 1) ≤ 4 u^{1/4}; since u^{1/4} ≤ sqrt u / sqrt 8? Even simpler:
  -- ln(u) = 2 ln(sqrt u) = 2 ln(sqrt u / 8) + 2 ln 8 ≤ 2 (sqrt u / 8 - 1) + 6 ln 2 = sqrt u / 4 - 2 + 6 ln 2
  have hln : Real.log u ≤ Real.sqrt u / 4 - 2 + 6 * Real.log 2 := by
    have h1 : u = (Real.sqrt u / 8) ^ 2 * 64 := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hu_pos)]; ring
    have hln1 : Real.log u = Real.log ((Real.sqrt u / 8) ^ 2 * 64) := congrArg Real.log h1
    rw [hln1, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    have h64 : Real.log 64 = 6 * Real.log 2 := by
      have : (64 : ℝ) = 2 ^ (6 : ℕ) := by norm_num
      rw [this, Real.log_pow]; push_cast; ring
    have hle := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr hu_pos) (by norm_num : (0 : ℝ) < 8))
    push_cast; rw [h64]; linarith
  unfold log2
  rw [div_le_iff₀ hlog2_pos]
  nlinarith

/-- `negPLogP` is monotone increasing on `[0, 1/4]` (since `1/4 < 1/e`). -/
lemma negPLogP_mono_Icc {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv4 : v ≤ 1 / 4) :
    negPLogP u ≤ negPLogP v := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hmono : MonotoneOn negPLogP (Set.Icc 0 (1 / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4)) ?_ ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ => -t * Real.log t / Real.log 2) (Set.Icc 0 (1 / 4)) :=
        ((Real.continuous_mul_log.neg).div_const (Real.log 2)).continuousOn.congr
          (fun t _ => by simp only [Pi.neg_apply]; ring)
      refine hcont.congr fun t ht => ?_
      by_cases ht0 : t = 0
      · subst ht0; simp [negPLogP]
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        unfold negPLogP log2; rw [if_neg (not_le.mpr htpos)]; ring
    · intro t ht; rw [interior_Icc] at ht
      have heq : ∀ᶠ s in nhds t, negPLogP s = -(s * Real.log s) / Real.log 2 := by
        filter_upwards [Ioi_mem_nhds ht.1] with s hs
        unfold negPLogP log2; rw [if_neg (not_le.mpr hs)]; ring
      have hd := ((Real.hasDerivAt_mul_log (ne_of_gt ht.1)).neg.div_const (Real.log 2)).congr_of_eventuallyEq heq
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have heq : ∀ᶠ s in nhds t, negPLogP s = -(s * Real.log s) / Real.log 2 := by
        filter_upwards [Ioi_mem_nhds ht.1] with s hs
        unfold negPLogP log2; rw [if_neg (not_le.mpr hs)]; ring
      have hd := ((Real.hasDerivAt_mul_log (ne_of_gt ht.1)).neg.div_const (Real.log 2)).congr_of_eventuallyEq heq
      rw [hd.deriv]
      have hln_le : Real.log t ≤ -1 := by
        have h1 : Real.log t ≤ Real.log (1 / 4) := Real.log_le_log ht.1 (le_of_lt ht.2)
        have h2 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
          have : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) := by norm_num
          rw [this, Real.log_zpow]; push_cast; ring
        linarith
      exact div_nonneg (by linarith) (le_of_lt hlog2_pos)
  exact hmono ⟨hu0, by linarith⟩ ⟨by linarith, hv4⟩ huv

set_option maxHeartbeats 1600000 in
/-- **Theorem 2 (Upper Bound on Deficit, Achieved at Optimal Dyadic `k`)**:
    There exists a universal constant `C > 0` such that for all `p ∈ (0, 2^{-64}]`,
    there exists `k ≥ 1` with `h(p) - R_{2^k}^{SW}(p) ≤ ½ p log₂(log₂(1/p)) + C p`. -/
theorem polar_deficit_upper_bound :
    ∃ C : ℝ, ∀ {p : ℝ} (hp0 : 0 < p) (hp64 : p ≤ (2 : ℝ) ^ (-64 : ℤ)),
      ∃ k : ℕ, 1 ≤ k ∧
        binaryEntropy p - R_SW k p (le_of_lt hp0) (lt_of_le_of_lt hp64 (by norm_num)) ≤
        (1 / 2 : ℝ) * p * log2 (log2 (1 / p)) + C * p := by
  refine ⟨100, ?_⟩
  intro p hp0 hp64
  have hp0' : 0 ≤ p := le_of_lt hp0
  have hp1 : p < 1 := lt_of_le_of_lt hp64 (by norm_num)
  have hp1' : p ≤ 1 := le_of_lt hp1
  have hp4 : p ≤ 1 / 4 := le_trans hp64 (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (0.6932 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  set Lp : ℝ := log2 (1 / p)
  have hLp64 : (64 : ℝ) ≤ Lp := by
    dsimp only [Lp]; unfold log2; rw [le_div_iff₀ hlog2_pos]
    have h1 : (2 : ℝ) ^ (64 : ℕ) ≤ 1 / p := by
      rw [le_div_iff₀ hp0]
      have h2 : (2 : ℝ) ^ (64 : ℕ) * (2 : ℝ) ^ (-64 : ℤ) = 1 := by norm_num
      nlinarith
    have hlog := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at hlog; push_cast at hlog; linarith
  have hLp_pos : 0 < Lp := by linarith
  have hsqrt_ge8 : (8 : ℝ) ≤ Real.sqrt Lp := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt Lp := by linarith
  -- Choose k = floor(log2(1 / (p * sqrt Lp)))
  set target : ℝ := log2 (1 / (p * Real.sqrt Lp))
  have htarget_eq : target = Lp - (1 / 2 : ℝ) * log2 Lp := by
    dsimp only [target]; unfold log2
    rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt hp0) (ne_of_gt hsqrt_pos),
        Real.log_sqrt (le_of_lt hLp_pos)]
    have hLp_eq : Lp = -Real.log p / Real.log 2 := by dsimp only [Lp]; unfold log2; rw [one_div, Real.log_inv]
    rw [hLp_eq]; ring
  have hlogLp_le : log2 Lp ≤ Real.sqrt Lp := log2_le_sqrt_of_ge_64 hLp64
  have hsqrt_le_Lp : Real.sqrt Lp ≤ Lp / 8 := by
    have : Real.sqrt Lp * Real.sqrt Lp = Lp := Real.mul_self_sqrt (le_of_lt hLp_pos)
    nlinarith
  have htarget_ge : (4 : ℝ) ≤ target := by linarith
  set k : ℕ := Nat.floor target
  have hk_ge4 : 4 ≤ k := Nat.le_floor (by exact_mod_cast htarget_ge)
  have hk_ge2 : 2 ≤ k := by omega
  have hk_ge1 : 1 ≤ k := by omega
  have hk_le_target : (k : ℝ) ≤ target := Nat.floor_le (by linarith)
  have htarget_lt_k1 : target < (k : ℝ) + 1 := Nat.lt_floor_add_one target
  have hk_le_Lp : (k : ℝ) ≤ Lp := by
    have hlogLp_nn : 0 ≤ log2 Lp := by
      unfold log2; exact div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hlog2_pos)
    linarith
  refine ⟨k, hk_ge1, ?_⟩
  set m : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hm_pos : 0 < m := by positivity
  have hm_ge16 : (16 : ℝ) ≤ m := by
    have : 16 ≤ 2 ^ k := calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_ge4
    dsimp only [m]; exact_mod_cast this
  set x : ℝ := m * p
  have hx_pos : 0 < x := mul_pos hm_pos hp0
  -- 1 / (2 * sqrt Lp) ≤ x ≤ 1 / sqrt Lp
  have hx_bounds : 1 / (2 * Real.sqrt Lp) ≤ x ∧ x ≤ 1 / Real.sqrt Lp := by
    have h2pow : (2 : ℝ) ^ target = 1 / (p * Real.sqrt Lp) := by
      dsimp only [target]; unfold log2
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : Real.log 2 * (Real.log (1 / (p * Real.sqrt Lp)) / Real.log 2) =
          Real.log (1 / (p * Real.sqrt Lp)) := by field_simp [ne_of_gt hlog2_pos]
      rw [this, Real.exp_log (div_pos one_pos (mul_pos hp0 hsqrt_pos))]
    have hm_eq : m = (2 : ℝ) ^ (k : ℝ) := by dsimp only [m]; rw [Real.rpow_natCast]; norm_cast
    constructor
    · have h1 : (2 : ℝ) ^ target ≤ (2 : ℝ) ^ ((k : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt htarget_lt_k1)
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, ← hm_eq, h2pow] at h1
      rw [div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt Lp)]
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (mul_pos hp0 hsqrt_pos))
      rw [mul_div_cancel₀ _ (ne_of_gt (mul_pos hp0 hsqrt_pos))] at h2
      dsimp only [x]; linarith
    · have h1 : (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ target :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le_target
      rw [← hm_eq, h2pow] at h1
      rw [le_div_iff₀ hsqrt_pos]
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (mul_pos hp0 hsqrt_pos))
      rw [mul_div_cancel₀ _ (ne_of_gt (mul_pos hp0 hsqrt_pos))] at h2
      dsimp only [x]; linarith
  have hx_le8 : x ≤ 1 / 8 := by
    have : 1 / Real.sqrt Lp ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hsqrt_ge8
    linarith [hx_bounds.2]
  have hx2_Lp : x ^ 2 * Lp ≤ 1 := by
    have h1 : x ^ 2 ≤ (1 / Real.sqrt Lp) ^ 2 := sq_le_sq' (by linarith) hx_bounds.2
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hLp_pos)] at h1
    have := mul_le_mul_of_nonneg_right h1 (le_of_lt hLp_pos)
    rwa [one_div_mul_cancel (ne_of_gt hLp_pos)] at this
  have hlog_inv_x : log2 (1 / x) ≤ (1 / 2 : ℝ) * log2 Lp + 1 := by
    have h1 : 1 / x ≤ 2 * Real.sqrt Lp := by
      rw [div_le_iff₀ hx_pos]
      have := (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt Lp)).mp hx_bounds.1
      linarith
    unfold log2
    have h2 := div_le_div_of_nonneg_right (Real.log_le_log (div_pos one_pos hx_pos) h1) (le_of_lt hlog2_pos)
    rw [Real.log_mul (by norm_num) (ne_of_gt hsqrt_pos), Real.log_sqrt (le_of_lt hLp_pos)] at h2
    have hsimp : (Real.log 2 + Real.log Lp / 2) / Real.log 2 = 1 + (1 / 2) * (Real.log Lp / Real.log 2) := by
      rw [add_div, div_self (ne_of_gt hlog2_pos)]; ring
    linarith
  -- Pr(E = 0^m) = (1 - p)^m ≥ 1 - x ≥ 7/8, so Pr(E ∈ C_t) ≥ 7/8 for all t
  have hzero_ge : 1 - x ≤ (PassiveOTProtocol.iidBernoulli p hp0' hp1' (2 ^ k)).pmf (fun _ => false) := by
    unfold PassiveOTProtocol.iidBernoulli
    simp only [ProbDist.bernoulli, Bool.false_eq_true, ↓reduceIte, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    -- Bernoulli's inequality: 1 - m p ≤ (1 - p)^m
    have hbern : ∀ n : ℕ, 1 - (n : ℝ) * p ≤ (1 - p) ^ n := by
      intro n; induction n with
      | zero => simp
      | succ r ih => rw [pow_succ]; push_cast; nlinarith [sq_nonneg p]
    exact hbern (2 ^ k)
  have hsub_ge : ∀ t : ℕ, 1 - x ≤ polarSubspaceProb k p hp0' hp1' t := by
    intro t
    unfold polarSubspaceProb
    have hle := Finset.single_le_sum
      (f := fun e : Fin (2 ^ k) → Bool =>
        if inPolarSubspace t e = true then (PassiveOTProtocol.iidBernoulli p hp0' hp1' (2 ^ k)).pmf e else 0)
      (fun e _ => by split_ifs; exact (PassiveOTProtocol.iidBernoulli _ _ _ _).nonneg e; exact le_rfl)
      (Finset.mem_univ (fun _ : Fin (2 ^ k) => false))
    rw [if_pos (inPolarSubspace_zero_vec t)] at hle
    linarith
  -- Every hit probability p_{t+1} ≤ x ≤ 1/8 ≤ 1/2, so L_stop = 2^k - 1!
  have hhit_le_x : ∀ t : ℕ, polarHitProb k p hp0' hp1 t ≤ x := by
    intro t
    have hPpos : 0 < polarSubspaceProb k p hp0' hp1' t := polarSubspaceProb_pos k hp0' hp1 t
    have h0_le : 1 - x ≤ (polarCondDist k p hp0' hp1 t).pmf (fun _ => false) := by
      unfold polarCondDist; dsimp only
      rw [if_pos (inPolarSubspace_zero_vec t)]
      have hP_le1 : polarSubspaceProb k p hp0' hp1' t ≤ 1 := by
        calc polarSubspaceProb k p hp0' hp1' t
            ≤ ∑ e : Fin (2 ^ k) → Bool, (PassiveOTProtocol.iidBernoulli p hp0' hp1' (2 ^ k)).pmf e :=
              Finset.sum_le_sum fun e _ => by split_ifs; exact le_rfl; exact (PassiveOTProtocol.iidBernoulli _ _ _ _).nonneg e
          _ = 1 := (PassiveOTProtocol.iidBernoulli _ _ _ _).sum_one
      have h1 : (PassiveOTProtocol.iidBernoulli p hp0' hp1' (2 ^ k)).pmf (fun _ => false) ≤
          (PassiveOTProtocol.iidBernoulli p hp0' hp1' (2 ^ k)).pmf (fun _ => false) /
            polarSubspaceProb k p hp0' hp1' t :=
        (le_div_iff₀ hPpos).mpr (mul_le_of_le_one_right ((PassiveOTProtocol.iidBernoulli _ _ _ _).nonneg _) hP_le1)
      linarith
    have hsum_le : polarHitProb k p hp0' hp1 t + (polarCondDist k p hp0' hp1 t).pmf (fun _ => false) ≤ 1 := by
      rw [← (polarCondDist k p hp0' hp1 t).sum_one,
          ← Finset.add_sum_erase Finset.univ (polarCondDist k p hp0' hp1 t).pmf (Finset.mem_univ (fun _ => false))]
      unfold polarHitProb
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ => false))]
      simp only [polarParity_zero_vec, Bool.false_eq_true, ↓reduceIte, zero_add]
      have h1 : (∑ e ∈ Finset.univ.erase (fun _ => false),
          if polarParity t e = true then (polarCondDist k p hp0' hp1 t).pmf e else 0) ≤
          ∑ e ∈ Finset.univ.erase (fun _ => false), (polarCondDist k p hp0' hp1 t).pmf e :=
        Finset.sum_le_sum fun e _ => by split_ifs; exact le_rfl; exact (polarCondDist k p hp0' hp1 t).nonneg e
      linarith
    linarith
  have hL_eq : polarLStop k p hp0' hp1 = 2 ^ k - 1 := by
    unfold polarLStop
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun L hL => ?_
      have hLt : L < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hL).1
      change L ≤ 2 ^ k - 1; omega
    · have hmem : 2 ^ k - 1 ∈ (Finset.range (2 ^ k)).filter
          (fun L => ∀ i < L, polarHitProb k p hp0' hp1 i ≤ 1 / 2) := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, fun i _ => by linarith [hhit_le_x i]⟩
        have hpos : 0 < 2 ^ k := by positivity
        omega
      exact Finset.le_sup (f := id) hmem
  -- Survival factor S_t ∈ [0, 1] and S_t ≤ Pr(E ∈ C_t)
  have hS_bounds : ∀ t : ℕ, 0 ≤ polarSurvival k p hp0' hp1 t ∧
      polarSurvival k p hp0' hp1 t ≤ polarSubspaceProb k p hp0' hp1' t := by
    intro t
    induction t with
    | zero =>
      simp only [polarSurvival, Finset.range_zero, Finset.prod_empty]
      have h0 : polarSubspaceProb k p hp0' hp1' 0 = 1 := by
        unfold polarSubspaceProb; simp [inPolarSubspace_zero, (PassiveOTProtocol.iidBernoulli _ _ _ _).sum_one]
      rw [h0]; exact ⟨zero_le_one, le_rfl⟩
    | succ n ih =>
      have hS_succ : polarSurvival k p hp0' hp1 (n + 1) =
          polarSurvival k p hp0' hp1 n * (1 - 2 * polarHitProb k p hp0' hp1 n) := by
        unfold polarSurvival; rw [Finset.prod_range_succ]
      have hP_succ : polarSubspaceProb k p hp0' hp1' (n + 1) =
          polarSubspaceProb k p hp0' hp1' n * (1 - polarHitProb k p hp0' hp1 n) := by
        have hPpos := polarSubspaceProb_pos k hp0' hp1 n
        have hsplit : polarSubspaceProb k p hp0' hp1' (n + 1) +
            polarSubspaceProb k p hp0' hp1' n * polarHitProb k p hp0' hp1 n =
            polarSubspaceProb k p hp0' hp1' n := by
          unfold polarHitProb polarCondDist; dsimp only
          rw [Finset.mul_sum]
          have hterm_eq : (∑ e : Fin (2 ^ k) → Bool,
              polarSubspaceProb k p hp0' hp1' n *
                (if polarParity n e = true then
                  if inPolarSubspace n e = true then
                    (PassiveOTProtocol.iidBernoulli p hp0' hp1' (2 ^ k)).pmf e /
                      polarSubspaceProb k p hp0' hp1' n
                  else 0 else 0)) =
              ∑ e : Fin (2 ^ k) → Bool,
                if polarParity n e = true ∧ inPolarSubspace n e = true then
                  (PassiveOTProtocol.iidBernoulli p hp0' hp1' (2 ^ k)).pmf e else 0 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases hsub : inPolarSubspace n e = true <;> by_cases hpar : polarParity n e = true <;>
              simp [hsub, hpar, mul_div_cancel₀ _ (ne_of_gt hPpos)]
          rw [hterm_eq]
          unfold polarSubspaceProb
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [inPolarSubspace_succ]
          by_cases hsub : inPolarSubspace n e = true
          · cases hpar : polarParity n e <;> simp [hsub, hpar]
          · simp [hsub]
        linarith
      have hpt0 : 0 ≤ polarHitProb k p hp0' hp1 n :=
        Finset.sum_nonneg fun e _ => by split_ifs; exact (polarCondDist k p hp0' hp1 n).nonneg e; exact le_rfl
      have hpt_le : polarHitProb k p hp0' hp1 n ≤ 1 / 8 := le_trans (hhit_le_x n) hx_le8
      rw [hS_succ, hP_succ]
      exact ⟨mul_nonneg ih.1 (by linarith), by nlinarith⟩
  have hS_le1 : ∀ t : ℕ, polarSurvival k p hp0' hp1 t ≤ 1 := fun t => by
    have hP_le1 : polarSubspaceProb k p hp0' hp1' t ≤ 1 := by
      calc polarSubspaceProb k p hp0' hp1' t
          ≤ ∑ e : Fin (2 ^ k) → Bool, (PassiveOTProtocol.iidBernoulli p hp0' hp1' (2 ^ k)).pmf e :=
            Finset.sum_le_sum fun e _ => by split_ifs; exact le_rfl; exact (PassiveOTProtocol.iidBernoulli _ _ _ _).nonneg e
        _ = 1 := (PassiveOTProtocol.iidBernoulli _ _ _ _).sum_one
    exact le_trans (hS_bounds t).2 hP_le1
  -- Common bound on m * log2(1/(1-p)) ≤ 2 * x / ln 2 ≤ 3 * x
  have hm_log1mp : m * log2 (1 / (1 - p)) ≤ 3 * x := by
    have h1mp : 0 < 1 - p := by linarith
    have hln : Real.log (1 / (1 - p)) ≤ 2 * p := by
      have h := Real.log_le_sub_one_of_pos (div_pos one_pos h1mp)
      have h2 : 1 / (1 - p) - 1 ≤ 2 * p := by
        have : 1 / (1 - p) - 1 = p / (1 - p) := by field_simp [ne_of_gt h1mp]; ring
        rw [this, div_le_iff₀ h1mp]; nlinarith
      linarith
    have hlog : log2 (1 / (1 - p)) ≤ 3 * p := by
      unfold log2; rw [div_le_iff₀ hlog2_pos]; nlinarith
    have := mul_le_mul_of_nonneg_left hlog (le_of_lt hm_pos)
    dsimp only [x]; linarith
  -- Common bound: log2((1-p)/p) ≤ Lp
  have hlog_odds_le : log2 ((1 - p) / p) ≤ Lp := by
    dsimp only [Lp]; unfold log2
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos (by linarith) hp0) (div_le_div_of_nonneg_right (by linarith) hp0'))
      (le_of_lt hlog2_pos)
  -- Common bound: log2(Pr(C_t)) ≤ 0
  have hlog_sub_le0 : ∀ t : ℕ, log2 (polarSubspaceProb k p hp0' hp1' t) ≤ 0 := fun t => by
    unfold log2
    have hPpos := polarSubspaceProb_pos k hp0' hp1 t
    have hP_le1 : polarSubspaceProb k p hp0' hp1' t ≤ 1 := by
      calc polarSubspaceProb k p hp0' hp1' t
          ≤ ∑ e : Fin (2 ^ k) → Bool, (PassiveOTProtocol.iidBernoulli p hp0' hp1' (2 ^ k)).pmf e :=
            Finset.sum_le_sum fun e _ => by split_ifs; exact le_rfl; exact (PassiveOTProtocol.iidBernoulli _ _ _ _).nonneg e
        _ = 1 := (PassiveOTProtocol.iidBernoulli _ _ _ _).sum_one
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (le_of_lt hPpos) hP_le1) (le_of_lt hlog2_pos)
  -- Bound on H_{t, 0} for t ≥ 1: H_{t, 0} ≤ 2 x² Lp + 3 x ≤ 3
  have hH0_le : ∀ t : ℕ, 1 ≤ t → polarH0 k p hp0' hp1 t ≤ 3 := by
    intro t ht1
    rw [polarH0_eq_expected_wt k hp0 hp1 t]
    have hE_le : (∑ e : Fin (2 ^ k) → Bool, (polarCondDist k p hp0' hp1 t).pmf e *
        (PassiveOTProtocol.hammingWt e : ℝ)) ≤ 2 * x ^ 2 := by
      have hPge : (1 / 2 : ℝ) ≤ polarSubspaceProb k p hp0' hp1' t := by linarith [hsub_ge t]
      have hPpos : 0 < polarSubspaceProb k p hp0' hp1' t := by linarith
      have hnum : (∑ e : Fin (2 ^ k) → Bool,
          (if inPolarSubspace t e = true then
            (PassiveOTProtocol.iidBernoulli p hp0' hp1' (2 ^ k)).pmf e * (PassiveOTProtocol.hammingWt e : ℝ)
          else 0)) ≤ x ^ 2 := by
        refine le_trans ?_ (iidBernoulli_wt_ge2_bounds (2 ^ k) hp0' hp1').2
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases hsub : inPolarSubspace t e = true
        · rw [if_pos hsub]
          by_cases hw2 : 2 ≤ PassiveOTProtocol.hammingWt e
          · rw [if_pos hw2]
          · have heven : Even (PassiveOTProtocol.hammingWt e) := by
              have h0 := (inPolarSubspace_iff.mp hsub) 0 (by omega)
              rw [polarParity_zero_eq_odd] at h0
              exact Nat.not_odd_iff_even.mp (by simpa using h0)
            rcases heven with ⟨q, hq⟩
            have hwt0 : PassiveOTProtocol.hammingWt e = 0 := by omega
            simp [hwt0]
        · rw [if_neg hsub]
          split_ifs
          · exact mul_nonneg ((PassiveOTProtocol.iidBernoulli _ _ _ _).nonneg e) (Nat.cast_nonneg _)
          · exact le_rfl
      have hdiv_eq : (∑ e : Fin (2 ^ k) → Bool, (polarCondDist k p hp0' hp1 t).pmf e *
            (PassiveOTProtocol.hammingWt e : ℝ)) =
          (∑ e : Fin (2 ^ k) → Bool,
            if inPolarSubspace t e = true then
              (PassiveOTProtocol.iidBernoulli p hp0' hp1' (2 ^ k)).pmf e * (PassiveOTProtocol.hammingWt e : ℝ)
            else 0) / polarSubspaceProb k p hp0' hp1' t := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun e _ => ?_
        unfold polarCondDist; dsimp only; split_ifs <;> simp [div_mul_eq_mul_div]
      rw [hdiv_eq, div_le_iff₀ hPpos]; nlinarith
    have hE_nn : 0 ≤ ∑ e : Fin (2 ^ k) → Bool, (polarCondDist k p hp0' hp1 t).pmf e *
        (PassiveOTProtocol.hammingWt e : ℝ) :=
      Finset.sum_nonneg fun e _ => mul_nonneg ((polarCondDist k p hp0' hp1 t).nonneg e) (Nat.cast_nonneg _)
    have hlog_odds_nn : 0 ≤ log2 ((1 - p) / p) := by
      unfold log2; exact div_nonneg (Real.log_nonneg ((one_le_div hp0).mpr (by linarith))) (le_of_lt hlog2_pos)
    have h1 := mul_le_mul hE_le hlog_odds_le hlog_odds_nn (by positivity)
    linarith [hlog_sub_le0 t]
  -- Apply exact deficit identity at L = 2^k - 1
  have hid := polar_deficit_identity k hp0' hp1
  rw [hL_eq] at hid
  -- Split the sum over range (2^k - 1) into t = 0 and 1 ≤ t < 2^k - 1
  have hm_sub1_pos : 0 < 2 ^ k - 1 := by
    have h16 : 16 ≤ 2 ^ k := calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_ge4
    omega
  have hsum_split :
      (∑ t ∈ Finset.range (2 ^ k - 1),
        polarSurvival k p hp0' hp1 t *
          (binaryEntropy (polarHitProb k p hp0' hp1 t) +
            2 * polarHitProb k p hp0' hp1 t * polarH0 k p hp0' hp1 (t + 1))) =
      (binaryEntropy (polarHitProb k p hp0' hp1 0) +
        2 * polarHitProb k p hp0' hp1 0 * polarH0 k p hp0' hp1 1) +
      (∑ t ∈ Finset.Ico 1 (2 ^ k - 1), polarSurvival k p hp0' hp1 t * binaryEntropy (polarHitProb k p hp0' hp1 t)) +
      (∑ t ∈ Finset.Ico 1 (2 ^ k - 1),
        polarSurvival k p hp0' hp1 t * (2 * polarHitProb k p hp0' hp1 t * polarH0 k p hp0' hp1 (t + 1))) := by
    have hrange : Finset.range (2 ^ k - 1) = insert 0 (Finset.Ico 1 (2 ^ k - 1)) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    have hS0 : polarSurvival k p hp0' hp1 0 = 1 := by simp [polarSurvival]
    rw [hS0, one_mul]
    have hdist : (∑ t ∈ Finset.Ico 1 (2 ^ k - 1),
        polarSurvival k p hp0' hp1 t *
          (binaryEntropy (polarHitProb k p hp0' hp1 t) +
            2 * polarHitProb k p hp0' hp1 t * polarH0 k p hp0' hp1 (t + 1))) =
      (∑ t ∈ Finset.Ico 1 (2 ^ k - 1), polarSurvival k p hp0' hp1 t * binaryEntropy (polarHitProb k p hp0' hp1 t)) +
      (∑ t ∈ Finset.Ico 1 (2 ^ k - 1),
        polarSurvival k p hp0' hp1 t * (2 * polarHitProb k p hp0' hp1 t * polarH0 k p hp0' hp1 (t + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hdist]; ring
  -- Piece 1: h(p_1) + 2 p_1 H_{1,0} ≤ (1/2) x log2 Lp + 10 x
  have hpiece1 : binaryEntropy (polarHitProb k p hp0' hp1 0) +
      2 * polarHitProb k p hp0' hp1 0 * polarH0 k p hp0' hp1 1 ≤
      (1 / 2 : ℝ) * x * log2 Lp + 10 * x := by
    have hp1_nn : 0 ≤ polarHitProb k p hp0' hp1 0 :=
      Finset.sum_nonneg fun e _ => by split_ifs; exact (polarCondDist k p hp0' hp1 0).nonneg e; exact le_rfl
    have hp1_le : polarHitProb k p hp0' hp1 0 ≤ x := hhit_le_x 0
    have hh_le : binaryEntropy (polarHitProb k p hp0' hp1 0) ≤ binaryEntropy x :=
      binaryEntropy_mono_Icc ⟨hp1_nn, by linarith⟩ ⟨le_of_lt hx_pos, by linarith⟩ hp1_le
    have hhx : binaryEntropy x ≤ x * (log2 (1 / x) + 1 / Real.log 2) := by
      unfold binaryEntropy negPLogP log2
      rw [if_neg (not_le.mpr hx_pos), if_neg (not_le.mpr (by linarith : 0 < 1 - x)), one_div, Real.log_inv]
      have hln : -Real.log (1 - x) ≤ x / (1 - x) := by
        have h := Real.log_le_sub_one_of_pos (div_pos one_pos (by linarith : 0 < 1 - x))
        rw [one_div, Real.log_inv] at h
        have : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [ne_of_gt (by linarith : 0 < 1 - x)]; ring
        linarith
      have h1 : -(1 - x) * (Real.log (1 - x) / Real.log 2) ≤ x / Real.log 2 := by
        have hmul : (1 - x) * (-Real.log (1 - x)) ≤ x := by
          have := mul_le_mul_of_nonneg_left hln (by linarith : 0 ≤ 1 - x)
          rwa [mul_div_cancel₀ _ (ne_of_gt (by linarith : 0 < 1 - x))] at this
        have h1_eq : -(1 - x) * (Real.log (1 - x) / Real.log 2) =
            (1 - x) * (-Real.log (1 - x)) / Real.log 2 := by ring
        rw [h1_eq]
        exact div_le_div_of_nonneg_right hmul (le_of_lt hlog2_pos)
      have h2_eq : -x * (Real.log x / Real.log 2) = x * (-Real.log x / Real.log 2) := by ring
      have h3_eq : x * (-Real.log x / Real.log 2 + 1 / Real.log 2) =
          x * (-Real.log x / Real.log 2) + x / Real.log 2 := by ring
      linarith
    have hinv_log2 : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ hlog2_pos]; linarith
    have hH1 := hH0_le 1 le_rfl
    have hH1_nn : 0 ≤ polarH0 k p hp0' hp1 1 := shannonEntropy_nonneg _
    nlinarith
  -- Piece 2: ∑_{t=1}^{m-2} S_t * (2 p_{t+1} H_{t+1, 0}) ≤ 6 * x
  have hpiece2 : (∑ t ∈ Finset.Ico 1 (2 ^ k - 1),
      polarSurvival k p hp0' hp1 t * (2 * polarHitProb k p hp0' hp1 t * polarH0 k p hp0' hp1 (t + 1))) ≤
      6 * x := by
    have hstep_tele : ∀ t : ℕ,
        polarSubspaceProb k p hp0' hp1' t * polarHitProb k p hp0' hp1 t =
          polarSubspaceProb k p hp0' hp1' t - polarSubspaceProb k p hp0' hp1' (t + 1) := by
      intro t
      have hPpos := polarSubspaceProb_pos k hp0' hp1 t
      unfold polarHitProb polarCondDist; dsimp only
      rw [Finset.mul_sum]
      have hsub : (∑ e : Fin (2 ^ k) → Bool,
          polarSubspaceProb k p hp0' hp1' t *
            (if polarParity t e = true then
              if inPolarSubspace t e = true then
                (PassiveOTProtocol.iidBernoulli p hp0' hp1' (2 ^ k)).pmf e /
                  polarSubspaceProb k p hp0' hp1' t
              else 0 else 0)) +
        polarSubspaceProb k p hp0' hp1' (t + 1) =
        polarSubspaceProb k p hp0' hp1' t := by
        unfold polarSubspaceProb at hPpos ⊢
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [inPolarSubspace_succ]
        by_cases hsub : inPolarSubspace t e = true
        · cases hpar : polarParity t e <;> simp [hsub, hpar, mul_div_cancel₀ _ (ne_of_gt hPpos)]
        · simp [hsub]
      linarith
    have hsum_le : (∑ t ∈ Finset.Ico 1 (2 ^ k - 1),
        polarSurvival k p hp0' hp1 t * (2 * polarHitProb k p hp0' hp1 t * polarH0 k p hp0' hp1 (t + 1))) ≤
        6 * ∑ t ∈ Finset.Ico 1 (2 ^ k - 1),
          (polarSubspaceProb k p hp0' hp1' t - polarSubspaceProb k p hp0' hp1' (t + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht => ?_
      have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
      have hH := hH0_le (t + 1) (by omega)
      have hHnn : 0 ≤ polarH0 k p hp0' hp1 (t + 1) := shannonEntropy_nonneg _
      have hpt_nn : 0 ≤ polarHitProb k p hp0' hp1 t :=
        Finset.sum_nonneg fun e _ => by split_ifs; exact (polarCondDist k p hp0' hp1 t).nonneg e; exact le_rfl
      have hS := hS_bounds t
      calc polarSurvival k p hp0' hp1 t * (2 * polarHitProb k p hp0' hp1 t * polarH0 k p hp0' hp1 (t + 1))
          ≤ polarSubspaceProb k p hp0' hp1' t * (2 * polarHitProb k p hp0' hp1 t * 3) := by
            refine mul_le_mul hS.2 ?_ (by positivity) (le_of_lt (polarSubspaceProb_pos k hp0' hp1 t))
            exact mul_le_mul_of_nonneg_left hH (by linarith)
        _ = 6 * (polarSubspaceProb k p hp0' hp1' t * polarHitProb k p hp0' hp1 t) := by ring
        _ = 6 * (polarSubspaceProb k p hp0' hp1' t - polarSubspaceProb k p hp0' hp1' (t + 1)) := by rw [hstep_tele t]
    have htele_Ico : (∑ t ∈ Finset.Ico 1 (2 ^ k - 1),
        (polarSubspaceProb k p hp0' hp1' t - polarSubspaceProb k p hp0' hp1' (t + 1))) =
        polarSubspaceProb k p hp0' hp1' 1 - polarSubspaceProb k p hp0' hp1' (2 ^ k - 1) := by
      have h := Finset.sum_Ico_sub (f := fun t => -polarSubspaceProb k p hp0' hp1' t) (by omega : 1 ≤ 2 ^ k - 1)
      have hcongr : (∑ t ∈ Finset.Ico 1 (2 ^ k - 1),
          (polarSubspaceProb k p hp0' hp1' t - polarSubspaceProb k p hp0' hp1' (t + 1))) =
          ∑ t ∈ Finset.Ico 1 (2 ^ k - 1),
            (-polarSubspaceProb k p hp0' hp1' (t + 1) - -polarSubspaceProb k p hp0' hp1' t) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hcongr, h]; ring
    have hP1_le1 : polarSubspaceProb k p hp0' hp1' 1 ≤ 1 := by
      calc polarSubspaceProb k p hp0' hp1' 1
          ≤ ∑ e : Fin (2 ^ k) → Bool, (PassiveOTProtocol.iidBernoulli p hp0' hp1' (2 ^ k)).pmf e :=
            Finset.sum_le_sum fun e _ => by split_ifs; exact le_rfl; exact (PassiveOTProtocol.iidBernoulli _ _ _ _).nonneg e
        _ = 1 := (PassiveOTProtocol.iidBernoulli _ _ _ _).sum_one
    linarith [hsub_ge (2 ^ k - 1)]
  -- Piece 3: ∑_{t=1}^{m-2} S_t h(p_{t+1}) ≤ 25 * x
  have hpiece3 : (∑ t ∈ Finset.Ico 1 (2 ^ k - 1),
      polarSurvival k p hp0' hp1 t * binaryEntropy (polarHitProb k p hp0' hp1 t)) ≤ 25 * x := by
    -- Let q_t = Pr(E ∈ C_t, ⟨g_t, E⟩ = 1) = Pr(C_t) * p_{t+1} = Pr(C_t) - Pr(C_{t+1}).
    -- Since S_t ≤ Pr(C_t), ∑ S_t h(p_{t+1}) ≤ ∑ Pr(C_t) h(p_{t+1})
    --   = ∑ negPLogP(q_t) + negPLogP(Pr(C_{m-1})) - negPLogP(Pr(C_1)).
    set q : ℕ → ℝ := fun t => polarSubspaceProb k p hp0' hp1' t * polarHitProb k p hp0' hp1 t
    have hq_nn : ∀ t, 0 ≤ q t := fun t =>
      mul_nonneg (le_of_lt (polarSubspaceProb_pos k hp0' hp1 t))
        (Finset.sum_nonneg fun e _ => by split_ifs; exact (polarCondDist k p hp0' hp1 t).nonneg e; exact le_rfl)
    have hq_eq_sub : ∀ t, q t = polarSubspaceProb k p hp0' hp1' t - polarSubspaceProb k p hp0' hp1' (t + 1) := by
      intro t; dsimp only [q]
      have hPpos := polarSubspaceProb_pos k hp0' hp1 t
      unfold polarHitProb polarCondDist; dsimp only
      rw [Finset.mul_sum]
      have hsplit : (∑ e : Fin (2 ^ k) → Bool,
          polarSubspaceProb k p hp0' hp1' t *
            (if polarParity t e = true then
              if inPolarSubspace t e = true then
                (PassiveOTProtocol.iidBernoulli p hp0' hp1' (2 ^ k)).pmf e /
                  polarSubspaceProb k p hp0' hp1' t
              else 0 else 0)) +
        polarSubspaceProb k p hp0' hp1' (t + 1) =
        polarSubspaceProb k p hp0' hp1' t := by
        unfold polarSubspaceProb at hPpos ⊢
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [inPolarSubspace_succ]
        by_cases hsub : inPolarSubspace t e = true
        · cases hpar : polarParity t e <;> simp [hsub, hpar, mul_div_cancel₀ _ (ne_of_gt hPpos)]
        · simp [hsub]
      linarith
    have hchain_q : ∀ t, polarSubspaceProb k p hp0' hp1' t * binaryEntropy (polarHitProb k p hp0' hp1 t) =
        negPLogP (q t) + negPLogP (polarSubspaceProb k p hp0' hp1' (t + 1)) -
          negPLogP (polarSubspaceProb k p hp0' hp1' t) := by
      intro t
      have hPpos := polarSubspaceProb_pos k hp0' hp1 t
      have hP1pos := polarSubspaceProb_pos k hp0' hp1 (t + 1)
      have hpt_eq : polarHitProb k p hp0' hp1 t = q t / polarSubspaceProb k p hp0' hp1' t := by
        dsimp only [q]; rw [mul_div_cancel_left₀ _ (ne_of_gt hPpos)]
      have h1mpt_eq : 1 - polarHitProb k p hp0' hp1 t =
          polarSubspaceProb k p hp0' hp1' (t + 1) / polarSubspaceProb k p hp0' hp1' t := by
        rw [hpt_eq]; field_simp [ne_of_gt hPpos]; linarith [hq_eq_sub t]
      unfold binaryEntropy
      rw [hpt_eq, show 1 - q t / polarSubspaceProb k p hp0' hp1' t =
          polarSubspaceProb k p hp0' hp1' (t + 1) / polarSubspaceProb k p hp0' hp1' t by
          rw [← hpt_eq, h1mpt_eq]]
      have hmul1 : polarSubspaceProb k p hp0' hp1' t *
          negPLogP (polarSubspaceProb k p hp0' hp1' (t + 1) / polarSubspaceProb k p hp0' hp1' t) =
          negPLogP (polarSubspaceProb k p hp0' hp1' (t + 1)) +
            polarSubspaceProb k p hp0' hp1' (t + 1) * log2 (polarSubspaceProb k p hp0' hp1' t) := by
        unfold negPLogP log2
        rw [if_neg (not_le.mpr (div_pos hP1pos hPpos)), if_neg (not_le.mpr hP1pos),
            Real.log_div (ne_of_gt hP1pos) (ne_of_gt hPpos)]
        field_simp [ne_of_gt hPpos, ne_of_gt hlog2_pos]; ring
      have hmul2 : polarSubspaceProb k p hp0' hp1' t *
          negPLogP (q t / polarSubspaceProb k p hp0' hp1' t) =
          negPLogP (q t) + q t * log2 (polarSubspaceProb k p hp0' hp1' t) := by
        by_cases hqt0 : q t ≤ 0
        · have h0 : q t = 0 := le_antisymm hqt0 (hq_nn t)
          simp [h0, negPLogP]
        · have hqpos : 0 < q t := lt_of_not_ge hqt0
          unfold negPLogP log2
          rw [if_neg (not_le.mpr (div_pos hqpos hPpos)), if_neg (not_le.mpr hqpos),
              Real.log_div (ne_of_gt hqpos) (ne_of_gt hPpos)]
          field_simp [ne_of_gt hPpos, ne_of_gt hlog2_pos]; ring
      rw [mul_add, hmul1, hmul2]
      have hnP : negPLogP (polarSubspaceProb k p hp0' hp1' t) =
          -polarSubspaceProb k p hp0' hp1' t * log2 (polarSubspaceProb k p hp0' hp1' t) := by
        unfold negPLogP; rw [if_neg (not_le.mpr hPpos)]
      have hsum_log : polarSubspaceProb k p hp0' hp1' (t + 1) * log2 (polarSubspaceProb k p hp0' hp1' t) +
          q t * log2 (polarSubspaceProb k p hp0' hp1' t) =
          polarSubspaceProb k p hp0' hp1' t * log2 (polarSubspaceProb k p hp0' hp1' t) := by
        rw [← add_mul]; congr 1; linarith [hq_eq_sub t]
      rw [hnP]; linarith
    have hsum_le_tele : (∑ t ∈ Finset.Ico 1 (2 ^ k - 1),
        polarSurvival k p hp0' hp1 t * binaryEntropy (polarHitProb k p hp0' hp1 t)) ≤
        (∑ t ∈ Finset.Ico 1 (2 ^ k - 1), negPLogP (q t)) +
          negPLogP (polarSubspaceProb k p hp0' hp1' (2 ^ k - 1)) := by
      have h1 : (∑ t ∈ Finset.Ico 1 (2 ^ k - 1),
          polarSurvival k p hp0' hp1 t * binaryEntropy (polarHitProb k p hp0' hp1 t)) ≤
          ∑ t ∈ Finset.Ico 1 (2 ^ k - 1),
            polarSubspaceProb k p hp0' hp1' t * binaryEntropy (polarHitProb k p hp0' hp1 t) := by
        refine Finset.sum_le_sum fun t _ => ?_
        have hpt0 : 0 ≤ polarHitProb k p hp0' hp1 t :=
          Finset.sum_nonneg fun e _ => by split_ifs; exact (polarCondDist k p hp0' hp1 t).nonneg e; exact le_rfl
        exact mul_le_mul_of_nonneg_right (hS_bounds t).2 (binaryEntropy_nonneg _ hpt0 (by linarith [hhit_le_x t]))
      have htele : (∑ t ∈ Finset.Ico 1 (2 ^ k - 1),
          polarSubspaceProb k p hp0' hp1' t * binaryEntropy (polarHitProb k p hp0' hp1 t)) =
          (∑ t ∈ Finset.Ico 1 (2 ^ k - 1), negPLogP (q t)) +
            negPLogP (polarSubspaceProb k p hp0' hp1' (2 ^ k - 1)) -
            negPLogP (polarSubspaceProb k p hp0' hp1' 1) := by
        simp_rw [hchain_q]
        have hsp : (∑ t ∈ Finset.Ico 1 (2 ^ k - 1),
            (negPLogP (q t) + negPLogP (polarSubspaceProb k p hp0' hp1' (t + 1)) -
              negPLogP (polarSubspaceProb k p hp0' hp1' t))) =
          (∑ t ∈ Finset.Ico 1 (2 ^ k - 1), negPLogP (q t)) +
          (∑ t ∈ Finset.Ico 1 (2 ^ k - 1),
            (negPLogP (polarSubspaceProb k p hp0' hp1' (t + 1)) -
              negPLogP (polarSubspaceProb k p hp0' hp1' t))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hsp, Finset.sum_Ico_sub (f := fun t => negPLogP (polarSubspaceProb k p hp0' hp1' t)) (by omega : 1 ≤ 2 ^ k - 1)]
        ring
      have hnP1_nn : 0 ≤ negPLogP (polarSubspaceProb k p hp0' hp1' 1) := by
        unfold negPLogP log2
        have hPpos := polarSubspaceProb_pos k hp0' hp1 1
        have hP_le1 : polarSubspaceProb k p hp0' hp1' 1 ≤ 1 := by
          calc polarSubspaceProb k p hp0' hp1' 1
              ≤ ∑ e : Fin (2 ^ k) → Bool, (PassiveOTProtocol.iidBernoulli p hp0' hp1' (2 ^ k)).pmf e :=
                Finset.sum_le_sum fun e _ => by split_ifs; exact le_rfl; exact (PassiveOTProtocol.iidBernoulli _ _ _ _).nonneg e
            _ = 1 := (PassiveOTProtocol.iidBernoulli _ _ _ _).sum_one
        rw [if_neg (not_le.mpr hPpos)]
        have := Real.log_nonpos (le_of_lt hPpos) hP_le1
        have : Real.log (polarSubspaceProb k p hp0' hp1' 1) / Real.log 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg this (le_of_lt hlog2_pos)
        nlinarith
      linarith
    -- Bound negPLogP (Pr(C_{m-1})) ≤ 2 x / ln 2 ≤ 3 x
    have hnPm : negPLogP (polarSubspaceProb k p hp0' hp1' (2 ^ k - 1)) ≤ 3 * x := by
      have h1 : 1 - polarSubspaceProb k p hp0' hp1' (2 ^ k - 1) ≤ x := by linarith [hsub_ge (2 ^ k - 1)]
      have h0 : 0 ≤ 1 - polarSubspaceProb k p hp0' hp1' (2 ^ k - 1) := by
        have hP_le1 : polarSubspaceProb k p hp0' hp1' (2 ^ k - 1) ≤ 1 := by
          calc polarSubspaceProb k p hp0' hp1' (2 ^ k - 1)
              ≤ ∑ e : Fin (2 ^ k) → Bool, (PassiveOTProtocol.iidBernoulli p hp0' hp1' (2 ^ k)).pmf e :=
                Finset.sum_le_sum fun e _ => by split_ifs; exact le_rfl; exact (PassiveOTProtocol.iidBernoulli _ _ _ _).nonneg e
            _ = 1 := (PassiveOTProtocol.iidBernoulli _ _ _ _).sum_one
        linarith
      have h2 := negPLogP_one_sub_le h0 (by linarith)
      rw [sub_sub_cancel] at h2
      have : 2 * x / Real.log 2 ≤ 3 * x := by rw [div_le_iff₀ hlog2_pos]; nlinarith
      have h3 : 2 * (1 - polarSubspaceProb k p hp0' hp1' (2 ^ k - 1)) / Real.log 2 ≤ 2 * x / Real.log 2 :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog2_pos)
      linarith
    -- Split Ico 1 (2^k - 1) into Pow2 = {t ∈ Ico 1 (2^k - 1) | ∃ j < k, t = 2^j} and NonPow2
    let I := Finset.Ico 1 (2 ^ k - 1)
    let Pow2 := I.filter (fun t => ∃ j ∈ Finset.range k, t = 2 ^ j)
    let NonPow2 := I.filter (fun t => ¬ ∃ j ∈ Finset.range k, t = 2 ^ j)
    have hI_split : ∑ t ∈ I, negPLogP (q t) =
        (∑ t ∈ Pow2, negPLogP (q t)) + (∑ t ∈ NonPow2, negPLogP (q t)) := by
      rw [← Finset.sum_filter_add_sum_filter_not I (fun t => ∃ j ∈ Finset.range k, t = 2 ^ j) (fun t => negPLogP (q t))]
    -- Bound Pow2.card ≤ k and NonPow2.card ≤ 2^k
    have hPow2_card : Pow2.card ≤ k := by
      have hsub : Pow2 ⊆ (Finset.range k).image (fun j => 2 ^ j) := by
        intro t ht
        obtain ⟨j, hj, rfl⟩ := (Finset.mem_filter.mp ht).2
        exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
      calc Pow2.card ≤ ((Finset.range k).image (fun j => 2 ^ j)).card := Finset.card_le_card hsub
        _ ≤ (Finset.range k).card := Finset.card_image_le
        _ = k := Finset.card_range k
    have hNonPow2_card : NonPow2.card ≤ 2 ^ k := by
      calc NonPow2.card ≤ I.card := Finset.card_filter_le _ _
        _ ≤ 2 ^ k := by dsimp only [I]; rw [Nat.card_Ico]; omega
    -- Bound W2 = ∑_{t ∈ Pow2} q t ≤ x^2
    have hq_eq_sum : ∀ t, q t = ∑ e : Fin (2 ^ k) → Bool,
        if inPolarSubspace t e = true ∧ polarParity t e = true then
          (PassiveOTProtocol.iidBernoulli p hp0' hp1' (2 ^ k)).pmf e else 0 := by
      intro t; dsimp only [q]
      have hPpos := polarSubspaceProb_pos k hp0' hp1 t
      unfold polarHitProb polarCondDist
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hsub : inPolarSubspace t e = true <;> by_cases hpar : polarParity t e = true <;>
        simp [hsub, hpar, mul_div_cancel₀ _ (ne_of_gt hPpos)]
    have hW2_le : ∑ t ∈ Pow2, q t ≤ x ^ 2 := by
      have hle_I : ∑ t ∈ Pow2, q t ≤ ∑ t ∈ I, q t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ I) (fun t _ _ => hq_nn t)
      have hI_le : ∑ t ∈ I, q t ≤ x ^ 2 := by
        simp_rw [hq_eq_sum]
        rw [Finset.sum_comm]
        refine le_trans ?_ (iidBernoulli_wt_ge2_bounds (2 ^ k) hp0' hp1').1
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases hex : ∃ t ∈ I, inPolarSubspace t e = true ∧ polarParity t e = true
        · obtain ⟨t₀, ht₀I, ht₀sub, ht₀par⟩ := hex
          rw [Finset.sum_eq_single t₀]
          · simp only [ht₀sub, ht₀par, and_self, ↓reduceIte]
            have ht₀1 : 1 ≤ t₀ := (Finset.mem_Ico.mp ht₀I).1
            have heven : Even (PassiveOTProtocol.hammingWt e) := by
              have h0 := (inPolarSubspace_iff.mp ht₀sub) 0 (by omega)
              rw [polarParity_zero_eq_odd] at h0
              exact Nat.not_odd_iff_even.mp (by simpa using h0)
            have hne0 : e ≠ fun _ => false := fun h0 => by rw [h0, polarParity_zero_vec] at ht₀par; cases ht₀par
            have hwt_pos : 0 < PassiveOTProtocol.hammingWt e := by
              by_contra h0; push_neg at h0
              unfold PassiveOTProtocol.hammingWt at h0
              have hc0 : (Finset.univ.filter (fun i : Fin (2 ^ k) => e i = true)).card = 0 := by omega
              rw [Finset.card_eq_zero] at hc0
              apply hne0; funext i
              cases hi : e i
              · rfl
              · have : i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) => e i = true) := by simp [hi]
                rw [hc0] at this; cases this
            rcases heven with ⟨r, hr⟩
            rw [if_pos (by omega : 2 ≤ PassiveOTProtocol.hammingWt e)]
          · intro t _ hne
            have hnot : ¬ (inPolarSubspace t e = true ∧ polarParity t e = true) := by
              rintro ⟨htsub, htpar⟩
              rcases lt_trichotomy t t₀ with hlt | rfl | hgt
              · have := (inPolarSubspace_iff.mp ht₀sub) t hlt
                rw [htpar] at this; cases this
              · exact hne rfl
              · have := (inPolarSubspace_iff.mp htsub) t₀ hgt
                rw [ht₀par] at this; cases this
            rw [if_neg hnot]
          · intro h; exact absurd ht₀I h
        · rw [Finset.sum_eq_zero fun t ht => if_neg (fun h => hex ⟨t, ht, h⟩)]
          split_ifs; exact (PassiveOTProtocol.iidBernoulli _ _ _ _).nonneg e; exact le_rfl
      linarith
    -- Bound W4 = ∑_{t ∈ NonPow2} q t ≤ x^4 (every e hit at t ∈ NonPow2 has wt(e) ≥ 4!)
    have hW4_le : ∑ t ∈ NonPow2, q t ≤ x ^ 4 := by
      simp_rw [hq_eq_sum]
      rw [Finset.sum_comm]
      refine le_trans ?_ (iidBernoulli_wt_ge4_bounds (2 ^ k) hp0' hp1').1
      refine Finset.sum_le_sum fun e _ => ?_
      by_cases hex : ∃ t ∈ NonPow2, inPolarSubspace t e = true ∧ polarParity t e = true
      · obtain ⟨t₀, ht₀NP, ht₀sub, ht₀par⟩ := hex
        rw [Finset.sum_eq_single t₀]
        · simp only [ht₀sub, ht₀par, and_self, ↓reduceIte]
          have ht₀I := (Finset.mem_filter.mp ht₀NP).1
          have ht₀notpow := (Finset.mem_filter.mp ht₀NP).2
          have ht₀1 : 1 ≤ t₀ := (Finset.mem_Ico.mp ht₀I).1
          have heven : Even (PassiveOTProtocol.hammingWt e) := by
            have h0 := (inPolarSubspace_iff.mp ht₀sub) 0 (by omega)
            rw [polarParity_zero_eq_odd] at h0
            exact Nat.not_odd_iff_even.mp (by simpa using h0)
          have hne0 : e ≠ fun _ => false := fun h0 => by rw [h0, polarParity_zero_vec] at ht₀par; cases ht₀par
          have hwt_pos : 0 < PassiveOTProtocol.hammingWt e := by
            by_contra h0; push_neg at h0
            unfold PassiveOTProtocol.hammingWt at h0
            have hc0 : (Finset.univ.filter (fun i : Fin (2 ^ k) => e i = true)).card = 0 := by omega
            rw [Finset.card_eq_zero] at hc0
            apply hne0; funext i
            cases hi : e i
            · rfl
            · have : i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) => e i = true) := by simp [hi]
              rw [hc0] at this; cases this
          have hwt_ne2 : PassiveOTProtocol.hammingWt e ≠ 2 := by
            intro hwt2
            obtain ⟨r₁, r₂, hne, hset⟩ := Finset.card_eq_two.mp hwt2
            have h1m : r₁ ∈ Finset.univ.filter (fun i : Fin (2 ^ k) => e i = true) :=
              hset.symm ▸ Finset.mem_insert_self r₁ {r₂}
            have h2m : r₂ ∈ Finset.univ.filter (fun i : Fin (2 ^ k) => e i = true) :=
              hset.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)
            have h1 : e r₁ = true := (Finset.mem_filter.mp h1m).2
            have h2 : e r₂ = true := (Finset.mem_filter.mp h2m).2
            have hother : ∀ r : Fin (2 ^ k), r ≠ r₁ → r ≠ r₂ → e r = false := by
              intro r hr1 hr2
              cases hr : e r
              · rfl
              · have hmem : r ∈ ({r₁, r₂} : Finset (Fin (2 ^ k))) := hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with rfl | rfl <;> contradiction
            have hfh := polarParity_weight2_first_hit hne h1 h2 hother
            have hj_lt : lsbDiff r₁ r₂ hne < k := lsbDiff_lt hne
            rcases lt_trichotomy t₀ (2 ^ lsbDiff r₁ r₂ hne) with hlt | heq | hgt
            · have := hfh.1 t₀ hlt; rw [ht₀par] at this; cases this
            · exact ht₀notpow ⟨lsbDiff r₁ r₂ hne, Finset.mem_range.mpr hj_lt, heq⟩
            · have := (inPolarSubspace_iff.mp ht₀sub) (2 ^ lsbDiff r₁ r₂ hne) hgt
              rw [hfh.2] at this; cases this
          rcases heven with ⟨r, hr⟩
          rw [if_pos (by omega : 4 ≤ PassiveOTProtocol.hammingWt e)]
        · intro t _ hne
          have hnot : ¬ (inPolarSubspace t e = true ∧ polarParity t e = true) := by
            rintro ⟨htsub, htpar⟩
            rcases lt_trichotomy t t₀ with hlt | rfl | hgt
            · have := (inPolarSubspace_iff.mp ht₀sub) t hlt
              rw [htpar] at this; cases this
            · exact hne rfl
            · have := (inPolarSubspace_iff.mp htsub) t₀ hgt
              rw [ht₀par] at this; cases this
          rw [if_neg hnot]
        · intro h; exact absurd ht₀NP h
      · rw [Finset.sum_eq_zero fun t ht => if_neg (fun h => hex ⟨t, ht, h⟩)]
        split_ifs; exact (PassiveOTProtocol.iidBernoulli _ _ _ _).nonneg e; exact le_rfl
    -- Helper: u ↦ negPLogP u is monotone on [0, 1/4]
    have hnegP_le : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ 1 / 4 → negPLogP u ≤ negPLogP v :=
      fun hu0 huv hv4 => negPLogP_mono_Icc hu0 huv hv4
    -- Apply sum_negPLogP_le to Pow2 and NonPow2
    have hPow2_sum : ∑ t ∈ Pow2, negPLogP (q t) ≤ 10 * x := by
      have h1 := sum_negPLogP_le Pow2 q (fun t _ => hq_nn t)
      set W2 := ∑ t ∈ Pow2, q t
      have hW2_nn : 0 ≤ W2 := Finset.sum_nonneg fun t _ => hq_nn t
      have hnW2 : negPLogP W2 ≤ negPLogP (x ^ 2) := hnegP_le hW2_nn hW2_le (by nlinarith)
      have hnx2 : negPLogP (x ^ 2) ≤ 4 * x := by
        unfold negPLogP log2
        rw [if_neg (not_le.mpr (sq_pos_of_pos hx_pos)), Real.log_pow]
        have h1 : -x ^ 2 * (↑(2 : ℕ) * Real.log x / Real.log 2) = 2 * x * (x * log2 (1 / x)) := by
          unfold log2; rw [one_div, Real.log_inv]; push_cast; ring
        rw [h1]
        have hxlog : x * log2 (1 / x) ≤ 2 := by
          have h2' : x * Real.sqrt Lp ≤ 1 := (le_div_iff₀ hsqrt_pos).mp hx_bounds.2
          have hxlp : x * log2 Lp ≤ 1 :=
            le_trans (mul_le_mul_of_nonneg_left hlogLp_le (le_of_lt hx_pos)) h2'
          have h3' := mul_le_mul_of_nonneg_left hlog_inv_x (le_of_lt hx_pos)
          linarith [h3', hxlp, hx_le8]
        have hmul := mul_le_mul_of_nonneg_left hxlog (by positivity : 0 ≤ 2 * x)
        linarith [hmul]
      have hcard_term : W2 * log2 (Pow2.card : ℝ) ≤ 2 * x := by
        by_cases hc : Pow2.card = 0
        · simp [hc, log2]; positivity
        · have hcl : (Pow2.card : ℝ) ≤ Lp := le_trans (by exact_mod_cast hPow2_card) hk_le_Lp
          have hlog_le : log2 (Pow2.card : ℝ) ≤ log2 Lp := by
            unfold log2
            exact div_le_div_of_nonneg_right
              (Real.log_le_log (by positivity : (0 : ℝ) < Pow2.card) hcl) (le_of_lt hlog2_pos)
          have h1' : W2 * log2 (Pow2.card : ℝ) ≤ x ^ 2 * log2 Lp := by
            have hlog_nn : 0 ≤ log2 (Pow2.card : ℝ) := by
              unfold log2
              have hge1 : (1 : ℝ) ≤ (Pow2.card : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
              exact div_nonneg (Real.log_nonneg hge1) (le_of_lt hlog2_pos)
            exact mul_le_mul hW2_le hlog_le hlog_nn (by positivity)
          have h2' : x ^ 2 * log2 Lp ≤ x := by
            have hx_sqrt : x * Real.sqrt Lp ≤ 1 := (le_div_iff₀ hsqrt_pos).mp hx_bounds.2
            have hxlp : x * log2 Lp ≤ 1 :=
              le_trans (mul_le_mul_of_nonneg_left hlogLp_le (le_of_lt hx_pos)) hx_sqrt
            have := mul_le_mul_of_nonneg_left hxlp (le_of_lt hx_pos)
            linarith [this]
          linarith [h1', h2', hx_pos]
      linarith [h1, hnW2, hnx2, hcard_term, hx_pos]
    have hNonPow2_sum : ∑ t ∈ NonPow2, negPLogP (q t) ≤ 10 * x := by
      have h1 := sum_negPLogP_le NonPow2 q (fun t _ => hq_nn t)
      set W4 := ∑ t ∈ NonPow2, q t
      have hW4_nn : 0 ≤ W4 := Finset.sum_nonneg fun t _ => hq_nn t
      have hx4_le : x ^ 4 ≤ 1 / 4 := by
        have h1' : x ^ 4 ≤ (1 / 8 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hx_pos) hx_le8 4
        linarith [h1']
      have hnW4 : negPLogP W4 ≤ negPLogP (x ^ 4) := hnegP_le hW4_nn hW4_le hx4_le
      have hnx4 : negPLogP (x ^ 4) ≤ 2 * x := by
        unfold negPLogP log2
        rw [if_neg (not_le.mpr (pow_pos hx_pos 4)), Real.log_pow]
        have h1 : -x ^ 4 * (↑(4 : ℕ) * Real.log x / Real.log 2) = 4 * x ^ 3 * (x * log2 (1 / x)) := by
          unfold log2; rw [one_div, Real.log_inv]; push_cast; ring
        rw [h1]
        have hxlog : x * log2 (1 / x) ≤ 2 := by
          have h2' : x * Real.sqrt Lp ≤ 1 := (le_div_iff₀ hsqrt_pos).mp hx_bounds.2
          have hxlp : x * log2 Lp ≤ 1 :=
            le_trans (mul_le_mul_of_nonneg_left hlogLp_le (le_of_lt hx_pos)) h2'
          have h3' := mul_le_mul_of_nonneg_left hlog_inv_x (le_of_lt hx_pos)
          linarith [h3', hxlp, hx_le8]
        have h4x3 : 4 * x ^ 3 ≤ x := by
          have hx2 : x ^ 2 ≤ 1 / 4 := by
            have := pow_le_pow_left₀ (le_of_lt hx_pos) hx_le8 2; linarith
          have := mul_le_mul_of_nonneg_right hx2 (by positivity : 0 ≤ 4 * x)
          linarith [this]
        have hmul := mul_le_mul_of_nonneg_left hxlog (by positivity : 0 ≤ 4 * x ^ 3)
        linarith [hmul, h4x3]
      have hcard_term : W4 * log2 (NonPow2.card : ℝ) ≤ 2 * x := by
        by_cases hc : NonPow2.card = 0
        · simp [hc, log2]; positivity
        · have hcl : (NonPow2.card : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hNonPow2_card
          have hlog_le : log2 (NonPow2.card : ℝ) ≤ (k : ℝ) := by
            unfold log2; rw [div_le_iff₀ hlog2_pos]
            have h := Real.log_le_log (by positivity : (0 : ℝ) < NonPow2.card) hcl
            rw [Real.log_pow] at h; linarith
          have hlog_nn : 0 ≤ log2 (NonPow2.card : ℝ) := by
            unfold log2
            have hge1 : (1 : ℝ) ≤ (NonPow2.card : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
            exact div_nonneg (Real.log_nonneg hge1) (le_of_lt hlog2_pos)
          have h1' : W4 * log2 (NonPow2.card : ℝ) ≤ x ^ 4 * Lp :=
            le_trans (mul_le_mul hW4_le hlog_le hlog_nn (by positivity))
              (mul_le_mul_of_nonneg_left hk_le_Lp (by positivity))
          have h2' : x ^ 4 * Lp ≤ x := by
            have hx2_le : x ^ 2 ≤ x := by
              have := mul_le_mul_of_nonneg_left (by linarith [hx_le8] : x ≤ 1) (le_of_lt hx_pos)
              linarith [this]
            have hmul := mul_le_mul_of_nonneg_left hx2_Lp (sq_nonneg x)
            have hring : x ^ 2 * (x ^ 2 * Lp) = x ^ 4 * Lp := by ring
            linarith [hmul, hring, hx2_le]
          linarith [h1', h2', hx_pos]
      linarith [h1, hnW4, hnx4, hcard_term, hx_pos]
    linarith
  -- Piece 4: S_{m-1} * H_{m-1, 0} ≤ 5 * x
  have hpiece4 : polarSurvival k p hp0' hp1 (2 ^ k - 1) * polarH0 k p hp0' hp1 (2 ^ k - 1) ≤ 5 * x := by
    have hH_last : polarH0 k p hp0' hp1 (2 ^ k - 1) ≤ 5 * x := by
      rw [polarH0_eq_expected_wt k hp0 hp1 (2 ^ k - 1)]
      have hE_le : (∑ e : Fin (2 ^ k) → Bool, (polarCondDist k p hp0' hp1 (2 ^ k - 1)).pmf e *
          (PassiveOTProtocol.hammingWt e : ℝ)) ≤ 2 * x ^ 4 := by
        have hPge : (1 / 2 : ℝ) ≤ polarSubspaceProb k p hp0' hp1' (2 ^ k - 1) := by linarith [hsub_ge (2 ^ k - 1)]
        have hPpos : 0 < polarSubspaceProb k p hp0' hp1' (2 ^ k - 1) := by linarith
        have hnum : (∑ e : Fin (2 ^ k) → Bool,
            if inPolarSubspace (2 ^ k - 1) e = true then
              (PassiveOTProtocol.iidBernoulli p hp0' hp1' (2 ^ k)).pmf e * (PassiveOTProtocol.hammingWt e : ℝ)
            else 0) ≤ x ^ 4 := by
          refine le_trans ?_ (iidBernoulli_wt_ge4_bounds (2 ^ k) hp0' hp1').2
          refine Finset.sum_le_sum fun e _ => ?_
          by_cases hsub : inPolarSubspace (2 ^ k - 1) e = true
          · rw [if_pos hsub]
            by_cases he0 : e = fun _ => false
            · subst he0
              have hwt0 : PassiveOTProtocol.hammingWt (fun _ : Fin (2 ^ k) => false) = 0 := by
                unfold PassiveOTProtocol.hammingWt; simp
              simp [hwt0]
            · rw [if_pos (polarSubspace_last_wt_ge4 hk_ge2 hsub he0)]
          · rw [if_neg hsub]
            split_ifs
            · exact mul_nonneg ((PassiveOTProtocol.iidBernoulli _ _ _ _).nonneg e) (Nat.cast_nonneg _)
            · exact le_rfl
        have hdiv_eq : (∑ e : Fin (2 ^ k) → Bool, (polarCondDist k p hp0' hp1 (2 ^ k - 1)).pmf e *
              (PassiveOTProtocol.hammingWt e : ℝ)) =
            (∑ e : Fin (2 ^ k) → Bool,
              if inPolarSubspace (2 ^ k - 1) e = true then
                (PassiveOTProtocol.iidBernoulli p hp0' hp1' (2 ^ k)).pmf e * (PassiveOTProtocol.hammingWt e : ℝ)
              else 0) / polarSubspaceProb k p hp0' hp1' (2 ^ k - 1) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun e _ => ?_
          unfold polarCondDist; dsimp only; split_ifs <;> simp [div_mul_eq_mul_div]
        rw [hdiv_eq, div_le_iff₀ hPpos]
        have hmul := mul_le_mul_of_nonneg_left hPge (by positivity : 0 ≤ 2 * x ^ 4)
        linarith [hnum, hmul]
      have hlog_odds_nn : 0 ≤ log2 ((1 - p) / p) := by
        unfold log2; exact div_nonneg (Real.log_nonneg ((one_le_div hp0).mpr (by linarith))) (le_of_lt hlog2_pos)
      have h1 := mul_le_mul hE_le hlog_odds_le hlog_odds_nn (by positivity)
      have h2 : 2 * x ^ 4 * Lp ≤ 2 * x := by nlinarith [sq_nonneg x]
      linarith [hlog_sub_le0 (2 ^ k - 1)]
    have hH_nn : 0 ≤ polarH0 k p hp0' hp1 (2 ^ k - 1) := shannonEntropy_nonneg _
    nlinarith [hS_le1 (2 ^ k - 1)]
  -- Combine all four pieces and divide by m!
  have htot : m * (binaryEntropy p - R_SW k p hp0' hp1) ≤
      (1 / 2 : ℝ) * x * log2 Lp + 100 * x := by
    have hsub : m * (binaryEntropy p - R_SW k p hp0' hp1) = m * binaryEntropy p - m * R_SW k p hp0' hp1 := by ring
    rw [hsub, hid, hsum_split]
    linarith
  have hrhs : (1 / 2 : ℝ) * x * log2 Lp + 100 * x =
      m * ((1 / 2 : ℝ) * p * log2 Lp + 100 * p) := by dsimp only [x]; ring
  rw [hrhs] at htot
  exact le_of_mul_le_mul_left htot hm_pos

/-- **Theorem 2 (`thm:sw-asymp`)**:
    Exact second-order deficit of the Suda–Watanabe (2025) eq. (11) polarized recursion:
    `sup_{k ≥ 1} R_{2^k}^{SW}(p) = h(p) - ½ p log₂(log₂(1/p)) + O(p)` as `p ↓ 0`. -/
theorem sw_sup_asymp :
    ∃ C : ℝ, ∀ {p : ℝ} (hp0 : 0 < p) (hp64 : p ≤ (2 : ℝ) ^ (-64 : ℤ)),
      |sSup { r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ r = R_SW k p (le_of_lt hp0) (lt_of_le_of_lt hp64 (by norm_num)) } -
        (binaryEntropy p - (1 / 2 : ℝ) * p * log2 (log2 (1 / p)))| ≤ C * p := by
  obtain ⟨C₁, hlb⟩ := polar_deficit_lower_bound
  obtain ⟨C₂, hub⟩ := polar_deficit_upper_bound
  refine ⟨max C₁ C₂, ?_⟩
  intro p hp0 hp64
  have hp0' : 0 ≤ p := le_of_lt hp0
  have hp1 : p < 1 := lt_of_le_of_lt hp64 (by norm_num)
  have hp4 : p ≤ 1 / 4 := le_trans hp64 (by norm_num)
  set S : Set ℝ := { r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ r = R_SW k p hp0' hp1 }
  have hS_ne : S.Nonempty := ⟨R_SW 1 p hp0' hp1, 1, le_rfl, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨binaryEntropy p - (1 / 2 : ℝ) * p * log2 (log2 (1 / p)) + C₁ * p, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    have := hlb hp0 hp4 k hk
    linarith
  have hsup_le : sSup S ≤ binaryEntropy p - (1 / 2 : ℝ) * p * log2 (log2 (1 / p)) + C₁ * p :=
    csSup_le hS_ne (by rintro _ ⟨k, hk, rfl⟩; linarith [hlb hp0 hp4 k hk])
  obtain ⟨k₀, hk₀, hk₀_le⟩ := hub hp0 hp64
  have hsup_ge : binaryEntropy p - (1 / 2 : ℝ) * p * log2 (log2 (1 / p)) - C₂ * p ≤ sSup S := by
    have hmem : R_SW k₀ p hp0' hp1 ∈ S := ⟨k₀, hk₀, rfl⟩
    have hle := le_csSup hS_bdd hmem
    linarith
  have hC1 : C₁ ≤ max C₁ C₂ := le_max_left _ _
  have hC2 : C₂ ≤ max C₁ C₂ := le_max_right _ _
  rw [abs_le]
  exact ⟨by nlinarith, by nlinarith⟩

end InfoTheory.PaperProofs.ObliviousTransferCapacityBsc
