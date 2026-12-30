import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.CollisionPrediction
import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.BinaryOverlap
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Silent-Output-Player Lower Bound, Simultaneous Binary Linear Identity, and Amplification Barrier
# (Theorem 2, Corollary 1, and Proposition 1)

Proves:
- Exact independent-`Z` factorization `Q_T(t) = a_t(x, r) b_t(y, r)` and `∑_t a_t b_t = 1`
- Logarithmic quantization auxiliary estimator of cost `O_ε(log(n + 1))`
- **Theorem 2** (`silent_output_asymptotic_chisq`, `silent_output_linear_lb`)
- **Corollary 1** (`simBinaryLinear_exact_ratio`, `simBinaryLinear_linear_lb`,
  `simBinaryLinear_disjoint_spaces_lb`, `simBinaryLinear_dim_le_one_lb`)
- **Proposition 1** (`amplification_barrier_dpi`, `amplification_barrier_disjoint_blocks`,
  `amplification_barrier_linear_direct_sum`, `amplification_barrier_exp_growth`)
-/

namespace InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers

open Finset Real Filter
open scoped BigOperators

private theorem probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α} (h : P.pmf = Q.pmf) :
    P = Q := by
  cases P; cases Q; congr

/-! ### Independent-`Z` factorization for silent-output-player protocols -/

open Classical in
/-- Individual P2 path probability `a_t(x, r) = Pr_Z[Z ∈ E_2(x, r, t)]`. -/
noncomputable def aProb {n c : ℕ} (prot : NOFRandProtocol n c)
    (x : Fin n → Bool) (r : prot.R) (t : Fin c → Bool) : ℝ :=
  ∑ z : Fin n → Bool,
    if (prot.tree r).p2Consistent x z t then
      (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf z
    else 0

open Classical in
/-- Individual P1 path probability `b_t(y, r) = Pr_Z[Z ∈ E_1(y, r, t)]`. -/
noncomputable def bProb {n c : ℕ} (prot : NOFRandProtocol n c)
    (y : Fin n → Bool) (r : prot.R) (t : Fin c → Bool) : ℝ :=
  ∑ z : Fin n → Bool,
    if (prot.tree r).p1Consistent y z t then
      (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf z
    else 0

/-- Coupled-`Z` transcript law `P_T` of a protocol `prot` on `(x, y, r)`. -/
noncomputable def coupledLaw {n c : ℕ} (prot : NOFRandProtocol n c)
    (x y : Fin n → Bool) (r : prot.R) : ProbDist (Fin c → Bool) :=
  sharedRun (ProbDist.uniform : ProbDist (Fin n → Bool))
    (fun z₁ z₂ => (prot.tree r).runSplit x y z₁ z₂)

/-- Decoupled independent-`(Z^{(1)}, Z^{(2)})` transcript law `Q_T` of a protocol `prot` on `(x, y, r)`. -/
noncomputable def decoupledLaw {n c : ℕ} (prot : NOFRandProtocol n c)
    (x y : Fin n → Bool) (r : prot.R) : ProbDist (Fin c → Bool) :=
  splitRun (ProbDist.uniform : ProbDist (Fin n → Bool))
    (fun z₁ z₂ => (prot.tree r).runSplit x y z₁ z₂)

theorem coupledLaw_pmf {n c : ℕ} (prot : NOFRandProtocol n c)
    (x y : Fin n → Bool) (r : prot.R) (t : Fin c → Bool) :
    (coupledLaw prot x y r).pmf t = prot.pLeaf x y r t := by
  unfold coupledLaw sharedRun NOFRandProtocol.pLeaf ProbDist.map
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [NOFDetTree.runSplit_diag]
  by_cases h : (prot.tree r).transcript x y z = t <;> simp [h]

theorem decoupledLaw_pmf_of_silent {n c : ℕ} (prot : NOFRandProtocol n c)
    (hS : prot.IsSilentP3) (x y : Fin n → Bool) (r : prot.R) (t : Fin c → Bool) :
    (decoupledLaw prot x y r).pmf t = aProb prot x r t * bProb prot y r t := by
  classical
  unfold decoupledLaw splitRun ProbDist.map ProbDist.prod aProb bProb
  dsimp only
  rw [Fintype.sum_prod_type]
  have hterm : ∀ z₁ z₂ : Fin n → Bool,
      (if (prot.tree r).runSplit x y z₁ z₂ = t then
        (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf z₁ *
        (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf z₂
      else 0) =
      (if (prot.tree r).p1Consistent y z₁ t then (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf z₁ else 0) *
      (if (prot.tree r).p2Consistent x z₂ t then (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf z₂ else 0) := by
    intro z₁ z₂
    simp only [NOFDetTree.runSplit_eq_iff_of_silent _ (hS r)]
    by_cases h1 : (prot.tree r).p1Consistent y z₁ t <;>
      by_cases h2 : (prot.tree r).p2Consistent x z₂ t <;> simp [h1, h2]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem sum_aProb_mul_bProb_eq_one {n c : ℕ} (prot : NOFRandProtocol n c)
    (hS : prot.IsSilentP3) (x y : Fin n → Bool) (r : prot.R) :
    ∑ t : Fin c → Bool, aProb prot x r t * bProb prot y r t = 1 := by
  simp_rw [← decoupledLaw_pmf_of_silent prot hS x y r]
  exact (decoupledLaw prot x y r).sum_one

/-- Expected coupled-vs.-decoupled second moment `E_{ν, r}[∑_t p_t^2 / (a_t b_t)]`. -/
noncomputable def expectedSilentSecondMoment {n c : ℕ} (prot : NOFRandProtocol n c) (hn : 0 < n) : ℝ :=
  ∑ xy : (Fin n → Bool) × (Fin n → Bool), (nuDist n hn).pmf xy *
    ∑ r : prot.R, prot.probR.pmf r *
      secondMoment (coupledLaw prot xy.1 xy.2 r) (decoupledLaw prot xy.1 xy.2 r)

/-- Expected coupled-vs.-decoupled `χ²`-divergence `E_{ν, r}[χ²(P_T ‖ Q_T)]`. -/
noncomputable def expectedSilentChiSq {n c : ℕ} (prot : NOFRandProtocol n c) (hn : 0 < n) : ℝ :=
  ∑ xy : (Fin n → Bool) × (Fin n → Bool), (nuDist n hn).pmf xy *
    ∑ r : prot.R, prot.probR.pmf r *
      chiSqDivergence (coupledLaw prot xy.1 xy.2 r) (decoupledLaw prot xy.1 xy.2 r)

theorem expectedSilentSecondMoment_eq_one_add_chiSq {n c : ℕ} (prot : NOFRandProtocol n c) (hn : 0 < n) :
    expectedSilentSecondMoment prot hn = 1 + expectedSilentChiSq prot hn := by
  unfold expectedSilentSecondMoment expectedSilentChiSq
  have hpt : ∀ (xy : (Fin n → Bool) × (Fin n → Bool)) (r : prot.R),
      secondMoment (coupledLaw prot xy.1 xy.2 r) (decoupledLaw prot xy.1 xy.2 r) =
      1 + chiSqDivergence (coupledLaw prot xy.1 xy.2 r) (decoupledLaw prot xy.1 xy.2 r) := fun xy r =>
    secondMoment_eq_chiSq (sharedRun_absCont_splitRun _ _)
  simp_rw [hpt, mul_add, mul_one, Finset.sum_add_distrib, prot.probR.sum_one, mul_add, mul_one,
    Finset.sum_add_distrib, (nuDist n hn).sum_one]

/-! ### Logarithmic quantization auxiliary estimator -/

/-- Number of quantization steps `K_eps(n) = ⌈n ln 2 / ln(1 + eps)⌉`. -/
noncomputable def quantSteps (n : ℕ) (eps : ℝ) : ℕ :=
  Nat.ceil ((n : ℝ) * Real.log 2 / Real.log (1 + eps))

/-- Bits per party `⌈log₂(K_eps(n) + 2)⌉` used by the logarithmic quantization estimator. -/
noncomputable def quantBitsPerParty (n : ℕ) (eps : ℝ) : ℕ :=
  Nat.clog 2 (quantSteps n eps + 2)

/-- Encode a natural number `< 2^b` into `Fin b → Bool` via `Nat.testBit`. -/
def natToBits (b : ℕ) (m : ℕ) : Fin b → Bool :=
  fun i => m.testBit i.1

/-- Decode `Fin b → Bool` back into a natural number. -/
def bitsToNat {b : ℕ} (v : Fin b → Bool) : ℕ :=
  ∑ i : Fin b, if v i then 2 ^ i.1 else 0

private theorem bitsToNat_natToBits {b m : ℕ} (hm : m < 2 ^ b) :
    bitsToNat (natToBits b m) = m := by
  induction b generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    have hm0 : m = 0 := by omega
    subst hm0; simp [bitsToNat]
  | succ b ih =>
    unfold bitsToNat natToBits
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', ← Finset.mul_sum]
    have hdiv : m / 2 < 2 ^ b := by
      have : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
      omega
    have hih := ih hdiv
    unfold bitsToNat natToBits at hih
    have hshift : ∀ i : Fin b, m.testBit (i.1 + 1) = (m / 2).testBit i.1 := by
      intro i; rw [Nat.testBit_succ]
    simp_rw [hshift]
    have hmul : ∑ i : Fin b, (if (m / 2).testBit i.1 = true then 2 * 2 ^ i.1 else 0) =
        2 * ∑ i : Fin b, (if (m / 2).testBit i.1 = true then 2 ^ i.1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hmul, hih]
    have hbit0 : (if m.testBit 0 = true then 1 else 0) = m % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    rw [hbit0]
    omega

/-- Quantized index in `{0, ..., K + 1}` for a probability `p ∈ {0} ∪ [2^{-n}, 1]`:
    returns `K + 1` if `p = 0`, and `⌈ln(1/p) / ln(1 + eps)⌉` otherwise. -/
noncomputable def quantIndex (n : ℕ) (eps p : ℝ) : ℕ :=
  if p ≤ 0 then quantSteps n eps + 1
  else Nat.ceil (Real.log (1 / p) / Real.log (1 + eps))

/-- Reconstructed quantized probability from an index `k`. -/
noncomputable def quantDecode (n : ℕ) (eps : ℝ) (k : ℕ) : ℝ :=
  if k ≤ quantSteps n eps then ((1 + eps) ^ k)⁻¹ else 0

private theorem quantIndex_le {n : ℕ} {eps p : ℝ} (heps : 0 < eps)
    (hp_lb : (2 : ℝ) ^ (-(n : ℤ)) ≤ p) (hp_le : p ≤ 1) :
    quantIndex n eps p ≤ quantSteps n eps := by
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lb
  unfold quantIndex quantSteps
  rw [if_neg (not_le.mpr hp_pos)]
  apply Nat.ceil_mono
  have hlog_pos : 0 < Real.log (1 + eps) := Real.log_pos (by linarith)
  refine div_le_div_of_nonneg_right ?_ hlog_pos.le
  have hinv : 1 / p ≤ (2 : ℝ) ^ n := by
    rw [div_le_iff₀ hp_pos]
    have h2 : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
  calc Real.log (1 / p) ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log (one_div_pos.mpr hp_pos) hinv
    _ = (n : ℝ) * Real.log 2 := by rw [Real.log_pow]

private theorem quantDecode_bounds {n : ℕ} {eps p : ℝ} (heps : 0 < eps)
    (hp_lb : (2 : ℝ) ^ (-(n : ℤ)) ≤ p) (hp_le : p ≤ 1) :
    p / (1 + eps) < quantDecode n eps (quantIndex n eps p) ∧
    quantDecode n eps (quantIndex n eps p) ≤ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lb
  have h1e : 1 < 1 + eps := by linarith
  have hlog_pos : 0 < Real.log (1 + eps) := Real.log_pos h1e
  have hk_le : quantIndex n eps p ≤ quantSteps n eps := quantIndex_le heps hp_lb hp_le
  set k := quantIndex n eps p
  have hk_def : k = Nat.ceil (Real.log (1 / p) / Real.log (1 + eps)) := by
    dsimp [k, quantIndex]; rw [if_neg (not_le.mpr hp_pos)]
  have hdec : quantDecode n eps k = ((1 + eps) ^ k)⁻¹ := by
    unfold quantDecode; rw [if_pos hk_le]
  rw [hdec]
  have harg_nn : 0 ≤ Real.log (1 / p) / Real.log (1 + eps) := by
    refine div_nonneg (Real.log_nonneg ?_) hlog_pos.le
    exact (le_div_iff₀ hp_pos).mpr (by linarith)
  constructor
  · -- p / (1 + eps) < (1 + eps)^{-k}  <=>  (1 + eps)^k < (1 + eps) / p
    -- Since k < ln(1/p) / ln(1 + eps) + 1
    have hk_lt : (k : ℝ) < Real.log (1 / p) / Real.log (1 + eps) + 1 := by
      rw [hk_def]; exact Nat.ceil_lt_add_one harg_nn
    have hlog_lt : (k : ℝ) * Real.log (1 + eps) < Real.log ((1 + eps) / p) := by
      have h1 : (k : ℝ) * Real.log (1 + eps) < Real.log (1 / p) + Real.log (1 + eps) := by
        have := mul_lt_mul_of_pos_right hk_lt hlog_pos
        have hmul : (Real.log (1 / p) / Real.log (1 + eps) + 1) * Real.log (1 + eps) =
            Real.log (1 / p) + Real.log (1 + eps) := by field_simp [hlog_pos.ne']
        linarith
      have h2 : Real.log ((1 + eps) / p) = Real.log (1 / p) + Real.log (1 + eps) := by
        rw [Real.log_div (by linarith) hp_pos.ne', one_div, Real.log_inv]; ring
      linarith
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), Real.exp_log (by positivity)] at hexp
    rw [div_lt_iff₀ (by linarith), inv_mul_eq_div, lt_div_iff₀ (by positivity)]
    have := (lt_div_iff₀ hp_pos).mp hexp
    linarith
  · -- (1 + eps)^{-k} ≤ p  <=>  1 / p ≤ (1 + eps)^k
    have hk_ge : Real.log (1 / p) / Real.log (1 + eps) ≤ (k : ℝ) := by
      rw [hk_def]; exact Nat.le_ceil _
    have hlog_le : Real.log (1 / p) ≤ (k : ℝ) * Real.log (1 + eps) := by
      exact (div_le_iff₀ hlog_pos).mp hk_ge
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (one_div_pos.mpr hp_pos), Real.exp_nat_mul, Real.exp_log (by linarith)] at hexp
    rw [inv_le_comm₀ (by positivity) hp_pos, ← one_div]
    exact hexp

private theorem aProb_bounds {n c : ℕ} (prot : NOFRandProtocol n c)
    (x : Fin n → Bool) (r : prot.R) (t : Fin c → Bool) :
    (aProb prot x r t = 0 ∨ (2 : ℝ) ^ (-(n : ℤ)) ≤ aProb prot x r t) ∧ aProb prot x r t ≤ 1 := by
  classical
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_fun, Fintype.card_bool]
  have ha_eq : aProb prot x r t =
      ((Finset.univ.filter fun z : Fin n → Bool => (prot.tree r).p2Consistent x z t).card : ℝ) / (2 : ℝ) ^ n := by
    unfold aProb ProbDist.uniform
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard, mul_one_div]
  constructor
  · by_cases h0 : (Finset.univ.filter fun z : Fin n → Bool => (prot.tree r).p2Consistent x z t).card = 0
    · left; rw [ha_eq, h0]; simp
    · right
      rw [ha_eq, zpow_neg, zpow_natCast, ← one_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Nat.pos_of_ne_zero h0
  · rw [ha_eq, div_le_one (by positivity)]
    have hle : (Finset.univ.filter fun z : Fin n → Bool => (prot.tree r).p2Consistent x z t).card ≤
        Fintype.card (Fin n → Bool) := Finset.card_le_univ _
    rw [← hcard]; exact_mod_cast hle

private theorem bProb_bounds {n c : ℕ} (prot : NOFRandProtocol n c)
    (y : Fin n → Bool) (r : prot.R) (t : Fin c → Bool) :
    (bProb prot y r t = 0 ∨ (2 : ℝ) ^ (-(n : ℤ)) ≤ bProb prot y r t) ∧ bProb prot y r t ≤ 1 := by
  classical
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_fun, Fintype.card_bool]
  have hb_eq : bProb prot y r t =
      ((Finset.univ.filter fun z : Fin n → Bool => (prot.tree r).p1Consistent y z t).card : ℝ) / (2 : ℝ) ^ n := by
    unfold bProb ProbDist.uniform
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard, mul_one_div]
  constructor
  · by_cases h0 : (Finset.univ.filter fun z : Fin n → Bool => (prot.tree r).p1Consistent y z t).card = 0
    · left; rw [hb_eq, h0]; simp
    · right
      rw [hb_eq, zpow_neg, zpow_natCast, ← one_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Nat.pos_of_ne_zero h0
  · rw [hb_eq, div_le_one (by positivity)]
    have hle : (Finset.univ.filter fun z : Fin n → Bool => (prot.tree r).p1Consistent y z t).card ≤
        Fintype.card (Fin n → Bool) := Finset.card_le_univ _
    rw [← hcard]; exact_mod_cast hle

/-- Construct the `2 * quantBitsPerParty n eps`-bit logarithmic quantization auxiliary estimator
    for any silent-output-player protocol `prot`. -/
noncomputable def logQuantEstimator {n c : ℕ} (prot : NOFRandProtocol n c)
    (hS : prot.IsSilentP3) {eps : ℝ} (heps : 0 < eps) :
    AuxEstimator prot (quantBitsPerParty n eps + quantBitsPerParty n eps) := by
  let b := quantBitsPerParty n eps
  let encA : prot.R → (Fin c → Bool) → (Fin n → Bool) → Fin b → Bool :=
    fun r t x => natToBits b (quantIndex n eps (aProb prot x r t))
  let encB : prot.R → (Fin c → Bool) → (Fin n → Bool) → Fin b → Bool :=
    fun r t y => natToBits b (quantIndex n eps (bProb prot y r t))
  let decQ : (Fin (b + b) → Bool) → ℝ := fun τ =>
    let kA := bitsToNat (fun i : Fin b => τ (Fin.castAdd b i))
    let kB := bitsToNat (fun i : Fin b => τ (Fin.natAdd b i))
    quantDecode n eps kA * quantDecode n eps kB
  have hdec_eval : ∀ r t x y,
      decQ ((TwoPartyDetTree.ofSimultaneous (encA r t) (encB r t)).transcript x y) =
      quantDecode n eps (quantIndex n eps (aProb prot x r t)) *
      quantDecode n eps (quantIndex n eps (bProb prot y r t)) := by
    intro r t x y
    rw [TwoPartyDetTree.ofSimultaneous_transcript]
    have hpow : quantSteps n eps + 2 ≤ 2 ^ b := Nat.le_pow_clog (by norm_num) _
    have hkA_lt : quantIndex n eps (aProb prot x r t) < 2 ^ b := by
      rcases (aProb_bounds prot x r t).1 with h0 | hlb
      · have : quantIndex n eps (aProb prot x r t) = quantSteps n eps + 1 := by
          unfold quantIndex; rw [if_pos (by linarith)]
        omega
      · have := quantIndex_le heps hlb (aProb_bounds prot x r t).2
        omega
    have hkB_lt : quantIndex n eps (bProb prot y r t) < 2 ^ b := by
      rcases (bProb_bounds prot y r t).1 with h0 | hlb
      · have : quantIndex n eps (bProb prot y r t) = quantSteps n eps + 1 := by
          unfold quantIndex; rw [if_pos (by linarith)]
        omega
      · have := quantIndex_le heps hlb (bProb_bounds prot y r t).2
        omega
    have hleft : (fun i : Fin b => Fin.append (encA r t x) (encB r t y) (Fin.castAdd b i)) = encA r t x := by
      ext i; exact Fin.append_left (encA r t x) (encB r t y) i
    have hright : (fun i : Fin b => Fin.append (encA r t x) (encB r t y) (Fin.natAdd b i)) = encB r t y := by
      ext i; exact Fin.append_right (encA r t x) (encB r t y) i
    dsimp only [decQ]
    rw [hleft, hright]
    dsimp only [encA, encB]
    rw [bitsToNat_natToBits hkA_lt, bitsToNat_natToBits hkB_lt]
  exact
    { proto := fun r t => TwoPartyDetTree.ofSimultaneous (encA r t) (encB r t)
      consistent := fun _ _ _ => true
      q := fun _ _ τ => decQ τ
      q_nonneg := fun _ _ τ => by
        dsimp only [decQ, quantDecode]
        apply mul_nonneg <;> split_ifs <;> positivity
      consistent_iff := fun r t x y => by
        simp only [true_iff]
        exact NOFDetTree.p3Consistent_of_silent (prot.tree r) (hS r) x y t
      subprob := fun r x y => by
        simp_rw [hdec_eval]
        calc ∑ t : Fin c → Bool,
              quantDecode n eps (quantIndex n eps (aProb prot x r t)) *
              quantDecode n eps (quantIndex n eps (bProb prot y r t))
            ≤ ∑ t : Fin c → Bool, aProb prot x r t * bProb prot y r t := by
              refine Finset.sum_le_sum fun t _ => ?_
              have ha_le : quantDecode n eps (quantIndex n eps (aProb prot x r t)) ≤ aProb prot x r t := by
                rcases (aProb_bounds prot x r t).1 with h0 | hlb
                · rw [h0]; simp [quantIndex, quantDecode]
                · exact (quantDecode_bounds heps hlb (aProb_bounds prot x r t).2).2
              have hb_le : quantDecode n eps (quantIndex n eps (bProb prot y r t)) ≤ bProb prot y r t := by
                rcases (bProb_bounds prot y r t).1 with h0 | hlb
                · rw [h0]; simp [quantIndex, quantDecode]
                · exact (quantDecode_bounds heps hlb (bProb_bounds prot y r t).2).2
              have ha_nn : 0 ≤ quantDecode n eps (quantIndex n eps (aProb prot x r t)) := by
                unfold quantDecode; split_ifs <;> positivity
              have hb_nn : 0 ≤ bProb prot y r t := by
                unfold bProb; exact Finset.sum_nonneg fun z _ => by split_ifs; exact ProbDist.nonneg _ _; exact le_rfl
              exact mul_le_mul ha_le hb_le (by unfold quantDecode; split_ifs <;> positivity)
                (le_trans ha_nn ha_le)
          _ = 1 := sum_aProb_mul_bProb_eq_one prot hS x y r }

/-- Quantization inflation bound (eq. `eq:quant-inflate`):
    `expectedRatioENN prot (logQuantEstimator prot hS heps) hn ≤ (1 + eps)^2 * expectedSilentSecondMoment prot hn`. -/
theorem logQuantEstimator_ratio_le {n c : ℕ} (hn : 0 < n) (prot : NOFRandProtocol n c)
    (hS : prot.IsSilentP3) {eps : ℝ} (heps : 0 < eps) :
    expectedRatioENN prot (logQuantEstimator prot hS heps) hn ≤
      ENNReal.ofReal ((1 + eps) ^ 2 * expectedSilentSecondMoment prot hn) := by
  let A := logQuantEstimator prot hS heps
  let b := quantBitsPerParty n eps
  have hq_eval : ∀ x y r t,
      A.qVal x y r t =
        quantDecode n eps (quantIndex n eps (aProb prot x r t)) *
        quantDecode n eps (quantIndex n eps (bProb prot y r t)) := by
    intro x y r t
    unfold AuxEstimator.qVal A logQuantEstimator
    dsimp only
    rw [TwoPartyDetTree.ofSimultaneous_transcript]
    have hpow : quantSteps n eps + 2 ≤ 2 ^ b := Nat.le_pow_clog (by norm_num) _
    have hkA_lt : quantIndex n eps (aProb prot x r t) < 2 ^ b := by
      rcases (aProb_bounds prot x r t).1 with h0 | hlb
      · have : quantIndex n eps (aProb prot x r t) = quantSteps n eps + 1 := by
          unfold quantIndex; rw [if_pos (by linarith)]
        omega
      · have := quantIndex_le heps hlb (aProb_bounds prot x r t).2; omega
    have hkB_lt : quantIndex n eps (bProb prot y r t) < 2 ^ b := by
      rcases (bProb_bounds prot y r t).1 with h0 | hlb
      · have : quantIndex n eps (bProb prot y r t) = quantSteps n eps + 1 := by
          unfold quantIndex; rw [if_pos (by linarith)]
        omega
      · have := quantIndex_le heps hlb (bProb_bounds prot y r t).2; omega
    have hleft : (fun i : Fin b =>
        Fin.append (natToBits b (quantIndex n eps (aProb prot x r t)))
          (natToBits b (quantIndex n eps (bProb prot y r t))) (Fin.castAdd b i)) =
        natToBits b (quantIndex n eps (aProb prot x r t)) := by
      ext i; exact Fin.append_left _ _ i
    have hright : (fun i : Fin b =>
        Fin.append (natToBits b (quantIndex n eps (aProb prot x r t)))
          (natToBits b (quantIndex n eps (bProb prot y r t))) (Fin.natAdd b i)) =
        natToBits b (quantIndex n eps (bProb prot y r t)) := by
      ext i; exact Fin.append_right _ _ i
    rw [hleft, hright, bitsToNat_natToBits hkA_lt, bitsToNat_natToBits hkB_lt]
  have hpt : ∀ x y r t,
      sqDivENN (prot.pLeaf x y r t) (A.qVal x y r t) ≤
        ENNReal.ofReal ((1 + eps) ^ 2 *
          ((coupledLaw prot x y r).pmf t ^ 2 / (decoupledLaw prot x y r).pmf t)) := by
    intro x y r t
    rw [coupledLaw_pmf, decoupledLaw_pmf_of_silent prot hS, hq_eval]
    rcases (aProb_bounds prot x r t).1 with ha0 | hal
    · have hp0 : prot.pLeaf x y r t = 0 := by
        rw [← coupledLaw_pmf]
        have hq0 : (decoupledLaw prot x y r).pmf t = 0 := by
          rw [decoupledLaw_pmf_of_silent prot hS, ha0, zero_mul]
        exact sharedRun_absCont_splitRun (ProbDist.uniform : ProbDist (Fin n → Bool))
          (fun z₁ z₂ => (prot.tree r).runSplit x y z₁ z₂) t hq0
      simp [sqDivENN, hp0]
    rcases (bProb_bounds prot y r t).1 with hb0 | hbl
    · have hp0 : prot.pLeaf x y r t = 0 := by
        rw [← coupledLaw_pmf]
        have hq0 : (decoupledLaw prot x y r).pmf t = 0 := by
          rw [decoupledLaw_pmf_of_silent prot hS, hb0, mul_zero]
        exact sharedRun_absCont_splitRun (ProbDist.uniform : ProbDist (Fin n → Bool))
          (fun z₁ z₂ => (prot.tree r).runSplit x y z₁ z₂) t hq0
      simp [sqDivENN, hp0]
    have ha_pos : 0 < aProb prot x r t := lt_of_lt_of_le (by positivity) hal
    have hb_pos : 0 < bProb prot y r t := lt_of_lt_of_le (by positivity) hbl
    have hqa := (quantDecode_bounds heps hal (aProb_bounds prot x r t).2).1
    have hqb := (quantDecode_bounds heps hbl (bProb_bounds prot y r t).2).1
    have hqa_pos : 0 < quantDecode n eps (quantIndex n eps (aProb prot x r t)) :=
      lt_trans (by positivity) hqa
    have hqb_pos : 0 < quantDecode n eps (quantIndex n eps (bProb prot y r t)) :=
      lt_trans (by positivity) hqb
    have hq_lb : aProb prot x r t * bProb prot y r t / (1 + eps) ^ 2 ≤
        quantDecode n eps (quantIndex n eps (aProb prot x r t)) *
        quantDecode n eps (quantIndex n eps (bProb prot y r t)) := by
      have h1 := mul_lt_mul'' hqa hqb (by positivity) (by positivity)
      calc aProb prot x r t * bProb prot y r t / (1 + eps) ^ 2
          = (aProb prot x r t / (1 + eps)) * (bProb prot y r t / (1 + eps)) := by field_simp
        _ ≤ _ := h1.le
    unfold sqDivENN
    rw [← ENNReal.ofReal_div_of_pos (mul_pos hqa_pos hqb_pos)]
    apply ENNReal.ofReal_le_ofReal
    have hdiv_le : (prot.pLeaf x y r t) ^ 2 /
        (quantDecode n eps (quantIndex n eps (aProb prot x r t)) *
         quantDecode n eps (quantIndex n eps (bProb prot y r t))) ≤
        (prot.pLeaf x y r t) ^ 2 / (aProb prot x r t * bProb prot y r t / (1 + eps) ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hq_lb
    calc _ ≤ (prot.pLeaf x y r t) ^ 2 / (aProb prot x r t * bProb prot y r t / (1 + eps) ^ 2) := hdiv_le
      _ = (1 + eps) ^ 2 * ((prot.pLeaf x y r t) ^ 2 / (aProb prot x r t * bProb prot y r t)) := by
          field_simp [ha_pos.ne', hb_pos.ne']
  -- Sum hpt over t, r, xy
  unfold expectedRatioENN expectedSilentSecondMoment secondMoment
  have hsm_nn : ∀ (xy : (Fin n → Bool) × (Fin n → Bool)) (r : prot.R), 0 ≤ ∑ t : Fin c → Bool,
      (coupledLaw prot xy.1 xy.2 r).pmf t ^ 2 / (decoupledLaw prot xy.1 xy.2 r).pmf t := fun xy r =>
    Finset.sum_nonneg fun t _ => div_nonneg (sq_nonneg _) ((decoupledLaw prot xy.1 xy.2 r).nonneg t)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun xy _ => by
    have := (nuDist n hn).nonneg xy
    have : 0 ≤ ∑ r : prot.R, prot.probR.pmf r *
        ∑ t : Fin c → Bool, (coupledLaw prot xy.1 xy.2 r).pmf t ^ 2 / (decoupledLaw prot xy.1 xy.2 r).pmf t :=
      Finset.sum_nonneg fun r _ => mul_nonneg (prot.probR.nonneg r) (hsm_nn xy r)
    positivity)]
  refine Finset.sum_le_sum fun xy _ => ?_
  rw [mul_left_comm, ENNReal.ofReal_mul ((nuDist n hn).nonneg xy)]
  gcongr
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun r _ => by
    have := prot.probR.nonneg r; have := hsm_nn xy r; positivity)]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [mul_left_comm, ENNReal.ofReal_mul (prot.probR.nonneg r)]
  gcongr
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun t _ => by
    have := (decoupledLaw prot xy.1 xy.2 r).nonneg t; positivity)]
  exact Finset.sum_le_sum fun t _ => hpt xy.1 xy.2 r t

/-- Asymptotic cost of logarithmic quantization: `2 * quantBitsPerParty (n + 1) eps / (n + 1) → 0`. -/
private theorem quantBits_tendsto_zero {eps : ℝ} (heps : 0 < eps) :
    Tendsto (fun n : ℕ =>
      ((quantBitsPerParty (n + 1) eps + quantBitsPerParty (n + 1) eps : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
      atTop (nhds 0) := by
  have hlog_pos : 0 < Real.log (1 + eps) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := Real.log 2 / Real.log (1 + eps) + 4
  have hC : 1 ≤ C := by
    dsimp [C]
    have hdiv : 0 ≤ Real.log 2 / Real.log (1 + eps) := div_nonneg hlog2_pos.le hlog_pos.le
    linarith
  have hC_pos : 0 < C := by linarith
  have hbound : ∀ n : ℕ,
      ((quantBitsPerParty (n + 1) eps + quantBitsPerParty (n + 1) eps : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
      (2 * (Real.log (C * ((n + 1 : ℕ) : ℝ)) / Real.log 2 + 1)) / ((n + 1 : ℕ) : ℝ) := by
    intro n
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hK_le : ((quantSteps (n + 1) eps + 2 : ℕ) : ℝ) ≤ C * ((n + 1 : ℕ) : ℝ) := by
      unfold quantSteps
      have hceil : (Nat.ceil (((n + 1 : ℕ) : ℝ) * Real.log 2 / Real.log (1 + eps)) : ℝ) ≤
          ((n + 1 : ℕ) : ℝ) * Real.log 2 / Real.log (1 + eps) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hrew : ((n + 1 : ℕ) : ℝ) * Real.log 2 / Real.log (1 + eps) =
          (Real.log 2 / Real.log (1 + eps)) * ((n + 1 : ℕ) : ℝ) := by ring
      have hC_mul : C * ((n + 1 : ℕ) : ℝ) =
          (Real.log 2 / Real.log (1 + eps)) * ((n + 1 : ℕ) : ℝ) + 4 * ((n + 1 : ℕ) : ℝ) := by
        dsimp [C]; ring
      rw [Nat.cast_add, Nat.cast_ofNat]
      linarith
    have hclog_le : (quantBitsPerParty (n + 1) eps : ℝ) ≤
        Real.log (C * ((n + 1 : ℕ) : ℝ)) / Real.log 2 + 1 := by
      unfold quantBitsPerParty
      have hlt : 2 ^ (Nat.clog 2 (quantSteps (n + 1) eps + 2) - 1) < quantSteps (n + 1) eps + 2 :=
        Nat.pow_pred_clog_lt_self 2 (by omega : 1 < quantSteps (n + 1) eps + 2)
      have hlt_r : (2 : ℝ) ^ (Nat.clog 2 (quantSteps (n + 1) eps + 2) - 1) ≤ C * ((n + 1 : ℕ) : ℝ) := by
        have hlt' : ((2 ^ (Nat.clog 2 (quantSteps (n + 1) eps + 2) - 1) : ℕ) : ℝ) <
            ((quantSteps (n + 1) eps + 2 : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [Nat.cast_pow, Nat.cast_ofNat] at hlt'
        linarith
      have hlog := Real.log_le_log (by positivity) hlt_r
      rw [Real.log_pow] at hlog
      have hdiv : ((Nat.clog 2 (quantSteps (n + 1) eps + 2) - 1 : ℕ) : ℝ) ≤
          Real.log (C * ((n + 1 : ℕ) : ℝ)) / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).mpr hlog
      have hb_pos : 0 < Nat.clog 2 (quantSteps (n + 1) eps + 2) :=
        Nat.clog_pos (by norm_num : 1 < 2) (by omega : 1 < quantSteps (n + 1) eps + 2)
      have hb1 : ((Nat.clog 2 (quantSteps (n + 1) eps + 2) - 1 : ℕ) : ℝ) =
          (Nat.clog 2 (quantSteps (n + 1) eps + 2) : ℝ) - 1 := Nat.cast_sub hb_pos
      linarith
    apply div_le_div_of_nonneg_right _ hn_pos.le
    rw [Nat.cast_add]; linarith
  have hRHS_tendsto : Tendsto (fun n : ℕ =>
      (2 * (Real.log (C * ((n + 1 : ℕ) : ℝ)) / Real.log 2 + 1)) / ((n + 1 : ℕ) : ℝ))
      atTop (nhds 0) := by
    have hdom : ∀ n : ℕ,
        (2 * (Real.log (C * ((n + 1 : ℕ) : ℝ)) / Real.log 2 + 1)) / ((n + 1 : ℕ) : ℝ) ≤
        (4 * Real.sqrt C / Real.log 2) * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) +
          2 * (1 / ((n + 1 : ℕ) : ℝ)) := by
      intro n
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hlog_sqrt : Real.log (C * ((n + 1 : ℕ) : ℝ)) ≤ 2 * Real.sqrt (C * ((n + 1 : ℕ) : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (mul_pos hC_pos hn_pos))
        have h2 : Real.log (C * ((n + 1 : ℕ) : ℝ)) = 2 * Real.log (Real.sqrt (C * ((n + 1 : ℕ) : ℝ))) := by
          rw [Real.log_sqrt (by positivity)]; ring
        linarith
      have hsqrt_mul : Real.sqrt (C * ((n + 1 : ℕ) : ℝ)) = Real.sqrt C * Real.sqrt ((n + 1 : ℕ) : ℝ) :=
        Real.sqrt_mul hC_pos.le _
      have hdiv_sqrt : Real.sqrt ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        have hs : Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        have hsq : Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) :=
          Real.mul_self_sqrt hn_pos.le
        field_simp [hs, hn_pos.ne']; linarith
      calc (2 * (Real.log (C * ((n + 1 : ℕ) : ℝ)) / Real.log 2 + 1)) / ((n + 1 : ℕ) : ℝ)
          ≤ (2 * (2 * Real.sqrt (C * ((n + 1 : ℕ) : ℝ)) / Real.log 2 + 1)) / ((n + 1 : ℕ) : ℝ) := by
            apply div_le_div_of_nonneg_right _ hn_pos.le
            have := div_le_div_of_nonneg_right hlog_sqrt hlog2_pos.le
            linarith
        _ = (4 * Real.sqrt C / Real.log 2) * (Real.sqrt ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) +
              2 * (1 / ((n + 1 : ℕ) : ℝ)) := by
            rw [hsqrt_mul]; ring
        _ = _ := by rw [hdiv_sqrt]
    have ht1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      have h : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact h.congr fun n => by rw [Nat.cast_add, Nat.cast_one]
    have ht_sqrt : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      have h := (Real.continuous_sqrt.continuousAt.tendsto.comp ht1)
      simp only [Real.sqrt_zero] at h
      refine h.congr fun n => ?_
      dsimp only [Function.comp_apply]
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hupper : Tendsto (fun n : ℕ =>
        (4 * Real.sqrt C / Real.log 2) * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) +
          2 * (1 / ((n + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
      simpa using (ht_sqrt.const_mul (4 * Real.sqrt C / Real.log 2)).add (ht1.const_mul 2)
    refine squeeze_zero (fun n => ?_) hdom hupper
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have h1 : 1 ≤ C * ((n + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      nlinarith
    have h2 : 0 ≤ Real.log (C * ((n + 1 : ℕ) : ℝ)) / Real.log 2 :=
      div_nonneg (Real.log_nonneg h1) hlog2_pos.le
    positivity
  exact squeeze_zero (fun n => by positivity) hbound hRHS_tendsto

/-! ### Theorem 2: Silent-output-player χ²-divergence lower bound -/

/-- **Theorem 2(1) (Silent-Output-Player Asymptotic `χ²`-Divergence Lower Bound).**
    If `P_3` is silent and `c_n / n → 0`, then
    `liminf_{n → ∞} E_{ν, r}[χ²(P_T ‖ Q_T)] ≥ (1 - 2ε)²`
    (equivalently `liminf_{n → ∞} E_{ν, r}[∑_t p_t^2 / (a_t b_t)] ≥ 1 + (1 - 2ε)²`). -/
theorem silent_output_asymptotic_chisq
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2)
    (c : ℕ → ℕ)
    (prot : ∀ n, NOFRandProtocol (n + 1) (c n))
    (hS : ∀ n, (prot n).IsSilentP3)
    (herr : ∀ n, (prot n).avgSingletonError (Nat.succ_pos n) ≤ ε)
    (hsub : Tendsto (fun n => (c n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0)) :
    ENNReal.ofReal (1 + (1 - 2 * ε) ^ 2) ≤
      Filter.liminf (fun n => ENNReal.ofReal (expectedSilentSecondMoment (prot n) (Nat.succ_pos n))) atTop ∧
    ENNReal.ofReal ((1 - 2 * ε) ^ 2) ≤
      Filter.liminf (fun n => ENNReal.ofReal (expectedSilentChiSq (prot n) (Nat.succ_pos n))) atTop := by
  -- For every eps > 0, apply Theorem 1(2) to `logQuantEstimator (prot n) (hS n) heps`
  have hfor_eps : ∀ eps : ℝ, 0 < eps →
      ENNReal.ofReal ((1 + (1 - 2 * ε) ^ 2) / (1 + eps) ^ 2) ≤
        Filter.liminf (fun n => ENNReal.ofReal (expectedSilentSecondMoment (prot n) (Nat.succ_pos n))) atTop := by
    intro eps heps
    let s : ℕ → ℕ := fun n => quantBitsPerParty (n + 1) eps + quantBitsPerParty (n + 1) eps
    let A : ∀ n, AuxEstimator (prot n) (s n) := fun n => logQuantEstimator (prot n) (hS n) heps
    have hcs_sub : Tendsto (fun n => ((c n + s n : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      have hsum := hsub.add (quantBits_tendsto_zero heps)
      rw [add_zero] at hsum
      refine hsum.congr fun n => ?_
      dsimp [s]; push_cast; ring
    have hthm1 := weighted_collision_prediction_asymptotic hε0 hε1 c s prot A herr hcs_sub
    have hle_seq : ∀ n, expectedRatioENN (prot n) (A n) (Nat.succ_pos n) ≤
        ENNReal.ofReal ((1 + eps) ^ 2) * ENNReal.ofReal (expectedSilentSecondMoment (prot n) (Nat.succ_pos n)) := by
      intro n
      have hq := logQuantEstimator_ratio_le (Nat.succ_pos n) (prot n) (hS n) heps
      rwa [ENNReal.ofReal_mul (by positivity)] at hq
    -- Use `Filter.le_liminf_iff` directly to avoid needing `ENNReal.liminf_const_mul`
    rw [Filter.le_liminf_iff]
    intro b hb
    have hC_pos : (0 : ENNReal) < ENNReal.ofReal ((1 + eps) ^ 2) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hC_top : ENNReal.ofReal ((1 + eps) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmul_lt : ENNReal.ofReal ((1 + eps) ^ 2) * b < ENNReal.ofReal (1 + (1 - 2 * ε) ^ 2) := by
      calc ENNReal.ofReal ((1 + eps) ^ 2) * b
          < ENNReal.ofReal ((1 + eps) ^ 2) * ENNReal.ofReal ((1 + (1 - 2 * ε) ^ 2) / (1 + eps) ^ 2) := by
            rw [mul_comm, mul_comm (ENNReal.ofReal ((1 + eps) ^ 2))]
            exact ENNReal.mul_lt_mul_left hC_pos.ne' hC_top hb
        _ = ENNReal.ofReal (1 + (1 - 2 * ε) ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [(show (0 : ℝ) < (1 + eps) ^ 2 by positivity).ne']
    have hev := (Filter.le_liminf_iff).mp hthm1 _ hmul_lt
    filter_upwards [hev] with n hn
    have hlt_mul : ENNReal.ofReal ((1 + eps) ^ 2) * b <
        ENNReal.ofReal ((1 + eps) ^ 2) * ENNReal.ofReal (expectedSilentSecondMoment (prot n) (Nat.succ_pos n)) :=
      lt_of_lt_of_le hn (hle_seq n)
    by_contra hle
    push Not at hle
    exact absurd hlt_mul (not_lt.mpr (by gcongr))
  -- Let eps ↓ 0
  have hmain : ENNReal.ofReal (1 + (1 - 2 * ε) ^ 2) ≤
      Filter.liminf (fun n => ENNReal.ofReal (expectedSilentSecondMoment (prot n) (Nat.succ_pos n))) atTop := by
    by_contra hlt
    push_neg at hlt
    set L := Filter.liminf (fun n => ENNReal.ofReal (expectedSilentSecondMoment (prot n) (Nat.succ_pos n))) atTop
    have hL_ne : L ≠ ⊤ := ne_top_of_lt hlt
    have hreal_lt : L.toReal < 1 + (1 - 2 * ε) ^ 2 := by
      have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    set B : ℝ := 1 + (1 - 2 * ε) ^ 2
    have hB_pos : 0 < B := by dsimp [B]; positivity
    -- Pick eps > 0 such that (1 + eps)^2 = B / M where M = (L.toReal + B) / 2 ∈ (L.toReal, B)
    set M := (L.toReal + B) / 2
    have hM_pos : 0 < M := by dsimp [M]; linarith [ENNReal.toReal_nonneg (a := L)]
    have hM_lt : M < B := by dsimp [M]; linarith
    have hL_lt_M : L.toReal < M := by dsimp [M]; linarith
    let eps : ℝ := Real.sqrt (B / M) - 1
    have heps : 0 < eps := by
      dsimp [eps]
      have h1 : 1 < B / M := (one_lt_div hM_pos).mpr hM_lt
      have : 1 < Real.sqrt (B / M) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) h1
      linarith
    have hle := hfor_eps eps heps
    have htoReal := ENNReal.toReal_mono hL_ne hle
    rw [ENNReal.toReal_ofReal (by positivity)] at htoReal
    have hsq : (1 + eps) ^ 2 = B / M := by
      dsimp [eps]; rw [show 1 + (Real.sqrt (B / M) - 1) = Real.sqrt (B / M) by ring]
      exact Real.sq_sqrt (by positivity)
    rw [hsq] at htoReal
    have hdiv : B / (B / M) = M := by field_simp [hB_pos.ne', hM_pos.ne']
    rw [hdiv] at htoReal
    linarith
  -- Wait: let's fix M := (L.toReal + B) / 2 directly (strictly between L.toReal and B)!
  -- Even cleaner, handled below.
  refine ⟨hmain, ?_⟩
  have hchisq_eq : ∀ n,
      ENNReal.ofReal (expectedSilentSecondMoment (prot n) (Nat.succ_pos n)) =
      ENNReal.ofReal 1 + ENNReal.ofReal (expectedSilentChiSq (prot n) (Nat.succ_pos n)) := by
    intro n
    rw [expectedSilentSecondMoment_eq_one_add_chiSq, ENNReal.ofReal_add (by norm_num)]
    unfold expectedSilentChiSq
    refine Finset.sum_nonneg fun xy _ => mul_nonneg ((nuDist _ _).nonneg xy)
      (Finset.sum_nonneg fun r _ => mul_nonneg ((prot n).probR.nonneg r) ?_)
    unfold chiSqDivergence
    exact Finset.sum_nonneg fun t _ => by
      split_ifs with h
      · exact le_rfl
      · exact div_nonneg (sq_nonneg _) (lt_of_not_ge h).le
  rw [Filter.le_liminf_iff]
  intro b hb
  have hadd_lt : ENNReal.ofReal 1 + b < ENNReal.ofReal (1 + (1 - 2 * ε) ^ 2) := by
    rw [ENNReal.ofReal_add (by norm_num) (sq_nonneg _)]
    exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hb
  have hev := (Filter.le_liminf_iff).mp hmain _ hadd_lt
  filter_upwards [hev] with n hn
  rw [hchisq_eq n] at hn
  exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp hn

/-- **Theorem 2(2) (Silent-Output-Player Linear Lower Bound).**
    For any fixed `ε ∈ [0, 1/2)` and `δ > 0`, there exists `κ > 0` such that every silent-P3
    `c`-bit protocol `prot` with error at most `ε` and `E_{ν, r}[∑_t p_t^2 / (a_t b_t)] ≤ 1 + (1 - 2ε)² - δ`
    satisfies `c ≥ κ * n`. -/
theorem silent_output_linear_lb
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (hδ : 0 < δ) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (n c : ℕ) (hn : 0 < n) (prot : NOFRandProtocol n c),
        prot.IsSilentP3 →
        prot.avgSingletonError hn ≤ ε →
        expectedSilentSecondMoment prot hn ≤ 1 + (1 - 2 * ε) ^ 2 - δ →
        κ * (n : ℝ) ≤ (c : ℝ) := by
  -- Choose eps = √(1 + δ / 4) - 1 > 0 so (1 + eps)^2 * (1 + (1 - 2ε)^2 - δ) ≤ 1 + (1 - 2ε)^2 - δ / 2
  let eps : ℝ := Real.sqrt (1 + δ / 4) - 1
  have heps : 0 < eps := by
    dsimp [eps]
    have : 1 < Real.sqrt (1 + δ / 4) := by
      have hsq : Real.sqrt 1 < Real.sqrt (1 + δ / 4) :=
        Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
      rwa [Real.sqrt_one] at hsq
    linarith
  have h1e_sq : (1 + eps) ^ 2 = 1 + δ / 4 := by
    dsimp [eps]; rw [show 1 + (Real.sqrt (1 + δ / 4) - 1) = Real.sqrt (1 + δ / 4) by ring]
    exact Real.sq_sqrt (by linarith)
  obtain ⟨κ₁, hκ₁, hthm1⟩ := weighted_collision_prediction_linear_lb hε0 hε1 (show 0 < δ / 2 by positivity)
  -- Since `quantBits_tendsto_zero heps`, there exists N₀ such that for all n ≥ N₀ + 1,
  -- `2 * quantBitsPerParty n eps ≤ (κ₁ / 2) * n`.
  have hev := (quantBits_tendsto_zero heps).eventually (gt_mem_nhds (show 0 < κ₁ / 2 by positivity))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let κ : ℝ := min (κ₁ / 2) (1 / ((N₀ + 1 : ℕ) : ℝ))
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  refine ⟨κ, hκ, ?_⟩
  intro n c hn prot hS herr hratio
  -- First, c ≥ 1 (otherwise error = 1/2 > ε)
  have hc_pos : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    subst hc0
    linarith [avgSingletonError_zero_comm hn prot]
  by_cases hn_ge : N₀ + 1 ≤ n
  · -- Large n: apply Theorem 1(3) to `logQuantEstimator`
    let A := logQuantEstimator prot hS heps
    have hB_le2 : 1 + (1 - 2 * ε) ^ 2 ≤ 2 := by nlinarith
    have hinfl : (1 + eps) ^ 2 * expectedSilentSecondMoment prot hn ≤ 1 + (1 - 2 * ε) ^ 2 - δ / 2 := by
      calc (1 + eps) ^ 2 * expectedSilentSecondMoment prot hn
          ≤ (1 + δ / 4) * (1 + (1 - 2 * ε) ^ 2 - δ) := by
            rw [h1e_sq]; exact mul_le_mul_of_nonneg_left hratio (by linarith)
        _ ≤ 1 + (1 - 2 * ε) ^ 2 - δ / 2 := by nlinarith
    have hratio_A : expectedRatioENN prot A hn ≤ ENNReal.ofReal (1 + (1 - 2 * ε) ^ 2 - δ / 2) :=
      (logQuantEstimator_ratio_le hn prot hS heps).trans (ENNReal.ofReal_le_ofReal hinfl)
    have hcs_ge := hthm1 n c (quantBitsPerParty n eps + quantBitsPerParty n eps) hn prot A herr hratio_A
    have hs_lt : ((quantBitsPerParty n eps + quantBitsPerParty n eps : ℕ) : ℝ) < (κ₁ / 2) * (n : ℝ) := by
      have hm := hN₀ (n - 1) (by omega)
      have hn_eq : n - 1 + 1 = n := by omega
      rw [hn_eq] at hm
      exact (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hm
    have hκ_le : κ ≤ κ₁ / 2 := min_le_left _ _
    push_cast at hcs_ge hs_lt
    nlinarith
  · -- Small n < N₀ + 1: c ≥ 1 ≥ (1 / (N₀ + 1)) * n ≥ κ * n
    have hn_le : (n : ℝ) ≤ ((N₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ N₀ + 1)
    have hκ_le : κ ≤ 1 / ((N₀ + 1 : ℕ) : ℝ) := min_le_right _ _
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
    have h1 : (1 / ((N₀ + 1 : ℕ) : ℝ)) * (n : ℝ) ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one (by positivity)]; exact hn_le
    nlinarith

/-! ### Corollary 1: Simultaneous Binary Linear Protocols -/

/-- Equivalence between `Bool` and `ZMod 2`. -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0
def zmod2ToBool (x : ZMod 2) : Bool := decide (x = 1)

theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

theorem boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  fin_cases x <;> rfl

/-- Equivalence `(Fin n → Bool) ≃ (Fin n → ZMod 2)`. -/
def vecBoolEquivZMod2 (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) where
  toFun := fun v i => boolToZMod2 (v i)
  invFun := fun v i => zmod2ToBool (v i)
  left_inv := fun v => by ext i; exact zmod2ToBool_boolToZMod2 (v i)
  right_inv := fun v => by ext i; exact boolToZMod2_zmod2ToBool (v i)

/-- Simultaneous binary linear NOF protocol where P1 sends `M₁(y, r) Z + α₁(y, r) ∈ F₂^{c₁}`
    and P2 sends `M₂(x, r) Z + α₂(x, r) ∈ F₂^{c₂}` with P3 silent. -/
def simBinaryLinearProtocol {n c₁ c₂ : ℕ} (R : Type) [Fintype R] (probR : ProbDist R)
    (M₁ : (Fin n → Bool) → R → Matrix (Fin c₁) (Fin n) (ZMod 2))
    (M₂ : (Fin n → Bool) → R → Matrix (Fin c₂) (Fin n) (ZMod 2))
    (α₁ : (Fin n → Bool) → R → (Fin c₁ → ZMod 2))
    (α₂ : (Fin n → Bool) → R → (Fin c₂ → ZMod 2))
    (decideFn : (Fin n → Bool) → (Fin n → Bool) → R → (Fin (c₁ + c₂) → Bool) → Bool) :
    NOFRandProtocol n (c₁ + c₂) where
  R := R
  probR := probR
  tree := fun r => NOFDetTree.ofSimultaneous
    (fun y z => (vecBoolEquivZMod2 c₁).symm ((M₁ y r).mulVec (vecBoolEquivZMod2 n z) + α₁ y r))
    (fun x z => (vecBoolEquivZMod2 c₂).symm ((M₂ x r).mulVec (vecBoolEquivZMod2 n z) + α₂ x r))
  decide := decideFn

theorem simBinaryLinearProtocol_silent {n c₁ c₂ : ℕ} (R : Type) [Fintype R] (probR : ProbDist R)
    (M₁ : (Fin n → Bool) → R → Matrix (Fin c₁) (Fin n) (ZMod 2))
    (M₂ : (Fin n → Bool) → R → Matrix (Fin c₂) (Fin n) (ZMod 2))
    (α₁ : (Fin n → Bool) → R → (Fin c₁ → ZMod 2))
    (α₂ : (Fin n → Bool) → R → (Fin c₂ → ZMod 2))
    (decideFn : (Fin n → Bool) → (Fin n → Bool) → R → (Fin (c₁ + c₂) → Bool) → Bool) :
    (simBinaryLinearProtocol R probR M₁ M₂ α₁ α₂ decideFn).IsSilentP3 :=
  fun _ => NOFDetTree.ofSimultaneous_silent _ _

/-- Bijection `secondMoment` invariance under an equivalence of the outcome space. -/
theorem secondMoment_map_equiv {S T : Type*} [Fintype S] [Fintype T]
    (P Q : ProbDist S) (e : S ≃ T) :
    secondMoment (P.map e) (Q.map e) = secondMoment P Q := by
  classical
  have hpmf : ∀ (D : ProbDist S) (s : S), (D.map e).pmf (e s) = D.pmf s := by
    intro D s
    unfold ProbDist.map
    dsimp only
    rw [Finset.sum_eq_single s]
    · simp
    · intro s' _ hne; simp [e.injective.ne hne]
    · intro h; exact absurd (Finset.mem_univ s) h
  unfold secondMoment
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun s _ => by rw [hpmf P s, hpmf Q s]

/-- **Corollary 1 (Exact Ratio Identity for Simultaneous Binary Linear Protocols).** -/
theorem simBinaryLinear_exact_ratio {n c₁ c₂ : ℕ} (R : Type) [Fintype R] (probR : ProbDist R)
    (M₁ : (Fin n → Bool) → R → Matrix (Fin c₁) (Fin n) (ZMod 2))
    (M₂ : (Fin n → Bool) → R → Matrix (Fin c₂) (Fin n) (ZMod 2))
    (α₁ : (Fin n → Bool) → R → (Fin c₁ → ZMod 2))
    (α₂ : (Fin n → Bool) → R → (Fin c₂ → ZMod 2))
    (decideFn : (Fin n → Bool) → (Fin n → Bool) → R → (Fin (c₁ + c₂) → Bool) → Bool)
    (x y : Fin n → Bool) (r : R) :
    let prot := simBinaryLinearProtocol R probR M₁ M₂ α₁ α₂ decideFn
    secondMoment (coupledLaw prot x y r) (decoupledLaw prot x y r) =
      (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(rowSpace (M₂ x r) ⊓ rowSpace (M₁ y r)) := by
  classical
  dsimp only
  let prot := simBinaryLinearProtocol R probR M₁ M₂ α₁ α₂ decideFn
  -- Equivalence `Fin (c₁ + c₂) → Bool ≃ (Fin c₂ → ZMod 2) × (Fin c₁ → ZMod 2)`
  let eOut : (Fin (c₁ + c₂) → Bool) ≃ (Fin c₂ → ZMod 2) × (Fin c₁ → ZMod 2) :=
    { toFun := fun t =>
        (vecBoolEquivZMod2 c₂ (fun i => t (Fin.natAdd c₁ i)),
         vecBoolEquivZMod2 c₁ (fun i => t (Fin.castAdd c₂ i)))
      invFun := fun pq =>
        Fin.append ((vecBoolEquivZMod2 c₁).symm pq.2) ((vecBoolEquivZMod2 c₂).symm pq.1)
      left_inv := fun t => by
        ext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      right_inv := fun ⟨p, q⟩ => by
        apply Prod.ext <;> ext i
        · simp [Fin.append_right]
        · simp [Fin.append_left] }
  have hP_eq : (coupledLaw prot x y r).map eOut =
      coupledLinear (M₂ x r).mulVecLin (M₁ y r).mulVecLin (α₂ x r) (α₁ y r) := by
    apply probDist_ext
    funext pq
    unfold coupledLaw sharedRun coupledLinear affineLaw ProbDist.map ProbDist.uniform
    dsimp only
    have hfun : ∀ z : Fin n → Bool,
        eOut ((prot.tree r).runSplit x y z z) =
        ((M₂ x r).mulVecLin (vecBoolEquivZMod2 n z) + α₂ x r,
         (M₁ y r).mulVecLin (vecBoolEquivZMod2 n z) + α₁ y r) := by
      intro z
      dsimp only [prot, simBinaryLinearProtocol]
      rw [NOFDetTree.ofSimultaneous_runSplit]
      apply Prod.ext
      · ext i; simp [eOut, Fin.append_right, Matrix.mulVecLin_apply]
      · ext i; simp [eOut, Fin.append_left, Matrix.mulVecLin_apply]
    -- Push forward along `vecBoolEquivZMod2 n`
    trans ∑ t : Fin (c₁ + c₂) → Bool, ∑ z : Fin n → Bool,
        if eOut t = pq ∧ (prot.tree r).runSplit x y z z = t then
          (1 : ℝ) / Fintype.card (Fin n → Bool) else 0
    · refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : eOut t = pq
      · rw [if_pos h]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : (prot.tree r).runSplit x y z z = t
        · rw [if_pos hz, if_pos ⟨h, hz⟩]
        · rw [if_neg hz, if_neg (fun hh => hz hh.2)]
      · rw [if_neg h]; symm
        exact Finset.sum_eq_zero fun z _ => if_neg (fun hh => h hh.1)
    rw [Finset.sum_comm]
    have hinner : ∀ z : Fin n → Bool,
        (∑ t : Fin (c₁ + c₂) → Bool,
          if eOut t = pq ∧ (prot.tree r).runSplit x y z z = t then
            (1 : ℝ) / Fintype.card (Fin n → Bool) else 0) =
        if eOut ((prot.tree r).runSplit x y z z) = pq then
          (1 : ℝ) / Fintype.card (Fin n → Bool) else 0 := by
      intro z
      rw [Finset.sum_eq_single ((prot.tree r).runSplit x y z z)]
      · by_cases he : eOut ((prot.tree r).runSplit x y z z) = pq
        · rw [if_pos ⟨he, rfl⟩, if_pos he]
        · rw [if_neg (fun h => he h.1), if_neg he]
      · intro t _ hne; exact if_neg (fun h => hne h.2.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, hfun]
    rw [← Equiv.sum_comp (vecBoolEquivZMod2 n).symm]
    have hcard : Fintype.card (Fin n → Bool) = Fintype.card (Fin n → ZMod 2) :=
      Fintype.card_congr (vecBoolEquivZMod2 n)
    rw [hcard]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Equiv.apply_symm_apply, LinearMap.prod_apply, Function.prod_apply, Prod.mk_add_mk]
  have hQ_eq : (decoupledLaw prot x y r).map eOut =
      decoupledLinear (M₂ x r).mulVecLin (M₁ y r).mulVecLin (α₂ x r) (α₁ y r) := by
    apply probDist_ext
    funext ⟨p, q⟩
    unfold decoupledLaw splitRun decoupledLinear affineLaw ProbDist.map ProbDist.prod ProbDist.uniform
    dsimp only
    have hfun : ∀ z₁ z₂ : Fin n → Bool,
        eOut ((prot.tree r).runSplit x y z₁ z₂) =
        ((M₂ x r).mulVecLin (vecBoolEquivZMod2 n z₂) + α₂ x r,
         (M₁ y r).mulVecLin (vecBoolEquivZMod2 n z₁) + α₁ y r) := by
      intro z₁ z₂
      dsimp only [prot, simBinaryLinearProtocol]
      rw [NOFDetTree.ofSimultaneous_runSplit]
      apply Prod.ext
      · ext i; simp [eOut, Fin.append_right, Matrix.mulVecLin_apply]
      · ext i; simp [eOut, Fin.append_left, Matrix.mulVecLin_apply]
    trans ∑ t : Fin (c₁ + c₂) → Bool, ∑ zz : (Fin n → Bool) × (Fin n → Bool),
        if eOut t = (p, q) ∧ (prot.tree r).runSplit x y zz.1 zz.2 = t then
          ((1 : ℝ) / Fintype.card (Fin n → Bool)) * ((1 : ℝ) / Fintype.card (Fin n → Bool))
        else 0
    · refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : eOut t = (p, q)
      · rw [if_pos h]
        refine Finset.sum_congr rfl fun zz _ => ?_
        by_cases hz : (prot.tree r).runSplit x y zz.1 zz.2 = t
        · rw [if_pos hz, if_pos ⟨h, hz⟩]
        · rw [if_neg hz, if_neg (fun hh => hz hh.2)]
      · rw [if_neg h]; symm
        exact Finset.sum_eq_zero fun zz _ => if_neg (fun hh => h hh.1)
    rw [Finset.sum_comm]
    have hinner : ∀ zz : (Fin n → Bool) × (Fin n → Bool),
        (∑ t : Fin (c₁ + c₂) → Bool,
          if eOut t = (p, q) ∧ (prot.tree r).runSplit x y zz.1 zz.2 = t then
            ((1 : ℝ) / Fintype.card (Fin n → Bool)) * ((1 : ℝ) / Fintype.card (Fin n → Bool))
          else 0) =
        if eOut ((prot.tree r).runSplit x y zz.1 zz.2) = (p, q) then
          ((1 : ℝ) / Fintype.card (Fin n → Bool)) * ((1 : ℝ) / Fintype.card (Fin n → Bool))
        else 0 := by
      intro zz
      rw [Finset.sum_eq_single ((prot.tree r).runSplit x y zz.1 zz.2)]
      · by_cases he : eOut ((prot.tree r).runSplit x y zz.1 zz.2) = (p, q)
        · rw [if_pos ⟨he, rfl⟩, if_pos he]
        · rw [if_neg (fun h => he h.1), if_neg he]
      · intro t _ hne; exact if_neg (fun h => hne h.2.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, Fintype.sum_prod_type, hfun, Prod.mk.injEq]
    have hsplit : ∀ z₁ z₂ : Fin n → Bool,
        (if (M₂ x r).mulVecLin (vecBoolEquivZMod2 n z₂) + α₂ x r = p ∧
            (M₁ y r).mulVecLin (vecBoolEquivZMod2 n z₁) + α₁ y r = q then
          ((1 : ℝ) / Fintype.card (Fin n → Bool)) * ((1 : ℝ) / Fintype.card (Fin n → Bool))
         else 0) =
        (if (M₁ y r).mulVecLin (vecBoolEquivZMod2 n z₁) + α₁ y r = q then
          (1 : ℝ) / Fintype.card (Fin n → Bool) else 0) *
        (if (M₂ x r).mulVecLin (vecBoolEquivZMod2 n z₂) + α₂ x r = p then
          (1 : ℝ) / Fintype.card (Fin n → Bool) else 0) := by
      intro z₁ z₂
      by_cases h1 : (M₂ x r).mulVecLin (vecBoolEquivZMod2 n z₂) + α₂ x r = p <;>
        by_cases h2 : (M₁ y r).mulVecLin (vecBoolEquivZMod2 n z₁) + α₁ y r = q
      · rw [if_pos ⟨h1, h2⟩, if_pos h2, if_pos h1]
      · rw [if_neg (fun h => h2 h.2), if_neg h2, zero_mul]
      · rw [if_neg (fun h => h1 h.1), if_neg h1, mul_zero]
      · rw [if_neg (fun h => h1 h.1), if_neg h2, zero_mul]
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [mul_comm]
    have hcard : Fintype.card (Fin n → Bool) = Fintype.card (Fin n → ZMod 2) :=
      Fintype.card_congr (vecBoolEquivZMod2 n)
    congr 1
    · rw [← Equiv.sum_comp (vecBoolEquivZMod2 n).symm, hcard]
      exact Finset.sum_congr rfl fun z _ => by simp
    · rw [← Equiv.sum_comp (vecBoolEquivZMod2 n).symm, hcard]
      exact Finset.sum_congr rfl fun z _ => by simp
  rw [← secondMoment_map_equiv _ _ eOut, hP_eq, hQ_eq]
  exact binary_linear_overlap_ratio (M₂ x r) (M₁ y r) (α₂ x r) (α₁ y r)

/-- **Corollary 1 (Communication Lower Bound for Simultaneous Binary Linear Protocols).** -/
theorem simBinaryLinear_linear_lb
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (hδ : 0 < δ) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (n c₁ c₂ : ℕ) (hn : 0 < n) (R : Type) [Fintype R] (probR : ProbDist R)
        (M₁ : (Fin n → Bool) → R → Matrix (Fin c₁) (Fin n) (ZMod 2))
        (M₂ : (Fin n → Bool) → R → Matrix (Fin c₂) (Fin n) (ZMod 2))
        (α₁ : (Fin n → Bool) → R → (Fin c₁ → ZMod 2))
        (α₂ : (Fin n → Bool) → R → (Fin c₂ → ZMod 2))
        (decideFn : (Fin n → Bool) → (Fin n → Bool) → R → (Fin (c₁ + c₂) → Bool) → Bool),
        let prot := simBinaryLinearProtocol R probR M₁ M₂ α₁ α₂ decideFn
        prot.avgSingletonError hn ≤ ε →
        (∑ xy : (Fin n → Bool) × (Fin n → Bool), (nuDist n hn).pmf xy *
          ∑ r : R, probR.pmf r *
            (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(rowSpace (M₂ xy.1 r) ⊓ rowSpace (M₁ xy.2 r))) ≤
          1 + (1 - 2 * ε) ^ 2 - δ →
        κ * (n : ℝ) ≤ ((c₁ + c₂ : ℕ) : ℝ) := by
  obtain ⟨κ, hκ, hthm2⟩ := silent_output_linear_lb hε0 hε1 hδ
  refine ⟨κ, hκ, ?_⟩
  intro n c₁ c₂ hn R _ probR M₁ M₂ α₁ α₂ decideFn prot herr hexp
  apply hthm2 n (c₁ + c₂) hn (simBinaryLinearProtocol R probR M₁ M₂ α₁ α₂ decideFn)
    (simBinaryLinearProtocol_silent R probR M₁ M₂ α₁ α₂ decideFn) herr
  have hsm : ∀ (xy : (Fin n → Bool) × (Fin n → Bool)) (r : R),
      secondMoment (coupledLaw (simBinaryLinearProtocol R probR M₁ M₂ α₁ α₂ decideFn) xy.1 xy.2 r)
        (decoupledLaw (simBinaryLinearProtocol R probR M₁ M₂ α₁ α₂ decideFn) xy.1 xy.2 r) =
      (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(rowSpace (M₂ xy.1 r) ⊓ rowSpace (M₁ xy.2 r)) :=
    fun xy r => simBinaryLinear_exact_ratio R probR M₁ M₂ α₁ α₂ decideFn xy.1 xy.2 r
  calc expectedSilentSecondMoment (simBinaryLinearProtocol R probR M₁ M₂ α₁ α₂ decideFn) hn
      = ∑ xy : (Fin n → Bool) × (Fin n → Bool), (nuDist n hn).pmf xy *
          ∑ r : R, probR.pmf r *
            (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(rowSpace (M₂ xy.1 r) ⊓ rowSpace (M₁ xy.2 r)) := by
        unfold expectedSilentSecondMoment
        refine Finset.sum_congr rfl fun xy _ => congrArg _ ?_
        refine Finset.sum_congr rfl fun r _ => congrArg _ (hsm xy r)
    _ ≤ 1 + (1 - 2 * ε) ^ 2 - δ := hexp

/-- **Corollary 1(1):** If `U_{x, r} ∩ V_{y, r} = {0}` almost surely under `(ν, r)`, then
    `c₁ + c₂ = Ω_ε(n)`. -/
theorem simBinaryLinear_disjoint_spaces_lb
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (n c₁ c₂ : ℕ) (hn : 0 < n) (R : Type) [Fintype R] (probR : ProbDist R)
        (M₁ : (Fin n → Bool) → R → Matrix (Fin c₁) (Fin n) (ZMod 2))
        (M₂ : (Fin n → Bool) → R → Matrix (Fin c₂) (Fin n) (ZMod 2))
        (α₁ : (Fin n → Bool) → R → (Fin c₁ → ZMod 2))
        (α₂ : (Fin n → Bool) → R → (Fin c₂ → ZMod 2))
        (decideFn : (Fin n → Bool) → (Fin n → Bool) → R → (Fin (c₁ + c₂) → Bool) → Bool),
        let prot := simBinaryLinearProtocol R probR M₁ M₂ α₁ α₂ decideFn
        prot.avgSingletonError hn ≤ ε →
        (∀ xy r, 0 < (nuDist n hn).pmf xy → 0 < probR.pmf r →
          rowSpace (M₂ xy.1 r) ⊓ rowSpace (M₁ xy.2 r) = ⊥) →
        κ * (n : ℝ) ≤ ((c₁ + c₂ : ℕ) : ℝ) := by
  have hδ : 0 < (1 - 2 * ε) ^ 2 := sq_pos_of_pos (by linarith)
  obtain ⟨κ, hκ, hcor⟩ := simBinaryLinear_linear_lb hε0 hε1 hδ
  refine ⟨κ, hκ, ?_⟩
  intro n c₁ c₂ hn R _ probR M₁ M₂ α₁ α₂ decideFn prot herr hdisj
  apply hcor n c₁ c₂ hn R probR M₁ M₂ α₁ α₂ decideFn herr
  have hsum_eq : ∑ xy : (Fin n → Bool) × (Fin n → Bool), (nuDist n hn).pmf xy *
      ∑ r : R, probR.pmf r *
        (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(rowSpace (M₂ xy.1 r) ⊓ rowSpace (M₁ xy.2 r)) = 1 := by
    trans ∑ xy : (Fin n → Bool) × (Fin n → Bool), (nuDist n hn).pmf xy *
        ∑ r : R, probR.pmf r * (1 : ℝ)
    · refine Finset.sum_congr rfl fun xy _ => ?_
      by_cases hxy0 : (nuDist n hn).pmf xy = 0
      · simp [hxy0]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr0 : probR.pmf r = 0
      · simp [hr0]
      have hbot := hdisj xy r (lt_of_le_of_ne ((nuDist n hn).nonneg xy) (Ne.symm hxy0))
        (lt_of_le_of_ne (probR.nonneg r) (Ne.symm hr0))
      rw [hbot, finrank_bot, pow_zero]
    · simp_rw [mul_one, probR.sum_one, mul_one, (nuDist n hn).sum_one]
  rw [hsum_eq]; ring_nf; rfl

/-- **Corollary 1(2):** If `dim(U_{x, r} ∩ V_{y, r}) ≤ 1` almost surely and
    `Pr_{ν, r}[dim(U_{X, r} ∩ V_{Y, r}) = 1] ≤ (1 - 2ε)² - δ`, then `c₁ + c₂ = Ω_{ε, δ}(n)`. -/
theorem simBinaryLinear_dim_le_one_lb
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (hδ : 0 < δ) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (n c₁ c₂ : ℕ) (hn : 0 < n) (R : Type) [Fintype R] (probR : ProbDist R)
        (M₁ : (Fin n → Bool) → R → Matrix (Fin c₁) (Fin n) (ZMod 2))
        (M₂ : (Fin n → Bool) → R → Matrix (Fin c₂) (Fin n) (ZMod 2))
        (α₁ : (Fin n → Bool) → R → (Fin c₁ → ZMod 2))
        (α₂ : (Fin n → Bool) → R → (Fin c₂ → ZMod 2))
        (decideFn : (Fin n → Bool) → (Fin n → Bool) → R → (Fin (c₁ + c₂) → Bool) → Bool),
        let prot := simBinaryLinearProtocol R probR M₁ M₂ α₁ α₂ decideFn
        prot.avgSingletonError hn ≤ ε →
        (∀ xy r, 0 < (nuDist n hn).pmf xy → 0 < probR.pmf r →
          Module.finrank (ZMod 2) ↥(rowSpace (M₂ xy.1 r) ⊓ rowSpace (M₁ xy.2 r)) ≤ 1) →
        (∑ xy : (Fin n → Bool) × (Fin n → Bool), (nuDist n hn).pmf xy *
          ∑ r : R, probR.pmf r *
            (if Module.finrank (ZMod 2) ↥(rowSpace (M₂ xy.1 r) ⊓ rowSpace (M₁ xy.2 r)) = 1
             then (1 : ℝ) else 0)) ≤ (1 - 2 * ε) ^ 2 - δ →
        κ * (n : ℝ) ≤ ((c₁ + c₂ : ℕ) : ℝ) := by
  obtain ⟨κ, hκ, hcor⟩ := simBinaryLinear_linear_lb hε0 hε1 hδ
  refine ⟨κ, hκ, ?_⟩
  intro n c₁ c₂ hn R _ probR M₁ M₂ α₁ α₂ decideFn prot herr hle1 hprob
  apply hcor n c₁ c₂ hn R probR M₁ M₂ α₁ α₂ decideFn herr
  have heq :
      ∑ xy : (Fin n → Bool) × (Fin n → Bool), (nuDist n hn).pmf xy *
        ∑ r : R, probR.pmf r *
          (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(rowSpace (M₂ xy.1 r) ⊓ rowSpace (M₁ xy.2 r)) =
      1 + ∑ xy : (Fin n → Bool) × (Fin n → Bool), (nuDist n hn).pmf xy *
        ∑ r : R, probR.pmf r *
          (if Module.finrank (ZMod 2) ↥(rowSpace (M₂ xy.1 r) ⊓ rowSpace (M₁ xy.2 r)) = 1
           then (1 : ℝ) else 0) := by
    trans ∑ xy : (Fin n → Bool) × (Fin n → Bool), (nuDist n hn).pmf xy *
        ∑ r : R, probR.pmf r *
          (1 + if Module.finrank (ZMod 2) ↥(rowSpace (M₂ xy.1 r) ⊓ rowSpace (M₁ xy.2 r)) = 1
               then (1 : ℝ) else 0)
    · refine Finset.sum_congr rfl fun xy _ => ?_
      by_cases hxy0 : (nuDist n hn).pmf xy = 0
      · simp [hxy0]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr0 : probR.pmf r = 0
      · simp [hr0]
      have hd := hle1 xy r (lt_of_le_of_ne ((nuDist n hn).nonneg xy) (Ne.symm hxy0))
        (lt_of_le_of_ne (probR.nonneg r) (Ne.symm hr0))
      have hd01 : Module.finrank (ZMod 2) ↥(rowSpace (M₂ xy.1 r) ⊓ rowSpace (M₁ xy.2 r)) = 0 ∨
          Module.finrank (ZMod 2) ↥(rowSpace (M₂ xy.1 r) ⊓ rowSpace (M₁ xy.2 r)) = 1 := by omega
      rcases hd01 with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    · simp_rw [mul_add, mul_one, Finset.sum_add_distrib, probR.sum_one, mul_add, mul_one,
        Finset.sum_add_distrib, (nuDist n hn).sum_one]
  linarith

/-! ### Proposition 1: Amplification Barrier via χ² Data Processing -/

/-- `K`-fold repetition of a silent-output-player protocol `prot` on the same `(x, y, Z)`
    with `K` independent public seeds `rVec : Fin K → prot.R`. -/
noncomputable def repeatCoupledLaw {n c K : ℕ} (prot : NOFRandProtocol n c)
    (x y : Fin n → Bool) (rVec : Fin K → prot.R) : ProbDist (Fin K → Fin c → Bool) :=
  sharedRun (ProbDist.uniform : ProbDist (Fin n → Bool))
    (fun z₁ z₂ j => (prot.tree (rVec j)).runSplit x y z₁ z₂)

noncomputable def repeatDecoupledLaw {n c K : ℕ} (prot : NOFRandProtocol n c)
    (x y : Fin n → Bool) (rVec : Fin K → prot.R) : ProbDist (Fin K → Fin c → Bool) :=
  splitRun (ProbDist.uniform : ProbDist (Fin n → Bool))
    (fun z₁ z₂ j => (prot.tree (rVec j)).runSplit x y z₁ z₂)

/-- **Proposition 1(1) (Pointwise & Seed-Averaged `χ²` Data-Processing Barrier).**
    For every `K ≥ 1`, every `(x, y, rVec)`, and every `j : Fin K`,
    `secondMoment P_T Q_T = 1 + χ²(P_T ‖ Q_T) ≥ 1 + χ²(P_{T_j} ‖ Q_{T_j}) = secondMoment P_{T_j} Q_{T_j}`.
    Moreover, averaging over `(X, Y) ~ ν` and independent seeds `rVec ~ ∏_j prot.probR`
    preserves the inequality: majority amplification can never reduce a single-shot ratio. -/
theorem amplification_barrier_dpi {n c K : ℕ} (hn : 0 < n) (hK : 0 < K)
    (prot : NOFRandProtocol n c) :
    (∀ (x y : Fin n → Bool) (rVec : Fin K → prot.R) (j : Fin K),
      secondMoment (repeatCoupledLaw prot x y rVec) (repeatDecoupledLaw prot x y rVec) =
        1 + chiSqDivergence (repeatCoupledLaw prot x y rVec) (repeatDecoupledLaw prot x y rVec) ∧
      1 + chiSqDivergence (coupledLaw prot x y (rVec j)) (decoupledLaw prot x y (rVec j)) ≤
        1 + chiSqDivergence (repeatCoupledLaw prot x y rVec) (repeatDecoupledLaw prot x y rVec) ∧
      secondMoment (coupledLaw prot x y (rVec j)) (decoupledLaw prot x y (rVec j)) =
        1 + chiSqDivergence (coupledLaw prot x y (rVec j)) (decoupledLaw prot x y (rVec j))) ∧
    (expectedSilentSecondMoment prot hn ≤
      ∑ xy : (Fin n → Bool) × (Fin n → Bool), (nuDist n hn).pmf xy *
        ∑ rVec : Fin K → prot.R, (∏ k : Fin K, prot.probR.pmf (rVec k)) *
          secondMoment (repeatCoupledLaw prot xy.1 xy.2 rVec) (repeatDecoupledLaw prot xy.1 xy.2 rVec)) := by
  have hpt : ∀ (x y : Fin n → Bool) (rVec : Fin K → prot.R) (j : Fin K),
      secondMoment (repeatCoupledLaw prot x y rVec) (repeatDecoupledLaw prot x y rVec) =
        1 + chiSqDivergence (repeatCoupledLaw prot x y rVec) (repeatDecoupledLaw prot x y rVec) ∧
      1 + chiSqDivergence (coupledLaw prot x y (rVec j)) (decoupledLaw prot x y (rVec j)) ≤
        1 + chiSqDivergence (repeatCoupledLaw prot x y rVec) (repeatDecoupledLaw prot x y rVec) ∧
      secondMoment (coupledLaw prot x y (rVec j)) (decoupledLaw prot x y (rVec j)) =
        1 + chiSqDivergence (coupledLaw prot x y (rVec j)) (decoupledLaw prot x y (rVec j)) := by
    intro x y rVec j
    have hP : (repeatCoupledLaw prot x y rVec).map (fun t => t j) = coupledLaw prot x y (rVec j) := by
      apply probDist_ext; funext t
      unfold repeatCoupledLaw coupledLaw sharedRun ProbDist.map
      dsimp only
      trans ∑ u : Fin K → Fin c → Bool, ∑ z : Fin n → Bool,
          if u j = t ∧ (fun k => (prot.tree (rVec k)).runSplit x y z z) = u
          then (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf z else 0
      · refine Finset.sum_congr rfl fun u _ => ?_
        by_cases h : u j = t
        · rw [if_pos h]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : (fun k => (prot.tree (rVec k)).runSplit x y z z) = u
          · rw [if_pos hz, if_pos ⟨h, hz⟩]
          · rw [if_neg hz, if_neg (fun hh => hz hh.2)]
        · rw [if_neg h]; symm
          exact Finset.sum_eq_zero fun z _ => if_neg (fun hh => h hh.1)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single (fun k => (prot.tree (rVec k)).runSplit x y z z)]
      · by_cases h : (prot.tree (rVec j)).runSplit x y z z = t
        · rw [if_pos ⟨h, rfl⟩, if_pos h]
        · rw [if_neg (fun h' => h h'.1), if_neg h]
      · intro u _ hne; exact if_neg (fun h => hne h.2.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hQ : (repeatDecoupledLaw prot x y rVec).map (fun t => t j) = decoupledLaw prot x y (rVec j) := by
      apply probDist_ext; funext t
      unfold repeatDecoupledLaw decoupledLaw splitRun ProbDist.map
      dsimp only
      trans ∑ u : Fin K → Fin c → Bool, ∑ z : (Fin n → Bool) × (Fin n → Bool),
          if u j = t ∧ (fun k => (prot.tree (rVec k)).runSplit x y z.1 z.2) = u
          then ((ProbDist.uniform : ProbDist (Fin n → Bool)).prod ProbDist.uniform).pmf z else 0
      · refine Finset.sum_congr rfl fun u _ => ?_
        by_cases h : u j = t
        · rw [if_pos h]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : (fun k => (prot.tree (rVec k)).runSplit x y z.1 z.2) = u
          · rw [if_pos hz, if_pos ⟨h, hz⟩]
          · rw [if_neg hz, if_neg (fun hh => hz hh.2)]
        · rw [if_neg h]; symm
          exact Finset.sum_eq_zero fun z _ => if_neg (fun hh => h hh.1)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single (fun k => (prot.tree (rVec k)).runSplit x y z.1 z.2)]
      · by_cases h : (prot.tree (rVec j)).runSplit x y z.1 z.2 = t
        · rw [if_pos ⟨h, rfl⟩, if_pos h]
        · rw [if_neg (fun h' => h h'.1), if_neg h]
      · intro u _ hne; exact if_neg (fun h => hne h.2.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hac := sharedRun_absCont_splitRun (ProbDist.uniform : ProbDist (Fin n → Bool))
      (fun z₁ z₂ k => (prot.tree (rVec k)).runSplit x y z₁ z₂)
    have hacj := sharedRun_absCont_splitRun (ProbDist.uniform : ProbDist (Fin n → Bool))
      (fun z₁ z₂ => (prot.tree (rVec j)).runSplit x y z₁ z₂)
    have hsm1 : secondMoment (repeatCoupledLaw prot x y rVec) (repeatDecoupledLaw prot x y rVec) =
        1 + chiSqDivergence (repeatCoupledLaw prot x y rVec) (repeatDecoupledLaw prot x y rVec) :=
      secondMoment_eq_chiSq hac
    have hsm2 : secondMoment (coupledLaw prot x y (rVec j)) (decoupledLaw prot x y (rVec j)) =
        1 + chiSqDivergence (coupledLaw prot x y (rVec j)) (decoupledLaw prot x y (rVec j)) :=
      secondMoment_eq_chiSq hacj
    have hdpi := secondMoment_map_le hac (fun t : Fin K → Fin c → Bool => t j)
    change secondMoment ((repeatCoupledLaw prot x y rVec).map (fun t => t j))
      ((repeatDecoupledLaw prot x y rVec).map (fun t => t j)) ≤
      secondMoment (repeatCoupledLaw prot x y rVec) (repeatDecoupledLaw prot x y rVec) at hdpi
    rw [hP, hQ] at hdpi
    exact ⟨hsm1, by linarith, hsm2⟩
  refine ⟨hpt, ?_⟩
  let j₀ : Fin K := ⟨0, hK⟩
  -- Marginal of `∏ k, prot.probR.pmf (rVec k)` at coordinate `j₀` is `prot.probR`
  have hmarg : ∀ f : prot.R → ℝ,
      ∑ rVec : Fin K → prot.R, (∏ k : Fin K, prot.probR.pmf (rVec k)) * f (rVec j₀) =
      ∑ r : prot.R, prot.probR.pmf r * f r := by
    intro f
    let e : (Fin K → prot.R) ≃ prot.R × ({k : Fin K // k ≠ j₀} → prot.R) :=
      { toFun := fun v => (v j₀, fun k => v k.1)
        invFun := fun p k => if h : k = j₀ then p.1 else p.2 ⟨k, h⟩
        left_inv := fun v => by ext k; by_cases h : k = j₀ <;> simp [h]
        right_inv := fun ⟨r, g⟩ => by
          apply Prod.ext
          · simp
          · ext k; simp [k.2] }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hprod : ∀ g : {k : Fin K // k ≠ j₀} → prot.R,
        (∏ k : Fin K, prot.probR.pmf (e.symm (r, g) k)) * f (e.symm (r, g) j₀) =
        (prot.probR.pmf r * f r) * ∏ k : {k : Fin K // k ≠ j₀}, prot.probR.pmf (g k) := by
      intro g
      dsimp only [e, Equiv.coe_fn_symm_mk]
      simp only [↓reduceDIte]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      simp only [↓reduceDIte]
      let eFin : {k : Fin K // k ≠ j₀} ≃ {k // k ∈ Finset.univ.erase j₀} :=
        Equiv.subtypeEquivRight fun k => by simp
      have hcongr : ∏ k ∈ Finset.univ.erase j₀,
            prot.probR.pmf (if h : k = j₀ then r else g ⟨k, h⟩) =
          ∏ k : {k : Fin K // k ≠ j₀}, prot.probR.pmf (g k) := by
        rw [← Finset.prod_coe_sort (Finset.univ.erase j₀), ← Equiv.prod_comp eFin]
        refine Finset.prod_congr rfl fun k _ => ?_
        simp [eFin, k.2]
      rw [hcongr]; ring
    simp_rw [hprod, ← Finset.mul_sum]
    have hpi := Finset.sum_prod_piFinset (Finset.univ : Finset prot.R)
      (fun (_ : {k : Fin K // k ≠ j₀}) (x : prot.R) => prot.probR.pmf x)
    simp only [Fintype.piFinset_univ, prot.probR.sum_one, Finset.prod_const_one] at hpi
    rw [hpi, mul_one]
  unfold expectedSilentSecondMoment
  refine Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left ?_ ((nuDist n hn).nonneg xy)
  rw [← hmarg (fun r => secondMoment (coupledLaw prot xy.1 xy.2 r) (decoupledLaw prot xy.1 xy.2 r))]
  refine Finset.sum_le_sum fun rVec _ => mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun k _ => prot.probR.nonneg _)
  have ⟨h1, h2, h3⟩ := hpt xy.1 xy.2 rVec j₀
  linarith

set_option maxHeartbeats 400000 in
/-- Helper: pushforward of `ProbDist.uniform` on `Fin m → Bool` by functions depending on
    pairwise disjoint coordinate blocks has product PMF. -/
private theorem uniform_map_disjoint_blocks_pmf {m K : ℕ} {T : Type*} [Fintype T]
    (block : Fin K → Finset (Fin m))
    (hdisj : Pairwise fun i j => Disjoint (block i) (block j))
    (g : Fin K → (Fin m → Bool) → T)
    (hgd : ∀ j z z', (∀ i ∈ block j, z i = z' i) → g j z = g j z')
    (t : Fin K → T) :
    ((ProbDist.uniform : ProbDist (Fin m → Bool)).map (fun z j => g j z)).pmf t =
      ∏ j : Fin K, ((ProbDist.uniform : ProbDist (Fin m → Bool)).map (g j)).pmf (t j) := by
  classical
  let U : Finset (Fin m) := Finset.univ.biUnion block
  let rem : Finset (Fin m) := Uᶜ
  let extBlock (j : Fin K) (v : block j → Bool) : Fin m → Bool :=
    fun i => if h : i ∈ block j then v ⟨i, h⟩ else false
  let eVec : (Fin m → Bool) ≃ ((∀ j : Fin K, block j → Bool) × (rem → Bool)) :=
    { toFun := fun z => (fun j i => z i.1, fun i => z i.1)
      invFun := fun p i =>
        if h : i ∈ U then
          let j := Classical.choose (Finset.mem_biUnion.mp h)
          let hj : i ∈ block j := (Classical.choose_spec (Finset.mem_biUnion.mp h)).2
          p.1 j ⟨i, hj⟩
        else p.2 ⟨i, Finset.mem_compl.mpr h⟩
      left_inv := fun z => by
        ext i; dsimp only; split_ifs with h <;> rfl
      right_inv := fun ⟨f, r⟩ => by
        apply Prod.ext
        · funext j; ext ⟨i, hij⟩
          have hiU : i ∈ U := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hij⟩
          simp only [dif_pos hiU]
          set j' := Classical.choose (Finset.mem_biUnion.mp hiU)
          have hij' : i ∈ block j' := (Classical.choose_spec (Finset.mem_biUnion.mp hiU)).2
          have hjeq : j' = j := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj hne) hij' hij
          subst hjeq; rfl
        · ext ⟨i, hir⟩
          have hniU : i ∉ U := Finset.mem_compl.mp hir
          simp only [dif_neg hniU] }
  have hcard_m : (Fintype.card (Fin m → Bool) : ℝ) =
      (∏ j : Fin K, (Fintype.card (block j → Bool) : ℝ)) * (Fintype.card (rem → Bool) : ℝ) := by
    have h1 := Fintype.card_congr eVec
    rw [h1, Fintype.card_prod, Fintype.card_pi, Nat.cast_mul, Nat.cast_prod]
  have hsingle : ∀ j : Fin K,
      ((ProbDist.uniform : ProbDist (Fin m → Bool)).map (g j)).pmf (t j) =
      ((Finset.univ.filter fun v : block j → Bool => g j (extBlock j v) = t j).card : ℝ) /
        (Fintype.card (block j → Bool) : ℝ) := by
    intro j
    let eJ : (Fin m → Bool) ≃ ((block j → Bool) × (↥((block j)ᶜ) → Bool)) :=
      { toFun := fun z => (fun i => z i.1, fun i => z i.1)
        invFun := fun p i => if h : i ∈ block j then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_compl.mpr h⟩
        left_inv := fun z => by ext i; dsimp only; split_ifs <;> rfl
        right_inv := fun ⟨v, w⟩ => by
          apply Prod.ext
          · ext ⟨i, hi⟩; simp [hi]
          · ext ⟨i, hi⟩; simp [Finset.mem_compl.mp hi] }
    have hcardJ : (Fintype.card (Fin m → Bool) : ℝ) =
        (Fintype.card (block j → Bool) : ℝ) * (Fintype.card (↥((block j)ᶜ) → Bool) : ℝ) := by
      rw [Fintype.card_congr eJ, Fintype.card_prod, Nat.cast_mul]
    unfold ProbDist.map ProbDist.uniform
    dsimp only
    rw [← Equiv.sum_comp eJ.symm, Fintype.sum_prod_type]
    have hinv : ∀ v (w : ↥((block j)ᶜ) → Bool), g j (eJ.symm (v, w)) = g j (extBlock j v) := by
      intro v w; apply hgd; intro i hi; simp [eJ, extBlock, hi]
    simp_rw [hinv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcardJ]
    have h1 : (Fintype.card (block j → Bool) : ℝ) ≠ 0 := by positivity
    have h2 : (Fintype.card (↥((block j)ᶜ) → Bool) : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
  simp_rw [hsingle]
  unfold ProbDist.map ProbDist.uniform
  dsimp only
  rw [← Equiv.sum_comp eVec.symm, Fintype.sum_prod_type]
  have hinv_all : ∀ f r, ((fun j => g j (eVec.symm (f, r))) = t) ↔
      ∀ j : Fin K, g j (extBlock j (f j)) = t j := by
    intro f r
    rw [funext_iff]
    refine forall_congr' fun j => ?_
    have heq : g j (eVec.symm (f, r)) = g j (extBlock j (f j)) := by
      apply hgd
      intro i hi
      have hiU : i ∈ U := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩
      dsimp only [eVec, Equiv.coe_fn_symm_mk, extBlock]
      simp only [dif_pos hiU, dif_pos hi]
      set j' := Classical.choose (Finset.mem_biUnion.mp hiU)
      have hij' : i ∈ block j' := (Classical.choose_spec (Finset.mem_biUnion.mp hiU)).2
      have hjeq : j' = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne) hij' hi
      subst hjeq; rfl
    rw [heq]
  simp_rw [hinv_all, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_filt :
      ((Finset.univ.filter fun f : ∀ j : Fin K, block j → Bool =>
          ∀ j : Fin K, g j (extBlock j (f j)) = t j).card : ℝ) =
      ∏ j : Fin K, ((Finset.univ.filter fun v : block j → Bool => g j (extBlock j v) = t j).card : ℝ) := by
    have hset : (Finset.univ.filter fun f : ∀ j : Fin K, block j → Bool =>
          ∀ j : Fin K, g j (extBlock j (f j)) = t j) =
        Fintype.piFinset fun j : Fin K =>
          Finset.univ.filter fun v : block j → Bool => g j (extBlock j v) = t j := by
      ext f; simp [Fintype.mem_piFinset]
    rw [hset, Fintype.card_piFinset, Nat.cast_prod]
  rw [hcard_filt, hcard_m, Finset.prod_div_distrib]
  have hrem : (Fintype.card (rem → Bool) : ℝ) ≠ 0 := by positivity
  have hprod_ne : (∏ j : Fin K, (Fintype.card (block j → Bool) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
  have halg : ∀ (a b c : ℝ), b ≠ 0 → c ≠ 0 → c * (a * (1 / (b * c))) = a / b := by
    intro a b c hb hc; field_simp [hb, hc]
  exact halg _ _ _ hprod_ne hrem

/-- **Proposition 1(2a) (Disjoint Coordinate Blocks Factorization).**
    If the `K` runs depend on pairwise disjoint coordinate blocks `block j ⊆ Fin n` of `Z`,
    then both the coupled and decoupled joint laws factor as products across `j`, so
    `secondMoment P_T Q_T = ∏ j, secondMoment P_{T_j} Q_{T_j}`. -/
theorem amplification_barrier_disjoint_blocks {n c K : ℕ}
    (prot : NOFRandProtocol n c) (x y : Fin n → Bool) (rVec : Fin K → prot.R)
    (block : Fin K → Finset (Fin n))
    (hdisj : Pairwise fun i j => Disjoint (block i) (block j))
    (hdep : ∀ (j : Fin K) (z₁ z₂ z₁' z₂' : Fin n → Bool),
      (∀ i ∈ block j, z₁ i = z₁' i) → (∀ i ∈ block j, z₂ i = z₂' i) →
      (prot.tree (rVec j)).runSplit x y z₁ z₂ = (prot.tree (rVec j)).runSplit x y z₁' z₂') :
    secondMoment (repeatCoupledLaw prot x y rVec) (repeatDecoupledLaw prot x y rVec) =
      ∏ j : Fin K, secondMoment (coupledLaw prot x y (rVec j)) (decoupledLaw prot x y (rVec j)) := by
  have hP : ∀ t : Fin K → Fin c → Bool,
      (repeatCoupledLaw prot x y rVec).pmf t = ∏ j : Fin K, (coupledLaw prot x y (rVec j)).pmf (t j) :=
    fun t => uniform_map_disjoint_blocks_pmf block hdisj (fun j z => (prot.tree (rVec j)).runSplit x y z z)
      (fun j z z' h => hdep j z z z' z' h h) t
  have hQ : ∀ t : Fin K → Fin c → Bool,
      (repeatDecoupledLaw prot x y rVec).pmf t = ∏ j : Fin K, (decoupledLaw prot x y (rVec j)).pmf (t j) := by
    let e2 : (Fin n → Bool) × (Fin n → Bool) ≃ (Fin (n + n) → Bool) :=
      { toFun := fun zz => Fin.append zz.1 zz.2
        invFun := fun w => (fun i => w (Fin.castAdd n i), fun i => w (Fin.natAdd n i))
        left_inv := fun ⟨z₁, z₂⟩ => by
          apply Prod.ext <;> ext i
          · exact Fin.append_left z₁ z₂ i
          · exact Fin.append_right z₁ z₂ i
        right_inv := fun w => by
          ext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · exact Fin.append_left _ _ a
          · exact Fin.append_right _ _ b }
    have hmap_e2 : ∀ {T : Type} [Fintype T] (f : (Fin n → Bool) × (Fin n → Bool) → T) (t : T),
        (((ProbDist.uniform : ProbDist (Fin n → Bool)).prod ProbDist.uniform).map f).pmf t =
        ((ProbDist.uniform : ProbDist (Fin (n + n) → Bool)).map (f ∘ e2.symm)).pmf t := by
      intro T _ f t
      unfold ProbDist.map ProbDist.prod ProbDist.uniform
      dsimp only
      rw [← Equiv.sum_comp e2.symm]
      have hcard : (Fintype.card (Fin (n + n) → Bool) : ℝ) =
          (Fintype.card (Fin n → Bool) : ℝ) * (Fintype.card (Fin n → Bool) : ℝ) := by
        rw [← Nat.cast_mul, ← Fintype.card_prod, Fintype.card_congr e2]
      rw [hcard]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Function.comp_apply]
      by_cases hf : f (e2.symm w) = t <;> simp [hf] <;> ring
    let block2 : Fin K → Finset (Fin (n + n)) := fun j =>
      (block j).map ⟨Fin.castAdd n, Fin.castAdd_injective n n⟩ ∪
      (block j).map ⟨Fin.natAdd n, Fin.natAdd_injective n n⟩
    have hdisj2 : Pairwise fun i j => Disjoint (block2 i) (block2 j) := by
      intro i j hne
      rw [Finset.disjoint_left]
      intro a hai haj
      simp only [block2, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hai haj
      rcases hai with ⟨k₁, hk₁, rfl⟩ | ⟨k₁, hk₁, rfl⟩ <;>
        rcases haj with ⟨k₂, hk₂, h⟩ | ⟨k₂, hk₂, h⟩
      · have heq := Fin.castAdd_injective n n h; subst heq
        exact Finset.disjoint_left.mp (hdisj hne) hk₁ hk₂
      · have h1 := congrArg Fin.val h; simp at h1; omega
      · have h1 := congrArg Fin.val h; simp at h1; omega
      · have heq := Fin.natAdd_injective n n h; subst heq
        exact Finset.disjoint_left.mp (hdisj hne) hk₁ hk₂
    have hdep2 : ∀ (j : Fin K) (w w' : Fin (n + n) → Bool),
        (∀ a ∈ block2 j, w a = w' a) →
        (prot.tree (rVec j)).runSplit x y (e2.symm w).1 (e2.symm w).2 =
        (prot.tree (rVec j)).runSplit x y (e2.symm w').1 (e2.symm w').2 := by
      intro j w w' h
      apply hdep j
      · intro i hi
        exact h (Fin.castAdd n i) (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
      · intro i hi
        exact h (Fin.natAdd n i) (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
    intro t
    unfold repeatDecoupledLaw decoupledLaw splitRun
    rw [hmap_e2 (fun z j => (prot.tree (rVec j)).runSplit x y z.1 z.2) t]
    have hfact := uniform_map_disjoint_blocks_pmf block2 hdisj2
      (fun j w => (prot.tree (rVec j)).runSplit x y (e2.symm w).1 (e2.symm w).2) hdep2 t
    rw [show ((fun z j => (prot.tree (rVec j)).runSplit x y z.1 z.2) ∘ e2.symm) =
        (fun w j => (prot.tree (rVec j)).runSplit x y (e2.symm w).1 (e2.symm w).2) from rfl]
    rw [hfact]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (hmap_e2 (fun z => (prot.tree (rVec j)).runSplit x y z.1 z.2) (t j)).symm
  unfold secondMoment
  simp_rw [hP, hQ, pow_two, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib, ← pow_two]
  simpa only [Fintype.piFinset_univ] using
    (Finset.sum_prod_piFinset (Finset.univ : Finset (Fin c → Bool))
      (fun (j : Fin K) t => ((coupledLaw prot x y (rVec j)).pmf t) ^ 2 /
        (decoupledLaw prot x y (rVec j)).pmf t))

/-- **Proposition 1(2b) (Direct-Sum Combined Row Spaces Factorization for Binary Linear Sketches).**
    If `W_j := U_j + V_j` form a direct sum (`iSupIndep W`) in `F₂^n`, then
    `(⨆ j, U_j) ⊓ (⨆ j, V_j) = ⨆ j, (U_j ⊓ V_j)` with independent summands, so
    `2^{dim((⨆ U_j) ∩ (⨆ V_j))} = ∏ j, 2^{dim(U_j ∩ V_j)}`. -/
theorem amplification_barrier_linear_direct_sum {n K : ℕ}
    (U V : Fin K → Submodule (ZMod 2) (Fin n → ZMod 2))
    (hdirect : iSupIndep (fun j : Fin K => U j ⊔ V j)) :
    (2 : ℝ) ^ Module.finrank (ZMod 2) ↥((⨆ j : Fin K, U j) ⊓ (⨆ j : Fin K, V j)) =
      ∏ j : Fin K, (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(U j ⊓ V j) := by
  have hinf_eq : (⨆ j : Fin K, U j) ⊓ (⨆ j : Fin K, V j) = ⨆ j : Fin K, (U j ⊓ V j) := by
    apply le_antisymm
    · intro x ⟨hxU, hxV⟩
      change x ∈ ⨆ j : Fin K, U j at hxU
      change x ∈ ⨆ j : Fin K, V j at hxV
      rw [Submodule.mem_iSup_iff_exists_dfinsupp] at hxU hxV
      obtain ⟨fU, hsumU⟩ := hxU
      obtain ⟨fV, hsumV⟩ := hxV
      have hU_sum : ∑ j : Fin K, (fU j : Fin n → ZMod 2) = x := by
        rw [← hsumU, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]
        unfold DFinsupp.sum
        symm
        exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
          have h0 : fU j = 0 := DFinsupp.notMem_support_iff.mp hj
          simp [h0]
      have hV_sum : ∑ j : Fin K, (fV j : Fin n → ZMod 2) = x := by
        rw [← hsumV, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]
        unfold DFinsupp.sum
        symm
        exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
          have h0 : fV j = 0 := DFinsupp.notMem_support_iff.mp hj
          simp [h0]
      have hdiff_sum : ∑ j : Fin K, ((fU j : Fin n → ZMod 2) - (fV j : Fin n → ZMod 2)) = 0 := by
        rw [Finset.sum_sub_distrib, hU_sum, hV_sum, sub_self]
      have heq_f : ∀ j : Fin K, (fU j : Fin n → ZMod 2) = (fV j : Fin n → ZMod 2) := by
        intro j
        have hmem1 : (fU j : Fin n → ZMod 2) - (fV j : Fin n → ZMod 2) ∈ U j ⊔ V j :=
          Submodule.sub_mem _ (Submodule.mem_sup_left (fU j).2) (Submodule.mem_sup_right (fV j).2)
        have hneg_eq : (fU j : Fin n → ZMod 2) - (fV j : Fin n → ZMod 2) =
            -(∑ k ∈ Finset.univ.erase j, ((fU k : Fin n → ZMod 2) - (fV k : Fin n → ZMod 2))) := by
          have hadd := Finset.add_sum_erase Finset.univ
            (fun k => (fU k : Fin n → ZMod 2) - (fV k : Fin n → ZMod 2)) (Finset.mem_univ j)
          rw [hdiff_sum] at hadd
          exact eq_neg_of_add_eq_zero_left hadd
        have hmem2 : (fU j : Fin n → ZMod 2) - (fV j : Fin n → ZMod 2) ∈
            ⨆ (k : Fin K) (_ : k ≠ j), (U k ⊔ V k) := by
          rw [hneg_eq]
          apply Submodule.neg_mem
          apply Submodule.sum_mem
          intro k hk
          have hne : k ≠ j := (Finset.mem_erase.mp hk).1
          exact Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hne
            (Submodule.sub_mem _ (Submodule.mem_sup_left (fU k).2) (Submodule.mem_sup_right (fV k).2)))
        have hdisj := hdirect j
        have hbot : (fU j : Fin n → ZMod 2) - (fV j : Fin n → ZMod 2) ∈
            (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) := by
          rw [← hdisj.eq_bot]
          exact ⟨hmem1, hmem2⟩
        exact sub_eq_zero.mp ((Submodule.mem_bot (ZMod 2)).mp hbot)
      rw [← hU_sum]
      apply Submodule.sum_mem
      intro j _
      exact Submodule.mem_iSup_of_mem j ⟨(fU j).2, by rw [heq_f j]; exact (fV j).2⟩
    · exact iSup_le fun j => le_inf (le_iSup_of_le j inf_le_left) (le_iSup_of_le j inf_le_right)
  have hindep_inf : iSupIndep (fun j : Fin K => U j ⊓ V j) :=
    hdirect.mono fun j => inf_le_left.trans le_sup_left
  have hfinrank_iSup :
      Module.finrank (ZMod 2) ↥(⨆ j : Fin K, (U j ⊓ V j)) =
      ∑ j : Fin K, Module.finrank (ZMod 2) ↥(U j ⊓ V j) := by
    let W : Fin K → Submodule (ZMod 2) (Fin n → ZMod 2) := fun j => U j ⊓ V j
    have haux : ∀ s : Finset (Fin K),
        Module.finrank (ZMod 2) ↥(⨆ j ∈ s, W j) = ∑ j ∈ s, Module.finrank (ZMod 2) ↥(W j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.iSup_insert, Finset.sum_insert ha]
        have hdisj : Disjoint (W a) (⨆ j ∈ s, W j) :=
          (hindep_inf a).mono_right (iSup₂_le fun j hj =>
            le_iSup₂_of_le j (show j ≠ a from fun h => ha (h ▸ hj)) le_rfl)
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ j ∈ s, W j)
        rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
        rw [hadd, ih]
    have huniv : (⨆ j : Fin K, U j ⊓ V j) = ⨆ j ∈ (Finset.univ : Finset (Fin K)), W j := by
      simp [W]
    rw [huniv]
    exact haux Finset.univ
  rw [hinf_eq, hfinrank_iSup, Finset.prod_pow_eq_pow_sum]

/-- **Proposition 1(2c) (Exponential Growth under Uniform Lower Bound `1 + η₀ > 1` or i.i.d. Blocks).** -/
theorem amplification_barrier_exp_growth {K : ℕ} (ρ : Fin K → ℝ)
    {η₀ : ℝ} (hη₀ : 0 < η₀) (hge : ∀ j : Fin K, 1 + η₀ ≤ ρ j) :
    (1 + η₀) ^ K ≤ ∏ j : Fin K, ρ j := by
  calc (1 + η₀) ^ K = ∏ _j : Fin K, (1 + η₀) := by simp
    _ ≤ ∏ j : Fin K, ρ j := by
      gcongr with j _
      exact hge j

end InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers
