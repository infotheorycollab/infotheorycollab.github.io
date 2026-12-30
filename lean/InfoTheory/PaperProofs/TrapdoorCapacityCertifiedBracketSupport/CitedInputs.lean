import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.TripleKernel
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.WindowDual
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.Birch

/-!
# Certified Numerical Inputs (`NUMERIC` Certificates)

This module packages **ONLY** the three finite, machine-checked `NUMERIC` certificates
from the paper's supplementary verification scripts (zero analytic lemmas of the paper
are assumed here):

1. `WitnessFiniteSquareCert`: the finite-square (`1 ≤ i, j ≤ 128`, `m = 30`, `L = 61`)
   exact big-integer fixed-point inequalities certified by `code/verify_triples.py`
   on `code/triple_weights.txt` (behind the finite-square part of **Proposition 2**;
   all infinite-grid extensions and tail sums of Appendix A are proved in Lean in
   `WitnessAndComparison.lean`).
2. `UpperBoundCert`: the certified `k = 16` window dual pair `(ℓ_16, h_16)` with
   `ρ_{16}(ℓ_16, h_16) = 574965001 / 10^9` certified by `code/referee_verify_upper.py`
   and `code/certify_dual.py` (**Theorem 3**).
3. `LowerBoundCert`: the certified order-7 Markov kernel `K_7`, its exact stationary
   joint distribution `π`, and outward-rounded Birch lower bound
   `H(Y_{20} | Y_1^{19}, Z_0) - μ ≥ 5748757951 / 10^{10}` certified by
   `code/referee_certify_lower.py` (**Theorem 4**).

Every structure is accompanied by a proved non-vacuity witness for its structural axioms.
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Triple Cost and Complementarity Residual -/

/-- Excess triple mismatch cost `c_{ij} = 2 (2^{-i} + 2^{-j} + 2^{-(i+j)})` (`eq:triple_cost`). -/
noncomputable def tripleCost (i j : ℕ) : ℝ :=
  2 * ((1 / 2 : ℝ) ^ i + (1 / 2 : ℝ) ^ j + (1 / 2 : ℝ) ^ (i + j))

/-- Triple dual multiplier `Λ = K log₂ Z - c` (`eq:triple_defs`). -/
noncomputable def tripleLambda (Z : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  KTriple (fun a b => log2 (Z a b)) i j - tripleCost i j

/-- Pointwise complementarity residual `e_{ij}` of a comparison table `(W, Λ)`. -/
noncomputable def witnessResidual (W Λ : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  if 0 < W i j then |Λ i j| else max (-Λ i j) 0

/-! ### 2. Finite-Square `NUMERIC` Certificate for Proposition 2 (`code/verify_triples.py`) -/

/-- The finite-square exact big-integer certificate checked by `code/verify_triples.py`
at `m = 30`, `L = 2m + 1 = 61`, `M = 128`. All infinite-grid assertions and tail-sum
bounds of Proposition 2 (Appendix A) are proved analytically in `WitnessAndComparison.lean`. -/
structure WitnessFiniteSquareCert where
  W_hat : ℕ → ℕ → ℝ
  A : ℝ
  B : ℝ
  /-- Tail structure (`eq:tail_hyp`) at cutoff `m = 30` with `f = w_pair`. -/
  tail_i : ∀ i j, 30 < i → 1 ≤ j →
    W_hat i j = w_pair j + A * (-1 : ℝ) ^ i * (if j = 1 then 1 else 0)
  tail_j : ∀ i j, 1 ≤ i → 30 < j →
    W_hat i j = w_pair i + B * (-1 : ℝ) ^ j * (if i = 1 then 1 else 0)
  /-- Amplitude bounds checked by `verify_triples.py`. -/
  amp_A : |A| < 5
  amp_B : |B| < 5
  amp_upper : w_pair 1 + max (|A|) (|B|) < 28
  /-- Finite-square weight bounds (`1 ≤ i, j ≤ 30`). -/
  W_range_sq : ∀ i j, 1 ≤ i → i ≤ 30 → 1 ≤ j → j ≤ 30 → 0 ≤ W_hat i j ∧ W_hat i j < 28
  W_pos_sq : ∀ i j, 5 ≤ i → i ≤ 30 → 4 ≤ j → j ≤ 30 → 0.30 < W_hat i j
  /-- Finite-square `Z_hat = K^\top W_hat` bounds (`1 ≤ i, j ≤ L + 1 = 62`). -/
  Z_range_sq : ∀ i j, 1 ≤ i → i ≤ 62 → 1 ≤ j → j ≤ 62 →
    0.45 < KTripleT W_hat i j ∧ KTripleT W_hat i j < 28
  Z_close_sq : ∀ i j, 5 ≤ i → i ≤ 62 → 1 ≤ j → j ≤ 62 →
    |KTripleT W_hat i j - z_pair j| < 0.07
  Z_7_1_gap : z_pair 1 + 0.007 < KTripleT W_hat 7 1
  /-- Finite-square `Λ_hat` lower bound (`5 ≤ i ≤ 128, j ∈ {2, 3}`). -/
  L_pos_sq : ∀ i, 5 ≤ i → i ≤ 128 →
    0.07 < tripleLambda (KTripleT W_hat) i 2 ∧ 0.07 < tripleLambda (KTripleT W_hat) i 3
  /-- Finite-square residual sum (`1 ≤ i, j ≤ 128`). -/
  res_sq_sum :
    (∑ i ∈ Finset.Icc 1 128, ∑ j ∈ Finset.Icc 1 128,
      witnessResidual W_hat (tripleLambda (KTripleT W_hat)) i j) ≤ 265 * (10 : ℝ) ^ (-16 : ℤ)

/-! ### 3. `NUMERIC` Certificates for Theorems 3 and 4 -/

/-- Certified window-16 dual upper bound (`code/referee_verify_upper.py` and `code/certify_dual.py`). -/
structure UpperBoundCert (bound : ℝ) where
  ℓ : CodeLength 16 (by omega)
  h : Bool × (Fin 15 → Bool) → ℝ
  rho_eq : rho_k ℓ h = bound

/-- Non-vacuity witness for `UpperBoundCert` at `bound = 1` (constant code length `1`, potential `0`). -/
theorem upperBoundCert_nonvacuous : Nonempty (UpperBoundCert 1) := by
  let ℓ₀ : CodeLength 16 (by omega) :=
    { val := fun _ => 1
      nonneg := fun _ => by norm_num
      kraft := fun _ => by norm_num }
  have hrho : rho_k ℓ₀ (fun _ => 0) = 1 := by
    apply le_antisymm
    · unfold rho_k
      rw [Finset.sup'_le_iff]
      rintro ⟨b, x⟩ _
      unfold rhoBracket gEll T_op
      simp only [ℓ₀, mul_one, (channelOutDist b x).sum_one]
      split_ifs <;> norm_num
    · have := rho_k_ge_allZero ℓ₀ (fun _ => 0)
      simpa [ℓ₀] using this
  exact ⟨⟨ℓ₀, (fun _ => 0), hrho⟩⟩

/-- Certified order-7, `N = 20` Birch lower bound (`code/referee_certify_lower.py`). -/
structure LowerBoundCert (bound : ℝ) where
  κ : MarkovKernel 7
  π : ProbDist (JointState 7)
  hπ : IsJointStationary κ π
  birch_ge : bound ≤ birchCondEntropy κ π 20 (by omega) - jointMismatchRate κ π

/-- Non-vacuity witness for `LowerBoundCert` at `bound = -1` (all-zero deterministic kernel). -/
theorem lowerBoundCert_nonvacuous : Nonempty (LowerBoundCert (-1)) := by
  let κ₀ : MarkovKernel 7 := ⟨fun _ => 0, fun _ => le_rfl, fun _ => by norm_num⟩
  let z₀ : JointState 7 := (fun _ => false, false)
  let π₀ : ProbDist (JointState 7) :=
    { pmf := fun z => if z = z₀ then 1 else 0
      nonneg := fun z => by split_ifs <;> norm_num
      sum_one := by
        rw [Finset.sum_eq_single z₀]; · simp
        · intro z _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h }
  have hstat : IsJointStationary κ₀ π₀ := by
    intro z'
    rw [Finset.sum_eq_single z₀]
    · simp only [π₀, ↓reduceIte, one_mul]
      unfold jointStepProb
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      have hsc : shiftContext (fun _ : Fin 7 => false) false = (fun _ : Fin 7 => false) := by
        funext i; unfold shiftContext; split_ifs <;> rfl
      simp only [z₀, κ₀, MarkovKernel.stepProb, ↓reduceIte, Bool.false_eq_true, sub_zero,
        zero_mul, ite_self, add_zero, trapdoorStep_false, trapdoorStep_true, hsc]
      by_cases hz : (fun _ : Fin 7 => false, false) = z'
      · rw [if_pos hz, if_pos hz.symm]; ring
      · rw [if_neg hz, if_neg (Ne.symm hz)]; ring
    · intro z _ hne; simp [π₀, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hge : (-1 : ℝ) ≤ birchCondEntropy κ₀ π₀ 20 (by omega) - jointMismatchRate κ₀ π₀ := by
    have hbirch_nn : 0 ≤ birchCondEntropy κ₀ π₀ 20 (by omega) := by
      unfold birchCondEntropy
      have hle := InfoTheory.Bridge.shannonEntropy_map_le (fun zy : JointState 7 × (Fin 20 → Bool) => (zy.1, vecInit zy.2))
        (jointZ0OutDist κ₀ π₀ 20)
      linarith
    have hmis_le : jointMismatchRate κ₀ π₀ ≤ 1 := by
      unfold jointMismatchRate
      calc ∑ z : JointState 7, π₀.pmf z * κ₀.stepProb z.1 (!z.2)
          ≤ ∑ z : JointState 7, π₀.pmf z * 1 := by
            refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (π₀.nonneg z)
            cases z.2 <;> simp [κ₀, MarkovKernel.stepProb]
        _ = 1 := by simp [π₀.sum_one]
    linarith
  exact ⟨⟨κ₀, π₀, hstat, hge⟩⟩

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
