import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.DephasingStability
import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.BlochConcavity

/-!
# Proposition 1: Unconditional No-Sum Obstruction (Classical BSC Counterexample)

Proves Proposition 1 (`prop:nosum`) of the manuscript unconditionally:
for any `q ∈ (0, 1/2)`, the classical measure-and-prepare binary symmetric channel
`N_q(X) = ∑_{a ∈ {0,1}} ⟨a|X|a⟩ ((1 - q)|a⟩⟨a| + q|1-a⟩⟨1-a|)` satisfies:
- `choiMinEig (bscChannel q) = q > 0`,
- `blochOpNorm (bscChannel q) = 1 - 2 * q > 0`,
- `holevoCap (bscChannel q) = 1 - binaryEntropy q`,
and for every `n ≥ 2`, there exists a finite `n`-qubit pure-state ensemble `E_n = {P_n, ρ_n}`
(the uniform `2^n`-state GHZ-basis ensemble) such that every single-site marginal obeys
`(singleSiteMarginal (ρ_n x) j).mat.det.re = 1 / 4` (so `∑_j det(ρ_{x,j}) = n / 4`), whereas
`n * holevoCap (bscChannel q) - holevoEnsembleN (bscChannel q) n P_n ρ_n < 1`.
Consequently, no lower bound `c * ∑_x P(x) ∑_j det(ρ_{x,j})` with `c > 0` independent of `n`
can hold.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QubitHolevoStability

noncomputable section

/-! ### Classical Measure-and-Prepare Binary Symmetric Channel `N_q` -/

/-- Classical measure-and-prepare BSC `N_q(X) = ∑_a ⟨a|X|a⟩ ((1-q)|a⟩⟨a| + q|1-a⟩⟨1-a|)`. -/
def bscChannel (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : QuantumChannel 2 2 where
  numKraus := 4
  kraus := fun a =>
    match a with
    | ⟨0, _⟩ => ((Real.sqrt (1 - q) : ℝ) : ℂ) • Matrix.single 0 0 1
    | ⟨1, _⟩ => ((Real.sqrt q : ℝ) : ℂ) • Matrix.single 1 0 1
    | ⟨2, _⟩ => ((Real.sqrt q : ℝ) : ℂ) • Matrix.single 0 1 1
    | ⟨3, _⟩ => ((Real.sqrt (1 - q) : ℝ) : ℂ) • Matrix.single 1 1 1
  tracePreserving := by
    have h1 : ((Real.sqrt (1 - q) : ℝ) : ℂ) * ((Real.sqrt (1 - q) : ℝ) : ℂ) = 1 - (q : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith), Complex.ofReal_sub, Complex.ofReal_one]
    have h2 : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = (q : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq0]
    ext i k
    rw [Fin.sum_univ_four]
    fin_cases i <;> fin_cases k <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_two,
        Complex.star_def]
    · linear_combination h1 + h2
    · linear_combination h1 + h2

lemma bscChannel_apply (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (bscChannel q hq0 hq1).applyMat X =
      Matrix.diagonal ![((1 - q : ℝ) : ℂ) * X 0 0 + (q : ℂ) * X 1 1,
                        (q : ℂ) * X 0 0 + ((1 - q : ℝ) : ℂ) * X 1 1] := by
  have h1 : ((Real.sqrt (1 - q) : ℝ) : ℂ) * ((Real.sqrt (1 - q) : ℝ) : ℂ) = 1 - (q : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith), Complex.ofReal_sub, Complex.ofReal_one]
  have h2 : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = (q : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq0]
  ext i k
  unfold QuantumChannel.applyMat bscChannel
  rw [Fin.sum_univ_four]
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_two,
      Complex.star_def, Complex.ofReal_sub, Complex.ofReal_one]
  · linear_combination X 0 0 * h1 + X 1 1 * h2
  · linear_combination X 0 0 * h2 + X 1 1 * h1

/-- `choiMinEig (bscChannel q) = q` for `q ∈ [0, 1/2]`. -/
lemma bscChannel_choiMinEig (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    choiMinEig (bscChannel q hq0 (by linarith)) = q := by
  have hchoi : choiMatrix (bscChannel q hq0 (by linarith)) =
      Matrix.diagonal (fun i : Fin (2 * 2) => ((![1 - q, q, q, 1 - q] i : ℝ) : ℂ)) := by
    ext r s
    unfold choiMatrix
    simp only [Fin.sum_univ_two, Matrix.add_apply, kronMat, bscChannel_apply, Matrix.of_apply,
      Matrix.single_apply, Matrix.diagonal_apply]
    fin_cases r <;> fin_cases s <;>
      simp [Complex.ofReal_sub, Complex.ofReal_one]
  apply le_antisymm
  · -- `λ_min ≤ q` since `⟨0,1| J |0,1⟩ = q`, i.e., `J - λ I ≥ 0` forces `q - λ ≥ 0`
    have hge := choiMatrix_sub_smul_posSemidef (bscChannel q hq0 (by linarith)) (le_refl _)
    rw [hchoi] at hge
    have hd := hge.diag_nonneg (i := ⟨1, by norm_num⟩)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at hd
    have hre := (Complex.nonneg_iff.mp hd).1
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    change 0 ≤ q - choiMinEig (bscChannel q hq0 (by linarith)) at hre
    linarith
  · apply le_choiMinEig_of_sub_posSemidef
    rw [hchoi]
    have hsub : Matrix.diagonal (fun i : Fin (2 * 2) => ((![1 - q, q, q, 1 - q] i : ℝ) : ℂ)) -
        (q : ℂ) • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ) =
        Matrix.diagonal (fun i : Fin (2 * 2) => ((![1 - 2 * q, 0, 0, 1 - 2 * q] i : ℝ) : ℂ)) := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [Complex.ofReal_sub, Complex.ofReal_mul] <;> ring
    rw [hsub, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;>
      exact Complex.zero_le_real.mpr (by dsimp; linarith)

/-- `blochOpNorm (bscChannel q) = 1 - 2 * q` for `q ∈ [0, 1/2]`. -/
lemma bscChannel_blochOpNorm (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    blochOpNorm (bscChannel q hq0 (by linarith)) = 1 - 2 * q := by
  have hTmat : blochLinearMap (bscChannel q hq0 (by linarith)) =
      Matrix.diagonal ![0, 0, 1 - 2 * q] := by
    ext i j
    unfold blochLinearMap
    simp only [Matrix.of_apply, Matrix.diagonal_apply]
    fin_cases j <;> rw [bscChannel_apply] <;> fin_cases i <;>
      simp [pauli, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two, Complex.ofReal_sub, Complex.ofReal_mul] <;> ring
  have hnorm : ∀ v : Fin 3 → ℝ,
      blochNorm (blochLinearMap (bscChannel q hq0 (by linarith)) *ᵥ v) = (1 - 2 * q) * |v 2| := by
    intro v
    rw [hTmat, blochNorm, blochNormSq, Fin.sum_univ_three]
    simp only [Matrix.mulVec_diagonal, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      zero_pow (by norm_num : 2 ≠ 0), zero_add]
    rw [mul_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith), Real.sqrt_sq_eq_abs]
  have hle_all : ∀ v : Fin 3 → ℝ, blochNormSq v = 1 →
      blochNorm (blochLinearMap (bscChannel q hq0 (by linarith)) *ᵥ v) ≤ 1 - 2 * q := by
    intro v hv
    rw [hnorm v]
    have hv2 : |v 2| ≤ 1 := by
      have hsq : (v 2) ^ 2 ≤ 1 := by
        have : (v 2) ^ 2 ≤ blochNormSq v := by
          unfold blochNormSq; rw [Fin.sum_univ_three]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        linarith
      nlinarith [sq_abs (v 2), abs_nonneg (v 2)]
    nlinarith
  apply le_antisymm
  · obtain ⟨e, he, heq⟩ := blochOpNorm_attained (bscChannel q hq0 (by linarith))
    rw [← heq]
    exact hle_all e he
  · unfold blochOpNorm
    have hbdd : BddAbove { r : ℝ | ∃ v : Fin 3 → ℝ, blochNormSq v = 1 ∧
        r = blochNorm (blochLinearMap (bscChannel q hq0 (by linarith)) *ᵥ v) } := by
      refine ⟨1 - 2 * q, ?_⟩
      rintro r ⟨v, hv, rfl⟩
      exact hle_all v hv
    exact le_csSup hbdd
      ⟨![0, 0, 1], by simp [blochNormSq, Fin.sum_univ_three], by simp [hnorm]⟩

/-- Binary entropy is bounded below by `H₂(q)` on `[q, 1 - q]` for `q ∈ [0, 1/2]`. -/
private lemma binaryEntropy_ge_of_mem_Icc {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    (hp1 : q ≤ p) (hp2 : p ≤ 1 - q) : binaryEntropy q ≤ binaryEntropy p := by
  by_cases hq : q = 1 / 2
  · have : p = 1 / 2 := by linarith
    rw [hq, this]
  · have hqlt : q < 1 / 2 := lt_of_le_of_ne hq1 hq
    -- Write `p = (1 - t) * q + t * (1 - q)` with `t ∈ [0, 1]` and use Bloch-ball concavity
    let t : ℝ := (p - q) / (1 - 2 * q)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hp_eq : p = (1 - t) * q + t * (1 - q) := by
      have hne : (1 - 2 * q : ℝ) ≠ 0 := by linarith
      dsimp only [t]
      have h1 : (1 - (p - q) / (1 - 2 * q)) * q + (p - q) / (1 - 2 * q) * (1 - q) =
          q + (p - q) / (1 - 2 * q) * (1 - 2 * q) := by ring
      rw [h1, div_mul_cancel₀ _ hne]; ring
    -- Apply `blochEntropy_strong_concavity` on `w₀ = (0, 0, 1 - 2q)` and `w₁ = (0, 0, -(1 - 2q))`
    let w₀ : Fin 3 → ℝ := ![0, 0, 1 - 2 * q]
    let w₁ : Fin 3 → ℝ := ![0, 0, -(1 - 2 * q)]
    have hw₀2 : w₀ 2 = 1 - 2 * q := rfl
    have hw₁2 : w₁ 2 = -(1 - 2 * q) := rfl
    have hw₀ : blochNormSq w₀ ≤ 1 := by
      unfold blochNormSq; rw [Fin.sum_univ_three]
      change (0 : ℝ) ^ 2 + 0 ^ 2 + (1 - 2 * q) ^ 2 ≤ 1; nlinarith
    have hw₁ : blochNormSq w₁ ≤ 1 := by
      unfold blochNormSq; rw [Fin.sum_univ_three]
      change (0 : ℝ) ^ 2 + 0 ^ 2 + (-(1 - 2 * q)) ^ 2 ≤ 1; nlinarith
    have hconc := blochEntropy_strong_concavity w₀ w₁ hw₀ hw₁ ht0 ht1
    have hfw₀ : binaryEntropy ((1 + blochNorm w₀) / 2) = binaryEntropy q := by
      have hn : blochNorm w₀ = 1 - 2 * q := by
        unfold blochNorm blochNormSq; rw [Fin.sum_univ_three]
        change Real.sqrt ((0 : ℝ) ^ 2 + 0 ^ 2 + (1 - 2 * q) ^ 2) = 1 - 2 * q
        rw [zero_pow (by norm_num), zero_add, zero_add, Real.sqrt_sq (by linarith)]
      rw [hn, show (1 + (1 - 2 * q)) / 2 = 1 - q by ring, binaryEntropy_symm]
    have hfw₁ : binaryEntropy ((1 + blochNorm w₁) / 2) = binaryEntropy q := by
      have hn : blochNorm w₁ = 1 - 2 * q := by
        unfold blochNorm blochNormSq; rw [Fin.sum_univ_three]
        change Real.sqrt ((0 : ℝ) ^ 2 + 0 ^ 2 + (-(1 - 2 * q)) ^ 2) = 1 - 2 * q
        rw [zero_pow (by norm_num), zero_add, zero_add, neg_sq, Real.sqrt_sq (by linarith)]
      rw [hn, show (1 + (1 - 2 * q)) / 2 = 1 - q by ring, binaryEntropy_symm]
    have hfw : binaryEntropy ((1 + blochNorm (fun j => (1 - t) * w₀ j + t * w₁ j)) / 2) = binaryEntropy p := by
      have hvec : (1 - t) * (1 - 2 * q) + t * (-(1 - 2 * q)) = 1 - 2 * p := by
        rw [hp_eq]; ring
      have hn : blochNorm (fun j => (1 - t) * w₀ j + t * w₁ j) = |1 - 2 * p| := by
        unfold blochNorm blochNormSq; rw [Fin.sum_univ_three]
        change Real.sqrt (((1 - t) * 0 + t * 0) ^ 2 + ((1 - t) * 0 + t * 0) ^ 2 +
          ((1 - t) * (1 - 2 * q) + t * (-(1 - 2 * q))) ^ 2) = |1 - 2 * p|
        rw [hvec]; simp [Real.sqrt_sq_eq_abs]
      rw [hn]
      by_cases hle : 0 ≤ 1 - 2 * p
      · rw [abs_of_nonneg hle, show (1 + (1 - 2 * p)) / 2 = 1 - p by ring, binaryEntropy_symm]
      · rw [abs_of_neg (lt_of_not_ge hle), show (1 + -(1 - 2 * p)) / 2 = p by ring]
    rw [hfw, hfw₀, hfw₁] at hconc
    have hnn : 0 ≤ t * (1 - t) / (2 * Real.log 2) * blochNormSq (fun j => w₁ j - w₀ j) :=
      mul_nonneg (div_nonneg (mul_nonneg ht0 (by linarith)) (by positivity)) (blochNormSq_nonneg _)
    linarith

/-- `holevoCap (bscChannel q) = 1 - binaryEntropy q` for `q ∈ [0, 1/2]`. -/
lemma bscChannel_holevoCap (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    holevoCap (bscChannel q hq0 (by linarith)) = 1 - binaryEntropy q := by
  let Nq := bscChannel q hq0 (by linarith)
  have hS_ge : ∀ σ : DensityMatrix 2, binaryEntropy q ≤ matEntropy (Nq.applyMat σ.mat) := by
    intro σ
    have h00_im : (σ.mat 0 0).im = 0 := by
      have := congrArg (fun K : Matrix (Fin 2) (Fin 2) ℂ => (K 0 0).im) σ.posSemidef.isHermitian.eq
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this; linarith
    have h11_im : (σ.mat 1 1).im = 0 := by
      have := congrArg (fun K : Matrix (Fin 2) (Fin 2) ℂ => (K 1 1).im) σ.posSemidef.isHermitian.eq
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this; linarith
    have h00_nn : 0 ≤ (σ.mat 0 0).re := (Complex.nonneg_iff.mp (σ.posSemidef.diag_nonneg (i := 0))).1
    have h11_nn : 0 ≤ (σ.mat 1 1).re := (Complex.nonneg_iff.mp (σ.posSemidef.diag_nonneg (i := 1))).1
    have htr : (σ.mat 0 0).re + (σ.mat 1 1).re = 1 := by
      have := congrArg Complex.re σ.trace_one
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using this
    let p0 : ℝ := (1 - q) * (σ.mat 0 0).re + q * (σ.mat 1 1).re
    have hp0_eq : Nq.applyMat σ.mat = Matrix.diagonal (fun i : Fin 2 => ((![p0, 1 - p0] i : ℝ) : ℂ)) := by
      rw [bscChannel_apply]
      have h00 : σ.mat 0 0 = ((σ.mat 0 0).re : ℂ) := Complex.ext rfl (by simp [h00_im])
      have h11 : σ.mat 1 1 = ((σ.mat 1 1).re : ℂ) := Complex.ext rfl (by simp [h11_im])
      ext i k; fin_cases i <;> fin_cases k
      · simp only [Matrix.diagonal_apply_eq, Fin.isValue, Matrix.cons_val_zero]
        rw [h00, h11]; dsimp only [p0]; push_cast; ring
      · simp
      · simp
      · simp only [Matrix.diagonal_apply_eq, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons]
        rw [h00, h11]; dsimp only [p0]
        have h1p : 1 - ((1 - q) * (σ.mat 0 0).re + q * (σ.mat 1 1).re) =
            q * (σ.mat 0 0).re + (1 - q) * (σ.mat 1 1).re := by linarith
        rw [h1p]; push_cast; ring
    rw [hp0_eq, matEntropy_diag_real]
    have hbin : ∑ i : Fin 2, negPLogP (![p0, 1 - p0] i) = binaryEntropy p0 := by
      simp [Fin.sum_univ_two, binaryEntropy]
    rw [hbin]
    exact binaryEntropy_ge_of_mem_Icc hq0 hq1 (by dsimp only [p0]; nlinarith) (by dsimp only [p0]; nlinarith)
  apply le_antisymm
  · apply csSup_le
    · refine ⟨0, 1, ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩, fun _ => maxMixedState 2 (by norm_num), ?_⟩
      simp [holevoEnsemble]
    · rintro r ⟨m, P, σ, rfl⟩
      unfold holevoEnsemble; dsimp only
      have havg_pos : (∑ x : Fin m, (P.pmf x : ℂ) • Nq.applyMat (σ x).mat).PosSemidef :=
        posSemidef_finset_sum _ fun x _ =>
          (applyMat_posSemidef _ (σ x).posSemidef).smul (Complex.zero_le_real.mpr (P.nonneg x))
      have havg_tr : (∑ x : Fin m, (P.pmf x : ℂ) • Nq.applyMat (σ x).mat).trace = 1 := by
        rw [Matrix.trace_sum]
        simp_rw [Matrix.trace_smul, applyMat_trace, smul_eq_mul, (σ _).trace_one, mul_one,
          ← Complex.ofReal_sum, P.sum_one, Complex.ofReal_one]
      have h1 := matEntropy_le_log2_of_posSemidef_trace_one havg_pos havg_tr (by norm_num)
      have hlog2 : log2 ((2 : ℕ) : ℝ) = 1 := by
        unfold log2; rw [Nat.cast_ofNat]; exact div_self (ne_of_gt (Real.log_pos (by norm_num)))
      have h2 : binaryEntropy q ≤ ∑ x : Fin m, P.pmf x * matEntropy (Nq.applyMat (σ x).mat) := by
        calc binaryEntropy q = ∑ x : Fin m, P.pmf x * binaryEntropy q := by
              rw [← Finset.sum_mul, P.sum_one, one_mul]
          _ ≤ ∑ x : Fin m, P.pmf x * matEntropy (Nq.applyMat (σ x).mat) :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hS_ge (σ x)) (P.nonneg x)
      linarith
  · -- Lower bound via `{1/2 |0⟩⟨0|, 1/2 |1⟩⟨1|}`
    let P2 : ProbDist (Fin 2) :=
      { pmf := fun _ => 1 / 2
        nonneg := fun _ => by norm_num
        sum_one := by norm_num [Fin.sum_univ_two] }
    let e0 : Fin 2 → ℂ := ![1, 0]
    let e1 : Fin 2 → ℂ := ![0, 1]
    let σ2 : Fin 2 → DensityMatrix 2 := fun s =>
      if s = 0 then
        { mat := ketBra e0 e0
          posSemidef := ketBra_posSemidef e0
          trace_one := by simp [ketBra_trace, e0, Fin.sum_univ_two] }
      else
        { mat := ketBra e1 e1
          posSemidef := ketBra_posSemidef e1
          trace_one := by simp [ketBra_trace, e1, Fin.sum_univ_two] }
    have h0 : Nq.applyMat (σ2 0).mat = Matrix.diagonal (fun i : Fin 2 => ((![1 - q, q] i : ℝ) : ℂ)) := by
      rw [bscChannel_apply]
      ext i k; fin_cases i <;> fin_cases k <;>
        (dsimp [σ2, ketBra, e0]; norm_num)
    have h1 : Nq.applyMat (σ2 1).mat = Matrix.diagonal (fun i : Fin 2 => ((![q, 1 - q] i : ℝ) : ℂ)) := by
      rw [bscChannel_apply]
      ext i k; fin_cases i <;> fin_cases k <;>
        (dsimp [σ2, ketBra, e1]; norm_num)
    have hS0 : matEntropy (Nq.applyMat (σ2 0).mat) = binaryEntropy q := by
      rw [h0, matEntropy_diag_real, Fin.sum_univ_two]
      simp [binaryEntropy, add_comm]
    have hS1 : matEntropy (Nq.applyMat (σ2 1).mat) = binaryEntropy q := by
      rw [h1, matEntropy_diag_real, Fin.sum_univ_two]
      simp [binaryEntropy]
    have havg : ∑ x : Fin 2, (P2.pmf x : ℂ) • Nq.applyMat (σ2 x).mat =
        Matrix.diagonal (fun _ : Fin 2 => (((1 / 2 : ℝ) : ℝ) : ℂ)) := by
      rw [Fin.sum_univ_two, h0, h1]
      ext i k; fin_cases i <;> fin_cases k <;>
        (dsimp [P2]; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
          smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]; norm_num; try ring)
    have hSavg : matEntropy (∑ x : Fin 2, (P2.pmf x : ℂ) • Nq.applyMat (σ2 x).mat) = 1 := by
      rw [havg, matEntropy_diag_real]
      have hlog : log2 (1 / 2 : ℝ) = -1 := by
        rw [log2, one_div, Real.log_inv, neg_div, div_self (ne_of_gt (Real.log_pos (by norm_num)))]
      simp only [Fin.sum_univ_two, negPLogP, if_neg (show ¬ ((1 / 2 : ℝ) ≤ 0) by norm_num), hlog]
      ring
    have hle := holevoEnsemble_le_holevoCap Nq (by norm_num) P2 σ2
    unfold holevoEnsemble at hle; dsimp only at hle
    rw [hSavg, Fin.sum_univ_two, hS0, hS1] at hle
    dsimp only [P2] at hle
    linarith

/-! ### `n`-Copy Action of `N_q^{⊗ n}` and GHZ-Basis Ensemble -/

/-- Bitwise complement of an `n`-qubit basis index `z : Fin (2 ^ n)`. -/
def compIdx (n : ℕ) (z : Fin (2 ^ n)) : Fin (2 ^ n) :=
  idxOfBits n (fun j => if bitOfIdx n z j = 0 then 1 else 0)

lemma bitOfIdx_compIdx (n : ℕ) (z : Fin (2 ^ n)) (j : Fin n) :
    bitOfIdx n (compIdx n z) j = if bitOfIdx n z j = 0 then 1 else 0 := by
  unfold compIdx; rw [bitOfIdx_idxOfBits]

lemma compIdx_involutive (n : ℕ) (z : Fin (2 ^ n)) : compIdx n (compIdx n z) = z := by
  apply (bitEquiv n).injective
  funext j
  change bitOfIdx n (compIdx n (compIdx n z)) j = bitOfIdx n z j
  rw [bitOfIdx_compIdx, bitOfIdx_compIdx]
  generalize bitOfIdx n z j = b; fin_cases b <;> simp

lemma compIdx_ne_self {n : ℕ} (hn : 1 ≤ n) (z : Fin (2 ^ n)) : compIdx n z ≠ z := by
  intro h
  have hb := congrArg (fun idx => bitOfIdx n idx ⟨0, hn⟩) h
  rw [bitOfIdx_compIdx] at hb
  generalize bitOfIdx n z ⟨0, hn⟩ = b at hb
  fin_cases b <;> simp at hb

/-- Product BSC transition probability `p_z(y) = q^{d_H(z, y)} (1 - q)^{n - d_H(z, y)}`. -/
def bscProb (q : ℝ) (n : ℕ) (z y : Fin (2 ^ n)) : ℝ :=
  ∏ j : Fin n, if bitOfIdx n z j = bitOfIdx n y j then 1 - q else q

lemma bscProb_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) (z y : Fin (2 ^ n)) :
    0 < bscProb q n z y :=
  Finset.prod_pos fun j _ => by split_ifs <;> linarith

lemma bscProb_sum_one (q : ℝ) (n : ℕ) (z : Fin (2 ^ n)) :
    ∑ y : Fin (2 ^ n), bscProb q n z y = 1 := by
  unfold bscProb
  rw [← Equiv.sum_comp (bitEquiv n).symm]
  simp only [bitEquiv, Equiv.coe_fn_symm_mk, bitOfIdx_idxOfBits]
  rw [← Fintype.prod_sum (fun (j : Fin n) (c : Fin 2) => if bitOfIdx n z j = c then 1 - q else q)]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [Fin.sum_univ_two]
  generalize bitOfIdx n z j = b; fin_cases b <;> simp

lemma bscProb_entropy (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) (z : Fin (2 ^ n)) :
    ∑ y : Fin (2 ^ n), negPLogP (bscProb q n z y) = (n : ℝ) * binaryEntropy q := by
  induction n with
  | zero =>
    have h1 : ∀ y : Fin (2 ^ 0), bscProb q 0 z y = 1 := fun _ => by simp [bscProb]
    simp [h1, negPLogP, log2]
  | succ m ih =>
    -- Split `y : Fin (2 ^ (m + 1))` into `(y' : Fin (2 ^ m), b : Fin 2)` via `bitEquiv`
    let e : Fin (2 ^ m) × Fin 2 ≃ Fin (2 ^ (m + 1)) :=
      { toFun := fun p => ⟨p.1.1 * 2 + p.2.1, by have := p.1.2; have := p.2.2; rw [pow_succ]; omega⟩
        invFun := fun y => (⟨y.1 / 2, Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using y.2)⟩,
          ⟨y.1 % 2, Nat.mod_lt _ (by omega)⟩)
        left_inv := fun ⟨y', b⟩ => by
          apply Prod.ext <;> ext <;> simp [Nat.mul_add_div, Nat.mul_add_mod] <;> have := b.2 <;> omega
        right_inv := fun y => by ext; dsimp; omega }
    let z' : Fin (2 ^ m) := (e.symm z).1
    let bz : Fin 2 := (e.symm z).2
    have hprob_split : ∀ p : Fin (2 ^ m) × Fin 2,
        bscProb q (m + 1) z (e p) =
          bscProb q m z' p.1 * (if bz = p.2 then 1 - q else q) := by
      intro ⟨y', b⟩
      unfold bscProb
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hcast : ∀ (idx : Fin (2 ^ (m + 1))),
            bitOfIdx (m + 1) idx j.castSucc = bitOfIdx m (e.symm idx).1 j := fun idx => by
          ext; have hj : m - j.1 = (m - 1 - j.1) + 1 := by omega
          simp only [bitOfIdx, e, Equiv.coe_fn_symm_mk, Fin.val_castSucc, Nat.add_sub_cancel, hj,
            pow_succ, mul_comm (2 ^ (m - 1 - j.1)) 2, ← Nat.div_div_eq_div_mul]
        rw [hcast z, hcast (e (y', b)), Equiv.symm_apply_apply]
      · have hlast : ∀ (idx : Fin (2 ^ (m + 1))),
            bitOfIdx (m + 1) idx (Fin.last m) = (e.symm idx).2 := fun idx => by
          ext; simp [bitOfIdx, e]
        rw [hlast z, hlast (e (y', b)), Equiv.symm_apply_apply]
    have hneg_mul : ∀ {a b : ℝ}, 0 < a → 0 < b →
        negPLogP (a * b) = b * negPLogP a + a * negPLogP b := fun {a b} ha hb => by
      unfold negPLogP log2
      rw [if_neg (not_le.mpr (mul_pos ha hb)), if_neg (not_le.mpr ha), if_neg (not_le.mpr hb),
        Real.log_mul (ne_of_gt ha) (ne_of_gt hb)]
      ring
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hterm : ∀ (y' : Fin (2 ^ m)) (b : Fin 2),
        negPLogP (bscProb q (m + 1) z (e (y', b))) =
        (if bz = b then 1 - q else q) * negPLogP (bscProb q m z' y') +
        bscProb q m z' y' * negPLogP (if bz = b then 1 - q else q) := fun y' b => by
      rw [hprob_split (y', b)]
      exact hneg_mul (bscProb_pos hq0 hq1 m z' y') (by split_ifs <;> linarith)
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hsum_b : ∑ b : Fin 2, (if bz = b then 1 - q else q) = 1 := by
      rw [Fin.sum_univ_two]
      by_cases hbz : bz = 0
      · simp [hbz]
      · have hbz1 : bz = 1 := by omega
        simp [hbz1]
    have hsum_Hb : ∑ b : Fin 2, negPLogP (if bz = b then 1 - q else q) = binaryEntropy q := by
      rw [Fin.sum_univ_two]
      by_cases hbz : bz = 0
      · simp [hbz, binaryEntropy, add_comm]
      · have hbz1 : bz = 1 := by omega
        simp [hbz1, binaryEntropy]
    simp_rw [hsum_b, one_mul, hsum_Hb, ← Finset.sum_mul, bscProb_sum_one q m z', one_mul, ih z']
    push_cast; ring

/-- Exact action of `N_q^{⊗ n}`: outputs a diagonal matrix with diagonal `(N_q^{⊗ n}(ρ))_{yy} = ∑_z p_z(y) ρ_{zz}`. -/
lemma bscChannel_power_apply {n : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    channelPowerApply (bscChannel q hq0 hq1) n ρ =
      Matrix.diagonal (fun y : Fin (2 ^ n) => ∑ z : Fin (2 ^ n), (bscProb q n z y : ℂ) * ρ z z) := by
  let Nq := bscChannel q hq0 hq1
  change channelPowerApply Nq n ρ = _
  -- Entrywise via `Fintype.prod_sum` (identical to `channelPowerApply_eq_of_applyMat_eq`)
  ext i k
  unfold channelPowerApply
  simp only [Matrix.sum_apply, Matrix.mul_apply, kronPowerMat_conjTranspose, kronPowerMat_apply,
    Matrix.diagonal_apply]
  have hswap : ∀ s : Fin n → Fin Nq.numKraus,
      ∑ x : Fin (2 ^ n),
        (∑ y : Fin (2 ^ n), (∏ j : Fin n, Nq.kraus (s j) (bitOfIdx n i j) (bitOfIdx n y j)) * ρ y x) *
          ∏ j : Fin n, (Nq.kraus (s j))ᴴ (bitOfIdx n x j) (bitOfIdx n k j) =
      ∑ y : Fin (2 ^ n), ∑ x : Fin (2 ^ n),
        ρ y x * ∏ j : Fin n,
          (Nq.kraus (s j) (bitOfIdx n i j) (bitOfIdx n y j) *
            (Nq.kraus (s j))ᴴ (bitOfIdx n x j) (bitOfIdx n k j)) := by
    intro s
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib]; ring
  simp_rw [hswap]
  rw [Finset.sum_comm]
  have h1 : ∀ y : Fin (2 ^ n),
      ∑ s : Fin n → Fin Nq.numKraus, ∑ x : Fin (2 ^ n),
        ρ y x * ∏ j : Fin n,
          (Nq.kraus (s j) (bitOfIdx n i j) (bitOfIdx n y j) *
            (Nq.kraus (s j))ᴴ (bitOfIdx n x j) (bitOfIdx n k j)) =
      ∑ x : Fin (2 ^ n),
        ρ y x * ∏ j : Fin n,
          (Nq.applyMat (Matrix.single (bitOfIdx n y j) (bitOfIdx n x j) 1))
            (bitOfIdx n i j) (bitOfIdx n k j) := by
    intro y
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (j : Fin n) (a : Fin Nq.numKraus) =>
      Nq.kraus a (bitOfIdx n i j) (bitOfIdx n y j) * (Nq.kraus a)ᴴ (bitOfIdx n x j) (bitOfIdx n k j))]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [QuantumChannel.applyMat, Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (bitOfIdx n x j)]
    · rw [Finset.sum_eq_single (bitOfIdx n y j)]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc
      have h0 : ∑ b : Fin 2, Nq.kraus a (bitOfIdx n i j) b *
          (if bitOfIdx n y j = b ∧ bitOfIdx n x j = c then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ => by simp [hc.symm]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  have hsite : ∀ (y x : Fin (2 ^ n)) (j : Fin n),
      (Nq.applyMat (Matrix.single (bitOfIdx n y j) (bitOfIdx n x j) 1))
        (bitOfIdx n i j) (bitOfIdx n k j) =
      if bitOfIdx n i j = bitOfIdx n k j ∧ bitOfIdx n y j = bitOfIdx n x j then
        ((if bitOfIdx n y j = bitOfIdx n i j then 1 - q else q : ℝ) : ℂ)
      else 0 := by
    intro y x j
    dsimp only [Nq]; rw [bscChannel_apply]
    generalize bitOfIdx n y j = byj
    generalize bitOfIdx n x j = bxj
    generalize bitOfIdx n i j = bij
    generalize bitOfIdx n k j = bkj
    fin_cases byj <;> fin_cases bxj <;> fin_cases bij <;> fin_cases bkj <;>
      simp [Matrix.single_apply]
  simp_rw [hsite]
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single z]
    · simp only [true_and, ↓reduceIte, bscProb, Complex.ofReal_prod]; ring
    · intro x _ hxz
      have hex : ∃ j : Fin n, bitOfIdx n z j ≠ bitOfIdx n x j := by
        by_contra h; push Not at h; exact hxz ((bitEquiv n).injective (funext h)).symm
      rcases hex with ⟨j, hj⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hik]
    have hex : ∃ j : Fin n, bitOfIdx n i j ≠ bitOfIdx n k j := by
      by_contra h; push Not at h; exact hik ((bitEquiv n).injective (funext h))
    rcases hex with ⟨j, hj⟩
    exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => by
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]

/-! ### GHZ-Basis Ensemble and Main Proposition 1 (`prop:nosum`) -/

/-- GHZ-type pure state vector `|ψ_x⟩ = (1/√2)(|z⟩ + ε|z̄⟩)` indexed by `x : Fin (2 ^ n)`. -/
def ghzVec {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 ^ n)) : Fin (2 ^ n) → ℂ :=
  let b0 := bitOfIdx n x ⟨0, hn⟩
  let z := if b0 = 0 then x else compIdx n x
  let sgn : ℂ := if b0 = 0 then 1 else -1
  fun y => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((if y = z then 1 else 0) + sgn * (if y = compIdx n z then 1 else 0))

/-- GHZ-type pure density matrix `ρ_x = |ψ_x⟩⟨ψ_x|`. -/
def ghzState {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 ^ n)) : DensityMatrix (2 ^ n) where
  mat := ketBra (ghzVec hn x) (ghzVec hn x)
  posSemidef := ketBra_posSemidef _
  trace_one := by
    let b0 := bitOfIdx n x ⟨0, hn⟩
    let z := if b0 = 0 then x else compIdx n x
    have hne : compIdx n z ≠ z := compIdx_ne_self hn z
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [ketBra_trace]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ (compIdx n z)⟩)]
    have hrest : ∑ y ∈ (Finset.univ.erase z).erase (compIdx n z),
        star (ghzVec hn x y) * ghzVec hn x y = 0 :=
      Finset.sum_eq_zero fun y hy => by
        have hyc := (Finset.mem_erase.mp hy).1
        have hyz := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        simp [ghzVec, z, b0, hyz, hyc]
    rw [hrest, add_zero]
    simp only [ghzVec, z, b0, ↓reduceIte, if_neg hne, if_neg hne.symm, mul_zero, add_zero, zero_add,
      mul_one, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]
    by_cases hb : bitOfIdx n x ⟨0, hn⟩ = 0 <;> simp [hb]
    · linear_combination 2 * hsq
    · linear_combination 2 * hsq

/-- **Proposition 1 (`prop:nosum`, Unconditional)**:
For any `q ∈ (0, 1/2)` and every `n ≥ 2`, the uniform GHZ-basis ensemble `E_n` for the
classical measure-and-prepare BSC `N_q` has `det(ρ_{x,j}) = 1/4` at every site `j`
(so `∑_j det(ρ_{x,j}) = n / 4`), while `n * χ(N_q) - χ(N_q^{⊗ n}; E_n) < 1`. -/
theorem proposition1_no_sum_obstruction
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 2) {n : ℕ} (hn : 2 ≤ n) :
    let Nq := bscChannel q (le_of_lt hq0) (by linarith)
    ∃ (P : ProbDist (Fin (2 ^ n))) (ρ : Fin (2 ^ n) → DensityMatrix (2 ^ n)),
      (∀ (x : Fin (2 ^ n)) (j : Fin n), (singleSiteMarginal (ρ x) j).mat.det.re = 1 / 4) ∧
      (n : ℝ) * holevoCap Nq - holevoEnsembleN Nq n P ρ < 1 := by
  intro Nq
  have hn1 : 1 ≤ n := by omega
  let P : ProbDist (Fin (2 ^ n)) :=
    { pmf := fun _ => ((2 ^ n : ℕ) : ℝ)⁻¹
      nonneg := fun _ => by positivity
      sum_one := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ (by positivity) }
  let ρ : Fin (2 ^ n) → DensityMatrix (2 ^ n) := fun x => ghzState hn1 x
  refine ⟨P, ρ, ?_, ?_⟩
  · -- Single-site marginal of `ghzState` is `(1/2) I₂`, hence `det = 1/4`
    intro x j
    let b0 := bitOfIdx n x ⟨0, hn1⟩
    let z := if b0 = 0 then x else compIdx n x
    -- Since `n ≥ 2`, there exists `k ≠ j`
    have hk_ex : ∃ k : Fin n, k ≠ j := by
      by_cases hj0 : j.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp [hj0] at this⟩
      · exact ⟨⟨0, hn1⟩, fun h => hj0 (congrArg Fin.val h).symm⟩
    rcases hk_ex with ⟨k, hkj⟩
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hmarg : (singleSiteMarginal (ρ x) j).mat = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext c₁ c₂
      simp only [singleSiteMarginal, singleSiteMarginalMat, ρ, ghzState, ketBra, Matrix.of_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      -- For any `f` with `f j = 0`, `idxOfBits n (update f j c₁)` and `idxOfBits n (update f j c₂)`
      -- agree on site `k ≠ j`, whereas `z` and `compIdx n z` differ on site `k`!
      have hterm : ∀ f : {f : Fin n → Fin 2 // f j = 0},
          ghzVec hn1 x (idxOfBits n (Function.update f.1 j c₁)) *
            star (ghzVec hn1 x (idxOfBits n (Function.update f.1 j c₂))) =
          if c₁ = c₂ ∧ (idxOfBits n (Function.update f.1 j c₁) = z ∨
              idxOfBits n (Function.update f.1 j c₁) = compIdx n z) then (1 / 2 : ℂ) else 0 := by
        intro f
        let u₁ := idxOfBits n (Function.update f.1 j c₁)
        let u₂ := idxOfBits n (Function.update f.1 j c₂)
        have huk : bitOfIdx n u₁ k = bitOfIdx n u₂ k := by
          simp [u₁, u₂, bitOfIdx_idxOfBits, hkj]
        have hzk : bitOfIdx n z k ≠ bitOfIdx n (compIdx n z) k := by
          rw [bitOfIdx_compIdx]
          generalize bitOfIdx n z k = b; fin_cases b <;> simp
        have hno_cross1 : ¬ (u₁ = z ∧ u₂ = compIdx n z) := fun ⟨h1, h2⟩ => by
          have h1' : bitOfIdx n u₁ k = bitOfIdx n z k := congrArg (fun idx => bitOfIdx n idx k) h1
          have h2' : bitOfIdx n u₂ k = bitOfIdx n (compIdx n z) k := congrArg (fun idx => bitOfIdx n idx k) h2
          exact hzk (h1'.symm.trans (huk.trans h2'))
        have hno_cross2 : ¬ (u₁ = compIdx n z ∧ u₂ = z) := fun ⟨h1, h2⟩ => by
          have h1' : bitOfIdx n u₁ k = bitOfIdx n (compIdx n z) k := congrArg (fun idx => bitOfIdx n idx k) h1
          have h2' : bitOfIdx n u₂ k = bitOfIdx n z k := congrArg (fun idx => bitOfIdx n idx k) h2
          exact hzk (h2'.symm.trans (huk.symm.trans h1'))
        have hne_z : z ≠ compIdx n z := (compIdx_ne_self hn1 z).symm
        change ghzVec hn1 x u₁ * star (ghzVec hn1 x u₂) =
          if c₁ = c₂ ∧ (u₁ = z ∨ u₁ = compIdx n z) then (1 / 2 : ℂ) else 0
        by_cases h1z : u₁ = z
        · have h2c : u₂ ≠ compIdx n z := fun h => hno_cross1 ⟨h1z, h⟩
          by_cases h2z : u₂ = z
          · have hc : c₁ = c₂ := by
              have hbit := congrArg (fun idx => bitOfIdx n idx j) (h1z.trans h2z.symm)
              simpa [u₁, u₂, bitOfIdx_idxOfBits] using hbit
            rw [if_pos ⟨hc, Or.inl h1z⟩]
            simp only [ghzVec, z, b0, h1z, h2z, hne_z, ↓reduceIte, mul_zero, add_zero, mul_one,
              star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal, star_one]
            exact hsq
          · have hnc : c₁ ≠ c₂ := fun h => h2z (by subst h; exact h1z)
            rw [if_neg (by simp [hnc])]
            simp [ghzVec, z, b0, h1z, h2z, h2c, hne_z]
        · by_cases h1c : u₁ = compIdx n z
          · have h2z : u₂ ≠ z := fun h => hno_cross2 ⟨h1c, h⟩
            by_cases h2c : u₂ = compIdx n z
            · have hc : c₁ = c₂ := by
                have hbit := congrArg (fun idx => bitOfIdx n idx j) (h1c.trans h2c.symm)
                simpa [u₁, u₂, bitOfIdx_idxOfBits] using hbit
              rw [if_pos ⟨hc, Or.inr h1c⟩]
              simp only [ghzVec, z, b0, h1c, h2c, hne_z.symm, ↓reduceIte, zero_add, mul_one,
                star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]
              by_cases hb : bitOfIdx n x ⟨0, hn1⟩ = 0 <;> simp [hb] <;>
                simpa [one_div] using hsq
            · have hnc : c₁ ≠ c₂ := fun h => h2c (by subst h; exact h1c)
              rw [if_neg (by simp [hnc])]
              simp [ghzVec, z, b0, h1c, h2z, h2c]
          · rw [if_neg (by simp [h1z, h1c])]
            simp [ghzVec, z, b0, h1z, h1c]
      simp_rw [hterm]
      by_cases hc : c₁ = c₂
      · subst hc
        simp only [true_and, ↓reduceIte, mul_one]
        -- Exactly one `f` with `f j = 0` gives `z` or `compIdx n z` (since `z` and `compIdx n z` have opposite bit at `j`!)
        let fStar : {f : Fin n → Fin 2 // f j = 0} :=
          if bitOfIdx n z j = c₁ then ⟨Function.update (bitOfIdx n z) j 0, by simp⟩
          else ⟨Function.update (bitOfIdx n (compIdx n z)) j 0, by simp⟩
        rw [Finset.sum_eq_single fStar]
        · have hmem : idxOfBits n (Function.update fStar.1 j c₁) = z ∨
              idxOfBits n (Function.update fStar.1 j c₁) = compIdx n z := by
            by_cases hbj : bitOfIdx n z j = c₁
            · left
              simp only [fStar, if_pos hbj]
              have hupd : Function.update (Function.update (bitOfIdx n z) j 0) j c₁ = bitOfIdx n z := by
                funext l; by_cases hl : l = j
                · subst hl; simp [hbj]
                · simp [hl]
              rw [hupd, idxOfBits_bitOfIdx]
            · right
              simp only [fStar, if_neg hbj]
              have hbc : bitOfIdx n (compIdx n z) j = c₁ := by
                rw [bitOfIdx_compIdx]
                generalize bitOfIdx n z j = b at hbj ⊢
                fin_cases b <;> fin_cases c₁ <;> simp_all
              have hupd : Function.update (Function.update (bitOfIdx n (compIdx n z)) j 0) j c₁ =
                  bitOfIdx n (compIdx n z) := by
                funext l; by_cases hl : l = j
                · subst hl; simp [hbc]
                · simp [hl]
              rw [hupd, idxOfBits_bitOfIdx]
          rw [if_pos hmem]; norm_num
        · intro f _ hf
          rw [if_neg]
          rintro (h1 | h2)
          · apply hf
            have hbj : bitOfIdx n z j = c₁ := by
              have := congrArg (fun idx => bitOfIdx n idx j) h1
              simpa [bitOfIdx_idxOfBits] using this.symm
            apply Subtype.ext; funext l
            simp only [fStar, if_pos hbj]
            by_cases hl : l = j
            · subst hl; simp [f.2]
            · have := congrArg (fun idx => bitOfIdx n idx l) h1
              simpa [bitOfIdx_idxOfBits, hl] using this
          · apply hf
            have hbc : bitOfIdx n (compIdx n z) j = c₁ := by
              have := congrArg (fun idx => bitOfIdx n idx j) h2
              simpa [bitOfIdx_idxOfBits] using this.symm
            have hbj : bitOfIdx n z j ≠ c₁ := by
              rw [bitOfIdx_compIdx] at hbc
              generalize bitOfIdx n z j = b at hbc ⊢
              fin_cases b <;> fin_cases c₁ <;> simp_all
            apply Subtype.ext; funext l
            simp only [fStar, if_neg hbj]
            by_cases hl : l = j
            · subst hl; simp [f.2]
            · have := congrArg (fun idx => bitOfIdx n idx l) h2
              simpa [bitOfIdx_idxOfBits, hl] using this
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hc]
    rw [hmarg, Matrix.det_fin_two]
    simp; norm_num
  · -- Show `n * χ(N_q) - χ(N_q^{⊗ n}; E_n) < 1`
    rw [bscChannel_holevoCap q (le_of_lt hq0) (le_of_lt hq1)]
    unfold holevoEnsembleN; dsimp only
    -- Step 1: Diagonal entries of `ρ x` are `(1/2)` at `z` and `compIdx n z`, `0` elsewhere
    have hdiag_ρ : ∀ (x y : Fin (2 ^ n)),
        (ρ x).mat y y =
          let z := if bitOfIdx n x ⟨0, hn1⟩ = 0 then x else compIdx n x
          if y = z ∨ y = compIdx n z then (1 / 2 : ℂ) else 0 := by
      intro x y
      let z := if bitOfIdx n x ⟨0, hn1⟩ = 0 then x else compIdx n x
      have hne : z ≠ compIdx n z := (compIdx_ne_self hn1 z).symm
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      change ghzVec hn1 x y * star (ghzVec hn1 x y) = _
      by_cases hyz : y = z
      · simp only [hyz, true_or, ↓reduceIte, ghzVec, z, hne, mul_zero, add_zero, star_mul',
          Complex.star_def, map_inv₀, Complex.conj_ofReal, star_one, mul_one]
        exact hsq
      · by_cases hyc : y = compIdx n z
        · simp only [hyc, or_true, ↓reduceIte, ghzVec, z, hne.symm, zero_add, mul_one, star_mul',
            Complex.star_def, map_inv₀, Complex.conj_ofReal]
          by_cases hb : bitOfIdx n x ⟨0, hn1⟩ = 0 <;> simp [hb] <;>
            simpa [one_div] using hsq
        · simp [ghzVec, z, hyz, hyc]
    -- Step 2: `N_q^{⊗ n}(ρ x) = diag(y ↦ (p_z(y) + p_{z̄}(y)) / 2)`
    have hNq_ρ : ∀ x : Fin (2 ^ n),
        let z := if bitOfIdx n x ⟨0, hn1⟩ = 0 then x else compIdx n x
        channelPowerApply Nq n (ρ x).mat =
          Matrix.diagonal (fun y : Fin (2 ^ n) =>
            (((bscProb q n z y + bscProb q n (compIdx n z) y) / 2 : ℝ) : ℂ)) := by
      intro x
      dsimp only [Nq]
      rw [bscChannel_power_apply]
      let z := if bitOfIdx n x ⟨0, hn1⟩ = 0 then x else compIdx n x
      have hne : compIdx n z ≠ z := compIdx_ne_self hn1 z
      congr 1; funext y
      simp_rw [hdiag_ρ x]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ (compIdx n z)⟩)]
      have hrest : ∑ w ∈ (Finset.univ.erase z).erase (compIdx n z),
          (bscProb q n w y : ℂ) * (if w = z ∨ w = compIdx n z then (1 / 2 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun w hw => by
          have hwc := (Finset.mem_erase.mp hw).1
          have hwz := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          simp [hwz, hwc]
      rw [hrest, add_zero, if_pos (Or.inl rfl), if_pos (Or.inr rfl)]
      push_cast; ring
    -- Step 3: Average output is `(2^n)⁻¹ • I_{2^n}`, so its entropy is `n`
    have havg : ∑ x : Fin (2 ^ n), (P.pmf x : ℂ) • channelPowerApply Nq n (ρ x).mat =
        ((((2 ^ n : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
      simp_rw [hNq_ρ]
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply,
        smul_eq_mul, P]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, mul_one, ← Finset.mul_sum]
        -- `∑_x (p_{z(x)}(a) + p_{comp(z(x))}(a)) / 2 = ∑_x p_x(a) = 1`
        have hsum_x : ∑ x : Fin (2 ^ n),
            (((bscProb q n (if bitOfIdx n x ⟨0, hn1⟩ = 0 then x else compIdx n x) a +
              bscProb q n (compIdx n (if bitOfIdx n x ⟨0, hn1⟩ = 0 then x else compIdx n x)) a) / 2 : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_sum]
          suffices hR : ∑ x : Fin (2 ^ n),
              (bscProb q n (if bitOfIdx n x ⟨0, hn1⟩ = 0 then x else compIdx n x) a +
                bscProb q n (compIdx n (if bitOfIdx n x ⟨0, hn1⟩ = 0 then x else compIdx n x)) a) / 2 = 1 by
            rw [hR, Complex.ofReal_one]
          have hsymm : ∀ w : Fin (2 ^ n), bscProb q n w a = bscProb q n a w := fun w =>
            Finset.prod_congr rfl fun j _ => by
              by_cases h : bitOfIdx n w j = bitOfIdx n a j
              · rw [if_pos h, if_pos h.symm]
              · rw [if_neg h, if_neg (Ne.symm h)]
          -- Each pair `{w, compIdx n w}` has one element with bit 0 = 0 and one with bit 0 = 1
          have hpair : ∑ x : Fin (2 ^ n),
              (bscProb q n (if bitOfIdx n x ⟨0, hn1⟩ = 0 then x else compIdx n x) a +
                bscProb q n (compIdx n (if bitOfIdx n x ⟨0, hn1⟩ = 0 then x else compIdx n x)) a) / 2 =
              (∑ x : Fin (2 ^ n), bscProb q n x a + ∑ x : Fin (2 ^ n), bscProb q n (compIdx n x) a) / 2 := by
            rw [← Finset.sum_div, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hb : bitOfIdx n x ⟨0, hn1⟩ = 0
            · simp [hb]
            · simp [hb, compIdx_involutive, add_comm]
          rw [hpair]
          have h1 : ∑ x : Fin (2 ^ n), bscProb q n x a = 1 := by
            simp_rw [hsymm]; exact bscProb_sum_one q n a
          have h2 : ∑ x : Fin (2 ^ n), bscProb q n (compIdx n x) a = 1 := by
            let eComp : Fin (2 ^ n) ≃ Fin (2 ^ n) :=
              { toFun := compIdx n
                invFun := compIdx n
                left_inv := compIdx_involutive n
                right_inv := compIdx_involutive n }
            exact (Equiv.sum_comp eComp (fun x => bscProb q n x a)).trans h1
          rw [h1, h2]; norm_num
        rw [hsum_x, mul_one]
      · simp [hab]
    have hSavg : matEntropy (∑ x : Fin (2 ^ n), (P.pmf x : ℂ) • channelPowerApply Nq n (ρ x).mat) = (n : ℝ) := by
      rw [havg]
      have hlog : log2 ((2 ^ n : ℕ) : ℝ) = (n : ℝ) := by
        unfold log2
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
          mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num)))]
      rw [← hlog]
      have hmax : ((((2 ^ n : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
          (maxMixedState (2 ^ n) (by positivity)).mat := by
        simp [maxMixedState]
      rw [hmax]
      exact (matEntropy_eq_log2_iff (by positivity) (maxMixedState (2 ^ n) (by positivity))).mpr (by
        simp [maxMixedState])
    -- Step 4: Strict mixture bound `S(N_q^{⊗ n}(ρ x)) < n * H₂(q) + 1` for every `x`
    have hSx_lt : ∀ x : Fin (2 ^ n),
        matEntropy (channelPowerApply Nq n (ρ x).mat) < (n : ℝ) * binaryEntropy q + 1 := by
      intro x
      rw [hNq_ρ x, matEntropy_diag_real]
      let z := if bitOfIdx n x ⟨0, hn1⟩ = 0 then x else compIdx n x
      have hpt : ∀ y : Fin (2 ^ n),
          negPLogP ((bscProb q n z y + bscProb q n (compIdx n z) y) / 2) <
          (bscProb q n z y + bscProb q n (compIdx n z) y) / 2 +
            (negPLogP (bscProb q n z y) + negPLogP (bscProb q n (compIdx n z) y)) / 2 := by
        intro y
        have hu : 0 < bscProb q n z y := bscProb_pos hq0 (by linarith) n z y
        have hv : 0 < bscProb q n (compIdx n z) y := bscProb_pos hq0 (by linarith) n (compIdx n z) y
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        unfold negPLogP log2
        rw [if_neg (not_le.mpr (by linarith)), if_neg (not_le.mpr hu), if_neg (not_le.mpr hv),
          Real.log_div (by linarith) (by norm_num)]
        have hlu : Real.log (bscProb q n z y) < Real.log (bscProb q n z y + bscProb q n (compIdx n z) y) :=
          Real.log_lt_log hu (by linarith)
        have hlv : Real.log (bscProb q n (compIdx n z) y) < Real.log (bscProb q n z y + bscProb q n (compIdx n z) y) :=
          Real.log_lt_log hv (by linarith)
        have h1 : bscProb q n z y * Real.log (bscProb q n z y) <
            bscProb q n z y * Real.log (bscProb q n z y + bscProb q n (compIdx n z) y) :=
          mul_lt_mul_of_pos_left hlu hu
        have h2 : bscProb q n (compIdx n z) y * Real.log (bscProb q n (compIdx n z) y) <
            bscProb q n (compIdx n z) y * Real.log (bscProb q n z y + bscProb q n (compIdx n z) y) :=
          mul_lt_mul_of_pos_left hlv hv
        have hnum : -((bscProb q n z y + bscProb q n (compIdx n z) y) *
            (Real.log (bscProb q n z y + bscProb q n (compIdx n z) y) - Real.log 2)) <
            (bscProb q n z y + bscProb q n (compIdx n z) y) * Real.log 2 +
            (-bscProb q n z y * Real.log (bscProb q n z y) +
              -bscProb q n (compIdx n z) y * Real.log (bscProb q n (compIdx n z) y)) := by
          nlinarith
        have hdiv := div_lt_div_of_pos_right hnum (by positivity : (0 : ℝ) < 2 * Real.log 2)
        have hlhs : -((bscProb q n z y + bscProb q n (compIdx n z) y) / 2 *
            ((Real.log (bscProb q n z y + bscProb q n (compIdx n z) y) - Real.log 2) / Real.log 2)) =
            -((bscProb q n z y + bscProb q n (compIdx n z) y) *
              (Real.log (bscProb q n z y + bscProb q n (compIdx n z) y) - Real.log 2)) / (2 * Real.log 2) := by
          field_simp [ne_of_gt hlog2]
        have hrhs : (bscProb q n z y + bscProb q n (compIdx n z) y) / 2 +
            (-(bscProb q n z y * (Real.log (bscProb q n z y) / Real.log 2)) +
              -(bscProb q n (compIdx n z) y * (Real.log (bscProb q n (compIdx n z) y) / Real.log 2))) / 2 =
            ((bscProb q n z y + bscProb q n (compIdx n z) y) * Real.log 2 +
              (-bscProb q n z y * Real.log (bscProb q n z y) +
                -bscProb q n (compIdx n z) y * Real.log (bscProb q n (compIdx n z) y))) / (2 * Real.log 2) := by
          field_simp [ne_of_gt hlog2]
        linarith
      have hne_univ : (Finset.univ : Finset (Fin (2 ^ n))).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, by positivity⟩⟩
      calc ∑ y : Fin (2 ^ n), negPLogP ((bscProb q n z y + bscProb q n (compIdx n z) y) / 2)
          < ∑ y : Fin (2 ^ n), ((bscProb q n z y + bscProb q n (compIdx n z) y) / 2 +
              (negPLogP (bscProb q n z y) + negPLogP (bscProb q n (compIdx n z) y)) / 2) :=
            Finset.sum_lt_sum_of_nonempty hne_univ fun y _ => hpt y
        _ = (∑ y : Fin (2 ^ n), bscProb q n z y + ∑ y : Fin (2 ^ n), bscProb q n (compIdx n z) y) / 2 +
            (∑ y : Fin (2 ^ n), negPLogP (bscProb q n z y) +
              ∑ y : Fin (2 ^ n), negPLogP (bscProb q n (compIdx n z) y)) / 2 := by
            simp only [Finset.sum_add_distrib, ← Finset.sum_div]
        _ = (n : ℝ) * binaryEntropy q + 1 := by
            rw [bscProb_sum_one q n z, bscProb_sum_one q n (compIdx n z),
              bscProb_entropy q hq0 (by linarith) n z,
              bscProb_entropy q hq0 (by linarith) n (compIdx n z)]
            ring
    have hne_univ : (Finset.univ : Finset (Fin (2 ^ n))).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, by positivity⟩⟩
    have hsum_lt : ∑ x : Fin (2 ^ n), P.pmf x * matEntropy (channelPowerApply Nq n (ρ x).mat) <
        (n : ℝ) * binaryEntropy q + 1 := by
      calc ∑ x : Fin (2 ^ n), P.pmf x * matEntropy (channelPowerApply Nq n (ρ x).mat)
          < ∑ x : Fin (2 ^ n), P.pmf x * ((n : ℝ) * binaryEntropy q + 1) :=
            Finset.sum_lt_sum_of_nonempty hne_univ fun x _ =>
              mul_lt_mul_of_pos_left (hSx_lt x) (by dsimp only [P]; positivity)
        _ = (n : ℝ) * binaryEntropy q + 1 := by
            rw [← Finset.sum_mul, P.sum_one, one_mul]
    rw [hSavg]
    linarith

/-- Corollary of Proposition 1: no uniform `n`-independent sum-of-determinants lower bound
`c * ∑_x P(x) ∑_j det(ρ_{x,j}) ≤ n * χ(N_q) - χ(N_q^{⊗ n}; E)` can hold with `c > 0`. -/
theorem proposition1_no_uniform_sum_constant
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    let Nq := bscChannel q (le_of_lt hq0) (by linarith)
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (_hn : 2 ≤ n) (m : ℕ) (P : ProbDist (Fin m))
        (ρ : Fin m → DensityMatrix (2 ^ n)),
        c * ∑ x : Fin m, P.pmf x * ∑ j : Fin n, (singleSiteMarginal (ρ x) j).mat.det.re ≤
          (n : ℝ) * holevoCap Nq - holevoEnsembleN Nq n P ρ := by
  intro Nq ⟨c, hc, hbound⟩
  let n : ℕ := max 2 (Nat.ceil (4 / c) + 1)
  have hn2 : 2 ≤ n := le_max_left _ _
  have hnc : (4 / c : ℝ) < (n : ℝ) := by
    have h1 : (Nat.ceil (4 / c) : ℝ) < (n : ℝ) := by
      have : Nat.ceil (4 / c) + 1 ≤ n := le_max_right _ _
      exact_mod_cast (by omega : Nat.ceil (4 / c) < n)
    linarith [Nat.le_ceil (4 / c)]
  obtain ⟨P, ρ, hdet, hdef⟩ := proposition1_no_sum_obstruction q hq0 hq1 hn2
  have hb := hbound n hn2 (2 ^ n) P ρ
  have hsum : ∑ x : Fin (2 ^ n), P.pmf x * ∑ j : Fin n, (singleSiteMarginal (ρ x) j).mat.det.re =
      (n : ℝ) / 4 := by
    simp_rw [hdet, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, P.sum_one, one_mul]
    ring
  rw [hsum] at hb
  have hge1 : 1 < c * ((n : ℝ) / 4) := by
    have h1 : 4 < c * (n : ℝ) := by
      have := mul_lt_mul_of_pos_left hnc hc
      rwa [mul_div_cancel₀ 4 (ne_of_gt hc)] at this
    linarith
  linarith

end

end InfoTheory.PaperProofs.QubitHolevoStability
