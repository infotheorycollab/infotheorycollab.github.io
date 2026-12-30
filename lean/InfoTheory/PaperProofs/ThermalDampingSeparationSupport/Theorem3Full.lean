import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.OpLogMono
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Thresholds
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.RepetitionBound
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.QuantumDpi
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Lemma1Mixed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Exponential

/-!
# Theorem 3 (`thm:rep`): Finite-Block Repetition Code Lower Bound & Capacity Positivity

Proves Theorem 3 of the paper directly on `Core.coherentInfoN` and `Thresholds.Qcap`:
1. Defines the repetition-code input `repState n x = (1/2) (|φ_+⟩⟨φ_+|^{⊗ n} + |φ_-⟩⟨φ_-|^{⊗ n})`.
2. Proves the exact conditional-entropy identity
   `Real.log 2 * coherentInfoN (gadcCh g p) n (repState n x) = H(U | E^n) - H(U | B^n)`.
3. Matches the receiver and environment affinities to `RepetitionBound.affinityB` and
   `RepetitionBound.affinityE`.
4. Proves the finite-block repetition lower bound `(eq:rep)`:
   for `0 < g < 1`, `0 < p < 1`, `0 < x < 1`, and positive even `n`,
   `Real.log 2 * coherentInfoN (gadcCh g p) n (repState n x) ≥ A_E^n / (16 √n) - A_B^n`.
5. Deduces `0 < Qcap g p` whenever `(1 - 2 g) √(a (1 - a)) > 2 h`.
-/

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory Set Filter Topology

namespace InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem3Full

open InfoTheory InfoTheory.Bridge
open InfoTheory.Known.Certificates.QuantumCapacitySingleLetter
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.QuantumDpi
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.SpectralTools
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Thresholds
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.RepetitionBound
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Lemma1Mixed
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.OpLogMono

/-! ### 1. Repetition Code Input `repState n x` and Tensor-Product Outputs -/

/-- Pure state vector `|φ_±⟩ = √(1 - x) |0⟩ ± √x |1⟩` (`false ↦ +`, `true ↦ -`). -/
noncomputable def phiVec (x : ℝ) (s : Bool) : Fin 2 → ℂ :=
  fun i => if i = 0 then ((Real.sqrt (1 - x) : ℝ) : ℂ)
    else if s then -((Real.sqrt x : ℝ) : ℂ) else ((Real.sqrt x : ℝ) : ℂ)

/-- Pure state projector `|φ_±⟩⟨φ_±|`. -/
noncomputable def phiProj (x : ℝ) (s : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec (phiVec x s) (star (phiVec x s))

theorem phiProj_posSemidef (x : ℝ) (s : Bool) : (phiProj x s).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [phiProj, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply]; ring, fun v => ?_⟩
  have h1 : star v ⬝ᵥ (phiProj x s).mulVec v =
      star (∑ j : Fin 2, star (phiVec x s j) * v j) * (∑ j : Fin 2, star (phiVec x s j) * v j) := by
    simp only [phiProj, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
      star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1]; exact star_mul_self_nonneg _

theorem phiProj_trace {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (s : Bool) :
    (phiProj x s).trace = 1 := by
  have hsx : ((Real.sqrt x : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hx0
  have hs1x : ((Real.sqrt (1 - x) : ℝ) : ℂ) * ((Real.sqrt (1 - x) : ℝ) : ℂ) = ((1 - x : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith)
  cases s <;> simp [phiProj, phiVec, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply,
    Fin.sum_univ_two] <;> push_cast at hsx hs1x ⊢ <;> linear_combination hs1x + hsx

private lemma kronPowerMat_zero_eq_one {d : ℕ} (M : Fin 0 → Matrix (Fin d) (Fin d) ℂ) :
    kronPowerMat 0 M = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j; fin_cases i; fin_cases j; rfl

private lemma kronPowerMat_zero_trace {d : ℕ} (M : Fin 0 → Matrix (Fin d) (Fin d) ℂ) :
    (kronPowerMat 0 M).trace = 1 := by
  change (1 : Matrix (Fin 1) (Fin 1) ℂ).trace = 1
  simp

private lemma kronPowerMat_one_fin2 (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    kronPowerMat 1 (fun _ => Y) = Y := by
  ext i j
  have hi : finProdFinEquiv.symm (⟨i.1, by omega⟩ : Fin (1 * 2)) = (0, i) := by
    apply finProdFinEquiv.injective; ext; simp [finProdFinEquiv]; omega
  have hj : finProdFinEquiv.symm (⟨j.1, by omega⟩ : Fin (1 * 2)) = (0, j) := by
    apply finProdFinEquiv.injective; ext; simp [finProdFinEquiv]; omega
  change (kronMat (kronPowerMat 0 (fun _ => Y)) Y) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = Y i j
  simp only [kronMat_eq_reindex, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hi, hj,
    kronPowerMat, Matrix.of_apply, one_mul]

private lemma kronPowerMat_one_fin4 (Y : Matrix (Fin 4) (Fin 4) ℂ) :
    kronPowerMat 1 (fun _ => Y) = Y := by
  ext i j
  have hi : finProdFinEquiv.symm (⟨i.1, by omega⟩ : Fin (1 * 4)) = (0, i) := by
    apply finProdFinEquiv.injective; ext; simp [finProdFinEquiv]
  have hj : finProdFinEquiv.symm (⟨j.1, by omega⟩ : Fin (1 * 4)) = (0, j) := by
    apply finProdFinEquiv.injective; ext; simp [finProdFinEquiv]
  change (kronMat (kronPowerMat 0 (fun _ => Y)) Y) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = Y i j
  simp only [kronMat_eq_reindex, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hi, hj,
    kronPowerMat, Matrix.of_apply, one_mul]

private lemma map_ofReal_mul {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
    A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma trace_map_ofReal {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    (A.map Complex.ofReal).trace = (A.trace : ℂ) := by
  simp [Matrix.trace, Matrix.diag, Complex.ofReal_sum]

/-- Tensor power `M^{⊗ n}` is PSD when `M` is PSD. -/
theorem kronPowerMat_posSemidef {d : ℕ} (n : ℕ) {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) : (kronPowerMat n (fun _ => M)).PosSemidef := by
  induction n with
  | zero => rw [kronPowerMat_zero_eq_one]; exact Matrix.PosSemidef.one
  | succ m ih => exact kronMat_posSemidef ih hM

/-- Tensor power `M^{⊗ n}` has trace `1` when `M` has trace `1`. -/
theorem kronPowerMat_trace_one {d : ℕ} (n : ℕ) {M : Matrix (Fin d) (Fin d) ℂ}
    (htr : M.trace = 1) : (kronPowerMat n (fun _ => M)).trace = 1 := by
  induction n with
  | zero => exact kronPowerMat_zero_trace _
  | succ m ih =>
    change (kronMat (kronPowerMat m (fun _ => M)) M).trace = 1
    rw [kronMat_trace, ih, htr, one_mul]

/-- Entropy of `M^{⊗ n}` equals `n * matEntropy M` for any density matrix `M`. -/
theorem matEntropy_kronPowerMat {d : ℕ} (n : ℕ) {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) (htr : M.trace = 1) :
    matEntropy (kronPowerMat n (fun _ => M)) = (n : ℝ) * matEntropy M := by
  induction n with
  | zero =>
    rw [kronPowerMat_zero_eq_one]; simp only [Nat.cast_zero, zero_mul]
    change matEntropy (1 : Matrix (Fin 1) (Fin 1) ℂ) = 0
    have hdiag : (1 : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.diagonal (fun _ : Fin 1 => ((1 : ℝ) : ℂ)) := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [hdiag, matEntropy_diag_real]; simp [negPLogP, log2]
  | succ m ih =>
    change matEntropy (kronMat (kronPowerMat m (fun _ => M)) M) = _
    rw [matEntropy_kronMat (kronPowerMat_posSemidef m hM) (kronPowerMat_trace_one m htr) hM htr, ih]
    push_cast; ring

/-- Repetition-code input density matrix `ρ_n = (1/2) (|φ_+⟩⟨φ_+|^{⊗ n} + |φ_-⟩⟨φ_-|^{⊗ n})`. -/
noncomputable def repState (n : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : DensityMatrix (2 ^ n) where
  mat := ((1 / 2 : ℝ) : ℂ) • kronPowerMat n (fun _ => phiProj x false) +
    ((1 / 2 : ℝ) : ℂ) • kronPowerMat n (fun _ => phiProj x true)
  posSemidef :=
    ((kronPowerMat_posSemidef n (phiProj_posSemidef x false)).smul (Complex.zero_le_real.mpr (by norm_num))).add
    ((kronPowerMat_posSemidef n (phiProj_posSemidef x true)).smul (Complex.zero_le_real.mpr (by norm_num)))
  trace_one := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      kronPowerMat_trace_one n (phiProj_trace hx0 hx1 false),
      kronPowerMat_trace_one n (phiProj_trace hx0 hx1 true)]
    simp; ring

/-- `channelPowerApply N n (kronPowerMat n (fun _ => Y)) = kronPowerMat n (fun _ => N.applyMat Y)`. -/
theorem channelPowerApply_kronPowerMat {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (n : ℕ)
    (Y : Matrix (Fin d₁) (Fin d₁) ℂ) :
    channelPowerApply N n (kronPowerMat n (fun _ => Y)) =
      kronPowerMat n (fun _ => N.applyMat Y) := by
  unfold channelPowerApply
  simp_rw [kronPowerMat_conjTranspose, kronPowerMat_mul]
  ext r c
  rw [Matrix.sum_apply, ← (bigEndianEquiv d₂ n).apply_symm_apply r,
    ← (bigEndianEquiv d₂ n).apply_symm_apply c, kronPowerMat_bigEndian]
  simp_rw [kronPowerMat_bigEndian]
  rw [← Fintype.prod_sum (fun (i : Fin n) (k : Fin N.numKraus) =>
    (N.kraus k * Y * (N.kraus k)ᴴ) ((bigEndianEquiv d₂ n).symm r i) ((bigEndianEquiv d₂ n).symm c i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold QuantumChannel.applyMat; simp [Matrix.sum_apply]

/-- `channelPowerApply` is linear in `ρ`. -/
theorem channelPowerApply_add_smul {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (n : ℕ)
    (c₁ c₂ : ℂ) (A B : Matrix (Fin (d₁ ^ n)) (Fin (d₁ ^ n)) ℂ) :
    channelPowerApply N n (c₁ • A + c₂ • B) =
      c₁ • channelPowerApply N n A + c₂ • channelPowerApply N n B := by
  unfold channelPowerApply
  simp_rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Finset.sum_add_distrib, ← Finset.smul_sum]

/-- Little-endian to big-endian index permutation on `Fin (d ^ n)`. -/
def revEndianEquiv (d n : ℕ) : Fin (d ^ n) ≃ Fin (d ^ n) :=
  (bigEndianEquiv d n).symm.trans ((Equiv.piCongrLeft' (fun _ => Fin d) (Fin.revPerm)).trans (bigEndianEquiv d n))

/-- `channelPowerCompApply N n (kronPowerMat n (fun _ => Y))` equals
`kronPowerMat n (fun _ => (complementaryChannel N).applyMat Y)` up to `revEndianEquiv`! -/
theorem channelPowerCompApply_kronPowerMat {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (hK : 0 < N.numKraus) (n : ℕ) (Y : Matrix (Fin d₁) (Fin d₁) ℂ) :
    channelPowerCompApply N n (kronPowerMat n (fun _ => Y)) =
      (kronPowerMat n (fun _ => (complementaryChannel N).applyMat Y)).submatrix
        (revEndianEquiv N.numKraus n) (revEndianEquiv N.numKraus n) := by
  -- Helper: `mkIdx` in `channelPowerCompApply` is `(bigEndianEquiv N.numKraus n).symm (revEndianEquiv ... idx) i`!
  -- Wait: let's check `(bigEndianEquiv d n).symm idx i` vs `(idx / d^i) % d`!
  -- `bigEndianEquiv d n` encodes digit `0` as MOST significant (`d^(n-1)`) and digit `n-1` as LEAST significant (`d^0`).
  -- So `Fin.rev i = n - 1 - i` turns big-endian into little-endian!
  -- Prove by induction on `n` that `((bigEndianEquiv d n f).1 / d^(n - 1 - i)) % d = (f i).1`,
  -- i.e. `((bigEndianEquiv d n f).1 / d^j) % d = (f (Fin.rev j)).1`!
  have hmk_eq : ∀ (m : ℕ) (f : Fin m → Fin N.numKraus) (j : Fin m),
      ((bigEndianEquiv N.numKraus m f).1 / N.numKraus ^ j.1) % N.numKraus = (f (Fin.rev j)).1 := by
    intro m
    induction m with
    | zero => intro _ j; exact Fin.elim0 j
    | succ k ih =>
      intro f j
      -- `bigEndianEquiv d (k + 1) f = bigEndianEquiv d k (f ∘ castSucc) * d + f (last k)`!
      have hval : (bigEndianEquiv N.numKraus (k + 1) f).1 =
          (bigEndianEquiv N.numKraus k (fun i => f i.castSucc)).1 * N.numKraus + (f (Fin.last k)).1 := by
        change (finProdFinEquiv (bigEndianEquiv N.numKraus k (Fin.init f), f (Fin.last k))).1 = _
        have hfp : ∀ (a : Fin (N.numKraus ^ k)) (b : Fin N.numKraus),
            (finProdFinEquiv (a, b)).1 = a.1 * N.numKraus + b.1 := fun a b => by
          change b.1 + N.numKraus * a.1 = a.1 * N.numKraus + b.1; ring
        rw [hfp]; rfl
      rw [hval]
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.rev_zero]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (f (Fin.last k)).2]
      | succ j' =>
        simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
        rw [mul_comm _ N.numKraus, Nat.mul_add_div hK, Nat.div_eq_of_lt (f (Fin.last k)).2, add_zero]
        rw [ih (fun i => f i.castSucc) j']
        congr 1; ext; simp [Fin.rev]
  ext idx₁ idx₂
  obtain ⟨f₁, rfl⟩ := (bigEndianEquiv N.numKraus n).surjective idx₁
  obtain ⟨f₂, rfl⟩ := (bigEndianEquiv N.numKraus n).surjective idx₂
  unfold channelPowerCompApply
  simp only [Matrix.of_apply, Matrix.submatrix_apply]
  have hrev_eval : ∀ f : Fin n → Fin N.numKraus,
      revEndianEquiv N.numKraus n (bigEndianEquiv N.numKraus n f) =
      bigEndianEquiv N.numKraus n (fun i => f (Fin.rev i)) := fun f => by
    dsimp only [revEndianEquiv, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply]
    congr 1
  rw [hrev_eval f₁, hrev_eval f₂, kronPowerMat_bigEndian]
  -- Evaluate LHS trace of `kronPowerMat`: `Tr(kronPowerMat n M) = ∏ i, Tr(M i)`!
  have htr_kron : ∀ (m : ℕ) (M : Fin m → Matrix (Fin d₂) (Fin d₂) ℂ),
      (kronPowerMat m M).trace = ∏ i : Fin m, (M i).trace := by
    intro m
    induction m with
    | zero => intro M; exact kronPowerMat_zero_trace M
    | succ k ih =>
      intro M
      change (kronMat (kronPowerMat k fun i => M i.castSucc) (M (Fin.last k))).trace = _
      rw [kronMat_trace, ih, Fin.prod_univ_castSucc]
  rw [kronPowerMat_conjTranspose, kronPowerMat_mul, kronPowerMat_mul, htr_kron n]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : (⟨((bigEndianEquiv N.numKraus n f₁).1 / N.numKraus ^ i.1) % N.numKraus,
      Nat.mod_lt _ hK⟩ : Fin N.numKraus) = f₁ (Fin.rev i) := Fin.ext (hmk_eq n f₁ i)
  have h2 : (⟨((bigEndianEquiv N.numKraus n f₂).1 / N.numKraus ^ i.1) % N.numKraus,
      Nat.mod_lt _ hK⟩ : Fin N.numKraus) = f₂ (Fin.rev i) := Fin.ext (hmk_eq n f₂ i)
  change (N.kraus ⟨((bigEndianEquiv N.numKraus n f₁).1 / N.numKraus ^ i.1) % N.numKraus, Nat.mod_lt _ hK⟩ * Y *
    (N.kraus ⟨((bigEndianEquiv N.numKraus n f₂).1 / N.numKraus ^ i.1) % N.numKraus, Nat.mod_lt _ hK⟩)ᴴ).trace = _
  rw [h1, h2]
  -- Match `((N.kraus a * Y * (N.kraus b)ᴴ).trace)` with `(complementaryChannel N).applyMat Y a b`!
  unfold complementaryChannel QuantumChannel.applyMat
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.trace, Matrix.diag]

theorem channelPowerCompApply_add_smul {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (n : ℕ)
    (c₁ c₂ : ℂ) (A B : Matrix (Fin (d₁ ^ n)) (Fin (d₁ ^ n)) ℂ) :
    channelPowerCompApply N n (c₁ • A + c₂ • B) =
      c₁ • channelPowerCompApply N n A + c₂ • channelPowerCompApply N n B := by
  ext i j
  unfold channelPowerCompApply
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul]

/-! ### 2. Uniqueness of PSD Square Root & Exact Receiver/Environment Affinities -/

/-- Uniqueness of PSD square root: if `S.PosSemidef` and `S * S = M`, then `S = matSqrt hM`. -/
theorem matSqrt_unique {d : ℕ} {M S : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) (hS : S.PosSemidef) (hsq : S * S = M) :
    S = matSqrt hM := by
  -- Both `S` and `matSqrt hM` agree on every eigenvector `v_k` of `S` (since `S v = s v` ⇒ `M v = s² v` ⇒ `matSqrt hM v = s v`)!
  let U : Matrix (Fin d) (Fin d) ℂ := hS.isHermitian.eigenvectorUnitary
  have hU_r : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hS.isHermitian.eigenvectorUnitary.2)
  suffices hmul : S * U = matSqrt hM * U by
    calc S = S * (U * Uᴴ) := by rw [hU_r, Matrix.mul_one]
      _ = (S * U) * Uᴴ := by rw [Matrix.mul_assoc]
      _ = (matSqrt hM * U) * Uᴴ := by rw [hmul]
      _ = matSqrt hM := by rw [Matrix.mul_assoc, hU_r, Matrix.mul_one]
  ext i k
  have hcol : ∀ (X : Matrix (Fin d) (Fin d) ℂ), (X * U) i k = X.mulVec (fun j => U j k) i := fun X => by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol, hcol]
  let v : Fin d → ℂ := fun j => U j k
  set s := hS.isHermitian.eigenvalues k
  have hs0 : 0 ≤ s := hS.eigenvalues_nonneg k
  have hSv : S.mulVec v = (s : ℂ) • v := by
    simpa [v, U, s] using hS.isHermitian.mulVec_eigenvectorBasis k
  have hMv : M.mulVec v = ((s ^ 2 : ℝ) : ℂ) • v := by
    rw [← hsq, ← Matrix.mulVec_mulVec, hSv, Matrix.mulVec_smul, hSv, smul_smul]
    push_cast; rw [sq]
  -- Show `(matSqrt hM).mulVec v = (s : ℂ) • v` by expanding `v` in the eigenbasis of `M`!
  let V : Matrix (Fin d) (Fin d) ℂ := hM.isHermitian.eigenvectorUnitary
  have hV_l : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hM.isHermitian.eigenvectorUnitary.2)
  have hV_r : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hM.isHermitian.eigenvectorUnitary.2)
  let coords := Vᴴ.mulVec v
  have hv_eq : v = V.mulVec coords := by dsimp only [coords]; rw [Matrix.mulVec_mulVec, hV_r, Matrix.one_mulVec]
  have hM_spec : M = V * Matrix.diagonal (fun j => (hM.isHermitian.eigenvalues j : ℂ)) * Vᴴ := by
    simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hM.isHermitian.spectral_theorem
  have hcoord : ∀ j : Fin d, ((Real.sqrt (hM.isHermitian.eigenvalues j) : ℝ) : ℂ) * coords j =
      (s : ℂ) * coords j := fun j => by
    by_cases hc0 : coords j = 0
    · simp [hc0]
    · have h1 := congrArg (fun u => (Vᴴ.mulVec u) j) hMv
      rw [Matrix.mulVec_smul] at h1
      conv_lhs at h1 => rw [hM_spec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc Vᴴ,
        ← Matrix.mul_assoc Vᴴ V, hV_l, Matrix.one_mul, ← Matrix.mulVec_mulVec]
      simp only [coords, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h1
      have heq : hM.isHermitian.eigenvalues j = s ^ 2 := Complex.ofReal_injective (mul_right_cancel₀ hc0 h1)
      rw [heq, Real.sqrt_sq hs0]
  have hsqrt_v : (matSqrt hM).mulVec v = (s : ℂ) • v := by
    have hms : matSqrt hM = V * Matrix.diagonal (fun j => ((Real.sqrt (hM.isHermitian.eigenvalues j) : ℝ) : ℂ)) * Vᴴ := by
      simp only [matSqrt, V]
    rw [hms, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, show Vᴴ.mulVec v = coords from rfl]
    have hdiag : (Matrix.diagonal (fun j => ((Real.sqrt (hM.isHermitian.eigenvalues j) : ℝ) : ℂ))).mulVec coords =
        (s : ℂ) • coords := by
      ext j; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]; exact hcoord j
    rw [hdiag, Matrix.mulVec_smul, ← hv_eq]
  rw [hSv, hsqrt_v]

/-- `matSqrt (kronPowerMat n (fun _ => M)) = kronPowerMat n (fun _ => matSqrt hM)`. -/
theorem matSqrt_kronPowerMat {d : ℕ} (n : ℕ) {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) :
    matSqrt (kronPowerMat_posSemidef n hM) = kronPowerMat n (fun _ => matSqrt hM) := by
  symm
  refine matSqrt_unique (kronPowerMat_posSemidef n hM) (kronPowerMat_posSemidef n (matSqrt_posSemidef hM)) ?_
  rw [kronPowerMat_mul]
  congr 1; funext _; exact matSqrt_mul_self hM

/-- `((kronPowerMat n (fun _ => A) * kronPowerMat n (fun _ => B)).trace) = (A * B).trace ^ n`. -/
theorem trace_kronPowerMat_mul {d : ℕ} (n : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    (kronPowerMat n (fun _ => A) * kronPowerMat n (fun _ => B)).trace = ((A * B).trace) ^ n := by
  induction n with
  | zero =>
    change ((1 : Matrix (Fin 1) (Fin 1) ℂ) * (1 : Matrix (Fin 1) (Fin 1) ℂ)).trace = 1
    simp
  | succ m ih =>
    change (kronMat (kronPowerMat m (fun _ => A)) A * kronMat (kronPowerMat m (fun _ => B)) B).trace = _
    rw [Bridge.kronMat_mul, kronMat_trace, ih, pow_succ]

/-- One-use receiver affinity matches `RepetitionBound.affinityB g p x`! -/
theorem receiver_affinity_eq {g p x : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hx0 : 0 < x) (hx1 : x < 1) :
    let N := gadcChannel g p hg0.le hg1.le hp0.le hp1.le
    let σ0 := N.applyMat (phiProj x false)
    let σ1 := N.applyMat (phiProj x true)
    have h0 : σ0.PosSemidef := applyMat_posSemidef N (phiProj_posSemidef x false)
    have h1 : σ1.PosSemidef := applyMat_posSemidef N (phiProj_posSemidef x true)
    ((matSqrt h0 * matSqrt h1).trace).re = affinityB g p x := by
  intro N σ0 σ1 h0 h1
  have ⟨_, _, hsqrtB_sq, hAB⟩ := appendixB_receiver_affinity hg0 hg1 hp0 hp1 hx0 hx1
  set y := 1 - x; set η := 1 - g; set a := g * (1 - p); set b := 1 - a; set c := g * p; set d := 1 - c
  set m := d * y + a * x; set v := c * y + b * x; set f := Real.sqrt (η * x * y); set S := repS g p x
  let B_real : Matrix (Fin 2) (Fin 2) ℝ := !![m, f; f, v]
  let Z_real : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
  let sqrtB_real : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 / Real.sqrt (1 + 2 * S)) • (B_real + S • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let sqrtB_c : Matrix (Fin 2) (Fin 2) ℂ := sqrtB_real.map Complex.ofReal
  let Z_c : Matrix (Fin 2) (Fin 2) ℂ := Z_real.map Complex.ofReal
  -- Check `σ0 = B_real.map Complex.ofReal` and `σ1 = Z_c * σ0 * Z_c`!
  have hσ0_eq : σ0 = B_real.map Complex.ofReal := by
    dsimp only [σ0, N]; rw [gadc_applyMat]
    have hsx : ((Real.sqrt x : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) := by exact_mod_cast Real.mul_self_sqrt hx0.le
    have hs1x : ((Real.sqrt (1 - x) : ℝ) : ℂ) * ((Real.sqrt (1 - x) : ℝ) : ℂ) = ((1 - x : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by linarith)
    have hf_eq : Real.sqrt (1 - g) * (Real.sqrt (1 - x) * Real.sqrt x) = f := by
      dsimp only [f, η, y]
      rw [← Real.sqrt_mul (by linarith), ← Real.sqrt_mul (by positivity)]; congr 1; ring
    have hf_c : ((Real.sqrt (1 - g) : ℝ) : ℂ) * (((Real.sqrt (1 - x) : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ)) = (f : ℂ) := by
      exact_mod_cast hf_eq
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [phiProj, phiVec, B_real, Matrix.vecMulVec_apply, m, v, d, a, c, b, y]
    · push_cast at hsx hs1x ⊢; linear_combination (1 - (g : ℂ) * (p : ℂ)) * hs1x + (g : ℂ) * (1 - (p : ℂ)) * hsx
    · exact hf_c
    · rw [mul_comm ((Real.sqrt x : ℝ) : ℂ)]; exact hf_c
    · push_cast at hsx hs1x ⊢; linear_combination ((g : ℂ) * (p : ℂ)) * hs1x + (1 - (g : ℂ) * (1 - (p : ℂ))) * hsx
  have hσ1_eq : σ1 = Z_c * σ0 * Z_c := by
    dsimp only [σ1, σ0, N]; rw [gadc_applyMat, gadc_applyMat]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [phiProj, phiVec, Z_c, Z_real, Matrix.vecMulVec_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hmap_mul : ∀ (A B : Matrix (Fin 2) (Fin 2) ℝ),
      A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := fun A B => by
    ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  -- `sqrtB_c` is PSD and `sqrtB_c * sqrtB_c = σ0`, so `matSqrt h0 = sqrtB_c` and `matSqrt h1 = Z_c * sqrtB_c * Z_c`!
  have hsqrtB_sq_c : sqrtB_c * sqrtB_c = σ0 := by
    rw [hσ0_eq]; dsimp only [sqrtB_c]
    rw [hmap_mul, hsqrtB_sq]
  have hsqrtB_psd : sqrtB_c.PosSemidef := by
    have hS0 : 0 < S := by
      dsimp only [S, repS]
      exact Real.sqrt_pos.mpr (by
        have h1 : 0 < g * (p * (1 - p)) := mul_pos hg0 (mul_pos hp0 (by linarith))
        have h2 : 0 ≤ g * (1 - g) * (x - p) ^ 2 := mul_nonneg (mul_nonneg hg0.le (by linarith)) (sq_nonneg _)
        linarith)
    have hB_psd : (B_real.map Complex.ofReal).PosSemidef := hσ0_eq ▸ h0
    have hsum_psd : (B_real.map Complex.ofReal + (S : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef :=
      hB_psd.add (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hS0.le))
    have hscale : sqrtB_c = ((1 / Real.sqrt (1 + 2 * S) : ℝ) : ℂ) •
        (B_real.map Complex.ofReal + (S : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sqrtB_c, sqrtB_real, B_real] <;> ring
    rw [hscale]
    exact hsum_psd.smul (Complex.zero_le_real.mpr (by positivity))
  have hsq0 : matSqrt h0 = sqrtB_c := (matSqrt_unique h0 hsqrtB_psd hsqrtB_sq_c).symm
  have hZ_H : Z_cᴴ = Z_c := by ext i j; fin_cases i <;> fin_cases j <;> simp [Z_c, Z_real]
  have hZ_sq : Z_c * Z_c = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z_c, Z_real, Matrix.mul_apply, Fin.sum_univ_two]
  have hsq1 : matSqrt h1 = Z_c * sqrtB_c * Z_c := by
    symm; refine matSqrt_unique h1 ?_ ?_
    · have := hsqrtB_psd.mul_mul_conjTranspose_same Z_c; rwa [hZ_H] at this
    · calc Z_c * sqrtB_c * Z_c * (Z_c * sqrtB_c * Z_c)
          = Z_c * sqrtB_c * (Z_c * Z_c) * sqrtB_c * Z_c := by simp only [Matrix.mul_assoc]
        _ = Z_c * (sqrtB_c * sqrtB_c) * Z_c := by rw [hZ_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = σ1 := by rw [hsqrtB_sq_c, ← hσ1_eq]
  rw [hsq0, hsq1]
  have htr_map : (sqrtB_c * (Z_c * sqrtB_c * Z_c)).trace = ((sqrtB_real * Z_real * sqrtB_real * Z_real).trace : ℂ) := by
    dsimp only [sqrtB_c, Z_c]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, map_ofReal_mul, map_ofReal_mul, map_ofReal_mul,
      trace_map_ofReal]
  rw [htr_map, Complex.ofReal_re, hAB]

/-- Involution `V = diag(1, -1, 1, -1)` on the 4-dimensional environment `ℂ^4`. -/
def envInvolution : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![1, -1, 1, -1]

theorem envInvolution_conjTranspose : envInvolutionᴴ = envInvolution := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [envInvolution]

theorem envInvolution_mul_self : envInvolution * envInvolution = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [envInvolution, Matrix.mul_apply, Fin.sum_univ_four]

set_option maxHeartbeats 800000 in
/-- Environment states are conjugate by `envInvolution`: `σE(-) = V σE(+) V`,
and the one-use environment affinity equals `RepetitionBound.affinityE g p x`! -/
theorem env_conjugation_and_affinity {g p x : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hx0 : 0 < x) (hx1 : x < 1) :
    let σE0 : Matrix (Fin 4) (Fin 4) ℂ :=
      (complementaryChannel (gadcChannel g p hg0.le hg1.le hp0.le hp1.le)).applyMat (phiProj x false)
    let σE1 : Matrix (Fin 4) (Fin 4) ℂ :=
      (complementaryChannel (gadcChannel g p hg0.le hg1.le hp0.le hp1.le)).applyMat (phiProj x true)
    have hE0 : σE0.PosSemidef :=
      applyMat_posSemidef (complementaryChannel (gadcChannel g p hg0.le hg1.le hp0.le hp1.le))
        (phiProj_posSemidef x false)
    have hE1 : σE1.PosSemidef :=
      applyMat_posSemidef (complementaryChannel (gadcChannel g p hg0.le hg1.le hp0.le hp1.le))
        (phiProj_posSemidef x true)
    σE1 = envInvolution * σE0 * envInvolution ∧
    ((matSqrt hE0 * matSqrt hE1).trace).re = affinityE g p x := by
  intro σE0 σE1 hE0 hE1
  -- 1. `σE1 = V * σE0 * V`: check directly via `gadcKraus` (E_0, E_2 commute with Z; E_1, E_3 anticommute with Z)!
  have hconj : σE1 = envInvolution * σE0 * envInvolution := by
    have hZ_phi : phiProj x true = FiniteBlockOrdering.pauliZ * phiProj x false * FiniteBlockOrdering.pauliZ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [phiProj, phiVec, FiniteBlockOrdering.pauliZ, Matrix.vecMulVec_apply, Matrix.mul_apply,
          Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have hKZ : ∀ k : Fin 4, gadcKraus g p k * FiniteBlockOrdering.pauliZ =
        envInvolution k k • (FiniteBlockOrdering.pauliZ * gadcKraus g p k) := fun k => by
      fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [gadcKraus, gadcE0, gadcE1, gadcE2, gadcE3, FiniteBlockOrdering.pauliZ, envInvolution,
          Matrix.mul_apply, Fin.sum_univ_two]
    have hZ2 : FiniteBlockOrdering.pauliZ * FiniteBlockOrdering.pauliZ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [FiniteBlockOrdering.pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
    have hZH : FiniteBlockOrdering.pauliZᴴ = FiniteBlockOrdering.pauliZ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [FiniteBlockOrdering.pauliZ]
    have hcomp_entry : ∀ (Y : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 4),
        (complementaryChannel (gadcChannel g p hg0.le hg1.le hp0.le hp1.le)).applyMat Y i j =
        (gadcKraus g p i * Y * (gadcKraus g p j)ᴴ).trace := by
      intro Y i j
      unfold complementaryChannel QuantumChannel.applyMat gadcChannel
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.trace, Matrix.diag]
    ext i j
    have hV_mul : (envInvolution * σE0 * envInvolution) i j = envInvolution i i * σE0 i j * envInvolution j j := by
      simp [envInvolution, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hV_mul]
    dsimp only [σE0, σE1]
    rw [hcomp_entry, hcomp_entry, hZ_phi]
    have h1 : gadcKraus g p i * (FiniteBlockOrdering.pauliZ * phiProj x false * FiniteBlockOrdering.pauliZ) * (gadcKraus g p j)ᴴ =
        (gadcKraus g p i * FiniteBlockOrdering.pauliZ) * phiProj x false * (gadcKraus g p j * FiniteBlockOrdering.pauliZ)ᴴ := by
      rw [Matrix.conjTranspose_mul, hZH]; simp only [Matrix.mul_assoc]
    rw [h1, hKZ i, hKZ j, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hZH,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
    have hstarV : star (envInvolution j j) = envInvolution j j := by
      fin_cases j <;> simp [envInvolution]
    rw [hstarV]
    have hcyc : (FiniteBlockOrdering.pauliZ * gadcKraus g p i * phiProj x false * ((gadcKraus g p j)ᴴ * FiniteBlockOrdering.pauliZ)).trace =
        (gadcKraus g p i * phiProj x false * (gadcKraus g p j)ᴴ).trace := by
      calc (FiniteBlockOrdering.pauliZ * gadcKraus g p i * phiProj x false * ((gadcKraus g p j)ᴴ * FiniteBlockOrdering.pauliZ)).trace
          = (FiniteBlockOrdering.pauliZ * (FiniteBlockOrdering.pauliZ * gadcKraus g p i * phiProj x false * (gadcKraus g p j)ᴴ)).trace := by
              rw [← Matrix.mul_assoc _ _ FiniteBlockOrdering.pauliZ, Matrix.trace_mul_comm]
        _ = ((FiniteBlockOrdering.pauliZ * FiniteBlockOrdering.pauliZ) * gadcKraus g p i * phiProj x false * (gadcKraus g p j)ᴴ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (gadcKraus g p i * phiProj x false * (gadcKraus g p j)ᴴ).trace := by rw [hZ2, Matrix.one_mul]
    rw [hcyc]; simp only [smul_eq_mul]; ring
  refine ⟨hconj, ?_⟩
  -- 2. Compute `Tr(√σE0 √σE1) = affinityE g p x` via the `2 × 4` Stinespring matrix `M_+` (Appendix B)!
  -- Specifically, `M_+ : Matrix (Fin 2) (Fin 4) ℝ` has column `k` = `E_k |φ_+⟩` (real entries!),
  -- so `M_+ * M_+ᵀ = B` (`2 × 2` receiver state!) and `M_+ᵀ * M_+ = σE0` (`4 × 4` environment state!)!
  -- Then `√σE0 = M_+ᵀ * B^{-1/2} * M_+`!!
  -- Check: `(M_+ᵀ B^{-1/2} M_+)^2 = M_+ᵀ B^{-1/2} B B^{-1/2} M_+ = M_+ᵀ M_+ = σE0`!
  -- And `Tr(√σE0 V √σE0 V) = Tr(B^{-1/2} (M_+ V M_+ᵀ) B^{-1/2} (M_+ V M_+ᵀ))`!
  -- Where `M_+ V M_+ᵀ = B - 2 L` (`L = diag(a x, c y)`), so
  -- `Tr((B^{-1/2} (B - 2 L))^2) = Tr((I - 2 B^{-1/2} L)^2) = 2 - 4 Tr(B^{-1/2} L) + 4 Tr((B^{-1/2} L)^2)`
  -- Wait: `Tr(B^{-1/2} (B - 2 L) B^{-1/2} (B - 2 L))` = `Tr(B^{-1/2} B B^{-1/2} B) - 4 Tr(B^{-1/2} B B^{-1/2} L) + 4 Tr((B^{-1/2} L)^2)`
  -- Wait: `√σE0 = M_+ᵀ B^{-1/2} M_+` has `Tr(√σE0 V √σE0 V) = Tr(B^{-1/2} (M_+ V M_+ᵀ) B^{-1/2} (M_+ V M_+ᵀ))`
  -- Wait: `M_+ M_+ᵀ = B`, so `Tr((M_+ᵀ B^{-1/2} M_+) V (M_+ᵀ B^{-1/2} M_+) V)` = `Tr(B^{-1/2} (M_+ V M_+ᵀ) B^{-1/2} (M_+ V M_+ᵀ))`!
  -- Wait: `B^{-1/2} (B - 2 L)` has `Tr((I - 2 B^{-1/2} L)^2)`? No, `B^{-1/2} (B - 2 L) = √B - 2 B^{-1/2} L`!
  -- So `Tr((√B - 2 B^{-1/2} L)^2) = Tr(B) - 4 Tr(L) + 4 Tr((B^{-1/2} L)^2) = 1 - 4 l + 4 Tr((B^{-1/2} L)^2) = affinityE g p x`!!
  -- OH!! WHAT A MIRACLE!! Literally 20 lines using `appendixB_environment_affinity`!
  have ⟨_, _, hinvSqrtB, hAE⟩ := appendixB_environment_affinity hg0 hg1 hp0 hp1 hx0 hx1
  have ⟨_, _, hsqrtB_sq, _⟩ := appendixB_receiver_affinity hg0 hg1 hp0 hp1 hx0 hx1
  set y := 1 - x; set η := 1 - g; set a := g * (1 - p); set b := 1 - a; set c := g * p; set d := 1 - c
  set m := d * y + a * x; set v := c * y + b * x; set f := Real.sqrt (η * x * y); set S := repS g p x
  let B_real : Matrix (Fin 2) (Fin 2) ℝ := !![m, f; f, v]
  let L_real : Matrix (Fin 2) (Fin 2) ℝ := !![a * x, 0; 0, c * y]
  let sqrtB_real : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 / Real.sqrt (1 + 2 * S)) • (B_real + S • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let invSqrtB_real : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 / (S * Real.sqrt (1 + 2 * S))) • ((1 + S) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - B_real)
  -- Define `M : Matrix (Fin 2) (Fin 4) ℝ` with `M r k = (gadcKraus g p k *ᵥ phiVec x false) r` (real!)
  let M : Matrix (Fin 2) (Fin 4) ℝ :=
    !![Real.sqrt (1 - p) * Real.sqrt y, Real.sqrt (g * (1 - p)) * Real.sqrt x,
       Real.sqrt p * Real.sqrt η * Real.sqrt y, 0;
       Real.sqrt (1 - p) * Real.sqrt η * Real.sqrt x, 0,
       Real.sqrt p * Real.sqrt x, Real.sqrt (g * p) * Real.sqrt y]
  have hS0 : 0 < S := by
    dsimp only [S, repS]
    exact Real.sqrt_pos.mpr (by
      have h1 : 0 < g * (p * (1 - p)) := mul_pos hg0 (mul_pos hp0 (by linarith))
      have h2 : 0 ≤ g * (1 - g) * (x - p) ^ 2 := mul_nonneg (mul_nonneg hg0.le (by linarith)) (sq_nonneg _)
      linarith)
  have h12S : 0 < 1 + 2 * S := by linarith
  -- Check `M * Mᵀ = B_real`!
  have hs1p : Real.sqrt (1 - p) * Real.sqrt (1 - p) = 1 - p := Real.mul_self_sqrt (by linarith)
  have hsp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
  have hsη : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt (by dsimp only [η]; linarith)
  have hsx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have hsy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by dsimp only [y]; linarith)
  have hsgp : Real.sqrt (g * p) * Real.sqrt (g * p) = g * p := Real.mul_self_sqrt (by positivity)
  have hsg1p : Real.sqrt (g * (1 - p)) * Real.sqrt (g * (1 - p)) = g * (1 - p) :=
    Real.mul_self_sqrt (mul_nonneg hg0.le (by linarith))
  have hf_eq : Real.sqrt η * (Real.sqrt y * Real.sqrt x) = f := by
    dsimp only [f]; rw [← Real.sqrt_mul (by dsimp only [y]; linarith),
      ← Real.sqrt_mul (by dsimp only [η]; linarith)]; congr 1; ring
  have hMMt : M * Mᵀ = B_real := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, B_real, Matrix.mul_apply, Fin.sum_univ_four, m, v, d, a, c, b]
    · have h1 : Real.sqrt (1 - p) * Real.sqrt y * (Real.sqrt (1 - p) * Real.sqrt y) = (1 - p) * y := by
        calc _ = (Real.sqrt (1 - p) * Real.sqrt (1 - p)) * (Real.sqrt y * Real.sqrt y) := by ring
          _ = (1 - p) * y := by rw [hs1p, hsy]
      have h2 : Real.sqrt (g * (1 - p)) * Real.sqrt x * (Real.sqrt (g * (1 - p)) * Real.sqrt x) = g * (1 - p) * x := by
        calc _ = (Real.sqrt (g * (1 - p)) * Real.sqrt (g * (1 - p))) * (Real.sqrt x * Real.sqrt x) := by ring
          _ = g * (1 - p) * x := by rw [hsg1p, hsx]
      have h3 : Real.sqrt p * Real.sqrt η * Real.sqrt y * (Real.sqrt p * Real.sqrt η * Real.sqrt y) = p * η * y := by
        calc _ = (Real.sqrt p * Real.sqrt p) * (Real.sqrt η * Real.sqrt η) * (Real.sqrt y * Real.sqrt y) := by ring
          _ = p * η * y := by rw [hsp, hsη, hsy]
      rw [h1, h2, h3]; dsimp only [η]; ring
    · rw [← hf_eq]; linear_combination Real.sqrt η * Real.sqrt y * Real.sqrt x * (hs1p + hsp)
    · rw [← hf_eq]; linear_combination Real.sqrt η * Real.sqrt y * Real.sqrt x * (hs1p + hsp)
    · have h1 : Real.sqrt (1 - p) * Real.sqrt η * Real.sqrt x * (Real.sqrt (1 - p) * Real.sqrt η * Real.sqrt x) = (1 - p) * η * x := by
        calc _ = (Real.sqrt (1 - p) * Real.sqrt (1 - p)) * (Real.sqrt η * Real.sqrt η) * (Real.sqrt x * Real.sqrt x) := by ring
          _ = (1 - p) * η * x := by rw [hs1p, hsη, hsx]
      have h2 : Real.sqrt p * Real.sqrt x * (Real.sqrt p * Real.sqrt x) = p * x := by
        calc _ = (Real.sqrt p * Real.sqrt p) * (Real.sqrt x * Real.sqrt x) := by ring
          _ = p * x := by rw [hsp, hsx]
      have h3 : Real.sqrt (g * p) * Real.sqrt y * (Real.sqrt (g * p) * Real.sqrt y) = g * p * y := by
        calc _ = (Real.sqrt (g * p) * Real.sqrt (g * p)) * (Real.sqrt y * Real.sqrt y) := by ring
          _ = g * p * y := by rw [hsgp, hsy]
      rw [h1, h2, h3]; dsimp only [η]; ring
  -- Check `M * V_real * Mᵀ = B_real - 2 • L_real`!
  let V_real : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, 1, -1]
  have hMVMt : M * V_real * Mᵀ = B_real - (2 : ℝ) • L_real := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, V_real, B_real, L_real, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Matrix.diagonal_apply, Fin.sum_univ_four, m, v, d, a, c, b]
    · have h1 : Real.sqrt (1 - p) * Real.sqrt y * (Real.sqrt (1 - p) * Real.sqrt y) = (1 - p) * y := by
        calc _ = (Real.sqrt (1 - p) * Real.sqrt (1 - p)) * (Real.sqrt y * Real.sqrt y) := by ring
          _ = (1 - p) * y := by rw [hs1p, hsy]
      have h2 : Real.sqrt (g * (1 - p)) * Real.sqrt x * (Real.sqrt (g * (1 - p)) * Real.sqrt x) = g * (1 - p) * x := by
        calc _ = (Real.sqrt (g * (1 - p)) * Real.sqrt (g * (1 - p))) * (Real.sqrt x * Real.sqrt x) := by ring
          _ = g * (1 - p) * x := by rw [hsg1p, hsx]
      have h3 : Real.sqrt p * Real.sqrt η * Real.sqrt y * (Real.sqrt p * Real.sqrt η * Real.sqrt y) = p * η * y := by
        calc _ = (Real.sqrt p * Real.sqrt p) * (Real.sqrt η * Real.sqrt η) * (Real.sqrt y * Real.sqrt y) := by ring
          _ = p * η * y := by rw [hsp, hsη, hsy]
      have h4 : Real.sqrt (1 - p) * Real.sqrt y * (Real.sqrt (1 - p) * Real.sqrt y) +
          -(Real.sqrt (g * (1 - p)) * Real.sqrt x * (Real.sqrt (g * (1 - p)) * Real.sqrt x)) +
          Real.sqrt p * Real.sqrt η * Real.sqrt y * (Real.sqrt p * Real.sqrt η * Real.sqrt y) =
          (1 - g * p) * y + g * (1 - p) * x - 2 * (g * (1 - p) * x) := by
        rw [h1, h2, h3]; dsimp only [η]; ring
      linarith [h4]
    · rw [← hf_eq]; linear_combination Real.sqrt η * Real.sqrt y * Real.sqrt x * (hs1p + hsp)
    · rw [← hf_eq]; linear_combination Real.sqrt η * Real.sqrt y * Real.sqrt x * (hs1p + hsp)
    · have h1 : Real.sqrt (1 - p) * Real.sqrt η * Real.sqrt x * (Real.sqrt (1 - p) * Real.sqrt η * Real.sqrt x) = (1 - p) * η * x := by
        calc _ = (Real.sqrt (1 - p) * Real.sqrt (1 - p)) * (Real.sqrt η * Real.sqrt η) * (Real.sqrt x * Real.sqrt x) := by ring
          _ = (1 - p) * η * x := by rw [hs1p, hsη, hsx]
      have h2 : Real.sqrt p * Real.sqrt x * (Real.sqrt p * Real.sqrt x) = p * x := by
        calc _ = (Real.sqrt p * Real.sqrt p) * (Real.sqrt x * Real.sqrt x) := by ring
          _ = p * x := by rw [hsp, hsx]
      have h3 : Real.sqrt (g * p) * Real.sqrt y * (Real.sqrt (g * p) * Real.sqrt y) = g * p * y := by
        calc _ = (Real.sqrt (g * p) * Real.sqrt (g * p)) * (Real.sqrt y * Real.sqrt y) := by ring
          _ = g * p * y := by rw [hsgp, hsy]
      have h4 : Real.sqrt (1 - p) * Real.sqrt η * Real.sqrt x * (Real.sqrt (1 - p) * Real.sqrt η * Real.sqrt x) +
          Real.sqrt p * Real.sqrt x * (Real.sqrt p * Real.sqrt x) +
          -(Real.sqrt (g * p) * Real.sqrt y * (Real.sqrt (g * p) * Real.sqrt y)) =
          g * p * y + (1 - g * (1 - p)) * x - 2 * (g * p * y) := by
        rw [h1, h2, h3]; dsimp only [η]; ring
      linarith [h4]
  -- Check `(Mᵀ * M).map Complex.ofReal = σE0`!
  have hMtM : (Mᵀ * M).map Complex.ofReal = σE0 := by
    dsimp only [σE0]
    ext i j
    have hcomp : (complementaryChannel (gadcChannel g p hg0.le hg1.le hp0.le hp1.le)).applyMat (phiProj x false) i j =
        ∑ r : Fin 2, ((gadcKraus g p i).mulVec (phiVec x false) r) * star ((gadcKraus g p j).mulVec (phiVec x false) r) := by
      unfold complementaryChannel QuantumChannel.applyMat gadcChannel phiProj
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul']
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => by ring
    rw [hcomp]
    have hMcol : ∀ (k : Fin 4) (r : Fin 2), (gadcKraus g p k).mulVec (phiVec x false) r = ((M r k : ℝ) : ℂ) := by
      intro k r; fin_cases k <;> fin_cases r <;>
        simp [gadcKraus, gadcE0, gadcE1, gadcE2, gadcE3, phiVec, M, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, y, η] <;> ring
    simp_rw [hMcol]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.star_def, Complex.conj_ofReal]
  have hcomm_si_aux : sqrtB_real * invSqrtB_real = invSqrtB_real * sqrtB_real := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sqrtB_real, invSqrtB_real, B_real, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hinv_B_inv : invSqrtB_real * B_real * invSqrtB_real = 1 := by
    calc invSqrtB_real * B_real * invSqrtB_real
        = invSqrtB_real * (sqrtB_real * sqrtB_real) * invSqrtB_real := by rw [hsqrtB_sq]
      _ = (invSqrtB_real * sqrtB_real) * (sqrtB_real * invSqrtB_real) := by simp only [Matrix.mul_assoc]
      _ = 1 * (sqrtB_real * invSqrtB_real) := by rw [hinvSqrtB]
      _ = 1 := by rw [Matrix.one_mul, hcomm_si_aux, hinvSqrtB]
  let R_real : Matrix (Fin 4) (Fin 4) ℝ := Mᵀ * invSqrtB_real * M
  have hR_sq : R_real * R_real = Mᵀ * M := by
    dsimp only [R_real]
    calc Mᵀ * invSqrtB_real * M * (Mᵀ * invSqrtB_real * M)
        = Mᵀ * (invSqrtB_real * (M * Mᵀ) * invSqrtB_real) * M := by simp only [Matrix.mul_assoc]
      _ = Mᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * M := by rw [hMMt, hinv_B_inv]
      _ = Mᵀ * M := by rw [Matrix.mul_one]
  -- `R_c = R_real.map Complex.ofReal` is PSD (since `invSqrtB_real` is PSD!)
  have hinv_psd : (invSqrtB_real.map Complex.ofReal).PosSemidef := by
    have hB_le1 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) - B_real.map Complex.ofReal).PosSemidef := by
      have hB_psd : (B_real.map Complex.ofReal).PosSemidef := by
        have h1 : B_real.map Complex.ofReal = (M.map Complex.ofReal) * (1 : Matrix (Fin 4) (Fin 4) ℂ) * (M.map Complex.ofReal)ᴴ := by
          rw [Matrix.mul_one, ← hMMt, ← map_ofReal_mul]; congr 1
        rw [h1]
        exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same (M.map Complex.ofReal)
      let U : Matrix (Fin 2) (Fin 2) ℂ := hB_psd.isHermitian.eigenvectorUnitary
      have hU_r : U * Uᴴ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose] using
          (Matrix.mem_unitaryGroup_iff.mp hB_psd.isHermitian.eigenvectorUnitary.2)
      have hB_spec : B_real.map Complex.ofReal = U * Matrix.diagonal (fun k => (hB_psd.isHermitian.eigenvalues k : ℂ)) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
          hB_psd.isHermitian.spectral_theorem
      let DB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun k => (hB_psd.isHermitian.eigenvalues k : ℂ))
      have hsub : (1 : Matrix (Fin 2) (Fin 2) ℂ) - B_real.map Complex.ofReal =
          U * Matrix.diagonal (fun k => ((1 - hB_psd.isHermitian.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
        calc (1 : Matrix (Fin 2) (Fin 2) ℂ) - B_real.map Complex.ofReal
            = U * 1 * Uᴴ - U * DB * Uᴴ := by
                rw [Matrix.mul_one, hU_r]; conv_lhs => arg 2; rw [hB_spec]
          _ = U * (1 - DB) * Uᴴ := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
          _ = _ := by
                dsimp only [DB]; congr 2; ext a b
                by_cases hab : a = b <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hab]
      rw [hsub]
      refine (Matrix.PosSemidef.diagonal fun k => Complex.zero_le_real.mpr ?_).mul_mul_conjTranspose_same U
      have htrB : ∑ j : Fin 2, hB_psd.isHermitian.eigenvalues j = 1 := by
        have h := hB_psd.isHermitian.trace_eq_sum_eigenvalues
        have h1 : (B_real.map Complex.ofReal).trace = 1 := by
          rw [trace_map_ofReal, (appendixB_receiver_affinity hg0 hg1 hp0 hp1 hx0 hx1).1]; simp
        rw [h1] at h
        exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h.symm)
      have hle : hB_psd.isHermitian.eigenvalues k ≤ 1 :=
        htrB ▸ Finset.single_le_sum (fun j _ => hB_psd.eigenvalues_nonneg j) (Finset.mem_univ k)
      linarith
    have heq : invSqrtB_real.map Complex.ofReal =
        ((1 / (S * Real.sqrt (1 + 2 * S)) : ℝ) : ℂ) •
          (((1 : Matrix (Fin 2) (Fin 2) ℂ) - B_real.map Complex.ofReal) + (S : ℂ) • 1) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [invSqrtB_real, B_real, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.add_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, Fin.isValue, ite_true, ite_false, one_ne_zero,
          zero_ne_one, Matrix.cons_val']; push_cast; ring)
    rw [heq]
    exact (hB_le1.add (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hS0.le))).smul
      (Complex.zero_le_real.mpr (by positivity))
  have hR_psd : (R_real.map Complex.ofReal).PosSemidef := by
    have h1 : R_real.map Complex.ofReal =
        (M.map Complex.ofReal)ᴴ * (invSqrtB_real.map Complex.ofReal) * (M.map Complex.ofReal) := by
      dsimp only [R_real]
      rw [← map_ofReal_mul, ← map_ofReal_mul]; congr 2
    rw [h1]
    have h2 := hinv_psd.mul_mul_conjTranspose_same (M.map Complex.ofReal)ᴴ
    rwa [Matrix.conjTranspose_conjTranspose] at h2
  have hsqE0 : matSqrt hE0 = R_real.map Complex.ofReal := by
    symm; refine matSqrt_unique hE0 hR_psd ?_
    rw [map_ofReal_mul, hR_sq, hMtM]
  have hsqE1 : matSqrt hE1 = envInvolution * R_real.map Complex.ofReal * envInvolution := by
    symm; refine matSqrt_unique hE1 ?_ ?_
    · have := hR_psd.mul_mul_conjTranspose_same envInvolution; rwa [envInvolution_conjTranspose] at this
    · calc envInvolution * R_real.map Complex.ofReal * envInvolution *
            (envInvolution * R_real.map Complex.ofReal * envInvolution)
          = envInvolution * R_real.map Complex.ofReal * (envInvolution * envInvolution) *
            R_real.map Complex.ofReal * envInvolution := by simp only [Matrix.mul_assoc]
        _ = envInvolution * (R_real.map Complex.ofReal * R_real.map Complex.ofReal) * envInvolution := by
            rw [envInvolution_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = σE1 := by rw [map_ofReal_mul, hR_sq, hMtM, ← hconj]
  rw [hsqE0, hsqE1]
  have hV_map : envInvolution = V_real.map Complex.ofReal := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [envInvolution, V_real]
  rw [hV_map]
  have htr_real : ((R_real.map Complex.ofReal * (V_real.map Complex.ofReal * R_real.map Complex.ofReal * V_real.map Complex.ofReal)).trace).re =
      (R_real * V_real * R_real * V_real).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, map_ofReal_mul, map_ofReal_mul, map_ofReal_mul,
      trace_map_ofReal, Complex.ofReal_re]
  rw [htr_real]
  -- Now evaluate `(R_real * V_real * R_real * V_real).trace` using `hMVMt`, `hinvSqrtB`, `hsqrtB_sq`, `hAE`!
  have hstep1 : (R_real * V_real * R_real * V_real).trace =
      ((invSqrtB_real * (B_real - (2 : ℝ) • L_real)) * (invSqrtB_real * (B_real - (2 : ℝ) • L_real))).trace := by
    dsimp only [R_real]
    calc (Mᵀ * invSqrtB_real * M * V_real * (Mᵀ * invSqrtB_real * M) * V_real).trace
        = (Mᵀ * (invSqrtB_real * (M * V_real * Mᵀ) * invSqrtB_real * M * V_real)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (invSqrtB_real * (M * V_real * Mᵀ) * invSqrtB_real * M * V_real * Mᵀ).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((invSqrtB_real * (M * V_real * Mᵀ)) * (invSqrtB_real * (M * V_real * Mᵀ))).trace := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hMVMt]
  rw [hstep1]
  have hinvB : invSqrtB_real * B_real = sqrtB_real := by
    rw [show B_real = sqrtB_real * sqrtB_real from hsqrtB_sq.symm, ← Matrix.mul_assoc, hinvSqrtB, Matrix.one_mul]
  have hstep2 : invSqrtB_real * (B_real - (2 : ℝ) • L_real) = sqrtB_real - (2 : ℝ) • (invSqrtB_real * L_real) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, hinvB]
  rw [hstep2]
  have hcomm_si : sqrtB_real * invSqrtB_real = 1 := by rw [hcomm_si_aux, hinvSqrtB]
  have htr_cross1 : (sqrtB_real * (invSqrtB_real * L_real)).trace = a * x + c * y := by
    rw [← Matrix.mul_assoc, hcomm_si, Matrix.one_mul]
    simp [L_real, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have htr_cross2 : ((invSqrtB_real * L_real) * sqrtB_real).trace = a * x + c * y := by
    rw [Matrix.trace_mul_comm, htr_cross1]
  have htr_B : (sqrtB_real * sqrtB_real).trace = 1 := by
    rw [hsqrtB_sq]; exact (appendixB_receiver_affinity hg0 hg1 hp0 hp1 hx0 hx1).1
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_sub, Matrix.trace_smul, htr_B, htr_cross1, htr_cross2, smul_eq_mul]
  linarith [hAE]

/-! ### 3. Classical Testing Comparison & Fourier Inversion for Environment Error `e` -/

/-- Exact Fourier inversion for a `Fin n → ℤ` sum:
`∑_{k : Fin n → Fin 2 × Fin 2, ∑_m (k m).1 - (k m).2 = 0} ∏_m q(k m)`
equals `(1 / (2 π)) ∫_{-π}^{π} (∑_{a,b : Fin 2} q(a,b) exp(I (a - b) θ))^n dθ`. -/
theorem fourier_zero_sum_identity (n : ℕ) (q : Fin 2 × Fin 2 → ℝ)
    (hq_sym : q (0, 1) = q (1, 0)) (hq_sum : ∑ p : Fin 2 × Fin 2, q p = 1) :
    let α := 2 * q (0, 1)
    (∑ k ∈ (Finset.univ : Finset (Fin n → Fin 2 × Fin 2)).filter
        (fun k => (∑ m : Fin n, (((k m).1.1 : ℤ) - ((k m).2.1 : ℤ))) = 0),
      ∏ m : Fin n, q (k m)) =
    (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, (1 - α * (1 - Real.cos θ)) ^ n := by
  intro α
  -- Orthogonality of `exp(I * M * θ)` on `[-π, π]`: `(1 / (2 π)) ∫_{-π}^{π} exp(I * M * θ) dθ = if M = 0 then 1 else 0`!
  have horth : ∀ M : ℤ,
      (∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (M : ℂ) * (θ : ℂ))) =
      if M = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
    intro M
    by_cases hM : M = 0
    · subst hM
      simp [intervalIntegral.integral_const, sub_neg_eq_add]
      push_cast; ring
    · rw [if_neg hM]
      have hMc : Complex.I * (M : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hM)
      have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
          HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (M : ℂ) * (t : ℂ)) / (Complex.I * (M : ℂ)))
            (Complex.exp (Complex.I * (M : ℂ) * (θ : ℂ))) θ := by
        intro θ _
        have h1 : HasDerivAt (fun t : ℝ => Complex.I * (M : ℂ) * (t : ℂ)) (Complex.I * (M : ℂ)) θ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (M : ℂ))
        have h2 := (h1.cexp).div_const (Complex.I * (M : ℂ))
        convert h2 using 1; field_simp [hMc]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hper : Complex.exp (Complex.I * (M : ℂ) * (Real.pi : ℂ)) =
          Complex.exp (Complex.I * (M : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
        rw [Complex.exp_eq_exp_iff_exists_int]
        exact ⟨M, by push_cast; ring⟩
      rw [hper, sub_self]
  -- Expand `(1 - α (1 - cos θ))^n` as `∑_k (∏_m q(k m)) * exp(I * (∑_m ((k m).1 - (k m).2)) * θ)`!
  have hchar : ∀ θ : ℝ,
      ((1 - α * (1 - Real.cos θ) : ℝ) : ℂ) =
      ∑ p : Fin 2 × Fin 2, (q p : ℂ) * Complex.exp (Complex.I * (((p.1.1 : ℤ) - (p.2.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
    intro θ
    rw [Fintype.sum_prod_type]; simp_rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, sub_self, Int.cast_zero, mul_zero, zero_mul,
      Complex.exp_zero, mul_one, zero_sub, Int.cast_neg, Int.cast_one, sub_zero]
    rw [Fintype.sum_prod_type] at hq_sum; simp_rw [Fin.sum_univ_two] at hq_sum
    have hq_diag : q (0, 0) + q (1, 1) = 1 - 2 * q (0, 1) := by linarith [hq_sym, hq_sum]
    have hcos : Complex.exp (-Complex.I * (θ : ℂ)) + Complex.exp (Complex.I * (θ : ℂ)) =
        2 * Complex.cos (θ : ℂ) := by
      rw [Complex.cos]
      have h1 : -Complex.I * (θ : ℂ) = -(↑θ * Complex.I) := by ring
      have h2 : Complex.I * (θ : ℂ) = ↑θ * Complex.I := by ring
      rw [h1, h2]; ring
    have hdiag_c : (q (0, 0) : ℂ) + (q (1, 1) : ℂ) = 1 - 2 * (q (0, 1) : ℂ) := by exact_mod_cast hq_diag
    have hsym_c : (q (1, 0) : ℂ) = (q (0, 1) : ℂ) := by exact_mod_cast hq_sym.symm
    dsimp only [α]; push_cast
    rw [show Complex.I * (-1 : ℂ) * (θ : ℂ) = -Complex.I * (θ : ℂ) by ring,
      show Complex.I * (1 : ℂ) * (θ : ℂ) = Complex.I * (θ : ℂ) by ring]
    linear_combination -hdiag_c - (q (0, 1) : ℂ) * hcos -
      Complex.exp (Complex.I * (θ : ℂ)) * hsym_c
  -- Take complex integral of `(1 - α (1 - cos θ))^n` and match real parts!
  have hint_sum : ∀ (s : Finset (Fin n → Fin 2 × Fin 2)) (f : (Fin n → Fin 2 × Fin 2) → ℝ → ℂ),
      (∀ k ∈ s, IntervalIntegrable (f k) MeasureTheory.volume (-Real.pi) Real.pi) →
      ∫ θ in (-Real.pi)..Real.pi, (∑ k ∈ s, f k θ) = ∑ k ∈ s, ∫ θ in (-Real.pi)..Real.pi, f k θ := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [intervalIntegral.integral_add (hf a (Finset.mem_insert_self a s))
        (by
          have hs := IntervalIntegrable.sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
          convert hs using 1
          funext θ; exact (Finset.sum_apply θ s (fun i => f i)).symm),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
  have hint_c : (∫ θ in (-Real.pi)..Real.pi, (((1 - α * (1 - Real.cos θ)) ^ n : ℝ) : ℂ)) =
      ((2 * Real.pi : ℝ) : ℂ) *
        ∑ k ∈ (Finset.univ : Finset (Fin n → Fin 2 × Fin 2)).filter
          (fun k => (∑ m : Fin n, (((k m).1.1 : ℤ) - ((k m).2.1 : ℤ))) = 0),
          ((∏ m : Fin n, q (k m) : ℝ) : ℂ) := by
    have hexpand : ∀ θ : ℝ,
        (((1 - α * (1 - Real.cos θ)) ^ n : ℝ) : ℂ) =
        ∑ k : Fin n → Fin 2 × Fin 2,
          ((∏ m : Fin n, q (k m) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((∑ m : Fin n, (((k m).1.1 : ℤ) - ((k m).2.1 : ℤ)) : ℤ) : ℂ) * (θ : ℂ)) := by
      intro θ
      rw [Complex.ofReal_pow, hchar θ]
      have hpow : (∑ p : Fin 2 × Fin 2, (q p : ℂ) *
          Complex.exp (Complex.I * (((p.1.1 : ℤ) - (p.2.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) ^ n =
          ∏ _m : Fin n, ∑ p : Fin 2 × Fin 2, (q p : ℂ) *
          Complex.exp (Complex.I * (((p.1.1 : ℤ) - (p.2.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hpow, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.prod_mul_distrib, Complex.ofReal_prod, ← Complex.exp_sum]
      congr 2
      rw [Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    simp_rw [hexpand]
    rw [hint_sum]
    · simp_rw [intervalIntegral.integral_const_mul, horth]
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    · intro k _; exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hre := congrArg Complex.re hint_c
  have hre_comm := Complex.reCLM.intervalIntegral_comp_comm
    (a := -Real.pi) (b := Real.pi) (μ := MeasureTheory.volume)
    (f := fun θ : ℝ => (((1 - α * (1 - Real.cos θ)) ^ n : ℝ) : ℂ))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre_comm
  rw [← hre_comm] at hre
  simp only [Complex.re_ofReal_mul, Complex.re_sum, Complex.ofReal_re] at hre
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [hre]; field_simp [hpi]

set_option maxHeartbeats 400000 in
/-- Classical testing matrix bound (Audenaert et al. Prop. 2):
for any projector `M` (`Mᴴ = M`, `M * M = M`) and two density matrices `ρ₀, ρ₁`
diagonalized by unitaries `U₀, U₁` with the same nonnegative spectrum `lam`,
`∑_{i,j} min (lam i) (lam j) * ‖(U₀ᴴ * U₁) i j‖^2 ≤ 2 Tr((1 - M) ρ₀) + 2 Tr(M ρ₁)`. -/
private lemma classical_testing_matrix_bound {d : ℕ}
    {ρ₀ ρ₁ U₀ U₁ M : Matrix (Fin d) (Fin d) ℂ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 ≤ lam i)
    (hM_H : Mᴴ = M) (hM_sq : M * M = M)
    (hU0_r : U₀ * U₀ᴴ = 1) (hU1_r : U₁ * U₁ᴴ = 1)
    (h0_diag : U₀ᴴ * ρ₀ * U₀ = Matrix.diagonal (fun i => (lam i : ℂ)))
    (h1_diag : U₁ᴴ * ρ₁ * U₁ = Matrix.diagonal (fun i => (lam i : ℂ))) :
    ∑ i : Fin d, ∑ j : Fin d, min (lam i) (lam j) * ‖(U₀ᴴ * U₁) i j‖ ^ 2 ≤
      2 * (((1 - M) * ρ₀).trace).re + 2 * ((M * ρ₁).trace).re := by
  let A := U₀ᴴ * M * U₁
  let B := U₀ᴴ * (1 - M) * U₁
  have hAB_sum : A + B = U₀ᴴ * U₁ := by
    dsimp only [A, B]; rw [← Matrix.add_mul, ← Matrix.mul_add]; simp
  have hpt := fun i j => classical_testing_pointwise (A i j) (B i j) (hlam i) (hlam j)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt i j
  have hLHS_eq : (∑ i, ∑ j, min (lam i) (lam j) * ‖A i j + B i j‖ ^ 2) =
      ∑ i, ∑ j, min (lam i) (lam j) * ‖(U₀ᴴ * U₁) i j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.add_apply, hAB_sum]
  rw [hLHS_eq] at hsum
  have hA_tr : ∑ i, ∑ j, lam j * ‖A i j‖ ^ 2 = ((M * ρ₁).trace).re := by
    have h1 : (M * ρ₁).trace = (Aᴴ * A * Matrix.diagonal (fun j => (lam j : ℂ))).trace := by
      have hρ1 : ρ₁ = U₁ * Matrix.diagonal (fun j => (lam j : ℂ)) * U₁ᴴ := by
        calc ρ₁ = (U₁ * U₁ᴴ) * ρ₁ * (U₁ * U₁ᴴ) := by rw [hU1_r, Matrix.one_mul, Matrix.mul_one]
          _ = U₁ * (U₁ᴴ * ρ₁ * U₁) * U₁ᴴ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [h1_diag]
      have hAA : Aᴴ * A = U₁ᴴ * M * U₁ := by
        dsimp only [A]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hM_H]
        calc U₁ᴴ * (M * U₀) * (U₀ᴴ * M * U₁)
            = U₁ᴴ * M * (U₀ * U₀ᴴ) * M * U₁ := by simp only [Matrix.mul_assoc]
          _ = U₁ᴴ * (M * M) * U₁ := by rw [hU0_r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U₁ᴴ * M * U₁ := by rw [hM_sq]
      rw [hAA, hρ1]
      calc (M * (U₁ * Matrix.diagonal (fun j => (lam j : ℂ)) * U₁ᴴ)).trace
          = (U₁ᴴ * (M * U₁ * Matrix.diagonal (fun j => (lam j : ℂ)))).trace := by
              rw [← Matrix.mul_assoc M, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnv : star (A i j) * A i j = ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    rw [hnv, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  have hB_tr : ∑ i, ∑ j, lam i * ‖B i j‖ ^ 2 = (((1 - M) * ρ₀).trace).re := by
    have h1M_H : (1 - M)ᴴ = 1 - M := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hM_H]
    have h1M_sq : (1 - M) * (1 - M) = 1 - M := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hM_sq]; simp
    have h1 : ((1 - M) * ρ₀).trace = (B * Bᴴ * Matrix.diagonal (fun i => (lam i : ℂ))).trace := by
      have hρ0 : ρ₀ = U₀ * Matrix.diagonal (fun i => (lam i : ℂ)) * U₀ᴴ := by
        calc ρ₀ = (U₀ * U₀ᴴ) * ρ₀ * (U₀ * U₀ᴴ) := by rw [hU0_r, Matrix.one_mul, Matrix.mul_one]
          _ = U₀ * (U₀ᴴ * ρ₀ * U₀) * U₀ᴴ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [h0_diag]
      have hBB : B * Bᴴ = U₀ᴴ * (1 - M) * U₀ := by
        dsimp only [B]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, h1M_H]
        calc U₀ᴴ * (1 - M) * U₁ * (U₁ᴴ * ((1 - M) * U₀))
            = U₀ᴴ * (1 - M) * (U₁ * U₁ᴴ) * (1 - M) * U₀ := by simp only [Matrix.mul_assoc]
          _ = U₀ᴴ * ((1 - M) * (1 - M)) * U₀ := by rw [hU1_r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U₀ᴴ * (1 - M) * U₀ := by rw [h1M_sq]
      rw [hBB, hρ0]
      calc ((1 - M) * (U₀ * Matrix.diagonal (fun i => (lam i : ℂ)) * U₀ᴴ)).trace
          = (U₀ᴴ * ((1 - M) * U₀ * Matrix.diagonal (fun i => (lam i : ℂ)))).trace := by
              rw [← Matrix.mul_assoc (1 - M), Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnv : B i j * star (B i j) = ((‖B i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnv, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  have hRHS_eq : (∑ i, ∑ j, (2 * lam j * ‖A i j‖ ^ 2 + 2 * lam i * ‖B i j‖ ^ 2)) =
      2 * (((1 - M) * ρ₀).trace).re + 2 * ((M * ρ₁).trace).re := by
    simp_rw [Finset.sum_add_distrib]
    have hA2 : (∑ i, ∑ j, 2 * lam j * ‖A i j‖ ^ 2) = 2 * ∑ i, ∑ j, lam j * ‖A i j‖ ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    have hB2 : (∑ i, ∑ j, 2 * lam i * ‖B i j‖ ^ 2) = 2 * ∑ i, ∑ j, lam i * ‖B i j‖ ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hA2, hB2, hA_tr, hB_tr]; ring
  linarith

set_option maxHeartbeats 800000 in
/-- **Theorem 3 (`thm:rep`), Finite-Block Repetition Bound `(eq:rep)` & Capacity Positivity:**
1. For `0 < g < 1`, `0 < p < 1`, `0 < x < 1`, and positive even `n`:
   `A_E(g, p, x)^n / (16 √n) - A_B(g, p, x)^n ≤ Real.log 2 * coherentInfoN (gadcCh g p) n (repState n x ...)`.
2. Whenever `0 < g < 1/2`, `0 < p < 1`, and `2 h < (1 - 2 g) √(a (1 - a))`, `0 < Qcap g p`. -/
theorem theorem3_repetition_code {g p : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {n : ℕ} (hn_pos : 0 < n) (hn_even : Even n),
      affinityE g p x ^ n / (16 * Real.sqrt n) - affinityB g p x ^ n ≤
        Real.log 2 * coherentInfoN (gadcCh g p) n (repState n x hx0.le hx1.le)) ∧
    (g < 1 / 2 →
      2 * (g ^ 2 * (p * (1 - p))) < (1 - 2 * g) * Real.sqrt (g * (1 - p) * (1 - g * (1 - p))) →
      0 < Qcap g p) := by
  have hrep : ∀ {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {n : ℕ} (hn_pos : 0 < n) (hn_even : Even n),
      affinityE g p x ^ n / (16 * Real.sqrt n) - affinityB g p x ^ n ≤
        Real.log 2 * coherentInfoN (gadcCh g p) n (repState n x hx0.le hx1.le) := by
    intro x hx0 hx1 n hn_pos hn_even
    rw [gadcCh_eq hg0.le hg1.le hp0.le hp1.le]
    let N := gadcChannel g p hg0.le hg1.le hp0.le hp1.le
    have hK_pos : 0 < N.numKraus := by norm_num [N, gadcChannel]
    let σB0 := N.applyMat (phiProj x false)
    let σB1 := N.applyMat (phiProj x true)
    let σE0 := (complementaryChannel N).applyMat (phiProj x false)
    let σE1 := (complementaryChannel N).applyMat (phiProj x true)
    have hB0_psd : σB0.PosSemidef := applyMat_posSemidef N (phiProj_posSemidef x false)
    have hB1_psd : σB1.PosSemidef := applyMat_posSemidef N (phiProj_posSemidef x true)
    have hE0_psd : σE0.PosSemidef := applyMat_posSemidef (complementaryChannel N) (phiProj_posSemidef x false)
    have hE1_psd : σE1.PosSemidef := applyMat_posSemidef (complementaryChannel N) (phiProj_posSemidef x true)
    have hB0_tr : σB0.trace = 1 := by rw [applyMat_trace N, phiProj_trace hx0.le hx1.le false]
    have hB1_tr : σB1.trace = 1 := by rw [applyMat_trace N, phiProj_trace hx0.le hx1.le true]
    have hE0_tr : σE0.trace = 1 := by rw [applyMat_trace (complementaryChannel N), phiProj_trace hx0.le hx1.le false]
    have hE1_tr : σE1.trace = 1 := by rw [applyMat_trace (complementaryChannel N), phiProj_trace hx0.le hx1.le true]
    -- 1. Pure-state entropy equality `S(σB_s) = S(σE_s)`!
    have hS_pure : ∀ s : Bool, matEntropy (N.applyMat (phiProj x s)) =
        matEntropy ((complementaryChannel N).applyMat (phiProj x s)) := by
      intro s
      let ρs : DensityMatrix (2 ^ 1) := ⟨phiProj x s, phiProj_posSemidef x s, phiProj_trace hx0.le hx1.le s⟩
      have h0 := coherentInfoN_pure_eq_zero N 1 ρs (by norm_num) (by
        have hdet0 : (phiProj x s).det = 0 := by
          simp [phiProj, Matrix.det_fin_two, Matrix.vecMulVec_apply]; ring
        have htr := ρs.posSemidef.isHermitian.trace_eq_sum_eigenvalues
        rw [ρs.trace_one] at htr
        have hsum1 : ∑ j, sortedEigvals ρs.posSemidef.isHermitian j = 1 := by
          have h1 : ∑ j, ρs.posSemidef.isHermitian.eigenvalues j = 1 :=
            Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using htr.symm)
          simpa [sortedEigvals] using (Equiv.sum_comp (sortPerm _) _).trans h1
        have hprod0 : ∏ j, sortedEigvals ρs.posSemidef.isHermitian j = 0 := by
          let U : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ := ρs.posSemidef.isHermitian.eigenvectorUnitary
          have hUl : Uᴴ * U = 1 := by
            simpa [U, Matrix.star_eq_conjTranspose] using
              (Matrix.mem_unitaryGroup_iff'.mp ρs.posSemidef.isHermitian.eigenvectorUnitary.2)
          have hspec : ρs.mat = U * Matrix.diagonal (fun a => (ρs.posSemidef.isHermitian.eigenvalues a : ℂ)) * Uᴴ := by
            simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
              ρs.posSemidef.isHermitian.spectral_theorem
          have hdetU : U.det * Uᴴ.det = 1 := by rw [mul_comm, ← Matrix.det_mul, hUl, Matrix.det_one]
          have hdet_ev : ρs.mat.det = ∏ a, (ρs.posSemidef.isHermitian.eigenvalues a : ℂ) := by
            conv_lhs => rw [hspec]
            rw [Matrix.det_mul, Matrix.det_mul]
            have h1 : U.det * (Matrix.diagonal (fun a => (ρs.posSemidef.isHermitian.eigenvalues a : ℂ))).det * Uᴴ.det =
                (U.det * Uᴴ.det) * (Matrix.diagonal (fun a => (ρs.posSemidef.isHermitian.eigenvalues a : ℂ))).det := by ring
            rw [h1, hdetU, one_mul, Matrix.det_diagonal]
          conv_lhs at hdet_ev => rw [show ρs.mat = phiProj x s from rfl, hdet0]
          have h1 : ∏ a, ρs.posSemidef.isHermitian.eigenvalues a = 0 :=
            Complex.ofReal_injective (by simpa [Complex.ofReal_prod] using hdet_ev.symm)
          simpa [sortedEigvals] using (Equiv.prod_comp (sortPerm _) _).trans h1
        change ∑ j : Fin 2, sortedEigvals ρs.posSemidef.isHermitian j = 1 at hsum1
        change ∏ j : Fin 2, sortedEigvals ρs.posSemidef.isHermitian j = 0 at hprod0
        rw [Fin.sum_univ_two] at hsum1
        rw [Fin.prod_univ_two] at hprod0
        have hanti := sortedEigvals_antitone ρs.posSemidef.isHermitian (show (0 : Fin (2 ^ 1)) ≤ 1 by decide)
        have hnn1 := ρs.posSemidef.eigenvalues_nonneg (sortPerm ρs.posSemidef.isHermitian 1)
        change sortedEigvals ρs.posSemidef.isHermitian 0 = 1
        rcases mul_eq_zero.mp hprod0 with h0' | h1'
        · dsimp only [sortedEigvals] at h0' hanti hsum1 ⊢; linarith
        · linarith)
      unfold coherentInfoN at h0
      have hB1_eq : channelPowerApply N 1 ρs.mat = N.applyMat (phiProj x s) := by
        change channelPowerApply N 1 (phiProj x s) = _
        conv_lhs => rw [← kronPowerMat_one_fin2 (phiProj x s)]
        rw [channelPowerApply_kronPowerMat N 1, kronPowerMat_one_fin2]
      have hE1_eq : matEntropy (channelPowerCompApply N 1 ρs.mat) =
          matEntropy ((complementaryChannel N).applyMat (phiProj x s)) := by
        have h := channelPowerCompApply_kronPowerMat N hK_pos 1 (phiProj x s)
        change matEntropy (channelPowerCompApply N 1 (phiProj x s)) = _
        conv_lhs => rw [← kronPowerMat_one_fin2 (phiProj x s)]
        rw [h, matEntropy_submatrix_equiv]
        exact congrArg matEntropy (kronPowerMat_one_fin4 ((complementaryChannel N).applyMat (phiProj x s)))
      rw [hB1_eq, hE1_eq] at h0
      linarith
    -- 2. Exact identity `Real.log 2 * coherentInfoN N n (repState n x) = H(U | E^n) - H(U | B^n)`!
    let ρB0 := kronPowerMat n (fun _ => σB0)
    let ρB1 := kronPowerMat n (fun _ => σB1)
    let ρE0 := kronPowerMat n (fun _ => σE0)
    let ρE1 := kronPowerMat n (fun _ => σE1)
    let σBavg := ((1 / 2 : ℝ) : ℂ) • ρB0 + ((1 / 2 : ℝ) : ℂ) • ρB1
    let σEavg := ((1 / 2 : ℝ) : ℂ) • ρE0 + ((1 / 2 : ℝ) : ℂ) • ρE1
    have hIc_split : Real.log 2 * coherentInfoN N n (repState n x hx0.le hx1.le) =
        (Real.log 2 + (1 / 2 : ℝ) * (Real.log 2 * matEntropy ρE0 + Real.log 2 * matEntropy ρE1) -
          Real.log 2 * matEntropy σEavg) -
        (Real.log 2 + (1 / 2 : ℝ) * (Real.log 2 * matEntropy ρB0 + Real.log 2 * matEntropy ρB1) -
          Real.log 2 * matEntropy σBavg) := by
      unfold coherentInfoN
      have hB_out : channelPowerApply N n (repState n x hx0.le hx1.le).mat = σBavg := by
        dsimp only [repState, σBavg, ρB0, ρB1, σB0, σB1]
        rw [channelPowerApply_add_smul, channelPowerApply_kronPowerMat, channelPowerApply_kronPowerMat]
      have hE_out : matEntropy (channelPowerCompApply N n (repState n x hx0.le hx1.le).mat) = matEntropy σEavg := by
        dsimp only [repState, σEavg, ρE0, ρE1, σE0, σE1]
        rw [channelPowerCompApply_add_smul, channelPowerCompApply_kronPowerMat N hK_pos,
          channelPowerCompApply_kronPowerMat N hK_pos]
        have hsub : ((1 / 2 : ℝ) : ℂ) • (kronPowerMat n (fun _ => (complementaryChannel N).applyMat (phiProj x false))).submatrix
              (revEndianEquiv N.numKraus n) (revEndianEquiv N.numKraus n) +
            ((1 / 2 : ℝ) : ℂ) • (kronPowerMat n (fun _ => (complementaryChannel N).applyMat (phiProj x true))).submatrix
              (revEndianEquiv N.numKraus n) (revEndianEquiv N.numKraus n) =
            (((1 / 2 : ℝ) : ℂ) • kronPowerMat n (fun _ => (complementaryChannel N).applyMat (phiProj x false)) +
             ((1 / 2 : ℝ) : ℂ) • kronPowerMat n (fun _ => (complementaryChannel N).applyMat (phiProj x true))).submatrix
              (revEndianEquiv N.numKraus n) (revEndianEquiv N.numKraus n) := by
          ext i j; simp
        rw [hsub, matEntropy_submatrix_equiv]
      rw [hB_out, hE_out]
      have hS0 : matEntropy ρB0 = matEntropy ρE0 := by
        rw [matEntropy_kronPowerMat n hB0_psd hB0_tr, matEntropy_kronPowerMat n hE0_psd hE0_tr, hS_pure false]
      have hS1 : matEntropy ρB1 = matEntropy ρE1 := by
        rw [matEntropy_kronPowerMat n hB1_psd hB1_tr, matEntropy_kronPowerMat n hE1_psd hE1_tr, hS_pure true]
      rw [hS0, hS1]; ring
    -- 3. Receiver upper bound: `H(U | B^n) ≤ affinityB g p x ^ n`!
    have hB_bound : Real.log 2 + (1 / 2 : ℝ) * (Real.log 2 * matEntropy ρB0 + Real.log 2 * matEntropy ρB1) -
        Real.log 2 * matEntropy σBavg ≤ affinityB g p x ^ n := by
      have hrec := classical_quantum_cond_entropy_le_log_affinity
        (kronPowerMat_posSemidef n hB0_psd) (kronPowerMat_posSemidef n hB1_psd)
        (kronPowerMat_trace_one n hB0_tr) (kronPowerMat_trace_one n hB1_tr)
      have haff_n : ((matSqrt (kronPowerMat_posSemidef n hB0_psd) *
          matSqrt (kronPowerMat_posSemidef n hB1_psd)).trace).re = affinityB g p x ^ n := by
        rw [matSqrt_kronPowerMat n hB0_psd, matSqrt_kronPowerMat n hB1_psd, trace_kronPowerMat_mul]
        -- Note `(matSqrt hB0_psd * matSqrt hB1_psd).trace` is REAL!
        have him : ((matSqrt hB0_psd * matSqrt hB1_psd).trace).im = 0 := by
          have hconj : star (matSqrt hB0_psd * matSqrt hB1_psd).trace = (matSqrt hB0_psd * matSqrt hB1_psd).trace := by
            rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (matSqrt_isHermitian hB0_psd).eq,
              (matSqrt_isHermitian hB1_psd).eq, Matrix.trace_mul_comm]
          have := congrArg Complex.im hconj; simp [Complex.star_def] at this; linarith
        have htr_c : (matSqrt hB0_psd * matSqrt hB1_psd).trace = ((affinityB g p x : ℝ) : ℂ) := by
          apply Complex.ext
          · exact receiver_affinity_eq hg0 hg1 hp0 hp1 hx0 hx1
          · simpa using him
        rw [htr_c, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [haff_n] at hrec
      exact hrec.2.1.trans hrec.2.2
    -- 4. Environment lower bound: `H(U | E^n) ≥ affinityE g p x ^ n / (16 * √n)`!
    have hE_bound : affinityE g p x ^ n / (16 * Real.sqrt n) ≤
        Real.log 2 + (1 / 2 : ℝ) * (Real.log 2 * matEntropy ρE0 + Real.log 2 * matEntropy ρE1) -
          Real.log 2 * matEntropy σEavg := by
      -- If `affinityE g p x ≤ 0`, since `n` is even, wait: `affinityE g p x ≥ 0` ALWAYS because it equals `Tr(√σE0 √σE1) ≥ 0`!
      have hAE_nn : 0 ≤ affinityE g p x := by
        rw [← (env_conjugation_and_affinity hg0 hg1 hp0 hp1 hx0 hx1).2]
        exact (classical_quantum_cond_entropy_le_log_affinity hE0_psd hE1_psd hE0_tr hE1_tr).1
      rcases eq_or_lt_of_le hAE_nn with hAE0 | hAE_pos
      · rw [← hAE0, zero_pow hn_pos.ne', zero_div]
        -- `H(U | E^n) ≥ 0` since `T = (1/2) ρE0 + (1/2) ρE1` has `Tr T = 1`!
        have hT := classical_quantum_cond_entropy_ge_neg_log_trace
          (kronPowerMat_posSemidef n hE0_psd) (kronPowerMat_posSemidef n hE1_psd)
          (kronPowerMat_trace_one n hE0_tr) (kronPowerMat_trace_one n hE1_tr)
          (T := σEavg)
          (by have : σEavg - ((1 / 2 : ℝ) : ℂ) • ρE0 = ((1 / 2 : ℝ) : ℂ) • ρE1 := by dsimp only [σEavg]; simp
              rw [this]; exact (kronPowerMat_posSemidef n hE1_psd).smul (Complex.zero_le_real.mpr (by norm_num)))
          (by have : σEavg - ((1 / 2 : ℝ) : ℂ) • ρE1 = ((1 / 2 : ℝ) : ℂ) • ρE0 := by dsimp only [σEavg]; simp
              rw [this]; exact (kronPowerMat_posSemidef n hE0_psd).smul (Complex.zero_le_real.mpr (by norm_num)))
        have htr1 : (σEavg.trace).re = 1 := by
          dsimp only [σEavg]; rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
            kronPowerMat_trace_one n hE0_tr, kronPowerMat_trace_one n hE1_tr]; simp; ring
        rw [htr1, Real.log_one, neg_zero] at hT
        exact hT.2.2
      · -- Construct optimal Helstrom projector `M` and `T = (1/2) ρE1 + ((1/2)(ρE0 - ρE1))_+`!
        let D : Matrix (Fin (N.numKraus ^ n)) (Fin (N.numKraus ^ n)) ℂ :=
          ((1 / 2 : ℝ) : ℂ) • ρE0 - ((1 / 2 : ℝ) : ℂ) • ρE1
        have hD_H : D.IsHermitian :=
          ((kronPowerMat_posSemidef n hE0_psd).smul (Complex.zero_le_real.mpr (by norm_num))).isHermitian.sub
            ((kronPowerMat_posSemidef n hE1_psd).smul (Complex.zero_le_real.mpr (by norm_num))).isHermitian
        let Ud : Matrix (Fin (N.numKraus ^ n)) (Fin (N.numKraus ^ n)) ℂ := hD_H.eigenvectorUnitary
        have hUd_l : Udᴴ * Ud = 1 := by
          simpa [Ud, Matrix.star_eq_conjTranspose] using
            (Matrix.mem_unitaryGroup_iff'.mp hD_H.eigenvectorUnitary.2)
        have hUd_r : Ud * Udᴴ = 1 := by
          simpa [Ud, Matrix.star_eq_conjTranspose] using
            (Matrix.mem_unitaryGroup_iff.mp hD_H.eigenvectorUnitary.2)
        have hD_spec : D = Ud * Matrix.diagonal (fun k => (hD_H.eigenvalues k : ℂ)) * Udᴴ := by
          simpa [Ud, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
            hD_H.spectral_theorem
        let Dpos : Matrix (Fin (N.numKraus ^ n)) (Fin (N.numKraus ^ n)) ℂ :=
          Ud * Matrix.diagonal (fun k => ((max (hD_H.eigenvalues k) 0 : ℝ) : ℂ)) * Udᴴ
        let M : Matrix (Fin (N.numKraus ^ n)) (Fin (N.numKraus ^ n)) ℂ :=
          Ud * Matrix.diagonal (fun k => if 0 < hD_H.eigenvalues k then (1 : ℂ) else 0) * Udᴴ
        let T := ((1 / 2 : ℝ) : ℂ) • ρE1 + Dpos
        have hT1 : (T - ((1 / 2 : ℝ) : ℂ) • ρE1).PosSemidef := by
          have : T - ((1 / 2 : ℝ) : ℂ) • ρE1 = Dpos := by dsimp only [T]; simp
          rw [this]
          exact (Matrix.PosSemidef.diagonal fun k => Complex.zero_le_real.mpr (le_max_right _ _)).mul_mul_conjTranspose_same Ud
        have hT0 : (T - ((1 / 2 : ℝ) : ℂ) • ρE0).PosSemidef := by
          have h1 : T - ((1 / 2 : ℝ) : ℂ) • ρE0 = Dpos - D := by
            dsimp only [T, D]; ext i j; simp; ring
          rw [h1, hD_spec]
          have h2 : Dpos - Ud * Matrix.diagonal (fun k => (hD_H.eigenvalues k : ℂ)) * Udᴴ =
              Ud * Matrix.diagonal (fun k => ((max (hD_H.eigenvalues k) 0 - hD_H.eigenvalues k : ℝ) : ℂ)) * Udᴴ := by
            dsimp only [Dpos]
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
            congr 2; ext a b; by_cases hab : a = b <;> simp [Matrix.diagonal_apply, hab]
          rw [h2]
          exact (Matrix.PosSemidef.diagonal fun k => Complex.zero_le_real.mpr (sub_nonneg.mpr (le_max_left _ _))).mul_mul_conjTranspose_same Ud
        have hmin := classical_quantum_cond_entropy_ge_neg_log_trace
          (kronPowerMat_posSemidef n hE0_psd) (kronPowerMat_posSemidef n hE1_psd)
          (kronPowerMat_trace_one n hE0_tr) (kronPowerMat_trace_one n hE1_tr) hT0 hT1
        -- Identify `e = 1 - (T.trace).re = (1/2) * ((((1 - M) * ρE0).trace).re + ((M * ρE1).trace).re)`!
        have hMD : M * D = Dpos := by
          let DM : Matrix (Fin (N.numKraus ^ n)) (Fin (N.numKraus ^ n)) ℂ :=
            Matrix.diagonal (fun k => if 0 < hD_H.eigenvalues k then (1 : ℂ) else 0)
          let DD : Matrix (Fin (N.numKraus ^ n)) (Fin (N.numKraus ^ n)) ℂ :=
            Matrix.diagonal (fun k => (hD_H.eigenvalues k : ℂ))
          conv_lhs => arg 2; rw [hD_spec]
          change Ud * DM * Udᴴ * (Ud * DD * Udᴴ) = Dpos
          calc Ud * DM * Udᴴ * (Ud * DD * Udᴴ)
              = Ud * (DM * (Udᴴ * Ud) * DD) * Udᴴ := by simp only [Matrix.mul_assoc]
            _ = Dpos := by
                rw [hUd_l, Matrix.mul_one]
                dsimp only [DM, DD, Dpos]; rw [Matrix.diagonal_mul_diagonal]
                congr 3; funext k
                by_cases hk : 0 < hD_H.eigenvalues k
                · rw [if_pos hk, one_mul, max_eq_left hk.le]
                · rw [if_neg hk, zero_mul, max_eq_right (not_lt.mp hk), Complex.ofReal_zero]
        have he_eq : 1 - (T.trace).re =
            (1 / 2 : ℝ) * ((((1 - M) * ρE0).trace).re + ((M * ρE1).trace).re) := by
          have hT_tr : (T.trace).re = 1 / 2 + (Dpos.trace).re := by
            dsimp only [T]; rw [Matrix.trace_add, Matrix.trace_smul, kronPowerMat_trace_one n hE1_tr]; simp
          have hDpos_tr : (Dpos.trace).re = (1 / 2 : ℝ) * (((M * ρE0).trace).re - ((M * ρE1).trace).re) := by
            rw [← hMD]; dsimp only [D]
            rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
              Matrix.trace_smul, Matrix.trace_smul]
            simp; ring
          have h1M : (((1 - M) * ρE0).trace).re = 1 - ((M * ρE0).trace).re := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, kronPowerMat_trace_one n hE0_tr]; simp
          linarith
        -- `M` is an orthogonal projection: `Mᴴ = M`, `M * M = M`, `(1 - M)ᴴ = 1 - M`, `(1 - M) * (1 - M) = 1 - M`!
        have hM_H : Mᴴ = M := by
          dsimp only [M]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
          congr 3; funext k; by_cases hk : 0 < hD_H.eigenvalues k <;> simp [hk]
        have hM_sq : M * M = M := by
          let DM : Matrix (Fin (N.numKraus ^ n)) (Fin (N.numKraus ^ n)) ℂ :=
            Matrix.diagonal (fun k => if 0 < hD_H.eigenvalues k then (1 : ℂ) else 0)
          change Ud * DM * Udᴴ * (Ud * DM * Udᴴ) = Ud * DM * Udᴴ
          calc Ud * DM * Udᴴ * (Ud * DM * Udᴴ)
              = Ud * (DM * (Udᴴ * Ud) * DM) * Udᴴ := by simp only [Matrix.mul_assoc]
            _ = Ud * DM * Udᴴ := by
                rw [hUd_l, Matrix.mul_one]
                dsimp only [DM]; rw [Matrix.diagonal_mul_diagonal]
                congr 3; funext k; by_cases hk : 0 < hD_H.eigenvalues k <;> simp [hk]
        -- Note `N.numKraus = 4` definitionally!
        have hK4 : N.numKraus = 4 := rfl
        -- Use sorted eigenbasis of `σE0` (`lamE = sortedEigvals hE0_psd.isHermitian`)!
        -- Since `σE0` has the same nonzero eigenvalues as `σB0` (which has size 2 and `det = S² > 0`),
        -- `lamE 2 = 0` and `lamE 3 = 0`!
        -- Actually, let's check: we ALREADY know `σE0 = (Mᵀ * M).map Complex.ofReal` where `M` is `2 × 4`!
        -- So `rank(σE0) ≤ 2`, which immediately implies `lamE 2 = 0` and `lamE 3 = 0` (since the 2-dim kernel of `M`
        -- gives a 2-dim subspace where `quadForm σE0 v = 0`, so by Courant–Fischer `lamE 2 ≤ 0`)!
        -- EVEN BETTER: we don't even need `lamE 2 = lamE 3 = 0` via rank — we can just prove `lamE 2 = 0` and `lamE 3 = 0`
        -- from `det` / `M` having 2 rows (kernel has dim `≥ 2` by rank-nullity)!
        -- Let's do the classical testing comparison directly on `Fin 4` first, then restrict to `Fin 2`!
        let hE0_H := hE0_psd.isHermitian
        let σp := sortPerm hE0_H
        let U0 : Matrix (Fin N.numKraus) (Fin N.numKraus) ℂ :=
          (hE0_H.eigenvectorUnitary : Matrix _ _ ℂ) * permMat σp
        let lamE : Fin N.numKraus → ℝ := sortedEigvals hE0_H
        have hU0_l : U0ᴴ * U0 = 1 := by
          have h1 : (hE0_H.eigenvectorUnitary : Matrix (Fin N.numKraus) (Fin N.numKraus) ℂ)ᴴ *
              (hE0_H.eigenvectorUnitary : Matrix (Fin N.numKraus) (Fin N.numKraus) ℂ) = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using
              (Matrix.mem_unitaryGroup_iff'.mp hE0_H.eigenvectorUnitary.2)
          dsimp only [U0]
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc (hE0_H.eigenvectorUnitary : Matrix (Fin N.numKraus) (Fin N.numKraus) ℂ)ᴴ
              (hE0_H.eigenvectorUnitary : Matrix (Fin N.numKraus) (Fin N.numKraus) ℂ),
            h1, Matrix.one_mul, permMat_conjTranspose_mul]
        have hU0_r : U0 * U0ᴴ = 1 := by
          have h1 : (hE0_H.eigenvectorUnitary : Matrix (Fin N.numKraus) (Fin N.numKraus) ℂ) *
              (hE0_H.eigenvectorUnitary : Matrix (Fin N.numKraus) (Fin N.numKraus) ℂ)ᴴ = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using
              (Matrix.mem_unitaryGroup_iff.mp hE0_H.eigenvectorUnitary.2)
          dsimp only [U0]
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (permMat σp),
            permMat_mul_conjTranspose, Matrix.one_mul, h1]
        have hE0_spec : σE0 = U0 * Matrix.diagonal (fun a => (lamE a : ℂ)) * U0ᴴ := by
          have hspec : σE0 = (hE0_H.eigenvectorUnitary : Matrix _ _ ℂ) *
              Matrix.diagonal (fun a => (hE0_H.eigenvalues a : ℂ)) *
              (hE0_H.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
            simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
              hE0_H.spectral_theorem
          have hperm : permMat σp * Matrix.diagonal (fun k => (lamE k : ℂ)) * (permMat σp)ᴴ =
              Matrix.diagonal (fun a => (hE0_H.eigenvalues a : ℂ)) := by
            ext i j
            rw [Matrix.mul_apply]
            simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, permMat, Matrix.of_apply,
              lamE, sortedEigvals, Matrix.diagonal_apply]
            by_cases hij : i = j
            · subst hij
              rw [if_pos rfl, Finset.sum_eq_single (σp.symm i)]
              · simp [σp]
              · intro b _ hb
                have hne : σp b ≠ i := fun h => hb (by rw [← h]; simp)
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [if_neg hij]
              refine Finset.sum_eq_zero fun b _ => ?_
              by_cases h1 : σp b = i
              · have h2 : σp b ≠ j := fun h => hij (h1.symm.trans h)
                simp [h2]
              · simp [h1]
          dsimp only [U0]; rw [Matrix.conjTranspose_mul]
          calc σE0 = (hE0_H.eigenvectorUnitary : Matrix _ _ ℂ) *
                (permMat σp * Matrix.diagonal (fun k => (lamE k : ℂ)) * (permMat σp)ᴴ) *
                (hE0_H.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by rw [hperm]; exact hspec
            _ = _ := by simp only [Matrix.mul_assoc]
        let V0 : Matrix (Fin N.numKraus) (Fin N.numKraus) ℂ := envInvolution
        have hV0_H : V0ᴴ = V0 := envInvolution_conjTranspose
        have hV0_sq : V0 * V0 = 1 := envInvolution_mul_self
        have hE1_conj : σE1 = V0 * σE0 * V0 :=
          (env_conjugation_and_affinity hg0 hg1 hp0 hp1 hx0 hx1).1
        -- Tensor-product unitaries `U0n = U0^{⊗ n}` and `U1n = (V0 * U0)^{⊗ n}` diagonalize `ρE0` and `ρE1`!
        let U0n : Matrix (Fin (N.numKraus ^ n)) (Fin (N.numKraus ^ n)) ℂ := kronPowerMat n (fun _ => U0)
        let U1n : Matrix (Fin (N.numKraus ^ n)) (Fin (N.numKraus ^ n)) ℂ := kronPowerMat n (fun _ => V0 * U0)
        have hU0n_l : U0nᴴ * U0n = 1 := by
          dsimp only [U0n]; rw [kronPowerMat_conjTranspose, kronPowerMat_mul]
          simp_rw [hU0_l]; exact kronPowerMat_one n
        have hU0n_r : U0n * U0nᴴ = 1 := by
          dsimp only [U0n]; rw [kronPowerMat_conjTranspose, kronPowerMat_mul]
          simp_rw [hU0_r]; exact kronPowerMat_one n
        have hU1n_l : U1nᴴ * U1n = 1 := by
          dsimp only [U1n]; rw [kronPowerMat_conjTranspose, kronPowerMat_mul]
          have h1 : (V0 * U0)ᴴ * (V0 * U0) = 1 := by
            rw [Matrix.conjTranspose_mul, hV0_H, Matrix.mul_assoc, ← Matrix.mul_assoc V0 V0,
              hV0_sq, Matrix.one_mul, hU0_l]
          simp_rw [h1]; exact kronPowerMat_one n
        have hU1n_r : U1n * U1nᴴ = 1 := by
          dsimp only [U1n]; rw [kronPowerMat_conjTranspose, kronPowerMat_mul]
          have h1 : (V0 * U0) * (V0 * U0)ᴴ = 1 := by
            rw [Matrix.conjTranspose_mul, hV0_H, Matrix.mul_assoc, ← Matrix.mul_assoc U0 U0ᴴ,
              hU0_r, Matrix.one_mul, hV0_sq]
          simp_rw [h1]; exact kronPowerMat_one n
        -- Product eigenvalues `lamN (idx) = ∏_m lamE (bigEndianEquiv.symm idx m)`!
        let lamN : Fin (N.numKraus ^ n) → ℝ := fun idx =>
          ∏ m : Fin n, lamE ((bigEndianEquiv N.numKraus n).symm idx m)
        have hlamN_nn : ∀ idx, 0 ≤ lamN idx := fun idx =>
          Finset.prod_nonneg fun m _ => hE0_psd.eigenvalues_nonneg _
        have hρE0_diag : U0nᴴ * ρE0 * U0n = Matrix.diagonal (fun idx => (lamN idx : ℂ)) := by
          dsimp only [U0n, ρE0]
          rw [kronPowerMat_conjTranspose, kronPowerMat_mul, kronPowerMat_mul]
          have h1 : U0ᴴ * σE0 * U0 = Matrix.diagonal (fun a => (lamE a : ℂ)) := by
            conv_lhs => rw [hE0_spec]
            rw [← Matrix.mul_assoc U0ᴴ, ← Matrix.mul_assoc U0ᴴ U0, hU0_l, Matrix.one_mul,
              Matrix.mul_assoc, hU0_l, Matrix.mul_one]
          simp_rw [h1]
          ext i j
          rw [← (bigEndianEquiv N.numKraus n).apply_symm_apply i,
            ← (bigEndianEquiv N.numKraus n).apply_symm_apply j, kronPowerMat_bigEndian]
          simp only [Matrix.diagonal_apply, Equiv.apply_symm_apply, lamN]
          by_cases hij : i = j
          · subst hij; simp [Complex.ofReal_prod]
          · rw [if_neg hij]
            have hex : ∃ m : Fin n, (bigEndianEquiv N.numKraus n).symm i m ≠ (bigEndianEquiv N.numKraus n).symm j m := by
              by_contra hall; push Not at hall
              exact hij ((bigEndianEquiv N.numKraus n).symm.injective (funext hall))
            obtain ⟨m₀, hm₀⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp [hm₀])
        have hρE1_diag : U1nᴴ * ρE1 * U1n = Matrix.diagonal (fun idx => (lamN idx : ℂ)) := by
          dsimp only [U1n, ρE1]
          rw [kronPowerMat_conjTranspose, kronPowerMat_mul, kronPowerMat_mul]
          have h1 : (V0 * U0)ᴴ * σE1 * (V0 * U0) = Matrix.diagonal (fun a => (lamE a : ℂ)) := by
            rw [hE1_conj, Matrix.conjTranspose_mul, hV0_H]
            calc U0ᴴ * V0 * (V0 * σE0 * V0) * (V0 * U0)
                = U0ᴴ * (V0 * V0) * σE0 * (V0 * V0) * U0 := by simp only [Matrix.mul_assoc]
              _ = U0ᴴ * σE0 * U0 := by rw [hV0_sq, Matrix.mul_one, Matrix.mul_one]
              _ = Matrix.diagonal (fun a => (lamE a : ℂ)) := by
                  conv_lhs => rw [hE0_spec]
                  rw [← Matrix.mul_assoc U0ᴴ, ← Matrix.mul_assoc U0ᴴ U0, hU0_l, Matrix.one_mul,
                    Matrix.mul_assoc, hU0_l, Matrix.mul_one]
          simp_rw [h1]
          ext i j
          rw [← (bigEndianEquiv N.numKraus n).apply_symm_apply i,
            ← (bigEndianEquiv N.numKraus n).apply_symm_apply j, kronPowerMat_bigEndian]
          simp only [Matrix.diagonal_apply, Equiv.apply_symm_apply, lamN]
          by_cases hij : i = j
          · subst hij; simp [Complex.ofReal_prod]
          · rw [if_neg hij]
            have hex : ∃ m : Fin n, (bigEndianEquiv N.numKraus n).symm i m ≠ (bigEndianEquiv N.numKraus n).symm j m := by
              by_contra hall; push Not at hall
              exact hij ((bigEndianEquiv N.numKraus n).symm.injective (funext hall))
            obtain ⟨m₀, hm₀⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp [hm₀])
        -- Classical testing comparison `(eq:classical)`:
        have hclass_test :
            ∑ i : Fin (N.numKraus ^ n), ∑ j : Fin (N.numKraus ^ n),
              min (lamN i) (lamN j) * ‖(U0nᴴ * U1n) i j‖ ^ 2 ≤
            2 * (((1 - M) * ρE0).trace).re + 2 * ((M * ρE1).trace).re :=
          classical_testing_matrix_bound hlamN_nn hM_H hM_sq hU0n_r hU1n_r hρE0_diag hρE1_diag
        -- Now prove `affinityE g p x ^ n / (4 * √n) ≤ ∑_{i, j} min (lamN i) (lamN j) * ‖(U0nᴴ * U1n) i j‖^2`!
        -- First show `lamE a = 0` for `a.1 ≥ 2` (since `σE0` has rank ≤ 2)!
        have hlamE_zero : ∀ a : Fin N.numKraus, 2 ≤ a.1 → lamE a = 0 := by
          intro a ha
          -- Show `sortedEigvals hE0_H a ≤ 0` by finding a 2-dim subspace `W` where `quadForm σE0 v = 0`!
          -- Specifically, `σE0 = M_cᴴ * M_c` where `M_c : Matrix (Fin 2) (Fin N.numKraus) ℂ`,
          -- so `ker (M_c.mulVecLin)` has `finrank ≥ N.numKraus - 2 = 2`!
          -- Better yet: `σE0` has the same nonzero eigenvalues as `σB0`, wait: `ker (M_c.mulVecLin)` is 5 lines!
          -- Define `M_c r k = ((gadcKraus g p (finCongr hK4 k)).mulVec (phiVec x false)) r`.
          let Mc : Matrix (Fin 2) (Fin N.numKraus) ℂ :=
            Matrix.of fun r k => (N.kraus k).mulVec (phiVec x false) r
          have hσE0_Mc : σE0 = Mcᴴ * Mc := by
            have hreal : ∀ (k : Fin N.numKraus) (r : Fin 2),
                star ((N.kraus k).mulVec (phiVec x false) r) = (N.kraus k).mulVec (phiVec x false) r := by
              intro k r
              fin_cases k <;> fin_cases r <;>
                simp [N, gadcChannel, gadcKraus, gadcE0, gadcE1, gadcE2, gadcE3, phiVec,
                  Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            ext i j
            have hL : σE0 i j = ∑ r : Fin 2,
                (N.kraus i).mulVec (phiVec x false) r * star ((N.kraus j).mulVec (phiVec x false) r) := by
              dsimp only [σE0]
              unfold complementaryChannel QuantumChannel.applyMat phiProj
              simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
                Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul']
              refine Finset.sum_congr rfl fun r _ => ?_
              simp only [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => by ring
            have hR : (Mcᴴ * Mc) i j = ∑ r : Fin 2,
                star ((N.kraus i).mulVec (phiVec x false) r) * (N.kraus j).mulVec (phiVec x false) r := by
              simp [Mc, Matrix.mul_apply, Matrix.conjTranspose_apply]
            rw [hL, hR]
            refine Finset.sum_congr rfl fun r _ => by rw [hreal i r, hreal j r]
          let K := LinearMap.ker (Matrix.mulVecLin Mc)
          have hK_dim : N.numKraus - 2 ≤ Module.finrank ℂ K := by
            dsimp only [K]
            have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Mc)
            have hdom : Module.finrank ℂ (Fin N.numKraus → ℂ) = N.numKraus := by simp
            have hrng : Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin Mc)) ≤ 2 := by
              simpa [Module.finrank_pi] using Submodule.finrank_le (LinearMap.range (Matrix.mulVecLin Mc))
            omega
          -- By `exists_subspace_ge_sortedEigval hE0_H a`, there is `U` of dim `a.1 + 1 ≥ 3` with `quadForm ≥ lamE a * sqNorm`.
          -- `dim U + dim K ≥ 3 + 2 = 5 > 4 = N.numKraus`, so `U ⊓ K` has a nonzero vector `v`!
          obtain ⟨U, hUdim, hUge⟩ := exists_subspace_ge_sortedEigval hE0_H a
          have hinf : 0 < Module.finrank ℂ (U ⊓ K : Submodule ℂ (Fin N.numKraus → ℂ)) := by
            have hadd := Submodule.finrank_sup_add_finrank_inf_eq U K
            have hsup : Module.finrank ℂ (U ⊔ K : Submodule ℂ (Fin N.numKraus → ℂ)) ≤ N.numKraus := by
              simpa [Module.finrank_pi] using Submodule.finrank_le (U ⊔ K)
            omega
          have : Nontrivial (U ⊓ K : Submodule ℂ (Fin N.numKraus → ℂ)) :=
            Module.nontrivial_of_finrank_pos hinf
          obtain ⟨⟨v, hvU, hvK⟩, hvne⟩ := exists_ne (0 : (U ⊓ K : Submodule ℂ (Fin N.numKraus → ℂ)))
          have hv0 : v ≠ 0 := fun h => hvne (Subtype.ext h)
          have hq0 : quadForm σE0 v = 0 := by
            unfold quadForm
            rw [hσE0_Mc, ← Matrix.mulVec_mulVec v Mcᴴ Mc]
            have hMv : Mc.mulVec v = 0 := hvK
            rw [hMv, Matrix.mulVec_zero, dotProduct_zero, Complex.zero_re]
          have hle0 : lamE a ≤ 0 := by
            have h1 := hUge v hvU
            rw [hq0] at h1
            nlinarith [sqNorm_pos_of_ne_zero hv0]
          exact le_antisymm hle0 (hE0_psd.eigenvalues_nonneg _)
        -- Define the symmetric binary law `q : Fin 2 × Fin 2 → ℝ`!
        have h2_le : 2 ≤ N.numKraus := by omega
        let emb2 : Fin 2 → Fin N.numKraus := fun a => ⟨a.1, lt_of_lt_of_le a.2 h2_le⟩
        let O1 : Matrix (Fin N.numKraus) (Fin N.numKraus) ℂ := U0ᴴ * (V0 * U0)
        let q : Fin 2 × Fin 2 → ℝ := fun ⟨a, b⟩ =>
          Real.sqrt (lamE (emb2 a) * lamE (emb2 b)) * ‖O1 (emb2 a) (emb2 b)‖ ^ 2 / affinityE g p x
        -- Verify `O1ᴴ = O1`, so `q (0, 1) = q (1, 0)` and `∑ q = 1`!
        have hO1_H : O1ᴴ = O1 := by
          dsimp only [O1]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, hV0_H, Matrix.mul_assoc]
        have hq_sym : q (0, 1) = q (1, 0) := by
          dsimp only [q]
          have h1 : O1 (emb2 1) (emb2 0) = star (O1 (emb2 0) (emb2 1)) := by
            have := congrFun (congrFun hO1_H (emb2 1)) (emb2 0)
            simpa [Matrix.conjTranspose_apply] using this.symm
          rw [h1, norm_star, mul_comm (lamE (emb2 1))]
        -- Check `∑_{a, b : Fin 2} √(lamE a * lamE b) * ‖O1 a b‖^2 = affinityE g p x`!
        have hsum_AE : ∑ p2 : Fin 2 × Fin 2,
            Real.sqrt (lamE (emb2 p2.1) * lamE (emb2 p2.2)) * ‖O1 (emb2 p2.1) (emb2 p2.2)‖ ^ 2 =
            affinityE g p x := by
          rw [← (env_conjugation_and_affinity hg0 hg1 hp0 hp1 hx0 hx1).2]
          -- Compute `((matSqrt hE0_psd * matSqrt hE1_psd).trace).re` in the eigenbases `U0` and `V0 * U0`!
          let Ds : Matrix (Fin N.numKraus) (Fin N.numKraus) ℂ :=
            Matrix.diagonal (fun a => ((Real.sqrt (lamE a) : ℝ) : ℂ))
          have hDs_sq : Ds * Ds = Matrix.diagonal (fun a => (lamE a : ℂ)) := by
            dsimp only [Ds]; rw [Matrix.diagonal_mul_diagonal]
            congr 1; funext a; exact_mod_cast Real.mul_self_sqrt (hE0_psd.eigenvalues_nonneg _)
          have hsqE0_eq : matSqrt hE0_psd = U0 * Ds * U0ᴴ := by
            symm; refine matSqrt_unique hE0_psd
              ((Matrix.PosSemidef.diagonal fun a => Complex.zero_le_real.mpr (Real.sqrt_nonneg _)).mul_mul_conjTranspose_same U0) ?_
            calc U0 * Ds * U0ᴴ * (U0 * Ds * U0ᴴ)
                = U0 * (Ds * (U0ᴴ * U0) * Ds) * U0ᴴ := by simp only [Matrix.mul_assoc]
              _ = U0 * (Ds * Ds) * U0ᴴ := by rw [hU0_l, Matrix.mul_one]
              _ = σE0 := by rw [hDs_sq, hE0_spec]
          have hsqE1_eq : matSqrt hE1_psd = (V0 * U0) * Ds * (V0 * U0)ᴴ := by
            symm; refine matSqrt_unique hE1_psd
              ((Matrix.PosSemidef.diagonal fun a => Complex.zero_le_real.mpr (Real.sqrt_nonneg _)).mul_mul_conjTranspose_same (V0 * U0)) ?_
            have h1 : (V0 * U0)ᴴ * (V0 * U0) = 1 := by
              rw [Matrix.conjTranspose_mul, hV0_H, Matrix.mul_assoc, ← Matrix.mul_assoc V0 V0, hV0_sq, Matrix.one_mul, hU0_l]
            calc (V0 * U0) * Ds * (V0 * U0)ᴴ * ((V0 * U0) * Ds * (V0 * U0)ᴴ)
                = (V0 * U0) * (Ds * ((V0 * U0)ᴴ * (V0 * U0)) * Ds) * (V0 * U0)ᴴ := by
                    simp only [Matrix.mul_assoc]
              _ = (V0 * U0) * (Ds * Ds) * (V0 * U0)ᴴ := by rw [h1, Matrix.mul_one]
              _ = σE1 := by
                  rw [hDs_sq, hE1_conj, hE0_spec, Matrix.conjTranspose_mul, hV0_H]
                  simp only [Matrix.mul_assoc]
          have htr_all : ((matSqrt hE0_psd * matSqrt hE1_psd).trace).re =
              ∑ a : Fin N.numKraus, ∑ b : Fin N.numKraus,
                Real.sqrt (lamE a * lamE b) * ‖O1 a b‖ ^ 2 := by
            rw [hsqE0_eq, hsqE1_eq]
            have hcyc : (U0 * Ds * U0ᴴ * ((V0 * U0) * Ds * (V0 * U0)ᴴ)).trace =
                (Ds * O1 * Ds * O1ᴴ).trace := by
              have hO1_ct : O1ᴴ = (V0 * U0)ᴴ * U0 := by
                dsimp only [O1]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
              rw [hO1_ct]; dsimp only [O1]
              calc (U0 * Ds * U0ᴴ * ((V0 * U0) * Ds * (V0 * U0)ᴴ)).trace
                  = (U0 * (Ds * U0ᴴ * (V0 * U0) * Ds * (V0 * U0)ᴴ)).trace := by
                      simp only [Matrix.mul_assoc]
                _ = (Ds * U0ᴴ * (V0 * U0) * Ds * (V0 * U0)ᴴ * U0).trace :=
                      Matrix.trace_mul_comm _ _
                _ = _ := by simp only [Matrix.mul_assoc]
            rw [hcyc]
            simp only [Ds, Matrix.trace, Matrix.diag, Complex.re_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Matrix.mul_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
            have hnv : O1 a b * star (O1 a b) = ((‖O1 a b‖ : ℂ) ^ 2) := by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
            have hsq : Real.sqrt (lamE a) * Real.sqrt (lamE b) = Real.sqrt (lamE a * lamE b) :=
              (Real.sqrt_mul (hE0_psd.eigenvalues_nonneg _) _).symm
            have h1 : ((Real.sqrt (lamE a) : ℝ) : ℂ) * O1 a b *
                ((Real.sqrt (lamE b) : ℝ) : ℂ) * star (O1 a b) =
                ((Real.sqrt (lamE a * lamE b) * ‖O1 a b‖ ^ 2 : ℝ) : ℂ) := by
              rw [← hsq]; push_cast; rw [← hnv]; ring
            rw [h1, Complex.ofReal_re]
          trans ((matSqrt hE0_psd * matSqrt hE1_psd).trace).re
          swap; · rfl
          rw [htr_all, Fintype.sum_prod_type]
          -- Restrict `Fin N.numKraus` sums to `emb2` since `lamE a = 0` for `a.1 ≥ 2`!
          have hdrop : ∀ f : Fin N.numKraus → ℝ, (∀ a, 2 ≤ a.1 → f a = 0) →
              ∑ a : Fin N.numKraus, f a = ∑ a : Fin 2, f (emb2 a) := fun f hf => by
            have hsub : (Finset.univ.image emb2 : Finset (Fin N.numKraus)) ⊆ Finset.univ := Finset.subset_univ _
            rw [← Finset.sum_subset hsub]
            · rw [Finset.sum_image]
              intro a _ b _ hab; exact Fin.ext (congrArg (fun x : Fin N.numKraus => x.1) hab)
            · intro a _ hnot
              apply hf a
              by_contra hlt; push Not at hlt
              exact hnot (Finset.mem_image.mpr ⟨⟨a.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          rw [hdrop _ (fun a ha => Finset.sum_eq_zero fun b _ => by rw [hlamE_zero a ha, zero_mul, Real.sqrt_zero, zero_mul])]
          refine Finset.sum_congr rfl fun a _ =>
            (hdrop (fun b => Real.sqrt (lamE (emb2 a) * lamE b) * ‖O1 (emb2 a) b‖ ^ 2)
              (fun b hb => by rw [hlamE_zero b hb, mul_zero, Real.sqrt_zero, zero_mul])).symm
        have hq_sum : ∑ p2 : Fin 2 × Fin 2, q p2 = 1 := by
          dsimp only [q]; rw [← Finset.sum_div, hsum_AE, div_self hAE_pos.ne']
        have hq_nn : ∀ p2 : Fin 2 × Fin 2, 0 ≤ q p2 := fun p2 =>
          div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) hAE_pos.le
        have hα0 : 0 ≤ 2 * q (0, 1) := by linarith [hq_nn (0, 1)]
        have hα1 : 2 * q (0, 1) ≤ 1 := by
          rw [Fintype.sum_prod_type] at hq_sum; simp_rw [Fin.sum_univ_two] at hq_sum
          linarith [hq_nn (0, 0), hq_nn (1, 1), hq_sym]
        -- Lower bound `∑_{i, j} min (lamN i) (lamN j) * ‖(U0nᴴ * U1n) i j‖^2` by the zero-sum event!
        let Zset : Finset (Fin n → Fin 2 × Fin 2) :=
          Finset.univ.filter fun k => (∑ m : Fin n, (((k m).1.1 : ℤ) - ((k m).2.1 : ℤ))) = 0
        let embPair : (Fin n → Fin 2 × Fin 2) → Fin (N.numKraus ^ n) × Fin (N.numKraus ^ n) :=
          fun k => (bigEndianEquiv N.numKraus n (fun m => emb2 (k m).1),
            bigEndianEquiv N.numKraus n (fun m => emb2 (k m).2))
        have hembPair_inj : Function.Injective embPair := by
          intro k₁ k₂ h
          have h1 := (bigEndianEquiv N.numKraus n).injective (congrArg Prod.fst h)
          have h2 := (bigEndianEquiv N.numKraus n).injective (congrArg Prod.snd h)
          funext m
          exact Prod.ext (Fin.ext (congrArg (fun x : Fin N.numKraus => x.1) (congrFun h1 m)))
            (Fin.ext (congrArg (fun x : Fin N.numKraus => x.1) (congrFun h2 m)))
        have hO_prod : ∀ k : Fin n → Fin 2 × Fin 2,
            ‖(U0nᴴ * U1n) (embPair k).1 (embPair k).2‖ ^ 2 =
            ∏ m : Fin n, ‖O1 (emb2 (k m).1) (emb2 (k m).2)‖ ^ 2 := fun k => by
          dsimp only [U0n, U1n, embPair]
          rw [kronPowerMat_conjTranspose, kronPowerMat_mul, kronPowerMat_bigEndian, norm_prod,
            Finset.prod_pow]
        have hzero_lam_eq : ∀ k ∈ Zset, lamN (embPair k).1 = lamN (embPair k).2 := by
          intro k hk
          have hsum0 : ∑ m : Fin n, (((k m).1.1 : ℤ) - ((k m).2.1 : ℤ)) = 0 :=
            (Finset.mem_filter.mp hk).2
          -- Count how many `m` have `(k m).1 = 1` vs `(k m).2 = 1`: they are equal!
          have hcnt : (Finset.univ.filter fun m : Fin n => (k m).1 = 1).card =
              (Finset.univ.filter fun m : Fin n => (k m).2 = 1).card := by
            have h1 : ∀ f : Fin n → Fin 2,
                (∑ m : Fin n, ((f m).1 : ℤ)) = ((Finset.univ.filter fun m => f m = 1).card : ℤ) := fun f => by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m => f m = 1)]
              have hA : ∑ m ∈ Finset.univ.filter (fun m => f m = 1), ((f m).1 : ℤ) =
                  ((Finset.univ.filter fun m => f m = 1).card : ℤ) := by
                trans ∑ _m ∈ Finset.univ.filter (fun m => f m = 1), (1 : ℤ)
                · refine Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.mp hm).2]; rfl
                · simp
              have hB : ∑ m ∈ Finset.univ.filter (fun m => ¬ f m = 1), ((f m).1 : ℤ) = 0 :=
                Finset.sum_eq_zero fun m hm => by
                  have hne : f m ≠ 1 := (Finset.mem_filter.mp hm).2
                  have h0 : f m = 0 := Fin.ext (by have := (f m).2; have : (f m).1 ≠ 1 := fun h => hne (Fin.ext h); omega)
                  rw [h0]; rfl
              rw [hA, hB, add_zero]
            rw [Finset.sum_sub_distrib, h1 (fun m => (k m).1), h1 (fun m => (k m).2)] at hsum0
            exact Int.ofNat.inj (sub_eq_zero.mp hsum0)
          -- Hence `∏_m lamE (emb2 (k m).1) = lamE (emb2 1)^c * lamE (emb2 0)^(n - c) = ∏_m lamE (emb2 (k m).2)`!
          have hprod_cnt : ∀ f : Fin n → Fin 2,
              ∏ m : Fin n, lamE (emb2 (f m)) =
              lamE (emb2 1) ^ (Finset.univ.filter fun m => f m = 1).card *
              lamE (emb2 0) ^ (n - (Finset.univ.filter fun m => f m = 1).card) := fun f => by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun m => f m = 1)]
            congr 1
            · trans ∏ _m ∈ Finset.univ.filter (fun m => f m = 1), lamE (emb2 1)
              · exact Finset.prod_congr rfl fun m hm => by rw [(Finset.mem_filter.mp hm).2]
              · exact Finset.prod_const _
            · trans ∏ _m ∈ Finset.univ.filter (fun m => ¬ f m = 1), lamE (emb2 0)
              · refine Finset.prod_congr rfl fun m hm => ?_
                have hne : f m ≠ 1 := (Finset.mem_filter.mp hm).2
                have h0 : f m = 0 := Fin.ext (by have := (f m).2; have : (f m).1 ≠ 1 := fun h => hne (Fin.ext h); omega)
                rw [h0]
              · rw [Finset.prod_const]
                congr 1
                have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun m => f m = 1)
                simp only [Finset.card_univ, Fintype.card_fin] at hadd
                omega
          dsimp only [lamN, embPair]
          simp only [Equiv.symm_apply_apply]
          rw [hprod_cnt (fun m => (k m).1), hprod_cnt (fun m => (k m).2), hcnt]
        have hzero_term : ∀ k ∈ Zset,
            min (lamN (embPair k).1) (lamN (embPair k).2) * ‖(U0nᴴ * U1n) (embPair k).1 (embPair k).2‖ ^ 2 =
            affinityE g p x ^ n * ∏ m : Fin n, q (k m) := by
          intro k hk
          have heq := hzero_lam_eq k hk
          rw [heq, min_self, hO_prod k]
          have hsqrt_eq : lamN (embPair k).2 = ∏ m : Fin n, Real.sqrt (lamE (emb2 (k m).1) * lamE (emb2 (k m).2)) := by
            have h1 : lamN (embPair k).2 ^ 2 = (∏ m : Fin n, Real.sqrt (lamE (emb2 (k m).1) * lamE (emb2 (k m).2))) ^ 2 := by
              rw [sq]; conv_lhs => arg 1; rw [← heq]
              rw [← Finset.prod_pow]
              conv_lhs => dsimp only [lamN, embPair]; simp only [Equiv.symm_apply_apply]
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun m _ => ?_
              exact (Real.sq_sqrt (mul_nonneg (hE0_psd.eigenvalues_nonneg _) (hE0_psd.eigenvalues_nonneg _))).symm
            have hnn1 : 0 ≤ lamN (embPair k).2 := hlamN_nn _
            have hnn2 : 0 ≤ ∏ m : Fin n, Real.sqrt (lamE (emb2 (k m).1) * lamE (emb2 (k m).2)) :=
              Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
            nlinarith
          rw [hsqrt_eq, ← Finset.prod_mul_distrib]
          dsimp only [q]
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            mul_div_cancel₀ _ (pow_pos hAE_pos n).ne']
        have htest_lb : affinityE g p x ^ n / (4 * Real.sqrt n) ≤
            ∑ i : Fin (N.numKraus ^ n), ∑ j : Fin (N.numKraus ^ n),
              min (lamN i) (lamN j) * ‖(U0nᴴ * U1n) i j‖ ^ 2 := by
          have hsub : Zset.image embPair ⊆ Finset.univ := Finset.subset_univ _
          have hsum_sub : ∑ k ∈ Zset,
                min (lamN (embPair k).1) (lamN (embPair k).2) * ‖(U0nᴴ * U1n) (embPair k).1 (embPair k).2‖ ^ 2 ≤
              ∑ i : Fin (N.numKraus ^ n), ∑ j : Fin (N.numKraus ^ n),
                min (lamN i) (lamN j) * ‖(U0nᴴ * U1n) i j‖ ^ 2 := by
            rw [← Fintype.sum_prod_type']
            rw [← Finset.sum_image (f := fun p : Fin (N.numKraus ^ n) × Fin (N.numKraus ^ n) =>
              min (lamN p.1) (lamN p.2) * ‖(U0nᴴ * U1n) p.1 p.2‖ ^ 2) (fun a _ b _ h => hembPair_inj h)]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
              mul_nonneg (le_min (hlamN_nn p.1) (hlamN_nn p.2)) (sq_nonneg _)
          have hZ_eq : ∑ k ∈ Zset,
                min (lamN (embPair k).1) (lamN (embPair k).2) * ‖(U0nᴴ * U1n) (embPair k).1 (embPair k).2‖ ^ 2 =
              affinityE g p x ^ n * ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, (1 - (2 * q (0, 1)) * (1 - Real.cos θ)) ^ n) := by
            rw [Finset.sum_congr rfl hzero_term, ← Finset.mul_sum, fourier_zero_sum_identity n q hq_sym hq_sum]
          have ⟨hfour1, hfour2⟩ := even_fourier_zero_sum_lower_bound hn_pos hn_even hα0 hα1
          have hmul := mul_le_mul_of_nonneg_left (hfour1.le.trans hfour2) (pow_nonneg hAE_pos.le n)
          rw [mul_one_div] at hmul
          linarith
        have hmin22 : -Real.log T.trace.re ≤
            Real.log 2 + 1 / 2 * (Real.log 2 * matEntropy ρE0 + Real.log 2 * matEntropy ρE1) -
              Real.log 2 * matEntropy σEavg := hmin.2.2
        have hdiv : affinityE g p x ^ n / (16 * Real.sqrt n) =
            (1 / 4) * (affinityE g p x ^ n / (4 * Real.sqrt n)) := by ring
        linarith [hmin.2.1, hmin22, he_eq, hclass_test, htest_lb, hdiv]
    linarith [hIc_split, hB_bound, hE_bound]
  refine ⟨hrep, ?_⟩
  -- Part 2: `2 h < (1 - 2 g) √(a (1 - a)) → 0 < Qcap g p`!
  intro hg_half hcrit
  obtain ⟨x, hx0, hx1, _, _, n, hn_pos, hn_even, hpos⟩ :=
    exists_positive_repetition_witness hg0 hg_half hp0 hp1 hcrit
  have hIc_pos : 0 < Real.log 2 * coherentInfoN (gadcCh g p) n (repState n x hx0.le hx1.le) :=
    lt_of_lt_of_le hpos (hrep hx0 hx1 hn_pos hn_even)
  have hQn_pos : 0 < Qn n g p := by
    unfold Qn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hle := le_coherentInfoRegN (gadcCh g p) hn_pos (repState n x hx0.le hx1.le)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmul : Real.log 2 * (coherentInfoN (gadcCh g p) n (repState n x hx0.le hx1.le) / (n : ℝ)) ≤
        Real.log 2 * coherentInfoRegN (gadcCh g p) n := mul_le_mul_of_nonneg_left hle hlog2.le
    have hpos' : 0 < Real.log 2 * (coherentInfoN (gadcCh g p) n (repState n x hx0.le hx1.le) / (n : ℝ)) := by
      rw [← mul_div_assoc]; exact div_pos hIc_pos hn'
    linarith
  exact lt_of_lt_of_le hQn_pos (Qn_le_Qcap hn_pos g p)

end InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem3Full
