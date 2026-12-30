import InfoTheory.PaperProofs.PauliHashingGapSupport.Basic

/-!
# Cited External Published Theorems and Concrete Matrix Primitives

Packages the three published external theorems explicitly cited in `paper/pauli-hashing-gap/main.tex`
as clean, non-vacuous Lean `Prop` structures, together with proved non-vacuity witnesses:

1. **Frenkel (2023, *Quantum* 7, 1102, Theorem 6)** (`FrenkelDivIntegral`):
   integral representation of Umegaki relative entropy `D(V ‖ W)` via `F_±(t) = Tr((±(V-W) - tW)_+)`.
2. **Data Processing Inequality for Partial Trace** (`PartialTraceDPI`, e.g., Frenkel 2023):
   monotonicity of `relEntropyNat` under `partialTraceA` and `partialTraceB`.
3. **Junge, Renner, Sutter, Wilde, and Winter (2018, *Ann. Henri Poincaré* 19, 2955–2978, Theorem 2.1)**
   (`JungeRecoveryIneq`): universal recovery inequality bounding `D(ρ ‖ σ) - D(N(ρ) ‖ N(σ))`
   below by `-2 ln F(ρ, (T_t ⊗ id)(ρ))` averaged over the rotated Petz recovery maps.
-/

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory intervalIntegral InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Concrete matrix primitives: positive-part trace, eigenbasis forms, and fidelity -/

/-- Positive-part trace `Tr(A_+) = ∑_i max(λ_i(A), 0)` of a Hermitian matrix `A`. -/
def posPartTrace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ := by
  classical
  exact if hA : A.IsHermitian then
    ∑ i : Fin d, max (hA.eigenvalues i) 0
  else 0

theorem posPartTrace_eq_sum {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    posPartTrace A = ∑ i : Fin d, max (hA.eigenvalues i) 0 := by
  unfold posPartTrace; exact dite_eq_left hA

theorem posPartTrace_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ posPartTrace A := by
  unfold posPartTrace
  split_ifs with hA
  · exact Finset.sum_nonneg fun i _ => le_max_right _ _
  · exact le_rfl

theorem posPartTrace_eq_zero_of_neg_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hneg : (-A).PosSemidef) : posPartTrace A = 0 := by
  have hA : A.IsHermitian := by
    have h := hneg.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_neg] at h
    exact neg_inj.mp h
  rw [posPartTrace_eq_sum hA]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hle : hA.eigenvalues i ≤ 0 := by
    let v : Fin d → ℂ := fun j => (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) j i
    have hU'U : (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *
        (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have := congrFun (congrFun hU'U i) i
      simpa [v, Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply] using this
    have hAv : A.mulVec v = (hA.eigenvalues i : ℂ) • v := by
      have h := hA.mulVec_eigenvectorBasis i
      simpa [v, Matrix.IsHermitian.eigenvectorUnitary_apply] using h
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hneg).2 v
    rw [Matrix.neg_mulVec, dotProduct_neg, hAv, dotProduct_smul, hv_norm, smul_eq_mul, mul_one] at hpsd
    have hre := (Complex.le_def.mp hpsd).1
    simp only [Complex.zero_re, Complex.neg_re, Complex.ofReal_re] at hre
    linarith
  exact max_eq_right hle

/-- Eigenbasis BKM quadratic form `H_W(J)` for Hermitian `W > 0`. -/
def bkmFormMat {d : ℕ} (W J : Matrix (Fin d) (Fin d) ℂ) : ℝ := by
  classical
  exact if hW : W.IsHermitian then
    let U : Matrix (Fin d) (Fin d) ℂ := hW.eigenvectorUnitary
    bkmForm hW.eigenvalues (Uᴴ * J * U)
  else 0

/-- Eigenbasis arithmetic-mean quadratic form `T_W(J)` for Hermitian `W > 0`. -/
def arithFormMat {d : ℕ} (W J : Matrix (Fin d) (Fin d) ℂ) : ℝ := by
  classical
  exact if hW : W.IsHermitian then
    let U : Matrix (Fin d) (Fin d) ℂ := hW.eigenvectorUnitary
    arithForm hW.eigenvalues (Uᴴ * J * U)
  else 0

/-- Positive-semidefinite matrix square root `√A` defined in the eigenbasis of `A`. -/
def matSqrt {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ := by
  classical
  exact if hA : A.IsHermitian then
    let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
    U * Matrix.diagonal (fun i => ((Real.sqrt (max (hA.eigenvalues i) 0) : ℝ) : ℂ)) * Uᴴ
  else 0

/-- Root fidelity `F(ω, ν) = ‖√ω √ν‖₁ = ∑_i √(max(λ_i(√ω ν √ω), 0))` (Uhlmann fidelity). -/
def rootFidelity {d : ℕ} (ω ν : Matrix (Fin d) (Fin d) ℂ) : ℝ := by
  classical
  let M := matSqrt ω * ν * matSqrt ω
  exact if hM : M.IsHermitian then
    ∑ i : Fin d, Real.sqrt (max (hM.eigenvalues i) 0)
  else 0

/-- Purified distance `P(ω, ν) = √(max(1 - F(ω, ν)^2, 0))` (Tomamichel–Colbeck–Renner 2010). -/
def purifiedDist {d : ℕ} (ω ν : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Real.sqrt (max (1 - rootFidelity ω ν ^ 2) 0)

theorem relEntropyNat_self {d : ℕ} {W : Matrix (Fin d) (Fin d) ℂ} (hW : W.PosDef) :
    relEntropyNat W W = 0 := by
  have hH : W.IsHermitian := hW.isHermitian
  have hpos : ∀ i, 0 < hH.eigenvalues i := hW.eigenvalues_pos
  unfold relEntropyNat
  rw [dite_eq_left hH, vnEntropyNat_eq_sum_eigenvalues hH (fun i => (hpos i).le)]
  have hdiag : ∀ i : Fin d,
      (((hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ * W *
        (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) i i).re = hH.eigenvalues i := by
    intro i
    let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
    have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    have hspec : W = U * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * Uᴴ := by
      have h := hH.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using h
    have hconj : Uᴴ * W * U = Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) := by
      calc Uᴴ * W * U
          = Uᴴ * (U * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * Uᴴ) * U := by
            conv_lhs => rw [hspec]
        _ = (Uᴴ * U) * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * (Uᴴ * U) := by
            simp [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) := by rw [hU'U]; simp
    rw [show (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ * W *
      (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = Uᴴ * W * U from rfl, hconj]
    simp
  simp_rw [hdiag]
  rw [Finset.sum_neg_distrib]
  ring

/-! ### 1. Cited: Frenkel (2023), Theorem 6 — Integral Representation of Relative Entropy -/

/-- Instance of Frenkel (2023, *Quantum* 7, 1102, Theorem 6) at a pair `(V, W)`. -/
structure FrenkelDivIntegralAt {d : ℕ} (V W : Matrix (Fin d) (Fin d) ℂ) : Prop where
  int_D_pos :
    IntervalIntegrable (fun t : ℝ => posPartTrace ((V - W) - (t : ℂ) • W) / (1 + t)) volume 0 3
  int_D_neg :
    IntervalIntegrable (fun t : ℝ => posPartTrace ((W - V) - (t : ℂ) • W) / (1 - t)) volume 0 1
  D_eq :
    relEntropyNat V W =
      (∫ t in (0 : ℝ)..3, posPartTrace ((V - W) - (t : ℂ) • W) / (1 + t)) +
      (∫ t in (0 : ℝ)..1, posPartTrace ((W - V) - (t : ℂ) • W) / (1 - t))

/-- Non-vacuity witness for `FrenkelDivIntegralAt`: holds unconditionally whenever `V = W > 0`. -/
theorem frenkelDivIntegralAt_self {d : ℕ} {W : Matrix (Fin d) (Fin d) ℂ} (hW : W.PosDef) :
    FrenkelDivIntegralAt W W := by
  have hzero : ∀ t : ℝ, 0 ≤ t → posPartTrace ((W - W) - (t : ℂ) • W) = 0 := by
    intro t ht
    rw [sub_self, zero_sub]
    apply posPartTrace_eq_zero_of_neg_posSemidef
    rw [neg_neg]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        hW.isHermitian.eq]
    · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have htC : (0 : ℂ) ≤ (t : ℂ) := by rw [Complex.le_def]; exact ⟨ht, rfl⟩
      exact mul_nonneg htC ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hW.posSemidef).2 x)
  refine ⟨?_, ?_, ?_⟩
  · have hcongr : Set.EqOn (fun t : ℝ => posPartTrace ((W - W) - (t : ℂ) • W) / (1 + t))
        (fun _ => (0 : ℝ)) (Set.uIoc 0 3) := by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 3)] at ht
      dsimp only; rw [hzero t ht.1.le, zero_div]
    exact (intervalIntegrable_const (c := (0 : ℝ))).congr hcongr.symm
  · have hcongr : Set.EqOn (fun t : ℝ => posPartTrace ((W - W) - (t : ℂ) • W) / (1 - t))
        (fun _ => (0 : ℝ)) (Set.uIoc 0 1) := by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      dsimp only; rw [hzero t ht.1.le, zero_div]
    exact (intervalIntegrable_const (c := (0 : ℝ))).congr hcongr.symm
  · rw [relEntropyNat_self hW]
    have h1 : (∫ t in (0 : ℝ)..3, posPartTrace ((W - W) - (t : ℂ) • W) / (1 + t)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)] at ht
        dsimp only; rw [hzero t ht.1, zero_div]
    have h2 : (∫ t in (0 : ℝ)..1, posPartTrace ((W - W) - (t : ℂ) • W) / (1 - t)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        dsimp only; rw [hzero t ht.1, zero_div]
    rw [h1, h2, add_zero]

/-- **Cited Theorem (Frenkel 2023, Theorem 6)**: for any density-matrix pair `(V, W)` with
`W > 0`, `Tr V = Tr W`, and `V ≤ 4 W`, the Frenkel integral formula holds. -/
def FrenkelDivIntegral : Prop :=
  ∀ {d : ℕ} (V W : Matrix (Fin d) (Fin d) ℂ),
    V.PosSemidef → W.PosDef → V.trace = W.trace → ((4 : ℂ) • W - V).PosSemidef →
    FrenkelDivIntegralAt V W

/-! ### 2. Cited: Data Processing Inequality for Partial Trace -/

/-- Instance of partial-trace data processing at a bipartite pair `(ρ, σ)`. -/
structure PartialTraceDPIAt {dA dB : ℕ} (ρ σ : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) : Prop where
  le_partialTraceA : relEntropyNat (partialTraceA ρ) (partialTraceA σ) ≤ relEntropyNat ρ σ
  le_partialTraceB : relEntropyNat (partialTraceB ρ) (partialTraceB σ) ≤ relEntropyNat ρ σ

/-- Non-vacuity witness for `PartialTraceDPIAt`: holds unconditionally whenever `ρ = σ > 0`. -/
theorem partialTraceDPIAt_self {dA dB : ℕ} {σ : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ}
    (hσ : σ.PosDef) (hA : (partialTraceA σ).PosDef) (hB : (partialTraceB σ).PosDef) :
    PartialTraceDPIAt σ σ :=
  ⟨by rw [relEntropyNat_self hA, relEntropyNat_self hσ],
   by rw [relEntropyNat_self hB, relEntropyNat_self hσ]⟩

/-- **Cited Theorem (Monotonicity of Relative Entropy under Partial Trace)**:
for any bipartite states `ρ, σ` with `σ` positive definite on `supp(ρ)` (in particular `σ > 0`
or `supp(ρ) ⊆ supp(σ)`), discarding either subsystem cannot increase `relEntropyNat`. -/
def PartialTraceDPI : Prop :=
  ∀ {dA dB : ℕ} (ρ σ : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ),
    ρ.PosSemidef → σ.PosSemidef → ρ.trace = 1 → σ.trace = 1 →
    (∀ hσ : σ.IsHermitian, ∀ i, hσ.eigenvalues i = 0 →
      (((hσ.eigenvectorUnitary : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ)ᴴ * ρ *
        (hσ.eigenvectorUnitary : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ)) i i).re = 0) →
    PartialTraceDPIAt ρ σ

/-! ### 3. Cited: Junge et al. (2018), Theorem 2.1 — Universal Recovery Inequality -/

/-- Bipartite extension `(B ⊗ id_m)(ρ)` of a qubit Pauli channel `pauliB p`. -/
def pauliBExt (p : Fin 4 → ℝ) (m : ℕ) (ρ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  ∑ i : Fin 4, (p i : ℂ) •
    (kronMat (pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ) * ρ *
     kronMat (pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ))

/-- Bipartite extension `(E ⊗ id_m)(ρ)` of the complementary channel `pauliE p` on `4 * m`. -/
def pauliEExt (p : Fin 4 → ℝ) (m : ℕ) (ρ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    Matrix (Fin (4 * m)) (Fin (4 * m)) ℂ :=
  Matrix.of fun r c =>
    let i : Fin 4 := ⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩
    let j : Fin 4 := ⟨c.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩
    let a : Fin m := ⟨r.1 % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro hm; subst hm; exact Fin.elim0 r))⟩
    let b : Fin m := ⟨c.1 % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro hm; subst hm; exact Fin.elim0 c))⟩
    ((Real.sqrt (p i * p j) : ℝ) : ℂ) *
      ∑ u : Fin 2, ∑ v : Fin 2,
        (pauliMat j * pauliMat i) u v *
          ρ ⟨v.1 * m + a.1, by nlinarith [v.2, a.2]⟩
            ⟨u.1 * m + b.1, by nlinarith [u.2, b.2]⟩

/-- Rotated Petz recovery composite channel `T_t` for BB84 with parameter `q` and angle `t`:
independent bit and phase flips with probability `u(t) = (1 - 2 √(q(1-q)) cos(t ln((1-q)/q))) / 2`. -/
def rotatedPetzBB84Law (q t : ℝ) : Fin 4 → ℝ :=
  let u := (1 - 2 * Real.sqrt (q * (1 - q)) * Real.cos (t * Real.log ((1 - q) / q))) / 2
  bb84Law u

/-- Instance of Junge et al. (2018, *Ann. Henri Poincaré* 19, 2955–2978, Theorem 2.1) for BB84
at a bipartite state `ρ` with marginal `σ = partialTraceA ρ`: there exists a rotation parameter
`t ∈ ℝ` (from the probability average with density `β_0(t)`) such that
`D(ρ ‖ π ⊗ σ) - D((E ⊗ id)(ρ) ‖ E(π) ⊗ σ) ≥ -2 ln F(ρ, (T_t ⊗ id)(ρ))`. -/
def JungeRecoveryAt (q : ℝ) {m : ℕ} (ρ : DensityMatrix (2 * m)) : Prop :=
  let σ := partialTraceA ρ.mat
  let p := bb84Law q
  ∃ t : ℝ,
    -2 * Real.log (rootFidelity ρ.mat (pauliBExt (rotatedPetzBB84Law q t) m ρ.mat)) ≤
      relEntropyNat ρ.mat (kronMat maxMixed2 σ) -
      relEntropyNat (pauliEExt p m ρ.mat) (kronMat (Matrix.diagonal (fun i => (p i : ℂ))) σ)

/-- **Cited Theorem (Junge et al. 2018, Theorem 2.1)**: universal recovery inequality for the
complementary BB84 channel `E ⊗ id_m` with reference `π ⊗ σ` (`0 < q < 1/2`, `σ > 0`). -/
def JungeRecoveryIneq : Prop :=
  ∀ {q : ℝ} (_hq0 : 0 < q) (_hq1 : q < 1 / 2) {m : ℕ} (ρ : DensityMatrix (2 * m)),
    (partialTraceA ρ.mat).PosDef → JungeRecoveryAt q ρ

end

end InfoTheory.PaperProofs.PauliHashingGap
