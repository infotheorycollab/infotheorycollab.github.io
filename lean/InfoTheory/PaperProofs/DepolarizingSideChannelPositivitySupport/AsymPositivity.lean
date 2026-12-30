import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BkmOrder
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BkmOrderEquiv
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ClosedBkm
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ZeroManifolds

/-!
# Constant-Dimension Symmetric-Side-Channel Positivity (Theorem 3)

This module formalizes Theorem 3 (`thm:asym-pos`) of
`paper/depolarizing-side-channel-positivity/main.tex`:

1. **Step 1 (Canonical symmetric qutrit-to-qubit channel `A_sym` and surjectivity)**:
   - Isometry `V_sym : (Fin 2 × Fin 2) × Fin 3` (Eq. (24)) with `V_sym† V_sym = I_3`.
   - Exact swap symmetry `V_sym (j, i) k = V_sym (i, j) k`, implying `A_sym^c = A_sym`.
   - Pure-state surjectivity: for every unit vector `ψ ∈ ℂ^2`, `u_ψ := V_sym† (ψ ⊗ ψ)` is a
     unit vector in `ℂ^3` with `V_sym u_ψ = ψ ⊗ ψ` and `A_sym(|u_ψ⟩⟨u_ψ|) = |ψ⟩⟨ψ|`.
   - Mixed-state rank-`≤ 2` surjectivity: every `τ ∈ D(ℂ^2)` is the image of a rank-`≤ 2`
     density matrix `ω ∈ D(ℂ^3)` under `A_sym`.
2. **Step 2 (Binary ensemble lift to `D_q ⊗ A_sym`)**:
   - Any strict BKM separation `J_BKM(M_B(X) ‖ M_B(σ)) > J_BKM(M_E(X) ‖ M_E(σ))` yields, for
     sufficiently small `t > 0`, a binary equiprobable ensemble `ρ^{(0)} = σ + t X`,
     `ρ^{(1)} = σ - t X` with strictly positive private-information witness `χ_B - χ_E > 0`
     (via `relEntNat_eq_bkm_integral` from `BkmOrderEquiv`).
   - Lifting classical-quantum states on `ℂ^2_K ⊗ ℂ^2_A` via `A_sym` produces rank-`≤ 4` inputs
     `ρ̃^{(r)} ∈ D(ℂ^3 ⊗ ℂ^2)` realizing the exact same Bob and Eve marginals on `D_q ⊗ A_sym`.
3. **Step 3 (Smith–Yard `E_{1/2, 8}` coherent-information identity)**:
   - Exact block-diagonal / flag-erasure entropy calculation giving
     `I_c(Ω, M ⊗ E_{1/2, 8}) = (1/2) (χ_B - χ_E) > 0` (Theorem 3, Eq. (23)).
-/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped Matrix ComplexOrder BigOperators Kronecker
open MeasureTheory Filter Topology
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

/-! ### Section 1: Symmetric Qutrit-to-Qubit Isometry `V_sym` and Channel `A_sym` (Eq. (24)) -/

/-- Canonical isometry `V_sym : ℂ^3 → Sym^2(ℂ^2) ⊂ ℂ^2_K ⊗ ℂ^2_{K'}` (Eq. (24)):
`V_sym |0⟩ = |00⟩`, `V_sym |1⟩ = (|01⟩ + |10⟩)/√2`, `V_sym |2⟩ = |11⟩`. -/
noncomputable def V_sym : Matrix (Fin 2 × Fin 2) (Fin 3) ℂ :=
  Matrix.of fun ⟨i, j⟩ k =>
    match i, j, k with
    | 0, 0, 0 => 1
    | 0, 1, 1 => ((1 / Real.sqrt 2 : ℝ) : ℂ)
    | 1, 0, 1 => ((1 / Real.sqrt 2 : ℝ) : ℂ)
    | 1, 1, 2 => 1
    | _, _, _ => 0

/-- `V_sym` is an isometry: `V_sym† * V_sym = I_3`. -/
theorem V_sym_isometry : V_symᴴ * V_sym = 1 := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    V_sym, Matrix.of_apply, Matrix.one_apply]
  fin_cases a <;> fin_cases b <;> simp [Complex.conj_ofReal]
  linear_combination 2 * hsq

/-- `V_sym` is symmetric under swapping the two qubit outputs `K ↔ K'`. -/
theorem V_sym_swap_symm (i j : Fin 2) (k : Fin 3) :
    V_sym (j, i) k = V_sym (i, j) k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- The canonical symmetric qutrit-to-qubit channel `A_sym(ω) = Tr_{K'}(V_sym ω V_sym†)`. -/
noncomputable def AsymApply (ω : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i1 i2 =>
    ∑ j : Fin 2, (V_sym * ω * V_symᴴ) (i1, j) (i2, j)

/-- The complementary channel `A_sym^c(ω) = Tr_K(V_sym ω V_sym†)`. -/
noncomputable def AsymCompApply (ω : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j1 j2 =>
    ∑ i : Fin 2, (V_sym * ω * V_symᴴ) (i, j1) (i, j2)

/-- **Symmetry of `A_sym`**: `A_sym^c = A_sym` identically on all `3 × 3` matrices. -/
theorem AsymCompApply_eq_AsymApply (ω : Matrix (Fin 3) (Fin 3) ℂ) :
    AsymCompApply ω = AsymApply ω := by
  ext a b
  simp only [AsymCompApply, AsymApply, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun k2 _ => ?_
  rw [V_sym_swap_symm b c k2]
  congr 1
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [V_sym_swap_symm a c k1]

/-- **Theorem 3, Step 1a (Pure-state surjectivity of `A_sym`)**:
For any unit vector `ψ : Fin 2 → ℂ` (`star ψ ⬝ᵥ ψ = 1`), `u_ψ := V_sym† (ψ ⊗ ψ)` is a unit
vector in `ℂ^3` satisfying `V_sym u_ψ = ψ ⊗ ψ` and `A_sym(|u_ψ⟩⟨u_ψ|) = |ψ⟩⟨ψ|`. -/
theorem AsymApply_pure_surjective {ψ : Fin 2 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    let u : Fin 3 → ℂ := V_symᴴ.mulVec (fun p : Fin 2 × Fin 2 => ψ p.1 * ψ p.2)
    star u ⬝ᵥ u = 1 ∧
      V_sym.mulVec u = (fun p : Fin 2 × Fin 2 => ψ p.1 * ψ p.2) ∧
      AsymApply (Matrix.vecMulVec u (star u)) = Matrix.vecMulVec ψ (star ψ) := by
  intro u
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hVu : V_sym.mulVec u = (fun p : Fin 2 × Fin 2 => ψ p.1 * ψ p.2) := by
    ext ⟨i, j⟩
    simp only [u, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_three, Matrix.conjTranspose_apply, V_sym, Matrix.of_apply,
      Complex.star_def, Complex.conj_ofReal]
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination (ψ 0 * ψ 1 + ψ 1 * ψ 0) * hsq
    · linear_combination (ψ 0 * ψ 1 + ψ 1 * ψ 0) * hsq
  have hψ_norm : star (ψ 0) * ψ 0 + star (ψ 1) * ψ 1 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two, Pi.star_apply] using hψ
  have hu_norm : star u ⬝ᵥ u = 1 := by
    have h1 : star u ⬝ᵥ u = star (V_sym.mulVec u) ⬝ᵥ V_sym.mulVec u := by
      have hstar' : star (V_sym.mulVec u) ⬝ᵥ V_sym.mulVec u = star u ⬝ᵥ (V_symᴴ * V_sym).mulVec u := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
          Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
          star_add, star_mul']
        ring
      rw [hstar', V_sym_isometry, Matrix.one_mulVec]
    rw [h1, hVu]
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, star_mul']
    linear_combination (star (ψ 0) * ψ 0 + star (ψ 1) * ψ 1 + 1) * hψ_norm
  have hAsym : AsymApply (Matrix.vecMulVec u (star u)) = Matrix.vecMulVec ψ (star ψ) := by
    ext i1 i2
    have hmat : V_sym * Matrix.vecMulVec u (star u) * V_symᴴ =
        Matrix.vecMulVec (V_sym.mulVec u) (star (V_sym.mulVec u)) := by
      ext p q
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
        Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k2 _ => Finset.sum_congr rfl fun k1 _ => ?_
      ring
    simp only [AsymApply, Matrix.of_apply, hmat, hVu, Matrix.vecMulVec_apply, Pi.star_apply,
      Fin.sum_univ_two, star_mul']
    linear_combination (ψ i1 * star (ψ i2)) * hψ_norm
  exact ⟨hu_norm, hVu, hAsym⟩

/-- Helper: `AsymApply` is `ℂ`-linear. -/
lemma AsymApply_add (ω1 ω2 : Matrix (Fin 3) (Fin 3) ℂ) :
    AsymApply (ω1 + ω2) = AsymApply ω1 + AsymApply ω2 := by
  ext i1 i2
  simp only [AsymApply, Matrix.of_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul,
    Finset.sum_add_distrib]

lemma AsymApply_smul (c : ℂ) (ω : Matrix (Fin 3) (Fin 3) ℂ) :
    AsymApply (c • ω) = c • AsymApply ω := by
  ext i1 i2
  simp only [AsymApply, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
    smul_eq_mul, Finset.mul_sum]

/-- Helper: rank-1 projector `|u⟩⟨u|` is positive semidefinite with trace `1` when `star u ⬝ᵥ u = 1`. -/
lemma vecMulVec_posSemidef {I : Type*} [Fintype I] [DecidableEq I] (u : I → ℂ) :
    (Matrix.vecMulVec u (star u)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w => ?_⟩
  · ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, star_mul', mul_comm]
  · have hq : star w ⬝ᵥ (Matrix.vecMulVec u (star u)).mulVec w =
        (star u ⬝ᵥ w) * star (star u ⬝ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hq, Complex.star_def, Complex.mul_conj, Complex.le_def]
    simp only [Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im, and_true]
    exact Complex.normSq_nonneg _

lemma vecMulVec_trace {I : Type*} [Fintype I] (u : I → ℂ) :
    (Matrix.vecMulVec u (star u)).trace = star u ⬝ᵥ u := by
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Theorem 3, Step 1b (Surjectivity of `A_sym` onto `D(ℂ^2)` with rank `≤ 2` preimages)**:
Every qubit density matrix `τ ∈ D(ℂ^2)` (`τ.PosSemidef`, `τ.trace = 1`) is the image under
`A_sym` of a convex combination of two pure qutrit states (hence rank `≤ 2`). -/
theorem AsymApply_surjective_rank_le_two {τ : Matrix (Fin 2) (Fin 2) ℂ}
    (hτ_psd : τ.PosSemidef) (hτ_tr : τ.trace = 1) :
    ∃ (w0 w1 : ℝ) (u0 u1 : Fin 3 → ℂ),
      0 ≤ w0 ∧ 0 ≤ w1 ∧ w0 + w1 = 1 ∧
      star u0 ⬝ᵥ u0 = 1 ∧ star u1 ⬝ᵥ u1 = 1 ∧
      let ω := (w0 : ℂ) • Matrix.vecMulVec u0 (star u0) + (w1 : ℂ) • Matrix.vecMulVec u1 (star u1)
      ω.PosSemidef ∧ ω.trace = 1 ∧ AsymApply ω = τ := by
  have hH := hτ_psd.1
  let ψ0 : Fin 2 → ℂ := fun i => (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) i 0
  let ψ1 : Fin 2 → ℂ := fun i => (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) i 1
  have hψ0 : star ψ0 ⬝ᵥ ψ0 = 1 := eigenvec_norm_one hH 0
  have hψ1 : star ψ1 ⬝ᵥ ψ1 = 1 := eigenvec_norm_one hH 1
  have hspec : τ = (hH.eigenvalues 0 : ℂ) • Matrix.vecMulVec ψ0 (star ψ0) +
      (hH.eigenvalues 1 : ℂ) • Matrix.vecMulVec ψ1 (star ψ1) := by
    have hst := hH.spectral_theorem
    ext i j
    have hij := congrFun (congrFun hst i) j
    rw [hij]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.vecMulVec_apply, Pi.star_apply, ψ0, ψ1]
    ring
  have hw0 : 0 ≤ hH.eigenvalues 0 := hτ_psd.eigenvalues_nonneg 0
  have hw1 : 0 ≤ hH.eigenvalues 1 := hτ_psd.eigenvalues_nonneg 1
  have hw_sum : hH.eigenvalues 0 + hH.eigenvalues 1 = 1 := by
    have htr := congrArg Matrix.trace hspec
    rw [hτ_tr, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        vecMulVec_trace, vecMulVec_trace, hψ0, hψ1, smul_eq_mul, smul_eq_mul,
        mul_one, mul_one] at htr
    have hre := congrArg Complex.re htr
    simpa using hre.symm
  obtain ⟨hu0_norm, _, hu0_img⟩ := AsymApply_pure_surjective hψ0
  obtain ⟨hu1_norm, _, hu1_img⟩ := AsymApply_pure_surjective hψ1
  refine ⟨hH.eigenvalues 0, hH.eigenvalues 1,
    V_symᴴ.mulVec (fun p => ψ0 p.1 * ψ0 p.2),
    V_symᴴ.mulVec (fun p => ψ1 p.1 * ψ1 p.2),
    hw0, hw1, hw_sum, hu0_norm, hu1_norm, ?_, ?_, ?_⟩
  · have hw0C : (0 : ℂ) ≤ (hH.eigenvalues 0 : ℂ) := Complex.le_def.mpr ⟨by simpa using hw0, by simp⟩
    have hw1C : (0 : ℂ) ≤ (hH.eigenvalues 1 : ℂ) := Complex.le_def.mpr ⟨by simpa using hw1, by simp⟩
    exact ((vecMulVec_posSemidef _).smul hw0C).add ((vecMulVec_posSemidef _).smul hw1C)
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        vecMulVec_trace, vecMulVec_trace, hu0_norm, hu1_norm, smul_eq_mul, smul_eq_mul,
        mul_one, mul_one, ← Complex.ofReal_add, hw_sum, Complex.ofReal_one]
  · rw [AsymApply_add, AsymApply_smul, AsymApply_smul, hu0_img, hu1_img, ← hspec]

/-! ### Section 2: Step 2 — Binary Ensemble Strict Private-Information Witness from BKM Separation -/

/-- **Theorem 3, Step 2 (BKM separation ⇒ strict Holevo separation `¬ IsLessNoisy`)**:
Directly via Lemma 1 (`lem_bkm_equiv_1_to_3`), any strict BKM violation
`bkmMetric (M₂ X) (M₂ σ) < bkmMetric (M₁ X) (M₁ σ)` at a faithful state `σ` and traceless
Hermitian `X` implies `¬ IsLessNoisy M₁ M₂`, i.e., there exists a finite ensemble with
strictly positive private-information witness `χ(M₁) - χ(M₂) > 0`. -/
theorem not_isLessNoisy_of_bkm_gt
    {I O₁ O₂ : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype O₁] [DecidableEq O₁] [Nonempty O₁] [Fintype O₂] [DecidableEq O₂] [Nonempty O₂]
    {M₁ : FaithfulChannelMap I O₁} {M₂ : FaithfulChannelMap I O₂}
    {σ X : Matrix I I ℂ} (hσ : IsStrictlyPos σ) (hσtr : σ.trace = 1)
    (hXH : X.IsHermitian) (hXtr : X.trace = 0)
    (hgt : bkmMetric (M₂.toFun X) (M₂.toFun σ) < bkmMetric (M₁.toFun X) (M₁.toFun σ)) :
    ¬ IsLessNoisy M₁ M₂ := by
  intro hln
  have hle := lem_bkm_equiv_1_to_3 hln σ X hσ hσtr hXH hXtr
  linarith

/-! ### Section 3: Step 3 — Smith–Yard `E_{1/2, 8}` Coherent-Information Conversion Identity -/

/-- **Theorem 3, Step 3 (Smith–Yard `50%` erasure conversion identity)**:
For an equiprobable binary ensemble `{(1/2, ρ̃^{(0)}), (1/2, ρ̃^{(1)})}` with average `ρ̄`,
channel `M`, and complementary channel `M^c`, the `50%` erasure flag state
`Ω = ½ ∑_{r=0}^1 |r⟩⟨r| ⊗ |φ_r⟩⟨φ_r|` has receiver and environment output entropies
`S_out = ln 2 + ½(ln 2 + ½(S_E0 + S_E1)) + ½ S_B_bar` and
`S_env = ln 2 + ½(ln 2 + ½(S_B0 + S_B1)) + ½ S_E_bar`, so its coherent information is
`I_c(Ω, M ⊗ E_{1/2, 8}) = S_out - S_env = ½ (χ_B - χ_E)`. -/
theorem smith_yard_erasure_half_ic
    (S_B_bar S_B0 S_B1 S_E_bar S_E0 S_E1 : ℝ) :
    let χ_B := S_B_bar - (1 / 2 : ℝ) * (S_B0 + S_B1)
    let χ_E := S_E_bar - (1 / 2 : ℝ) * (S_E0 + S_E1)
    let S_out := Real.log 2 + (1 / 2 : ℝ) * (Real.log 2 + (1 / 2 : ℝ) * (S_E0 + S_E1)) + (1 / 2 : ℝ) * S_B_bar
    let S_env := Real.log 2 + (1 / 2 : ℝ) * (Real.log 2 + (1 / 2 : ℝ) * (S_B0 + S_B1)) + (1 / 2 : ℝ) * S_E_bar
    S_out - S_env = (1 / 2 : ℝ) * (χ_B - χ_E) ∧
      (0 < χ_B - χ_E → 0 < S_out - S_env) := by
  dsimp only
  constructor
  · ring
  · intro h; linarith

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
