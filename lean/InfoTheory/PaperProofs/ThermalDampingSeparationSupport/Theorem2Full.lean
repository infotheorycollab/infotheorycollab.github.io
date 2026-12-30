import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.OneUseConverse
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem1Weak
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Lemma1Mixed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Roots

/-!
# Theorem 2 (`thm:one`): One-Use Characterization, Diagonal Optimality & Universal Cutoff `K₀`

Proves Theorem 2 of the paper directly on `Thresholds.Qn 1`, `Thresholds.gammaN 1`,
and `Core.coherentInfoN`:
1. Exact two-binary-law spectral formula: for every 1-qubit mixed state `ρ` with `x = (ρ 1 1).re`,
   `cSq = ‖ρ 0 1‖²`, `r = x(1 - x) - cSq > 0`,
   `Real.log 2 * coherentInfoN (gadcCh g p) 1 ρ = F_entropy D - F_entropy d₁ - F_entropy d₂`.
2. Diagonal attainment of `Q₁(g, p)` and strict diagonal uniqueness whenever `Q₁(g, p) > 0`.
3. Fixed-`K` monotonicity: `Q₁(g_K(p), p)` is nondecreasing in `p ∈ (0, 1/2]`, strictly increases
   from any positive value, and satisfies `Q₁(g_K(p), p) ≤ Q₁(u, 1/2) = max(0, ln 2 - 2 H_b(q))`.
4. Symmetric-bath threshold `γ₁(1/2) = g₀` and `K_cut(1/2) = K₀`.
5. `K_cut(p) = Kparam (gammaN 1 p) p` is continuous and strictly decreasing on `(0, 1/2]`.
6. Universal sharp cutoff: `0 < K ≤ K₀ → Q₁(g_K(p), p) = 0` for all `p ∈ (0, 1/2]`, and for any
   `K > K₀` there exists `p ∈ (0, 1/2]` (namely `p = 1/2`) with `Q₁(g_K(p), p) > 0`.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem2Full

open InfoTheory InfoTheory.Bridge
open InfoTheory.Known.Certificates.QuantumCapacitySingleLetter
open InfoTheory.PaperProofs.QubitUnboundedHorizon
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.ConstantsCert
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.QuantumDpi
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.SpectralTools
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Thresholds
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.OneUseConverse
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem1Weak
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Lemma1Mixed

/-! ### 1. Polynomial-Root Helper & `2 × 2` Entropy Formula -/

/-- If two `Fin k`-indexed real tuples produce the same monic polynomial `∏ (X + C a_i)`,
then their multisets of values are equal. -/
theorem multiset_eq_of_prod_add_eq {k : ℕ} (a b : Fin k → ℝ)
    (heq : ∀ t : ℝ, (∏ i : Fin k, (t + a i)) = ∏ i : Fin k, (t + b i)) :
    (Finset.univ.val.map a : Multiset ℝ) = Finset.univ.val.map b := by
  have hpoly : (∏ i : Fin k, (Polynomial.X + Polynomial.C (a i))) =
      ∏ i : Fin k, (Polynomial.X + Polynomial.C (b i)) := by
    apply Polynomial.funext
    intro t
    simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact heq t
  have hroots_gen : ∀ (s : Finset (Fin k)) (f : Fin k → ℝ),
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).roots = s.val.map f := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hne1 : Polynomial.X - Polynomial.C (f a) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      have hne2 : (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
      rw [Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_sub_C, ih]
      simp [ha]
  have hroots : (∏ i : Fin k, (Polynomial.X + Polynomial.C (a i))).roots =
      Finset.univ.val.map (fun i => -a i) := by
    simpa only [map_neg, sub_neg_eq_add] using hroots_gen Finset.univ (fun i => -a i)
  have hroots_b : (∏ i : Fin k, (Polynomial.X + Polynomial.C (b i))).roots =
      Finset.univ.val.map (fun i => -b i) := by
    simpa only [map_neg, sub_neg_eq_add] using hroots_gen Finset.univ (fun i => -b i)
  have hneg : (Finset.univ.val.map (fun i => -a i) : Multiset ℝ) =
      Finset.univ.val.map (fun i => -b i) := by
    rw [← hroots, ← hroots_b, hpoly]
  have hmap := congrArg (Multiset.map Neg.neg) hneg
  simpa [Multiset.map_map, Function.comp_def] using hmap

/-- For a `2 × 2` PSD matrix `B` with `Tr B = 1` and `det B = (D : ℂ)`,
`Real.log 2 * matEntropy B = F_entropy D`. -/
theorem matEntropy_fin2_eq_F {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.PosSemidef)
    (htr : B.trace = 1) {D : ℝ} (hdet : B.det = (D : ℂ)) :
    Real.log 2 * matEntropy B = F_entropy D := by
  let lam := sortedEigvals hB.isHermitian
  have hsum : lam 0 + lam 1 = 1 := by
    have h := hB.isHermitian.trace_eq_sum_eigenvalues
    rw [htr] at h
    have h1 : ∑ k : Fin 2, hB.isHermitian.eigenvalues k = 1 :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h.symm)
    have h2 : ∑ k : Fin 2, lam k = 1 := by
      simpa [lam, sortedEigvals] using
        (Equiv.sum_comp (sortPerm hB.isHermitian) hB.isHermitian.eigenvalues).trans h1
    simpa [Fin.sum_univ_two] using h2
  have hprod : lam 0 * lam 1 = D := by
    let U : Matrix (Fin 2) (Fin 2) ℂ := hB.isHermitian.eigenvectorUnitary
    have hU_l : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp hB.isHermitian.eigenvectorUnitary.2)
    have hspec : B = U * Matrix.diagonal (fun a => (hB.isHermitian.eigenvalues a : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
        hB.isHermitian.spectral_theorem
    have hdetU : U.det * Uᴴ.det = 1 := by
      rw [mul_comm, ← Matrix.det_mul, hU_l, Matrix.det_one]
    have hdetB : B.det = ∏ a : Fin 2, (hB.isHermitian.eigenvalues a : ℂ) := by
      conv_lhs => rw [hspec]
      rw [Matrix.det_mul, Matrix.det_mul]
      have h1 : U.det * (Matrix.diagonal (fun a => (hB.isHermitian.eigenvalues a : ℂ))).det * Uᴴ.det =
          (U.det * Uᴴ.det) * (Matrix.diagonal (fun a => (hB.isHermitian.eigenvalues a : ℂ))).det := by ring
      rw [h1, hdetU, one_mul, Matrix.det_diagonal]
    rw [hdet] at hdetB
    have hprod_ev : ∏ a : Fin 2, hB.isHermitian.eigenvalues a = D :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_prod] using hdetB.symm)
    have hprod_s : ∏ a : Fin 2, lam a = D := by
      simpa [lam, sortedEigvals] using
        (Equiv.prod_comp (sortPerm hB.isHermitian) hB.isHermitian.eigenvalues).trans hprod_ev
    simpa [Fin.prod_univ_two] using hprod_s
  have hge : lam 1 ≤ lam 0 := sortedEigvals_antitone hB.isHermitian (by decide)
  have hdisc : (lam 0 - lam 1) ^ 2 = 1 - 4 * D := by nlinarith
  have hsq : Real.sqrt (1 - 4 * D) = lam 0 - lam 1 := by
    rw [← hdisc, Real.sqrt_sq (by linarith)]
  have hlam1 : lam 1 = (1 - Real.sqrt (1 - 4 * D)) / 2 := by linarith
  have hlam0 : lam 0 = 1 - lam 1 := by linarith
  have hlam1_nn : 0 ≤ lam 1 := hB.eigenvalues_nonneg _
  have hlam0_nn : 0 ≤ lam 0 := hB.eigenvalues_nonneg _
  rw [log2_mul_matEntropy_eq_sum_negMulLog hB, Fin.sum_univ_two]
  change FiniteBlockOrdering.negMulLog (lam 0) + FiniteBlockOrdering.negMulLog (lam 1) = F_entropy D
  rw [hlam0]
  unfold F_entropy
  rw [← hlam1]
  rcases eq_or_lt_of_le hlam1_nn with h0 | hpos
  · rw [← h0]; simp [FiniteBlockOrdering.negMulLog, hb]
  · rcases eq_or_lt_of_le hlam0_nn with h1 | hpos1
    · have : lam 1 = 1 := by linarith
      rw [this]; simp [FiniteBlockOrdering.negMulLog, hb]
    · rw [hb_of_mem_Ioo hpos (by linarith)]
      unfold FiniteBlockOrdering.negMulLog; ring

/-! ### 2. Spectral Bridge: `I_c(ρ, 𝒜_{g,p}) = F(D) - F(d₁) - F(d₂)` -/

/-- Exact 1-qubit diagonal density matrix `diag(1 - x, x)`. -/
def diagState (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : DensityMatrix 2 where
  mat := !![((1 - x : ℝ) : ℂ), 0; 0, (x : ℂ)]
  posSemidef := by
    have hdiag : (!![((1 - x : ℝ) : ℂ), 0; 0, (x : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![((1 - x : ℝ) : ℂ), (x : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal fun i => by
      fin_cases i
      · exact Complex.zero_le_real.mpr (sub_nonneg.mpr hx1)
      · exact Complex.zero_le_real.mpr hx0
  trace_one := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- For any 1-qubit density matrix `ρ`, its parameters `x = (ρ 1 1).re`, `cSq = ‖ρ 0 1‖²`,
`r = x(1 - x) - cSq` satisfy `0 ≤ x ≤ 1`, `0 ≤ cSq`, `0 ≤ r`, `ρ.mat.det = (r : ℂ)`,
and `ρ` is strictly mixed (`sortedEigvals ρ 0 < 1`) iff `0 < r`. -/
theorem qubit_state_params (ρ : DensityMatrix 2) :
    let x := (ρ.mat 1 1).re
    let cSq := ‖ρ.mat 0 1‖ ^ 2
    let r := x * (1 - x) - cSq
    0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ cSq ∧ 0 ≤ r ∧
    ρ.mat 0 0 = ((1 - x : ℝ) : ℂ) ∧ ρ.mat 1 1 = (x : ℂ) ∧
    ρ.mat 1 0 = star (ρ.mat 0 1) ∧
    ρ.mat.det = (r : ℂ) ∧
    (sortedEigvals ρ.posSemidef.isHermitian ⟨0, by norm_num⟩ < 1 ↔ 0 < r) := by
  intro x cSq r
  have hH := ρ.posSemidef.isHermitian
  have h00_re : ρ.mat 0 0 = ((ρ.mat 0 0).re : ℂ) := by
    have h := congrFun (congrFun hH.eq 0) 0
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    exact Complex.ext rfl (by have := congrArg Complex.im h; simp at this ⊢; linarith)
  have h11_re : ρ.mat 1 1 = (x : ℂ) := by
    have h := congrFun (congrFun hH.eq 1) 1
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    exact Complex.ext rfl (by have := congrArg Complex.im h; simp at this ⊢; linarith)
  have h10 : ρ.mat 1 0 = star (ρ.mat 0 1) := by
    have h := congrFun (congrFun hH.eq 1) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  have htr : (ρ.mat 0 0).re + x = 1 := by
    have h := congrArg Complex.re ρ.trace_one
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two, x] using h
  have h00 : ρ.mat 0 0 = ((1 - x : ℝ) : ℂ) := by
    rw [h00_re]; congr 1; linarith
  have hx0 : 0 ≤ x := by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.posSemidef).2 ![0, 1]
    have hre := (Complex.le_def.mp hq).1
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two, x] using hre
  have hx1 : x ≤ 1 := by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.posSemidef).2 ![1, 0]
    have hre := (Complex.le_def.mp hq).1
    have h00_nn : 0 ≤ (ρ.mat 0 0).re := by
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hre
    linarith
  have hdet : ρ.mat.det = (r : ℂ) := by
    rw [Matrix.det_fin_two, h00, h11_re, h10]
    have hmul : ρ.mat 0 1 * star (ρ.mat 0 1) = (cSq : ℂ) := by
      dsimp only [cSq]; rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
    rw [hmul]; dsimp only [r]; push_cast; ring
  -- `r = lam 0 * lam 1`
  let lam := sortedEigvals hH
  have hsum : lam 0 + lam 1 = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [ρ.trace_one] at h
    have h1 : ∑ k : Fin 2, hH.eigenvalues k = 1 :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h.symm)
    have h2 : ∑ k : Fin 2, lam k = 1 := by
      simpa [lam, sortedEigvals] using (Equiv.sum_comp (sortPerm hH) hH.eigenvalues).trans h1
    simpa [Fin.sum_univ_two] using h2
  have hprod : lam 0 * lam 1 = r := by
    let U : Matrix (Fin 2) (Fin 2) ℂ := hH.eigenvectorUnitary
    have hU_l : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
    have hspec : ρ.mat = U * Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
        hH.spectral_theorem
    have hdetU : U.det * Uᴴ.det = 1 := by
      rw [mul_comm, ← Matrix.det_mul, hU_l, Matrix.det_one]
    have hdetB : ρ.mat.det = ∏ a : Fin 2, (hH.eigenvalues a : ℂ) := by
      conv_lhs => rw [hspec]
      rw [Matrix.det_mul, Matrix.det_mul]
      have h1 : U.det * (Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ))).det * Uᴴ.det =
          (U.det * Uᴴ.det) * (Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ))).det := by ring
      rw [h1, hdetU, one_mul, Matrix.det_diagonal]
    rw [hdet] at hdetB
    have hprod_ev : ∏ a : Fin 2, hH.eigenvalues a = r :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_prod] using hdetB.symm)
    have hprod_s : ∏ a : Fin 2, lam a = r := by
      simpa [lam, sortedEigvals] using (Equiv.prod_comp (sortPerm hH) hH.eigenvalues).trans hprod_ev
    simpa [Fin.prod_univ_two] using hprod_s
  have hlam0_nn : 0 ≤ lam 0 := ρ.posSemidef.eigenvalues_nonneg _
  have hlam1_nn : 0 ≤ lam 1 := ρ.posSemidef.eigenvalues_nonneg _
  have hge : lam 1 ≤ lam 0 := sortedEigvals_antitone hH (by decide)
  have hr0 : 0 ≤ r := by rw [← hprod]; exact mul_nonneg hlam0_nn hlam1_nn
  have hiff : lam 0 < 1 ↔ 0 < r := by
    rw [← hprod]
    constructor
    · intro hlt
      have h1 : 0 < lam 1 := by linarith
      have h0 : 0 < lam 0 := by linarith
      exact mul_pos h0 h1
    · intro hpos
      have h1 : 0 < lam 1 := by nlinarith
      linarith
  exact ⟨hx0, hx1, sq_nonneg _, hr0, h00, h11_re, h10, hdet, hiff⟩

lemma mul_one_sub_le_quarter (u : ℝ) : u * (1 - u) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (2 * u - 1)]

lemma mul_one_sub_strictMono {u v : ℝ} (huv : u < v) (hv : v < 1 / 2) :
    u * (1 - u) < v * (1 - v) := by
  nlinarith

private lemma kronMat_transpose_one_mul_conjTranspose (X : Matrix (Fin 2) (Fin 2) ℂ)
    (J : Matrix (Fin 4) (Fin 4) ℂ) (r₁ b₁ r₂ b₂ : Fin 2) :
    let M : Matrix (Fin 4) (Fin 4) ℂ := kronMat Xᵀ (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (M * J * Mᴴ) (finProdFinEquiv (r₁, b₁)) (finProdFinEquiv (r₂, b₂)) =
      ∑ a₁ : Fin 2, ∑ a₂ : Fin 2,
        X a₁ r₁ * J (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂)) * star (X a₂ r₂) := by
  intro M
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [← (finProdFinEquiv (m := 2) (n := 2)).sum_comp, Fintype.sum_prod_type]
  have h1 : ∀ a₂ c₂ : Fin 2,
      (∑ y : Fin 4, M (finProdFinEquiv (r₁, b₁)) y * J y (finProdFinEquiv (a₂, c₂))) *
        star (M (finProdFinEquiv (r₂, b₂)) (finProdFinEquiv (a₂, c₂))) =
      if c₂ = b₂ then
        (∑ a₁ : Fin 2, X a₁ r₁ * J (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂))) *
          star (X a₂ r₂) else 0 := fun a₂ c₂ => by
    dsimp only [M]
    simp only [kronMat_eq_reindex, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.one_apply]
    by_cases hc : c₂ = b₂
    · subst hc
      simp only [↓reduceIte, mul_one]
      congr 1
      rw [← (finProdFinEquiv (m := 2) (n := 2)).sum_comp, Fintype.sum_prod_type]
      simp only [kronMat_eq_reindex, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.one_apply]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      fin_cases b₁ <;> simp [Fin.sum_univ_two]
    · simp [hc, Ne.symm hc]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ c₂ : Fin 2,
      (∑ a₂ : Fin 2, if c₂ = b₂ then
        (∑ a₁ : Fin 2, X a₁ r₁ * J (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂))) *
          star (X a₂ r₂) else 0) =
      if c₂ = b₂ then ∑ a₂ : Fin 2,
        (∑ a₁ : Fin 2, X a₁ r₁ * J (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂))) *
          star (X a₂ r₂) else 0 := fun c₂ => by
    by_cases hc : c₂ = b₂ <;> simp [hc]
  simp_rw [h2]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]

private lemma two_sqrt_le_add_of_mul_eq {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z)
    (hab : a * b = z) : 2 * Real.sqrt z ≤ a + b := by
  nlinarith [sq_nonneg (a - b), Real.sq_sqrt hz.le, Real.sqrt_nonneg z]

private lemma max_eigval_le_one {d : ℕ} (ρ : DensityMatrix d) (h0 : 0 < d) :
    sortedEigvals ρ.posSemidef.isHermitian ⟨0, h0⟩ ≤ 1 := by
  have htr := ρ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
  rw [ρ.trace_one] at htr
  have h1' : ∑ j, ρ.posSemidef.isHermitian.eigenvalues j = 1 :=
    Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using htr.symm)
  have hsum : ∑ j, sortedEigvals ρ.posSemidef.isHermitian j = 1 := by
    simpa [sortedEigvals] using (Equiv.sum_comp (sortPerm _) _).trans h1'
  exact hsum ▸ Finset.single_le_sum (fun j _ => ρ.posSemidef.eigenvalues_nonneg _) (Finset.mem_univ _)

private lemma coherentInfoN_diagState_zero (N : QuantumChannel 2 2) (h0 : (0 : ℝ) ≤ 0) (h1 : (0 : ℝ) ≤ 1) :
    coherentInfoN N 1 (diagState 0 h0 h1) = 0 := by
  refine coherentInfoN_pure_eq_zero N 1 (diagState 0 h0 h1) (by norm_num) ?_
  have h := (qubit_state_params (diagState 0 h0 h1)).2.2.2.2.2.2.2.2
  have hnot : ¬ sortedEigvals (diagState 0 h0 h1).posSemidef.isHermitian ⟨0, by norm_num⟩ < 1 := by
    rw [h]; simp [diagState]
  exact le_antisymm (max_eigval_le_one (diagState 0 h0 h1) (by norm_num)) (not_lt.mp hnot)

private lemma coherentInfoN_diagState_one (N : QuantumChannel 2 2) (h0 : (0 : ℝ) ≤ 1) (h1 : (1 : ℝ) ≤ 1) :
    coherentInfoN N 1 (diagState 1 h0 h1) = 0 := by
  refine coherentInfoN_pure_eq_zero N 1 (diagState 1 h0 h1) (by norm_num) ?_
  have h := (qubit_state_params (diagState 1 h0 h1)).2.2.2.2.2.2.2.2
  have hnot : ¬ sortedEigvals (diagState 1 h0 h1).posSemidef.isHermitian ⟨0, by norm_num⟩ < 1 := by
    rw [h]; simp [diagState]
  exact le_antisymm (max_eigval_le_one (diagState 1 h0 h1) (by norm_num)) (not_lt.mp hnot)

private lemma kronMat_two_one (A : Matrix (Fin 2) (Fin 2) ℂ) :
    kronMat A (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      !![A 0 0, 0, A 0 1, 0;
         0, A 0 0, 0, A 0 1;
         A 1 0, 0, A 1 1, 0;
         0, A 1 0, 0, A 1 1] := by
  ext i j
  have h0 : finProdFinEquiv.symm (0 : Fin (2 * 2)) = (0, 0) := by decide
  have h1 : finProdFinEquiv.symm (1 : Fin (2 * 2)) = (0, 1) := by decide
  have h2 : finProdFinEquiv.symm (2 : Fin (2 * 2)) = (1, 0) := by decide
  have h3 : finProdFinEquiv.symm (3 : Fin (2 * 2)) = (1, 1) := by decide
  fin_cases i <;> fin_cases j <;>
    simp [kronMat_eq_reindex, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, h0, h1, h2, h3]

private lemma det_fin4_xblock (u v w t s : ℂ) :
    (!![u, 0, 0, s; 0, v, 0, 0; 0, 0, w, 0; s, 0, 0, t] : Matrix (Fin 4) (Fin 4) ℂ).det =
      v * w * (u * t - s * s) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, Matrix.det_succ_row_zero, Matrix.det_fin_two,
    Matrix.submatrix_apply, Fin.succAbove]
  ring

private lemma det_fin4_diag2 (a b c d : ℂ) :
    (!![a, 0, b, 0; 0, a, 0, b; c, 0, d, 0; 0, c, 0, d] : Matrix (Fin 4) (Fin 4) ℂ).det =
      (a * d - b * c) ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, Matrix.det_succ_row_zero, Matrix.det_fin_two,
    Matrix.submatrix_apply, Fin.succAbove]
  ring

private lemma half_one_sub_sqrt_mul {d : ℝ} (hd : d ≤ 1 / 4) :
    ((1 - Real.sqrt (1 - 4 * d)) / 2) * (1 - (1 - Real.sqrt (1 - 4 * d)) / 2) = d := by
  have hsq : Real.sqrt (1 - 4 * d) ^ 2 = 1 - 4 * d := Real.sq_sqrt (by linarith)
  nlinarith

set_option maxHeartbeats 800000 in
/-- **Exact one-use two-binary-law formula (`eq:quartic` & `eq:integral`):**
for `0 < g < 1`, `0 < p < 1`, and any mixed 1-qubit density matrix `ρ : DensityMatrix 2`
(`r = x(1 - x) - ‖ρ 0 1‖² > 0`), there exist `d₁, d₂ ∈ (0, 1/4]` with `d₁ d₂ = z = h r`,
`d₁ + d₂ = D - (1 - 2 g) r`, and
`Real.log 2 * coherentInfoN (gadcCh g p) 1 ρ = F_entropy D - F_entropy d₁ - F_entropy d₂`. -/
theorem gadc_one_use_coherentInfo_eq_F {g p : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (ρ : DensityMatrix 2)
    (hr_pos : 0 < (ρ.mat 1 1).re * (1 - (ρ.mat 1 1).re) - ‖ρ.mat 0 1‖ ^ 2) :
    let x := (ρ.mat 1 1).re
    let cSq := ‖ρ.mat 0 1‖ ^ 2
    let r := x * (1 - x) - cSq
    let h := g ^ 2 * (p * (1 - p))
    let z := h * r
    let D := (1 - g) * r + g * (p * (1 - p)) + g * (1 - g) * (x - p) ^ 2
    ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ d₁ ≤ 1 / 4 ∧ 0 < d₂ ∧ d₂ ≤ 1 / 4 ∧
      d₁ * d₂ = z ∧ d₁ + d₂ = D - (1 - 2 * g) * r ∧
      Real.log 2 * coherentInfoN (gadcCh g p) 1 ρ = F_entropy D - F_entropy d₁ - F_entropy d₂ := by
  intro x cSq r h z D
  have ⟨hx0, hx1, hcSq0, _, hρ00, hρ11, hρ10, hρdet, _⟩ := qubit_state_params ρ
  have h00' : ρ.mat 0 0 = ((1 - x : ℝ) : ℂ) := hρ00
  have h11' : ρ.mat 1 1 = (x : ℂ) := hρ11
  have hP : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hh : 0 < h := by dsimp only [h]; positivity
  have hz : 0 < z := mul_pos hh hr_pos
  have h1g : 0 < 1 - g := by linarith
  -- Choose `X` with `ρ.mat = X * Xᴴ` (and `X` Hermitian PSD, so `Xᵀ` has `Xᵀ * (Xᵀ)ᴴ = ρ.matᵀ`)
  obtain ⟨X, hX⟩ := exists_mul_conjTranspose ρ.posSemidef
  -- Note `2 ^ 1 = 2`, cast `ρ` to `DensityMatrix (2 ^ 1)`
  let ρ1 : DensityMatrix (2 ^ 1) := ρ
  let N := gadcChannel g p hg0.le hg1.le hp0.le hp1.le
  rw [gadcCh_eq hg0.le hg1.le hp0.le hp1.le, coherentInfoN_eq_famInfo N 1 ρ1 X hX]
  unfold famInfo
  let W : Matrix (Fin (2 ^ 1 * 2 ^ 1)) (Fin (2 ^ 1 * 2 ^ 1)) ℂ := jointState (krausN N 1) X
  let WB : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ := partialTraceA W
  have hW_psd : W.PosSemidef := jointState_posSemidef _ _
  have hW_tr : W.trace = 1 := by
    rw [jointState_trace _ _ (krausN_complete N 1), ← hX, ρ.trace_one]
  have hWB_psd : WB.PosSemidef := partialTraceA_posSemidef hW_psd
  have hWB_tr : WB.trace = 1 := by rw [partialTraceA_trace, hW_tr]
  -- 1. Receiver entropy: `WB = N.applyMat ρ.mat` has `det WB = D`, so `Real.log 2 * matEntropy WB = F_entropy D`!
  have hWB_eq : WB = N.applyMat ρ.mat := by
    dsimp only [WB, W]
    rw [partialTraceA_jointState, ← hX]
    -- For `n = 1`, `krausN N 1` is `N.kraus`!
    ext i j
    unfold QuantumChannel.applyMat
    simp only [Matrix.sum_apply]
    let e1 : (Fin 1 → Fin N.numKraus) ≃ Fin N.numKraus := Equiv.funUnique (Fin 1) (Fin N.numKraus)
    rw [← Equiv.sum_comp e1.symm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : krausN N 1 (e1.symm k) = N.kraus k := by
      ext a b
      unfold krausN kronPowerMat
      simp only [kronMat_eq_reindex, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, e1, Equiv.funUnique_symm_apply]
      have ha : finProdFinEquiv.symm (a : Fin (1 * 2)) = (0, a) := by fin_cases a <;> decide
      have hb : finProdFinEquiv.symm (b : Fin (1 * 2)) = (0, b) := by fin_cases b <;> decide
      simp [ha, hb, kronPowerMat]
    rw [hk]
  have hWB_det : WB.det = (D : ℂ) := by
    rw [hWB_eq, gadc_applyMat, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h00', h11', hρ10]
    have hmul : ρ.mat 0 1 * star (ρ.mat 0 1) = (cSq : ℂ) := by
      dsimp only [cSq]; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hsq : ((Real.sqrt (1 - g) : ℝ) : ℂ) * ((Real.sqrt (1 - g) : ℝ) : ℂ) = ((1 - g : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt h1g.le
    have hD_alg := gadc_output_det_formula g p x cSq
    dsimp only at hD_alg
    have h1 : (((1 - g * p : ℝ) : ℂ) * ((1 - x : ℝ) : ℂ) + ((g * (1 - p) : ℝ) : ℂ) * (x : ℂ)) *
        (((g * p : ℝ) : ℂ) * ((1 - x : ℝ) : ℂ) + ((1 - g * (1 - p) : ℝ) : ℂ) * (x : ℂ)) -
        ((Real.sqrt (1 - g) : ℝ) : ℂ) * ρ.mat 0 1 * (((Real.sqrt (1 - g) : ℝ) : ℂ) * star (ρ.mat 0 1)) =
        (((g * p + (1 - g) * x) * (1 - g * p - (1 - g) * x) - (1 - g) * cSq : ℝ) : ℂ) := by
      push_cast at hsq ⊢
      linear_combination -ρ.mat 0 1 * star (ρ.mat 0 1) * hsq - (1 - (g : ℂ)) * hmul
    change (((1 - g * p : ℝ) : ℂ) * ((1 - x : ℝ) : ℂ) + ((g * (1 - p) : ℝ) : ℂ) * (x : ℂ)) *
        (((g * p : ℝ) : ℂ) * ((1 - x : ℝ) : ℂ) + ((1 - g * (1 - p) : ℝ) : ℂ) * (x : ℂ)) -
        ((Real.sqrt (1 - g) : ℝ) : ℂ) * ρ.mat 0 1 * (((Real.sqrt (1 - g) : ℝ) : ℂ) * star (ρ.mat 0 1)) = (D : ℂ)
    rw [h1]; exact_mod_cast hD_alg
  have hS_WB : Real.log 2 * matEntropy WB = F_entropy D :=
    matEntropy_fin2_eq_F hWB_psd hWB_tr hWB_det
  -- 2. Express `W = (Xᵀ ⊗ I₂) * gadcChoi g p * (Xᵀ ⊗ I₂)ᴴ`!
  let M : Matrix (Fin 4) (Fin 4) ℂ := kronMat Xᵀ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hW_eq_M : W = M * gadcChoi g p * Mᴴ := by
    ext i j
    obtain ⟨⟨r₁, b₁⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨r₂, b₂⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [kronMat_transpose_one_mul_conjTranspose X (gadcChoi g p) r₁ b₁ r₂ b₂]
    simp_rw [gadcChoi_eq_kraus_sum hg0.le hg1.le hp0.le hp1.le]
    dsimp only [W, jointState]
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, vecR,
      Equiv.symm_apply_apply, Matrix.mul_apply, star_sum, star_mul']
    let e1 : (Fin 1 → Fin N.numKraus) ≃ Fin 4 := Equiv.funUnique (Fin 1) (Fin 4)
    rw [← e1.symm.sum_comp]
    have hk : ∀ k : Fin 4, krausN N 1 (e1.symm k) = gadcKraus g p k := fun k => by
      ext a b
      unfold krausN kronPowerMat
      simp only [kronMat_eq_reindex, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, e1, Equiv.funUnique_symm_apply]
      have ha : finProdFinEquiv.symm (a : Fin (1 * 2)) = (0, a) := by fin_cases a <;> decide
      have hb : finProdFinEquiv.symm (b : Fin (1 * 2)) = (0, b) := by fin_cases b <;> decide
      simp [ha, hb, N, gadcChannel, kronPowerMat]
      rfl
    simp_rw [hk, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  -- 3. Compute the four spectral invariants of `W`: `Tr W = 1`, `Tr(W²)`, `det W = z²`, `Tr(W⁻¹) = 1/z`!
  -- `Mᴴ * M = ((Xᵀ)ᴴ * Xᵀ) ⊗ I₂ = (X * Xᴴ)ᵀ ⊗ I₂ = ρᵀ ⊗ I₂`!
  have hMM_eq : Mᴴ * M = kronMat ρ.matᵀ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp only [M]
    rw [Bridge.kronMat_conjTranspose, Bridge.kronMat_mul, Matrix.conjTranspose_one, Matrix.one_mul]
    congr 1
    rw [hX]
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hblk : kronMat ρ.matᵀ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      !![((1 - x : ℝ) : ℂ), 0, star (ρ.mat 0 1), 0;
         0, ((1 - x : ℝ) : ℂ), 0, star (ρ.mat 0 1);
         ρ.mat 0 1, 0, (x : ℂ), 0;
         0, ρ.mat 0 1, 0, (x : ℂ)] := by
    rw [kronMat_two_one]
    simp only [Matrix.transpose_apply, h00', h11', hρ10]
  have htrW2 : (W * W).trace = (((1 - 2 * (D - (1 - 2 * g) * r - 2 * z) : ℝ) : ℂ)) := by
    have hcyc : (W * W).trace = ((Mᴴ * M) * gadcChoi g p * (Mᴴ * M) * gadcChoi g p).trace := by
      rw [hW_eq_M]
      calc (M * gadcChoi g p * Mᴴ * (M * gadcChoi g p * Mᴴ)).trace
          = (Mᴴ * (M * gadcChoi g p * Mᴴ * (M * gadcChoi g p))).trace := by
              rw [← Matrix.mul_assoc (M * gadcChoi g p * Mᴴ) (M * gadcChoi g p) Mᴴ,
                Matrix.trace_mul_comm]
        _ = ((Mᴴ * M) * gadcChoi g p * (Mᴴ * M) * gadcChoi g p).trace := by
              simp only [Matrix.mul_assoc]
    rw [hcyc, hMM_eq, hblk]
    have hpur := gadc_joint_purity_identity g p x cSq
    dsimp only at hpur
    have htr_val : ((!![((1 - x : ℝ) : ℂ), 0, star (ρ.mat 0 1), 0;
         0, ((1 - x : ℝ) : ℂ), 0, star (ρ.mat 0 1);
         ρ.mat 0 1, 0, (x : ℂ), 0;
         0, ρ.mat 0 1, 0, (x : ℂ)] : Matrix (Fin 4) (Fin 4) ℂ) * gadcChoi g p *
        !![((1 - x : ℝ) : ℂ), 0, star (ρ.mat 0 1), 0;
           0, ((1 - x : ℝ) : ℂ), 0, star (ρ.mat 0 1);
           ρ.mat 0 1, 0, (x : ℂ), 0;
           0, ρ.mat 0 1, 0, (x : ℂ)] * gadcChoi g p).trace =
        (((1 - x) ^ 2 * ((1 - g * p) ^ 2 + (g * p) ^ 2) +
          x ^ 2 * ((g * (1 - p)) ^ 2 + (1 - g * (1 - p)) ^ 2) +
          2 * cSq * (g * (1 - p) * (1 - g * p) + (1 - g * (1 - p)) * (g * p)) +
          2 * (1 - g) * x * (1 - x) : ℝ) : ℂ) := by
      have hsq : ((Real.sqrt (1 - g) : ℝ) : ℂ) * ((Real.sqrt (1 - g) : ℝ) : ℂ) = ((1 - g : ℝ) : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt h1g.le
      have hmul : ρ.mat 0 1 * star (ρ.mat 0 1) = (cSq : ℂ) := by
        dsimp only [cSq]; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, gadcChoi,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add]
      push_cast at hsq ⊢
      linear_combination
        2 * ((1 - (x : ℂ)) * (x : ℂ)) * hsq +
        2 * ((g : ℂ) * (1 - (p : ℂ)) * (1 - (g : ℂ) * (p : ℂ)) +
          (1 - (g : ℂ) * (1 - (p : ℂ))) * ((g : ℂ) * (p : ℂ))) * hmul
    rw [htr_val]
    exact_mod_cast (by linarith : (1 - x) ^ 2 * ((1 - g * p) ^ 2 + (g * p) ^ 2) +
          x ^ 2 * ((g * (1 - p)) ^ 2 + (1 - g * (1 - p)) ^ 2) +
          2 * cSq * (g * (1 - p) * (1 - g * p) + (1 - g * (1 - p)) * (g * p)) +
          2 * (1 - g) * x * (1 - x) = 1 - 2 * (D - (1 - 2 * g) * r - 2 * z))
  -- Compute `det (gadcChoi g p) = h^2` and `det W = z^2`!
  have hdetJ : (gadcChoi g p).det = ((h ^ 2 : ℝ) : ℂ) := by
    have hsq : ((Real.sqrt (1 - g) : ℝ) : ℂ) * ((Real.sqrt (1 - g) : ℝ) : ℂ) = ((1 - g : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt h1g.le
    dsimp only [gadcChoi]
    rw [det_fin4_xblock]
    dsimp only [h]
    push_cast at hsq ⊢
    linear_combination -((g : ℂ) * (p : ℂ)) * ((g : ℂ) * (1 - (p : ℂ))) * hsq
  have hdetM : (Mᴴ * M).det = ((r ^ 2 : ℝ) : ℂ) := by
    rw [hMM_eq, hblk, det_fin4_diag2]
    have hmul : ρ.mat 0 1 * star (ρ.mat 0 1) = (cSq : ℂ) := by
      dsimp only [cSq]; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    dsimp only [r]
    push_cast
    linear_combination
      -(2 * ((1 - (x : ℂ)) * (x : ℂ)) - (cSq : ℂ) - ρ.mat 0 1 * star (ρ.mat 0 1)) * hmul
  have hdetW : W.det = ((z ^ 2 : ℝ) : ℂ) := by
    rw [hW_eq_M, Matrix.det_mul, Matrix.det_mul]
    have h1 : M.det * (gadcChoi g p).det * Mᴴ.det = (Mᴴ * M).det * (gadcChoi g p).det := by
      rw [Matrix.det_mul]; ring
    rw [h1, hdetM, hdetJ]
    dsimp only [z]; push_cast; ring
  -- Explicit inverse `Jinv` of `gadcChoi g p` and `ρTinv` of `ρ.matᵀ` to compute `Tr(W⁻¹) = 1/z`!
  let a := g * (1 - p)
  let b := 1 - a
  let c := g * p
  let d := 1 - c
  let Jinv : Matrix (Fin 4) (Fin 4) ℂ :=
    !![((b / h : ℝ) : ℂ), 0, 0, ((-Real.sqrt (1 - g) / h : ℝ) : ℂ);
       0, ((1 / c : ℝ) : ℂ), 0, 0;
       0, 0, ((1 / a : ℝ) : ℂ), 0;
       ((-Real.sqrt (1 - g) / h : ℝ) : ℂ), 0, 0, ((d / h : ℝ) : ℂ)]
  have hJ_inv : gadcChoi g p * Jinv = 1 := by
    have ha : a ≠ 0 := by dsimp only [a]; positivity
    have hc : c ≠ 0 := by dsimp only [c]; positivity
    have hsq : ((Real.sqrt (1 - g) : ℝ) : ℂ) * ((Real.sqrt (1 - g) : ℝ) : ℂ) = ((1 - g : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt h1g.le
    have hdb : d * b - (1 - g) = h := (gadc_choi_inv_partial_trace hg0 hp0 hp1).1
    have hdbc : ((d : ℂ) * (b : ℂ) - (1 - (g : ℂ))) = (h : ℂ) := by exact_mod_cast hdb
    have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gadcChoi, Jinv, Matrix.mul_apply, Fin.sum_univ_four, a, b, c, d]
    · push_cast at hsq ⊢; field_simp [hhc]; dsimp only [h]; push_cast; linear_combination -hsq
    · push_cast; field_simp [hhc]; ring
    · push_cast; field_simp [hcc]
    · push_cast; field_simp [hac]
      have h1pc : (1 - (p : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : 1 - p ≠ 0)
      exact div_self h1pc
    · push_cast; field_simp [hhc]; ring
    · push_cast at hsq ⊢; field_simp [hhc]; dsimp only [h]; push_cast; linear_combination -hsq
  let ρTinv : Matrix (Fin 2) (Fin 2) ℂ :=
    (((1 / r : ℝ) : ℂ)) • !![(x : ℂ), -star (ρ.mat 0 1); -ρ.mat 0 1, ((1 - x : ℝ) : ℂ)]
  have hρT_inv : ρ.matᵀ * ρTinv = 1 := by
    have hmul : ρ.mat 0 1 * (starRingEnd ℂ) (ρ.mat 0 1) = (cSq : ℂ) := by
      dsimp only [cSq]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    have hrc' : (x : ℂ) * (1 - (x : ℂ)) - (cSq : ℂ) ≠ 0 := by
      simpa [r] using hrc
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ρTinv, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two, h00', h11', hρ10]
    · dsimp only [r]; push_cast; field_simp [hrc']; linear_combination -hmul
    · ring
    · ring
    · dsimp only [r]; push_cast; field_simp [hrc']; linear_combination -hmul
  -- Construct explicit `Winv` with `W * Winv = 1` and `Winv.trace = 1 / z`!
  -- Since `W = M * J * Mᴴ`, `det M ≠ 0` (since `det(Mᴴ M) = r^2 > 0`), so `M⁻¹` exists (`Matrix.mul_nonsing_inv`)!
  -- Actually `Winv := Mᴴ⁻¹ * Jinv * M⁻¹` satisfies `W * Winv = 1` and
  -- `Winv.trace = (Jinv * (M⁻¹ * Mᴴ⁻¹)).trace = (Jinv * (Mᴴ * M)⁻¹).trace = (Jinv * (ρTinv ⊗ I₂)).trace`!
  have hM_det_ne : M.det ≠ 0 := by
    intro h0
    have h1 : (Mᴴ * M).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
    rw [hdetM] at h1
    exact (by exact_mod_cast (pow_pos hr_pos 2).ne' : ((r ^ 2 : ℝ) : ℂ) ≠ 0) h1
  have hM_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_det_ne)
  have hMh_det_ne : Mᴴ.det ≠ 0 := by
    rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hM_det_ne
  have hMh_inv : Mᴴ * (Mᴴ)⁻¹ = 1 := Matrix.mul_nonsing_inv Mᴴ (isUnit_iff_ne_zero.mpr hMh_det_ne)
  let Winv : Matrix (Fin 4) (Fin 4) ℂ := (Mᴴ)⁻¹ * Jinv * M⁻¹
  have hW_Winv : W * Winv = 1 := by
    rw [hW_eq_M]
    dsimp only [Winv]
    calc M * gadcChoi g p * Mᴴ * ((Mᴴ)⁻¹ * Jinv * M⁻¹)
        = M * gadcChoi g p * (Mᴴ * (Mᴴ)⁻¹) * Jinv * M⁻¹ := by simp only [Matrix.mul_assoc]
      _ = M * (gadcChoi g p * Jinv) * M⁻¹ := by rw [hMh_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = M * M⁻¹ := by rw [hJ_inv, Matrix.mul_one]
      _ = 1 := hM_inv
  have hMinv_eq : M⁻¹ * (Mᴴ)⁻¹ = kronMat ρTinv (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hprod1 : (Mᴴ * M) * (M⁻¹ * (Mᴴ)⁻¹) = 1 := by
      calc Mᴴ * M * (M⁻¹ * (Mᴴ)⁻¹)
          = Mᴴ * (M * M⁻¹) * (Mᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Mᴴ * (Mᴴ)⁻¹ := by rw [hM_inv, Matrix.mul_one]
        _ = 1 := hMh_inv
    have hprod2 : (Mᴴ * M) * kronMat ρTinv (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [hMM_eq, Bridge.kronMat_mul, hρT_inv, Matrix.one_mul, Bridge.kronMat_one]
    have hleft : (M⁻¹ * (Mᴴ)⁻¹) * (Mᴴ * M) = 1 := by
      have hM_l : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM_det_ne)
      have hMh_l : (Mᴴ)⁻¹ * Mᴴ = 1 := Matrix.nonsing_inv_mul Mᴴ (isUnit_iff_ne_zero.mpr hMh_det_ne)
      calc M⁻¹ * (Mᴴ)⁻¹ * (Mᴴ * M)
          = M⁻¹ * ((Mᴴ)⁻¹ * Mᴴ) * M := by simp only [Matrix.mul_assoc]
        _ = M⁻¹ * M := by rw [hMh_l, Matrix.mul_one]
        _ = 1 := hM_l
    calc M⁻¹ * (Mᴴ)⁻¹
        = (M⁻¹ * (Mᴴ)⁻¹) * ((Mᴴ * M) * kronMat ρTinv (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
            rw [hprod2, Matrix.mul_one]
      _ = ((M⁻¹ * (Mᴴ)⁻¹) * (Mᴴ * M)) * kronMat ρTinv (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            simp only [Matrix.mul_assoc]
      _ = kronMat ρTinv (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hleft, Matrix.one_mul]
  have htr_Winv : Winv.trace = ((1 / z : ℝ) : ℂ) := by
    dsimp only [Winv]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hMinv_eq, kronMat_two_one]
    have ⟨_, htr0, htr1⟩ := gadc_choi_inv_partial_trace hg0 hp0 hp1
    have htr0c : ((b / h : ℝ) : ℂ) + ((1 / c : ℝ) : ℂ) = ((1 / h : ℝ) : ℂ) := by exact_mod_cast htr0
    have htr1c : ((1 / a : ℝ) : ℂ) + ((d / h : ℝ) : ℂ) = ((1 / h : ℝ) : ℂ) := by exact_mod_cast htr1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
      ρTinv, Jinv, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add]
    have h1 : (((1 / r : ℝ) : ℂ) * (x : ℂ)) * (((b / h : ℝ) : ℂ) + ((1 / c : ℝ) : ℂ)) +
        (((1 / r : ℝ) : ℂ) * ((1 - x : ℝ) : ℂ)) * (((1 / a : ℝ) : ℂ) + ((d / h : ℝ) : ℂ)) =
        ((1 / z : ℝ) : ℂ) := by
      rw [htr0c, htr1c]
      dsimp only [z]; push_cast
      have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
      have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      field_simp [hrc, hhc]; ring
    linear_combination h1
  -- 4. Extract the 4 sorted eigenvalues of `W` and match the palindromic quartic!
  let lam := sortedEigvals hW_psd.isHermitian
  have hsum1 : ∑ i : Fin 4, lam i = 1 := by
    have h := hW_psd.isHermitian.trace_eq_sum_eigenvalues
    rw [hW_tr] at h
    have h1 : ∑ i : Fin 4, hW_psd.isHermitian.eigenvalues i = 1 :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h.symm)
    simpa [lam, sortedEigvals] using
      (Equiv.sum_comp (sortPerm hW_psd.isHermitian) hW_psd.isHermitian.eigenvalues).trans h1
  let Uw : Matrix (Fin 4) (Fin 4) ℂ := hW_psd.isHermitian.eigenvectorUnitary
  have hUw_l : Uwᴴ * Uw = 1 := by
    simpa [Uw, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hW_psd.isHermitian.eigenvectorUnitary.2)
  have hUw_r : Uw * Uwᴴ = 1 := by
    simpa [Uw, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hW_psd.isHermitian.eigenvectorUnitary.2)
  have hW_spec : W = Uw * Matrix.diagonal (fun i => (hW_psd.isHermitian.eigenvalues i : ℂ)) * Uwᴴ := by
    simpa [Uw, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hW_psd.isHermitian.spectral_theorem
  have hprod4 : ∏ i : Fin 4, lam i = z ^ 2 := by
    have hdetU : Uw.det * Uwᴴ.det = 1 := by rw [mul_comm, ← Matrix.det_mul, hUw_l, Matrix.det_one]
    have hdetW' : W.det = ∏ i : Fin 4, (hW_psd.isHermitian.eigenvalues i : ℂ) := by
      conv_lhs => rw [hW_spec]
      rw [Matrix.det_mul, Matrix.det_mul]
      have h1 : Uw.det * (Matrix.diagonal (fun i => (hW_psd.isHermitian.eigenvalues i : ℂ))).det * Uwᴴ.det =
          (Uw.det * Uwᴴ.det) * (Matrix.diagonal (fun i => (hW_psd.isHermitian.eigenvalues i : ℂ))).det := by ring
      rw [h1, hdetU, one_mul, Matrix.det_diagonal]
      rfl
    rw [hdetW] at hdetW'
    have h1 : ∏ i : Fin 4, hW_psd.isHermitian.eigenvalues i = z ^ 2 :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_prod] using hdetW'.symm)
    simpa [lam, sortedEigvals] using
      (Equiv.prod_comp (sortPerm hW_psd.isHermitian) hW_psd.isHermitian.eigenvalues).trans h1
  have hlam_pos : ∀ i : Fin 4, 0 < lam i := fun i => by
    have hnn := hW_psd.eigenvalues_nonneg (sortPerm hW_psd.isHermitian i)
    refine lt_of_le_of_ne hnn fun h0 => ?_
    have hprod0 : ∏ j : Fin 4, lam j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
    rw [hprod4] at hprod0
    exact (pow_pos hz 2).ne' hprod0
  have hsum2 : ∑ i : Fin 4, (lam i) ^ 2 = 1 - 2 * (D - (1 - 2 * g) * r - 2 * z) := by
    have hW2 : (W * W).trace = ∑ i : Fin 4, ((hW_psd.isHermitian.eigenvalues i : ℝ) : ℂ) ^ 2 := by
      conv_lhs => rw [hW_spec]
      have hcyc : (Uw * Matrix.diagonal (fun i => (hW_psd.isHermitian.eigenvalues i : ℂ)) * Uwᴴ *
          (Uw * Matrix.diagonal (fun i => (hW_psd.isHermitian.eigenvalues i : ℂ)) * Uwᴴ)).trace =
          (Uwᴴ * (Uw * Matrix.diagonal (fun i => (hW_psd.isHermitian.eigenvalues i : ℂ)) * Uwᴴ *
          (Uw * Matrix.diagonal (fun i => (hW_psd.isHermitian.eigenvalues i : ℂ))))).trace := by
        rw [← Matrix.mul_assoc (Uw * Matrix.diagonal _ * Uwᴴ) (Uw * Matrix.diagonal _) Uwᴴ,
          Matrix.trace_mul_comm]
      rw [hcyc]
      have hsimp : Uwᴴ * (Uw * Matrix.diagonal (fun i => (hW_psd.isHermitian.eigenvalues i : ℂ)) * Uwᴴ *
          (Uw * Matrix.diagonal (fun i => (hW_psd.isHermitian.eigenvalues i : ℂ)))) =
          Matrix.diagonal (fun i => ((hW_psd.isHermitian.eigenvalues i : ℝ) : ℂ) ^ 2) := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uwᴴ Uw, hUw_l, Matrix.one_mul]
        rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; ring
      rw [hsimp, Matrix.trace_diagonal]
    rw [htrW2] at hW2
    have h1 : ∑ i : Fin 4, (hW_psd.isHermitian.eigenvalues i) ^ 2 = 1 - 2 * (D - (1 - 2 * g) * r - 2 * z) :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using hW2.symm)
    simpa [lam, sortedEigvals] using
      (Equiv.sum_comp (sortPerm hW_psd.isHermitian) (fun i => (hW_psd.isHermitian.eigenvalues i) ^ 2)).trans h1
  have hsum_inv : ∑ i : Fin 4, (lam i)⁻¹ = 1 / z := by
    have hev_ne : ∀ i : Fin 4, hW_psd.isHermitian.eigenvalues i ≠ 0 := fun i =>
      (hlam_pos ((sortPerm hW_psd.isHermitian).symm i)).ne' |> fun h => by
        simpa [lam, sortedEigvals] using h
    have hWinv_spec : Winv = Uw * Matrix.diagonal (fun i => ((hW_psd.isHermitian.eigenvalues i)⁻¹ : ℂ)) * Uwᴴ := by
      have hD_inv : Matrix.diagonal (fun i => ((hW_psd.isHermitian.eigenvalues i)⁻¹ : ℂ)) *
          Matrix.diagonal (fun i => (hW_psd.isHermitian.eigenvalues i : ℂ)) = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp [inv_mul_cancel₀ (show (hW_psd.isHermitian.eigenvalues i : ℂ) ≠ 0 by exact_mod_cast hev_ne i)]
        · simp [hij]
      have hleft : (Uw * Matrix.diagonal (fun i => ((hW_psd.isHermitian.eigenvalues i)⁻¹ : ℂ)) * Uwᴴ) * W = 1 := by
        calc (Uw * Matrix.diagonal (fun i => ((hW_psd.isHermitian.eigenvalues i)⁻¹ : ℂ)) * Uwᴴ) * W
            = Uw * Matrix.diagonal (fun i => ((hW_psd.isHermitian.eigenvalues i)⁻¹ : ℂ)) * Uwᴴ *
              (Uw * Matrix.diagonal (fun i => (hW_psd.isHermitian.eigenvalues i : ℂ)) * Uwᴴ) := by
                conv_lhs => arg 2; rw [hW_spec]
          _ = Uw * Matrix.diagonal (fun i => ((hW_psd.isHermitian.eigenvalues i)⁻¹ : ℂ)) *
                (Uwᴴ * Uw) * Matrix.diagonal (fun i => (hW_psd.isHermitian.eigenvalues i : ℂ)) * Uwᴴ := by
                simp only [Matrix.mul_assoc]
          _ = Uw * (Matrix.diagonal (fun i => ((hW_psd.isHermitian.eigenvalues i)⁻¹ : ℂ)) *
                Matrix.diagonal (fun i => (hW_psd.isHermitian.eigenvalues i : ℂ))) * Uwᴴ := by
                rw [hUw_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hD_inv, Matrix.mul_one, hUw_r]
      calc Winv = 1 * Winv := (Matrix.one_mul _).symm
        _ = ((Uw * Matrix.diagonal (fun i => ((hW_psd.isHermitian.eigenvalues i)⁻¹ : ℂ)) * Uwᴴ) * W) * Winv := by
              rw [hleft]
        _ = (Uw * Matrix.diagonal (fun i => ((hW_psd.isHermitian.eigenvalues i)⁻¹ : ℂ)) * Uwᴴ) * (W * Winv) := by
              rw [Matrix.mul_assoc]
        _ = Uw * Matrix.diagonal (fun i => ((hW_psd.isHermitian.eigenvalues i)⁻¹ : ℂ)) * Uwᴴ := by
              rw [hW_Winv, Matrix.mul_one]
    have htr_inv' : Winv.trace = ∑ i : Fin 4, ((hW_psd.isHermitian.eigenvalues i)⁻¹ : ℂ) := by
      rw [hWinv_spec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUw_l, Matrix.one_mul,
        Matrix.trace_diagonal]
      rfl
    rw [htr_Winv] at htr_inv'
    have h1 : ∑ i : Fin 4, (hW_psd.isHermitian.eigenvalues i)⁻¹ = 1 / z :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using htr_inv'.symm)
    simpa [lam, sortedEigvals] using
      (Equiv.sum_comp (sortPerm hW_psd.isHermitian) (fun i => (hW_psd.isHermitian.eigenvalues i)⁻¹)).trans h1
  -- Characteristic polynomial identity `(eq:quartic)`:
  have hquartic : ∀ t : ℝ, (∏ i : Fin 4, (t + lam i)) =
      t ^ 4 + t ^ 3 + (D - (1 - 2 * g) * r - 2 * z) * t ^ 2 + z * t + z ^ 2 := by
    intro t
    simp only [Fin.prod_univ_four]
    simp only [Fin.sum_univ_four] at hsum1 hsum2 hsum_inv
    simp only [Fin.prod_univ_four] at hprod4
    have he2 : lam 0 * lam 1 + lam 0 * lam 2 + lam 0 * lam 3 + lam 1 * lam 2 + lam 1 * lam 3 + lam 2 * lam 3 =
        D - (1 - 2 * g) * r - 2 * z := by nlinarith
    have he3 : lam 0 * lam 1 * lam 2 + lam 0 * lam 1 * lam 3 + lam 0 * lam 2 * lam 3 + lam 1 * lam 2 * lam 3 = z := by
      have hmul : (lam 0 * lam 1 * lam 2 * lam 3) * ((lam 0)⁻¹ + (lam 1)⁻¹ + (lam 2)⁻¹ + (lam 3)⁻¹) =
          lam 0 * lam 1 * lam 2 + lam 0 * lam 1 * lam 3 + lam 0 * lam 2 * lam 3 + lam 1 * lam 2 * lam 3 := by
        field_simp [(hlam_pos 0).ne', (hlam_pos 1).ne', (hlam_pos 2).ne', (hlam_pos 3).ne']
        ring
      rw [← hmul, hprod4, hsum_inv]
      field_simp [hz.ne']
    linear_combination t ^ 3 * hsum1 + t ^ 2 * he2 + t * he3 + hprod4
  -- Palindromic pairing: `lam 0 * lam 3 = z` and `lam 1 * lam 2 = z`!
  have hpair : lam 0 * lam 3 = z ∧ lam 1 * lam 2 = z := by
    let rev : Fin 4 → ℝ := ![z / lam 3, z / lam 2, z / lam 1, z / lam 0]
    have hrev_poly : ∀ t : ℝ, (∏ i : Fin 4, (t + lam i)) = ∏ i : Fin 4, (t + rev i) := by
      intro t
      by_cases ht : t = 0
      · subst ht
        simp only [zero_add, Fin.prod_univ_four, rev, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        simp only [Fin.prod_univ_four] at hprod4
        rw [hprod4]
        field_simp [(hlam_pos 0).ne', (hlam_pos 1).ne', (hlam_pos 2).ne', (hlam_pos 3).ne']
        nlinarith [hprod4]
      · have hL := hquartic t
        have hR := hquartic (z / t)
        have hprod_rev : ∏ i : Fin 4, (t + rev i) =
            (t ^ 4 / (lam 0 * lam 1 * lam 2 * lam 3)) * ∏ i : Fin 4, (z / t + lam i) := by
          simp only [Fin.prod_univ_four, rev, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          field_simp [ht, (hlam_pos 0).ne', (hlam_pos 1).ne', (hlam_pos 2).ne', (hlam_pos 3).ne']
          ring
        rw [hprod_rev, hR, hL]
        simp only [Fin.prod_univ_four] at hprod4
        rw [hprod4]
        field_simp [ht, hz.ne']
        ring
    have hmset := multiset_eq_of_prod_add_eq lam rev hrev_poly
    -- Both `lam` and `rev` are antitone, so equal multisets imply pointwise equality!
    have hanti_lam : Antitone lam := sortedEigvals_antitone hW_psd.isHermitian
    have hanti_rev : Antitone rev := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp only [rev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact le_refl _
      · exact div_le_div_of_nonneg_left hz.le (hlam_pos _) (hanti_lam (by decide))
      · exact div_le_div_of_nonneg_left hz.le (hlam_pos _) (hanti_lam (by decide))
      · exact div_le_div_of_nonneg_left hz.le (hlam_pos _) (hanti_lam (by decide))
      · exact absurd hij (by decide)
      · exact le_refl _
      · exact div_le_div_of_nonneg_left hz.le (hlam_pos _) (hanti_lam (by decide))
      · exact div_le_div_of_nonneg_left hz.le (hlam_pos _) (hanti_lam (by decide))
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact le_refl _
      · exact div_le_div_of_nonneg_left hz.le (hlam_pos _) (hanti_lam (by decide))
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact le_refl _
    have hsort_eq : ∀ (f g : Fin 4 → ℝ), Antitone f → Antitone g →
        (Finset.univ.val.map f : Multiset ℝ) = Finset.univ.val.map g → f = g := by
      intro f g hf hg hm
      have hlist : (List.ofFn f).Pairwise (· ≥ ·) := List.pairwise_ofFn.mpr fun i j hij => hf hij.le
      have hlistg : (List.ofFn g).Pairwise (· ≥ ·) := List.pairwise_ofFn.mpr fun i j hij => hg hij.le
      have hperm : (List.ofFn f).Perm (List.ofFn g) := by
        rw [← Multiset.coe_eq_coe]
        simpa [List.ofFn_eq_map, Finset.univ_eq_attach] using hm
      have hleq : List.ofFn f = List.ofFn g := List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hlist hlistg hperm
      funext i
      have := congrArg (fun l => l[i.1]?) hleq
      fin_cases i <;> simpa [List.getElem?_ofFn] using this
    have heq_fn := hsort_eq lam rev hanti_lam hanti_rev hmset
    have h0 := congrFun heq_fn 0
    have h1 := congrFun heq_fn 1
    simp only [rev, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact ⟨by rw [h0]; field_simp [(hlam_pos 3).ne'], by rw [h1]; field_simp [(hlam_pos 2).ne']⟩
  -- Apply `exists_binary_law_products` with `u₁ = lam 0 + lam 3`, `u₂ = lam 1 + lam 2`!
  set u₁ := lam 0 + lam 3
  set u₂ := lam 1 + lam 2
  have hu_sum : u₁ + u₂ = 1 := by simp only [Fin.sum_univ_four] at hsum1; dsimp only [u₁, u₂]; linarith
  have hu_prod : u₁ * u₂ = D - (1 - 2 * g) * r - 4 * z := by
    have h1 := hquartic 1
    have h2 : ∏ i : Fin 4, (1 + lam i) = (1 + u₁ + z) * (1 + u₂ + z) := by
      simp only [Fin.prod_univ_four]; dsimp only [u₁, u₂]
      linear_combination (1 + lam 1 + lam 2 + z) * hpair.1 + (1 + lam 0 + lam 3 + lam 0 * lam 3) * hpair.2
    have h3 : (1 + u₁ + z) * (1 + u₂ + z) = 1 + (u₁ + u₂) + u₁ * u₂ + (2 + (u₁ + u₂)) * z + z ^ 2 := by ring
    rw [h2, h3, hu_sum] at h1
    linarith
  have hu1_ge : 2 * Real.sqrt z ≤ u₁ :=
    two_sqrt_le_add_of_mul_eq (hlam_pos 0) (hlam_pos 3) hz hpair.1
  have hu2_ge : 2 * Real.sqrt z ≤ u₂ :=
    two_sqrt_le_add_of_mul_eq (hlam_pos 1) (hlam_pos 2) hz hpair.2
  obtain ⟨d₁, d₂, hd10, hd11, hd20, hd21, hd_prod, hd_sum⟩ :=
    exists_binary_law_products hz hu_sum hu_prod hu1_ge hu2_ge
  -- Identify `Real.log 2 * matEntropy W = F_entropy d₁ + F_entropy d₂`!
  set l₁ := (1 - Real.sqrt (1 - 4 * d₁)) / 2
  set l₂ := (1 - Real.sqrt (1 - 4 * d₂)) / 2
  have hl1_prod : l₁ * (1 - l₁) = d₁ := half_one_sub_sqrt_mul hd11
  have hl2_prod : l₂ * (1 - l₂) = d₂ := half_one_sub_sqrt_mul hd21
  have hl1_0 : 0 < l₁ := by
    dsimp only [l₁]; have : Real.sqrt (1 - 4 * d₁) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    linarith
  have hl1_1 : l₁ < 1 := by
    dsimp only [l₁]; have : 0 ≤ Real.sqrt (1 - 4 * d₁) := Real.sqrt_nonneg _; linarith
  have hl2_0 : 0 < l₂ := by
    dsimp only [l₂]; have : Real.sqrt (1 - 4 * d₂) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    linarith
  have hl2_1 : l₂ < 1 := by
    dsimp only [l₂]; have : 0 ≤ Real.sqrt (1 - 4 * d₂) := Real.sqrt_nonneg _; linarith
  let b : Fin 4 → ℝ := ![l₁ * l₂, l₁ * (1 - l₂), (1 - l₁) * l₂, (1 - l₁) * (1 - l₂)]
  have hb_poly : ∀ t : ℝ, (∏ i : Fin 4, (t + lam i)) = ∏ i : Fin 4, (t + b i) := fun t => by
    rw [hquartic t]
    simp only [Fin.prod_univ_four, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact (quartic_palindromic_factor t l₁ l₂ D (1 - 2 * g) r z
      (by rw [hl1_prod, hl2_prod]; exact hd_prod)
      (by rw [hl1_prod, hl2_prod]; exact hd_sum)).symm
  have hmset_b := multiset_eq_of_prod_add_eq lam b hb_poly
  have hS_W : Real.log 2 * matEntropy W = F_entropy d₁ + F_entropy d₂ := by
    rw [log2_mul_matEntropy_eq_sum_negMulLog hW_psd]
    have hsum_eq : ∑ i : Fin 4, FiniteBlockOrdering.negMulLog (lam i) =
        ∑ i : Fin 4, FiniteBlockOrdering.negMulLog (b i) := by
      have h1 : (Finset.univ.val.map (FiniteBlockOrdering.negMulLog ∘ lam)).sum =
          (Finset.univ.val.map (FiniteBlockOrdering.negMulLog ∘ b)).sum := by
        rw [← Multiset.map_map, ← Multiset.map_map, hmset_b]
      simpa [Finset.sum_eq_multiset_sum] using h1
    change ∑ i : Fin 4, FiniteBlockOrdering.negMulLog (lam i) = _
    rw [hsum_eq, Fin.sum_univ_four]
    simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    unfold F_entropy FiniteBlockOrdering.negMulLog
    rw [hb_of_mem_Ioo hl1_0 hl1_1, hb_of_mem_Ioo hl2_0 hl2_1]
    rw [Real.log_mul hl1_0.ne' hl2_0.ne',
        Real.log_mul hl1_0.ne' (show 1 - l₂ ≠ 0 by linarith),
        Real.log_mul (show 1 - l₁ ≠ 0 by linarith) hl2_0.ne',
        Real.log_mul (show 1 - l₁ ≠ 0 by linarith) (show 1 - l₂ ≠ 0 by linarith)]
    ring
  refine ⟨d₁, d₂, hd10, hd11, hd20, hd21, hd_prod, hd_sum, ?_⟩
  rw [mul_sub, hS_WB, hS_W]; ring

/-! ### 3. Theorem 2 (`thm:one`) — Full Assembly on Actual `Qn 1` and `gammaN 1` -/

/-- **Theorem 2, Part 1 (Diagonal Attainment & Uniqueness):**
for `0 < g < 1` and `0 < p ≤ 1/2`, a diagonal input attains `Q₁(g, p)`, and every maximizer
is diagonal (`ρ 0 1 = 0`) whenever `Q₁(g, p) > 0`. -/
theorem theorem2_diagonal_optimality {g p : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    (∃ x : ℝ, ∃ hx0 : 0 ≤ x, ∃ hx1 : x ≤ 1,
      Real.log 2 * coherentInfoN (gadcCh g p) 1 (diagState x hx0 hx1) = Qn 1 g p) ∧
    (0 < Qn 1 g p → ∀ ρ : DensityMatrix 2,
      Real.log 2 * coherentInfoN (gadcCh g p) 1 ρ = Qn 1 g p → ρ.mat 0 1 = 0) := by
  have hp_lt1 : p < 1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Split into `Q₁ = 0` (where pure diagonal `diagState 0` attains `0`) and `Q₁ > 0` (where any maximizer has `r > 0`).
  have hstrict_nondiag : ∀ (ρ : DensityMatrix 2),
      0 < Real.log 2 * coherentInfoN (gadcCh g p) 1 ρ → ρ.mat 0 1 ≠ 0 →
      let x := (ρ.mat 1 1).re
      ∃ hx0 : 0 ≤ x, ∃ hx1 : x ≤ 1,
        Real.log 2 * coherentInfoN (gadcCh g p) 1 ρ <
          Real.log 2 * coherentInfoN (gadcCh g p) 1 (diagState x hx0 hx1) := by
    intro ρ hpos hne x
    have ⟨hx0, hx1, hcSq0, hr0, _, _, _, _, hmix_iff⟩ := qubit_state_params ρ
    have hcSq_pos : 0 < ‖ρ.mat 0 1‖ ^ 2 := by positivity
    -- Since `I_c(ρ) > 0`, `ρ` is strictly mixed (`r > 0`)!
    have hr_pos : 0 < x * (1 - x) - ‖ρ.mat 0 1‖ ^ 2 := by
      rcases eq_or_lt_of_le hr0 with hr_eq | hr_gt
      · exfalso
        have hnot_lt : ¬ sortedEigvals ρ.posSemidef.isHermitian ⟨0, by norm_num⟩ < 1 := by
          rw [hmix_iff]; linarith
        have hle1 : sortedEigvals ρ.posSemidef.isHermitian ⟨0, by norm_num⟩ ≤ 1 := by
          have h := ρ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
          rw [ρ.trace_one] at h
          have h1 : ∑ j, ρ.posSemidef.isHermitian.eigenvalues j = 1 :=
            Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h.symm)
          have hsum : ∑ j, sortedEigvals ρ.posSemidef.isHermitian j = 1 := by
            simpa [sortedEigvals] using
              (Equiv.sum_comp (sortPerm ρ.posSemidef.isHermitian) ρ.posSemidef.isHermitian.eigenvalues).trans h1
          exact hsum ▸ Finset.single_le_sum (fun j _ => ρ.posSemidef.eigenvalues_nonneg _) (Finset.mem_univ _)
        have hpure : sortedEigvals ρ.posSemidef.isHermitian ⟨0, by norm_num⟩ = 1 :=
          le_antisymm hle1 (not_lt.mp hnot_lt)
        have h0 := coherentInfoN_pure_eq_zero (gadcCh g p) 1 ρ (by norm_num) hpure
        rw [h0, mul_zero] at hpos; linarith
      · exact hr_gt
    have hx_pos : 0 < x := by nlinarith
    have hx_lt1 : x < 1 := by nlinarith
    -- Also `g < 1/2` (so `K > 0`), since `g ≥ 1/2` forces `Q₁ = 0`!
    have hg_lt_half : g < 1 / 2 := by
      by_contra hge; push Not at hge
      have h0 := Qn_eq_zero_of_ge_half one_pos hge hg1.le hp0.le hp_lt1.le
      have hle : Real.log 2 * coherentInfoN (gadcCh g p) 1 ρ ≤ Qn 1 g p := by
        unfold Qn
        have := le_coherentInfoRegN (gadcCh g p) one_pos ρ
        simp only [Nat.cast_one, div_one] at this
        exact mul_le_mul_of_nonneg_left this hlog2.le
      linarith
    have hK_pos : 0 < Kparam g p := by
      unfold Kparam; exact div_pos (by linarith) (mul_pos (pow_pos hg0 2) (mul_pos hp0 (by linarith)))
    obtain ⟨d₁, d₂, hd10, hd11, hd20, hd21, hd_prod, hd_sum, hIc_ρ⟩ :=
      gadc_one_use_coherentInfo_eq_F hg0 hg1 hp0 hp_lt1 ρ hr_pos
    let ρd := diagState x hx0 hx1
    have hρd_x : (ρd.mat 1 1).re = x := by simp [ρd, diagState]
    have hρd_c : ‖ρd.mat 0 1‖ ^ 2 = 0 := by simp [ρd, diagState]
    have hr'_pos : 0 < (ρd.mat 1 1).re * (1 - (ρd.mat 1 1).re) - ‖ρd.mat 0 1‖ ^ 2 := by
      rw [hρd_x, hρd_c]; nlinarith
    obtain ⟨d₁', d₂', hd1'0, hd1'1, hd2'0, hd2'1, hd'_prod, hd'_sum, hIc_ρd⟩ :=
      gadc_one_use_coherentInfo_eq_F hg0 hg1 hp0 hp_lt1 ρd hr'_pos
    rw [hρd_x, hρd_c, sub_zero] at hd'_prod hd'_sum hIc_ρd
    have ⟨hD_lt, hzd_lt⟩ := dephasing_increases_D_and_z_div_D hg0 hg1 hp0 hp_lt1 hx_pos hx_lt1 hcSq_pos hr_pos
    set h := g ^ 2 * (p * (1 - p))
    set r := x * (1 - x) - ‖ρ.mat 0 1‖ ^ 2
    set r' := x * (1 - x)
    set D := (1 - g) * r + g * (p * (1 - p)) + g * (1 - g) * (x - p) ^ 2
    set D' := (1 - g) * r' + g * (p * (1 - p)) + g * (1 - g) * (x - p) ^ 2
    have hzk : h * r * Kparam g p = (1 - 2 * g) * r := by
      unfold Kparam; dsimp only [h]; field_simp [hg0.ne', hp0.ne', (show 1 - p ≠ 0 by linarith)]
    have hzk' : h * r' * Kparam g p = (1 - 2 * g) * r' := by
      unfold Kparam; dsimp only [h]; field_simp [hg0.ne', hp0.ne', (show 1 - p ≠ 0 by linarith)]
    have hD0 : 0 < D := by
      dsimp only [D]
      have h1 : 0 < (1 - g) * r := mul_pos (by linarith) hr_pos
      have h2 : 0 < g * (p * (1 - p)) := mul_pos hg0 (mul_pos hp0 (by linarith [hp_lt1]))
      have h3 : 0 ≤ g * (1 - g) * (x - p) ^ 2 := mul_nonneg (mul_nonneg hg0.le (by linarith)) (sq_nonneg _)
      linarith
    have hD1 : D ≤ 1 / 4 := by
      have h1 := gadc_output_det_formula g p x (‖ρ.mat 0 1‖ ^ 2)
      dsimp only at h1
      have h2 : (g * p + (1 - g) * x) * (1 - g * p - (1 - g) * x) ≤ 1 / 4 := by
        simpa [sub_sub] using mul_one_sub_le_quarter (g * p + (1 - g) * x)
      have h3 : 0 ≤ (1 - g) * ‖ρ.mat 0 1‖ ^ 2 := by positivity
      dsimp only [D, r]; linarith
    have hD'1 : D' ≤ 1 / 4 := by
      have h1 := gadc_output_det_formula g p x 0
      dsimp only at h1
      have h2 : (g * p + (1 - g) * x) * (1 - g * p - (1 - g) * x) ≤ 1 / 4 := by
        simpa [sub_sub] using mul_one_sub_le_quarter (g * p + (1 - g) * x)
      dsimp only [D', r']; linarith
    have hcomp := sign_change_comparison hK_pos hD0 hD1 hd10 hd11 hd20 hd21 hd_prod
      (by rw [hzk]; exact hd_sum) (by linarith) hD'1 hd1'0 hd1'1 hd2'0 hd2'1 hd'_prod
      (by rw [hzk']; exact hd'_sum) hD_lt.le hzd_lt.le
    have hgt := hcomp.2.2 (Or.inl hD_lt)
    refine ⟨hx0, hx1, ?_⟩
    rw [hIc_ρ, hIc_ρd]
    rw [hIc_ρ] at hpos
    have hle_m := le_mul_of_one_le_left hpos.le hcomp.1
    linarith [hgt, hle_m]
  -- Assemble both parts!
  have huniq : 0 < Qn 1 g p → ∀ ρ : DensityMatrix 2,
      Real.log 2 * coherentInfoN (gadcCh g p) 1 ρ = Qn 1 g p → ρ.mat 0 1 = 0 := by
    intro hQpos ρ hρ
    by_contra hne
    obtain ⟨hx0, hx1, hlt⟩ := hstrict_nondiag ρ (by linarith) hne
    have hle : Real.log 2 * coherentInfoN (gadcCh g p) 1 (diagState (ρ.mat 1 1).re hx0 hx1) ≤ Qn 1 g p := by
      unfold Qn
      have := le_coherentInfoRegN (gadcCh g p) one_pos (diagState (ρ.mat 1 1).re hx0 hx1)
      simp only [Nat.cast_one, div_one] at this
      exact mul_le_mul_of_nonneg_left this hlog2.le
    linarith
  refine ⟨?_, huniq⟩
  rcases eq_or_lt_of_le (Qn_nonneg one_pos g p) with hQ0 | hQpos
  · refine ⟨0, le_refl 0, by norm_num, ?_⟩
    rw [← hQ0, coherentInfoN_diagState_zero (gadcCh g p) (le_refl 0) (by norm_num), mul_zero]
  · obtain ⟨ρ, hρ_opt⟩ := exists_maximizer_Qn one_pos (p := p) hg0.le hg1.le
    have hIc : Real.log 2 * coherentInfoN (gadcCh g p) 1 ρ = Qn 1 g p := by
      simpa using hρ_opt
    have h01 : ρ.mat 0 1 = 0 := huniq hQpos ρ hIc
    have ⟨hx0, hx1, _, _, h00, h11, h10, _, _⟩ := qubit_state_params ρ
    set x := (ρ.mat 1 1).re
    have h00' : ρ.mat 0 0 = ((1 - x : ℝ) : ℂ) := h00
    have h11' : ρ.mat 1 1 = (x : ℂ) := h11
    have hρ_eq : ρ = diagState x hx0 hx1 := by
      cases ρ with
      | mk mat hpsd htr =>
        dsimp only at h00' h11' h10 h01
        congr 1
        ext i j; fin_cases i <;> fin_cases j <;> simp [diagState, h00', h11', h10, h01]
    exact ⟨x, hx0, hx1, by rw [← hρ_eq]; exact hIc⟩

private lemma hy0_le_half_aux {g' p' : ℝ} (hg'0 : 0 < g') (hg'1 : g' < 1 / 2)
    (hp'0 : 0 < p') (hp'1 : p' ≤ 1 / 2) :
    let a' := g' * (1 - p'); let b' := 1 - a'; let c' := g' * p'; let d' := 1 - c'
    let t0' := Real.sqrt (c' * d' / (a' * b'))
    (c' + b' * t0') / (1 + t0') ≤ 1 / 2 := by
  intro a' b' c' d' t0'
  have ha' : 0 < a' := mul_pos hg'0 (by linarith)
  have hb' : 0 < b' := by dsimp only [b', a']; nlinarith
  have hc' : 0 < c' := mul_pos hg'0 hp'0
  have hd' : 0 < d' := by dsimp only [d', c']; nlinarith
  have ht0' : 0 < t0' := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  have hca : c' ≤ a' := by dsimp only [c', a']; nlinarith
  have hac1 : a' + c' < 1 := by dsimp only [a', c']; linarith
  have hdiff : (d' - c') ^ 2 * (a' * b') - (b' - a') ^ 2 * (c' * d') = (a' - c') * (1 - a' - c') := by
    dsimp only [b', d']; ring
  have hsq : ((b' - a') * t0') ^ 2 ≤ (d' - c') ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [mul_div_assoc', div_le_iff₀ (mul_pos ha' hb')]
    nlinarith
  have hba : 0 < b' - a' := by dsimp only [b', a']; nlinarith
  have hdc : 0 < d' - c' := by dsimp only [d', c']; nlinarith
  have hlin : (b' - a') * t0' ≤ d' - c' := by nlinarith [mul_pos hba ht0']
  dsimp only [b', d'] at hlin ⊢; linarith

private lemma div_one_add_le_of_le_div_one_sub {t x : ℝ} (ht : 0 < t) (hx1 : x < 1)
    (hle : t ≤ x / (1 - x)) : t / (1 + t) ≤ x := by
  rw [div_le_iff₀ (by linarith)]
  have := (le_div_iff₀ (by linarith : 0 < 1 - x)).mp hle
  nlinarith

private lemma mul_one_sub_le_of_le {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    a * (1 - a) ≤ b * (1 - b) := by nlinarith

private lemma convex_comb_mono {x₁ x' cp bp cq bq : ℝ} (hx₁0 : 0 < x₁) (hx'1 : x' < 1)
    (hx_lt : x₁ < x') (hc : cp < cq) (hb : bp < bq) (hcb : cq < bq) :
    (1 - x₁) * cp + x₁ * bp ≤ (1 - x') * cq + x' * bq := by nlinarith

set_option maxHeartbeats 800000 in
/-- Fixed-`K` diagonal transport step: for `K > 0`, `0 < p < q ≤ 1/2`, and any mixed diagonal
input `x ∈ (0, 1)` with nonnegative coherent information at `(g_K(p), p)`, there exists a mixed
diagonal input `x' ∈ (0, 1)` at `(g_K(q), q)` with strictly larger coherent information. -/
private theorem fixed_K_diagonal_step {K : ℝ} (hK : 0 < K)
    {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q ≤ 1 / 2)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hnn : 0 ≤ Real.log 2 * coherentInfoN (gadcCh (gOfK K p) p) 1 (diagState x hx0.le hx1.le)) :
    ∃ x' : ℝ, ∃ hx'0 : 0 < x', ∃ hx'1 : x' < 1,
      Real.log 2 * coherentInfoN (gadcCh (gOfK K p) p) 1 (diagState x hx0.le hx1.le) <
        Real.log 2 * coherentInfoN (gadcCh (gOfK K q) q) 1 (diagState x' hx'0.le hx'1.le) := by
    have hq0 : 0 < q := by linarith
    set gp := gOfK K p
    set gq := gOfK K q
    have hgp0 : 0 < gp := gOfK_pos hK.le hp0.le (by linarith)
    have hgp1 : gp < 1 / 2 := gOfK_lt_half hK hp0 (by linarith)
    have hgq0 : 0 < gq := gOfK_pos hK.le hq0.le (by linarith)
    have hgq1 : gq < 1 / 2 := gOfK_lt_half hK hq0 (by linarith)
    have ⟨hg_lt, ha_lt, hc_lt, hηh_lt⟩ := fixed_K_parameter_monotonicity hK hp0 hpq hq1
    -- Define odds parameters `t0_p, v_p` at `p`, clip `v_p` to `[0, v_half(p)]` (so `y_p ≤ 1/2`),
    -- then transport to `q` at the same `v` (or clipped to `y_q = 1/2` if `y_q > 1/2`).
    -- Actually even simpler: we only need `D_q(x') ≥ D_p(x)` and `z_q(x') / D_q(x') > z_p(x) / D_p(x)`!
    -- Let `y_p = c_p + η_p x`. Notice `D_p = y_p (1 - y_p)`.
    -- Let `v_p = ln((x/(1-x)) / t0_p)`.
    -- At `q`, pick `v' ≥ 0` so that `y_q(v') = min(1/2, max(y_q(0), y_p))`? Wait:
    -- Let's follow `main.tex` lines 298–300 verbatim!
    -- 1. First clip `x` at `p` to `[x_0(p), x_half(p)]` where `x_0(p)` has `v = 0` and `x_half(p)` has `y = 1/2`:
    --    - At `v = 0`, `t0_p = √(c_p d_p / (a_p b_p))`, `x0_p = t0_p / (1 + t0_p)`, and
    --      `y0_p = c_p + η_p x0_p ≤ 1/2` (since `c_p ≤ a_p` for `p ≤ 1/2`).
    --    - At `x_half(p) = (1/2 - c_p) / η_p`, `y = 1/2`, so `D = 1/4` (maximum possible!).
    --    - If `x < x0_p`, replacing `x` by `x0_p` makes `v` move from `< 0` to `0` (so `cosh v` decreases, `z/D` increases) AND `y` moves closer to `1/2` (so `D` increases)!
    --    - If `x > x_half(p)`, replacing `x` by `x_half(p)` makes `v` move closer to `0` (since `v_half ≥ 0`, `cosh v` decreases, `z/D` increases) AND `y` moves to `1/2` (`D = 1/4` increases)!
    -- 2. Now for `x₁ ∈ [x0_p, x_half(p)]` (so `v₁ ≥ 0` and `y₁ ≤ 1/2`), evaluate at `q`:
    --    - Since `t0_q > t0_p` (`c_q > c_p`, `a_q < a_p`, both `< 1/2`), at `v = v₁` we have `t_q = t0_q e^{v₁} > t0_p e^{v₁} = t_p`, so `x_q > x₁`, and `y_q = (1 - x_q) c_q + x_q b_q > (1 - x₁) c_p + x₁ b_p = y₁`!
    --    - If `y_q ≤ 1/2`, take `x' = x_q` (then `y₁ < y_q ≤ 1/2`, so `D' = y_q(1-y_q) > y₁(1-y₁) = D₁ ≥ D`, AND `cosh v' = cosh v₁` while `η_q/h_q < η_p/h_p`, so `D'/z' < D₁/z₁ ≤ D/z`, i.e., `z'/D' > z/D`!).
    --    - If `y_q > 1/2`, take `x' = (1/2 - c_q) / η_q` (where `y_q(x') = 1/2`, so `D' = 1/4 ≥ D`, AND `0 ≤ v' < v₁`, so `cosh v' ≤ cosh v₁` while `η_q/h_q < η_p/h_p`, so `D'/z' < D₁/z₁ ≤ D/z`, i.e., `z'/D' > z/D`!).
    set ap := gp * (1 - p); set bp := 1 - ap; set cp := gp * p; set dp := 1 - cp; set ηp := 1 - gp
    set aq := gq * (1 - q); set bq := 1 - aq; set cq := gq * q; set dq := 1 - cq; set ηq := 1 - gq
    have hap : 0 < ap := by dsimp only [ap]; nlinarith
    have hbp : 0 < bp := by dsimp only [bp, ap]; nlinarith
    have hcp : 0 < cp := by dsimp only [cp]; nlinarith
    have hdp : 0 < dp := by dsimp only [dp, cp]; nlinarith
    have haq : 0 < aq := by dsimp only [aq]; nlinarith
    have hbq : 0 < bq := by dsimp only [bq, aq]; nlinarith
    have hcq : 0 < cq := by dsimp only [cq]; nlinarith
    have hdq : 0 < dq := by dsimp only [dq, cq]; nlinarith
    have hηp : 0 < ηp := by dsimp only [ηp]; linarith
    have hηq : 0 < ηq := by dsimp only [ηq]; linarith
    set t0p := Real.sqrt (cp * dp / (ap * bp))
    set t0q := Real.sqrt (cq * dq / (aq * bq))
    have ht0p : 0 < t0p := Real.sqrt_pos.mpr (by positivity)
    have ht0q : 0 < t0q := Real.sqrt_pos.mpr (by positivity)
    -- `t0p ≤ 1` (since `cp ≤ ap ≤ 1/2` ⇒ `cp(1-cp) ≤ ap(1-ap)`) and `t0p < t0q ≤ 1`!
    have ht0p_le1 : t0p ≤ 1 := by
      dsimp only [t0p]; rw [Real.sqrt_le_one, div_le_one (mul_pos hap hbp)]
      have hca : cp ≤ ap := by dsimp only [cp, ap]; nlinarith
      have ha_half : ap < 1 / 2 := by dsimp only [ap]; nlinarith
      nlinarith
    have ht0q_le1 : t0q ≤ 1 := by
      dsimp only [t0q]; rw [Real.sqrt_le_one, div_le_one (mul_pos haq hbq)]
      have hca : cq ≤ aq := by dsimp only [cq, aq]; nlinarith
      have ha_half : aq < 1 / 2 := by dsimp only [aq]; nlinarith
      nlinarith
    have ht0_lt : t0p < t0q := by
      dsimp only [t0p, t0q]
      apply Real.sqrt_lt_sqrt (by positivity)
      rw [div_lt_div_iff₀ (mul_pos hap hbp) (mul_pos haq hbq)]
      have hc_half : cq < 1 / 2 := by dsimp only [cq]; nlinarith
      have ha_half : ap < 1 / 2 := by dsimp only [ap]; nlinarith
      have hcd_lt : cp * dp < cq * dq := by
        dsimp only [dp, dq]; exact mul_one_sub_strictMono hc_lt hc_half
      have hab_lt : aq * bq < ap * bp := by
        dsimp only [bp, bq]; exact mul_one_sub_strictMono ha_lt ha_half
      exact mul_lt_mul'' hcd_lt hab_lt (mul_pos hcp hdp).le (mul_pos haq hbq).le
    -- Step 1: clip `t = x / (1 - x)` at `p` into `[t0p, thalf_p]`
    set tp := x / (1 - x)
    have htp : 0 < tp := div_pos hx0 (by linarith)
    set x_half_p := (1 / 2 - cp) / ηp
    have hxhp0 : 0 < x_half_p := div_pos (by dsimp only [cp]; nlinarith) hηp
    have hxhp1 : x_half_p < 1 := by
      dsimp only [x_half_p, cp, ηp]; rw [div_lt_one hηp]; nlinarith
    set t_half_p := x_half_p / (1 - x_half_p)
    have hthp : 0 < t_half_p := div_pos hxhp0 (by linarith)
    have ht0p_le_thp : t0p ≤ t_half_p := by
      have hy0 := hy0_le_half_aux hgp0 hgp1 hp0 (by linarith)
      dsimp only at hy0
      have h1 : (cp + bp * t0p) / (1 + t0p) = cp + ηp * (t0p / (1 + t0p)) := by
        dsimp only [bp, ap, cp, ηp]; field_simp [(show 1 + t0p ≠ 0 by linarith)]; ring
      rw [h1] at hy0
      have hx0_le : t0p / (1 + t0p) ≤ x_half_p := by
        dsimp only [x_half_p]; rw [le_div_iff₀ hηp]; linarith
      rw [show t_half_p = x_half_p / (1 - x_half_p) by rfl]
      rw [le_div_iff₀ (by linarith)]
      have := (div_le_iff₀ (by linarith : 0 < 1 + t0p)).mp hx0_le
      nlinarith
    set t₁ := max t0p (min tp t_half_p)
    have ht₁_ge : t0p ≤ t₁ := le_max_left _ _
    have ht₁_le : t₁ ≤ t_half_p := max_le ht0p_le_thp (min_le_right _ _)
    have ht₁_pos : 0 < t₁ := lt_of_lt_of_le ht0p ht₁_ge
    set x₁ := t₁ / (1 + t₁)
    have hx₁0 : 0 < x₁ := div_pos ht₁_pos (by linarith)
    have hx₁1 : x₁ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have ht₁_eq : x₁ / (1 - x₁) = t₁ := by
      dsimp only [x₁]; field_simp [(show 1 + t₁ ≠ 0 by linarith)]; ring
    -- Step 2: transport `t₁` to `q` at `v = ln(t₁ / t0p) ≥ 0`, then clip to `t_half_q`
    set t_cand := t0q * (t₁ / t0p)
    have htcand_ge : t0q ≤ t_cand := by
      dsimp only [t_cand]; exact le_mul_of_one_le_right ht0q.le ((one_le_div ht0p).mpr ht₁_ge)
    set x_half_q := (1 / 2 - cq) / ηq
    have hxhq0 : 0 < x_half_q := div_pos (by dsimp only [cq]; nlinarith) hηq
    have hxhq1 : x_half_q < 1 := by
      dsimp only [x_half_q, cq, ηq]; rw [div_lt_one hηq]; nlinarith
    set t_half_q := x_half_q / (1 - x_half_q)
    have ht0q_le_thq : t0q ≤ t_half_q := by
      have hy0 := hy0_le_half_aux hgq0 hgq1 hq0 hq1
      dsimp only at hy0
      have h1 : (cq + bq * t0q) / (1 + t0q) = cq + ηq * (t0q / (1 + t0q)) := by
        dsimp only [bq, aq, cq, ηq]; field_simp [(show 1 + t0q ≠ 0 by linarith)]; ring
      rw [h1] at hy0
      have hx0_le : t0q / (1 + t0q) ≤ x_half_q := by
        dsimp only [x_half_q]; rw [le_div_iff₀ hηq]; linarith
      rw [show t_half_q = x_half_q / (1 - x_half_q) by rfl, le_div_iff₀ (by linarith)]
      have := (div_le_iff₀ (by linarith : 0 < 1 + t0q)).mp hx0_le
      nlinarith
    set t' := min t_cand t_half_q
    have ht'_ge : t0q ≤ t' := le_min htcand_ge ht0q_le_thq
    have ht'_le_cand : t' ≤ t_cand := min_le_left _ _
    have ht'_le_half : t' ≤ t_half_q := min_le_right _ _
    have ht'_pos : 0 < t' := lt_of_lt_of_le ht0q ht'_ge
    set x' := t' / (1 + t')
    have hx'0 : 0 < x' := div_pos ht'_pos (by linarith)
    have hx'1 : x' < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have ht'_eq : x' / (1 - x') = t' := by
      dsimp only [x']; field_simp [(show 1 + t' ≠ 0 by linarith)]; ring
    -- Check `D_p(x) ≤ D_q(x')`!
    have hD_le : (cp + ηp * x) * (1 - (cp + ηp * x)) ≤ (cq + ηq * x') * (1 - (cq + ηq * x')) := by
      -- First `y(x) → y(x₁)` increases `y(1-y)` since `y(x₁) = max(y0_p, min(y(x), 1/2))`!
      have hy_x1_le_half : cp + ηp * x₁ ≤ 1 / 2 := by
        have hx1_le : x₁ ≤ x_half_p := div_one_add_le_of_le_div_one_sub ht₁_pos hxhp1 ht₁_le
        have hhalf : cp + ηp * x_half_p = 1 / 2 := by dsimp only [x_half_p]; field_simp [hηp.ne']; ring
        have hle := add_le_add_left (mul_le_mul_of_nonneg_left hx1_le hηp.le) cp
        linarith
      have hD_clip : (cp + ηp * x) * (1 - (cp + ηp * x)) ≤ (cp + ηp * x₁) * (1 - (cp + ηp * x₁)) := by
        by_cases h1 : tp < t0p
        · have ht1_eq : t₁ = t0p := by
            dsimp only [t₁]; rw [min_eq_left (le_trans h1.le ht0p_le_thp), max_eq_left h1.le]
          have hx_lt : x < x₁ := by
            dsimp only [x₁]; rw [lt_div_iff₀ (by linarith), ht1_eq]
            have h1' := (div_lt_iff₀ (by linarith : 0 < 1 - x)).mp h1
            linarith
          have hy_lt : cp + ηp * x < cp + ηp * x₁ := add_lt_add_right (mul_lt_mul_of_pos_left hx_lt hηp) cp
          exact mul_one_sub_le_of_le hy_lt.le hy_x1_le_half
        · by_cases h2 : t_half_p < tp
          · have ht1_eq : t₁ = t_half_p := by
              dsimp only [t₁]; rw [min_eq_right h2.le, max_eq_right ht0p_le_thp]
            have hx1_eq : x₁ = x_half_p := by
              dsimp only [x₁]; rw [ht1_eq]
              dsimp only [t_half_p]; field_simp [(show 1 - x_half_p ≠ 0 by linarith)]; ring
            rw [hx1_eq, show cp + ηp * x_half_p = 1 / 2 by dsimp only [x_half_p]; field_simp [hηp.ne']; ring]
            have hq := mul_one_sub_le_quarter (cp + ηp * x)
            linarith
          · have ht1_eq : t₁ = tp := by
              dsimp only [t₁]; rw [min_eq_left (not_lt.mp h2), max_eq_right (not_lt.mp h1)]
            have hx1_eq : x₁ = x := by
              dsimp only [x₁]; rw [ht1_eq]; dsimp only [tp]
              field_simp [(show 1 - x ≠ 0 by linarith)]; ring
            rw [hx1_eq]
      -- Next `y_p(x₁) ≤ y_q(x') ≤ 1/2`, so `y_p(x₁)(1-y_p(x₁)) ≤ y_q(x')(1-y_q(x'))`!
      have hy'_le_half : cq + ηq * x' ≤ 1 / 2 := by
        have hx'_le : x' ≤ x_half_q := div_one_add_le_of_le_div_one_sub ht'_pos hxhq1 ht'_le_half
        have hhalf : cq + ηq * x_half_q = 1 / 2 := by dsimp only [x_half_q]; field_simp [hηq.ne']; ring
        have hle := add_le_add_left (mul_le_mul_of_nonneg_left hx'_le hηq.le) cq
        linarith
      have hy_ge : cp + ηp * x₁ ≤ cq + ηq * x' := by
        by_cases hclip : t_cand ≤ t_half_q
        · have ht'_eq_cand : t' = t_cand := min_eq_left hclip
          have ht_lt : t₁ < t' := by
            rw [ht'_eq_cand]; dsimp only [t_cand]
            have : 1 < t0q / t0p := (one_lt_div ht0p).mpr ht0_lt
            have h1 : t0q * (t₁ / t0p) = t₁ * (t0q / t0p) := by ring
            rw [h1]; exact lt_mul_of_one_lt_right ht₁_pos this
          have hx_lt : x₁ < x' := by
            dsimp only [x₁, x']
            rw [div_lt_div_iff₀ (add_pos one_pos ht₁_pos) (add_pos one_pos ht'_pos)]
            have h1 : t₁ * (1 + t') = t₁ + t₁ * t' := by ring
            have h2 : t' * (1 + t₁) = t' + t₁ * t' := by ring
            rw [h1, h2]
            exact add_lt_add_left ht_lt (t₁ * t')
          have h1 : cp + ηp * x₁ = (1 - x₁) * cp + x₁ * bp := by dsimp only [ηp, bp, ap, cp]; ring
          have h2 : cq + ηq * x' = (1 - x') * cq + x' * bq := by dsimp only [ηq, bq, aq, cq]; ring
          rw [h1, h2]
          have hbp_lt_bq : bp < bq := sub_lt_sub_left ha_lt 1
          have hcq_lt_bq : cq < bq := by
            have hsum : aq + cq = gq := by dsimp only [aq, cq]; ring
            dsimp only [bq]; linarith only [hsum, hgq1]
          exact convex_comb_mono hx₁0 hx'1 hx_lt hc_lt hbp_lt_bq hcq_lt_bq
        · have ht'_eq_half : t' = t_half_q := min_eq_right (le_of_not_ge hclip)
          have hx'_eq : x' = x_half_q := by
            dsimp only [x']; rw [ht'_eq_half]
            dsimp only [t_half_q]; field_simp [(show 1 - x_half_q ≠ 0 by linarith)]; ring
          rw [hx'_eq, show cq + ηq * x_half_q = 1 / 2 by dsimp only [x_half_q]; field_simp [hηq.ne']; ring]
          exact hy_x1_le_half
      exact le_trans hD_clip (mul_one_sub_le_of_le hy_ge hy'_le_half)
    -- Check `z_p(x) / D_p(x) < z_q(x') / D_q(x')` via `diagonal_odds_formula`!
    have ⟨hDp_eq, hDz_p⟩ := diagonal_odds_formula hgp0 (by linarith) hp0 (by linarith) hx0 hx1
    have ⟨hDq_eq, hDz_q⟩ := diagonal_odds_formula hgq0 (by linarith) hq0 (by linarith) hx'0 hx'1
    -- `cosh(ln(t'/t0q)) ≤ cosh(ln(t₁/t0p)) ≤ cosh(ln(tp/t0p))`!
    have hcosh_le : Real.cosh (Real.log (t' / t0q)) ≤ Real.cosh (Real.log (tp / t0p)) := by
      have h1 : 1 ≤ t' / t0q := (one_le_div ht0q).mpr ht'_ge
      have h2 : t' / t0q ≤ t₁ / t0p := by
        rw [div_le_iff₀ ht0q]
        have : t_cand = (t₁ / t0p) * t0q := by dsimp only [t_cand]; ring
        linarith
      have hlog_nonneg : 0 ≤ Real.log (t' / t0q) := Real.log_nonneg h1
      have hlog_le1 : Real.log (t' / t0q) ≤ Real.log (t₁ / t0p) :=
        Real.log_le_log (by positivity) h2
      have hlog_le2 : Real.log (t₁ / t0p) ≤ |Real.log (tp / t0p)| := by
        have h1_nn : 0 ≤ Real.log (t₁ / t0p) := Real.log_nonneg ((one_le_div ht0p).mpr ht₁_ge)
        by_cases hlt : tp < t0p
        · have ht1_eq : t₁ = t0p := by
            dsimp only [t₁]; rw [min_eq_left (le_trans hlt.le ht0p_le_thp), max_eq_left hlt.le]
          rw [ht1_eq, div_self ht0p.ne', Real.log_one]; exact abs_nonneg _
        · have ht1_le_tp : t₁ ≤ tp := by
            dsimp only [t₁]; exact max_le (not_lt.mp hlt) (min_le_left _ _)
          have hle := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ht1_le_tp ht0p.le)
          exact hle.trans (le_abs_self _)
      have habs : |Real.log (t' / t0q)| ≤ |Real.log (tp / t0p)| := by
        rw [abs_of_nonneg hlog_nonneg]; linarith
      rw [← Real.cosh_abs (Real.log (t' / t0q)), ← Real.cosh_abs (Real.log (tp / t0p))]
      exact Real.cosh_le_cosh.mpr (by simpa [abs_abs] using habs)
    -- Now `D_q / z_q < D_p / z_p` because `ηq / hq < ηp / hp` AND `cosh(v_q) ≤ cosh(v_p)`!
    set hp_val := gp ^ 2 * (p * (1 - p))
    set hq_val := gq ^ 2 * (q * (1 - q))
    set Dp := ηp * (x * (1 - x)) + gp * (p * (1 - p)) + gp * ηp * (x - p) ^ 2
    set Dq := ηq * (x' * (1 - x')) + gq * (q * (1 - q)) + gq * ηq * (x' - q) ^ 2
    set zp := hp_val * (x * (1 - x))
    set zq := hq_val * (x' * (1 - x'))
    have hDz_lt : Dq / zq < Dp / zp := by
      have hq_rw : Dq / zq = 2 + ηq / hq_val + 2 * Real.sqrt (1 + ηq / hq_val) * Real.cosh (Real.log (t' / t0q)) := by
        simpa only [ht'_eq, Dq, zq, hq_val, ηq, t0q, cq, dq, aq, bq] using hDz_q
      have hp_rw : Dp / zp = 2 + ηp / hp_val + 2 * Real.sqrt (1 + ηp / hp_val) * Real.cosh (Real.log (tp / t0p)) := by
        simpa only [Dp, zp, hp_val, ηp, tp, t0p, cp, dp, ap, bp] using hDz_p
      rw [hq_rw, hp_rw]
      have hsq_lt : Real.sqrt (1 + ηq / hq_val) < Real.sqrt (1 + ηp / hp_val) :=
        Real.sqrt_lt_sqrt
          (add_nonneg zero_le_one (div_nonneg hηq.le (mul_pos (pow_pos hgq0 2) (mul_pos hq0 (by linarith only [hq1]))).le))
          (by linarith only [hηh_lt])
      have hcosh_pos : 0 < Real.cosh (Real.log (t' / t0q)) := Real.cosh_pos _
      have h1 : 2 * Real.sqrt (1 + ηq / hq_val) * Real.cosh (Real.log (t' / t0q)) ≤
          2 * Real.sqrt (1 + ηq / hq_val) * Real.cosh (Real.log (tp / t0p)) :=
        mul_le_mul_of_nonneg_left hcosh_le (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      have h2 : 2 * Real.sqrt (1 + ηq / hq_val) * Real.cosh (Real.log (tp / t0p)) <
          2 * Real.sqrt (1 + ηp / hp_val) * Real.cosh (Real.log (tp / t0p)) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsq_lt (by norm_num : (0 : ℝ) < 2))
          (Real.cosh_pos _)
      linarith only [hηh_lt, h1, h2]
    have hDp0 : 0 < Dp := by
      rw [hDp_eq]
      have hy0 : 0 < gp * p + (1 - gp) * x :=
        add_pos (mul_pos hgp0 hp0) (mul_pos (by linarith only [hgp1]) hx0)
      have hy1 : gp * p + (1 - gp) * x < 1 := by
        have hgp_lt1 : gp < 1 := by linarith only [hgp1]
        have hp_lt1 : p < 1 := by linarith only [hpq, hq1]
        nlinarith only [hgp0, hgp_lt1, hp_lt1, hx1]
      exact mul_pos hy0 (sub_pos.mpr hy1)
    have hDq0 : 0 < Dq := by
      rw [hDq_eq]
      have hy0 : 0 < gq * q + (1 - gq) * x' :=
        add_pos (mul_pos hgq0 hq0) (mul_pos (by linarith only [hgq1]) hx'0)
      have hy1 : gq * q + (1 - gq) * x' < 1 := by
        have hgq_lt1 : gq < 1 := by linarith only [hgq1]
        have hq_lt1 : q < 1 := by linarith only [hq1]
        nlinarith only [hgq0, hgq_lt1, hq_lt1, hx'1]
      exact mul_pos hy0 (sub_pos.mpr hy1)
    have hzp0 : 0 < zp :=
      mul_pos (mul_pos (pow_pos hgp0 2) (mul_pos hp0 (by linarith only [hpq, hq1])))
        (mul_pos hx0 (by linarith only [hx1]))
    have hzq0 : 0 < zq :=
      mul_pos (mul_pos (pow_pos hgq0 2) (mul_pos hq0 (by linarith only [hq1])))
        (mul_pos hx'0 (by linarith only [hx'1]))
    have hzd_lt : zp / Dp < zq / Dq := by
      rw [div_lt_div_iff₀ hDp0 hDq0]
      rw [div_lt_div_iff₀ hzq0 hzp0] at hDz_lt
      linarith only [hDz_lt]
    -- Apply `gadc_one_use_coherentInfo_eq_F` and `sign_change_comparison`!
    obtain ⟨d₁, d₂, hd10, hd11, hd20, hd21, hd_prod, hd_sum, hIc_p⟩ :=
      gadc_one_use_coherentInfo_eq_F hgp0 (by linarith only [hgp1]) hp0 (by linarith only [hpq, hq1])
        (diagState x hx0.le hx1.le) (by simp [diagState]; exact mul_pos hx0 (by linarith only [hx1]))
    obtain ⟨d₁', d₂', hd1'0, hd1'1, hd2'0, hd2'1, hd'_prod, hd'_sum, hIc_q⟩ :=
      gadc_one_use_coherentInfo_eq_F hgq0 (by linarith only [hgq1]) hq0 (by linarith only [hq1])
        (diagState x' hx'0.le hx'1.le) (by simp [diagState]; exact mul_pos hx'0 (by linarith only [hx'1]))
    simp only [diagState, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Complex.ofReal_re, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] at hd_prod hd_sum hIc_p hd'_prod hd'_sum hIc_q
    have hDp1 : Dp ≤ 1 / 4 := by rw [hDp_eq]; exact mul_one_sub_le_quarter _
    have hDq1 : Dq ≤ 1 / 4 := by rw [hDq_eq]; exact mul_one_sub_le_quarter _
    have hKp : Kparam gp p = K := Kparam_gOfK hK hp0 (by linarith only [hpq, hq1])
    have hKq : Kparam gq q = K := Kparam_gOfK hK hq0 (by linarith only [hq1])
    have hzkp : zp * K = (1 - 2 * gp) * (x * (1 - x)) := by
      rw [← hKp]; unfold Kparam; dsimp only [zp, hp_val]
      field_simp [hgp0.ne', hp0.ne', (show 1 - p ≠ 0 by linarith only [hpq, hq1])]
    have hzkq : zq * K = (1 - 2 * gq) * (x' * (1 - x')) := by
      rw [← hKq]; unfold Kparam; dsimp only [zq, hq_val]
      field_simp [hgq0.ne', hq0.ne', (show 1 - q ≠ 0 by linarith only [hq1])]
    have hcomp := sign_change_comparison hK hDp0 hDp1 hd10 hd11 hd20 hd21 hd_prod
      (by rw [hzkp]; exact hd_sum) hDq0 hDq1 hd1'0 hd1'1 hd2'0 hd2'1 hd'_prod
      (by rw [hzkq]; exact hd'_sum) (by rw [hDp_eq, hDq_eq]; exact hD_le) hzd_lt.le
    have hgt := hcomp.2.2 (Or.inr hzd_lt)
    refine ⟨x', hx'0, hx'1, ?_⟩
    dsimp only [diagState] at hnn ⊢
    rw [hIc_p, hIc_q]
    rw [hIc_p] at hnn
    exact lt_of_le_of_lt (le_mul_of_one_le_left hnn hcomp.1) hgt

set_option maxHeartbeats 400000 in
/-- **Theorem 2, Part 2 (Fixed-`K` Monotonicity & Symmetric-Bath Formula `(eq:sym)`):**
for `K > 0` and `0 < p < q ≤ 1/2`:
1. `Q₁(g_K(p), p) ≤ Q₁(g_K(q), q)`, with strict inequality if `Q₁(g_K(p), p) > 0`.
2. For `u = g_K(1/2)` and `q_u = (1 - √(1 - u)) / 2`,
   `Q₁(g_K(p), p) ≤ Q₁(u, 1/2) = max(0, ln 2 - 2 H_b(q_u))`. -/
theorem theorem2_fixed_K_ordering {K : ℝ} (hK : 0 < K) :
    (∀ p q : ℝ, 0 < p → p < q → q ≤ 1 / 2 →
      Qn 1 (gOfK K p) p ≤ Qn 1 (gOfK K q) q ∧
      (0 < Qn 1 (gOfK K p) p → Qn 1 (gOfK K p) p < Qn 1 (gOfK K q) q)) ∧
    (∀ p : ℝ, 0 < p → p ≤ 1 / 2 →
      let u := gOfK K (1 / 2)
      let qu := (1 - Real.sqrt (1 - u)) / 2
      Qn 1 (gOfK K p) p ≤ Qn 1 u (1 / 2) ∧
      Qn 1 u (1 / 2) = max 0 (Real.log 2 - 2 * hb qu)) := by
  -- Deduce Part 2a (`Qn 1 (gOfK K p) p ≤ Qn 1 (gOfK K q) q` and strict from positive)
  have hpart1 : ∀ p q : ℝ, 0 < p → p < q → q ≤ 1 / 2 →
      Qn 1 (gOfK K p) p ≤ Qn 1 (gOfK K q) q ∧
      (0 < Qn 1 (gOfK K p) p → Qn 1 (gOfK K p) p < Qn 1 (gOfK K q) q) := by
    intro p q hp0 hpq hq1
    have hstrict : 0 < Qn 1 (gOfK K p) p → Qn 1 (gOfK K p) p < Qn 1 (gOfK K q) q := by
      intro hpos
      have hgp0 := gOfK_pos hK.le hp0.le (by linarith)
      have hgp1 := gOfK_lt_half hK hp0 (by linarith)
      obtain ⟨x, hx0, hx1, hx_eq⟩ := (theorem2_diagonal_optimality hgp0 (by linarith) hp0 (by linarith)).1
      have hx_pos : 0 < x := by
        rcases eq_or_lt_of_le hx0 with rfl | hgt
        · exfalso
          have h0 := coherentInfoN_diagState_zero (gadcCh (gOfK K p) p) hx0 hx1
          rw [h0, mul_zero] at hx_eq; linarith
        · exact hgt
      have hx_lt1 : x < 1 := by
        rcases eq_or_lt_of_le hx1 with rfl | hlt
        · exfalso
          have h0 := coherentInfoN_diagState_one (gadcCh (gOfK K p) p) hx0 hx1
          rw [h0, mul_zero] at hx_eq; linarith
        · exact hlt
      obtain ⟨x', hx'0, hx'1, hlt⟩ := fixed_K_diagonal_step hK hp0 hpq hq1 hx_pos hx_lt1 (by linarith)
      have hle : Real.log 2 * coherentInfoN (gadcCh (gOfK K q) q) 1 (diagState x' hx'0.le hx'1.le) ≤
          Qn 1 (gOfK K q) q := by
        unfold Qn
        have := le_coherentInfoRegN (gadcCh (gOfK K q) q) one_pos (diagState x' hx'0.le hx'1.le)
        simp only [Nat.cast_one, div_one] at this
        exact mul_le_mul_of_nonneg_left this (Real.log_pos (by norm_num)).le
      linarith
    refine ⟨?_, hstrict⟩
    rcases eq_or_lt_of_le (Qn_nonneg one_pos (gOfK K p) p) with h0 | hpos
    · rw [← h0]; exact Qn_nonneg one_pos _ _
    · exact (hstrict hpos).le
  refine ⟨hpart1, ?_⟩
  -- Part 2b: `Q₁(u, 1/2) = max(0, ln 2 - 2 H_b(qu))`
  intro p hp0 hp1 u qu
  have hu0 : 0 < u := gOfK_pos hK.le (by norm_num) (by norm_num)
  have hu1 : u < 1 / 2 := gOfK_lt_half hK (by norm_num) (by norm_num)
  have hle_sym : Qn 1 (gOfK K p) p ≤ Qn 1 u (1 / 2) := by
    rcases eq_or_lt_of_le hp1 with rfl | hlt
    · exact le_refl _
    · exact (hpart1 p (1 / 2) hp0 hlt (le_refl _)).1
  have hsym_eq : Qn 1 u (1 / 2) = max 0 (Real.log 2 - 2 * hb qu) := by
    -- Lower bound: `x = 1/2` gives `ln 2 - 2 H_b(qu)`!
    have hhalf_val : Real.log 2 * coherentInfoN (gadcCh u (1 / 2)) 1 (diagState (1 / 2) (by norm_num) (by norm_num)) =
        Real.log 2 - 2 * hb qu := by
      obtain ⟨d₁, d₂, hd10, hd11, hd20, hd21, hd_prod, hd_sum, hIc⟩ :=
        gadc_one_use_coherentInfo_eq_F (p := 1 / 2) hu0 (by linarith) (by norm_num) (by norm_num)
          (diagState (1 / 2) (by norm_num) (by norm_num)) (by simp [diagState]; norm_num)
      simp only [diagState, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        Complex.ofReal_re, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero] at hd_prod hd_sum hIc
      have hd12 : d₁ = u / 4 ∧ d₂ = u / 4 := by
        have hsq : (d₁ - d₂) ^ 2 = 0 := by nlinarith
        have heq : d₁ = d₂ := by nlinarith [sq_nonneg (d₁ - d₂)]
        exact ⟨by linarith, by linarith⟩
      dsimp only [diagState]
      rw [hIc, hd12.1, hd12.2]
      have hD_eq : (1 - u) * ((1 / 2 : ℝ) * (1 - 1 / 2)) + u * ((1 / 2 : ℝ) * (1 - 1 / 2)) +
          u * (1 - u) * ((1 / 2 : ℝ) - 1 / 2) ^ 2 = 1 / 4 := by ring
      rw [hD_eq]
      exact symmetric_bath_maximally_mixed_value hu0 hu1
    have hlb : max 0 (Real.log 2 - 2 * hb qu) ≤ Qn 1 u (1 / 2) := by
      apply max_le (Qn_nonneg one_pos u (1 / 2))
      rw [← hhalf_val]
      unfold Qn
      have := le_coherentInfoRegN (gadcCh u (1 / 2)) one_pos (diagState (1 / 2) (by norm_num) (by norm_num))
      simp only [Nat.cast_one, div_one] at this
      exact mul_le_mul_of_nonneg_left this (Real.log_pos (by norm_num)).le
    -- Upper bound: if `Qn 1 u (1/2) > 0`, pick diagonal maximizer `x ∈ (0, 1)` and compare to `x = 1/2`!
    have hub : Qn 1 u (1 / 2) ≤ max 0 (Real.log 2 - 2 * hb qu) := by
      rcases eq_or_lt_of_le (Qn_nonneg one_pos u (1 / 2)) with h0 | hpos
      · rw [← h0]; exact le_max_left _ _
      · obtain ⟨x, hx0, hx1, hx_eq⟩ := (theorem2_diagonal_optimality hu0 (by linarith) (by norm_num) (le_refl _)).1
        have hx_pos : 0 < x := by
          rcases eq_or_lt_of_le hx0 with rfl | hgt
          · exfalso
            have h0 := coherentInfoN_diagState_zero (gadcCh u (1 / 2)) hx0 hx1
            rw [h0, mul_zero] at hx_eq; linarith
          · exact hgt
        have hx_lt1 : x < 1 := by
          rcases eq_or_lt_of_le hx1 with rfl | hlt
          · exfalso
            have h0 := coherentInfoN_diagState_one (gadcCh u (1 / 2)) hx0 hx1
            rw [h0, mul_zero] at hx_eq; linarith
          · exact hlt
        obtain ⟨d₁, d₂, hd10, hd11, hd20, hd21, hd_prod, hd_sum, hIc⟩ :=
          gadc_one_use_coherentInfo_eq_F (p := 1 / 2) hu0 (by linarith) (by norm_num) (by norm_num)
            (diagState x hx0 hx1) (by simp [diagState]; exact mul_pos hx_pos (by linarith))
        simp only [diagState, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          Complex.ofReal_re, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          sub_zero] at hd_prod hd_sum hIc
        -- Compare `(D, z)` at `x` to `(1/4, u^2/16)` at `x = 1/2`!
        have ⟨hD_eq, hDz⟩ := diagonal_odds_formula (p := 1 / 2) hu0 (by linarith) (by norm_num) (by norm_num) hx_pos hx_lt1
        set D := (1 - u) * (x * (1 - x)) + u * ((1 / 2 : ℝ) * (1 - 1 / 2)) + u * (1 - u) * (x - 1 / 2) ^ 2
        set z := u ^ 2 * ((1 / 2 : ℝ) * (1 - 1 / 2)) * (x * (1 - x))
        have hD0 : 0 < D := by
          dsimp only [D]
          have h1 : 0 < (1 - u) * (x * (1 - x)) := mul_pos (by linarith) (mul_pos hx_pos (by linarith))
          have h2 : 0 < u * ((1 / 2 : ℝ) * (1 - 1 / 2)) := mul_pos hu0 (by norm_num)
          have h3 : 0 ≤ u * (1 - u) * (x - 1 / 2) ^ 2 := mul_nonneg (mul_nonneg hu0.le (by linarith)) (sq_nonneg _)
          linarith
        have hD1 : D ≤ 1 / 4 := by rw [hD_eq]; nlinarith [sq_nonneg (2 * (u * (1 / 2) + (1 - u) * x) - 1)]
        have hzd_le : z / D ≤ (u ^ 2 / 16) / (1 / 4) := by
          have hcosh_ge : 1 ≤ Real.cosh (Real.log (x / (1 - x) /
              Real.sqrt (u * (1 / 2) * (1 - u * (1 / 2)) / (u * (1 - 1 / 2) * (1 - u * (1 - 1 / 2)))))) :=
            Real.one_le_cosh _
          have hsym_odds : (1 / 4 : ℝ) / (u ^ 2 / 16) =
              2 + (1 - u) / (u ^ 2 * ((1 / 2 : ℝ) * (1 - 1 / 2))) +
              2 * Real.sqrt (1 + (1 - u) / (u ^ 2 * ((1 / 2 : ℝ) * (1 - 1 / 2)))) := by
            have hsq : 1 + (1 - u) / (u ^ 2 * ((1 / 2 : ℝ) * (1 - 1 / 2))) = ((2 - u) / u) ^ 2 := by
              field_simp [hu0.ne']; ring
            rw [hsq, Real.sqrt_sq (div_nonneg (by linarith) hu0.le)]
            field_simp [hu0.ne']; ring
          have hDz_ge : (1 / 4 : ℝ) / (u ^ 2 / 16) ≤ D / z := by
            rw [hsym_odds, show D / z = _ by rfl, hDz]
            have hmul := le_mul_of_one_le_right
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
                (Real.sqrt_nonneg (1 + (1 - u) / (u ^ 2 * ((1 / 2 : ℝ) * (1 - 1 / 2))))))
              hcosh_ge
            linarith
          have hz0 : 0 < z := by dsimp only [z]; exact mul_pos (by positivity) (mul_pos hx_pos (by linarith))
          rw [div_le_div_iff₀ hD0 (by norm_num)]
          rw [div_le_div_iff₀ (by positivity) hz0] at hDz_ge
          linarith
        have hKu : Kparam u (1 / 2) = K := Kparam_gOfK hK (by norm_num) (by norm_num)
        have hzk : z * K = (1 - 2 * u) * (x * (1 - x)) := by
          rw [← hKu]; unfold Kparam; dsimp only [z]; field_simp [hu0.ne']
        have hsum' : u / 4 + u / 4 = 1 / 4 - (u ^ 2 / 16) * K := by
          rw [← hKu]; unfold Kparam; field_simp [hu0.ne']; ring
        have hcomp := sign_change_comparison hK hD0 hD1 hd10 hd11 hd20 hd21 hd_prod
          (by rw [hzk]; exact hd_sum) (by norm_num) (le_refl _) (by linarith) (by linarith)
          (by linarith) (by linarith) (by ring : u / 4 * (u / 4) = u ^ 2 / 16) hsum' hD1 hzd_le
        rw [symmetric_bath_maximally_mixed_value hu0 hu1] at hcomp
        rw [← hx_eq]
        dsimp only [diagState]
        rw [hIc]
        have hm1 := hcomp.1
        have hle2 := hcomp.2.1
        rw [← hx_eq] at hpos
        dsimp only [diagState] at hpos
        rw [hIc] at hpos
        exact le_trans (le_trans (le_mul_of_one_le_left hpos.le hm1) hle2) (le_max_right 0 _)
    exact le_antisymm hub hlb
  exact ⟨hle_sym, hsym_eq⟩

/-- Rescaled one-use cutoff `K_cut(p) = Kparam (gammaN 1 p) p`. -/
noncomputable def Kcut (p : ℝ) : ℝ := Kparam (gammaN 1 p) p

set_option maxHeartbeats 400000 in
/-- **Theorem 2, Part 3 (`γ₁(1/2) = g₀`, `K_cut` continuous & strictly decreasing, universal sharp cutoff `K₀`):** -/
theorem theorem2_Kcut_and_universal_cutoff :
    gammaN 1 (1 / 2) = g0 ∧
    Kcut (1 / 2) = K0 ∧
    ContinuousOn Kcut (Set.Ioc (0 : ℝ) (1 / 2)) ∧
    StrictAntiOn Kcut (Set.Ioc (0 : ℝ) (1 / 2)) ∧
    (∀ p K : ℝ, 0 < p → p ≤ 1 / 2 → 0 < K → K ≤ K0 → Qn 1 (gOfK K p) p = 0) ∧
    (∀ K : ℝ, K0 < K → 0 < Qn 1 (gOfK K (1 / 2)) (1 / 2)) := by
  -- 1. `gammaN 1 (1/2) = g0`
  have hg0_pos : 0 < g0 := by linarith [g0_bounds.1]
  have hg0_lt_half : g0 < 1 / 2 := by linarith [g0_bounds.2]
  have hγ_half : gammaN 1 (1 / 2) = g0 := by
    have hlt_iff : ∀ u : ℝ, 0 < u → u < 1 / 2 → (0 < Qn 1 u (1 / 2) ↔ u < g0) := by
      intro u hu0 hu1
      have hK_pos : 0 < Kparam u (1 / 2) := by
        unfold Kparam; exact div_pos (by linarith) (by positivity)
      have hu_eq : gOfK (Kparam u (1 / 2)) (1 / 2) = u := gOfK_Kparam hu0 hu1 (by norm_num) (by norm_num)
      have hsym := (theorem2_fixed_K_ordering hK_pos).2 (1 / 2) (by norm_num) (le_refl _)
      rw [hu_eq] at hsym
      rw [hsym.2, lt_max_iff]
      simp only [lt_self_iff_false, false_or]
      exact (symmetric_bath_zero_at_g0 hu0 hu1).1
    have hγ_range := gammaN_pos_le_half one_pos (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      have hpos := (Qn_pos_iff_lt_gammaN one_pos (by norm_num) (by norm_num) hg0_pos.le (by linarith)).mpr hgt
      exact (lt_irrefl g0) ((hlt_iff g0 hg0_pos hg0_lt_half).mp hpos)
    · by_contra hlt; push Not at hlt
      have h0 := (gammaN_mem_and_eq_zero one_pos (p := 1 / 2) (by norm_num) (by norm_num)).2
      have hpos := (hlt_iff (gammaN 1 (1 / 2)) hγ_range.1 (by linarith)).mpr hlt
      linarith
  -- 2. `Kcut (1/2) = K0`
  have hKcut_half : Kcut (1 / 2) = K0 := by
    unfold Kcut; rw [hγ_half]
    unfold Kparam K0; ring
  -- 3. `0 < K ≤ K0 → Qn 1 (gOfK K p) p = 0` and sharpness `K0 < K → 0 < Qn 1 (gOfK K (1/2)) (1/2)`
  have hconv : ∀ p K : ℝ, 0 < p → p ≤ 1 / 2 → 0 < K → K ≤ K0 → Qn 1 (gOfK K p) p = 0 := by
    intro p K hp0 hp1 hK0 hK_le
    have hsym := (theorem2_fixed_K_ordering hK0).2 p hp0 hp1
    have hu0 : 0 < gOfK K (1 / 2) := gOfK_pos hK0.le (by norm_num) (by norm_num)
    have hu1 : gOfK K (1 / 2) < 1 / 2 := gOfK_lt_half hK0 (by norm_num) (by norm_num)
    have hge_g0 : g0 ≤ gOfK K (1 / 2) := by
      rw [← gOfK_K0_half]
      rcases eq_or_lt_of_le hK_le with rfl | hlt
      · exact le_refl _
      · exact (gOfK_strictAnti_K (by norm_num) (by norm_num) hK0.le hlt).le
    have hle0 : Real.log 2 - 2 * hb ((1 - Real.sqrt (1 - gOfK K (1 / 2))) / 2) ≤ 0 :=
      (symmetric_bath_zero_at_g0 hu0 hu1).2.mpr hge_g0
    have hsym0 : Qn 1 (gOfK K (1 / 2)) (1 / 2) = 0 := by rw [hsym.2, max_eq_left hle0]
    exact le_antisymm (hsym.1.trans_eq hsym0) (Qn_nonneg one_pos _ _)
  have hsharp : ∀ K : ℝ, K0 < K → 0 < Qn 1 (gOfK K (1 / 2)) (1 / 2) := by
    intro K hK_gt
    have hK0_pos : 0 < K0 := by unfold K0; exact div_pos (by linarith) (by positivity)
    have hK_pos : 0 < K := lt_trans hK0_pos hK_gt
    have hsym := (theorem2_fixed_K_ordering hK_pos).2 (1 / 2) (by norm_num) (le_refl _)
    have hu0 : 0 < gOfK K (1 / 2) := gOfK_pos hK_pos.le (by norm_num) (by norm_num)
    have hu1 : gOfK K (1 / 2) < 1 / 2 := gOfK_lt_half hK_pos (by norm_num) (by norm_num)
    have hlt_g0 : gOfK K (1 / 2) < g0 := by
      rw [← gOfK_K0_half]
      exact gOfK_strictAnti_K (by norm_num) (by norm_num) hK0_pos.le hK_gt
    have hpos : 0 < Real.log 2 - 2 * hb ((1 - Real.sqrt (1 - gOfK K (1 / 2))) / 2) :=
      (symmetric_bath_zero_at_g0 hu0 hu1).1.mpr hlt_g0
    rw [hsym.2, lt_max_iff]; exact Or.inr hpos
  -- 4. `StrictAntiOn Kcut (Ioc 0 (1/2))` using Lemma 1 (`lemma1_mixed_at_threshold`) + fixed-`K` step!
  have hanti : StrictAntiOn Kcut (Set.Ioc (0 : ℝ) (1 / 2)) := by
    intro p hp q hq hpq
    -- First show `gammaN 1 p < 1/2` for all `p ∈ (0, 1/2]`:
    -- Wait: `Qn 1 (gOfK K0 p) p = 0`, so `gammaN 1 p ≤ gOfK K0 p < 1/2`!!
    -- (We don't even need `HjpwSsaEquality` to get `gammaN 1 p < 1/2`!)
    have hK0_pos : 0 < K0 := by unfold K0; exact div_pos (by linarith) (by positivity)
    have hγp_le : gammaN 1 p ≤ gOfK K0 p := by
      have h0 := hconv p K0 hp.1 hp.2 hK0_pos (le_refl _)
      exact (Qn_eq_zero_iff_ge_gammaN one_pos hp.1.le (by linarith [hp.2])
        (gOfK_pos hK0_pos.le hp.1.le (by linarith [hp.2])).le
        (by linarith [gOfK_lt_half hK0_pos hp.1 (by linarith [hp.2])])).mp h0
    have hγp_lt_half : gammaN 1 p < 1 / 2 := lt_of_le_of_lt hγp_le (gOfK_lt_half hK0_pos hp.1 (by linarith [hp.2]))
    have hγp_pos : 0 < gammaN 1 p := (gammaN_pos_le_half one_pos hp.1.le (by linarith [hp.2])).1
    have hγq_le : gammaN 1 q ≤ gOfK K0 q := by
      have h0 := hconv q K0 hq.1 hq.2 hK0_pos (le_refl _)
      exact (Qn_eq_zero_iff_ge_gammaN one_pos hq.1.le (by linarith [hq.2])
        (gOfK_pos hK0_pos.le hq.1.le (by linarith [hq.2])).le
        (by linarith [gOfK_lt_half hK0_pos hq.1 (by linarith [hq.2])])).mp h0
    have hγq_lt_half : gammaN 1 q < 1 / 2 := lt_of_le_of_lt hγq_le (gOfK_lt_half hK0_pos hq.1 (by linarith [hq.2]))
    have hγq_pos : 0 < gammaN 1 q := (gammaN_pos_le_half one_pos hq.1.le (by linarith [hq.2])).1
    set Kp := Kcut p
    have hKp_pos : 0 < Kp := by
      dsimp only [Kp, Kcut, Kparam]
      exact div_pos (by linarith) (mul_pos (pow_pos hγp_pos 2) (mul_pos hp.1 (by linarith [hp.2])))
    -- By Lemma 1, at `g = gammaN 1 p = gOfK Kp p`, there is a mixed witness `ρ` with `I_c = 0`!
    obtain ⟨ρ, hmix, hzero⟩ := lemma1_mixed_at_threshold one_pos hp.1 hp.2
    -- `ρ` must be diagonal (otherwise dephasing gives `I_c > 0`, contradicting `Q₁(γ₁(p), p) = 0`)!
    have ⟨hx0, hx1, _, _, _, _, _, _, hmix_iff⟩ := qubit_state_params ρ
    have hr_pos : 0 < (ρ.mat 1 1).re * (1 - (ρ.mat 1 1).re) - ‖ρ.mat 0 1‖ ^ 2 := hmix_iff.mp hmix
    have h01 : ρ.mat 0 1 = 0 := by
      by_contra hne
      have hcSq_pos : 0 < ‖ρ.mat 0 1‖ ^ 2 := by positivity
      have hx_pos : 0 < (ρ.mat 1 1).re := by nlinarith
      have hx_lt1 : (ρ.mat 1 1).re < 1 := by nlinarith
      obtain ⟨d₁, d₂, hd10, hd11, hd20, hd21, hd_prod, hd_sum, hIc_ρ⟩ :=
        gadc_one_use_coherentInfo_eq_F hγp_pos (by linarith) hp.1 (by linarith [hp.2]) ρ hr_pos
      let ρd := diagState (ρ.mat 1 1).re hx0 hx1
      obtain ⟨d₁', d₂', hd1'0, hd1'1, hd2'0, hd2'1, hd'_prod, hd'_sum, hIc_ρd⟩ :=
        gadc_one_use_coherentInfo_eq_F hγp_pos (by linarith) hp.1 (by linarith [hp.2]) ρd
          (by simp [ρd, diagState]; exact mul_pos hx_pos (by linarith))
      simp only [ρd, diagState, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        Complex.ofReal_re, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero] at hd'_prod hd'_sum hIc_ρd
      have ⟨hD_lt, hzd_lt⟩ := dephasing_increases_D_and_z_div_D hγp_pos (by linarith) hp.1 (by linarith [hp.2])
        hx_pos hx_lt1 hcSq_pos hr_pos
      set h := gammaN 1 p ^ 2 * (p * (1 - p))
      set r := (ρ.mat 1 1).re * (1 - (ρ.mat 1 1).re) - ‖ρ.mat 0 1‖ ^ 2
      set r' := (ρ.mat 1 1).re * (1 - (ρ.mat 1 1).re)
      set D := (1 - gammaN 1 p) * r + gammaN 1 p * (p * (1 - p)) + gammaN 1 p * (1 - gammaN 1 p) * ((ρ.mat 1 1).re - p) ^ 2
      set D' := (1 - gammaN 1 p) * r' + gammaN 1 p * (p * (1 - p)) + gammaN 1 p * (1 - gammaN 1 p) * ((ρ.mat 1 1).re - p) ^ 2
      have hzk : h * r * Kp = (1 - 2 * gammaN 1 p) * r := by
        dsimp only [Kp, Kcut, Kparam, h]; field_simp [hγp_pos.ne', hp.1.ne', (show 1 - p ≠ 0 by linarith [hp.2])]
      have hzk' : h * r' * Kp = (1 - 2 * gammaN 1 p) * r' := by
        dsimp only [Kp, Kcut, Kparam, h]; field_simp [hγp_pos.ne', hp.1.ne', (show 1 - p ≠ 0 by linarith [hp.2])]
      have hD0 : 0 < D := by
        dsimp only [D]
        have h1 : 0 < (1 - gammaN 1 p) * r := mul_pos (by linarith) hr_pos
        have h2 : 0 < gammaN 1 p * (p * (1 - p)) := mul_pos hγp_pos (mul_pos hp.1 (by linarith [hp.2]))
        have h3 : 0 ≤ gammaN 1 p * (1 - gammaN 1 p) * ((ρ.mat 1 1).re - p) ^ 2 :=
          mul_nonneg (mul_nonneg hγp_pos.le (by linarith)) (sq_nonneg _)
        linarith
      have hD1 : D ≤ 1 / 4 := by
        have h1 := gadc_output_det_formula (gammaN 1 p) p (ρ.mat 1 1).re (‖ρ.mat 0 1‖ ^ 2)
        dsimp only at h1
        have h2 : (gammaN 1 p * p + (1 - gammaN 1 p) * (ρ.mat 1 1).re) * (1 - gammaN 1 p * p - (1 - gammaN 1 p) * (ρ.mat 1 1).re) ≤ 1 / 4 := by
          simpa [sub_sub] using mul_one_sub_le_quarter (gammaN 1 p * p + (1 - gammaN 1 p) * (ρ.mat 1 1).re)
        have h3 : 0 ≤ (1 - gammaN 1 p) * ‖ρ.mat 0 1‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        dsimp only [D, r]; linarith
      have hD'1 : D' ≤ 1 / 4 := by
        have h1 := gadc_output_det_formula (gammaN 1 p) p (ρ.mat 1 1).re 0
        dsimp only at h1
        have h2 : (gammaN 1 p * p + (1 - gammaN 1 p) * (ρ.mat 1 1).re) * (1 - gammaN 1 p * p - (1 - gammaN 1 p) * (ρ.mat 1 1).re) ≤ 1 / 4 := by
          simpa [sub_sub] using mul_one_sub_le_quarter (gammaN 1 p * p + (1 - gammaN 1 p) * (ρ.mat 1 1).re)
        dsimp only [D', r']; linarith
      have hcomp := sign_change_comparison hKp_pos hD0 hD1 hd10 hd11 hd20 hd21 hd_prod
        (by rw [hzk]; exact hd_sum) (by linarith) hD'1 hd1'0 hd1'1 hd2'0 hd2'1 hd'_prod
        (by rw [hzk']; exact hd'_sum) hD_lt.le hzd_lt.le
      have hgt := hcomp.2.2 (Or.inl hD_lt)
      rw [hzero, mul_zero] at hIc_ρ
      have hpos_d : 0 < Real.log 2 * coherentInfoN (gadcCh (gammaN 1 p) p) 1 ρd := by
        dsimp only [ρd, diagState]
        rw [hIc_ρd]
        rw [← hIc_ρ, mul_zero] at hgt
        exact hgt
      have hQ_pos : 0 < Qn 1 (gammaN 1 p) p := by
        unfold Qn
        have := le_coherentInfoRegN (gadcCh (gammaN 1 p) p) one_pos ρd
        simp only [Nat.cast_one, div_one] at this
        have := mul_le_mul_of_nonneg_left this (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
        linarith
      linarith [(gammaN_mem_and_eq_zero one_pos hp.1.le (by linarith [hp.2])).2]
    -- Now `ρ` is a mixed diagonal state with `I_c = 0` at `gOfK Kp p`; increasing `p` to `q` at fixed `Kp`
    -- gives a strictly positive witness at `gOfK Kp q`, hence `gOfK Kp q < gammaN 1 q`, hence `Kcut q < Kp`!
    have hρ_eq : ρ = diagState (ρ.mat 1 1).re hx0 hx1 := by
      have ⟨_, _, _, _, h00, h11, h10, _, _⟩ := qubit_state_params ρ
      set x := (ρ.mat 1 1).re
      have h00' : ρ.mat 0 0 = ((1 - x : ℝ) : ℂ) := h00
      have h11' : ρ.mat 1 1 = (x : ℂ) := h11
      cases ρ with
      | mk mat hpsd htr =>
        dsimp only at h00' h11' h10 h01
        congr 1
        ext i j; fin_cases i <;> fin_cases j <;> simp [diagState, h00', h11', h10, h01]
    have hx_pos : 0 < (ρ.mat 1 1).re := by rw [h01, norm_zero, zero_pow (by norm_num), sub_zero] at hr_pos; nlinarith
    have hx_lt1 : (ρ.mat 1 1).re < 1 := by rw [h01, norm_zero, zero_pow (by norm_num), sub_zero] at hr_pos; nlinarith
    have hgKp_eq : gOfK Kp p = gammaN 1 p := gOfK_Kparam hγp_pos hγp_lt_half hp.1 (by linarith [hp.2])
    have hnn_p : 0 ≤ Real.log 2 * coherentInfoN (gadcCh (gOfK Kp p) p) 1 (diagState (ρ.mat 1 1).re hx_pos.le hx_lt1.le) := by
      rw [hgKp_eq, ← hρ_eq, hzero, mul_zero]
    obtain ⟨x', hx'0, hx'1, hlt_q⟩ := fixed_K_diagonal_step hKp_pos hp.1 hpq hq.2 hx_pos hx_lt1 hnn_p
    rw [hgKp_eq, ← hρ_eq, hzero, mul_zero] at hlt_q
    have hQq_pos : 0 < Qn 1 (gOfK Kp q) q := by
      unfold Qn
      have := le_coherentInfoRegN (gadcCh (gOfK Kp q) q) one_pos (diagState x' hx'0.le hx'1.le)
      simp only [Nat.cast_one, div_one] at this
      have := mul_le_mul_of_nonneg_left this (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
      linarith
    have hg_lt_γq : gOfK Kp q < gammaN 1 q :=
      (Qn_pos_iff_lt_gammaN one_pos hq.1.le (by linarith [hq.2])
        (gOfK_pos hKp_pos.le hq.1.le (by linarith [hq.2])).le
        (by linarith [gOfK_lt_half hKp_pos hq.1 (by linarith [hq.2])])).mp hQq_pos
    -- Since `gOfK · q` is strictly decreasing on `[0, ∞)` and `gOfK (Kcut q) q = gammaN 1 q`,
    -- `gOfK Kp q < gOfK (Kcut q) q` implies `Kcut q < Kp`!
    have hKq_pos : 0 < Kcut q := by
      unfold Kcut Kparam
      exact div_pos (by linarith) (mul_pos (pow_pos hγq_pos 2) (mul_pos hq.1 (by linarith [hq.2])))
    have hgKq_eq : gOfK (Kcut q) q = gammaN 1 q := gOfK_Kparam hγq_pos hγq_lt_half hq.1 (by linarith [hq.2])
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq, hgKq_eq] at hg_lt_γq; exact lt_irrefl _ hg_lt_γq
    · have hgt := gOfK_strictAnti_K hq.1 (by linarith [hq.2]) hKp_pos.le hlt
      rw [hgKq_eq] at hgt; linarith
  -- 5. Continuity of `Kcut` on `(0, 1/2]` from continuity of `gammaN 1` (`gammaN_logOdds_modulus_and_continuity`)!
  have hcont : ContinuousOn Kcut (Set.Ioc (0 : ℝ) (1 / 2)) := by
    have hγ_cont := (gammaN_logOdds_modulus_and_continuity one_pos).2
    unfold Kcut Kparam
    refine ContinuousOn.div ?_ ?_ ?_
    · exact continuousOn_const.sub (continuousOn_const.mul hγ_cont)
    · exact (hγ_cont.pow 2).mul (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
    · intro p hp
      have hγp0 := (gammaN_pos_le_half one_pos hp.1.le (by linarith [hp.2])).1
      have h1p : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_lt hp.2 (by norm_num))
      exact (mul_pos (pow_pos hγp0 2) (mul_pos hp.1 h1p)).ne'
  exact ⟨hγ_half, hKcut_half, hcont, hanti, hconv, hsharp⟩

end InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem2Full
