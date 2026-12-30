import InfoTheory.PaperProofs.PauliHashingGapSupport.CitedInputs
import InfoTheory.PaperProofs.PauliHashingGapSupport.Lemma1Inductive
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Matrix Square Root, Polar Decomposition, and Uhlmann Fidelity

Provides the finite-dimensional linear-algebraic foundation for `FidelityProps.lean` and
Proposition 1 (Item 8):
- `matSqrt_isHermitian`, `matSqrt_posSemidef`, `matSqrt_mul_self`, `matSqrt_unitary_conj`.
- `polar_decomp`: polar decomposition `A = W * matSqrt (Aᴴ * A)` with `Wᴴ * W = 1`.
- `rootFidelity_eq_trace_matSqrt`, `norm_trace_mul_le_of_contraction`,
  `norm_trace_le_rootFidelity`, `exists_unitary_rootFidelity`,
  `rootFidelity_bounds`, `rootFidelity_unitary_conj`, `rootFidelity_symm`.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Basic properties of `matSqrt` -/

theorem matSqrt_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    (matSqrt A).IsHermitian := by
  unfold matSqrt; rw [dite_eq_left hA.isHermitian]
  let U : Matrix (Fin d) (Fin d) ℂ := hA.isHermitian.eigenvectorUnitary
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2; ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]

theorem matSqrt_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    (matSqrt A).PosSemidef := by
  unfold matSqrt; rw [dite_eq_left hA.isHermitian]
  let U : Matrix (Fin d) (Fin d) ℂ := hA.isHermitian.eigenvectorUnitary
  have hd : (Matrix.diagonal (fun i => ((Real.sqrt (max (hA.isHermitian.eigenvalues i) 0) : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; intro i
    rw [Complex.le_def]; exact ⟨Real.sqrt_nonneg _, rfl⟩
  exact hd.mul_mul_conjTranspose_same U

theorem matSqrt_mul_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    matSqrt A * matSqrt A = A := by
  unfold matSqrt; rw [dite_eq_left hA.isHermitian]
  let U : Matrix (Fin d) (Fin d) ℂ := hA.isHermitian.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2
  have hspec : A = U * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hA.isHermitian.spectral_theorem
  calc (U * Matrix.diagonal (fun i => ((Real.sqrt (max (hA.isHermitian.eigenvalues i) 0) : ℝ) : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i => ((Real.sqrt (max (hA.isHermitian.eigenvalues i) 0) : ℝ) : ℂ)) * Uᴴ)
      = U * Matrix.diagonal (fun i => ((Real.sqrt (max (hA.isHermitian.eigenvalues i) 0) : ℝ) : ℂ)) *
          (Uᴴ * U) *
          Matrix.diagonal (fun i => ((Real.sqrt (max (hA.isHermitian.eigenvalues i) 0) : ℝ) : ℂ)) * Uᴴ := by
        simp [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => ((Real.sqrt (max (hA.isHermitian.eigenvalues i) 0) : ℝ) : ℂ)) *
          Matrix.diagonal (fun i => ((Real.sqrt (max (hA.isHermitian.eigenvalues i) 0) : ℝ) : ℂ))) * Uᴴ := by
        rw [hU'U, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
        congr 2; rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext i
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_max_right _ _),
          max_eq_left (hA.eigenvalues_nonneg i)]
    _ = A := hspec.symm

theorem matSqrt_unitary_conj {d : ℕ} {U A : Matrix (Fin d) (Fin d) ℂ}
    (hU'U : Uᴴ * U = 1) (hA : A.PosSemidef) :
    matSqrt (U * A * Uᴴ) = U * matSqrt A * Uᴴ := by
  have huniq : ∀ {B C : Matrix (Fin d) (Fin d) ℂ}, B.PosSemidef → C.PosSemidef → B * B = C * C → B = C := by
    intro B C hB hC hsq
    have hCH := hC.isHermitian
    have hBH := hB.isHermitian
    let VC : Matrix (Fin d) (Fin d) ℂ := hCH.eigenvectorUnitary
    let VB : Matrix (Fin d) (Fin d) ℂ := hBH.eigenvectorUnitary
    let DB : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => (hBH.eigenvalues i : ℂ))
    let DC : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun j => (hCH.eigenvalues j : ℂ))
    have hVB : VBᴴ * VB = 1 := Matrix.mem_unitaryGroup_iff'.mp hBH.eigenvectorUnitary.2
    have hVC : VC * VCᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hCH.eigenvectorUnitary.2
    have hVC' : VCᴴ * VC = 1 := Matrix.mem_unitaryGroup_iff'.mp hCH.eigenvectorUnitary.2
    have hB_spec : B = VB * DB * VBᴴ := by
      simpa [VB, DB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using hBH.spectral_theorem
    have hC_spec : C = VC * DC * VCᴴ := by
      simpa [VC, DC, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using hCH.spectral_theorem
    have hent : VBᴴ * B * VC = VBᴴ * C * VC := by
      have hsq' : VBᴴ * (B * B) * VC = VBᴴ * (C * C) * VC := by rw [hsq]
      have hB2 : VBᴴ * (B * B) * VC =
          Matrix.diagonal (fun i => ((hBH.eigenvalues i : ℂ) ^ 2)) * (VBᴴ * VC) := by
        calc VBᴴ * (B * B) * VC
            = (VBᴴ * VB) * DB * (VBᴴ * VB) * DB * (VBᴴ * VC) := by
              conv_lhs => rw [hB_spec]
              simp only [Matrix.mul_assoc]
          _ = (DB * DB) * (VBᴴ * VC) := by
              rw [hVB, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
          _ = _ := by
              congr 1; dsimp only [DB]; rw [Matrix.diagonal_mul_diagonal]
              congr 1; funext i; ring
      have hC2 : VBᴴ * (C * C) * VC =
          (VBᴴ * VC) * Matrix.diagonal (fun j => ((hCH.eigenvalues j : ℂ) ^ 2)) := by
        calc VBᴴ * (C * C) * VC
            = (VBᴴ * VC) * DC * (VCᴴ * VC) * DC * (VCᴴ * VC) := by
              conv_lhs => rw [hC_spec]
              simp only [Matrix.mul_assoc]
          _ = (VBᴴ * VC) * (DC * DC) := by
              rw [hVC', Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc]
          _ = _ := by
              congr 1; dsimp only [DC]; rw [Matrix.diagonal_mul_diagonal]
              congr 1; funext j; ring
      have hB1 : VBᴴ * B * VC = DB * (VBᴴ * VC) := by
        calc VBᴴ * B * VC = (VBᴴ * VB) * DB * (VBᴴ * VC) := by
              conv_lhs => rw [hB_spec]
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hVB, Matrix.one_mul]
      have hC1 : VBᴴ * C * VC = (VBᴴ * VC) * DC := by
        calc VBᴴ * C * VC = (VBᴴ * VC) * DC * (VCᴴ * VC) := by
              conv_lhs => rw [hC_spec]
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hVC', Matrix.mul_one]
      rw [hB1, hC1]; ext i j
      simp only [DB, DC, Matrix.diagonal_mul, Matrix.mul_diagonal]
      have hij := congrFun (congrFun (hB2.symm.trans (hsq'.trans hC2)) i) j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
      by_cases h0 : (VBᴴ * VC) i j = 0
      · simp [h0]
      · have hsq_eq : (hBH.eigenvalues i : ℂ) ^ 2 = (hCH.eigenvalues j : ℂ) ^ 2 :=
          mul_right_cancel₀ h0 (by rw [mul_comm ((VBᴴ * VC) i j)] at hij; exact hij)
        have hsq_re : hBH.eigenvalues i ^ 2 = hCH.eigenvalues j ^ 2 := by
          have := congrArg Complex.re hsq_eq
          simpa [← Complex.ofReal_pow] using this
        have heq_eig : hBH.eigenvalues i = hCH.eigenvalues j := by
          nlinarith [hB.eigenvalues_nonneg i, hC.eigenvalues_nonneg j]
        rw [heq_eig]; ring
    have hVB' : VB * VBᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hBH.eigenvectorUnitary.2
    calc B = (VB * VBᴴ) * B * (VC * VCᴴ) := by rw [hVB', hVC, Matrix.one_mul, Matrix.mul_one]
      _ = VB * (VBᴴ * B * VC) * VCᴴ := by simp only [Matrix.mul_assoc]
      _ = VB * (VBᴴ * C * VC) * VCᴴ := by rw [hent]
      _ = (VB * VBᴴ) * C * (VC * VCᴴ) := by simp only [Matrix.mul_assoc]
      _ = C := by rw [hVB', hVC, Matrix.one_mul, Matrix.mul_one]
  refine huniq (matSqrt_posSemidef (hA.mul_mul_conjTranspose_same U))
    ((matSqrt_posSemidef hA).mul_mul_conjTranspose_same U) ?_
  rw [matSqrt_mul_self (hA.mul_mul_conjTranspose_same U)]
  symm
  calc (U * matSqrt A * Uᴴ) * (U * matSqrt A * Uᴴ)
      = U * matSqrt A * (Uᴴ * U) * matSqrt A * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (matSqrt A * matSqrt A) * Uᴴ := by rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * A * Uᴴ := by rw [matSqrt_mul_self hA]

/-! ### Polar decomposition `A = W * matSqrt (Aᴴ * A)` -/

theorem polar_decomp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ∃ W : Matrix (Fin d) (Fin d) ℂ, Wᴴ * W = 1 ∧ A = W * matSqrt (Aᴴ * A) := by
  have hAHA : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hH := hAHA.isHermitian
  let V : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
  have hV'V : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hVV' : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  let σ : Fin d → ℝ := fun i => Real.sqrt (max (hH.eigenvalues i) 0)
  have hσ_sq : ∀ i, σ i ^ 2 = hH.eigenvalues i := fun i => by
    dsimp [σ]; rw [Real.sq_sqrt (le_max_right _ _), max_eq_left (hAHA.eigenvalues_nonneg i)]
  have hσ_nn : ∀ i, 0 ≤ σ i := fun i => Real.sqrt_nonneg _
  have hAV_gram : (A * V)ᴴ * (A * V) = Matrix.diagonal (fun i => ((σ i ^ 2 : ℝ) : ℂ)) := by
    have hspec : Aᴴ * A = V * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Vᴴ := by
      simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
    calc (A * V)ᴴ * (A * V)
        = Vᴴ * (Aᴴ * A) * V := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (Vᴴ * V) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Vᴴ * V) := by
          conv_lhs => rw [hspec]
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => ((σ i ^ 2 : ℝ) : ℂ)) := by
          rw [hV'V, Matrix.one_mul, Matrix.mul_one]; congr 1; funext i; rw [hσ_sq i]
  let s : Set (Fin d) := { i : Fin d | 0 < σ i }
  let u : Fin d → EuclideanSpace ℂ (Fin d) := fun i =>
    WithLp.toLp 2 (fun r => (((σ i)⁻¹ : ℝ) : ℂ) * (A * V) r i)
  have hu_ortho : Orthonormal ℂ (s.domRestrict u) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.domRestrict_apply, Set.domRestrict_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hgoal : (∑ r : Fin d, (u j).ofLp r * star (u i).ofLp r) =
        (((σ i)⁻¹ * (σ j)⁻¹ : ℝ) : ℂ) * ((A * V)ᴴ * (A * V)) i j := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [u, Matrix.conjTranspose_apply, Complex.star_def]; ring
    change (∑ r : Fin d, (u j).ofLp r * star (u i).ofLp r) = if (⟨i, hi⟩ : s) = ⟨j, hj⟩ then 1 else 0
    rw [hgoal, hAV_gram, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, ← Complex.ofReal_mul]
      have hpos : (0 : ℝ) < σ i := hi
      have : (σ i)⁻¹ * (σ i)⁻¹ * σ i ^ 2 = 1 := by field_simp [hpos.ne']
      rw [this, Complex.ofReal_one]
    · have hne2 : (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
      simp [hij, hne2]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = Fintype.card (Fin d) := by
    simp [finrank_euclideanSpace_fin]
  obtain ⟨b, hb⟩ := hu_ortho.exists_orthonormalBasis_extension_of_card_eq hcard
  let U : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun r i => b i r
  have hU'U : Uᴴ * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, Matrix.one_apply]
    have h2 := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h2
    simpa [mul_comm] using h2
  refine ⟨U * Vᴴ, ?_, ?_⟩
  · calc (U * Vᴴ)ᴴ * (U * Vᴴ) = V * (Uᴴ * U) * Vᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hU'U, Matrix.mul_one, hVV']
  · have hsqrt : matSqrt (Aᴴ * A) = V * Matrix.diagonal (fun i => (σ i : ℂ)) * Vᴴ := by
      unfold matSqrt; rw [dite_eq_left hH]
    rw [hsqrt]
    have hAV_eq : A * V = U * Matrix.diagonal (fun i => (σ i : ℂ)) := by
      ext r i
      simp only [Matrix.mul_diagonal, U, Matrix.of_apply]
      by_cases hi : 0 < σ i
      · have hbi : b i = u i := hb i hi
        rw [hbi]
        simp only [u, WithLp.ofLp_toLp]
        rw [mul_comm (((σ i)⁻¹ : ℝ) : ℂ), mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hi.ne',
          Complex.ofReal_one, mul_one]
      · have hσ0 : σ i = 0 := le_antisymm (not_lt.mp hi) (hσ_nn i)
        rw [hσ0, Complex.ofReal_zero, mul_zero]
        have hcol0 : ∑ r' : Fin d, Complex.normSq ((A * V) r' i) = 0 := by
          have hdiag := congrFun (congrFun hAV_gram i) i
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq,
            hσ0, zero_pow (by norm_num : 2 ≠ 0), Complex.ofReal_zero] at hdiag
          have hre := congrArg Complex.re hdiag
          rw [Complex.re_sum, Complex.zero_re] at hre
          rw [← hre]
          refine Finset.sum_congr rfl fun r' _ => ?_
          symm
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq, Matrix.mul_apply]
        have hr0 := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => Complex.normSq_nonneg _).mp hcol0 r (Finset.mem_univ r)
        exact Complex.normSq_eq_zero.mp hr0
    let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => (σ i : ℂ))
    calc A = (A * V) * Vᴴ := by rw [Matrix.mul_assoc, hVV', Matrix.mul_one]
      _ = U * D * Vᴴ := by rw [hAV_eq]
      _ = U * (Vᴴ * V) * D * Vᴴ := by rw [hV'V, Matrix.mul_one]
      _ = (U * Vᴴ) * (V * D * Vᴴ) := by simp only [Matrix.mul_assoc]

/-! ### Uhlmann's theorem and contraction bound for `rootFidelity` -/

/-- Exact trace-of-square-root formula for `rootFidelity ω ν`. -/
theorem rootFidelity_eq_trace_matSqrt {d : ℕ} {ω ν : Matrix (Fin d) (Fin d) ℂ}
    (hω : ω.PosSemidef) (hν : ν.PosSemidef) :
    (matSqrt (matSqrt ω * ν * matSqrt ω)).trace = (rootFidelity ω ν : ℂ) := by
  let M : Matrix (Fin d) (Fin d) ℂ := matSqrt ω * ν * matSqrt ω
  have hM_psd : M.PosSemidef := by
    have := hν.mul_mul_conjTranspose_same (matSqrt ω)
    rwa [(matSqrt_isHermitian hω).eq] at this
  have hMH : M.IsHermitian := hM_psd.isHermitian
  have h1 : rootFidelity ω ν = ∑ i : Fin d, Real.sqrt (max (hMH.eigenvalues i) 0) := by
    unfold rootFidelity; exact dite_eq_left hMH
  have h2 : matSqrt M =
      (hMH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun i => ((Real.sqrt (max (hMH.eigenvalues i) 0) : ℝ) : ℂ)) *
        (hMH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    unfold matSqrt; exact dite_eq_left hMH
  change (matSqrt M).trace = (rootFidelity ω ν : ℂ)
  rw [h1, h2]
  let U : Matrix (Fin d) (Fin d) ℂ := hMH.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hMH.eigenvectorUnitary.2
  rw [Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, Matrix.trace_diagonal, Complex.ofReal_sum]

/-- For any positive semidefinite `P` and any contraction `X` (`1 - Xᴴ * X ≥ 0`),
`‖(X * P).trace‖ ≤ P.trace.re`. -/
theorem norm_trace_mul_le_of_contraction {d : ℕ} {X P : Matrix (Fin d) (Fin d) ℂ}
    (hX : (1 - Xᴴ * X).PosSemidef) (hP : P.PosSemidef) :
    ‖(X * P).trace‖ ≤ P.trace.re := by
  have hPH := hP.isHermitian
  let V : Matrix (Fin d) (Fin d) ℂ := hPH.eigenvectorUnitary
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => (hPH.eigenvalues i : ℂ))
  have hV'V : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hPH.eigenvectorUnitary.2
  have hVV' : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hPH.eigenvectorUnitary.2
  have hspec : P = V * D * Vᴴ := by
    simpa [V, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hPH.spectral_theorem
  have htr_XP : (X * P).trace = ∑ i : Fin d, (Vᴴ * X * V) i i * (hPH.eigenvalues i : ℂ) := by
    have h1 : (X * P).trace = ((Vᴴ * X * V) * D).trace := by
      calc (X * P).trace
          = (X * (V * D * Vᴴ)).trace := by conv_lhs => rw [hspec]
        _ = (Vᴴ * (X * (V * D))).trace := by
            rw [← Matrix.mul_assoc X (V * D) Vᴴ, Matrix.trace_mul_comm]
        _ = ((Vᴴ * X * V) * D).trace := by simp only [Matrix.mul_assoc]
    rw [h1]
    simp [D, Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  have htr_P : P.trace.re = ∑ i : Fin d, hPH.eigenvalues i := by
    have := hPH.trace_eq_sum_eigenvalues
    simpa [Complex.re_sum] using congrArg Complex.re this
  have hdiag_le1 : ∀ i : Fin d, ‖(Vᴴ * X * V) i i‖ ≤ 1 := by
    intro i
    let Y := Vᴴ * X * V
    have hY_contr : (1 - Yᴴ * Y).PosSemidef := by
      have heq : 1 - Yᴴ * Y = Vᴴ * (1 - Xᴴ * X) * V := by
        symm
        calc Vᴴ * (1 - Xᴴ * X) * V
            = Vᴴ * V - Vᴴ * Xᴴ * X * V := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
          _ = 1 - Vᴴ * Xᴴ * (V * Vᴴ) * X * V := by rw [hV'V, hVV', Matrix.mul_one]
          _ = 1 - Yᴴ * Y := by
              dsimp only [Y]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [heq]; simpa using hX.mul_mul_conjTranspose_same Vᴴ
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hY_contr).2 (Pi.single i 1)
    have hdot : star (Pi.single i (1 : ℂ)) ⬝ᵥ (1 - Yᴴ * Y).mulVec (Pi.single i 1) =
        1 - ∑ r : Fin d, star (Y r i) * Y r i := by
      simp [Matrix.mulVec_single, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hdot] at hv
    have hre := (Complex.le_def.mp hv).1
    have hre_sq : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hsum_re : (∑ r : Fin d, star (Y r i) * Y r i).re = ∑ r : Fin d, ‖Y r i‖ ^ 2 := by
      rw [Complex.re_sum]; simp_rw [hre_sq]
    simp only [Complex.zero_re, Complex.sub_re, Complex.one_re, hsum_re] at hre
    have hterm : ‖Y i i‖ ^ 2 ≤ ∑ r : Fin d, ‖Y r i‖ ^ 2 :=
      Finset.single_le_sum (f := fun r => ‖Y r i‖ ^ 2) (fun r _ => sq_nonneg ‖Y r i‖) (Finset.mem_univ i)
    nlinarith [norm_nonneg (Y i i)]
  rw [htr_XP, htr_P]
  calc ‖∑ i : Fin d, (Vᴴ * X * V) i i * (hPH.eigenvalues i : ℂ)‖
      ≤ ∑ i : Fin d, ‖(Vᴴ * X * V) i i * (hPH.eigenvalues i : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i : Fin d, ‖(Vᴴ * X * V) i i‖ * hPH.eigenvalues i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP.eigenvalues_nonneg i)]
    _ ≤ ∑ i : Fin d, 1 * hPH.eigenvalues i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdiag_le1 i) (hP.eigenvalues_nonneg i)
    _ = ∑ i : Fin d, hPH.eigenvalues i := by simp

/-- **Uhlmann upper bound**: for any PSD `ω, ν` and any contraction `X` (`1 - Xᴴ * X ≥ 0`),
`‖(X * matSqrt ω * matSqrt ν).trace‖ ≤ rootFidelity ω ν`. -/
theorem norm_trace_le_rootFidelity {d : ℕ} {ω ν X : Matrix (Fin d) (Fin d) ℂ}
    (hω : ω.PosSemidef) (hν : ν.PosSemidef) (hX : (1 - Xᴴ * X).PosSemidef) :
    ‖(X * matSqrt ω * matSqrt ν).trace‖ ≤ rootFidelity ω ν := by
  let A := matSqrt ν * matSqrt ω
  obtain ⟨W, hW, hAW⟩ := polar_decomp A
  have hWW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  have hAHA_eq : Aᴴ * A = matSqrt ω * ν * matSqrt ω := by
    dsimp [A]
    rw [Matrix.conjTranspose_mul, (matSqrt_isHermitian hω).eq, (matSqrt_isHermitian hν).eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc (matSqrt ν) (matSqrt ν), matSqrt_mul_self hν,
      Matrix.mul_assoc]
  have hP_psd : (matSqrt (Aᴴ * A)).PosSemidef :=
    matSqrt_posSemidef (Matrix.posSemidef_conjTranspose_mul_self A)
  have hA_conj : matSqrt ω * matSqrt ν = matSqrt (Aᴴ * A) * Wᴴ := by
    have h1 := congrArg Matrix.conjTranspose hAW
    conv_rhs at h1 => rw [Matrix.conjTranspose_mul, hP_psd.isHermitian.eq]
    conv_lhs at h1 =>
      dsimp only [A]
      rw [Matrix.conjTranspose_mul, (matSqrt_isHermitian hω).eq, (matSqrt_isHermitian hν).eq]
    exact h1
  have htr_eq : (X * matSqrt ω * matSqrt ν).trace = ((Wᴴ * X) * matSqrt (Aᴴ * A)).trace := by
    calc (X * matSqrt ω * matSqrt ν).trace
        = (X * (matSqrt ω * matSqrt ν)).trace := by rw [Matrix.mul_assoc]
      _ = (X * (matSqrt (Aᴴ * A) * Wᴴ)).trace := by rw [hA_conj]
      _ = ((X * matSqrt (Aᴴ * A)) * Wᴴ).trace := by rw [Matrix.mul_assoc]
      _ = (Wᴴ * (X * matSqrt (Aᴴ * A))).trace := Matrix.trace_mul_comm _ _
      _ = ((Wᴴ * X) * matSqrt (Aᴴ * A)).trace := by rw [Matrix.mul_assoc]
  have hWX_contr : (1 - (Wᴴ * X)ᴴ * (Wᴴ * X)).PosSemidef := by
    have hmul : (Wᴴ * X)ᴴ * (Wᴴ * X) = Xᴴ * X := by
      calc (Wᴴ * X)ᴴ * (Wᴴ * X)
          = Xᴴ * (W * Wᴴ) * X := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = Xᴴ * X := by rw [hWW', Matrix.mul_one]
    rw [hmul]; exact hX
  rw [htr_eq]
  have hle := norm_trace_mul_le_of_contraction hWX_contr hP_psd
  have htrP : (matSqrt (Aᴴ * A)).trace.re = rootFidelity ω ν := by
    rw [hAHA_eq, rootFidelity_eq_trace_matSqrt hω hν, Complex.ofReal_re]
  rwa [htrP] at hle

/-- **Uhlmann attainment**: there exists a unitary `W` (`Wᴴ * W = 1`) such that
`(Wᴴ * matSqrt ω * matSqrt ν).trace = (rootFidelity ω ν : ℂ)`. -/
theorem exists_unitary_rootFidelity {d : ℕ} {ω ν : Matrix (Fin d) (Fin d) ℂ}
    (hω : ω.PosSemidef) (hν : ν.PosSemidef) :
    ∃ W : Matrix (Fin d) (Fin d) ℂ,
      Wᴴ * W = 1 ∧ (Wᴴ * matSqrt ω * matSqrt ν).trace = (rootFidelity ω ν : ℂ) := by
  let A := matSqrt ν * matSqrt ω
  obtain ⟨W, hW, hAW⟩ := polar_decomp A
  have hWW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  have hAHA_eq : Aᴴ * A = matSqrt ω * ν * matSqrt ω := by
    dsimp [A]
    rw [Matrix.conjTranspose_mul, (matSqrt_isHermitian hω).eq, (matSqrt_isHermitian hν).eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc (matSqrt ν) (matSqrt ν), matSqrt_mul_self hν,
      Matrix.mul_assoc]
  have hP_psd : (matSqrt (Aᴴ * A)).PosSemidef :=
    matSqrt_posSemidef (Matrix.posSemidef_conjTranspose_mul_self A)
  have hA_conj : matSqrt ω * matSqrt ν = matSqrt (Aᴴ * A) * Wᴴ := by
    have h1 := congrArg Matrix.conjTranspose hAW
    conv_rhs at h1 => rw [Matrix.conjTranspose_mul, hP_psd.isHermitian.eq]
    conv_lhs at h1 =>
      dsimp only [A]
      rw [Matrix.conjTranspose_mul, (matSqrt_isHermitian hω).eq, (matSqrt_isHermitian hν).eq]
    exact h1
  refine ⟨Wᴴ, by rw [Matrix.conjTranspose_conjTranspose]; exact hWW', ?_⟩
  rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hA_conj, ← Matrix.mul_assoc,
    Matrix.trace_mul_cycle, hW, Matrix.one_mul, hAHA_eq, rootFidelity_eq_trace_matSqrt hω hν]

/-- `0 ≤ rootFidelity ω ν ≤ 1` for density matrices `ω, ν`. -/
theorem rootFidelity_bounds {d : ℕ} (ω ν : DensityMatrix d) :
    0 ≤ rootFidelity ω.mat ν.mat ∧ rootFidelity ω.mat ν.mat ≤ 1 := by
  have hM_psd : (matSqrt ω.mat * ν.mat * matSqrt ω.mat).PosSemidef := by
    have := ν.posSemidef.mul_mul_conjTranspose_same (matSqrt ω.mat)
    rwa [(matSqrt_isHermitian ω.posSemidef).eq] at this
  have h0 : 0 ≤ rootFidelity ω.mat ν.mat := by
    unfold rootFidelity
    rw [dite_eq_left hM_psd.isHermitian]
    exact Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have h1 : rootFidelity ω.mat ν.mat ≤ 1 := by
    obtain ⟨W, hW, htr⟩ := exists_unitary_rootFidelity ω.posSemidef ν.posSemidef
    have hcs : Complex.normSq ((Wᴴ * matSqrt ω.mat * matSqrt ν.mat).trace) ≤ 1 := by
      let X := matSqrt ω.mat * W
      let Y := matSqrt ν.mat
      have htr_eq : (Wᴴ * matSqrt ω.mat * matSqrt ν.mat).trace =
          ∑ i : Fin d, ∑ j : Fin d, star (X j i) * Y j i := by
        have hXH : Xᴴ = Wᴴ * matSqrt ω.mat := by
          dsimp [X]; rw [Matrix.conjTranspose_mul, (matSqrt_isHermitian ω.posSemidef).eq]
        rw [← hXH]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]; rfl
      have hnormX : ∑ i : Fin d, ∑ j : Fin d, ‖X j i‖ ^ 2 = 1 := by
        have h1 : ((Xᴴ * X).trace).re = ∑ i : Fin d, ∑ j : Fin d, ‖X j i‖ ^ 2 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [← h1]
        have htrX : (Xᴴ * X).trace = 1 := by
          dsimp [X]
          rw [Matrix.conjTranspose_mul, (matSqrt_isHermitian ω.posSemidef).eq, Matrix.trace_mul_cycle]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc W Wᴴ, mul_eq_one_comm.mp hW, Matrix.one_mul, matSqrt_mul_self ω.posSemidef,
            ω.trace_one]
        rw [htrX]; simp
      have hnormY : ∑ i : Fin d, ∑ j : Fin d, ‖Y j i‖ ^ 2 = 1 := by
        have h1 : ((Yᴴ * Y).trace).re = ∑ i : Fin d, ∑ j : Fin d, ‖Y j i‖ ^ 2 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [← h1]
        have htrY : (Yᴴ * Y).trace = 1 := by
          dsimp [Y]; rw [(matSqrt_isHermitian ν.posSemidef).eq, matSqrt_mul_self ν.posSemidef, ν.trace_one]
        rw [htrY]; simp
      rw [Complex.normSq_eq_norm_sq, htr_eq]
      calc ‖∑ i : Fin d, ∑ j : Fin d, star (X j i) * Y j i‖ ^ 2
          ≤ (∑ i : Fin d, ∑ j : Fin d, ‖X j i‖ * ‖Y j i‖) ^ 2 := by
            have hle : ‖∑ i : Fin d, ∑ j : Fin d, star (X j i) * Y j i‖ ≤
                ∑ i : Fin d, ∑ j : Fin d, ‖X j i‖ * ‖Y j i‖ := by
              calc ‖∑ i : Fin d, ∑ j : Fin d, star (X j i) * Y j i‖
                  ≤ ∑ i : Fin d, ‖∑ j : Fin d, star (X j i) * Y j i‖ := norm_sum_le _ _
                _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖star (X j i) * Y j i‖ :=
                    Finset.sum_le_sum fun i _ => norm_sum_le _ _
                _ = ∑ i : Fin d, ∑ j : Fin d, ‖X j i‖ * ‖Y j i‖ := by
                    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                    rw [norm_mul, norm_star]
            exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = (∑ p : Fin d × Fin d, ‖X p.2 p.1‖ * ‖Y p.2 p.1‖) ^ 2 := by rw [Fintype.sum_prod_type]
        _ ≤ (∑ p : Fin d × Fin d, ‖X p.2 p.1‖ ^ 2) * (∑ p : Fin d × Fin d, ‖Y p.2 p.1‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = 1 := by rw [Fintype.sum_prod_type, Fintype.sum_prod_type, hnormX, hnormY, mul_one]
    rw [htr, Complex.normSq_ofReal] at hcs
    nlinarith
  exact ⟨h0, h1⟩

/-- Unitary invariance of `rootFidelity`. -/
theorem rootFidelity_unitary_conj {d : ℕ} {U ω ν : Matrix (Fin d) (Fin d) ℂ}
    (hU'U : Uᴴ * U = 1) (hω : ω.PosSemidef) (hν : ν.PosSemidef) :
    rootFidelity (U * ω * Uᴴ) (U * ν * Uᴴ) = rootFidelity ω ν := by
  have h1 : ((rootFidelity (U * ω * Uᴴ) (U * ν * Uᴴ) : ℝ) : ℂ) = ((rootFidelity ω ν : ℝ) : ℂ) := by
    rw [← rootFidelity_eq_trace_matSqrt (hω.mul_mul_conjTranspose_same U) (hν.mul_mul_conjTranspose_same U),
      ← rootFidelity_eq_trace_matSqrt hω hν, matSqrt_unitary_conj hU'U hω]
    have hconj : U * matSqrt ω * Uᴴ * (U * ν * Uᴴ) * (U * matSqrt ω * Uᴴ) =
        U * (matSqrt ω * ν * matSqrt ω) * Uᴴ := by
      calc U * matSqrt ω * Uᴴ * (U * ν * Uᴴ) * (U * matSqrt ω * Uᴴ)
          = U * matSqrt ω * (Uᴴ * U) * ν * (Uᴴ * U) * matSqrt ω * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (matSqrt ω * ν * matSqrt ω) * Uᴴ := by rw [hU'U]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    have hpsd : (matSqrt ω * ν * matSqrt ω).PosSemidef := by
      have := hν.mul_mul_conjTranspose_same (matSqrt ω)
      rwa [(matSqrt_isHermitian hω).eq] at this
    rw [hconj, matSqrt_unitary_conj hU'U hpsd, Matrix.trace_mul_cycle, hU'U, Matrix.one_mul]
  exact_mod_cast h1

/-- Symmetry `rootFidelity ω ν = rootFidelity ν ω`. -/
theorem rootFidelity_symm {d : ℕ} {ω ν : Matrix (Fin d) (Fin d) ℂ}
    (hω : ω.PosSemidef) (hν : ν.PosSemidef) :
    rootFidelity ω ν = rootFidelity ν ω := by
  apply le_antisymm
  · obtain ⟨W, hW, htr⟩ := exists_unitary_rootFidelity hω hν
    have hconj : (W * matSqrt ν * matSqrt ω).trace = (rootFidelity ω ν : ℂ) := by
      have h1 := congrArg star htr
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, (matSqrt_isHermitian hω).eq, (matSqrt_isHermitian hν).eq,
        ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Complex.star_def, Complex.conj_ofReal] at h1
      exact h1
    have hcontr : (1 - Wᴴ * W).PosSemidef := by rw [hW, sub_self]; exact Matrix.PosSemidef.zero
    have hle := norm_trace_le_rootFidelity hν hω hcontr
    rw [hconj, Complex.norm_real] at hle
    exact le_trans (le_abs_self _) hle
  · obtain ⟨W, hW, htr⟩ := exists_unitary_rootFidelity hν hω
    have hconj : (W * matSqrt ω * matSqrt ν).trace = (rootFidelity ν ω : ℂ) := by
      have h1 := congrArg star htr
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, (matSqrt_isHermitian hω).eq, (matSqrt_isHermitian hν).eq,
        ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Complex.star_def, Complex.conj_ofReal] at h1
      exact h1
    have hcontr : (1 - Wᴴ * W).PosSemidef := by rw [hW, sub_self]; exact Matrix.PosSemidef.zero
    have hle := norm_trace_le_rootFidelity hω hν hcontr
    rw [hconj, Complex.norm_real] at hle
    exact le_trans (le_abs_self _) hle

end

end InfoTheory.PaperProofs.PauliHashingGap
