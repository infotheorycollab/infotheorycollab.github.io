import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.PetzForms
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Damping
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Boundary
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.SkewedBkm
import InfoTheory.Bridge.Quantum

/-! Petz `χ²_κ` norms, primal-dual equivalence, Lemma 4 (exact single-copy
`χ²_κ`-contraction of `A_γ` at diagonal states), and complete Theorem 4
(universal single-copy SLD invariance, `n`-copy SLD global product-reference
failure, and Wigner-Yanase fixed-reference failure). -/

open scoped Matrix BigOperators Topology ComplexOrder
open Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

/-- A symmetric, positively homogeneous, normalized positive mean `m_κ(a, b) = b κ(a/b)`
associated to a symmetric Petz monotone metric. -/
structure PetzMean where
  m : ℝ → ℝ → ℝ
  pos : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < m a b
  symm : ∀ a b : ℝ, m a b = m b a
  homog : ∀ {c a b : ℝ}, 0 < c → 0 < a → 0 < b → m (c * a) (c * b) = c * m a b
  diag : ∀ {a : ℝ}, 0 < a → m a a = a

/-- The SLD mean `(a + b) / 2`. -/
def sldMean : PetzMean where
  m a b := (a + b) / 2
  pos ha hb := by linarith
  symm a b := by ring
  homog _ _ _ := by ring
  diag _ := by ring

/-- The Wigner-Yanase mean `((√a + √b) / 2)^2`. -/
def wyMean : PetzMean where
  m a b := ((Real.sqrt a + Real.sqrt b) / 2) ^ 2
  pos ha hb := sq_pos_of_pos (div_pos (add_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)) two_pos)
  symm a b := by ring
  homog {c a b} hc _ _ := by
    rw [Real.sqrt_mul hc.le, Real.sqrt_mul hc.le]
    have hsq : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc.le
    calc ((Real.sqrt c * Real.sqrt a + Real.sqrt c * Real.sqrt b) / 2) ^ 2
        = (Real.sqrt c) ^ 2 * ((Real.sqrt a + Real.sqrt b) / 2) ^ 2 := by ring
      _ = c * ((Real.sqrt a + Real.sqrt b) / 2) ^ 2 := by rw [hsq]
  diag {a} ha := by
    have hsq : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
    calc ((Real.sqrt a + Real.sqrt a) / 2) ^ 2 = (Real.sqrt a) ^ 2 := by ring
      _ = a := hsq

/-- The BKM (logarithmic) mean `L(a, b)`. -/
def bkmMean : PetzMean where
  m := logMean
  pos ha hb := logMean_pos ha hb
  symm := logMean_symm
  homog hc ha hb := logMean_mul_left hc ha hb
  diag _ := logMean_self _

/-- Unitary matrix of eigenvectors of a Hermitian matrix `τ`. -/
def hermEigUnitary {d : ℕ} {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.IsHermitian) :
    Matrix (Fin d) (Fin d) ℂ :=
  (hτ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)

theorem hermEigUnitary_mul_self {d : ℕ} {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.IsHermitian) :
    (hermEigUnitary hτ)ᴴ * hermEigUnitary hτ = 1 := by
  simpa [hermEigUnitary, Matrix.star_eq_conjTranspose] using
    Unitary.coe_star_mul_self hτ.eigenvectorUnitary

theorem hermEigUnitary_self_mul {d : ℕ} {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.IsHermitian) :
    hermEigUnitary hτ * (hermEigUnitary hτ)ᴴ = 1 := by
  simpa [hermEigUnitary, Matrix.star_eq_conjTranspose] using
    Unitary.coe_mul_star_self hτ.eigenvectorUnitary

theorem hermEigUnitary_diag {d : ℕ} {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.IsHermitian) :
    (hermEigUnitary hτ)ᴴ * τ * hermEigUnitary hτ =
      Matrix.diagonal (fun i => (hτ.eigenvalues i : ℂ)) := by
  have hspec : τ = hermEigUnitary hτ * Matrix.diagonal (fun i => (hτ.eigenvalues i : ℂ)) *
      (hermEigUnitary hτ)ᴴ := by
    simpa [hermEigUnitary, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hτ.spectral_theorem
  calc (hermEigUnitary hτ)ᴴ * τ * hermEigUnitary hτ
      = (hermEigUnitary hτ)ᴴ *
          (hermEigUnitary hτ * Matrix.diagonal (fun i => (hτ.eigenvalues i : ℂ)) *
            (hermEigUnitary hτ)ᴴ) * hermEigUnitary hτ := by rw [← hspec]
    _ = ((hermEigUnitary hτ)ᴴ * hermEigUnitary hτ) *
          Matrix.diagonal (fun i => (hτ.eigenvalues i : ℂ)) *
          ((hermEigUnitary hτ)ᴴ * hermEigUnitary hτ) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i => (hτ.eigenvalues i : ℂ)) := by
          rw [hermEigUnitary_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- The primal squared Petz `χ²_κ`-norm `‖X‖²_{κ, τ}` for a positive-definite state `τ`. -/
def petzPrimalNormSq {d : ℕ} (M : PetzMean) (τ : Matrix (Fin d) (Fin d) ℂ)
    (hτ : τ.PosDef) (X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  weightedMatrixForm (fun i j => (M.m (hτ.isHermitian.eigenvalues i) (hτ.isHermitian.eigenvalues j))⁻¹)
    ((hermEigUnitary hτ.isHermitian)ᴴ * X * hermEigUnitary hτ.isHermitian)

/-- The dual squared Petz `χ²_κ`-norm `‖Y‖²_{J_τ^κ}` for a positive-definite state `τ`. -/
def petzDualNormSq {d : ℕ} (M : PetzMean) (τ : Matrix (Fin d) (Fin d) ℂ)
    (hτ : τ.PosDef) (Y : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  weightedMatrixForm (fun i j => M.m (hτ.isHermitian.eigenvalues i) (hτ.isHermitian.eigenvalues j))
    ((hermEigUnitary hτ.isHermitian)ᴴ * Y * hermEigUnitary hτ.isHermitian)

/-- General basis-independence of weighted matrix forms under any unitary diagonalizing `τ`. -/
theorem weightedMatrixForm_unitary_diag {d : ℕ} (w : ℝ → ℝ → ℝ)
    {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.IsHermitian)
    {V : Matrix (Fin d) (Fin d) ℂ} (hV : Vᴴ * V = 1) (hV_right : V * Vᴴ = 1) (μ : Fin d → ℝ)
    (hdiag : Vᴴ * τ * V = Matrix.diagonal (fun i => (μ i : ℂ)))
    (X : Matrix (Fin d) (Fin d) ℂ) :
    weightedMatrixForm (fun i j => w (hτ.eigenvalues i) (hτ.eigenvalues j))
      ((hermEigUnitary hτ)ᴴ * X * hermEigUnitary hτ) =
    weightedMatrixForm (fun i j => w (μ i) (μ j)) (Vᴴ * X * V) := by
  let U := hermEigUnitary hτ
  have hU_left : Uᴴ * U = 1 := hermEigUnitary_mul_self hτ
  have hU_right : U * Uᴴ = 1 := hermEigUnitary_self_mul hτ
  have hU_diag : Uᴴ * τ * U = Matrix.diagonal (fun i => (hτ.eigenvalues i : ℂ)) :=
    hermEigUnitary_diag hτ
  let W : Matrix (Fin d) (Fin d) ℂ := Vᴴ * U
  have hW_left : Wᴴ * W = 1 := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc V Vᴴ, hV_right, Matrix.one_mul, hU_left]
  have hW_comm : W * Matrix.diagonal (fun i => (hτ.eigenvalues i : ℂ)) =
      Matrix.diagonal (fun i => (μ i : ℂ)) * W := by
    calc W * Matrix.diagonal (fun i => (hτ.eigenvalues i : ℂ))
        = Vᴴ * U * (Uᴴ * τ * U) := by rw [← hU_diag]
      _ = Vᴴ * (U * Uᴴ) * τ * U := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * τ * U := by rw [hU_right, Matrix.mul_one]
      _ = (Vᴴ * τ * V) * (Vᴴ * U) := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ, hV_right, Matrix.one_mul]
      _ = Matrix.diagonal (fun i => (μ i : ℂ)) * W := by rw [hdiag]
  have hW_ev : ∀ a i : Fin d, W a i ≠ 0 → μ a = hτ.eigenvalues i := by
    intro a i hne
    have h := congrFun (congrFun hW_comm a) i
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    have hceq : (μ a : ℂ) = (hτ.eigenvalues i : ℂ) := by
      apply mul_right_cancel₀ hne
      simpa [mul_comm] using h.symm
    exact Complex.ofReal_injective hceq
  let A : Matrix (Fin d) (Fin d) ℂ := Uᴴ * X * U
  have hVXV : Vᴴ * X * V = W * A * Wᴴ := by
    dsimp [W, A]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU_right, Matrix.one_mul,
      ← Matrix.mul_assoc U Uᴴ, hU_right, Matrix.one_mul]
  have hC : (weightedMatrixForm (fun i j => w (hτ.eigenvalues i) (hτ.eigenvalues j)) A : ℂ) =
      (weightedMatrixForm (fun i j => w (μ i) (μ j)) (W * A * Wᴴ) : ℂ) := by
    unfold weightedMatrixForm
    push_cast
    have hnsq (z : ℂ) : (Complex.normSq z : ℂ) = z * star z := Complex.mul_conj z |>.symm
    simp_rw [hnsq]
    have hentry (a b : Fin d) :
        (W * A * Wᴴ) a b = ∑ i : Fin d, ∑ j : Fin d, W a i * A i j * star (W b j) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hstep (a b : Fin d) :
        (w (μ a) (μ b) : ℂ) * ((W * A * Wᴴ) a b * star ((W * A * Wᴴ) a b)) =
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (w (hτ.eigenvalues i) (hτ.eigenvalues j) : ℂ) * (A i j * star (A k l)) *
            (W a i * star (W a k)) * (star (W b j) * W b l) := by
      rw [hentry a b, Complex.star_def, map_sum]
      simp_rw [map_sum, map_mul, ← Complex.star_def, star_star]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hai : W a i = 0
      · simp [hai]
      · by_cases hbj : W b j = 0
        · simp [hbj]
        · rw [hW_ev a i hai, hW_ev b j hbj]; ring
    simp_rw [hstep]
    have hcol (i k : Fin d) : ∑ a : Fin d, W a i * star (W a k) = if k = i then 1 else 0 := by
      have h := congrFun (congrFun hW_left k) i
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, mul_comm] using h
    have hcol2 (j l : Fin d) : ∑ b : Fin d, star (W b j) * W b l = if j = l then 1 else 0 := by
      have h := congrFun (congrFun hW_left j) l
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    have hinner (a : Fin d) :
        ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (w (hτ.eigenvalues i) (hτ.eigenvalues j) : ℂ) * (A i j * star (A k l)) *
            (W a i * star (W a k)) * (star (W b j) * W b l) =
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          (w (hτ.eigenvalues i) (hτ.eigenvalues j) : ℂ) * (A i j * star (A k j)) *
            (W a i * star (W a k)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      have hsuml : ∀ l : Fin d,
          ∑ b : Fin d, (w (hτ.eigenvalues i) (hτ.eigenvalues j) : ℂ) * (A i j * star (A k l)) *
            (W a i * star (W a k)) * (star (W b j) * W b l) =
          (w (hτ.eigenvalues i) (hτ.eigenvalues j) : ℂ) * (A i j * star (A k l)) *
            (W a i * star (W a k)) * (if j = l then 1 else 0) := by
        intro l
        rw [← Finset.mul_sum, hcol2 j l]
      simp_rw [hsuml]
      simp
    simp_rw [hinner]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    have hsumk : ∀ k : Fin d,
        ∑ a : Fin d, (w (hτ.eigenvalues i) (hτ.eigenvalues j) : ℂ) * (A i j * star (A k j)) *
          (W a i * star (W a k)) =
        (w (hτ.eigenvalues i) (hτ.eigenvalues j) : ℂ) * (A i j * star (A k j)) *
          (if k = i then 1 else 0) := by
      intro k
      rw [← Finset.mul_sum, hcol i k]
    simp_rw [hsumk]
    simp
  rw [hVXV]
  exact Complex.ofReal_injective hC

theorem petzPrimalNormSq_of_unitary_diag {d : ℕ} (M : PetzMean)
    {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.PosDef)
    {V : Matrix (Fin d) (Fin d) ℂ} (hV : Vᴴ * V = 1) (hV_right : V * Vᴴ = 1) (μ : Fin d → ℝ)
    (hdiag : Vᴴ * τ * V = Matrix.diagonal (fun i => (μ i : ℂ)))
    (X : Matrix (Fin d) (Fin d) ℂ) :
    petzPrimalNormSq M τ hτ X =
      weightedMatrixForm (fun i j => (M.m (μ i) (μ j))⁻¹) (Vᴴ * X * V) :=
  weightedMatrixForm_unitary_diag (fun a b => (M.m a b)⁻¹) hτ.isHermitian hV hV_right μ hdiag X

theorem petzDualNormSq_of_unitary_diag {d : ℕ} (M : PetzMean)
    {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.PosDef)
    {V : Matrix (Fin d) (Fin d) ℂ} (hV : Vᴴ * V = 1) (hV_right : V * Vᴴ = 1) (μ : Fin d → ℝ)
    (hdiag : Vᴴ * τ * V = Matrix.diagonal (fun i => (μ i : ℂ)))
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    petzDualNormSq M τ hτ Y =
      weightedMatrixForm (fun i j => M.m (μ i) (μ j)) (Vᴴ * Y * V) :=
  weightedMatrixForm_unitary_diag (fun a b => M.m a b) hτ.isHermitian hV hV_right μ hdiag Y

theorem petzPrimalNormSq_diag {d : ℕ} (M : PetzMean) (μ : Fin d → ℝ)
    (hτ : (Matrix.diagonal (fun i => (μ i : ℂ))).PosDef) (X : Matrix (Fin d) (Fin d) ℂ) :
    petzPrimalNormSq M (Matrix.diagonal (fun i => (μ i : ℂ))) hτ X =
      weightedMatrixForm (fun i j => (M.m (μ i) (μ j))⁻¹) X := by
  have h := petzPrimalNormSq_of_unitary_diag M hτ (V := 1) (by simp) (by simp) μ (by simp) X
  simpa using h

theorem petzDualNormSq_diag {d : ℕ} (M : PetzMean) (μ : Fin d → ℝ)
    (hτ : (Matrix.diagonal (fun i => (μ i : ℂ))).PosDef) (Y : Matrix (Fin d) (Fin d) ℂ) :
    petzDualNormSq M (Matrix.diagonal (fun i => (μ i : ℂ))) hτ Y =
      weightedMatrixForm (fun i j => M.m (μ i) (μ j)) Y := by
  have h := petzDualNormSq_of_unitary_diag M hτ (V := 1) (by simp) (by simp) μ (by simp) Y
  simpa using h

theorem petzPrimalNormSq_nonneg {d : ℕ} (M : PetzMean)
    {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.PosDef) (X : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ petzPrimalNormSq M τ hτ X := by
  unfold petzPrimalNormSq weightedMatrixForm
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (inv_nonneg.mpr (M.pos (hτ.eigenvalues_pos i) (hτ.eigenvalues_pos j)).le)
    (Complex.normSq_nonneg _)

theorem petzDualNormSq_nonneg {d : ℕ} (M : PetzMean)
    {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.PosDef) (Y : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ petzDualNormSq M τ hτ Y := by
  unfold petzDualNormSq weightedMatrixForm
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (M.pos (hτ.eigenvalues_pos i) (hτ.eigenvalues_pos j)).le
    (Complex.normSq_nonneg _)

theorem petzPrimalNormSq_pos_of_ne_zero {d : ℕ} (M : PetzMean)
    {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.PosDef) {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X ≠ 0) : 0 < petzPrimalNormSq M τ hτ X := by
  let U := hermEigUnitary hτ.isHermitian
  have hU_right : U * Uᴴ = 1 := hermEigUnitary_self_mul hτ.isHermitian
  have hUXU : Uᴴ * X * U ≠ 0 := by
    intro h0
    apply hX
    calc X = U * (Uᴴ * X * U) * Uᴴ := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hU_right, Matrix.one_mul,
            Matrix.mul_one]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin d, (Uᴴ * X * U) i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hUXU (Matrix.ext fun i j => hall i j)
  unfold petzPrimalNormSq weightedMatrixForm
  refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (inv_nonneg.mpr (M.pos (hτ.eigenvalues_pos a) (hτ.eigenvalues_pos b)).le)
      (Complex.normSq_nonneg _)) ⟨i, Finset.mem_univ i, ?_⟩
  refine Finset.sum_pos' (fun b _ =>
    mul_nonneg (inv_nonneg.mpr (M.pos (hτ.eigenvalues_pos i) (hτ.eigenvalues_pos b)).le)
      (Complex.normSq_nonneg _)) ⟨j, Finset.mem_univ j, ?_⟩
  exact mul_pos (inv_pos.mpr (M.pos (hτ.eigenvalues_pos i) (hτ.eigenvalues_pos j)))
    (Complex.normSq_pos.mpr hij)

theorem petzDualNormSq_pos_of_ne_zero {d : ℕ} (M : PetzMean)
    {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.PosDef) {Y : Matrix (Fin d) (Fin d) ℂ}
    (hY : Y ≠ 0) : 0 < petzDualNormSq M τ hτ Y := by
  let U := hermEigUnitary hτ.isHermitian
  have hU_right : U * Uᴴ = 1 := hermEigUnitary_self_mul hτ.isHermitian
  have hUYU : Uᴴ * Y * U ≠ 0 := by
    intro h0
    apply hY
    calc Y = U * (Uᴴ * Y * U) * Uᴴ := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hU_right, Matrix.one_mul,
            Matrix.mul_one]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin d, (Uᴴ * Y * U) i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hUYU (Matrix.ext fun i j => hall i j)
  unfold petzDualNormSq weightedMatrixForm
  refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (M.pos (hτ.eigenvalues_pos a) (hτ.eigenvalues_pos b)).le
      (Complex.normSq_nonneg _)) ⟨i, Finset.mem_univ i, ?_⟩
  refine Finset.sum_pos' (fun b _ =>
    mul_nonneg (M.pos (hτ.eigenvalues_pos i) (hτ.eigenvalues_pos b)).le
      (Complex.normSq_nonneg _)) ⟨j, Finset.mem_univ j, ?_⟩
  exact mul_pos (M.pos (hτ.eigenvalues_pos i) (hτ.eigenvalues_pos j))
    (Complex.normSq_pos.mpr hij)

/-- Exact SLD dual quadratic form: `‖Y‖²_{J_τ^{SLD}} = Re Tr(τ Y^2)` for Hermitian `Y`. -/
theorem petzDualNormSq_sld {d : ℕ} {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.PosDef)
    {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y.IsHermitian) :
    petzDualNormSq sldMean τ hτ Y = (τ * Y ^ 2).trace.re := by
  let U := hermEigUnitary hτ.isHermitian
  have hU_right : U * Uᴴ = 1 := hermEigUnitary_self_mul hτ.isHermitian
  have hU_diag : Uᴴ * τ * U = Matrix.diagonal (fun i => (hτ.isHermitian.eigenvalues i : ℂ)) :=
    hermEigUnitary_diag hτ.isHermitian
  let A : Matrix (Fin d) (Fin d) ℂ := Uᴴ * Y * U
  have hA : A.IsHermitian := by
    change (Uᴴ * Y * U)ᴴ = Uᴴ * Y * U
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hY.eq, Matrix.mul_assoc]
  have htr : (τ * Y ^ 2).trace = (Matrix.diagonal (fun i => (hτ.isHermitian.eigenvalues i : ℂ)) * (A * A)).trace := by
    rw [← hU_diag, pow_two]
    calc (τ * (Y * Y)).trace
        = ((U * Uᴴ) * (τ * (Y * Y))).trace := by rw [hU_right, Matrix.one_mul]
      _ = (U * (Uᴴ * (τ * (Y * Y)))).trace := by rw [Matrix.mul_assoc]
      _ = (Uᴴ * (τ * (Y * Y)) * U).trace := Matrix.trace_mul_comm U _
      _ = ((Uᴴ * τ * U) * ((Uᴴ * Y * U) * (Uᴴ * Y * U))).trace := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U Uᴴ, hU_right, Matrix.one_mul,
              ← Matrix.mul_assoc U Uᴴ, hU_right, Matrix.one_mul]
  rw [htr]
  have htr2 : (Matrix.diagonal (fun i => (hτ.isHermitian.eigenvalues i : ℂ)) * (A * A)).trace.re =
      ∑ i : Fin d, ∑ j : Fin d, hτ.isHermitian.eigenvalues i * Complex.normSq (A i j) := by
    have h1 : (Matrix.diagonal (fun i => (hτ.isHermitian.eigenvalues i : ℂ)) * (A * A)).trace =
        ∑ i : Fin d, (hτ.isHermitian.eigenvalues i : ℂ) * (A * A) i i := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    rw [h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_ofReal_mul, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hji : A j i = star (A i j) := (congrFun (congrFun hA j) i).symm
    rw [hji, Complex.star_def, Complex.mul_conj]
    simp
  rw [htr2]
  unfold petzDualNormSq weightedMatrixForm
  dsimp only [sldMean]
  change ∑ i, ∑ j, (hτ.isHermitian.eigenvalues i + hτ.isHermitian.eigenvalues j) / 2 *
    Complex.normSq (A i j) = _
  have hsym : ∑ i : Fin d, ∑ j : Fin d, hτ.isHermitian.eigenvalues j * Complex.normSq (A i j) =
      ∑ i : Fin d, ∑ j : Fin d, hτ.isHermitian.eigenvalues i * Complex.normSq (A i j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : A j i = starRingEnd ℂ (A i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA.eq j) i).symm
    rw [hji, Complex.normSq_conj]
  have hadd : ∀ i j : Fin d,
      (hτ.isHermitian.eigenvalues i + hτ.isHermitian.eigenvalues j) / 2 * Complex.normSq (A i j) =
      (1 / 2 : ℝ) * (hτ.isHermitian.eigenvalues i * Complex.normSq (A i j)) +
      (1 / 2 : ℝ) * (hτ.isHermitian.eigenvalues j * Complex.normSq (A i j)) := by
    intro i j; ring
  simp_rw [hadd, Finset.sum_add_distrib]
  have hL1 : ∑ i : Fin d, ∑ j : Fin d, (1 / 2 : ℝ) * (hτ.isHermitian.eigenvalues i * Complex.normSq (A i j)) =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, hτ.isHermitian.eigenvalues i * Complex.normSq (A i j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have hL2 : ∑ i : Fin d, ∑ j : Fin d, (1 / 2 : ℝ) * (hτ.isHermitian.eigenvalues j * Complex.normSq (A i j)) =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, hτ.isHermitian.eigenvalues j * Complex.normSq (A i j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [hL1, hL2, hsym]
  ring

/-- Heisenberg adjoint `N^*(Y) = ∑_a K_a† Y K_a` of a quantum channel `N`. -/
def channelAdjoint {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (Y : Matrix (Fin d₂) (Fin d₂) ℂ) : Matrix (Fin d₁) (Fin d₁) ℂ :=
  ∑ a : Fin N.numKraus, (N.kraus a)ᴴ * Y * N.kraus a

theorem channelAdjoint_trace_duality {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (X : Matrix (Fin d₁) (Fin d₁) ℂ) (Y : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (X * channelAdjoint N Y).trace = (N.applyMat X * Y).trace := by
  unfold channelAdjoint QuantumChannel.applyMat
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc (X * ((N.kraus a)ᴴ * Y * N.kraus a)).trace
      = ((X * (N.kraus a)ᴴ * Y) * N.kraus a).trace := by simp only [Matrix.mul_assoc]
    _ = (N.kraus a * (X * (N.kraus a)ᴴ * Y)).trace := Matrix.trace_mul_comm _ _
    _ = (N.kraus a * X * (N.kraus a)ᴴ * Y).trace := by simp only [Matrix.mul_assoc]

theorem channelAdjoint_isHermitian {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    {Y : Matrix (Fin d₂) (Fin d₂) ℂ} (hY : Y.IsHermitian) :
    (channelAdjoint N Y).IsHermitian := by
  change (channelAdjoint N Y)ᴴ = channelAdjoint N Y
  unfold channelAdjoint
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hY.eq, Matrix.mul_assoc]

/-- The fixed-reference `χ²_κ`-contraction coefficient `η_{χ²_κ}(N, σ)` (eq. (7)). -/
def etaChiSq {d₁ d₂ : ℕ} (M : PetzMean) (N : QuantumChannel d₁ d₂)
    (σ : Matrix (Fin d₁) (Fin d₁) ℂ) (hσ : σ.PosDef) (hNσ : (N.applyMat σ).PosDef) : ℝ :=
  sSup { r : ℝ | ∃ X : Matrix (Fin d₁) (Fin d₁) ℂ,
    X.IsHermitian ∧ X.trace = 0 ∧ X ≠ 0 ∧
    r = petzPrimalNormSq M (N.applyMat σ) hNσ (N.applyMat X) / petzPrimalNormSq M σ hσ X }

/-- The dual `χ²_κ`-contraction coefficient (RHS of eq. (8)). -/
def etaChiSqDual {d₁ d₂ : ℕ} (M : PetzMean) (N : QuantumChannel d₁ d₂)
    (σ : Matrix (Fin d₁) (Fin d₁) ℂ) (hσ : σ.PosDef) (hNσ : (N.applyMat σ).PosDef) : ℝ :=
  sSup { r : ℝ | ∃ Y : Matrix (Fin d₂) (Fin d₂) ℂ,
    Y.IsHermitian ∧ (N.applyMat σ * Y).trace = 0 ∧ Y ≠ 0 ∧
    r = petzDualNormSq M σ hσ (channelAdjoint N Y) / petzDualNormSq M (N.applyMat σ) hNσ Y }

/-- Cauchy-Schwarz between primal and dual Petz norms: `|Tr(X† Y)|² ≤ ‖X‖²_{κ,τ} ‖Y‖²_{J_τ^κ}`. -/
theorem petz_cauchy_schwarz {d : ℕ} (M : PetzMean)
    {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.PosDef)
    (X Y : Matrix (Fin d) (Fin d) ℂ) :
    Complex.normSq (Xᴴ * Y).trace ≤
      petzPrimalNormSq M τ hτ X * petzDualNormSq M τ hτ Y := by
  let U := hermEigUnitary hτ.isHermitian
  have hU_right : U * Uᴴ = 1 := hermEigUnitary_self_mul hτ.isHermitian
  let A : Matrix (Fin d) (Fin d) ℂ := Uᴴ * X * U
  let B : Matrix (Fin d) (Fin d) ℂ := Uᴴ * Y * U
  let ev : Fin d → ℝ := hτ.isHermitian.eigenvalues
  have htr : (Xᴴ * Y).trace = ∑ i : Fin d, ∑ j : Fin d, star (A i j) * B i j := by
    have h1 : (Xᴴ * Y).trace = (Aᴴ * B).trace := by
      have hA_conj : Aᴴ = Uᴴ * Xᴴ * U := by
        dsimp [A]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          ← Matrix.mul_assoc]
      rw [hA_conj]
      dsimp [B]
      calc (Xᴴ * Y).trace
          = ((U * Uᴴ) * (Xᴴ * Y)).trace := by rw [hU_right, Matrix.one_mul]
        _ = (U * (Uᴴ * (Xᴴ * Y))).trace := by rw [Matrix.mul_assoc]
        _ = (Uᴴ * (Xᴴ * Y) * U).trace := Matrix.trace_mul_comm U _
        _ = (Uᴴ * Xᴴ * (U * Uᴴ) * Y * U).trace := by
              rw [hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Uᴴ * Xᴴ * U * (Uᴴ * Y * U)).trace := by simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
  rw [htr]
  have hnorm_le : ‖∑ p : Fin d × Fin d, star (A p.1 p.2) * B p.1 p.2‖ ≤
      ∑ p : Fin d × Fin d, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
    calc ‖∑ p : Fin d × Fin d, star (A p.1 p.2) * B p.1 p.2‖
        ≤ ∑ p : Fin d × Fin d, ‖star (A p.1 p.2) * B p.1 p.2‖ := norm_sum_le _ _
      _ = ∑ p : Fin d × Fin d, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
            refine Finset.sum_congr rfl fun p _ => by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
    (fun p => ‖A p.1 p.2‖ / Real.sqrt (M.m (ev p.1) (ev p.2)))
    (fun p => ‖B p.1 p.2‖ * Real.sqrt (M.m (ev p.1) (ev p.2)))
  have hmid : ∑ p : Fin d × Fin d,
      (‖A p.1 p.2‖ / Real.sqrt (M.m (ev p.1) (ev p.2))) *
      (‖B p.1 p.2‖ * Real.sqrt (M.m (ev p.1) (ev p.2))) =
      ∑ p : Fin d × Fin d, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have hm := (Real.sqrt_pos.mpr (M.pos (hτ.eigenvalues_pos p.1) (hτ.eigenvalues_pos p.2))).ne'
    dsimp only [ev]
    field_simp [hm]
  rw [hmid] at hcs
  have hsum_eq : ∑ i : Fin d, ∑ j : Fin d, star (A i j) * B i j =
      ∑ p : Fin d × Fin d, star (A p.1 p.2) * B p.1 p.2 :=
    (Fintype.sum_prod_type (fun p : Fin d × Fin d => star (A p.1 p.2) * B p.1 p.2)).symm
  rw [hsum_eq, ← Complex.sq_norm]
  have hsq_le : ‖∑ p : Fin d × Fin d, star (A p.1 p.2) * B p.1 p.2‖ ^ 2 ≤
      (∑ p : Fin d × Fin d, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  refine hsq_le.trans (hcs.trans_eq ?_)
  have hL : ∑ p : Fin d × Fin d, (‖A p.1 p.2‖ / Real.sqrt (M.m (ev p.1) (ev p.2))) ^ 2 =
      petzPrimalNormSq M τ hτ X := by
    unfold petzPrimalNormSq weightedMatrixForm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [div_pow, Real.sq_sqrt (M.pos (hτ.eigenvalues_pos i) (hτ.eigenvalues_pos j)).le,
      Complex.sq_norm, div_eq_inv_mul]
  have hR : ∑ p : Fin d × Fin d, (‖B p.1 p.2‖ * Real.sqrt (M.m (ev p.1) (ev p.2))) ^ 2 =
      petzDualNormSq M τ hτ Y := by
    unfold petzDualNormSq weightedMatrixForm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt (M.pos (hτ.eigenvalues_pos i) (hτ.eigenvalues_pos j)).le,
      Complex.sq_norm, mul_comm]
  rw [hL, hR]

/-- Primal-dual equivalence of the fixed-reference `χ²_κ`-contraction bound (eq. (8)). -/
theorem etaChiSq_le_iff_dual {d₁ d₂ : ℕ} (M : PetzMean) (N : QuantumChannel d₁ d₂)
    (σ : Matrix (Fin d₁) (Fin d₁) ℂ) (hσ : σ.PosDef) (hNσ : (N.applyMat σ).PosDef)
    {C : ℝ} (hC : 0 ≤ C) :
    (∀ X : Matrix (Fin d₁) (Fin d₁) ℂ, X.IsHermitian → X.trace = 0 →
      petzPrimalNormSq M (N.applyMat σ) hNσ (N.applyMat X) ≤ C * petzPrimalNormSq M σ hσ X) ↔
    (∀ Y : Matrix (Fin d₂) (Fin d₂) ℂ, Y.IsHermitian → (N.applyMat σ * Y).trace = 0 →
      petzDualNormSq M σ hσ (channelAdjoint N Y) ≤ C * petzDualNormSq M (N.applyMat σ) hNσ Y) := by
  let Uσ := hermEigUnitary hσ.isHermitian
  let Uτ := hermEigUnitary hNσ.isHermitian
  have hUσ_l : Uσᴴ * Uσ = 1 := hermEigUnitary_mul_self hσ.isHermitian
  have hUσ_r : Uσ * Uσᴴ = 1 := hermEigUnitary_self_mul hσ.isHermitian
  have hUτ_l : Uτᴴ * Uτ = 1 := hermEigUnitary_mul_self hNσ.isHermitian
  have hUτ_r : Uτ * Uτᴴ = 1 := hermEigUnitary_self_mul hNσ.isHermitian
  have hUσ_diag := hermEigUnitary_diag hσ.isHermitian
  have hUτ_diag := hermEigUnitary_diag hNσ.isHermitian
  constructor
  · intro hprimal Y hY htrY
    let B : Matrix (Fin d₁) (Fin d₁) ℂ := Uσᴴ * channelAdjoint N Y * Uσ
    let Xeig : Matrix (Fin d₁) (Fin d₁) ℂ :=
      Matrix.of fun i j => (M.m (hσ.isHermitian.eigenvalues i) (hσ.isHermitian.eigenvalues j) : ℂ) * B i j
    let X : Matrix (Fin d₁) (Fin d₁) ℂ := Uσ * Xeig * Uσᴴ
    have hUXU : Uσᴴ * X * Uσ = Xeig := by
      dsimp [X]; simp only [Matrix.mul_assoc, hUσ_l, Matrix.mul_one]
      rw [← Matrix.mul_assoc Uσᴴ Uσ, hUσ_l, Matrix.one_mul]
    have hNY : (channelAdjoint N Y).IsHermitian := channelAdjoint_isHermitian N hY
    have hB : B.IsHermitian := by
      change (Uσᴴ * channelAdjoint N Y * Uσ)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hNY.eq, ← Matrix.mul_assoc]
    have hXeig_H : Xeig.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Xeig, Matrix.of_apply, map_mul, Complex.star_def,
        Complex.conj_ofReal, M.symm (hσ.isHermitian.eigenvalues j)]
      have hji : star (B j i) = B i j := congrFun (congrFun hB i) j
      simpa [Complex.star_def] using
        congrArg ((M.m (hσ.isHermitian.eigenvalues i) (hσ.isHermitian.eigenvalues j) : ℂ) * ·) hji
    have hX_H : X.IsHermitian := by
      change (Uσ * Xeig * Uσᴴ)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hXeig_H.eq, ← Matrix.mul_assoc]
    have hX_tr : X.trace = 0 := by
      have h1 : X.trace = Xeig.trace := by
        dsimp [X]; rw [Matrix.trace_mul_cycle, hUσ_l, Matrix.one_mul]
      rw [h1]
      have h2 : Xeig.trace = (σ * channelAdjoint N Y).trace := by
        have h3 : (σ * channelAdjoint N Y).trace =
            (Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ)) * B).trace := by
          rw [← hUσ_diag]; dsimp [B]
          calc (σ * channelAdjoint N Y).trace
              = ((Uσ * Uσᴴ) * (σ * channelAdjoint N Y)).trace := by rw [hUσ_r, Matrix.one_mul]
            _ = (Uσ * (Uσᴴ * (σ * channelAdjoint N Y))).trace := by rw [Matrix.mul_assoc]
            _ = (Uσᴴ * (σ * channelAdjoint N Y) * Uσ).trace := Matrix.trace_mul_comm Uσ _
            _ = ((Uσᴴ * σ * Uσ) * (Uσᴴ * channelAdjoint N Y * Uσ)).trace := by
                  simp only [Matrix.mul_assoc]
                  rw [← Matrix.mul_assoc Uσ Uσᴴ, hUσ_r, Matrix.one_mul]
        rw [h3]
        simp only [Matrix.trace, Matrix.diag_apply, Xeig, Matrix.of_apply, Matrix.diagonal_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [M.diag (hσ.eigenvalues_pos i)]
      rw [h2, channelAdjoint_trace_duality, htrY]
    have hX_norm : petzPrimalNormSq M σ hσ X = petzDualNormSq M σ hσ (channelAdjoint N Y) := by
      unfold petzPrimalNormSq petzDualNormSq weightedMatrixForm
      change ∑ i, ∑ j, (M.m _ _)⁻¹ * Complex.normSq ((Uσᴴ * X * Uσ) i j) =
        ∑ i, ∑ j, M.m _ _ * Complex.normSq (B i j)
      rw [hUXU]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Xeig, Matrix.of_apply, map_mul, Complex.normSq_ofReal]
      have hm := (M.pos (hσ.eigenvalues_pos i) (hσ.eigenvalues_pos j)).ne'
      field_simp [hm]
    have hpair : ((N.applyMat X)ᴴ * Y).trace = (petzDualNormSq M σ hσ (channelAdjoint N Y) : ℂ) := by
      have hNX_H : (N.applyMat X).IsHermitian := applyMat_isHermitian N hX_H
      rw [hNX_H.eq, ← channelAdjoint_trace_duality]
      have h1 : (X * channelAdjoint N Y).trace = (Xeig * B).trace := by
        dsimp [X, B]
        calc (Uσ * Xeig * Uσᴴ * channelAdjoint N Y).trace
            = (Uσ * (Xeig * Uσᴴ * channelAdjoint N Y)).trace := by simp only [Matrix.mul_assoc]
          _ = (Xeig * Uσᴴ * channelAdjoint N Y * Uσ).trace := Matrix.trace_mul_comm Uσ _
          _ = (Xeig * (Uσᴴ * channelAdjoint N Y * Uσ)).trace := by simp only [Matrix.mul_assoc]
      rw [h1]
      unfold petzDualNormSq weightedMatrixForm
      push_cast
      change (Xeig * B).trace = ∑ i, ∑ j, (M.m _ _ : ℂ) * (Complex.normSq (B i j) : ℂ)
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Xeig, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hji : B j i = star (B i j) := (congrFun (congrFun hB j) i).symm
      rw [hji, mul_assoc, Complex.star_def, Complex.mul_conj]
    have hcs := petz_cauchy_schwarz M hNσ (N.applyMat X) Y
    rw [hpair, Complex.normSq_ofReal] at hcs
    have hpr := hprimal X hX_H hX_tr
    rw [hX_norm] at hpr
    set v := petzDualNormSq M σ hσ (channelAdjoint N Y)
    have hv : 0 ≤ v := petzDualNormSq_nonneg M hσ _
    rcases eq_or_lt_of_le hv with hv0 | hvpos
    · rw [← hv0]; exact mul_nonneg hC (petzDualNormSq_nonneg M hNσ Y)
    · have h1 : v * v ≤ (C * v) * petzDualNormSq M (N.applyMat σ) hNσ Y :=
        hcs.trans (mul_le_mul_of_nonneg_right hpr (petzDualNormSq_nonneg M hNσ Y))
      nlinarith
  · intro hdual X hX htrX
    let A : Matrix (Fin d₂) (Fin d₂) ℂ := Uτᴴ * N.applyMat X * Uτ
    let Yeig : Matrix (Fin d₂) (Fin d₂) ℂ :=
      Matrix.of fun i j => ((M.m (hNσ.isHermitian.eigenvalues i) (hNσ.isHermitian.eigenvalues j))⁻¹ : ℂ) * A i j
    let Y : Matrix (Fin d₂) (Fin d₂) ℂ := Uτ * Yeig * Uτᴴ
    have hUYU : Uτᴴ * Y * Uτ = Yeig := by
      dsimp [Y]; simp only [Matrix.mul_assoc, hUτ_l, Matrix.mul_one]
      rw [← Matrix.mul_assoc Uτᴴ Uτ, hUτ_l, Matrix.one_mul]
    have hNX : (N.applyMat X).IsHermitian := applyMat_isHermitian N hX
    have hA : A.IsHermitian := by
      change (Uτᴴ * N.applyMat X * Uτ)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hNX.eq, ← Matrix.mul_assoc]
    have hYeig_H : Yeig.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Yeig, Matrix.of_apply, map_mul, Complex.star_def,
        Complex.conj_ofReal, M.symm (hNσ.isHermitian.eigenvalues j)]
      have hji : star (A j i) = A i j := congrFun (congrFun hA i) j
      simpa [Complex.star_def] using
        congrArg (((M.m (hNσ.isHermitian.eigenvalues i) (hNσ.isHermitian.eigenvalues j))⁻¹ : ℝ) * · : ℂ → ℂ) hji
    have hY_H : Y.IsHermitian := by
      change (Uτ * Yeig * Uτᴴ)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hYeig_H.eq, ← Matrix.mul_assoc]
    have hY_tr : (N.applyMat σ * Y).trace = 0 := by
      have h1 : (N.applyMat σ * Y).trace =
          (Matrix.diagonal (fun i => (hNσ.isHermitian.eigenvalues i : ℂ)) * Yeig).trace := by
        rw [← hUτ_diag]; dsimp [Y]
        calc (N.applyMat σ * (Uτ * Yeig * Uτᴴ)).trace
            = ((N.applyMat σ * Uτ * Yeig) * Uτᴴ).trace := by simp only [Matrix.mul_assoc]
          _ = (Uτᴴ * (N.applyMat σ * Uτ * Yeig)).trace := Matrix.trace_mul_comm _ Uτᴴ
          _ = ((Uτᴴ * N.applyMat σ * Uτ) * Yeig).trace := by simp only [Matrix.mul_assoc]
      rw [h1]
      have h2 : (Matrix.diagonal (fun i => (hNσ.isHermitian.eigenvalues i : ℂ)) * Yeig).trace = A.trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Yeig, Matrix.of_apply, Matrix.diagonal_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [M.diag (hNσ.eigenvalues_pos i), ← mul_assoc, ← Complex.ofReal_inv,
          ← Complex.ofReal_mul, mul_inv_cancel₀ (hNσ.eigenvalues_pos i).ne',
          Complex.ofReal_one, one_mul]
      have h3 : A.trace = (N.applyMat X).trace := by
        dsimp [A]
        calc (Uτᴴ * N.applyMat X * Uτ).trace
            = (Uτ * (Uτᴴ * N.applyMat X)).trace := Matrix.trace_mul_comm _ Uτ
          _ = ((Uτ * Uτᴴ) * N.applyMat X).trace := by rw [Matrix.mul_assoc]
          _ = (N.applyMat X).trace := by rw [hUτ_r, Matrix.one_mul]
      rw [h2, h3, applyMat_trace N X, htrX]
    have hY_norm : petzDualNormSq M (N.applyMat σ) hNσ Y =
        petzPrimalNormSq M (N.applyMat σ) hNσ (N.applyMat X) := by
      unfold petzDualNormSq petzPrimalNormSq weightedMatrixForm
      change ∑ i, ∑ j, M.m _ _ * Complex.normSq ((Uτᴴ * Y * Uτ) i j) =
        ∑ i, ∑ j, (M.m _ _)⁻¹ * Complex.normSq (A i j)
      rw [hUYU]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Yeig, Matrix.of_apply, map_mul, Complex.normSq_inv, Complex.normSq_ofReal]
      have hm := (M.pos (hNσ.eigenvalues_pos i) (hNσ.eigenvalues_pos j)).ne'
      field_simp [hm]
    have hpair : (Xᴴ * channelAdjoint N Y).trace =
        (petzPrimalNormSq M (N.applyMat σ) hNσ (N.applyMat X) : ℂ) := by
      rw [hX.eq, channelAdjoint_trace_duality]
      have h1 : (N.applyMat X * Y).trace = (A * Yeig).trace := by
        dsimp [Y, A]
        calc (N.applyMat X * (Uτ * Yeig * Uτᴴ)).trace
            = ((N.applyMat X * Uτ * Yeig) * Uτᴴ).trace := by simp only [Matrix.mul_assoc]
          _ = (Uτᴴ * (N.applyMat X * Uτ * Yeig)).trace := Matrix.trace_mul_comm _ Uτᴴ
          _ = ((Uτᴴ * N.applyMat X * Uτ) * Yeig).trace := by simp only [Matrix.mul_assoc]
      rw [h1]
      unfold petzPrimalNormSq weightedMatrixForm
      push_cast
      change (A * Yeig).trace = ∑ i, ∑ j, ((M.m _ _)⁻¹ : ℂ) * (Complex.normSq (A i j) : ℂ)
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Yeig, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hji : A j i = star (A i j) := (congrFun (congrFun hA j) i).symm
      rw [hji, M.symm (hNσ.isHermitian.eigenvalues j), mul_left_comm, Complex.star_def,
        Complex.mul_conj]
    have hcs := petz_cauchy_schwarz M hσ X (channelAdjoint N Y)
    rw [hpair, Complex.normSq_ofReal] at hcs
    have hdu := hdual Y hY_H hY_tr
    rw [hY_norm] at hdu
    set v := petzPrimalNormSq M (N.applyMat σ) hNσ (N.applyMat X)
    have hv : 0 ≤ v := petzPrimalNormSq_nonneg M hNσ _
    rcases eq_or_lt_of_le hv with hv0 | hvpos
    · rw [← hv0]; exact mul_nonneg hC (petzPrimalNormSq_nonneg M hσ X)
    · have h1 : v * v ≤ petzPrimalNormSq M σ hσ X * (C * v) :=
        hcs.trans (mul_le_mul_of_nonneg_left hdu (petzPrimalNormSq_nonneg M hσ X))
      nlinarith

/-- Diagonal qubit state `σ_p = diag(1 - p, p)`. -/
def diagQubit (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i : Fin 2 => (((if i = 0 then 1 - p else p : ℝ)) : ℂ))

theorem diagQubit_posDef {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : (diagQubit p).PosDef := by
  rw [diagQubit, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.one_ne_ofNat]
  · exact Complex.zero_lt_real.mpr (sub_pos.mpr hp1)
  · exact Complex.zero_lt_real.mpr hp0

theorem damp_apply_mat (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (damp γ hγ0 hγ1).applyMat X =
      !![X 0 0 + (γ : ℂ) * X 1 1, (Real.sqrt (1 - γ) : ℂ) * X 0 1;
        (Real.sqrt (1 - γ) : ℂ) * X 1 0, (1 - (γ : ℂ)) * X 1 1] := by
  have hsq : (Real.sqrt (1 - γ) : ℂ) ^ 2 = 1 - (γ : ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hγ1)
  have hsq2 : (Real.sqrt (1 - (Real.sqrt (1 - γ)) ^ 2) : ℂ) ^ 2 = (γ : ℂ) := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hγ1), sub_sub_cancel]
    exact_mod_cast Real.sq_sqrt hγ0
  change (∑ a : Fin 2, (damp γ hγ0 hγ1).kraus a * X * ((damp γ hγ0 hγ1).kraus a)ᴴ) = _
  rw [Fin.sum_univ_two]
  change !![1, 0; 0, (Real.sqrt (1 - γ) : ℂ)] * X *
      (!![1, 0; 0, (Real.sqrt (1 - γ) : ℂ)])ᴴ +
    !![0, (Real.sqrt (1 - (Real.sqrt (1 - γ)) ^ 2) : ℂ); 0, 0] * X *
      (!![0, (Real.sqrt (1 - (Real.sqrt (1 - γ)) ^ 2) : ℂ); 0, 0])ᴴ = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct]
  · linear_combination (X 1 1) * hsq2
  · ring
  · linear_combination (X 1 1) * hsq

theorem damp_diagQubit (γ p : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (damp γ hγ0 hγ1).applyMat (diagQubit p) = diagQubit ((1 - γ) * p) := by
  rw [damp_apply_mat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagQubit, Matrix.diagonal_apply] <;> ring

/-- Lemma 4: Exact single-copy `χ²_κ`-contraction of `A_γ` at diagonal states `σ_p`. -/
theorem etaChiSq_damp_diag (M : PetzMean) {γ p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hNσ : ((damp γ hγ0.le hγ1.le).applyMat (diagQubit p)).PosDef) :
    etaChiSq M (damp γ hγ0.le hγ1.le) (diagQubit p) (diagQubit_posDef hp0 hp1) hNσ =
    max ((1 - γ) * (1 - p) / (1 - (1 - γ) * p))
      ((1 - γ) * M.m (1 - p) p / M.m (1 - (1 - γ) * p) ((1 - γ) * p)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hp'0 : 0 < (1 - γ) * p := mul_pos h1γ hp0
  have hp'1 : (1 - γ) * p < 1 := by nlinarith
  have h1p' : 0 < 1 - (1 - γ) * p := sub_pos.mpr hp'1
  have hσ := diagQubit_posDef hp0 hp1
  set rZ := (1 - γ) * (1 - p) / (1 - (1 - γ) * p)
  set rX := (1 - γ) * M.m (1 - p) p / M.m (1 - (1 - γ) * p) ((1 - γ) * p)
  have hnorm_in (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.IsHermitian) (htr : X.trace = 0) :
      petzPrimalNormSq M (diagQubit p) hσ X =
      Complex.normSq (X 0 0) * ((1 - p)⁻¹ + p⁻¹) +
      2 * (M.m (1 - p) p)⁻¹ * Complex.normSq (X 0 1) := by
    have h1 := petzPrimalNormSq_diag M (fun i : Fin 2 => if i = 0 then 1 - p else p) hσ X
    rw [show petzPrimalNormSq M (diagQubit p) hσ X =
        weightedMatrixForm (fun i j => (M.m (if i = 0 then 1 - p else p) (if j = 0 then 1 - p else p))⁻¹) X
        from h1]
    unfold weightedMatrixForm
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      ite_eq_right_iff.mpr (fun h => absurd h (by decide : (1 : Fin 2) ≠ 0))]
    have h11 : X 1 1 = -X 0 0 := by
      have h := htr; simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at h
      linear_combination h
    have h10 : X 1 0 = star (X 0 1) := (congrFun (congrFun hX 1) 0).symm
    rw [h11, h10, Complex.normSq_neg, Complex.star_def, Complex.normSq_conj, M.diag h1p, M.diag hp0,
      M.symm p (1 - p)]
    ring
  have hnorm_out (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.IsHermitian) (htr : X.trace = 0) :
      petzPrimalNormSq M ((damp γ hγ0.le hγ1.le).applyMat (diagQubit p)) hNσ
        ((damp γ hγ0.le hγ1.le).applyMat X) =
      (1 - γ) ^ 2 * Complex.normSq (X 0 0) * ((1 - (1 - γ) * p)⁻¹ + ((1 - γ) * p)⁻¹) +
      2 * (1 - γ) * (M.m (1 - (1 - γ) * p) ((1 - γ) * p))⁻¹ * Complex.normSq (X 0 1) := by
    have hNσ' : (diagQubit ((1 - γ) * p)).PosDef := diagQubit_posDef hp'0 hp'1
    have heq_norm : petzPrimalNormSq M ((damp γ hγ0.le hγ1.le).applyMat (diagQubit p)) hNσ
        ((damp γ hγ0.le hγ1.le).applyMat X) =
        petzPrimalNormSq M (diagQubit ((1 - γ) * p)) hNσ'
          ((damp γ hγ0.le hγ1.le).applyMat X) := by
      congr 1; exact damp_diagQubit γ p hγ0.le hγ1.le
    rw [heq_norm]
    have h1 := petzPrimalNormSq_diag M (fun i : Fin 2 => if i = 0 then 1 - (1 - γ) * p else (1 - γ) * p)
      hNσ' ((damp γ hγ0.le hγ1.le).applyMat X)
    rw [show petzPrimalNormSq M (diagQubit ((1 - γ) * p)) hNσ' ((damp γ hγ0.le hγ1.le).applyMat X) =
        weightedMatrixForm (fun i j => (M.m (if i = 0 then 1 - (1 - γ) * p else (1 - γ) * p)
          (if j = 0 then 1 - (1 - γ) * p else (1 - γ) * p))⁻¹)
          ((damp γ hγ0.le hγ1.le).applyMat X) from h1]
    unfold weightedMatrixForm
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      ite_eq_right_iff.mpr (fun h => absurd h (by decide : (1 : Fin 2) ≠ 0)),
      damp_apply_mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h11 : X 1 1 = -X 0 0 := by
      have h := htr; simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at h
      linear_combination h
    have h10 : X 1 0 = star (X 0 1) := (congrFun (congrFun hX 1) 0).symm
    have h00 : X 0 0 + (γ : ℂ) * X 1 1 = ((1 - γ : ℝ) : ℂ) * X 0 0 := by
      rw [h11]; push_cast; ring
    have h11' : (1 - (γ : ℂ)) * X 1 1 = -(((1 - γ : ℝ) : ℂ) * X 0 0) := by
      rw [h11]; push_cast; ring
    rw [h00, h11', h10, Complex.normSq_neg, map_mul, map_mul, map_mul,
      Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.star_def, Complex.normSq_conj,
      Real.mul_self_sqrt h1γ.le, M.diag h1p', M.diag hp'0,
      M.symm ((1 - γ) * p) (1 - (1 - γ) * p)]
    ring
  have hZ_ratio : (1 - γ) ^ 2 * ((1 - (1 - γ) * p)⁻¹ + ((1 - γ) * p)⁻¹) =
      rZ * ((1 - p)⁻¹ + p⁻¹) := by
    dsimp [rZ]; field_simp [h1γ.ne', h1p.ne', hp0.ne', h1p'.ne', hp'0.ne']; ring
  have hX_ratio : (1 - γ) * (M.m (1 - (1 - γ) * p) ((1 - γ) * p))⁻¹ =
      rX * (M.m (1 - p) p)⁻¹ := by
    dsimp [rX]
    have hm1 := (M.pos h1p hp0).ne'
    have hm2 := (M.pos h1p' hp'0).ne'
    field_simp [hm1, hm2]
  unfold etaChiSq
  have hpauliZ_H : pauliZ.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
  have hpauliZ_tr : pauliZ.trace = 0 := by
    simp [pauliZ, Matrix.trace, Fin.sum_univ_two]
  have hpauliZ_ne : pauliZ ≠ 0 := by
    intro h; have := congrFun (congrFun h 0) 0; simp [pauliZ] at this
  have hpauliX_H : pauliX.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]
  have hpauliX_tr : pauliX.trace = 0 := by
    simp [pauliX, Matrix.trace, Fin.sum_univ_two]
  have hpauliX_ne : pauliX ≠ 0 := by
    intro h; have := congrFun (congrFun h 0) 1; simp [pauliX] at this
  have hmemZ : rZ ∈ { r : ℝ | ∃ X : Matrix (Fin 2) (Fin 2) ℂ,
      X.IsHermitian ∧ X.trace = 0 ∧ X ≠ 0 ∧
      r = petzPrimalNormSq M ((damp γ hγ0.le hγ1.le).applyMat (diagQubit p)) hNσ
          ((damp γ hγ0.le hγ1.le).applyMat X) / petzPrimalNormSq M (diagQubit p) hσ X } := by
    refine ⟨pauliZ, hpauliZ_H, hpauliZ_tr, hpauliZ_ne, ?_⟩
    rw [hnorm_out pauliZ hpauliZ_H hpauliZ_tr, hnorm_in pauliZ hpauliZ_H hpauliZ_tr]
    simp only [pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_one, map_zero, mul_zero, add_zero, one_mul, mul_one]
    rw [hZ_ratio, mul_div_cancel_right₀ _ (add_pos (inv_pos.mpr h1p) (inv_pos.mpr hp0)).ne']
  have hmemX : rX ∈ { r : ℝ | ∃ X : Matrix (Fin 2) (Fin 2) ℂ,
      X.IsHermitian ∧ X.trace = 0 ∧ X ≠ 0 ∧
      r = petzPrimalNormSq M ((damp γ hγ0.le hγ1.le).applyMat (diagQubit p)) hNσ
          ((damp γ hγ0.le hγ1.le).applyMat X) / petzPrimalNormSq M (diagQubit p) hσ X } := by
    refine ⟨pauliX, hpauliX_H, hpauliX_tr, hpauliX_ne, ?_⟩
    rw [hnorm_out pauliX hpauliX_H hpauliX_tr, hnorm_in pauliX hpauliX_H hpauliX_tr]
    simp only [pauliX, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_one, map_zero, mul_zero, zero_mul, zero_add, mul_one]
    rw [mul_assoc, hX_ratio]
    have hden : 2 * (M.m (1 - p) p)⁻¹ ≠ 0 :=
      (mul_pos two_pos (inv_pos.mpr (M.pos h1p hp0))).ne'
    have hmul : 2 * (rX * (M.m (1 - p) p)⁻¹) = rX * (2 * (M.m (1 - p) p)⁻¹) := by ring
    rw [hmul, mul_div_cancel_right₀ _ hden]
  have hub : ∀ r ∈ { r : ℝ | ∃ X : Matrix (Fin 2) (Fin 2) ℂ,
      X.IsHermitian ∧ X.trace = 0 ∧ X ≠ 0 ∧
      r = petzPrimalNormSq M ((damp γ hγ0.le hγ1.le).applyMat (diagQubit p)) hNσ
          ((damp γ hγ0.le hγ1.le).applyMat X) / petzPrimalNormSq M (diagQubit p) hσ X },
      r ≤ max rZ rX := by
    rintro r ⟨X, hX, htr, hne, rfl⟩
    rw [div_le_iff₀ (petzPrimalNormSq_pos_of_ne_zero M hσ hne),
      hnorm_out X hX htr, hnorm_in X hX htr]
    have h1 : (1 - γ) ^ 2 * Complex.normSq (X 0 0) * ((1 - (1 - γ) * p)⁻¹ + ((1 - γ) * p)⁻¹) =
        rZ * (Complex.normSq (X 0 0) * ((1 - p)⁻¹ + p⁻¹)) := by
      calc (1 - γ) ^ 2 * Complex.normSq (X 0 0) * ((1 - (1 - γ) * p)⁻¹ + ((1 - γ) * p)⁻¹)
          = Complex.normSq (X 0 0) * ((1 - γ) ^ 2 * ((1 - (1 - γ) * p)⁻¹ + ((1 - γ) * p)⁻¹)) := by ring
        _ = Complex.normSq (X 0 0) * (rZ * ((1 - p)⁻¹ + p⁻¹)) := by rw [hZ_ratio]
        _ = rZ * (Complex.normSq (X 0 0) * ((1 - p)⁻¹ + p⁻¹)) := by ring
    have h2 : 2 * (1 - γ) * (M.m (1 - (1 - γ) * p) ((1 - γ) * p))⁻¹ * Complex.normSq (X 0 1) =
        rX * (2 * (M.m (1 - p) p)⁻¹ * Complex.normSq (X 0 1)) := by
      calc 2 * (1 - γ) * (M.m (1 - (1 - γ) * p) ((1 - γ) * p))⁻¹ * Complex.normSq (X 0 1)
          = 2 * ((1 - γ) * (M.m (1 - (1 - γ) * p) ((1 - γ) * p))⁻¹) * Complex.normSq (X 0 1) := by ring
        _ = 2 * (rX * (M.m (1 - p) p)⁻¹) * Complex.normSq (X 0 1) := by rw [hX_ratio]
        _ = rX * (2 * (M.m (1 - p) p)⁻¹ * Complex.normSq (X 0 1)) := by ring
    rw [h1, h2]
    have ha : 0 ≤ Complex.normSq (X 0 0) * ((1 - p)⁻¹ + p⁻¹) :=
      mul_nonneg (Complex.normSq_nonneg _) (add_nonneg (inv_nonneg.mpr h1p.le) (inv_nonneg.mpr hp0.le))
    have hb : 0 ≤ 2 * (M.m (1 - p) p)⁻¹ * Complex.normSq (X 0 1) :=
      mul_nonneg (mul_nonneg two_pos.le (inv_nonneg.mpr (M.pos h1p hp0).le)) (Complex.normSq_nonneg _)
    nlinarith [le_max_left rZ rX, le_max_right rZ rX]
  refine le_antisymm (csSup_le ⟨rZ, hmemZ⟩ hub) (max_le ?_ ?_)
  · exact le_csSup ⟨max rZ rX, hub⟩ hmemZ
  · exact le_csSup ⟨max rZ rX, hub⟩ hmemX

/-- General criterion: if `C ≥ 0` is a dual upper bound and attained by a nonzero centered
Hermitian `Y₀`, then `etaChiSq M N σ hσ hNσ = C`. -/
theorem etaChiSq_eq_of_dual_bound_and_witness {d₁ d₂ : ℕ} (M : PetzMean) (N : QuantumChannel d₁ d₂)
    (σ : Matrix (Fin d₁) (Fin d₁) ℂ) (hσ : σ.PosDef) (hNσ : (N.applyMat σ).PosDef)
    {C : ℝ} (hC : 0 ≤ C)
    (hdual_ub : ∀ Y : Matrix (Fin d₂) (Fin d₂) ℂ, Y.IsHermitian → (N.applyMat σ * Y).trace = 0 →
      petzDualNormSq M σ hσ (channelAdjoint N Y) ≤ C * petzDualNormSq M (N.applyMat σ) hNσ Y)
    (X_wit : Matrix (Fin d₁) (Fin d₁) ℂ) (hXw_H : X_wit.IsHermitian)
    (hXw_tr : X_wit.trace = 0) (hXw_ne : X_wit ≠ 0)
    (Y₀ : Matrix (Fin d₂) (Fin d₂) ℂ) (hY₀_H : Y₀.IsHermitian)
    (hY₀_tr : (N.applyMat σ * Y₀).trace = 0) (hY₀_ne : Y₀ ≠ 0)
    (hY₀_eq : petzDualNormSq M σ hσ (channelAdjoint N Y₀) =
      C * petzDualNormSq M (N.applyMat σ) hNσ Y₀) :
    etaChiSq M N σ hσ hNσ = C := by
  have hprimal_ub := (etaChiSq_le_iff_dual M N σ hσ hNσ hC).mpr hdual_ub
  let S : Set ℝ := { r : ℝ | ∃ X : Matrix (Fin d₁) (Fin d₁) ℂ,
      X.IsHermitian ∧ X.trace = 0 ∧ X ≠ 0 ∧
      r = petzPrimalNormSq M (N.applyMat σ) hNσ (N.applyMat X) / petzPrimalNormSq M σ hσ X }
  have hXw_mem : petzPrimalNormSq M (N.applyMat σ) hNσ (N.applyMat X_wit) /
      petzPrimalNormSq M σ hσ X_wit ∈ S := ⟨X_wit, hXw_H, hXw_tr, hXw_ne, rfl⟩
  have hub : ∀ r ∈ S, r ≤ C := by
    rintro r ⟨X, hX, htr, hne, rfl⟩
    exact (div_le_iff₀ (petzPrimalNormSq_pos_of_ne_zero M hσ hne)).mpr (hprimal_ub X hX htr)
  have hbdd : BddAbove S := ⟨C, hub⟩
  change sSup S = C
  refine le_antisymm (csSup_le ⟨_, hXw_mem⟩ hub) ?_
  by_contra hlt
  push Not at hlt
  have hS_nn : 0 ≤ sSup S :=
    (div_nonneg (petzPrimalNormSq_nonneg M hNσ _)
      (petzPrimalNormSq_nonneg M hσ _)).trans (le_csSup hbdd hXw_mem)
  have hpr_S : ∀ X : Matrix (Fin d₁) (Fin d₁) ℂ, X.IsHermitian → X.trace = 0 →
      petzPrimalNormSq M (N.applyMat σ) hNσ (N.applyMat X) ≤ sSup S * petzPrimalNormSq M σ hσ X := by
    intro X hX htr
    by_cases hne : X = 0
    · subst hne
      have h0 : N.applyMat 0 = 0 := by simp [QuantumChannel.applyMat]
      rw [h0]
      simp [petzPrimalNormSq, weightedMatrixForm]
    · have hX_mem : petzPrimalNormSq M (N.applyMat σ) hNσ (N.applyMat X) /
          petzPrimalNormSq M σ hσ X ∈ S := ⟨X, hX, htr, hne, rfl⟩
      exact (div_le_iff₀ (petzPrimalNormSq_pos_of_ne_zero M hσ hne)).mp (le_csSup hbdd hX_mem)
  have hdu_S := (etaChiSq_le_iff_dual M N σ hσ hNσ hS_nn).mp hpr_S
  have hY₀_le := hdu_S Y₀ hY₀_H hY₀_tr
  rw [hY₀_eq] at hY₀_le
  have hpos := petzDualNormSq_pos_of_ne_zero M hNσ hY₀_ne
  nlinarith only [hY₀_le, hpos, hlt]

/-- Theorem 4(1): Universal single-copy SLD invariance `η_{χ²_{SLD}}(A_γ, σ) = 1 - γ`
for EVERY full-rank qubit density matrix `σ`. -/
theorem etaChiSq_damp_sld_universal {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (σ : DensityMatrix 2) (hσ : σ.mat.PosDef) (hNσ : ((damp γ hγ0.le hγ1.le).applyMat σ.mat).PosDef) :
    etaChiSq sldMean (damp γ hγ0.le hγ1.le) σ.mat hσ hNσ = 1 - γ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hadj_eq : ∀ Y : Matrix (Fin 2) (Fin 2) ℂ,
      channelAdjoint (damp γ hγ0.le hγ1.le) Y = dampAdjoint γ hγ0.le hγ1.le Y := fun _ => rfl
  let τ := (damp γ hγ0.le hγ1.le).applyMat σ.mat
  let c : ℂ := if τ 0 1 = 0 then 1 else Complex.I * τ 0 1
  let Y₀ : Matrix (Fin 2) (Fin 2) ℂ := !![0, c; star c, 0]
  have hY₀_H : Y₀.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y₀]
  have hY₀_ne : Y₀ ≠ 0 := by
    intro h
    have h01 : c = 0 := by simpa [Y₀] using congrFun (congrFun h 0) 1
    dsimp [c] at h01
    split_ifs at h01 with hz
    · exact one_ne_zero h01
    · exact hz ((mul_eq_zero.mp h01).resolve_left Complex.I_ne_zero)
  have hY₀_tr : (τ * Y₀).trace = 0 := by
    have hτH : τ.IsHermitian := hNσ.isHermitian
    have hτ10 : τ 1 0 = star (τ 0 1) := (congrFun (congrFun hτH 1) 0).symm
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Y₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, add_zero]
    rw [hτ10]
    dsimp [c]
    split_ifs with hz
    · simp [hz]
    · simp; ring
  refine etaChiSq_eq_of_dual_bound_and_witness sldMean (damp γ hγ0.le hγ1.le) σ.mat hσ hNσ h1γ.le
    ?_ pauliZ ?_ ?_ ?_ Y₀ hY₀_H hY₀_tr hY₀_ne ?_
  · intro Y hY htrY
    rw [petzDualNormSq_sld hσ (channelAdjoint_isHermitian (damp γ hγ0.le hγ1.le) hY),
      petzDualNormSq_sld hNσ hY, hadj_eq]
    have hgap := dampAdjoint_centered_variance_gap γ hγ0.le hγ1.le σ.mat Y σ.trace_one htrY
    have hre := congrArg Complex.re hgap
    have hY00_im : (Y 0 0).im = 0 :=
      Complex.conj_eq_iff_im.mp (congrFun (congrFun hY 0) 0)
    have hY00_sq : ((γ : ℂ) * (Y 0 0) ^ 2).re = γ * (Y 0 0).re ^ 2 := by
      rw [pow_two, Complex.re_ofReal_mul, Complex.mul_re, hY00_im]; ring
    have h1γ_re : ((1 - (γ : ℂ)) * (τ * Y ^ 2).trace).re = (1 - γ) * (τ * Y ^ 2).trace.re := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.re_ofReal_mul]
    rw [Complex.sub_re, h1γ_re, hY00_sq] at hre
    nlinarith [sq_nonneg (Y 0 0).re]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
  · simp [pauliZ, Matrix.trace, Fin.sum_univ_two]
  · intro h; have := congrFun (congrFun h 0) 0; simp [pauliZ] at this
  · rw [petzDualNormSq_sld hσ (channelAdjoint_isHermitian (damp γ hγ0.le hγ1.le) hY₀_H),
      petzDualNormSq_sld hNσ hY₀_H, hadj_eq]
    have hgap := dampAdjoint_centered_variance_gap γ hγ0.le hγ1.le σ.mat Y₀ σ.trace_one hY₀_tr
    have hY00 : Y₀ 0 0 = 0 := by simp [Y₀]
    rw [hY00] at hgap
    have hre := congrArg Complex.re hgap
    have h1γ_re : ((1 - (γ : ℂ)) * (τ * Y₀ ^ 2).trace).re = (1 - γ) * (τ * Y₀ ^ 2).trace.re := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.re_ofReal_mul]
    rw [zero_pow two_ne_zero, mul_zero, Complex.zero_re, Complex.sub_re, h1γ_re] at hre
    linarith

/-- Theorem 4(3): Exact cancellation `m_{WY}((1-p)^2, p^2) = 1/4`. -/
theorem wy_twoCopy_exact_cancellation {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    wyMean.m ((1 - p) ^ 2) (p ^ 2) = 1 / 4 := by
  dsimp only [wyMean]
  rw [Real.sqrt_sq (sub_nonneg.mpr hp1.le), Real.sqrt_sq hp0.le]
  ring

/-- The single-copy Wigner-Yanase contraction formula at `(γ, p)` (eq. (21)). -/
def wySingleCopy (γ p : ℝ) : ℝ :=
  max ((1 - γ) * (1 - p) / (1 - (1 - γ) * p))
    ((1 - γ) * wyMean.m (1 - p) p / wyMean.m (1 - (1 - γ) * p) ((1 - γ) * p))

theorem wySingleCopy_tendsto (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun p => wySingleCopy γ p) (𝓝[<] 1)
      (𝓝 ((1 - γ) / (Real.sqrt γ + Real.sqrt (1 - γ)) ^ 2)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hden_pos : 0 < Real.sqrt γ + Real.sqrt (1 - γ) :=
    add_pos (Real.sqrt_pos.mpr hγ0) (Real.sqrt_pos.mpr h1γ)
  have h1 : Tendsto (fun p : ℝ => (1 - γ) * (1 - p) / (1 - (1 - γ) * p)) (𝓝[<] 1) (𝓝 0) := by
    have hden1 : (1 : ℝ) - (1 - γ) * 1 ≠ 0 := by linarith
    have hc : ContinuousAt (fun p : ℝ => (1 - γ) * (1 - p) / (1 - (1 - γ) * p)) 1 :=
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hden1
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun p : ℝ =>
      (1 - γ) * wyMean.m (1 - p) p / wyMean.m (1 - (1 - γ) * p) ((1 - γ) * p))
      (𝓝[<] 1) (𝓝 ((1 - γ) / (Real.sqrt γ + Real.sqrt (1 - γ)) ^ 2)) := by
    have hc1 : ContinuousAt (fun p : ℝ => wyMean.m (1 - p) p) 1 := by
      dsimp only [wyMean]
      exact (((Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub continuousAt_id)).add
        (Real.continuous_sqrt.continuousAt.comp continuousAt_id)).div_const 2).pow 2
    have hc2 : ContinuousAt (fun p : ℝ => wyMean.m (1 - (1 - γ) * p) ((1 - γ) * p)) 1 := by
      dsimp only [wyMean]
      exact (((Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))).add
        (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul continuousAt_id))).div_const 2).pow 2
    have hval2 : wyMean.m (1 - (1 - γ) * 1) ((1 - γ) * 1) ≠ 0 := by
      dsimp only [wyMean]; simp only [mul_one, sub_sub_cancel]
      exact (sq_pos_of_pos (div_pos hden_pos two_pos)).ne'
    have hc : ContinuousAt (fun p : ℝ =>
        (1 - γ) * wyMean.m (1 - p) p / wyMean.m (1 - (1 - γ) * p) ((1 - γ) * p)) 1 :=
      (continuousAt_const.mul hc1).div hc2 hval2
    have heq : (1 - γ) * wyMean.m (1 - 1) 1 / wyMean.m (1 - (1 - γ) * 1) ((1 - γ) * 1) =
        (1 - γ) / (Real.sqrt γ + Real.sqrt (1 - γ)) ^ 2 := by
      dsimp only [wyMean]; simp only [sub_self, Real.sqrt_zero, Real.sqrt_one, zero_add, mul_one,
        sub_sub_cancel]
      field_simp [hden_pos.ne']
    rw [← heq]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hmax := h1.max h2
  have hpos : 0 ≤ (1 - γ) / (Real.sqrt γ + Real.sqrt (1 - γ)) ^ 2 := by positivity
  simpa [wySingleCopy, max_eq_right hpos] using hmax

/-- Theorem 4(3) numeric bound at `γ = 0.3, p = 0.99`: `η_{χ²_{WY}}(A_{0.3}, σ_{0.99}) < 0.436567 < 0.49`. -/
theorem wySingleCopy_numeric :
    wySingleCopy 0.3 0.99 < 0.436567 ∧ (0.436567 : ℝ) < (1 - 0.3) ^ 2 := by
  refine ⟨?_, by norm_num⟩
  unfold wySingleCopy
  dsimp only [wyMean]
  refine max_lt (by norm_num) ?_
  have hs1 : Real.sqrt (1 - (0.99 : ℝ)) = 0.1 := by
    rw [show (1 - (0.99 : ℝ)) = (0.1 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt (0.99 : ℝ) < 0.994988 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3 : (0.5540758 : ℝ) < Real.sqrt (1 - (1 - 0.3) * 0.99) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs4 : (0.8324662 : ℝ) < Real.sqrt ((1 - 0.3) * 0.99) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [hs1]
  have hnum : (0.1 + Real.sqrt 0.99) / 2 < (0.1 + 0.994988) / 2 := by linarith only [hs2]
  have hden : (0.5540758 + 0.8324662) / 2 <
      (Real.sqrt (1 - (1 - 0.3) * 0.99) + Real.sqrt ((1 - 0.3) * 0.99)) / 2 := by
    linarith only [hs3, hs4]
  have hden_pos : 0 < ((Real.sqrt (1 - (1 - 0.3) * 0.99) + Real.sqrt ((1 - 0.3) * 0.99)) / 2) ^ 2 :=
    sq_pos_of_pos (by linarith only [hden])
  rw [div_lt_iff₀ hden_pos]
  have hnum_sq : ((0.1 + Real.sqrt 0.99) / 2) ^ 2 < ((0.1 + 0.994988) / 2) ^ 2 :=
    pow_lt_pow_left₀ hnum (by positivity) two_ne_zero
  have hden_sq : ((0.5540758 + 0.8324662) / 2) ^ 2 <
      ((Real.sqrt (1 - (1 - 0.3) * 0.99) + Real.sqrt ((1 - 0.3) * 0.99)) / 2) ^ 2 :=
    pow_lt_pow_left₀ hden (by norm_num) two_ne_zero
  nlinarith only [hnum_sq, hden_sq]

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
