import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.Continuity
import InfoTheory.Bridge.Quantum
import InfoTheory.Known.Entropy

/-!
# Entropies of coefficient matrices
-/

open scoped BigOperators Matrix ComplexOrder Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc

open InfoTheory

/-! ### Binary entropy -/

theorem log_two_pos'' : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem h2_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    binaryEntropy x = Real.binEntropy x / Real.log 2 := Known.binaryEntropy_eq_binEntropy h0 h1

theorem h2_strictConcave : StrictConcaveOn ℝ (Set.Icc 0 1) binaryEntropy := by
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have h := Real.strictConcave_binEntropy.2 hx hy hxy ha hb hab
  have hm := convex_Icc (0 : ℝ) 1 hx hy ha.le hb.le hab
  rw [h2_eq hx.1 hx.2, h2_eq hy.1 hy.2, h2_eq hm.1 hm.2]
  simp only [smul_eq_mul] at h ⊢
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_lt_div_of_pos_right h log_two_pos''

theorem h2_concave : ConcaveOn ℝ (Set.Icc 0 1) binaryEntropy := h2_strictConcave.concaveOn

theorem h2_strictMono : StrictMonoOn binaryEntropy (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have hx' : x ∈ Set.Icc (0 : ℝ) 2⁻¹ := by simpa using hx
  have hy' : y ∈ Set.Icc (0 : ℝ) 2⁻¹ := by simpa using hy
  rw [h2_eq hx.1 (by linarith [hx.2]), h2_eq hy.1 (by linarith [hy.2])]
  exact div_lt_div_of_pos_right (Real.binEntropy_strictMonoOn hx' hy' hxy) log_two_pos''

theorem h2_zero : binaryEntropy 0 = 0 := by rw [h2_eq le_rfl zero_le_one]; simp

theorem h2_continuousOn : ContinuousOn binaryEntropy (Set.Icc 0 1) :=
  (Real.binEntropy_continuous.div_const _).continuousOn.congr fun _ hx => h2_eq hx.1 hx.2

theorem two_mul_le_h2 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : 2 * x ≤ binaryEntropy x := by
  have h := h2_concave.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show 0 ≤ 1 - 2 * x by linarith) (show 0 ≤ 2 * x by linarith)
    (show 1 - 2 * x + 2 * x = 1 by ring)
  rw [h2_zero, Known.binaryEntropy_half] at h
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at h
  have e : 2 * x * (1 / 2) = x := by ring
  rwa [e] at h

/-- The entropy excess `h₂(x) - 2x` is at most `log₂(5/4)`. -/
theorem h2_sub_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : binaryEntropy x - 2 * x ≤ log2 (5 / 4) := by
  rw [h2_eq h0 h1, log2, sub_le_iff_le_add, div_le_iff₀ log_two_pos'', add_mul,
    div_mul_cancel₀ _ log_two_pos''.ne', Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  -- Gibbs' inequality against the distribution `(1/5, 4/5)`
  have key : ∀ {p q : ℝ}, 0 ≤ p → 0 < q → Real.negMulLog p ≤ -(p * Real.log q) + q - p := by
    intro p q hp hq
    rcases hp.eq_or_lt with rfl | hp
    · simp; exact hq.le
    · have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
      rw [Real.log_div hq.ne' hp.ne'] at h
      have h2 := mul_le_mul_of_nonneg_left h hp.le
      have e : p * (q / p - 1) = q - p := by field_simp
      rw [e] at h2
      rw [Real.negMulLog]; linarith
  have a := key h0 (show (0 : ℝ) < 1 / 5 by norm_num)
  have b := key (sub_nonneg.2 h1) (show (0 : ℝ) < 4 / 5 by norm_num)
  have l1 : Real.log (1 / 5) = - Real.log 5 := by rw [one_div, Real.log_inv]
  have l4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have l2 : Real.log (4 / 5) = 2 * Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), l4]
  have l3 : Real.log (5 / 4) = Real.log 5 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), l4]
  rw [l1] at a; rw [l2] at b; rw [l3]
  linarith

/-- Equality at `x = 1/5`. -/
theorem h2_fifth : binaryEntropy (1 / 5) - 2 * (1 / 5) = log2 (5 / 4) := by
  rw [h2_eq (by norm_num) (by norm_num), Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog, log2]
  have l1 : Real.log (1 / 5) = - Real.log 5 := by rw [one_div, Real.log_inv]
  have l4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have l2 : Real.log (1 - 1 / 5) = 2 * Real.log 2 - Real.log 5 := by
    rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num, Real.log_div (by norm_num) (by norm_num), l4]
  have l3 : Real.log (5 / 4) = Real.log 5 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), l4]
  rw [l1, l2, l3]
  field_simp [log_two_pos''.ne']
  ring

/-- Weighted Jensen inequality for binary entropy, in homogeneous form. -/
theorem h2_jensen {ι : Type} [Fintype ι] {W x : ι → ℝ} (hW : ∀ i, 0 ≤ W i) (h1 : ∑ i, W i = 1)
    (hx0 : ∀ i, 0 ≤ x i) (hx : ∀ i, x i ≤ W i) :
    ∑ i, W i * binaryEntropy (x i / W i) ≤ binaryEntropy (∑ i, x i) := by
  have h := h2_concave.le_map_sum (t := Finset.univ) (w := W) (p := fun i => x i / W i)
    (fun i _ => hW i) h1 (fun i _ => ⟨div_nonneg (hx0 i) (hW i), div_le_one_of_le₀ (hx i) (hW i)⟩)
  simp only [smul_eq_mul] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (hW i).eq_or_lt with h0 | h0
  · have : x i = 0 := le_antisymm (by rw [h0]; exact hx i) (hx0 i)
    rw [this]; simp
  · field_simp

/-! ### Spectral data of a coefficient matrix -/

variable {A B R : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype R] [DecidableEq R]

theorem spectral (M : Matrix A B ℂ) (hH : (M * Mᴴ).IsHermitian) :
    (∀ i, 0 ≤ hH.eigenvalues i) ∧ ∑ i, hH.eigenvalues i = hs M ∧
      (∀ i, hH.eigenvalues i ≤ lamMax M) ∧
      ∀ c, 0 ≤ c → (∀ i, hH.eigenvalues i ≤ c) → lamMax M ≤ c := by
  obtain ⟨E, hEE, hEE', hYY, hYrow, hEcol⟩ := exists_spectral M hH
  let Y : Matrix A B ℂ := Eᴴ * M
  obtain ⟨lam, hlam'⟩ : ∃ lam, lam = hH.eigenvalues := ⟨_, rfl⟩
  rw [← hlam'] at hYY hYrow ⊢
  change Y * Yᴴ = _ at hYY
  change ∀ i, hv (Y i) = lam i at hYrow
  have hYs : hs Y = hs M := by
    have h2 : (hs Y : ℂ) = hs M := by
      rw [← trace_conjTranspose_mul]
      simp only [Y]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc E, hEE', Matrix.one_mul, trace_conjTranspose_mul]
    exact_mod_cast h2
  refine ⟨fun i => by rw [← hYrow]; exact hv_nonneg _, ?_, fun i => ?_,
    fun c hc hle => ?_⟩
  · rw [← hYs, hs_eq_sum_row]
    exact Finset.sum_congr rfl fun i _ => (hYrow i).symm
  · have h1 := hv_vecMul_le M (fun x => E x i)
    have h2 : star (fun x => E x i) ᵥ* M = Y i := by
      funext b; simp [Y, Matrix.vecMul, dotProduct, Matrix.mul_apply]
    rwa [h2, hYrow, hEcol, mul_one] at h1
  · rw [← lamMax_conjTranspose]
    refine lamMax_le hc fun x => ?_
    let y := Eᴴ *ᵥ x
    have hx : Mᴴ *ᵥ x = Yᴴ *ᵥ y := by
      simp only [Y, y]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, hEE', Matrix.mul_one]
    have hy : hv y = hv x := by
      have := hv_mulVec Eᴴ x
      rw [Matrix.conjTranspose_conjTranspose, hEE', Matrix.one_mulVec, star_dot_self] at this
      exact_mod_cast this
    have h1 : hv (Yᴴ *ᵥ y) = ∑ i, lam i * ‖y i‖ ^ 2 := by
      have := hv_mulVec Yᴴ y
      rw [Matrix.conjTranspose_conjTranspose, hYY] at this
      have h2 : star y ⬝ᵥ (Matrix.diagonal (fun j => (lam j : ℂ)) *ᵥ y) =
          ((∑ i, lam i * ‖y i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def]
        push_cast
        exact Finset.sum_congr rfl fun i _ => by rw [← Complex.conj_mul' (y i)]; ring
      rw [h2] at this
      exact_mod_cast this
    rw [hx, h1, ← hy, hv, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)

/-! ### Von Neumann entropy with arbitrary index types -/

theorem vN_eq {n : ℕ} (e : A ≃ Fin n) (X : Matrix A A ℂ) :
    vN X = matEntropy (X.submatrix e.symm e.symm) := by
  have h : Fintype.card A = n := by simpa using Fintype.card_congr e
  subst h
  have := Bridge.matEntropy_submatrix_equiv (e.symm.trans (Fintype.equivFin A))
    (X.submatrix (Fintype.equivFin A).symm (Fintype.equivFin A).symm)
  rw [vN, ← this]
  congr 1
  ext i j; simp

theorem vN_fin {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : vN X = matEntropy X := by
  rw [vN_eq (Equiv.refl _)]; rfl

/-- Reindexed coefficient matrix. -/
noncomputable def finM (M : Matrix A B ℂ) :
    Matrix (Fin (Fintype.card A)) (Fin (Fintype.card B)) ℂ :=
  M.submatrix (Fintype.equivFin A).symm (Fintype.equivFin B).symm

theorem vN_gram (M : Matrix A B ℂ) : vN (M * Mᴴ) = matEntropy (finM M * (finM M)ᴴ) := by
  rw [vN]; congr 1
  rw [finM, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]

theorem finM_conjTranspose (M : Matrix A B ℂ) : finM Mᴴ = (finM M)ᴴ := rfl

theorem vN_gram_comm (M : Matrix A B ℂ) : vN (M * Mᴴ) = vN (Mᴴ * M) := by
  have h := vN_gram Mᴴ
  rw [Matrix.conjTranspose_conjTranspose, finM_conjTranspose, Matrix.conjTranspose_conjTranspose]
    at h
  rw [h, vN_gram, Bridge.matEntropy_mul_conjTranspose_eq_conjTranspose_mul]

theorem matEntropy_gram {n : ℕ} (M : Matrix (Fin n) B ℂ) :
    matEntropy (M * Mᴴ) =
      ∑ i, negPLogP ((Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues i) := by
  simp only [matEntropy, Matrix.isHermitian_mul_conjTranspose_self M, ↓reduceDIte]

theorem hs_finM (M : Matrix A B ℂ) : hs (finM M) = hs M := by
  unfold hs finM
  rw [← (Fintype.equivFin A).symm.sum_comp]
  exact Finset.sum_congr rfl fun a _ => by
    rw [← (Fintype.equivFin B).symm.sum_comp]; rfl

theorem lamMax_finM (M : Matrix A B ℂ) : lamMax (finM M) = lamMax M := by
  have hv_e : ∀ {C : Type} [Fintype C] {n : ℕ} (e : Fin n ≃ C) (x : C → ℂ), hv (x ∘ e) = hv x :=
    fun e x => e.sum_comp fun c => ‖x c‖ ^ 2
  have hm : ∀ x : B → ℂ, finM M *ᵥ (x ∘ (Fintype.equivFin B).symm) =
      (M *ᵥ x) ∘ (Fintype.equivFin A).symm := fun x => by
    funext i
    exact (Fintype.equivFin B).symm.sum_comp fun b => M ((Fintype.equivFin A).symm i) b * x b
  refine le_antisymm (lamMax_le (lamMax_nonneg _) fun x => ?_)
    (lamMax_le (lamMax_nonneg _) fun x => ?_)
  · have : x = (x ∘ Fintype.equivFin B) ∘ (Fintype.equivFin B).symm := by funext i; simp
    rw [this, hm, hv_e, hv_e]; exact hv_mulVec_le _ _
  · rw [← hv_e (Fintype.equivFin A).symm, ← hm, ← hv_e (Fintype.equivFin B).symm x]
    exact hv_mulVec_le _ _

theorem negPLogP_nonneg' {x : ℝ} (h1 : x ≤ 1) : 0 ≤ negPLogP x := Bridge.negPLogP_nonneg h1

theorem vN_nonneg {M : Matrix A B ℂ} (h : hs M = 1) : 0 ≤ vN (M * Mᴴ) := by
  rw [vN_gram, matEntropy_gram]
  obtain ⟨h0, h1, -, -⟩ := spectral (finM M) (Matrix.isHermitian_mul_conjTranspose_self _)
  rw [hs_finM, h] at h1
  refine Finset.sum_nonneg fun i _ => negPLogP_nonneg' ?_
  rw [← h1]; exact Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ i)

/-- A resource obeying the largest-coefficient bound has entropy at least `h₂(t)`. -/
theorem h2_le_vN {M : Matrix A B ℂ} (h : hs M = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2)
    (hle : lamMax M ≤ 1 - t) : binaryEntropy t ≤ vN (M * Mᴴ) := by
  rw [vN_gram, matEntropy_gram]
  obtain ⟨h0, h1, h2, -⟩ := spectral (finM M) (Matrix.isHermitian_mul_conjTranspose_self _)
  rw [hs_finM, h] at h1
  set lam := (Matrix.isHermitian_mul_conjTranspose_self (finM M)).eigenvalues
  obtain ⟨q, hq0, hqd, hq1, hqm⟩ := coupling ht0 ht h0 h1
    fun i => (h2 i).trans (by rw [lamMax_finM]; exact hle)
  let I := Fin (Fintype.card A) × Fin (Fintype.card A)
  let v : I → Fin (Fintype.card A) → ℝ := fun p i =>
    (1 - t) * (if p.1 = i then 1 else 0) + t * (if p.2 = i then 1 else 0)
  have hv0 : ∀ p i, 0 ≤ v p i := fun p i => by
    have : (0 : ℝ) ≤ 1 - t := by linarith
    simp only [v]; split <;> split <;> simp <;> linarith
  have hlam : ∀ i, lam i = ∑ p : I, q p.1 p.2 * v p i := fun i => by
    rw [← hqm i]
    simp only [v, I, Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
      mul_zero, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_eq]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_eq]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hq1' : ∑ p : I, q p.1 p.2 = 1 := by rw [Fintype.sum_prod_type]; exact hq1
  have hbin : ∀ p : I, q p.1 p.2 * binaryEntropy t = q p.1 p.2 * ∑ i, negPLogP (v p i) := by
    rintro ⟨a, b⟩
    have n0 : negPLogP 0 = 0 := by simp [negPLogP]
    have n1 : negPLogP 1 = 0 := by simp [negPLogP, log2]
    by_cases hab : a = b
    · subst hab
      rcases mul_eq_zero.1 (hqd a) with h | h
      · subst h
        have : ∀ i, negPLogP (v (a, a) i) = 0 := fun i => by
          by_cases hi : a = i <;> simp [v, hi, n0, n1]
        rw [h2_zero]; simp [this]
      · simp [h]
    · congr 1
      have : ∀ i, negPLogP (v (a, b) i) =
          (if a = i then negPLogP (1 - t) else 0) + (if b = i then negPLogP t else 0) := fun i => by
        by_cases h1 : a = i
        · have h2 : b ≠ i := fun h => hab (h1.trans h.symm)
          simp [v, h1, h2]
        · by_cases h2 : b = i <;> simp [v, h1, h2, n0]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [binaryEntropy, add_comm]
  calc binaryEntropy t = ∑ p : I, q p.1 p.2 * ∑ i, negPLogP (v p i) := by
        rw [← Finset.sum_congr rfl fun p _ => hbin p, ← Finset.sum_mul, hq1', one_mul]
    _ = ∑ i, ∑ p : I, q p.1 p.2 * negPLogP (v p i) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ i, negPLogP (lam i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hlam i]
        have := Bridge.concaveOn_negPLogP.le_map_sum (t := Finset.univ)
          (w := fun p : I => q p.1 p.2) (p := fun p => v p i) (fun p _ => hq0 _ _) hq1'
          (fun p _ => hv0 p i)
        simpa only [smul_eq_mul] using this

/-- For two-column coefficient matrices the entropy is `h₂` of the tail. -/
theorem vN_two (T : Matrix R (Fin 2) ℂ) (h : hs T = 1) :
    vN (T * Tᴴ) = binaryEntropy (tail T) ∧ tail T ≤ 1 / 2 := by
  have e : vN (T * Tᴴ) = matEntropy (Tᴴ * Tᴴᴴ) := by
    rw [vN_gram_comm, vN_fin, Matrix.conjTranspose_conjTranspose]
  obtain ⟨h0, h1, h2, h3⟩ := spectral Tᴴ (Matrix.isHermitian_mul_conjTranspose_self _)
  rw [e, matEntropy_gram]
  set lam := (Matrix.isHermitian_mul_conjTranspose_self Tᴴ).eigenvalues
  rw [hs_conjTranspose, h, Fin.sum_univ_two] at h1
  rw [lamMax_conjTranspose] at h2 h3
  rw [Fin.sum_univ_two, tail, h, binaryEntropy]
  rcases le_total (lam 0) (lam 1) with hle | hle
  · have : lamMax T = lam 1 := le_antisymm (h3 _ (h0 1) fun i => by
      fin_cases i; exacts [hle, le_rfl]) (h2 1)
    rw [this]
    refine ⟨?_, by linarith⟩
    rw [show 1 - lam 1 = lam 0 by linarith, show 1 - lam 0 = lam 1 by linarith]
  · have : lamMax T = lam 0 := le_antisymm (h3 _ (h0 0) fun i => by
      fin_cases i; exacts [le_rfl, hle]) (h2 0)
    rw [this]
    refine ⟨?_, by linarith⟩
    rw [show 1 - lam 0 = lam 1 by linarith, show 1 - lam 1 = lam 0 by linarith, add_comm]

/-- Passing through an isometry on the second system. -/
theorem isometry_facts {D : Type} [Fintype D] [DecidableEq D] (T : Matrix R (Fin 2) ℂ)
    {U : Matrix D (Fin 2) ℂ} (hU : Uᴴ * U = 1) :
    hs (T * Uᵀ) = hs T ∧ lamMax (T * Uᵀ) = lamMax T ∧ (T * Uᵀ) * (T * Uᵀ)ᴴ = T * Tᴴ := by
  have hU' : ∑ _i : Unit, Uᴴ * U = 1 := by simpa using hU
  have hg : (T * Uᵀ) * (T * Uᵀ)ᴴ = T * Tᴴ := by
    have h1 : Uᵀ * Uᵀᴴ = 1 := by
      have := congrArg Matrix.transpose hU
      rw [Matrix.transpose_mul, Matrix.transpose_one] at this
      exact this
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, h1, Matrix.one_mul]
  refine ⟨by simpa using sum_hs_mul_right (fun _ : Unit => U) hU' T, ?_, hg⟩
  have h : ∀ x, hv ((T * Uᵀ)ᵀ *ᵥ x) = hv (Tᵀ *ᵥ x) := fun x => by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
    simpa using sum_hv_mulVec (fun _ : Unit => U) hU' (Tᵀ *ᵥ x)
  rw [← lamMax_transpose, ← lamMax_transpose T]
  exact le_antisymm (lamMax_le (lamMax_nonneg _) fun x => by rw [h]; exact hv_mulVec_le _ _)
    (lamMax_le (lamMax_nonneg _) fun x => by rw [← h]; exact hv_mulVec_le _ _)

/-- Outputs of a qubit-input Kraus operator: entropy is `h₂` of the tail. -/
theorem vN_kraus {D : Type} [Fintype D] [DecidableEq D] (hD : 2 ≤ Fintype.card D)
    (X : Matrix R (Fin 2) ℂ) (K : Matrix D (Fin 2) ℂ) (h : hs (X * Kᵀ) = 1) :
    vN ((X * Kᵀ) * (X * Kᵀ)ᴴ) = binaryEntropy (tail (X * Kᵀ)) ∧ tail (X * Kᵀ) ≤ 1 / 2 := by
  obtain ⟨U, S, hU, hK⟩ := exists_polar hD K
  have e : X * Kᵀ = (X * Sᵀ) * Uᵀ := by rw [hK, Matrix.transpose_mul, Matrix.mul_assoc]
  obtain ⟨h1, h2, h3⟩ := isometry_facts (X * Sᵀ) hU
  have h4 : tail (X * Sᵀ * Uᵀ) = tail (X * Sᵀ) := by rw [tail, tail, h1, h2]
  rw [e] at h ⊢
  rw [h3, h4]
  exact vN_two _ (h1.symm.trans h)

/-! ### Homogeneous extension of a phase-invariant function -/

/-- `‖M‖² e(M/‖M‖)`. -/
noncomputable def homExt (e : Matrix A B ℂ → ℝ) (M : Matrix A B ℂ) : ℝ :=
  hs M * e (((1 / Real.sqrt (hs M) : ℝ) : ℂ) • M)

theorem homExt_homog {e : Matrix A B ℂ → ℝ} (hph : ∀ c : ℂ, ‖c‖ = 1 → ∀ M, e (c • M) = e M)
    (h0 : ∀ M, hs M = 1 → 0 ≤ e M) : Homog e (homExt e) where
  unit M h := by simp [homExt, h]
  smul c M := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp [homExt, hs]
    rcases (hs_nonneg M).eq_or_lt with hM | hM
    · rw [homExt, homExt, hs_smul, ← hM]; simp
    have hn : (‖c‖ : ℂ) ≠ 0 := by simpa using hc
    have e1 : ((1 / Real.sqrt (hs (c • M)) : ℝ) : ℂ) • c • M =
        (c / (‖c‖ : ℂ)) • ((1 / Real.sqrt (hs M) : ℝ) : ℂ) • M := by
      rw [smul_smul, smul_smul, hs_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      congr 1
      push_cast
      have : ((Real.sqrt (hs M) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 hM).ne'
      field_simp
    rw [homExt, homExt, e1, hph _ (by rw [norm_div]; simp [hc]), hs_smul]; ring
  nonneg M := by
    rcases (hs_nonneg M).eq_or_lt with hM | hM
    · rw [homExt, ← hM]; simp
    · refine mul_nonneg hM.le (h0 _ ?_)
      rw [hs_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
        Real.sq_sqrt hM.le]
      field_simp

/-- Homogeneous entanglement entropy. -/
noncomputable def ent (M : Matrix A B ℂ) : ℝ := homExt (fun M => vN (M * Mᴴ)) M

theorem smul_gram (c : ℂ) (M : Matrix A B ℂ) :
    (c • M) * (c • M)ᴴ = ((‖c‖ ^ 2 : ℝ) : ℂ) • (M * Mᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [RCLike.star_def, Complex.mul_conj']; push_cast; rfl

theorem ent_homog : Homog (fun M : Matrix A B ℂ => vN (M * Mᴴ)) ent :=
  homExt_homog (fun c hc M => by rw [smul_gram, hc]; simp) fun _ h => vN_nonneg h

/-- A lower bound on `E_F` from a bound on every ensemble. -/
theorem le_EF [DecidableEq A] [DecidableEq B] {σ : Matrix (A × B) (A × B) ℂ} (hσ : IsState σ)
    {v : ℝ} (h : ∀ (m : ℕ) (p : Fin m → ℝ) (ψ : Fin m → Matrix A B ℂ), (∀ k, 0 ≤ p k) →
      ∑ k, p k = 1 → (∀ k, hs (ψ k) = 1) → σ = ∑ k, (p k : ℂ) • proj (ψ k) →
      v ≤ ∑ k, p k * vN (ψ k * (ψ k)ᴴ)) : v ≤ EF σ := by
  unfold EF roof
  refine le_csInf (roof_nonempty hσ (fun M : Matrix A B ℂ => vN (M * Mᴴ))) ?_
  rintro r ⟨m, p, ψ, a, b, c, d, rfl⟩
  exact h m p ψ a b c d

/-- Every ensemble bounds `E_F` from above. -/
theorem EF_le {σ : Matrix (A × B) (A × B) ℂ} {m : ℕ} (p : Fin m → ℝ) (ψ : Fin m → Matrix A B ℂ)
    (a : ∀ k, 0 ≤ p k) (b : ∑ k, p k = 1) (c : ∀ k, hs (ψ k) = 1)
    (d : σ = ∑ k, (p k : ℂ) • proj (ψ k)) : EF σ ≤ ∑ k, p k * vN (ψ k * (ψ k)ᴴ) := by
  unfold EF roof
  exact csInf_le (roof_bddBelow ent_homog σ) ⟨m, p, ψ, a, b, c, d, rfl⟩

/-- Homogeneous form of `vN_kraus`. -/
theorem ent_kraus {D : Type} [Fintype D] [DecidableEq D] (hD : 2 ≤ Fintype.card D)
    (X : Matrix R (Fin 2) ℂ) (K : Matrix D (Fin 2) ℂ) :
    ent (X * Kᵀ) = hs (X * Kᵀ) * binaryEntropy (tail (X * Kᵀ) / hs (X * Kᵀ)) ∧
      tail (X * Kᵀ) ≤ hs (X * Kᵀ) / 2 := by
  rcases (hs_nonneg (X * Kᵀ)).eq_or_lt with h | h
  · refine ⟨by rw [ent, homExt, ← h]; simp, ?_⟩
    rw [tail, ← h]; have := lamMax_nonneg (X * Kᵀ); linarith
  let c : ℂ := ((1 / Real.sqrt (hs (X * Kᵀ)) : ℝ) : ℂ)
  have hc : ‖c‖ ^ 2 = 1 / hs (X * Kᵀ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt h.le]
  have e : c • (X * Kᵀ) = (c • X) * Kᵀ := by rw [Matrix.smul_mul]
  have h1 : hs ((c • X) * Kᵀ) = 1 := by rw [← e, hs_smul, hc]; field_simp
  obtain ⟨h2, h3⟩ := vN_kraus hD (c • X) K h1
  have h4 : tail ((c • X) * Kᵀ) = tail (X * Kᵀ) / hs (X * Kᵀ) := by
    rw [← e, tail_homog.smul, hc]; ring
  rw [h4] at h2 h3
  refine ⟨?_, by rw [div_le_iff₀ h] at h3; linarith⟩
  rw [ent, homExt]
  change _ * vN ((c • (X * Kᵀ)) * (c • (X * Kᵀ))ᴴ) = _
  rw [e, h2]

/-! ### The standard two-qubit resource -/

/-- Coefficient matrix of `√(1-t)|00⟩ + √t|11⟩`. -/
noncomputable def stdRes (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((Real.sqrt (1 - t) : ℝ) : ℂ), ((Real.sqrt t : ℝ) : ℂ)]

theorem stdRes_gram {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    stdRes t * (stdRes t)ᴴ = Matrix.diagonal fun i => ((![1 - t, t] i : ℝ) : ℂ) := by
  rw [stdRes, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i
  · simp [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.2 h1)]
  · simp [← Complex.ofReal_mul, Real.mul_self_sqrt h0]

theorem hs_stdRes {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : hs (stdRes t) = 1 := by
  have h : (hs (stdRes t) : ℂ) = 1 := by
    rw [← trace_mul_conjTranspose, stdRes_gram h0 h1, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp
  exact_mod_cast h

theorem vN_stdRes {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    vN (stdRes t * (stdRes t)ᴴ) = binaryEntropy t := by
  rw [vN_fin, stdRes_gram h0 h1, Bridge.matEntropy_diag_real, Fin.sum_univ_two, binaryEntropy]
  simp [add_comm]

theorem lamMax_stdRes {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : lamMax (stdRes t) ≤ 1 - t := by
  refine lamMax_le (by linarith) fun x => ?_
  simp only [stdRes, hv, Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt (by linarith), Real.sq_sqrt h0]
  nlinarith [sq_nonneg ‖x 1‖]

end InfoTheory.PaperProofs.QubitLocc
