import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Theorem1Parts234
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.Elementwise

namespace InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent

/-! ### 1. Kronecker Product on `Fin d₁ × Fin d₂ ≃ Fin (d₁ * d₂)` and Tensor Powers -/

/-- Kronecker product of two square complex matrices, indexed on `Fin (d₁ * d₂)` via `finProdFinEquiv`. -/
def kronMat {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ :=
  Matrix.of fun i j =>
    A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
    B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

lemma kronMat_apply {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ)
    (i j : Fin (d₁ * d₂)) :
    kronMat A B i j = A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := rfl

lemma kronMat_one {d₁ d₂ : ℕ} :
    kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) (1 : Matrix (Fin d₂) (Fin d₂) ℂ) = 1 := by
  ext i j
  rw [kronMat_apply]
  by_cases hij : i = j
  · subst hij; simp [Matrix.one_apply_eq]
  · have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j := fun h => hij (finProdFinEquiv.symm.injective h)
    rw [Matrix.one_apply_ne hij]
    by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
    · have h2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := fun h2 =>
        hne (Prod.ext h1 h2)
      simp [Matrix.one_apply_ne h2]
    · simp [Matrix.one_apply_ne h1]

lemma kronMat_mul {d₁ d₂ : ℕ} (A₁ A₂ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    kronMat A₁ B₁ * kronMat A₂ B₂ = kronMat (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  simp only [Matrix.mul_apply, kronMat_apply]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin d₁ × Fin d₂ =>
    A₁ (finProdFinEquiv.symm i).1 p.1 * B₁ (finProdFinEquiv.symm i).2 p.2 *
      (A₂ p.1 (finProdFinEquiv.symm j).1 * B₂ p.2 (finProdFinEquiv.symm j).2)),
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

lemma kronMat_conjTranspose {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (kronMat A B)ᴴ = kronMat Aᴴ Bᴴ := by
  ext i j
  simp [kronMat_apply, Matrix.conjTranspose_apply]

lemma kronMat_smul_left {d₁ d₂ : ℕ} (c : ℂ) (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    kronMat (c • A) B = c • kronMat A B := by
  ext i j; simp [kronMat_apply, mul_assoc]

lemma kronMat_smul_right {d₁ d₂ : ℕ} (c : ℂ) (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    kronMat A (c • B) = c • kronMat A B := by
  ext i j; simp [kronMat_apply]; ring

lemma kronMat_add_left {d₁ d₂ : ℕ} (A₁ A₂ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    kronMat (A₁ + A₂) B = kronMat A₁ B + kronMat A₂ B := by
  ext i j; simp [kronMat_apply, add_mul]

lemma kronMat_add_right {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    kronMat A (B₁ + B₂) = kronMat A B₁ + kronMat A B₂ := by
  ext i j; simp [kronMat_apply, mul_add]

lemma kronMat_posSemidef {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (kronMat A B).PosSemidef := by
  -- A = A^{1/2} A^{1/2} and B = B^{1/2} B^{1/2}, so kronMat A B = (kronMat A^{1/2} B^{1/2})ᴴ * (kronMat A^{1/2} B^{1/2})!
  have hA12 : matRpow A (1 / 2) * matRpow A (1 / 2) = A := by
    rw [matRpow_add hA.isHermitian, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, matRpow_one hA]
  have hB12 : matRpow B (1 / 2) * matRpow B (1 / 2) = B := by
    rw [matRpow_add hB.isHermitian, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, matRpow_one hB]
  set M := kronMat (matRpow A (1 / 2)) (matRpow B (1 / 2))
  have hMM : Mᴴ * M = kronMat A B := by
    simp only [M, kronMat_conjTranspose, (matRpow_isHermitian A (1 / 2)).eq,
      (matRpow_isHermitian B (1 / 2)).eq, kronMat_mul, hA12, hB12]
  rw [← hMM]
  exact Matrix.posSemidef_conjTranspose_mul_self M

lemma kronMat_effectSet {d₁ d₂ : ℕ} {T₁ : Matrix (Fin d₁) (Fin d₁) ℂ}
    {T₂ : Matrix (Fin d₂) (Fin d₂) ℂ} (hT₁ : T₁ ∈ EffectSet d₁) (hT₂ : T₂ ∈ EffectSet d₂) :
    kronMat T₁ T₂ ∈ EffectSet (d₁ * d₂) := by
  refine ⟨kronMat_posSemidef hT₁.1 hT₂.1, ?_⟩
  rw [Matrix.le_iff]
  have hdiff : (1 : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) - kronMat T₁ T₂ =
      kronMat (1 - T₁) 1 + kronMat T₁ (1 - T₂) := by
    rw [← kronMat_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, kronMat_apply]
    ring
  rw [hdiff]
  exact (kronMat_posSemidef (Matrix.le_iff.mp hT₁.2) Matrix.PosSemidef.one).add
    (kronMat_posSemidef hT₁.1 (Matrix.le_iff.mp hT₂.2))

lemma kronMat_trace {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (kronMat A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, kronMat_apply]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin d₁ × Fin d₂ => A p.1 p.1 * B p.2 p.2),
    Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

lemma kronMat_trReal {d₁ d₂ : ℕ} {A₁ A₂ : Matrix (Fin d₁) (Fin d₁) ℂ}
    {B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian) :
    trReal (kronMat A₁ B₁) (kronMat A₂ B₂) = trReal A₁ A₂ * trReal B₁ B₂ := by
  unfold trReal
  rw [kronMat_mul, kronMat_trace, Complex.mul_re]
  have him : ∀ {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ), X.IsHermitian → Y.IsHermitian → (X * Y).trace.im = 0 := by
    intro d X Y hX hY
    have hconj : star (X * Y).trace = (X * Y).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, hY.eq, Matrix.trace_mul_comm]
    have := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  rw [him A₁ A₂ hA₁ hA₂, him B₁ B₂ hB₁ hB₂, mul_zero, sub_zero]

/-- Reindex a square matrix along an equivalence `e : Fin m ≃ Fin n`. -/
def reindexMat {m n : ℕ} (e : Fin m ≃ Fin n) (A : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.reindex e e A

/-- Canonical equivalence `Fin (d ^ m * d ^ n) ≃ Fin (d ^ (m + n))`. -/
def finPowAddEquiv (d m n : ℕ) : Fin (d ^ m * d ^ n) ≃ Fin (d ^ (m + n)) :=
  finCongr (pow_add d m n).symm

/-- Recursive tensor power `ρ^{⊗ n}` on `Fin (d ^ n)`. -/
def matPow {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : (n : ℕ) → Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ
  | 0 => 1
  | n + 1 => reindexMat (finCongr (pow_succ d n).symm) (kronMat (matPow ρ n) ρ)

lemma matPow_posSemidef {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) :
    ∀ n : ℕ, (matPow ρ n).PosSemidef
  | 0 => Matrix.PosSemidef.one
  | n + 1 => by
    have h1 := kronMat_posSemidef (matPow_posSemidef hρ n) hρ
    exact h1.submatrix _

lemma reindexMat_trace {m n : ℕ} (e : Fin m ≃ Fin n) (A : Matrix (Fin m) (Fin m) ℂ) :
    (reindexMat e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => A i i)

lemma matPow_trace {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ∀ n : ℕ, (matPow ρ n).trace = ρ.trace ^ n
  | 0 => by
      simp only [matPow, Matrix.trace, Matrix.diag, pow_zero]
      have h1 : ∀ i : Fin (d ^ 0), (1 : Matrix (Fin (d ^ 0)) (Fin (d ^ 0)) ℂ) i i = 1 :=
        fun i => Matrix.one_apply_eq i
      simp_rw [h1]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_zero, one_nsmul]
  | n + 1 => by
    simp only [matPow, reindexMat_trace, kronMat_trace, matPow_trace ρ n, pow_succ]

lemma matPow_densitySet {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ ∈ DensitySet d) (n : ℕ) :
    matPow ρ n ∈ DensitySet (d ^ n) :=
  ⟨matPow_posSemidef hρ.1 n, by rw [matPow_trace, hρ.2, one_pow]⟩

/-- Tensor product of `matPow ρ m` and `matPow ρ n` equals `matPow ρ (m + n)` under `finPowAddEquiv`. -/
lemma reindex_kronMat_matPow {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (m n : ℕ) :
    reindexMat (finPowAddEquiv d m n) (kronMat (matPow ρ m) (matPow ρ n)) = matPow ρ (m + n) := by
  induction n with
  | zero =>
    ext i j
    simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, finPowAddEquiv,
      kronMat_apply, matPow, Nat.add_zero]
    have hsymm : ∀ k : Fin (d ^ m),
        (finProdFinEquiv.symm ((finCongr (pow_add d m 0).symm).symm k)).1 = k ∧
        (finProdFinEquiv.symm ((finCongr (pow_add d m 0).symm).symm k)).2 = 0 := by
      intro k
      refine ⟨Fin.ext ?_, Fin.ext ?_⟩
      · change ((finCongr (pow_add d m 0).symm).symm k).val / 1 = k.val
        rw [Nat.div_one]; rfl
      · change ((finCongr (pow_add d m 0).symm).symm k).val % 1 = 0
        exact Nat.mod_one _
    rw [(hsymm i).1, (hsymm j).1, (hsymm i).2, (hsymm j).2]
    simp [Matrix.one_apply_eq]
  | succ n ih =>
    ext i j
    simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, finPowAddEquiv,
      kronMat_apply, matPow]
    have hi_lt : i.val / d < d ^ (m + n) := by
      have hi : i.val < d ^ (m + n) * d := by
        rw [← pow_succ, Nat.add_assoc]; exact i.isLt
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hj_lt : j.val / d < d ^ (m + n) := by
      have hj : j.val < d ^ (m + n) * d := by
        rw [← pow_succ, Nat.add_assoc]; exact j.isLt
      exact Nat.div_lt_of_lt_mul (by linarith)
    have h1 := congrFun (congrFun ih ⟨i.val / d, hi_lt⟩) ⟨j.val / d, hj_lt⟩
    simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, finPowAddEquiv,
      kronMat_apply] at h1
    have hdiv_mod : ∀ (x : Fin (d ^ (m + (n + 1)))),
        let x1 := (finProdFinEquiv.symm ((finCongr (pow_add d m (n + 1)).symm).symm x))
        let x2 := (finProdFinEquiv.symm ((finCongr (pow_succ d n).symm).symm x1.2))
        let y1 := (finProdFinEquiv.symm ((finCongr (pow_succ d (m + n)).symm).symm x))
        let y2 := (finProdFinEquiv.symm ((finCongr (pow_add d m n).symm).symm y1.1))
        x1.1 = y2.1 ∧ x2.1 = y2.2 ∧ x2.2 = y1.2 := by
      intro x
      refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
      · simp only [finProdFinEquiv_symm_apply, finCongr_symm, finCongr_apply, Fin.divNat, Fin.val_cast]
        rw [Nat.div_div_eq_div_mul, mul_comm d, ← pow_succ]
      · simp only [finProdFinEquiv_symm_apply, finCongr_symm, finCongr_apply, Fin.divNat, Fin.modNat, Fin.val_cast]
        rw [pow_succ, mul_comm (d ^ n) d, Nat.mod_mul_right_div_self]
      · simp only [finProdFinEquiv_symm_apply, finCongr_symm, finCongr_apply, Fin.modNat, Fin.val_cast]
        rw [pow_succ, Nat.mod_mul_left_mod]
    obtain ⟨hi1, hi2, hi3⟩ := hdiv_mod i
    obtain ⟨hj1, hj2, hj3⟩ := hdiv_mod j
    have hL_y1 : (finProdFinEquiv.symm ((finCongr (pow_succ d (m + n)).symm).symm i)).1 =
        ⟨i.val / d, hi_lt⟩ := by
      apply Fin.ext; simp [finProdFinEquiv_symm_apply, Fin.divNat]
    have hR_y1 : (finProdFinEquiv.symm ((finCongr (pow_succ d (m + n)).symm).symm j)).1 =
        ⟨j.val / d, hj_lt⟩ := by
      apply Fin.ext; simp [finProdFinEquiv_symm_apply, Fin.divNat]
    rw [hi1, hj1, hi2, hj2, hi3, hj3, hL_y1, hR_y1, ← mul_assoc, h1]; rfl

/-! ### 2. Theorem 2 (`thm:smooth`): Unconditional Smoothness Sufficiency and Corner Localization -/

/-- Left derivative of a convex function `Φ` on `(0, 1)` at `t ∈ (0, 1)`:
`Φ'_-(t) = sup_{u ∈ (0, t)} (Φ(t) - Φ(u)) / (t - u)`. -/
def leftDeriv (Φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup ((fun u => (Φ t - Φ u) / (t - u)) '' Set.Ioo (0 : ℝ) t)

/-- Right derivative of a convex function `Φ` on `(0, 1)` at `t ∈ (0, 1)`:
`Φ'_+(t) = inf_{v ∈ (t, 1)} (Φ(v) - Φ(t)) / (v - t)`. -/
def rightDeriv (Φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf ((fun v => (Φ v - Φ t) / (v - t)) '' Set.Ioo t 1)

/-- Corner set `𝒩 = {t ∈ (0, 1) : Φ'_-(t) < Φ'_+(t)}`. -/
def cornerSet (Φ : ℝ → ℝ) : Set ℝ :=
  {t ∈ Set.Ioo (0 : ℝ) 1 | leftDeriv Φ t < rightDeriv Φ t}

/-- Helper: basic properties of `Φ(t) = lim_{n → ∞} t d_{1/(1-t), n}` for any singleton sequence:
convex, non-decreasing, and `c₀`-Lipschitz on `(0, 1)`. -/
lemma theorem2_phi_props {D : ℕ → ℕ} {c₀ : ℝ}
    (H : ∀ n : ℕ, BlockHypothesis (D n) (n + 1) c₀)
    (ρ : ∀ n : ℕ, Matrix (Fin (D n)) (Fin (D n)) ℂ)
    (hA : ∀ n : ℕ, (H n).A = {ρ n})
    {d : ℝ → ℝ}
    (hd : ∀ α : ℝ, 1 < α → Filter.Tendsto (fun n => dAlphaN (H n) α) Filter.atTop (nhds (d α))) :
    let Φ : ℝ → ℝ := fun t => t * d (1 / (1 - t))
    ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) Φ ∧
    (∀ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t₂ ∈ Set.Ioo (0 : ℝ) 1, t₁ ≤ t₂ →
      0 ≤ Φ t₂ - Φ t₁ ∧ Φ t₂ - Φ t₁ ≤ c₀ * (t₂ - t₁)) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun n => fenchelConj (finiteExp (H n).A (H n).B (n + 1)) t)
        Filter.atTop (nhds (Φ t))) := by
  intro Φ
  set s : ℕ → ℝ → ℝ := fun n => finiteExp (H n).A (H n).B (n + 1)
  have hc₀ : 0 ≤ c₀ := (H 0).hc₀
  -- Pointwise convergence s_n^*(t) → Φ(t) on (0, 1) (same squeeze as Theorem 1(4)):
  have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1, Filter.Tendsto (fun n => fenchelConj (s n) t) Filter.atTop (nhds (Φ t)) := by
    intro t ht
    have hα : 1 < 1 / (1 - t) := one_lt_one_div (by linarith [ht.2]) (by linarith [ht.1])
    have htd : Filter.Tendsto (fun n => t * dAlphaN (H n) (1 / (1 - t))) Filter.atTop (nhds (Φ t)) :=
      tendsto_const_nhds.mul (hd _ hα)
    have herr : Filter.Tendsto (fun n : ℕ =>
        Real.log (4 * (v_n (n + 1) c₀ : ℝ) * (1 + 2 * (Nat.ceil (((n + 1 : ℕ) : ℝ) * c₀ / Real.log 2) : ℝ))) /
          ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have hlog_div : Filter.Tendsto (fun n : ℕ => Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        exact h1.comp (Filter.tendsto_atTop_atTop.mpr fun b =>
          ⟨Nat.ceil (max b 0), fun n hn => by
            have : max b 0 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
            have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
            linarith [le_max_left b 0]⟩)
      set C : ℝ := 4 * (c₀ / Real.log 2 + 3) * (1 + 2 * (c₀ / Real.log 2 + 1))
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hC_pos : 0 < C := by
        have : 0 ≤ c₀ / Real.log 2 := div_nonneg hc₀ hlog2.le; positivity
      have hupper : Filter.Tendsto (fun n : ℕ => (Real.log C + 2 * Real.log ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ))
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => Real.log C / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
        have h2 : Filter.Tendsto (fun n : ℕ => 2 * (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))
            Filter.atTop (nhds 0) := by simpa using tendsto_const_nhds.mul hlog_div
        have h3 := h1.add h2; simp only [add_zero] at h3
        exact h3.congr fun n => by ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun n => ?_) (fun n => ?_)
      · have hv_ge1 : (1 : ℝ) ≤ v_n (n + 1) c₀ := by simp only [v_n]; push_cast; linarith
        have : (0 : ℝ) ≤ Nat.ceil (((n + 1 : ℕ) : ℝ) * c₀ / Real.log 2) := Nat.cast_nonneg _
        exact div_nonneg (Real.log_nonneg (by nlinarith)) (Nat.cast_nonneg _)
      · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
        have hceil_ub : (Nat.ceil (((n + 1 : ℕ) : ℝ) * c₀ / Real.log 2) : ℝ) ≤
            (c₀ / Real.log 2 + 1) * ((n + 1 : ℕ) : ℝ) := by
          have h1 := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hn1_pos.le hc₀) hlog2.le)
          have h2 : ((n + 1 : ℕ) : ℝ) * c₀ / Real.log 2 = (c₀ / Real.log 2) * ((n + 1 : ℕ) : ℝ) := by ring
          nlinarith
        have hv_ub : (v_n (n + 1) c₀ : ℝ) ≤ (c₀ / Real.log 2 + 3) * ((n + 1 : ℕ) : ℝ) := by
          simp only [v_n]; push_cast at hceil_ub hn1 ⊢; nlinarith
        have harg_ub : 4 * (v_n (n + 1) c₀ : ℝ) *
            (1 + 2 * (Nat.ceil (((n + 1 : ℕ) : ℝ) * c₀ / Real.log 2) : ℝ)) ≤
            C * ((n + 1 : ℕ) : ℝ) ^ 2 := by
          have h1 : 1 + 2 * (Nat.ceil (((n + 1 : ℕ) : ℝ) * c₀ / Real.log 2) : ℝ) ≤
              (1 + 2 * (c₀ / Real.log 2 + 1)) * ((n + 1 : ℕ) : ℝ) := by nlinarith
          have : 0 ≤ c₀ / Real.log 2 := div_nonneg hc₀ hlog2.le
          calc 4 * (v_n (n + 1) c₀ : ℝ) * (1 + 2 * (Nat.ceil (((n + 1 : ℕ) : ℝ) * c₀ / Real.log 2) : ℝ))
              ≤ 4 * ((c₀ / Real.log 2 + 3) * ((n + 1 : ℕ) : ℝ)) *
                  ((1 + 2 * (c₀ / Real.log 2 + 1)) * ((n + 1 : ℕ) : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hv_ub (by norm_num)) h1 (by positivity) (by positivity)
            _ = C * ((n + 1 : ℕ) : ℝ) ^ 2 := by simp only [C]; ring
        have harg_pos : 0 < 4 * (v_n (n + 1) c₀ : ℝ) *
            (1 + 2 * (Nat.ceil (((n + 1 : ℕ) : ℝ) * c₀ / Real.log 2) : ℝ)) := by
          have : (0 : ℝ) < v_n (n + 1) c₀ := by simp only [v_n]; positivity
          positivity
        have hlog := Real.log_le_log harg_pos harg_ub
        have hlog_rhs : Real.log (C * ((n + 1 : ℕ) : ℝ) ^ 2) =
            Real.log C + 2 * Real.log ((n + 1 : ℕ) : ℝ) := by
          rw [Real.log_mul hC_pos.ne' (pow_pos hn1_pos 2).ne', Real.log_pow]; norm_num
        linarith
    have hsub : Filter.Tendsto (fun n : ℕ =>
        t * dAlphaN (H n) (1 / (1 - t)) -
        Real.log (4 * (v_n (n + 1) c₀ : ℝ) * (1 + 2 * (Nat.ceil (((n + 1 : ℕ) : ℝ) * c₀ / Real.log 2) : ℝ))) /
          ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds (Φ t)) := by
      simpa only [sub_zero] using htd.sub herr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hsub htd
      (fun n => (theorem1_part4_singleton_collapse (H n) (hA n) ht).1)
      (fun n => (theorem1_part4_singleton_collapse (H n) (hA n) ht).2)
  refine ⟨?_, ?_, hpt⟩
  · -- ConvexOn ℝ (Ioo 0 1) Φ (inherited from convexity of fenchelConj (s n))!
    refine ⟨convex_Ioo 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab => ?_⟩
    have ht_mem : a • t₁ + b • t₂ ∈ Set.Ioo (0 : ℝ) 1 := convex_Ioo 0 1 ht₁ ht₂ ha hb hab
    have hle_n : ∀ n, fenchelConj (s n) (a * t₁ + b * t₂) ≤ a * fenchelConj (s n) t₁ + b * fenchelConj (s n) t₂ := by
      intro n
      obtain ⟨r, _, hreq, _⟩ := (H n).lemma1_basic_sn.2.2.2.2.2.1 (a * t₁ + b * t₂) (by simpa using ht_mem)
      obtain ⟨_, _, _, _, _, hsup, _⟩ := (H n).lemma1_basic_sn
      obtain ⟨r₁, _, hr₁eq, hr₁max⟩ := hsup t₁ ht₁
      obtain ⟨r₂, _, hr₂eq, hr₂max⟩ := hsup t₂ ht₂
      have h1 : t₁ * r - s n r ≤ fenchelConj (s n) t₁ := hr₁eq ▸ hr₁max r
      have h2 : t₂ * r - s n r ≤ fenchelConj (s n) t₂ := hr₂eq ▸ hr₂max r
      have hcomb : (a * t₁ + b * t₂) * r - s n r = a * (t₁ * r - s n r) + b * (t₂ * r - s n r) := by
        calc (a * t₁ + b * t₂) * r - s n r = (a * t₁ + b * t₂) * r - (a + b) * s n r := by rw [hab, one_mul]
          _ = a * (t₁ * r - s n r) + b * (t₂ * r - s n r) := by ring
      dsimp only [s]; rw [hreq]; dsimp only [s] at hcomb h1 h2; rw [hcomb]
      nlinarith
    have hL := hpt (a * t₁ + b * t₂) (by simpa using ht_mem)
    have hR := ((tendsto_const_nhds (x := a)).mul (hpt t₁ ht₁)).add ((tendsto_const_nhds (x := b)).mul (hpt t₂ ht₂))
    simpa [smul_eq_mul] using le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall hle_n)
  · intro t₁ ht₁ t₂ ht₂ ht₁₂
    have hL := (hpt t₂ ht₂).sub (hpt t₁ ht₁)
    constructor
    · exact ge_of_tendsto hL (Filter.Eventually.of_forall fun n =>
        ((H n).lemma1_basic_sn.2.2.2.2.2.2 t₁ ht₁ t₂ ht₂ ht₁₂).1)
    · exact le_of_tendsto hL (Filter.Eventually.of_forall fun n =>
        ((H n).lemma1_basic_sn.2.2.2.2.2.2 t₁ ht₁ t₂ ht₂ ht₁₂).2)

/-- **Theorem 2(1) (Unconditional smoothness sufficiency)**:
at every `t* ∈ (0, 1)` where `Φ(t) = t * d(1 / (1 - t))` is differentiable with derivative `r = Φ'(t*)`,
`s̲(r) = s̄(r) = H(r) = t* * r - Φ(t*)`. -/
theorem theorem2_part1_smooth_point {D : ℕ → ℕ} {c₀ : ℝ}
    (H : ∀ n : ℕ, BlockHypothesis (D n) (n + 1) c₀)
    (ρ : ∀ n : ℕ, Matrix (Fin (D n)) (Fin (D n)) ℂ)
    (hA : ∀ n : ℕ, (H n).A = {ρ n})
    {d : ℝ → ℝ}
    (hd : ∀ α : ℝ, 1 < α → Filter.Tendsto (fun n => dAlphaN (H n) α) Filter.atTop (nhds (d α)))
    {tstar r : ℝ} (htstar : tstar ∈ Set.Ioo (0 : ℝ) 1)
    (hderiv : HasDerivAt (fun t => t * d (1 / (1 - t))) r tstar) :
    let s : ℕ → ℝ → ℝ := fun n => finiteExp (H n).A (H n).B (n + 1)
    lowerExp s r = upperExp s r ∧
    upperExp s r = hoeffdingAntiDiv d r ∧
    hoeffdingAntiDiv d r = tstar * r - tstar * d (1 / (1 - tstar)) := by
  intro s
  set Φ : ℝ → ℝ := fun t => t * d (1 / (1 - t))
  obtain ⟨hΦ_conv, hΦ_inc, hpt⟩ := theorem2_phi_props H ρ hA hd
  have hc₀ : 0 ≤ c₀ := (H 0).hc₀
  -- Step 1: By convexity of Φ and HasDerivAt Φ r tstar, (t - tstar) * r ≤ Φ t - Φ tstar for all t ∈ (0, 1)!
  have hsubgrad : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (t - tstar) * r ≤ Φ t - Φ tstar := by
    intro t ht
    -- Slope (Φ(tstar + λ(t - tstar)) - Φ(tstar)) / λ is ≤ Φ(t) - Φ(tstar) for λ ∈ (0, 1] and tends to (t - tstar) * r as λ ↓ 0!
    have hslope : Filter.Tendsto (fun lam : ℝ => (Φ (tstar + lam * (t - tstar)) - Φ tstar) / lam)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((t - tstar) * r)) := by
      have h1 : HasDerivAt (fun lam : ℝ => Φ (tstar + lam * (t - tstar))) (r * (t - tstar)) 0 := by
        have hg : HasDerivAt (fun lam : ℝ => tstar + lam * (t - tstar)) (t - tstar) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (t - tstar)).const_add tstar
        have hderiv' : HasDerivAt Φ r (tstar + (0 : ℝ) * (t - tstar)) := by simpa using hderiv
        exact HasDerivAt.comp (0 : ℝ) hderiv' hg
      rw [hasDerivAt_iff_tendsto_slope_zero] at h1
      have h2 := h1.mono_left (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x (hx : 0 < x) => ne_of_gt hx))
      simpa [smul_eq_mul, div_eq_inv_mul, mul_comm] using h2
    have hle_ev : ∀ᶠ lam : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (Φ (tstar + lam * (t - tstar)) - Φ tstar) / lam ≤ Φ t - Φ tstar := by
      have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT zero_lt_one
      filter_upwards [hIoo] with lam hlam
      rw [div_le_iff₀ hlam.1]
      have hcv := hΦ_conv.2 htstar ht (by linarith [hlam.2] : 0 ≤ 1 - lam) hlam.1.le (by ring)
      have heq : (1 - lam) • tstar + lam • t = tstar + lam * (t - tstar) := by simp [smul_eq_mul]; ring
      rw [heq] at hcv
      simp only [smul_eq_mul] at hcv
      linarith
    exact le_of_tendsto hslope hle_ev
  -- Hence hoeffdingAntiDiv d r = tstar * r - Φ tstar!
  have hH_eq : hoeffdingAntiDiv d r = tstar * r - Φ tstar := by
    apply le_antisymm
    · refine csSup_le ⟨tstar * r - Φ tstar, tstar, htstar, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩; dsimp only; linarith [hsubgrad t ht]
    · have hbdd : BddAbove ((fun t => t * r - Φ t) '' Set.Ioo (0 : ℝ) 1) :=
        ⟨tstar * r - Φ tstar, by rintro _ ⟨t, ht, rfl⟩; dsimp only; linarith [hsubgrad t ht]⟩
      exact le_csSup hbdd ⟨tstar, htstar, rfl⟩
  -- Step 2: Pick r_n ∈ [0, c₀] attaining s_n^*(tstar) = tstar * r_n - s_n(r_n), and show r_n → r!
  choose r_n hr_n_mem hr_n_eq hr_n_max using fun n => (H n).lemma1_basic_sn.2.2.2.2.2.1 tstar htstar
  have hr_n_tendsto : Filter.Tendsto r_n Filter.atTop (nhds r) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    -- Extract a subsequence φ with |r_n (φ k) - r| ≥ ε for all k!
    have hex : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ε ≤ dist (r_n (φ k)) r := by
      have hrec : ∀ N, ∃ m ≥ N, ε ≤ dist (r_n m) r := hfreq
      choose f hf_ge hf_dist using hrec
      let φ : ℕ → ℕ := Nat.rec (f 0) (fun _ prev => f (prev + 1))
      refine ⟨φ, strictMono_nat_of_lt_succ fun k => ?_, fun k => ?_⟩
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (hf_ge (φ k + 1))
      · cases k with
        | zero => exact hf_dist 0
        | succ k => exact hf_dist (φ k + 1)
    obtain ⟨φ, hφ_mono, hφ_dist⟩ := hex
    -- By compactness of [0, c₀], r_n ∘ φ has a convergent sub-subsequence tending to rbar ∈ [0, c₀]!
    obtain ⟨rbar, _, ψ, hψ_mono, hψ_tend⟩ :=
      isCompact_Icc.tendsto_subseq (x := fun k => r_n (φ k)) (fun k => hr_n_mem (φ k))
    have hbar_ne : rbar ≠ r := by
      intro heq; subst heq
      have hdist_tend : Filter.Tendsto (fun k => dist (r_n (φ (ψ k))) rbar) Filter.atTop (nhds 0) :=
        tendsto_iff_dist_tendsto_zero.mp hψ_tend
      have hge := ge_of_tendsto hdist_tend (Filter.Eventually.of_forall fun k => hφ_dist (ψ k))
      linarith
    -- For every t ∈ (0, 1), (t - tstar) * r_n(n) ≤ s_n^*(t) - s_n^*(tstar); passing to limit along φ ∘ ψ gives
    -- (t - tstar) * rbar ≤ Φ(t) - Φ(tstar)!
    have hsub_bar : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (t - tstar) * rbar ≤ Φ t - Φ tstar := by
      intro t ht
      have hle_k : ∀ k, (t - tstar) * r_n (φ (ψ k)) ≤
          fenchelConj (s (φ (ψ k))) t - fenchelConj (s (φ (ψ k))) tstar := by
        intro k
        set m := φ (ψ k)
        obtain ⟨rt, _, hrteq, hrtmax⟩ := (H m).lemma1_basic_sn.2.2.2.2.2.1 t ht
        have h1 : t * r_n m - s m (r_n m) ≤ fenchelConj (s m) t := by
          dsimp only [s]; rw [hrteq]; exact hrtmax (r_n m)
        have h2 : fenchelConj (s m) tstar = tstar * r_n m - s m (r_n m) := hr_n_eq m
        linarith
      have hL : Filter.Tendsto (fun k => (t - tstar) * r_n (φ (ψ k))) Filter.atTop (nhds ((t - tstar) * rbar)) :=
        tendsto_const_nhds.mul hψ_tend
      have hsub_mono : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
      have hR : Filter.Tendsto (fun k => fenchelConj (s (φ (ψ k))) t - fenchelConj (s (φ (ψ k))) tstar)
          Filter.atTop (nhds (Φ t - Φ tstar)) :=
        ((hpt t ht).comp hsub_mono.tendsto_atTop).sub ((hpt tstar htstar).comp hsub_mono.tendsto_atTop)
      exact le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall hle_k)
    -- Taking t ↓ tstar gives rbar ≤ r; taking t ↑ tstar gives rbar ≥ r, contradicting rbar ≠ r!
    have hle_r : rbar ≤ r := by
      have hslope : Filter.Tendsto (fun t : ℝ => (Φ t - Φ tstar) / (t - tstar))
          (nhdsWithin tstar (Set.Ioi tstar)) (nhds r) := by
        rw [hasDerivAt_iff_tendsto_slope] at hderiv
        have h1 := hderiv.mono_left (nhdsWithin_mono tstar (show Set.Ioi tstar ⊆ {tstar}ᶜ from fun x (hx : tstar < x) => ne_of_gt hx))
        exact h1.congr fun t => slope_def_field Φ tstar t
      have hge_ev : ∀ᶠ t : ℝ in nhdsWithin tstar (Set.Ioi tstar),
          rbar ≤ (Φ t - Φ tstar) / (t - tstar) := by
        filter_upwards [Ioo_mem_nhdsGT htstar.2] with t ht
        rw [le_div_iff₀ (sub_pos.mpr ht.1)]
        linarith [hsub_bar t ⟨lt_trans htstar.1 ht.1, ht.2⟩]
      exact ge_of_tendsto hslope hge_ev
    have hge_r : r ≤ rbar := by
      have hslope : Filter.Tendsto (fun t : ℝ => (Φ t - Φ tstar) / (t - tstar))
          (nhdsWithin tstar (Set.Iio tstar)) (nhds r) := by
        rw [hasDerivAt_iff_tendsto_slope] at hderiv
        have h1 := hderiv.mono_left (nhdsWithin_mono tstar (show Set.Iio tstar ⊆ {tstar}ᶜ from fun x (hx : x < tstar) => ne_of_lt hx))
        exact h1.congr fun t => slope_def_field Φ tstar t
      have hle_ev : ∀ᶠ t : ℝ in nhdsWithin tstar (Set.Iio tstar),
          (Φ t - Φ tstar) / (t - tstar) ≤ rbar := by
        filter_upwards [Ioo_mem_nhdsLT htstar.1] with t ht
        rw [div_le_iff_of_neg (sub_neg.mpr ht.2)]
        linarith [hsub_bar t ⟨ht.1, lt_trans ht.2 htstar.2⟩]
      exact le_of_tendsto hslope hle_ev
    exact hbar_ne (le_antisymm hle_r hge_r)
  -- Step 3: s_n(r) ≤ s_n(r_n) + |r - r_n| = tstar * r_n - s_n^*(tstar) + |r - r_n| → tstar * r - Φ(tstar) = H(r)!
  have hs_ub_n : ∀ n, s n r ≤ tstar * r_n n - fenchelConj (s n) tstar + |r - r_n n| := by
    intro n
    have hlip := (H n).lemma1_basic_sn.2.2.2.1
    have hdist := hlip.dist_le_mul r (r_n n)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hdist
    have hsn_rn : s n (r_n n) = tstar * r_n n - fenchelConj (s n) tstar := by
      have := hr_n_eq n; dsimp only [s]; linarith
    linarith [(abs_le.mp hdist).2]
  have htend_ub : Filter.Tendsto (fun n => tstar * r_n n - fenchelConj (s n) tstar + |r - r_n n|)
      Filter.atTop (nhds (tstar * r - Φ tstar)) := by
    have h1 := ((tendsto_const_nhds (x := tstar)).mul hr_n_tendsto).sub (hpt tstar htstar)
    have h2 : Filter.Tendsto (fun n => |r - r_n n|) Filter.atTop (nhds 0) := by
      simpa [sub_self] using ((tendsto_const_nhds (x := r)).sub hr_n_tendsto).abs
    simpa only [add_zero] using h1.add h2
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n => s n r) :=
    Filter.isBoundedUnder_of ⟨0, fun n => ((H n).lemma1_basic_sn.2.1 r).1⟩
  have hupper_le : upperExp s r ≤ hoeffdingAntiDiv d r := by
    rw [hH_eq, ← htend_ub.limsup_eq]
    exact Filter.limsup_le_limsup (Filter.Eventually.of_forall hs_ub_n)
      hbdd_below.isCoboundedUnder_le htend_ub.isBoundedUnder_le
  obtain ⟨hH_le_bi, hbi_le_low, hlow_le_up⟩ := theorem1_part3_two_stage_gaps H hd r
  exact ⟨by linarith, by linarith, hH_eq⟩

/-- **Theorem 2(2) (Open corner localization and global smoothness corollary)**:
1. `cornerSet Φ` is at most countable.
2. For every `r ∉ ⋃ t₀ ∈ cornerSet Φ, Set.Ioo (leftDeriv Φ t₀) (rightDeriv Φ t₀)`,
   `s̲(r) = s̄(r) = H(r)`.
3. In particular, if `Φ` is differentiable on `(0, 1)`, then `s̲(r) = s̄(r) = H(r)` for all `r ∈ ℝ`. -/
theorem theorem2_part2_corner_localization {D : ℕ → ℕ} {c₀ : ℝ}
    (H : ∀ n : ℕ, BlockHypothesis (D n) (n + 1) c₀)
    (ρ : ∀ n : ℕ, Matrix (Fin (D n)) (Fin (D n)) ℂ)
    (hA : ∀ n : ℕ, (H n).A = {ρ n})
    {d : ℝ → ℝ}
    (hd : ∀ α : ℝ, 1 < α → Filter.Tendsto (fun n => dAlphaN (H n) α) Filter.atTop (nhds (d α))) :
    let s : ℕ → ℝ → ℝ := fun n => finiteExp (H n).A (H n).B (n + 1)
    let Φ : ℝ → ℝ := fun t => t * d (1 / (1 - t))
    (cornerSet Φ).Countable ∧
    (∀ r : ℝ, r ∉ ⋃ t₀ ∈ cornerSet Φ, Set.Ioo (leftDeriv Φ t₀) (rightDeriv Φ t₀) →
      lowerExp s r = upperExp s r ∧ upperExp s r = hoeffdingAntiDiv d r) ∧
    ((∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ Φ t) →
      ∀ r : ℝ, lowerExp s r = upperExp s r ∧ upperExp s r = hoeffdingAntiDiv d r) := by
  intro s Φ
  obtain ⟨hΦ_conv, hΦ_inc, hpt⟩ := theorem2_phi_props H ρ hA hd
  have hc₀ : 0 ≤ c₀ := (H 0).hc₀
  -- Basic convex secant monotonicity on (0, 1):
  have hsec_mono : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      u < t → t < v → (Φ t - Φ u) / (t - u) ≤ (Φ v - Φ t) / (v - t) := by
    intro u hu t ht v hv hut htv
    have huv : 0 < v - u := by linarith
    have h1 := hΦ_conv.2 hu hv (div_nonneg (by linarith : 0 ≤ v - t) huv.le)
      (div_nonneg (by linarith : 0 ≤ t - u) huv.le) (by field_simp [huv.ne']; ring)
    have hcomb : ((v - t) / (v - u)) • u + ((t - u) / (v - u)) • v = t := by
      simp only [smul_eq_mul]; field_simp [huv.ne']; ring
    rw [hcomb] at h1
    simp only [smul_eq_mul] at h1
    rw [div_le_div_iff₀ (sub_pos.mpr hut) (sub_pos.mpr htv)]
    have hmul := mul_le_mul_of_nonneg_right h1 huv.le
    have hR : ((v - t) / (v - u) * Φ u + (t - u) / (v - u) * Φ v) * (v - u) =
        (v - t) * Φ u + (t - u) * Φ v := by field_simp [huv.ne']
    rw [hR] at hmul; nlinarith
  have hsec_bounds : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1, u < v →
      0 ≤ (Φ v - Φ u) / (v - u) ∧ (Φ v - Φ u) / (v - u) ≤ c₀ := by
    intro u hu v hv huv
    have h := hΦ_inc u hu v hv huv.le
    exact ⟨div_nonneg h.1 (sub_pos.mpr huv).le, (div_le_iff₀ (sub_pos.mpr huv)).mpr h.2⟩
  -- Left and right derivatives satisfy 0 ≤ Φ'_-(t) ≤ Φ'_+(t) ≤ c₀ and are monotone in t:
  have hLR_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ leftDeriv Φ t ∧ leftDeriv Φ t ≤ rightDeriv Φ t ∧ rightDeriv Φ t ≤ c₀ := by
    intro t ht
    have hneL : ((fun u => (Φ t - Φ u) / (t - u)) '' Set.Ioo (0 : ℝ) t).Nonempty :=
      ⟨_, t / 2, ⟨by linarith [ht.1], by linarith [ht.1]⟩, rfl⟩
    have hneR : ((fun v => (Φ v - Φ t) / (v - t)) '' Set.Ioo t 1).Nonempty :=
      ⟨_, (t + 1) / 2, ⟨by linarith [ht.2], by linarith [ht.2]⟩, rfl⟩
    have hbddL : BddAbove ((fun u => (Φ t - Φ u) / (t - u)) '' Set.Ioo (0 : ℝ) t) :=
      ⟨c₀, by rintro _ ⟨u, hu, rfl⟩; exact (hsec_bounds u ⟨hu.1, lt_trans hu.2 ht.2⟩ t ht hu.2).2⟩
    have hbddR : BddBelow ((fun v => (Φ v - Φ t) / (v - t)) '' Set.Ioo t 1) :=
      ⟨0, by rintro _ ⟨v, hv, rfl⟩; exact (hsec_bounds t ht v ⟨lt_trans ht.1 hv.1, hv.2⟩ hv.1).1⟩
    refine ⟨?_, ?_, ?_⟩
    · refine le_trans (hsec_bounds (t / 2) ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩ t ht (by linarith [ht.1])).1
        (le_csSup hbddL ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.1]⟩, rfl⟩)
    · refine csSup_le hneL ?_; rintro _ ⟨u, hu, rfl⟩
      refine le_csInf hneR ?_; rintro _ ⟨v, hv, rfl⟩
      exact hsec_mono u ⟨hu.1, lt_trans hu.2 ht.2⟩ t ht v ⟨lt_trans ht.1 hv.1, hv.2⟩ hu.2 hv.1
    · refine le_trans (csInf_le hbddR ⟨(t + 1) / 2, ⟨by linarith [ht.2], by linarith [ht.2]⟩, rfl⟩)
        (hsec_bounds t ht ((t + 1) / 2) ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩ (by linarith [ht.2])).2
  have hRL_mono : ∀ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t₂ ∈ Set.Ioo (0 : ℝ) 1, t₁ < t₂ →
      rightDeriv Φ t₁ ≤ leftDeriv Φ t₂ := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    have hbddL : BddAbove ((fun u => (Φ t₂ - Φ u) / (t₂ - u)) '' Set.Ioo (0 : ℝ) t₂) :=
      ⟨c₀, by rintro _ ⟨u, hu, rfl⟩; exact (hsec_bounds u ⟨hu.1, lt_trans hu.2 ht₂.2⟩ t₂ ht₂ hu.2).2⟩
    have hbddR : BddBelow ((fun v => (Φ v - Φ t₁) / (v - t₁)) '' Set.Ioo t₁ 1) :=
      ⟨0, by rintro _ ⟨v, hv, rfl⟩; exact (hsec_bounds t₁ ht₁ v ⟨lt_trans ht₁.1 hv.1, hv.2⟩ hv.1).1⟩
    calc rightDeriv Φ t₁ ≤ (Φ t₂ - Φ t₁) / (t₂ - t₁) :=
          csInf_le hbddR ⟨t₂, ⟨ht₁₂, ht₂.2⟩, rfl⟩
      _ ≤ leftDeriv Φ t₂ :=
          le_csSup hbddL ⟨t₁, ⟨ht₁.1, ht₁₂⟩, rfl⟩
  -- Part (a): cornerSet Φ is countable (each t ∈ cornerSet Φ has a rational in (leftDeriv Φ t, rightDeriv Φ t),
  -- and these intervals are pairwise disjoint by hRL_mono)!
  have hcount : (cornerSet Φ).Countable := by
    have hex_rat : ∀ t : cornerSet Φ, ∃ q : ℚ, leftDeriv Φ t.1 < (q : ℝ) ∧ (q : ℝ) < rightDeriv Φ t.1 :=
      fun t => exists_rat_btwn t.2.2
    choose q hq using hex_rat
    have hinj : Function.Injective q := by
      intro t₁ t₂ heq
      by_contra hne
      have hne' : t₁.1 ≠ t₂.1 := fun h => hne (Subtype.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have := hRL_mono t₁.1 t₁.2.1 t₂.1 t₂.2.1 hlt
        have h1 := (hq t₁).2; have h2 := (hq t₂).1; rw [heq] at h1; linarith
      · have := hRL_mono t₂.1 t₂.2.1 t₁.1 t₁.2.1 hlt
        have h1 := (hq t₂).2; have h2 := (hq t₁).1; rw [← heq] at h1; linarith
    exact (Set.countable_coe_iff).mp (hinj.countable)
  -- Helper: if leftDeriv Φ t = rightDeriv Φ t at t ∈ (0, 1), then HasDerivAt Φ (leftDeriv Φ t) t!
  have hderiv_of_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, leftDeriv Φ t = rightDeriv Φ t →
      HasDerivAt Φ (leftDeriv Φ t) t := by
    intro t ht heq
    set m := leftDeriv Φ t
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    -- Left: ∃ u ∈ (0, t) with m - ε < (Φ t - Φ u) / (t - u) ≤ m
    have hneL : ((fun u => (Φ t - Φ u) / (t - u)) '' Set.Ioo (0 : ℝ) t).Nonempty :=
      ⟨_, t / 2, ⟨by linarith [ht.1], by linarith [ht.1]⟩, rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hu_gt⟩ := exists_lt_of_lt_csSup hneL (show m - ε < leftDeriv Φ t by linarith)
    -- Right: ∃ v ∈ (t, 1) with m ≤ (Φ v - Φ t) / (v - t) < m + ε
    have hneR : ((fun v => (Φ v - Φ t) / (v - t)) '' Set.Ioo t 1).Nonempty :=
      ⟨_, (t + 1) / 2, ⟨by linarith [ht.2], by linarith [ht.2]⟩, rfl⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, hv_lt⟩ := exists_lt_of_csInf_lt hneR (show rightDeriv Φ t < m + ε by linarith)
    set δ : ℝ := min (t - u) (v - t)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hu.2) (sub_pos.mpr hv.1)
    refine ⟨δ, hδ, fun x hx_ne hx_dist => ?_⟩
    rw [Real.dist_eq] at hx_dist ⊢
    rw [slope_def_field]
    have hx_ne' : x ≠ t := hx_ne
    have hbddL : BddAbove ((fun w => (Φ t - Φ w) / (t - w)) '' Set.Ioo (0 : ℝ) t) :=
      ⟨c₀, by rintro _ ⟨w, hw, rfl⟩; exact (hsec_bounds w ⟨hw.1, lt_trans hw.2 ht.2⟩ t ht hw.2).2⟩
    have hbddR : BddBelow ((fun w => (Φ w - Φ t) / (w - t)) '' Set.Ioo t 1) :=
      ⟨0, by rintro _ ⟨w, hw, rfl⟩; exact (hsec_bounds t ht w ⟨lt_trans ht.1 hw.1, hw.2⟩ hw.1).1⟩
    rcases lt_or_gt_of_ne hx_ne' with hxt | htx
    · -- u < x < t
      have hux : u < x := by linarith [(abs_lt.mp hx_dist).1, min_le_left (t - u) (v - t)]
      have h1 : (Φ t - Φ u) / (t - u) ≤ (Φ t - Φ x) / (t - x) := by
        -- Convexity on u < x < t: (Φ t - Φ u)/(t - u) ≤ (Φ t - Φ x)/(t - x)!
        have hcv := hsec_mono u ⟨hu.1, lt_trans hu.2 ht.2⟩ x ⟨lt_trans hu.1 hux, lt_trans hxt ht.2⟩ t ht hux hxt
        rw [div_le_div_iff₀ (sub_pos.mpr hu.2) (sub_pos.mpr hxt)]
        rw [div_le_div_iff₀ (sub_pos.mpr hux) (sub_pos.mpr hxt)] at hcv
        nlinarith
      have h2 : (Φ t - Φ x) / (t - x) ≤ m := le_csSup hbddL ⟨x, ⟨lt_trans hu.1 hux, hxt⟩, rfl⟩
      have hneg : (Φ x - Φ t) / (x - t) = (Φ t - Φ x) / (t - x) := by
        rw [← neg_sub (Φ t), ← neg_sub t, neg_div_neg_eq]
      rw [hneg, abs_lt]; constructor <;> linarith
    · -- t < x < v
      have hxv : x < v := by linarith [(abs_lt.mp hx_dist).2, min_le_right (t - u) (v - t)]
      have h1 : m ≤ (Φ x - Φ t) / (x - t) := by
        rw [show m = rightDeriv Φ t from heq]
        exact csInf_le hbddR ⟨x, ⟨htx, lt_trans hxv hv.2⟩, rfl⟩
      have h2 : (Φ x - Φ t) / (x - t) ≤ (Φ v - Φ t) / (v - t) := by
        have hcv := hsec_mono t ht x ⟨lt_trans ht.1 htx, lt_trans hxv hv.2⟩ v ⟨lt_trans ht.1 hv.1, hv.2⟩ htx hxv
        rw [div_le_div_iff₀ (sub_pos.mpr htx) (sub_pos.mpr hv.1)]
        rw [div_le_div_iff₀ (sub_pos.mpr htx) (sub_pos.mpr hxv)] at hcv
        nlinarith
      rw [abs_lt]; constructor <;> linarith
  -- Equality s̲ = s̄ = H is closed in ℝ (since s̄ and H are 1-Lipschitz)!
  have heq_of_approx : ∀ r : ℝ,
      (∀ ε > 0, ∃ r' : ℝ, |r - r'| < ε ∧ upperExp s r' = hoeffdingAntiDiv d r') →
      lowerExp s r = upperExp s r ∧ upperExp s r = hoeffdingAntiDiv d r := by
    intro r happrox
    obtain ⟨hH_le_bi, hbi_le_low, hlow_le_up⟩ := theorem1_part3_two_stage_gaps H hd r
    suffices hup : upperExp s r ≤ hoeffdingAntiDiv d r by exact ⟨by linarith, by linarith⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨r', hr', heq'⟩ := happrox (ε / 2) (half_pos hε)
    -- Both upperExp s and hoeffdingAntiDiv d are 1-Lipschitz!
    have hup_lip : upperExp s r ≤ upperExp s r' + |r - r'| := by
      have hle_n : ∀ n, s n r ≤ s n r' + |r - r'| := fun n => by
        have hdist := (H n).lemma1_basic_sn.2.2.2.1.dist_le_mul r r'
        simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hdist
        linarith [(abs_le.mp hdist).2]
      have hbdd_b : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n => s n r) :=
        Filter.isBoundedUnder_of ⟨0, fun n => ((H n).lemma1_basic_sn.2.1 r).1⟩
      have hbdd_a' : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n => s n r') :=
        Filter.isBoundedUnder_of ⟨max r' 0, fun n => ((H n).lemma1_basic_sn.2.1 r').2⟩
      have hbdd_b' : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n => s n r') :=
        Filter.isBoundedUnder_of ⟨0, fun n => ((H n).lemma1_basic_sn.2.1 r').1⟩
      have hcont : ContinuousAt (fun y : ℝ => y + |r - r'|) (Filter.limsup (fun n => s n r') Filter.atTop) :=
        continuousAt_id.add continuousAt_const
      have hmono : Monotone (fun y : ℝ => y + |r - r'|) := fun a b hab => by linarith
      have hadd : Filter.limsup (fun n => s n r' + |r - r'|) Filter.atTop = upperExp s r' + |r - r'| :=
        (hmono.map_limsup_of_continuousAt (F := Filter.atTop) (a := fun n => s n r') hcont
          hbdd_a' hbdd_b'.isCoboundedUnder_le).symm
      rw [← hadd]
      exact Filter.limsup_le_limsup (Filter.Eventually.of_forall hle_n)
        hbdd_b.isCoboundedUnder_le
        (Filter.isBoundedUnder_of ⟨max r' 0 + |r - r'|, fun n => by linarith [((H n).lemma1_basic_sn.2.1 r').2]⟩)
    have hH_lip : hoeffdingAntiDiv d r' ≤ hoeffdingAntiDiv d r + |r - r'| := by
      have hbdd_H : BddAbove ((fun t => t * r - Φ t) '' Set.Ioo (0 : ℝ) 1) := by
        refine ⟨max r 0, ?_⟩; rintro _ ⟨t, ht, rfl⟩
        have hΦ_nn : 0 ≤ Φ t := by
          have hge0 : ∀ k, 0 ≤ fenchelConj (s k) t := fun k => by
            obtain ⟨r0, _, hr0eq, hr0max⟩ := (H k).lemma1_basic_sn.2.2.2.2.2.1 t ht
            have h0 := hr0max 0
            rw [(H k).lemma1_basic_sn.1 0 le_rfl, mul_zero, sub_zero] at h0
            dsimp only [s]; linarith
          exact ge_of_tendsto (hpt t ht) (Filter.Eventually.of_forall hge0)
        nlinarith [ht.1, ht.2, le_max_left r 0, le_max_right r 0]
      refine csSup_le ⟨(1 / 2) * r' - Φ (1 / 2), 1 / 2, by norm_num, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩; dsimp only
      have h1 : t * r - Φ t ≤ hoeffdingAntiDiv d r := le_csSup hbdd_H ⟨t, ht, rfl⟩
      have h2 : t * (r' - r) ≤ |r - r'| := by
        calc t * (r' - r) ≤ t * |r' - r| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.1.le
          _ ≤ 1 * |r' - r| := mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg _)
          _ = |r - r'| := by rw [one_mul, abs_sub_comm]
      linarith
    linarith
  -- Dense smooth points: any nonempty open interval (a, b) ⊆ (0, 1) contains a point t ∉ cornerSet Φ!
  have hdense_smooth : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∃ t ∈ Set.Ioo a b, t ∉ cornerSet Φ := by
    intro a b ha hab hb
    by_contra hall; push Not at hall
    have hsub : Set.Ioo a b ⊆ cornerSet Φ := hall
    have hunc : ¬ (Set.Ioo a b).Countable := by
      intro hc
      have h0 : MeasureTheory.volume (Set.Ioo a b) = 0 := hc.measure_zero MeasureTheory.volume
      rw [Real.volume_Ioo] at h0
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' h0
    exact hunc (hcount.mono hsub)
  -- Helper: any smooth point t ∈ (0, 1) \ cornerSet Φ has equality at r' = leftDeriv Φ t!
  have hsmooth_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ cornerSet Φ →
      upperExp s (leftDeriv Φ t) = hoeffdingAntiDiv d (leftDeriv Φ t) := by
    intro t ht hnc
    have heq : leftDeriv Φ t = rightDeriv Φ t :=
      le_antisymm (hLR_le t ht).2.1 (not_lt.mp fun hlt => hnc ⟨ht, hlt⟩)
    exact (theorem2_part1_smooth_point H ρ hA hd ht (hderiv_of_eq t ht heq)).2.1
  -- Define r0 := inf_{t ∈ (0, 1)} rightDeriv Φ t and r1 := sup_{t ∈ (0, 1)} leftDeriv Φ t!
  set r0 : ℝ := sInf (rightDeriv Φ '' Set.Ioo (0 : ℝ) 1)
  set r1 : ℝ := sSup (leftDeriv Φ '' Set.Ioo (0 : ℝ) 1)
  have hbdd_r0 : BddBelow (rightDeriv Φ '' Set.Ioo (0 : ℝ) 1) :=
    ⟨0, by rintro _ ⟨t, ht, rfl⟩; linarith [(hLR_le t ht).1, (hLR_le t ht).2.1]⟩
  have hbdd_r1 : BddAbove (leftDeriv Φ '' Set.Ioo (0 : ℝ) 1) :=
    ⟨c₀, by rintro _ ⟨t, ht, rfl⟩; linarith [(hLR_le t ht).2.1, (hLR_le t ht).2.2]⟩
  -- Both r0 and r1 are in the closure of {leftDeriv Φ t | t ∉ cornerSet Φ}!
  have hr0_eq : lowerExp s r0 = upperExp s r0 ∧ upperExp s r0 = hoeffdingAntiDiv d r0 := by
    refine heq_of_approx r0 fun ε hε => ?_
    have hne_R : (rightDeriv Φ '' Set.Ioo (0 : ℝ) 1).Nonempty := ⟨_, 1 / 2, by norm_num, rfl⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, ht_lt⟩ := exists_lt_of_csInf_lt hne_R (show r0 < r0 + ε by linarith)
    obtain ⟨t', ht', hnc'⟩ := hdense_smooth 0 t le_rfl ht.1 ht.2.le
    have ht'_mem : t' ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht'.1, lt_trans ht'.2 ht.2⟩
    have h1 : r0 ≤ leftDeriv Φ t' := by
      have hR := csInf_le hbdd_r0 ⟨t', ht'_mem, rfl⟩
      have heq' : leftDeriv Φ t' = rightDeriv Φ t' :=
        le_antisymm (hLR_le t' ht'_mem).2.1 (not_lt.mp fun hlt => hnc' ⟨ht'_mem, hlt⟩)
      linarith
    have h2 : leftDeriv Φ t' ≤ rightDeriv Φ t :=
      le_trans (hLR_le t' ht'_mem).2.1 (le_trans (hRL_mono t' ht'_mem t ht ht'.2) (hLR_le t ht).2.1)
    exact ⟨leftDeriv Φ t', by rw [abs_lt]; constructor <;> linarith, hsmooth_eq t' ht'_mem hnc'⟩
  have hr1_eq : lowerExp s r1 = upperExp s r1 ∧ upperExp s r1 = hoeffdingAntiDiv d r1 := by
    refine heq_of_approx r1 fun ε hε => ?_
    have hne_L : (leftDeriv Φ '' Set.Ioo (0 : ℝ) 1).Nonempty := ⟨_, 1 / 2, by norm_num, rfl⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, ht_gt⟩ := exists_lt_of_lt_csSup hne_L (show r1 - ε < r1 by linarith)
    obtain ⟨t', ht', hnc'⟩ := hdense_smooth t 1 ht.1.le ht.2 le_rfl
    have ht'_mem : t' ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans ht.1 ht'.1, ht'.2⟩
    have h1 : leftDeriv Φ t ≤ leftDeriv Φ t' :=
      le_trans (hLR_le t ht).2.1 (hRL_mono t ht t' ht'_mem ht'.1)
    have h2 : leftDeriv Φ t' ≤ r1 := le_csSup hbdd_r1 ⟨t', ht'_mem, rfl⟩
    exact ⟨leftDeriv Φ t', by rw [abs_lt]; constructor <;> linarith, hsmooth_eq t' ht'_mem hnc'⟩
  -- Main localization claim:
  have hloc : ∀ r : ℝ, r ∉ ⋃ t₀ ∈ cornerSet Φ, Set.Ioo (leftDeriv Φ t₀) (rightDeriv Φ t₀) →
      lowerExp s r = upperExp s r ∧ upperExp s r = hoeffdingAntiDiv d r := by
    intro r hr
    by_cases hle0 : r ≤ r0
    · -- Exterior left ray: H(r0) = 0, so 0 ≤ s̲(r) ≤ s̄(r) ≤ s̄(r0) = H(r0) = 0 ≤ H(r)!
      have hH_r0 : hoeffdingAntiDiv d r0 = 0 := by
        apply le_antisymm
        · refine csSup_le ⟨(1 / 2) * r0 - Φ (1 / 2), 1 / 2, by norm_num, rfl⟩ ?_
          rintro _ ⟨t, ht, rfl⟩; dsimp only
          -- Show t * r0 ≤ Φ(t): for every u ∈ (0, t), (Φ t - Φ u)/(t - u) ≥ rightDeriv Φ u ≥ r0,
          -- and Φ(u) ≥ 0, so Φ(t) ≥ r0 * (t - u) → r0 * t as u ↓ 0!
          have hΦ_ge : t * r0 ≤ Φ t := by
            refine le_of_forall_pos_le_add fun ε hε => ?_
            set u : ℝ := min (t / 2) (ε / (|r0| + 1))
            have hu0 : 0 < u := lt_min (half_pos ht.1) (div_pos hε (by positivity))
            have hut : u < t := lt_of_le_of_lt (min_le_left _ _) (half_lt_self ht.1)
            have hu_mem : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu0, lt_trans hut ht.2⟩
            have hr0_le : r0 ≤ (Φ t - Φ u) / (t - u) :=
              le_trans (csInf_le hbdd_r0 ⟨u, hu_mem, rfl⟩)
                (csInf_le ⟨0, by rintro _ ⟨v, hv, rfl⟩; exact (hsec_bounds u hu_mem v ⟨lt_trans hu_mem.1 hv.1, hv.2⟩ hv.1).1⟩
                  ⟨t, ⟨hut, ht.2⟩, rfl⟩)
            have hΦu_nn : 0 ≤ Φ u := by
              have hge0 : ∀ k, 0 ≤ fenchelConj (s k) u := fun k => by
                obtain ⟨r', _, hr'eq, hr'max⟩ := (H k).lemma1_basic_sn.2.2.2.2.2.1 u hu_mem
                have h0 := hr'max 0; rw [(H k).lemma1_basic_sn.1 0 le_rfl, mul_zero, sub_zero] at h0
                dsimp only [s]; linarith
              exact ge_of_tendsto (hpt u hu_mem) (Filter.Eventually.of_forall hge0)
            have hmul := (le_div_iff₀ (sub_pos.mpr hut)).mp hr0_le
            have hu_le : u * |r0| ≤ ε := by
              have h1 := min_le_right (t / 2) (ε / (|r0| + 1))
              have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < |r0| + 1)).mp h1
              nlinarith [abs_nonneg r0]
            have : u * r0 ≤ u * |r0| := mul_le_mul_of_nonneg_left (le_abs_self r0) hu0.le
            linarith
          linarith
        · have h0 := (theorem1_part3_two_stage_gaps H hd r0).1
          have h1 := (theorem1_part3_two_stage_gaps H hd r0).2.1
          have hlow0 : 0 ≤ lowerExp s r0 :=
            Filter.le_liminf_of_le (Filter.isBoundedUnder_of ⟨max r0 0, fun n => ((H n).lemma1_basic_sn.2.1 r0).2⟩).isCoboundedUnder_ge
              (Filter.Eventually.of_forall fun n => ((H n).lemma1_basic_sn.2.1 r0).1)
          -- Actually H(r0) ≥ lim_{t ↓ 0} (t r0 - Φ(t)) = 0!
          refine le_of_forall_pos_le_add fun ε hε => ?_
          set t : ℝ := min (1 / 2) (ε / (|r0| + c₀ + 1))
          have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
          have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
          have hΦt_le : Φ t ≤ t * c₀ := by
            have hle_n : ∀ k, fenchelConj (s k) t ≤ t * c₀ := fun k => by
              obtain ⟨r', hr'm, hr'eq, _⟩ := (H k).lemma1_basic_sn.2.2.2.2.2.1 t ⟨ht0, ht1⟩
              dsimp only [s]; rw [hr'eq]; nlinarith [hr'm.2, ((H k).lemma1_basic_sn.2.1 r').1]
            exact le_of_tendsto (hpt t ⟨ht0, ht1⟩) (Filter.Eventually.of_forall hle_n)
          have hbdd_H : BddAbove ((fun u => u * r0 - Φ u) '' Set.Ioo (0 : ℝ) 1) := by
            refine ⟨max r0 0, ?_⟩; rintro _ ⟨u, hu, rfl⟩
            have hΦu_nn : 0 ≤ Φ u := by
              have hge0 : ∀ k, 0 ≤ fenchelConj (s k) u := fun k => by
                obtain ⟨r', _, hr'eq, hr'max⟩ := (H k).lemma1_basic_sn.2.2.2.2.2.1 u hu
                have h0 := hr'max 0; rw [(H k).lemma1_basic_sn.1 0 le_rfl, mul_zero, sub_zero] at h0
                dsimp only [s]; linarith
              exact ge_of_tendsto (hpt u hu) (Filter.Eventually.of_forall hge0)
            nlinarith [hu.1, hu.2, le_max_left r0 0, le_max_right r0 0]
          have hle : t * r0 - Φ t ≤ hoeffdingAntiDiv d r0 := le_csSup hbdd_H ⟨t, ⟨ht0, ht1⟩, rfl⟩
          have ht_le : t * (|r0| + c₀ + 1) ≤ ε :=
            (le_div_iff₀ (by positivity : (0 : ℝ) < |r0| + c₀ + 1)).mp (min_le_right _ _)
          have : -t * |r0| ≤ t * r0 := by nlinarith [neg_abs_le r0, ht0]
          nlinarith
      have hup_le : upperExp s r ≤ upperExp s r0 := by
        have hle_n : ∀ n, s n r ≤ s n r0 := fun n => (H n).lemma1_basic_sn.2.2.1 hle0
        exact Filter.limsup_le_limsup (Filter.Eventually.of_forall hle_n)
          (Filter.isBoundedUnder_of ⟨0, fun n => ((H n).lemma1_basic_sn.2.1 r).1⟩).isCoboundedUnder_le
          (Filter.isBoundedUnder_of ⟨max r0 0, fun n => ((H n).lemma1_basic_sn.2.1 r0).2⟩)
      have hlow_nn : 0 ≤ lowerExp s r :=
        Filter.le_liminf_of_le (Filter.isBoundedUnder_of ⟨max r 0, fun n => ((H n).lemma1_basic_sn.2.1 r).2⟩).isCoboundedUnder_ge
          (Filter.Eventually.of_forall fun n => ((H n).lemma1_basic_sn.2.1 r).1)
      have hH_nn : 0 ≤ hoeffdingAntiDiv d r := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        set t : ℝ := min (1 / 2) (ε / (|r| + c₀ + 1))
        have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
        have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hΦt_le : Φ t ≤ t * c₀ := by
          have hle_n : ∀ k, fenchelConj (s k) t ≤ t * c₀ := fun k => by
            obtain ⟨r', hr'm, hr'eq, _⟩ := (H k).lemma1_basic_sn.2.2.2.2.2.1 t ⟨ht0, ht1⟩
            dsimp only [s]; rw [hr'eq]; nlinarith [hr'm.2, ((H k).lemma1_basic_sn.2.1 r').1]
          exact le_of_tendsto (hpt t ⟨ht0, ht1⟩) (Filter.Eventually.of_forall hle_n)
        have hbdd_H : BddAbove ((fun u => u * r - Φ u) '' Set.Ioo (0 : ℝ) 1) := by
          refine ⟨max r 0, ?_⟩; rintro _ ⟨u, hu, rfl⟩
          have hΦu_nn : 0 ≤ Φ u := by
            have hge0 : ∀ k, 0 ≤ fenchelConj (s k) u := fun k => by
              obtain ⟨r', _, hr'eq, hr'max⟩ := (H k).lemma1_basic_sn.2.2.2.2.2.1 u hu
              have h0 := hr'max 0; rw [(H k).lemma1_basic_sn.1 0 le_rfl, mul_zero, sub_zero] at h0
              dsimp only [s]; linarith
            exact ge_of_tendsto (hpt u hu) (Filter.Eventually.of_forall hge0)
          nlinarith [hu.1, hu.2, le_max_left r 0, le_max_right r 0]
        have hle : t * r - Φ t ≤ hoeffdingAntiDiv d r := le_csSup hbdd_H ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have ht_le : t * (|r| + c₀ + 1) ≤ ε :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < |r| + c₀ + 1)).mp (min_le_right _ _)
        have : -t * |r| ≤ t * r := by nlinarith [neg_abs_le r, ht0]
        nlinarith
      obtain ⟨hH_le_bi, hbi_le_low, hlow_le_up⟩ := theorem1_part3_two_stage_gaps H hd r
      exact ⟨by linarith [hr0_eq.2], by linarith [hr0_eq.2]⟩
    · push Not at hle0
      by_cases hge1 : r1 ≤ r
      · -- Exterior right ray: H(r1) = r1 - Φ(1⁻), so s̄(r) ≤ s̄(r1) + (r - r1) = r - Φ(1⁻) ≤ H(r)!
        set Φ1 : ℝ := sSup (Φ '' Set.Ioo (0 : ℝ) 1)
        have hbdd_Φ : BddAbove (Φ '' Set.Ioo (0 : ℝ) 1) := by
          refine ⟨c₀, ?_⟩; rintro _ ⟨t, ht, rfl⟩
          have hle_n : ∀ k, fenchelConj (s k) t ≤ c₀ := fun k => by
            obtain ⟨r', hr'm, hr'eq, _⟩ := (H k).lemma1_basic_sn.2.2.2.2.2.1 t ht
            dsimp only [s]; rw [hr'eq]; nlinarith [ht.1, ht.2, hr'm.1, hr'm.2, ((H k).lemma1_basic_sn.2.1 r').1]
          exact le_of_tendsto (hpt t ht) (Filter.Eventually.of_forall hle_n)
        have hH_r1 : hoeffdingAntiDiv d r1 ≤ r1 - Φ1 := by
          refine csSup_le ⟨(1 / 2) * r1 - Φ (1 / 2), 1 / 2, by norm_num, rfl⟩ ?_
          rintro _ ⟨t, ht, rfl⟩; dsimp only
          -- Show Φ1 - Φ(t) ≤ (1 - t) * r1!
          have hΦ1_le : Φ1 ≤ Φ t + (1 - t) * r1 := by
            refine csSup_le ⟨Φ (1 / 2), 1 / 2, by norm_num, rfl⟩ ?_
            rintro _ ⟨v, hv, rfl⟩
            by_cases hvt : v ≤ t
            · have h1 := (hΦ_inc v hv t ht hvt).1
              have hr1_nn : 0 ≤ r1 := le_trans (hLR_le (1 / 2) (by norm_num)).1
                (le_csSup hbdd_r1 ⟨1 / 2, by norm_num, rfl⟩)
              nlinarith [ht.2]
            · push Not at hvt
              have hbdd_v : BddAbove ((fun u => (Φ v - Φ u) / (v - u)) '' Set.Ioo (0 : ℝ) v) :=
                ⟨c₀, by rintro _ ⟨u, hu, rfl⟩; exact (hsec_bounds u ⟨hu.1, lt_trans hu.2 hv.2⟩ v hv hu.2).2⟩
              have hsec_le : (Φ v - Φ t) / (v - t) ≤ r1 :=
                le_trans (le_csSup hbdd_v ⟨t, ⟨ht.1, hvt⟩, rfl⟩) (le_csSup hbdd_r1 ⟨v, hv, rfl⟩)
              have hmul := (div_le_iff₀ (sub_pos.mpr hvt)).mp hsec_le
              have hr1_nn : 0 ≤ r1 := le_trans (hLR_le (1 / 2) (by norm_num)).1
                (le_csSup hbdd_r1 ⟨1 / 2, by norm_num, rfl⟩)
              nlinarith [hv.2]
          linarith
        have hH_r_ge : r - Φ1 ≤ hoeffdingAntiDiv d r := by
          refine le_of_forall_pos_le_add fun ε hε => ?_
          set t : ℝ := max (1 / 2) (1 - ε / (|r| + 1))
          have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
          have ht1 : t < 1 := max_lt (by norm_num) (by linarith [div_pos hε (by positivity : (0 : ℝ) < |r| + 1)])
          have hbdd_H : BddAbove ((fun u => u * r - Φ u) '' Set.Ioo (0 : ℝ) 1) := by
            refine ⟨max r 0, ?_⟩; rintro _ ⟨u, hu, rfl⟩
            have hΦu_nn : 0 ≤ Φ u := by
              have hge0 : ∀ k, 0 ≤ fenchelConj (s k) u := fun k => by
                obtain ⟨r', _, hr'eq, hr'max⟩ := (H k).lemma1_basic_sn.2.2.2.2.2.1 u hu
                have h0 := hr'max 0; rw [(H k).lemma1_basic_sn.1 0 le_rfl, mul_zero, sub_zero] at h0
                dsimp only [s]; linarith
              exact ge_of_tendsto (hpt u hu) (Filter.Eventually.of_forall hge0)
            nlinarith [hu.1, hu.2, le_max_left r 0, le_max_right r 0]
          have hle1 : t * r - Φ t ≤ hoeffdingAntiDiv d r := le_csSup hbdd_H ⟨t, ⟨ht0, ht1⟩, rfl⟩
          have hΦt_le : Φ t ≤ Φ1 := le_csSup hbdd_Φ ⟨t, ⟨ht0, ht1⟩, rfl⟩
          have h1mt : (1 - t) * (|r| + 1) ≤ ε := by
            have : 1 - t ≤ ε / (|r| + 1) := by linarith [le_max_right (1 / 2 : ℝ) (1 - ε / (|r| + 1))]
            exact (le_div_iff₀ (by positivity : (0 : ℝ) < |r| + 1)).mp this
          have h1mt_r : (1 - t) * r ≤ (1 - t) * |r| := mul_le_mul_of_nonneg_left (le_abs_self r) (by linarith)
          nlinarith
        have hup_lip : upperExp s r ≤ upperExp s r1 + (r - r1) := by
          have hle_n : ∀ n, s n r ≤ s n r1 + (r - r1) := fun n => by
            have hdist := (H n).lemma1_basic_sn.2.2.2.1.dist_le_mul r r1
            simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hdist
            rw [abs_of_nonneg (sub_nonneg.mpr hge1)] at hdist
            linarith [(abs_le.mp hdist).2]
          have hbdd_b : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n => s n r) :=
            Filter.isBoundedUnder_of ⟨0, fun n => ((H n).lemma1_basic_sn.2.1 r).1⟩
          have hbdd_a1 : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n => s n r1) :=
            Filter.isBoundedUnder_of ⟨max r1 0, fun n => ((H n).lemma1_basic_sn.2.1 r1).2⟩
          have hbdd_b1 : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n => s n r1) :=
            Filter.isBoundedUnder_of ⟨0, fun n => ((H n).lemma1_basic_sn.2.1 r1).1⟩
          have hcont : ContinuousAt (fun y : ℝ => y + (r - r1)) (Filter.limsup (fun n => s n r1) Filter.atTop) :=
            continuousAt_id.add continuousAt_const
          have hmono : Monotone (fun y : ℝ => y + (r - r1)) := fun a b hab => by linarith
          have hadd : Filter.limsup (fun n => s n r1 + (r - r1)) Filter.atTop = upperExp s r1 + (r - r1) :=
            (hmono.map_limsup_of_continuousAt (F := Filter.atTop) (a := fun n => s n r1) hcont
              hbdd_a1 hbdd_b1.isCoboundedUnder_le).symm
          rw [← hadd]
          exact Filter.limsup_le_limsup (Filter.Eventually.of_forall hle_n)
            hbdd_b.isCoboundedUnder_le
            (Filter.isBoundedUnder_of ⟨max r1 0 + (r - r1), fun n => by linarith [((H n).lemma1_basic_sn.2.1 r1).2]⟩)
        obtain ⟨hH_le_bi, hbi_le_low, hlow_le_up⟩ := theorem1_part3_two_stage_gaps H hd r
        exact ⟨by linarith [hr1_eq.2], by linarith [hr1_eq.2]⟩
      · -- Interior r ∈ (r0, r1) outside all open corner intervals!
        push Not at hge1
        set S_r : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 | rightDeriv Φ t ≤ r}
        have hSr_ne : S_r.Nonempty := by
          have hne_R : (rightDeriv Φ '' Set.Ioo (0 : ℝ) 1).Nonempty := ⟨_, 1 / 2, by norm_num, rfl⟩
          obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne_R hle0
          exact ⟨t, ht, hlt.le⟩
        have hSr_ub : ∃ t₂ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ S_r, t ≤ t₂ := by
          have hne_L : (leftDeriv Φ '' Set.Ioo (0 : ℝ) 1).Nonempty := ⟨_, 1 / 2, by norm_num, rfl⟩
          obtain ⟨_, ⟨t₂, ht₂, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne_L hge1
          refine ⟨t₂, ht₂, fun t ht => ?_⟩
          by_contra hlt; push Not at hlt
          have := hRL_mono t₂ ht₂ t ht.1 hlt
          linarith [(hLR_le t ht.1).2.1, (hLR_le t₂ ht₂).2.1, ht.2]
        obtain ⟨t₂, ht₂, ht₂_ub⟩ := hSr_ub
        set t₀ : ℝ := sSup S_r
        have ht₀_mem : t₀ ∈ Set.Ioo (0 : ℝ) 1 := by
          have ⟨t₁, ht₁, h1⟩ := hSr_ne
          exact ⟨lt_of_lt_of_le ht₁.1 (le_csSup ⟨t₂, ht₂_ub⟩ ⟨ht₁, h1⟩),
            lt_of_le_of_lt (csSup_le hSr_ne ht₂_ub) ht₂.2⟩
        -- Show leftDeriv Φ t₀ ≤ r ≤ rightDeriv Φ t₀!
        have hL_le_r : leftDeriv Φ t₀ ≤ r := by
          refine csSup_le ⟨_, t₀ / 2, ⟨half_pos ht₀_mem.1, half_lt_self ht₀_mem.1⟩, rfl⟩ ?_
          rintro _ ⟨u, hu, rfl⟩
          obtain ⟨t, htS, hut⟩ := exists_lt_of_lt_csSup hSr_ne hu.2
          have hu_mem : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, lt_trans hu.2 ht₀_mem.2⟩
          -- For any v ∈ (t, t₀) or t = t₀: secant (Φ t₀ - Φ u)/(t₀ - u) ≤ rightDeriv Φ t₀? No, we want ≤ r!
          -- Better: show ∀ u ∈ (0, t₀), (Φ t₀ - Φ u) / (t₀ - u) ≤ r by continuity of Φ at t₀:
          -- for any t ∈ (u, t₀), exists w ∈ S_r with t < w ≤ t₀, so (Φ t - Φ u)/(t - u) ≤ rightDeriv Φ t ≤ leftDeriv Φ w ≤ rightDeriv Φ w ≤ r!
          have hsec_le : ∀ v ∈ Set.Ioo u t₀, (Φ v - Φ u) / (v - u) ≤ r := by
            intro v hv
            obtain ⟨w, hwS, hvw⟩ := exists_lt_of_lt_csSup hSr_ne hv.2
            have hv_mem : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hu.1 hv.1, lt_trans hv.2 ht₀_mem.2⟩
            calc (Φ v - Φ u) / (v - u) ≤ leftDeriv Φ v :=
                  le_csSup ⟨c₀, by rintro _ ⟨z, hz, rfl⟩; exact (hsec_bounds z ⟨hz.1, lt_trans hz.2 hv_mem.2⟩ v hv_mem hz.2).2⟩
                    ⟨u, ⟨hu.1, hv.1⟩, rfl⟩
              _ ≤ rightDeriv Φ v := (hLR_le v hv_mem).2.1
              _ ≤ leftDeriv Φ w := hRL_mono v hv_mem w hwS.1 hvw
              _ ≤ rightDeriv Φ w := (hLR_le w hwS.1).2.1
              _ ≤ r := hwS.2
          -- Let v ↑ t₀ using c₀-Lipschitz continuity of Φ!
          have hΦ_cont : ContinuousAt Φ t₀ := by
            rw [Metric.continuousAt_iff]
            intro ε hε
            refine ⟨min (min t₀ (1 - t₀)) (ε / (c₀ + 1)), lt_min (lt_min ht₀_mem.1 (by linarith [ht₀_mem.2])) (div_pos hε (by positivity)), fun x hx => ?_⟩
            rw [Real.dist_eq] at hx ⊢
            have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := by
              have h1 := min_le_left (min t₀ (1 - t₀)) (ε / (c₀ + 1))
              have h2 := min_le_left t₀ (1 - t₀)
              have h3 := min_le_right t₀ (1 - t₀)
              constructor <;> linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
            have hlip : |Φ x - Φ t₀| ≤ c₀ * |x - t₀| := by
              rcases le_total x t₀ with hle | hle
              · have := hΦ_inc x hx_mem t₀ ht₀_mem hle
                rw [abs_of_nonpos (by linarith [this.1]), abs_of_nonpos (by linarith), neg_sub, neg_sub]; exact this.2
              · have := hΦ_inc t₀ ht₀_mem x hx_mem hle
                rw [abs_of_nonneg (by linarith [this.1]), abs_of_nonneg (by linarith)]; exact this.2
            have hbound : |x - t₀| < ε / (c₀ + 1) := lt_of_lt_of_le hx (min_le_right _ _)
            have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < c₀ + 1)).mp hbound
            nlinarith [abs_nonneg (x - t₀)]
          have htend : Filter.Tendsto (fun v => (Φ v - Φ u) / (v - u)) (nhdsWithin t₀ (Set.Iio t₀))
              (nhds ((Φ t₀ - Φ u) / (t₀ - u))) :=
            ((hΦ_cont.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
              (sub_pos.mpr hu.2).ne').mono_left nhdsWithin_le_nhds
          exact le_of_tendsto htend (by
            filter_upwards [Ioo_mem_nhdsLT hu.2] with v hv
            exact hsec_le v hv)
        have hr_le_R : r ≤ rightDeriv Φ t₀ := by
          refine le_csInf ⟨_, (t₀ + 1) / 2, ⟨by linarith [ht₀_mem.2], by linarith [ht₀_mem.2]⟩, rfl⟩ ?_
          rintro _ ⟨v, hv, rfl⟩
          -- Take w = (t₀ + v) / 2 ∈ (t₀, v): w ∉ S_r, so r < rightDeriv Φ w ≤ (Φ v - Φ w)/(v - w),
          -- wait: we want r ≤ (Φ v - Φ t₀)/(v - t₀)! Just take w ↓ t₀ in (t₀, v):
          -- (Φ v - Φ w)/(v - w) ≥ rightDeriv Φ w > r, and as w ↓ t₀ this converges to (Φ v - Φ t₀)/(v - t₀)!
          have hsec_ge : ∀ w ∈ Set.Ioo t₀ v, r ≤ (Φ v - Φ w) / (v - w) := by
            intro w hw
            have hw_mem : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans ht₀_mem.1 hw.1, lt_trans hw.2 hv.2⟩
            have hnotS : w ∉ S_r := fun hmem => not_le.mpr hw.1 (le_csSup ⟨t₂, ht₂_ub⟩ hmem)
            have hr_lt : r < rightDeriv Φ w := not_le.mp fun hle => hnotS ⟨hw_mem, hle⟩
            have hle_sec : rightDeriv Φ w ≤ (Φ v - Φ w) / (v - w) :=
              csInf_le ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact (hsec_bounds w hw_mem z ⟨lt_trans hw_mem.1 hz.1, hz.2⟩ hz.1).1⟩
                ⟨v, ⟨hw.2, hv.2⟩, rfl⟩
            linarith
          have hΦ_cont : ContinuousAt Φ t₀ := by
            rw [Metric.continuousAt_iff]
            intro ε hε
            refine ⟨min (min t₀ (1 - t₀)) (ε / (c₀ + 1)), lt_min (lt_min ht₀_mem.1 (by linarith [ht₀_mem.2])) (div_pos hε (by positivity)), fun x hx => ?_⟩
            rw [Real.dist_eq] at hx ⊢
            have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := by
              have h1 := min_le_left (min t₀ (1 - t₀)) (ε / (c₀ + 1))
              have h2 := min_le_left t₀ (1 - t₀)
              have h3 := min_le_right t₀ (1 - t₀)
              constructor <;> linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
            have hlip : |Φ x - Φ t₀| ≤ c₀ * |x - t₀| := by
              rcases le_total x t₀ with hle | hle
              · have := hΦ_inc x hx_mem t₀ ht₀_mem hle
                rw [abs_of_nonpos (by linarith [this.1]), abs_of_nonpos (by linarith), neg_sub, neg_sub]; exact this.2
              · have := hΦ_inc t₀ ht₀_mem x hx_mem hle
                rw [abs_of_nonneg (by linarith [this.1]), abs_of_nonneg (by linarith)]; exact this.2
            have hbound : |x - t₀| < ε / (c₀ + 1) := lt_of_lt_of_le hx (min_le_right _ _)
            have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < c₀ + 1)).mp hbound
            nlinarith [abs_nonneg (x - t₀)]
          have htend : Filter.Tendsto (fun w => (Φ v - Φ w) / (v - w)) (nhdsWithin t₀ (Set.Ioi t₀))
              (nhds ((Φ v - Φ t₀) / (v - t₀))) :=
            ((continuousAt_const.sub hΦ_cont).div (continuousAt_const.sub continuousAt_id)
              (sub_pos.mpr hv.1).ne').mono_left nhdsWithin_le_nhds
          exact ge_of_tendsto htend (by
            filter_upwards [Ioo_mem_nhdsGT hv.1] with w hw
            exact hsec_ge w hw)
        -- Since r ∉ (leftDeriv Φ t₀, rightDeriv Φ t₀) (or t₀ ∉ cornerSet Φ), r = leftDeriv Φ t₀ or r = rightDeriv Φ t₀!
        have hr_end : r = leftDeriv Φ t₀ ∨ r = rightDeriv Φ t₀ := by
          rcases eq_or_lt_of_le hL_le_r with heq1 | hlt1
          · exact Or.inl heq1.symm
          · rcases eq_or_lt_of_le hr_le_R with heq2 | hlt2
            · exact Or.inr heq2
            · exfalso
              have hcorn : t₀ ∈ cornerSet Φ := ⟨ht₀_mem, lt_trans hlt1 hlt2⟩
              exact hr (Set.mem_biUnion hcorn ⟨hlt1, hlt2⟩)
        have hΦ_cont_t0 : ContinuousAt Φ t₀ := by
          rw [Metric.continuousAt_iff]
          intro ε' hε'
          refine ⟨min (min t₀ (1 - t₀)) (ε' / (c₀ + 1)),
            lt_min (lt_min ht₀_mem.1 (by linarith [ht₀_mem.2])) (div_pos hε' (by positivity)), fun x hx => ?_⟩
          rw [Real.dist_eq] at hx ⊢
          have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := by
            have h1 := min_le_left (min t₀ (1 - t₀)) (ε' / (c₀ + 1))
            have h2 := min_le_left t₀ (1 - t₀)
            have h3 := min_le_right t₀ (1 - t₀)
            constructor <;> linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
          have hlip : |Φ x - Φ t₀| ≤ c₀ * |x - t₀| := by
            rcases le_total x t₀ with hle | hle
            · have := hΦ_inc x hx_mem t₀ ht₀_mem hle
              rw [abs_of_nonpos (by linarith [this.1]), abs_of_nonpos (by linarith), neg_sub, neg_sub]; exact this.2
            · have := hΦ_inc t₀ ht₀_mem x hx_mem hle
              rw [abs_of_nonneg (by linarith [this.1]), abs_of_nonneg (by linarith)]; exact this.2
          have hbound : |x - t₀| < ε' / (c₀ + 1) := lt_of_lt_of_le hx (min_le_right _ _)
          have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < c₀ + 1)).mp hbound
          nlinarith [abs_nonneg (x - t₀)]
        refine heq_of_approx r fun ε hε => ?_
        rcases hr_end with hr_eq | hr_eq
        · -- Approach t₀ from the left along smooth points:
          rw [hr_eq]
          have hne_Lt0 : ((fun u => (Φ t₀ - Φ u) / (t₀ - u)) '' Set.Ioo (0 : ℝ) t₀).Nonempty :=
            ⟨_, t₀ / 2, ⟨half_pos ht₀_mem.1, half_lt_self ht₀_mem.1⟩, rfl⟩
          obtain ⟨_, ⟨u, hu, rfl⟩, hu_gt⟩ := exists_lt_of_lt_csSup hne_Lt0
            (show leftDeriv Φ t₀ - ε < leftDeriv Φ t₀ by linarith)
          have hcont_sec : ContinuousAt (fun x => (Φ x - Φ u) / (x - u)) t₀ :=
            (hΦ_cont_t0.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const) (sub_pos.mpr hu.2).ne'
          rw [Metric.continuousAt_iff] at hcont_sec
          set gap := (Φ t₀ - Φ u) / (t₀ - u) - (leftDeriv Φ t₀ - ε)
          have hgap : 0 < gap := by linarith
          obtain ⟨δ, hδ, hball⟩ := hcont_sec gap hgap
          set a := max u (t₀ - δ / 2)
          have ha_lt : a < t₀ := max_lt hu.2 (by linarith)
          have ha_nn : 0 ≤ a := le_trans hu.1.le (le_max_left _ _)
          obtain ⟨t', ht', hnc'⟩ := hdense_smooth a t₀ ha_nn ha_lt ht₀_mem.2.le
          have ht'_mem : t' ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha_nn ht'.1, lt_trans ht'.2 ht₀_mem.2⟩
          have hut' : u < t' := lt_of_le_of_lt (le_max_left _ _) ht'.1
          have hdist : dist t' t₀ < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'.2), neg_sub]
            have : t₀ - δ / 2 < t' := lt_of_le_of_lt (le_max_right _ _) ht'.1
            linarith
          have hsec_gt : leftDeriv Φ t₀ - ε < (Φ t' - Φ u) / (t' - u) := by
            have hb := hball hdist; rw [Real.dist_eq] at hb
            linarith [(abs_lt.mp hb).1]
          have h1 : (Φ t' - Φ u) / (t' - u) ≤ leftDeriv Φ t' :=
            le_csSup ⟨c₀, by rintro _ ⟨z, hz, rfl⟩; exact (hsec_bounds z ⟨hz.1, lt_trans hz.2 ht'_mem.2⟩ t' ht'_mem hz.2).2⟩
              ⟨u, ⟨hu.1, hut'⟩, rfl⟩
          have h2 : leftDeriv Φ t' ≤ leftDeriv Φ t₀ :=
            le_trans (hLR_le t' ht'_mem).2.1 (hRL_mono t' ht'_mem t₀ ht₀_mem ht'.2)
          exact ⟨leftDeriv Φ t', by rw [abs_lt]; constructor <;> linarith, hsmooth_eq t' ht'_mem hnc'⟩
        · -- Approach t₀ from the right along smooth points:
          rw [hr_eq]
          have hne_Rt0 : ((fun v => (Φ v - Φ t₀) / (v - t₀)) '' Set.Ioo t₀ 1).Nonempty :=
            ⟨_, (t₀ + 1) / 2, ⟨by linarith [ht₀_mem.2], by linarith [ht₀_mem.2]⟩, rfl⟩
          obtain ⟨_, ⟨v, hv, rfl⟩, hv_lt⟩ := exists_lt_of_csInf_lt hne_Rt0
            (show rightDeriv Φ t₀ < rightDeriv Φ t₀ + ε by linarith)
          have hcont_sec : ContinuousAt (fun x => (Φ v - Φ x) / (v - x)) t₀ :=
            (continuousAt_const.sub hΦ_cont_t0).div (continuousAt_const.sub continuousAt_id) (sub_pos.mpr hv.1).ne'
          rw [Metric.continuousAt_iff] at hcont_sec
          set gap := (rightDeriv Φ t₀ + ε) - (Φ v - Φ t₀) / (v - t₀)
          have hgap : 0 < gap := by linarith
          obtain ⟨δ, hδ, hball⟩ := hcont_sec gap hgap
          set b := min v (t₀ + δ / 2)
          have ht0_lt_b : t₀ < b := lt_min hv.1 (by linarith)
          have hb_le1 : b ≤ 1 := le_trans (min_le_left _ _) hv.2.le
          obtain ⟨t', ht', hnc'⟩ := hdense_smooth t₀ b ht₀_mem.1.le ht0_lt_b hb_le1
          have ht'_mem : t' ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans ht₀_mem.1 ht'.1, lt_of_lt_of_le ht'.2 hb_le1⟩
          have ht'v : t' < v := lt_of_lt_of_le ht'.2 (min_le_left _ _)
          have hdist : dist t' t₀ < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht'.1)]
            have : t' < t₀ + δ / 2 := lt_of_lt_of_le ht'.2 (min_le_right _ _)
            linarith
          have hsec_lt : (Φ v - Φ t') / (v - t') < rightDeriv Φ t₀ + ε := by
            have hb := hball hdist; rw [Real.dist_eq] at hb
            linarith [(abs_lt.mp hb).2]
          have h1 : rightDeriv Φ t₀ ≤ leftDeriv Φ t' := hRL_mono t₀ ht₀_mem t' ht'_mem ht'.1
          have h2 : leftDeriv Φ t' ≤ (Φ v - Φ t') / (v - t') :=
            le_trans (hLR_le t' ht'_mem).2.1
              (csInf_le ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact (hsec_bounds t' ht'_mem z ⟨lt_trans ht'_mem.1 hz.1, hz.2⟩ hz.1).1⟩
                ⟨v, ⟨ht'v, hv.2⟩, rfl⟩)
          exact ⟨leftDeriv Φ t', by rw [abs_lt]; constructor <;> linarith, hsmooth_eq t' ht'_mem hnc'⟩
  refine ⟨hcount, hloc, fun hdiff r => hloc r ?_⟩
  intro hmem
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨t₀, ht₀, _⟩ := hmem
  have hdt := (hdiff t₀ ht₀.1).hasDerivAt
  -- If HasDerivAt Φ m t₀, then deriv Φ t₀ ≤ leftDeriv Φ t₀ and rightDeriv Φ t₀ ≤ deriv Φ t₀, contradicting ht₀.2!
  have hL : deriv Φ t₀ ≤ leftDeriv Φ t₀ := by
    have hbddL : BddAbove ((fun u => (Φ t₀ - Φ u) / (t₀ - u)) '' Set.Ioo (0 : ℝ) t₀) :=
      ⟨c₀, by rintro _ ⟨u, hu, rfl⟩; exact (hsec_bounds u ⟨hu.1, lt_trans hu.2 ht₀.1.2⟩ t₀ ht₀.1 hu.2).2⟩
    have hslope : Filter.Tendsto (fun x => (Φ x - Φ t₀) / (x - t₀)) (nhdsWithin t₀ (Set.Iio t₀)) (nhds (deriv Φ t₀)) := by
      rw [hasDerivAt_iff_tendsto_slope] at hdt
      exact (hdt.mono_left (nhdsWithin_mono t₀ (show Set.Iio t₀ ⊆ {t₀}ᶜ from fun x (hx : x < t₀) => ne_of_lt hx))).congr
        fun x => slope_def_field Φ t₀ x
    exact le_of_tendsto hslope (by
      filter_upwards [Ioo_mem_nhdsLT ht₀.1.1] with x hx
      have h1 : (Φ t₀ - Φ x) / (t₀ - x) ≤ leftDeriv Φ t₀ := le_csSup hbddL ⟨x, hx, rfl⟩
      rwa [← neg_sub (Φ t₀), ← neg_sub t₀, neg_div_neg_eq])
  have hR : rightDeriv Φ t₀ ≤ deriv Φ t₀ := by
    have hbddR : BddBelow ((fun v => (Φ v - Φ t₀) / (v - t₀)) '' Set.Ioo t₀ 1) :=
      ⟨0, by rintro _ ⟨v, hv, rfl⟩; exact (hsec_bounds t₀ ht₀.1 v ⟨lt_trans ht₀.1.1 hv.1, hv.2⟩ hv.1).1⟩
    have hslope : Filter.Tendsto (fun x => (Φ x - Φ t₀) / (x - t₀)) (nhdsWithin t₀ (Set.Ioi t₀)) (nhds (deriv Φ t₀)) := by
      rw [hasDerivAt_iff_tendsto_slope] at hdt
      exact (hdt.mono_left (nhdsWithin_mono t₀ (show Set.Ioi t₀ ⊆ {t₀}ᶜ from fun x (hx : t₀ < x) => ne_of_gt hx))).congr
        fun x => slope_def_field Φ t₀ x
    exact ge_of_tendsto hslope (by
      filter_upwards [Ioo_mem_nhdsGT ht₀.1.2] with x hx
      exact csInf_le hbddR ⟨x, hx, rfl⟩)
  linarith [ht₀.2]

end InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent
end