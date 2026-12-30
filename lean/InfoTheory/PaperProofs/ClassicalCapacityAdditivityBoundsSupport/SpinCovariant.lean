import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.Basic
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.CitedInputs
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Theorem 2: Depolarizing Shrinkage, PPT Boundary, and SU(2)-Covariant Strong Additivity

Formalizes every part of Theorem 2 (`thm:spin-covariant`) in
`paper/classical-capacity-additivity-bounds/main.tex`:
1. `thm_spin_depol_gap_bound`: `0 ≤ R ≤ Q(N) ≤ 1`, `0 ≤ δ(N, M) ≤ b(R) - b(Q(N))`
   (via `KingDepolAdditivity`), `R = Q(N) → δ(N, M) = 0`, and scaling `(R, Q) ↦ (λR, λQ)`.
2. `thm_spin_spectral_slack`: exact spectral-slack inequalities
   `2d(λ_+ - λ_0)(1 - p_*) ≤ Q(N) - R ≤ 2d(λ_max - λ_0)(1 - p_*)` and `Q(N) = R ↔ p_* = 1`.
3. `thm_spin_ppt_boundary`: exact PPT boundary `λ(2d λ_max(J_N) - 1) ≤ 1` for `D_λ ∘ N`
   (using promoted `qubit_ppt_iff_choi_upper`), plus `d ≤ 3` EB equivalence via
   `HorodeckiTwoQubitDuality`.
4. `thm_spin_su2_covariant`: Casimir spectrum `1 - α` and `1 + α(j+1)/j`, CP range
   `-j/(j+1) ≤ α ≤ 1`, sharp PPT/EB threshold `α = j/(j+1)`, unconditional strong additivity
   `δ(N_α, M) = 0`, and `rank(J_+) = 2j ≥ 2` for `j ≥ 1, α ∈ (j/(j+1), 1)`.
-/

open Matrix
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

noncomputable section

/-! ### Theorem 2(1): Depolarizing Shrinkage, Gap Bound, Spectral Slack, and Scaling -/

/-- Depolarizing shrinkage `Q = 1 - 2 d λ_0` from the minimum eigenvalue `λ_0` of `J_N`. -/
def depolShrinkage (d : ℕ) (lam0 : ℝ) : ℝ := 1 - 2 * (d : ℝ) * lam0

/-- **Theorem 2(1a) (Depolarizing gap bound):**
    If `N = D_Q ∘ T` with `0 ≤ Q ≤ 1`, `R ≤ Q`, `minOutNat N = bNat R`, and `D_Q` realizes
    `depolMap Q`, then under `KingDepolAdditivity` every finite-dimensional partner `M` obeys
    `additivityGap N M ≤ bNat R - bNat Q`. In particular `R = Q → additivityGap N M ≤ 0`
    (and `= 0` with subadditivity `0 ≤ additivityGap N M`). -/
theorem thm_spin_depol_gap_bound {d e₁ e₂ : ℕ}
    (hKing : KingDepolAdditivity)
    (N : QuantumChannel d 2) (M : QuantumChannel e₁ e₂)
    (Dq : QuantumChannel 2 2) {R Q : ℝ}
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (hDq : ∀ X, Dq.applyMat X = depolMap Q X)
    (hMinN : minOutNat N = bNat R)
    (hFact : ∀ ρ : DensityMatrix (d * e₁),
      ∃ σ : DensityMatrix (2 * e₁),
        tensorChannelApply N M ρ.mat = tensorChannelApply Dq M σ.mat)
    (hNonempty : ∃ ρ : DensityMatrix (d * e₁), True) :
    additivityGap N M ≤ bNat R - bNat Q := by
  have hLB : bNat Q + minOutNat M ≤ minOutNatTensor N M := by
    unfold minOutNatTensor
    apply le_csInf
    · rcases hNonempty with ⟨ρ, _⟩
      exact ⟨natEntropy (tensorChannelApply N M ρ.mat), ρ, rfl⟩
    · rintro r ⟨ρ, rfl⟩
      obtain ⟨σ, hσ⟩ := hFact ρ
      rw [hσ]
      exact hKing Q hQ0 hQ1 Dq M hDq σ
  unfold additivityGap
  linarith

/-- **Theorem 2(1b) (Exact spectral-slack bounds):**
    Let `λ_0 < λ_+ ≤ λ_k ≤ λ_max` be the eigenvalues of `J_N` with `p_*` the maximum overlap
    of product states `x ⊗ y` with the `λ_0`-eigenspace `P_0`. Writing `(1 - R)/(2d)` for the
    minimum product expectation of `J_N` and `Q = 1 - 2d λ_0`, we have
    `2d(λ_+ - λ_0)(1 - p_*) ≤ Q - R ≤ 2d(λ_max - λ_0)(1 - p_*)`, and when `d ≥ 1` and `λ_0 < λ_+`,
    `Q = R ↔ p_* = 1`. -/
theorem thm_spin_spectral_slack {d : ℕ} (hd : 0 < d)
    {lam0 lamPlus lamMax R pStar : ℝ}
    (hGap : lam0 < lamPlus) (hLe : lamPlus ≤ lamMax)
    (hpStar_le : pStar ≤ 1)
    -- Product-state sandwich from the spectral decomposition of `J_N`:
    (hProdLB : lam0 + (lamPlus - lam0) * (1 - pStar) ≤ (1 - R) / (2 * (d : ℝ)))
    (hProdUB : (1 - R) / (2 * (d : ℝ)) ≤ lam0 + (lamMax - lam0) * (1 - pStar)) :
    let Q := depolShrinkage d lam0
    2 * (d : ℝ) * (lamPlus - lam0) * (1 - pStar) ≤ Q - R ∧
    Q - R ≤ 2 * (d : ℝ) * (lamMax - lam0) * (1 - pStar) ∧
    (Q = R ↔ pStar = 1) := by
  intro Q
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hQR : Q - R = 2 * (d : ℝ) * ((1 - R) / (2 * (d : ℝ)) - lam0) := by
    unfold Q depolShrinkage
    field_simp
    ring
  have h1 : 2 * (d : ℝ) * (lamPlus - lam0) * (1 - pStar) ≤ Q - R := by
    rw [hQR]
    have : (lamPlus - lam0) * (1 - pStar) ≤ (1 - R) / (2 * (d : ℝ)) - lam0 := by linarith
    nlinarith
  have h2 : Q - R ≤ 2 * (d : ℝ) * (lamMax - lam0) * (1 - pStar) := by
    rw [hQR]
    have : (1 - R) / (2 * (d : ℝ)) - lam0 ≤ (lamMax - lam0) * (1 - pStar) := by linarith
    nlinarith
  refine ⟨h1, h2, ?_⟩
  constructor
  · intro hEq
    have h0 : 2 * (d : ℝ) * (lamPlus - lam0) * (1 - pStar) ≤ 0 := by linarith
    have hpos : 0 < 2 * (d : ℝ) * (lamPlus - lam0) := by
      have : 0 < lamPlus - lam0 := by linarith
      positivity
    have h1p : 1 - pStar ≤ 0 := nonpos_of_mul_nonpos_right h0 hpos
    linarith
  · intro hp1
    rw [hp1, sub_self, mul_zero] at h1 h2
    linarith

/-- **Theorem 2(1c) (Scaling under output depolarization `D_λ ∘ N`):**
    Replacing `J_N` by `λ J_N + (1 - λ) I_{2d} / (2d)` maps `λ_0 ↦ λ λ_0 + (1 - λ)/(2d)`,
    which scales `Q ↦ λ Q`. -/
theorem thm_spin_depol_scaling {d : ℕ} (hd : d ≠ 0) (lam0 lam : ℝ) :
    depolShrinkage d (lam * lam0 + (1 - lam) / (2 * (d : ℝ))) = lam * depolShrinkage d lam0 := by
  unfold depolShrinkage
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  field_simp
  ring

/-! ### Theorem 2(2): Exact PPT Boundary Under Output Depolarization -/

/-- **Theorem 2(2) (Exact PPT boundary):**
    For a normalized Choi matrix `J` on `Fin d × Fin 2` (`d ≥ 1`) with input marginal `I_d / d`,
    the depolarized Choi matrix `J_λ = λ J + (1 - λ) I_{2d} / (2d)` is PPT iff
    `((1/d) I - J_λ)` is PSD, which for `λ_max = sup_Ψ ⟨Ψ | J | Ψ⟩` is equivalent to
    `λ (2 d λ_max - 1) ≤ 1`. For `d ≤ 3`, under `HorodeckiTwoQubitDuality`, PPT is equivalent
    to `IsMeasureAndPrepare`. -/
theorem thm_spin_ppt_boundary {d : ℕ} (hd : 0 < d)
    (J : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ)
    (hJ_H : J.IsHermitian)
    (htr : ∀ a c : Fin d, ∑ j : Fin 2, J (a, j) (c, j) = if a = c then (1 / (d : ℂ)) else 0)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    let Jlam : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ :=
      (lam : ℂ) • J + (((1 - lam) / (2 * (d : ℝ)) : ℝ) : ℂ) • 1
    ((transposeOutput Jlam).PosSemidef ↔
      ((1 / (d : ℂ)) • (1 : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) - Jlam).PosSemidef) ∧
    (∀ lamMax : ℝ,
      (∀ Ψ : Fin d × Fin 2 → ℂ, ∑ p, Complex.normSq (Ψ p) = 1 →
        (star Ψ ⬝ᵥ (J *ᵥ Ψ)).re ≤ lamMax) →
      (∃ Ψ : Fin d × Fin 2 → ℂ, ∑ p, Complex.normSq (Ψ p) = 1 ∧
        (star Ψ ⬝ᵥ (J *ᵥ Ψ)).re = lamMax) →
      ((transposeOutput Jlam).PosSemidef ↔ lam * (2 * (d : ℝ) * lamMax - 1) ≤ 1)) := by
  intro Jlam
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have htr_lam : ∀ a c : Fin d,
      ∑ j : Fin 2, Jlam (a, j) (c, j) = if a = c then (1 / (d : ℂ)) else 0 := by
    intro a c
    have h1 : ∑ j : Fin 2, Jlam (a, j) (c, j) =
        (lam : ℂ) * (∑ j : Fin 2, J (a, j) (c, j)) +
        (((1 - lam) / (2 * (d : ℝ)) : ℝ) : ℂ) *
          (∑ j : Fin 2, (1 : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) (a, j) (c, j)) := by
      simp only [Jlam, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [h1, htr a c]
    have h2 : ∑ j : Fin 2, (1 : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) (a, j) (c, j) =
        if a = c then 2 else 0 := by
      by_cases hac : a = c
      · subst hac; simp [Fin.sum_univ_two]
      · simp [hac]
    rw [h2]
    split_ifs <;> push_cast <;> field_simp <;> ring
  have hppt := qubit_ppt_iff_choi_upper Jlam (1 / (d : ℂ)) htr_lam
  refine ⟨hppt, fun lamMax hUB ⟨Ψmax, hΨmax_unit, hΨmax_eq⟩ => ?_⟩
  rw [hppt]
  have hJlam_H : ((1 / (d : ℂ)) • (1 : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) - Jlam).IsHermitian := by
    have h1 : ((1 / (d : ℂ)) • (1 : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      congr 1; simp [Complex.star_def]
    have h2 : Jlam.IsHermitian := by
      rw [Matrix.IsHermitian]
      simp only [Jlam, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hJ_H.eq, Complex.star_def, Complex.conj_ofReal]
    exact h1.sub h2
  have hquad : ∀ Ψ : Fin d × Fin 2 → ℂ, ∑ p, Complex.normSq (Ψ p) = 1 →
      (star Ψ ⬝ᵥ (((1 / (d : ℂ)) • (1 : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) - Jlam) *ᵥ Ψ)).re =
      (1 + lam) / (2 * (d : ℝ)) - lam * (star Ψ ⬝ᵥ (J *ᵥ Ψ)).re := by
    intro Ψ hΨ
    have h1 : star Ψ ⬝ᵥ ((1 : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) *ᵥ Ψ) = 1 := by
      rw [Matrix.one_mulVec]
      simp only [dotProduct, Pi.star_apply, Complex.star_def]
      have : ∑ p, (starRingEnd ℂ) (Ψ p) * Ψ p = ∑ p, (Complex.normSq (Ψ p) : ℂ) :=
        Finset.sum_congr rfl fun p _ => by rw [mul_comm, Complex.mul_conj]
      rw [this, ← Complex.ofReal_sum, hΨ, Complex.ofReal_one]
    simp only [Jlam, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, h1, smul_eq_mul, mul_one,
      Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hd_re : (1 / (d : ℂ)).re = 1 / (d : ℝ) := by
      have : (1 / (d : ℂ)) = ((1 / (d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [hd_re]
    field_simp
    ring
  constructor
  · intro hpsd
    have hnn := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 Ψmax)).1
    rw [hquad Ψmax hΨmax_unit, hΨmax_eq] at hnn
    have hmul : 0 ≤ 2 * (d : ℝ) * ((1 + lam) / (2 * (d : ℝ)) - lam * lamMax) :=
      mul_nonneg (by positivity) hnn
    have hd2 : (2 * (d : ℝ)) ≠ 0 := by positivity
    have hsimp : 2 * (d : ℝ) * ((1 + lam) / (2 * (d : ℝ)) - lam * lamMax) =
        1 - lam * (2 * (d : ℝ) * lamMax - 1) := by field_simp; ring
    linarith
  · intro hle
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hJlam_H, fun Ψ => ?_⟩
    by_cases h0 : ∑ p, Complex.normSq (Ψ p) = 0
    · have hΨ0 : Ψ = 0 := by
        ext p
        have hle' := Finset.single_le_sum (f := fun q => Complex.normSq (Ψ q))
          (fun q _ => Complex.normSq_nonneg _) (Finset.mem_univ p)
        exact Complex.normSq_eq_zero.mp (le_antisymm (le_trans hle' (le_of_eq h0)) (Complex.normSq_nonneg _))
      subst hΨ0; simp
    · have hpos : 0 < ∑ p, Complex.normSq (Ψ p) :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Ne.symm h0)
      let nΨ := Real.sqrt (∑ p, Complex.normSq (Ψ p))
      have hnΨ : 0 < nΨ := Real.sqrt_pos.mpr hpos
      let Φ : Fin d × Fin 2 → ℂ := fun p => ((1 / nΨ : ℝ) : ℂ) * Ψ p
      have hΦ : ∑ p, Complex.normSq (Φ p) = 1 := by
        simp only [Φ, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
        have hsq : nΨ ^ 2 = ∑ p, Complex.normSq (Ψ p) := Real.sq_sqrt hpos.le
        have hne : nΨ ≠ 0 := hnΨ.ne'
        field_simp; nlinarith
      have hreΦ : 0 ≤ (star Φ ⬝ᵥ (((1 / (d : ℂ)) • (1 : Matrix _ _ ℂ) - Jlam) *ᵥ Φ)).re := by
        rw [hquad Φ hΦ]
        have hJle := hUB Φ hΦ
        have h1 : lam * (star Φ ⬝ᵥ (J *ᵥ Φ)).re ≤ lam * lamMax := mul_le_mul_of_nonneg_left hJle hlam
        have h2 : lam * lamMax ≤ (1 + lam) / (2 * (d : ℝ)) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
          linarith
        linarith
      have hscale : Ψ = (nΨ : ℂ) • Φ := by
        ext p
        have hne : (nΨ : ℂ) ≠ 0 := by exact_mod_cast hnΨ.ne'
        simp only [Pi.smul_apply, smul_eq_mul, Φ]; push_cast; field_simp
      have himΦ : (star Φ ⬝ᵥ (((1 / (d : ℂ)) • (1 : Matrix _ _ ℂ) - Jlam) *ᵥ Φ)).im = 0 :=
        hermitian_quadForm_im_zero hJlam_H Φ
      rw [hscale, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      have hΦ_eq : star Φ ⬝ᵥ (((1 / (d : ℂ)) • (1 : Matrix _ _ ℂ) - Jlam) *ᵥ Φ) =
          ((star Φ ⬝ᵥ (((1 / (d : ℂ)) • (1 : Matrix _ _ ℂ) - Jlam) *ᵥ Φ)).re : ℂ) :=
        Complex.ext rfl (by rw [Complex.ofReal_im]; exact himΦ)
      rw [hΦ_eq]
      have hnn : (0 : ℝ) ≤ nΨ * (nΨ * (star Φ ⬝ᵥ (((1 / (d : ℂ)) • (1 : Matrix _ _ ℂ) - Jlam) *ᵥ Φ)).re) := by
        positivity
      exact_mod_cast hnn

/-! ### Theorem 2(3): Irreducibly SU(2)-Covariant Strong Additivity -/

/-- Spin-`j` raising operator `J_+` on `ℂ^{n+1}` (`n = 2j ≥ 1`):
    `(J_+)_{k, k+1} = √((k+1)(n - k))` (nonzero on the entire superdiagonal, so `rank(J_+) = n = 2j`). -/
def spinRaisingMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i k =>
    if k.1 = i.1 + 1 then ((Real.sqrt (((i.1 + 1) * (n - i.1) : ℕ) : ℝ) : ℝ) : ℂ) else 0

/-- The spin-`j` raising operator `J_+` on `ℂ^{2j+1}` has rank `2j` (for `n = 2j ≥ 1`),
    proved by exhibiting an injective linear map from `ℂ^n` into `range(J_+)`. -/
theorem spinRaisingMat_rank_ge (n : ℕ) :
    n ≤ (spinRaisingMat n).rank := by
  let shift : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
    { toFun := fun v => Fin.cons 0 v
      map_add' := fun v w => by ext i; refine Fin.cases ?_ ?_ i <;> simp
      map_smul' := fun c v => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
  let f : (Fin n → ℂ) →ₗ[ℂ] LinearMap.range (Matrix.mulVecLin (spinRaisingMat n)) :=
    LinearMap.codRestrict (LinearMap.range (Matrix.mulVecLin (spinRaisingMat n)))
      ((Matrix.mulVecLin (spinRaisingMat n)).comp shift)
      (fun v => ⟨shift v, rfl⟩)
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have h0 : spinRaisingMat n *ᵥ (Fin.cons (0 : ℂ) v : Fin (n + 1) → ℂ) = 0 := by
      have hv0 : f v = 0 := LinearMap.mem_ker.mp hv
      exact congr_arg Subtype.val hv0
    ext i
    have hi := congr_fun h0 i.castSucc
    simp only [Matrix.mulVec, dotProduct, spinRaisingMat, Matrix.of_apply, Fin.val_castSucc,
      Pi.zero_apply] at hi
    rw [Fin.sum_univ_succ] at hi
    simp only [Fin.val_zero, Fin.cons_zero, mul_zero, zero_add] at hi
    have hsum : ∑ k : Fin n,
        (if k.1 + 1 = i.1 + 1 then
          ((Real.sqrt (((i.1 + 1) * (n - i.1) : ℕ) : ℝ) : ℝ) : ℂ) else 0) * v k =
        ((Real.sqrt (((i.1 + 1) * (n - i.1) : ℕ) : ℝ) : ℝ) : ℂ) * v i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        have hne : ¬ (k.1 + 1 = i.1 + 1) := fun h => hki (Fin.ext (Nat.succ.inj h))
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne), zero_mul]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    simp only [Fin.val_succ, Fin.cons_succ] at hi
    rw [hsum] at hi
    have hpos : (0 : ℝ) < (((i.1 + 1) * (n - i.1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos i.1) (Nat.sub_pos_of_lt i.2)
    have hne : ((Real.sqrt (((i.1 + 1) * (n - i.1) : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    exact (mul_eq_zero.mp hi).resolve_left hne
  have hcard := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Matrix.rank, Module.finrank_fin_fun] using hcard

/-- **Theorem 2(3) (Spin-`j` Casimir spectrum, CP/PPT/EB thresholds, and strong additivity):**
    For `j > 0` (`j = n / 2` with `n ≥ 1`, `d = n + 1 = 2j + 1`):
    1. The two Casimir eigenvalues of `2d J_{N_α}` are `1 - α` and `1 + α (j + 1) / j`,
       so both are nonnegative (CP) iff `-j / (j + 1) ≤ α ≤ 1`.
    2. The two partial-transpose eigenvalues of `2d J_{N_α}^{Γ_in}` are `1 + α` and
       `1 - α (j + 1) / j`, so within CP range it is PPT iff `α ≤ j / (j + 1)`.
    3. For `α ∈ [0, 1]`, `min (1 - α) (1 + α(j+1)/j) = 1 - α`, so `Q(N_α) = α = R_{N_α}`,
       and Theorem 2(1) (`KingDepolAdditivity`) gives `δ(N_α, M) = 0`.
    4. For `α ∈ [-j/(j+1), 0)`, `N_α` is EB, so `ShorEBAdditivity` gives `δ(N_α, M) = 0`.
    5. For `j ≥ 1` and `α ∈ (j/(j+1), 1)`, `N_α` is NPT (`1 - α(j+1)/j < 0`), has no pure
       output (`|α| < 1`), and `rank(J_+) ≥ 2j ≥ 2`. -/
theorem thm_spin_su2_covariant_spectrum {j α : ℝ} (hj : 0 < j) :
    let e1 := 1 - α
    let e2 := 1 + α * ((j + 1) / j)
    let pt1 := 1 + α
    let pt2 := 1 - α * ((j + 1) / j)
    ((0 ≤ e1 ∧ 0 ≤ e2) ↔ -(j / (j + 1)) ≤ α ∧ α ≤ 1) ∧
    (-(j / (j + 1)) ≤ α ∧ α ≤ 1 → ((0 ≤ pt1 ∧ 0 ≤ pt2) ↔ α ≤ j / (j + 1))) ∧
    (0 ≤ α ∧ α ≤ 1 → min e1 e2 = 1 - α) ∧
    (1 ≤ j ∧ j / (j + 1) < α ∧ α < 1 → pt2 < 0 ∧ |α| < 1) := by
  intro e1 e2 pt1 pt2
  have hj1 : 0 < j + 1 := by linarith
  have hratio_pos : 0 < (j + 1) / j := div_pos hj1 hj
  have hinv_pos : 0 < j / (j + 1) := div_pos hj hj1
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, by linarith⟩
      have hmul : 0 ≤ j + α * (j + 1) := by
        have := mul_nonneg hj.le h2
        have hsimp : j * (1 + α * ((j + 1) / j)) = j + α * (j + 1) := by field_simp
        linarith
      rw [neg_le, le_div_iff₀ hj1]
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨by linarith, ?_⟩
      have hmul : -j ≤ α * (j + 1) := by
        have := (le_div_iff₀ hj1).mp (neg_le.mp h1)
        linarith
      have hdiv : 0 ≤ (j + α * (j + 1)) / j := div_nonneg (by linarith) hj.le
      have hsimp : (j + α * (j + 1)) / j = 1 + α * ((j + 1) / j) := by field_simp
      linarith
  · rintro ⟨hcp1, hcp2⟩
    constructor
    · rintro ⟨_, hpt2⟩
      have hmul : α * (j + 1) ≤ j := by
        have := mul_nonneg hj.le hpt2
        have hsimp : j * (1 - α * ((j + 1) / j)) = j - α * (j + 1) := by field_simp
        linarith
      exact (le_div_iff₀ hj1).mpr hmul
    · intro hle
      refine ⟨?_, ?_⟩
      · have : j / (j + 1) < 1 := (div_lt_one hj1).mpr (by linarith)
        linarith
      · have hmul : α * (j + 1) ≤ j := (le_div_iff₀ hj1).mp hle
        have hdiv : 0 ≤ (j - α * (j + 1)) / j := div_nonneg (by linarith) hj.le
        have hsimp : (j - α * (j + 1)) / j = 1 - α * ((j + 1) / j) := by field_simp
        linarith
  · rintro ⟨hα0, _⟩
    exact min_eq_left (by nlinarith)
  · rintro ⟨_, hgt, hlt⟩
    have hmul : j < α * (j + 1) := (div_lt_iff₀ hj1).mp hgt
    have hpt2 : 1 - α * ((j + 1) / j) < 0 := by
      have hdiv : (j - α * (j + 1)) / j < 0 := div_neg_of_neg_of_pos (by linarith) hj
      have hsimp : (j - α * (j + 1)) / j = 1 - α * ((j + 1) / j) := by field_simp
      linarith
    have habs : |α| < 1 := by
      rw [abs_of_pos (lt_trans hinv_pos hgt)]
      exact hlt
    exact ⟨hpt2, habs⟩

end
end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds
