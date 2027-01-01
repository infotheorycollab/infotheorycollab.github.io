import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.Basic
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.OneWayLOCCAndSchmidtCone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Lemma 1 (Block-Positive `(W, Q)` Envelope) and Theorem 3 (Exact `γ_LO(CZ_3) = 25/8`)

Proves:
- **Lemma 1 (`lem:wq_envelope`):**
  - `lem_wq_general`: Block-positive `(W, Q)` lower bound over all `M ∈ D(LO)` and
    `γ_LO(U) ≥ Re Tr(W J_U)` for any diagonal bipartite unitary `U`.
  - `lem_wq_extreme_envelope`: Three-line extreme sub-unital `Q`-envelope on any finite abelian
    group `G` with `r` distinct characters.
- **Theorem 3 (`thm:cz3_exact`):**
  - `thm_cz3_gammaLO_le`: Explicit 7-instrument pure-LO protocol giving `γ_LO(CZ_3) ≤ 25/8`.
  - `thm_cz3_gammaLO_ge`: Exact integer `(48 W*, 48 Q*)` dual certificate giving `25/8 ≤ γ_LO(CZ_3)`.
  - `thm_cz3_exact_gammaLO`: `γ_LO(CZ_3) = 25/8`.
  - `thm_product_extent_lb_of_overlap`: General normalized-HS overlap bound giving
    `2‖c‖₁² - ‖c‖₂² ≥ (3/2) v²` whenever `v ≥ √2` and `|⟨U, V ⊗ W⟩_HS| ≤ 1/v`.
  - `thm_cz3_product_extent_lb`: Every finite product-unitary decomposition of `CZ_3` obeys
    `2‖c‖₁² - ‖c‖₂² ≥ 27/8 > 25/8 = γ_LO(CZ_3)`.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

section Lemma1

/-- Principal submatrix of a local Choi matrix on the diagonal-Kraus subspace
    `span { |a, a⟩ }`. -/
def diagProj {ι : Type*} (J : Matrix (ι × ι) (ι × ι) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => J (i, i) (j, j)

/-- Embedding of an operator on `α × β` into the diagonal-Kraus subspace of
    `(α × α) × (β × β)`. -/
def diagEmbed {α β : Type*} [DecidableEq α] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) :
    Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ :=
  Matrix.of fun ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩ =>
    if a₁ = a₂ ∧ b₁ = b₂ ∧ a₁' = a₂' ∧ b₁' = b₂' then M (a₁, b₁) (a₁', b₁') else 0

lemma diagProj_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Matrix (ι × ι) (ι × ι) ℂ} (hJ : J.PosSemidef) : (diagProj J).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hJ ⊢
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have h := congr_fun (congr_fun hJ.1 (i, i)) (j, j)
    simpa [diagProj, Matrix.conjTranspose_apply] using h
  · let xLift : ι × ι → ℂ := fun p => if p.1 = p.2 then x p.1 else 0
    have h := hJ.2 xLift
    have heq : star x ⬝ᵥ (diagProj J).mulVec x = star xLift ⬝ᵥ J.mulVec xLift := by
      have hL : star x ⬝ᵥ (diagProj J).mulVec x =
          ∑ i : ι, star (x i) * ∑ j : ι, J (i, i) (j, j) * x j := by
        simp only [dotProduct, Matrix.mulVec, diagProj, Matrix.of_apply, Pi.star_apply]
      have hR : star xLift ⬝ᵥ J.mulVec xLift =
          ∑ i : ι, ∑ i' : ι, star (xLift (i, i')) * ∑ j : ι, ∑ j' : ι, J (i, i') (j, j') * xLift (j, j') := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
      rw [hL, hR]
      refine Finset.sum_congr rfl fun i _ => ?_
      symm
      rw [Finset.sum_eq_single i]
      · have hxi : xLift (i, i) = x i := by simp [xLift]
        rw [hxi]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · have hxj : xLift (j, j) = x j := by simp [xLift]
          rw [hxj]
        · intro k _ hk
          have h0 : xLift (j, k) = 0 := by simp [xLift, Ne.symm hk]
          rw [h0, mul_zero]
        · intro h'; exact absurd (Finset.mem_univ j) h'
      · intro k _ hk
        have h0 : xLift (i, k) = 0 := by simp [xLift, Ne.symm hk]
        rw [h0, star_zero, zero_mul]
      · intro h'; exact absurd (Finset.mem_univ i) h'
    rw [heq]
    exact h

lemma posSemidef_diag_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : ι) : 0 ≤ (A i i).re := by
  let e : ι → ℂ := fun j => if j = i then 1 else 0
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 e
  have hcalc : star e ⬝ᵥ A.mulVec e = A i i := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, e]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, star_one, one_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro h'; exact absurd (Finset.mem_univ i) h'
    · intro j _ hj; simp [hj]
    · intro h'; exact absurd (Finset.mem_univ i) h'
  rw [hcalc] at h
  exact (Complex.le_def.mp h).1

lemma posSemidef_diag_im_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : ι) : (A i i).im = 0 := by
  have h := congr_fun (congr_fun hA.isHermitian i) i
  simp only [Matrix.conjTranspose_apply] at h
  exact Complex.conj_eq_iff_im.mp h

lemma diagProj_subunital {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Matrix (ι × ι) (ι × ι) ℂ} (hJ : J.PosSemidef) (htp : partialTraceOut J = 1) (i : ι) :
    ((diagProj J) i i).re ≤ 1 := by
  have hsum : ∑ o : ι, (J (i, o) (i, o)).re = 1 := by
    have h := congr_fun (congr_fun htp i) i
    simp only [partialTraceOut, Matrix.of_apply, Matrix.one_apply_eq] at h
    have hre := congr_arg Complex.re h
    simpa [Complex.re_sum] using hre
  have hle : (J (i, i) (i, i)).re ≤ ∑ o : ι, (J (i, o) (i, o)).re :=
    Finset.single_le_sum (f := fun o => (J (i, o) (i, o)).re)
      (fun o _ => posSemidef_diag_nonneg hJ (i, o)) (Finset.mem_univ i)
  simpa [diagProj, hsum] using hle

lemma trace_diagEmbed_mul_kron {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (W : Matrix (α × β) (α × β) ℂ)
    (A : Matrix (α × α) (α × α) ℂ) (B : Matrix (β × β) (β × β) ℂ) :
    (diagEmbed W * kron A B).trace = (W * kron (diagProj A) (diagProj B)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, diagEmbed, kron, diagProj,
    Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single a']
      · refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_eq_single b']
        · simp
        · intro b₂' _ hb₂'; simp [Ne.symm hb₂']
        · intro h; exact absurd (Finset.mem_univ b') h
      · intro a₂' _ ha₂'
        refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun b₂' _ => by simp [Ne.symm ha₂']
      · intro h; exact absurd (Finset.mem_univ a') h
    · intro b₂ _ hb₂
      refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun a₂' _ =>
        Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun b₂' _ => by simp [Ne.symm hb₂]
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro a₂ _ ha₂
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun b₂ _ =>
      Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun a₂' _ =>
      Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun b₂' _ => by simp [Ne.symm ha₂]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma trace_diagEmbed_mul_choiMat_diagUnitary
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (W : Matrix (α × β) (α × β) ℂ) (u : α → β → ℂ) :
    (diagEmbed W * choiMat (diagUnitary u)).trace =
      (W * ketbra (fun p : α × β => u p.1 p.2)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, diagEmbed, choiMat, ketbra, vecOuter,
    choiVec, diagUnitary, Matrix.diagonal_apply, Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single a']
      · refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_eq_single b']
        · simp
        · intro b₂' _ hb₂'; simp [Ne.symm hb₂']
        · intro h; exact absurd (Finset.mem_univ b') h
      · intro a₂' _ ha₂'
        refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun b₂' _ => by simp [Ne.symm ha₂']
      · intro h; exact absurd (Finset.mem_univ a') h
    · intro b₂ _ hb₂
      refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun a₂' _ =>
        Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun b₂' _ => by simp [Ne.symm hb₂]
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro a₂ _ ha₂
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun b₂ _ =>
      Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun a₂' _ =>
      Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun b₂' _ => by simp [Ne.symm ha₂]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- **Lemma 1(a) (General `(W, Q)` lower bound):** If `Q + W = P₁ + R₁^{T_A}` and
    `Q - W = P₂ + R₂^{T_A}` with `P₁, R₁, P₂, R₂ ⪰ 0`, and `Re Tr(Q (C_A ⊗ C_B)) ≤ 1` for all
    sub-unital `C_A, C_B ⪰ 0`, then `|Re Tr(W_diag M)| ≤ 1` for every `M ∈ D(LO)`. -/
theorem lem_wq_general
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (W Q P₁ R₁ P₂ R₂ : Matrix (α × β) (α × β) ℂ)
    (hP₁ : P₁.PosSemidef) (hR₁ : R₁.PosSemidef)
    (hP₂ : P₂.PosSemidef) (hR₂ : R₂.PosSemidef)
    (hplus : Q + W = P₁ + partialTransposeA R₁)
    (hminus : Q - W = P₂ + partialTransposeA R₂)
    (hQ : ∀ (CA : Matrix α α ℂ) (CB : Matrix β β ℂ),
      CA.PosSemidef → (∀ a, (CA a a).re ≤ 1) →
      CB.PosSemidef → (∀ b, (CB b b).re ≤ 1) →
      (Q * kron CA CB).trace.re ≤ 1) :
    ∀ M, IsSignedLO M → |(diagEmbed W * M).trace.re| ≤ 1 := by
  intro M hM
  rcases hM with ⟨m, n, A, B, c, hA, hAtp, hB, hBtp, hc, rfl⟩
  let Ax : Fin m → Matrix α α ℂ := fun x => diagProj (A x)
  let By : Fin n → Matrix β β ℂ := fun y => diagProj (B y)
  have hAx_psd : ∀ x, (Ax x).PosSemidef := fun x => diagProj_posSemidef (hA x)
  have hBy_psd : ∀ y, (By y).PosSemidef := fun y => diagProj_posSemidef (hB y)
  let CA : Matrix α α ℂ := ∑ x, Ax x
  let CB : Matrix β β ℂ := ∑ y, By y
  have hCA_eq : CA = diagProj (∑ x, A x) := by
    ext i j; simp [CA, Ax, diagProj, Matrix.sum_apply]
  have hCB_eq : CB = diagProj (∑ y, B y) := by
    ext i j; simp [CB, By, diagProj, Matrix.sum_apply]
  have hCA_psd : CA.PosSemidef := posSemidef_sum Finset.univ _ fun x _ => hAx_psd x
  have hCB_psd : CB.PosSemidef := posSemidef_sum Finset.univ _ fun y _ => hBy_psd y
  have hCA_sub : ∀ a, (CA a a).re ≤ 1 := by
    rw [hCA_eq]
    exact diagProj_subunital (posSemidef_sum Finset.univ _ fun x _ => hA x) hAtp
  have hCB_sub : ∀ b, (CB b b).re ≤ 1 := by
    rw [hCB_eq]
    exact diagProj_subunital (posSemidef_sum Finset.univ _ fun y _ => hB y) hBtp
  have hbranch : ∀ x y, |(W * kron (Ax x) (By y)).trace.re| ≤ (Q * kron (Ax x) (By y)).trace.re := by
    intro x y
    have h1 : 0 ≤ ((Q + W) * kron (Ax x) (By y)).trace.re := by
      rw [hplus, Matrix.add_mul, Matrix.trace_add, Complex.add_re,
        trace_mul_partialTransposeA, partialTransposeA_kron]
      exact add_nonneg
        (trace_mul_posSemidef_nonneg hP₁ (kron_posSemidef (hAx_psd x) (hBy_psd y)))
        (trace_mul_posSemidef_nonneg hR₁ (kron_posSemidef (transpose_posSemidef (hAx_psd x)) (hBy_psd y)))
    have h2 : 0 ≤ ((Q - W) * kron (Ax x) (By y)).trace.re := by
      rw [hminus, Matrix.add_mul, Matrix.trace_add, Complex.add_re,
        trace_mul_partialTransposeA, partialTransposeA_kron]
      exact add_nonneg
        (trace_mul_posSemidef_nonneg hP₂ (kron_posSemidef (hAx_psd x) (hBy_psd y)))
        (trace_mul_posSemidef_nonneg hR₂ (kron_posSemidef (transpose_posSemidef (hAx_psd x)) (hBy_psd y)))
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re] at h1
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum_eq : (diagEmbed W * ∑ x : Fin m, ∑ y : Fin n, (c x y : ℂ) • kron (A x) (B y)).trace.re =
      ∑ x : Fin m, ∑ y : Fin n, c x y * (W * kron (Ax x) (By y)).trace.re := by
    simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, trace_diagEmbed_mul_kron]
  rw [hsum_eq]
  calc |∑ x : Fin m, ∑ y : Fin n, c x y * (W * kron (Ax x) (By y)).trace.re|
      ≤ ∑ x : Fin m, |∑ y : Fin n, c x y * (W * kron (Ax x) (By y)).trace.re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Fin m, ∑ y : Fin n, |c x y * (W * kron (Ax x) (By y)).trace.re| :=
        Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Fin m, ∑ y : Fin n, (Q * kron (Ax x) (By y)).trace.re := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        rw [abs_mul]
        calc |c x y| * |(W * kron (Ax x) (By y)).trace.re|
            ≤ 1 * (Q * kron (Ax x) (By y)).trace.re :=
              mul_le_mul (hc x y) (hbranch x y) (abs_nonneg _) zero_le_one
          _ = (Q * kron (Ax x) (By y)).trace.re := one_mul _
    _ = (Q * kron CA CB).trace.re := by
        have hk : kron CA CB = ∑ x : Fin m, ∑ y : Fin n, kron (Ax x) (By y) := by
          ext ⟨a, b⟩ ⟨a', b'⟩
          simp only [CA, CB, kron, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [hk, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ => by
          rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    _ ≤ 1 := hQ CA CB hCA_psd hCA_sub hCB_psd hCB_sub

/-- Corollary of Lemma 1(a): `Re Tr(W J_U^{diag}) ≤ γ_LO(U)`. -/
theorem lem_wq_gammaLO_ge
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (u : α → β → ℂ) (W Q P₁ R₁ P₂ R₂ : Matrix (α × β) (α × β) ℂ)
    (hP₁ : P₁.PosSemidef) (hR₁ : R₁.PosSemidef)
    (hP₂ : P₂.PosSemidef) (hR₂ : R₂.PosSemidef)
    (hplus : Q + W = P₁ + partialTransposeA R₁)
    (hminus : Q - W = P₂ + partialTransposeA R₂)
    (hQ : ∀ (CA : Matrix α α ℂ) (CB : Matrix β β ℂ),
      CA.PosSemidef → (∀ a, (CA a a).re ≤ 1) →
      CB.PosSemidef → (∀ b, (CB b b).re ≤ 1) →
      (Q * kron CA CB).trace.re ≤ 1)
    (hne : ∃ (k : ℕ) (a : Fin k → ℝ)
      (M : Fin k → Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
      (∀ i, IsSignedLO (M i)) ∧ choiMat (diagUnitary u) = ∑ i, (a i : ℂ) • M i) :
    (W * ketbra (fun p : α × β => u p.1 p.2)).trace.re ≤ gammaLO (diagUnitary u) := by
  rw [← trace_diagEmbed_mul_choiMat_diagUnitary]
  exact gammaOp_ge_of_witness (diagEmbed W)
    (lem_wq_general W Q P₁ R₁ P₂ R₂ hP₁ hR₁ hP₂ hR₂ hplus hminus hQ) hne

/-- **Lemma 1(b) (Three-line extreme sub-unital `Q`-envelope):**
    On any finite abelian group `G` of order `d` with character table `χ : G → G → ℂ`
    and `r` distinct characters `h : Fin r → G`, if `Q_F = (I_r ⊗ F_Gᴴ) Q (I_r ⊗ F_G)` has
    diagonal blocks `Q_{jj} = diag(q_{j, c})` and off-diagonal blocks `Q_{jk} = α S_G^{h_k - h_j}`
    satisfying `q_{j, c} ≥ 0`, `∑_j q_{j, c} ≤ 1/d`, and `0 ≤ α ≤ 1/(r d)`, then
    `Re Tr(Q (C_A ⊗ C_B)) ≤ 1` for every sub-unital `C_A, C_B ⪰ 0`. -/
theorem lem_wq_extreme_envelope
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {r : ℕ} (hr : 1 ≤ r)
    (χ : G → G → ℂ)
    (hχ_mul : ∀ c₁ c₂ x : G, χ (c₁ + c₂) x = χ c₁ x * χ c₂ x)
    (hχ_neg : ∀ c x : G, χ (-c) x = star (χ c x))
    (hχ_zero : ∀ x : G, χ 0 x = 1)
    (hχ_orth : ∀ c : G, (∑ x : G, χ c x) = if c = 0 then (Fintype.card G : ℂ) else 0)
    (h : Fin r → G) (hh_inj : Function.Injective h)
    (q : Fin r → G → ℝ) (α : ℝ)
    (hq_nn : ∀ j c, 0 ≤ q j c)
    (hq_sum : ∀ c, ∑ j : Fin r, q j c ≤ (Fintype.card G : ℝ)⁻¹)
    (hα_nn : 0 ≤ α)
    (hα_le : α ≤ ((r : ℝ) * (Fintype.card G : ℝ))⁻¹)
    (CA : Matrix (Fin r) (Fin r) ℂ) (CB : Matrix G G ℂ)
    (hCA_psd : CA.PosSemidef) (hCA_sub : ∀ j, (CA j j).re ≤ 1)
    (hCB_psd : CB.PosSemidef) (hCB_sub : ∀ x, (CB x x).re ≤ 1) :
    let d := Fintype.card G
    let FG : Matrix G G ℂ := Matrix.of fun x c => (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * χ c x
    let QF : Matrix (Fin r × G) (Fin r × G) ℂ := Matrix.of fun ⟨j, c⟩ ⟨k, c'⟩ =>
      if j = k then (if c = c' then (q j c : ℂ) else 0)
      else (if c' = c + h k - h j then (α : ℂ) else 0)
    let Q : Matrix (Fin r × G) (Fin r × G) ℂ :=
      kron (1 : Matrix (Fin r) (Fin r) ℂ) FG * QF * kron (1 : Matrix (Fin r) (Fin r) ℂ) FGᴴ
    (Q * kron CA CB).trace.re ≤ 1 := by
  intro d FG QF Q
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqd : (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * star (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) =
      (((d : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (le_of_lt hd_pos)]
  -- Unitarity of FG: FGᴴ * FG = 1, hence FG * FGᴴ = 1
  have hFG_unit' : FGᴴ * FG = 1 := by
    ext c c'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, FG, Matrix.of_apply, star_mul]
    have hpull : (∑ x : G, star (χ c x) * star (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) *
        ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * χ c' x)) =
        (((d : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : G, χ (c' + -c) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hχ_mul, hχ_neg]
      calc star (χ c x) * star (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * χ c' x)
          = ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * star (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ)) *
              (χ c' x * star (χ c x)) := by ring
        _ = (((d : ℝ)⁻¹ : ℝ) : ℂ) * (χ c' x * star (χ c x)) := by rw [hsqd]
    rw [hpull, hχ_orth]
    by_cases hcc : c = c'
    · subst hcc
      simp only [add_neg_cancel, ↓reduceIte, Matrix.one_apply_eq]
      push_cast; exact inv_mul_cancel₀ (by exact_mod_cast ne_of_gt hd_pos)
    · have hne0 : c' + -c ≠ 0 := by
        intro h0; exact hcc (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)).symm
      simp [hne0, hcc]
  have hFG_unit : FG * FGᴴ = 1 := mul_eq_one_comm.mp hFG_unit'
  -- Split QF = QF_diag + QF_off
  let QF_diag : Matrix (Fin r × G) (Fin r × G) ℂ := Matrix.of fun ⟨j, c⟩ ⟨k, c'⟩ =>
    if j = k ∧ c = c' then (q j c : ℂ) else 0
  let QF_off : Matrix (Fin r × G) (Fin r × G) ℂ := Matrix.of fun ⟨j, c⟩ ⟨k, c'⟩ =>
    if j ≠ k ∧ c' = c + h k - h j then (α : ℂ) else 0
  have hQF_split : QF = QF_diag + QF_off := by
    ext ⟨j, c⟩ ⟨k, c'⟩
    by_cases hjk : j = k <;> by_cases hcc : c = c' <;>
      simp [QF, QF_diag, QF_off, hjk, hcc]
  -- Define p_max, u
  have hne_r : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let p_max : ℝ := Finset.univ.sup' hne_r fun j : Fin r => (CA j j).re
  have hp_le : ∀ j : Fin r, (CA j j).re ≤ p_max :=
    fun j => Finset.le_sup' (f := fun j : Fin r => (CA j j).re) (Finset.mem_univ j)
  have hp_nn : 0 ≤ p_max :=
    le_trans (posSemidef_diag_nonneg hCA_psd ⟨0, by omega⟩) (hp_le ⟨0, by omega⟩)
  have hp_le1 : p_max ≤ 1 := by
    rw [Finset.sup'_le_iff]
    intro j _; exact hCA_sub j
  let u : ℝ := ∑ x : G, (1 - (CB x x).re)
  have hu_nn : 0 ≤ u := Finset.sum_nonneg fun x _ => sub_nonneg.mpr (hCB_sub x)
  -- Step 1: Diagonal bound
  let CBF : Matrix G G ℂ := FGᴴ * CB * FG
  have hCBF_psd : CBF.PosSemidef := by
    simpa [CBF] using hCB_psd.conjTranspose_mul_mul_same FG
  have hm_nn : ∀ c : G, 0 ≤ (CBF c c).re := fun c => posSemidef_diag_nonneg hCBF_psd c
  have hCBF_tr : ∑ c : G, (CBF c c).re = (d : ℝ) - u := by
    have htr : CBF.trace = CB.trace := by
      dsimp only [CBF]
      rw [Matrix.trace_mul_cycle, hFG_unit, Matrix.one_mul]
    have hre := congr_arg Complex.re htr
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum] at hre
    rw [hre]
    dsimp only [u]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  have hdiag_tr : (kron (1 : Matrix (Fin r) (Fin r) ℂ) FG * QF_diag *
      kron (1 : Matrix (Fin r) (Fin r) ℂ) FGᴴ * kron CA CB).trace.re ≤
      p_max - (p_max / (d : ℝ)) * u := by
    have hcyc : (kron (1 : Matrix (Fin r) (Fin r) ℂ) FG * QF_diag *
        kron (1 : Matrix (Fin r) (Fin r) ℂ) FGᴴ * kron CA CB).trace =
        (QF_diag * kron CA CBF).trace := by
      calc (kron (1 : Matrix (Fin r) (Fin r) ℂ) FG * QF_diag *
            kron (1 : Matrix (Fin r) (Fin r) ℂ) FGᴴ * kron CA CB).trace
          = (kron (1 : Matrix (Fin r) (Fin r) ℂ) FG * (QF_diag *
            (kron (1 : Matrix (Fin r) (Fin r) ℂ) FGᴴ * kron CA CB))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (QF_diag * (kron (1 : Matrix (Fin r) (Fin r) ℂ) FGᴴ * kron CA CB) *
            kron (1 : Matrix (Fin r) (Fin r) ℂ) FG).trace := Matrix.trace_mul_comm _ _
        _ = (QF_diag * (kron (1 : Matrix (Fin r) (Fin r) ℂ) FGᴴ * kron CA CB *
            kron (1 : Matrix (Fin r) (Fin r) ℂ) FG)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (QF_diag * kron CA CBF).trace := by
              congr 1
              rw [kron_mul, kron_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hcyc]
    have hexp : (QF_diag * kron CA CBF).trace.re =
        ∑ j : Fin r, (CA j j).re * ∑ c : G, q j c * (CBF c c).re := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, QF_diag, kron, Matrix.of_apply,
        Fintype.sum_prod_type, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single c]
        · simp only [and_self, ↓reduceIte]
          have hA_im : (CA j j).im = 0 := posSemidef_diag_im_zero hCA_psd j
          have hB_im : (CBF c c).im = 0 := posSemidef_diag_im_zero hCBF_psd c
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hA_im, hB_im]
          ring
        · intro c' _ hc'; simp [Ne.symm hc']
        · intro h'; exact absurd (Finset.mem_univ c) h'
      · intro k _ hk
        refine Finset.sum_eq_zero fun c' _ => by simp [Ne.symm hk]
      · intro h'; exact absurd (Finset.mem_univ j) h'
    rw [hexp]
    calc ∑ j : Fin r, (CA j j).re * ∑ c : G, q j c * (CBF c c).re
        ≤ ∑ j : Fin r, p_max * ∑ c : G, q j c * (CBF c c).re := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hp_le j)
              (Finset.sum_nonneg fun c _ => mul_nonneg (hq_nn j c) (hm_nn c))
      _ = p_max * ∑ c : G, (∑ j : Fin r, q j c) * (CBF c c).re := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]
      _ ≤ p_max * ∑ c : G, (d : ℝ)⁻¹ * (CBF c c).re := by
          refine mul_le_mul_of_nonneg_left ?_ hp_nn
          exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hq_sum c) (hm_nn c)
      _ = p_max - (p_max / (d : ℝ)) * u := by
          rw [← Finset.mul_sum, hCBF_tr]
          have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
          field_simp [hdne]
  -- Step 2: Off-diagonal bound
  let Q_off : Matrix (Fin r × G) (Fin r × G) ℂ :=
    kron (1 : Matrix (Fin r) (Fin r) ℂ) FG * QF_off * kron (1 : Matrix (Fin r) (Fin r) ℂ) FGᴴ
  have hQ_off_entry : ∀ (j k : Fin r) (x y : G),
      Q_off (j, x) (k, y) =
      if j ≠ k ∧ x = y then (α : ℂ) * χ (h j) x * star (χ (h k) x) else 0 := by
    intro j k x y
    dsimp only [Q_off]
    simp only [Matrix.mul_apply, kron, Matrix.of_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
    -- Collapse the two Fin r sums using Kronecker deltas
    have h1 : ∀ c : G, (∑ j₁ : Fin r, ∑ c₁ : G,
        (if j = j₁ then (1 : ℂ) else 0) * FG x c₁ * QF_off (j₁, c₁) (k, c)) =
        ∑ c₁ : G, FG x c₁ * QF_off (j, c₁) (k, c) := by
      intro c
      rw [Finset.sum_eq_single j]
      · simp
      · intro j₁ _ hj₁
        refine Finset.sum_eq_zero fun c₁ _ => by simp [Ne.symm hj₁]
      · intro h'; exact absurd (Finset.mem_univ j) h'
    have h2 : (∑ k₁ : Fin r, ∑ c : G,
        (∑ j₁ : Fin r, ∑ c₁ : G,
          (if j = j₁ then (1 : ℂ) else 0) * FG x c₁ * QF_off (j₁, c₁) (k₁, c)) *
        ((if k₁ = k then (1 : ℂ) else 0) * star (FG y c))) =
        ∑ c : G, (∑ c₁ : G, FG x c₁ * QF_off (j, c₁) (k, c)) * star (FG y c) := by
      rw [Finset.sum_eq_single k]
      · simp [h1]
      · intro k₁ _ hk₁
        refine Finset.sum_eq_zero fun c _ => by simp [hk₁]
      · intro h'; exact absurd (Finset.mem_univ k) h'
    rw [h2]
    by_cases hjk : j = k
    · subst hjk
      simp [QF_off]
    · simp only [hjk, ne_eq, not_false_eq_true, true_and]
      have hinner : ∀ c : G, (∑ c₁ : G, FG x c₁ * QF_off (j, c₁) (k, c)) =
          (α : ℂ) * FG x (c + h j - h k) := by
        intro c
        rw [Finset.sum_eq_single (c + h j - h k)]
        · have heq : c + h j - h k + h k - h j = c := by abel
          simp [QF_off, hjk, heq, mul_comm]
        · intro c₁ _ hc₁
          have hne : c ≠ c₁ + h k - h j := by
            intro heq; apply hc₁; rw [heq]; abel
          simp [QF_off, hjk, hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      simp_rw [hinner]
      have hfactor : ∀ c : G, (α : ℂ) * FG x (c + h j - h k) * star (FG y c) =
          (α : ℂ) * χ (h j) x * star (χ (h k) x) * (FG x c * star (FG y c)) := by
        intro c
        simp only [FG, Matrix.of_apply]
        rw [sub_eq_add_neg, hχ_mul, hχ_mul, hχ_neg]
        ring
      simp_rw [hfactor, ← Finset.mul_sum]
      have hFGxy : ∑ c : G, FG x c * star (FG y c) = if x = y then 1 else 0 := by
        have h := congr_fun (congr_fun hFG_unit x) y
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      rw [hFGxy]
      by_cases hxy : x = y <;> simp [hxy]
  have hoff_tr : (Q_off * kron CA CB).trace.re ≤ (r : ℝ) * α * p_max * u := by
    let e : G → Fin r → ℂ := fun x j => χ (h j) x
    let M : G → Matrix (Fin r) (Fin r) ℂ := fun x => (α : ℂ) • (ketbra (e x) - 1)
    have hM_sum : ∑ x : G, M x = 0 := by
      ext j k
      simp only [Matrix.sum_apply, Matrix.zero_apply, M, Matrix.smul_apply, Matrix.sub_apply,
        ketbra, vecOuter, Matrix.of_apply, e, smul_eq_mul, ← Finset.mul_sum]
      by_cases hjk : j = k
      · subst hjk
        have h1 : ∀ x : G, χ (h j) x * star (χ (h j) x) - (1 : Matrix (Fin r) (Fin r) ℂ) j j = 0 := by
          intro x
          rw [← hχ_neg, ← hχ_mul, add_neg_cancel, hχ_zero, Matrix.one_apply_eq, sub_self]
        simp_rw [h1, Finset.sum_const_zero, mul_zero]
      · have hne : h j + -(h k) ≠ 0 := by
          intro h0; exact hjk (hh_inj (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)))
        have hsum0 : ∑ x : G, (χ (h j) x * star (χ (h k) x) - (1 : Matrix (Fin r) (Fin r) ℂ) j k) = 0 := by
          simp only [Matrix.one_apply_ne hjk, sub_zero]
          have hrew : ∀ x : G, χ (h j) x * star (χ (h k) x) = χ (h j + -(h k)) x := by
            intro x; rw [hχ_mul, hχ_neg]
          simp_rw [hrew, hχ_orth]
          simp [hne]
        rw [hsum0, mul_zero]
    -- Express Tr(Q_off (CA ⊗ CB)) = ∑ x, (CB x x) * Tr(CA * M x)
    have htr_off : (Q_off * kron CA CB).trace = ∑ x : G, CB x x * (CA * M x).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      have hswap : (∑ j : Fin r, ∑ k : Fin r, ∑ y : G,
          Q_off (j, x) (k, y) * kron CA CB (k, y) (j, x)) =
          ∑ j : Fin r, CB x x * ∑ k : Fin r, CA j k * M x k j := by
        -- swap j and k on LHS
        calc ∑ j : Fin r, ∑ k : Fin r, ∑ y : G, Q_off (j, x) (k, y) * kron CA CB (k, y) (j, x)
            = ∑ j : Fin r, ∑ k : Fin r, Q_off (j, x) (k, x) * (CA k j * CB x x) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_eq_single x]
              · simp [kron]
              · intro y _ hy; simp [hQ_off_entry, Ne.symm hy]
              · intro h'; exact absurd (Finset.mem_univ x) h'
          _ = ∑ k : Fin r, CB x x * ∑ j : Fin r, CA k j * M x j k := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hQ_off_entry]
              by_cases hjk : j = k
              · subst hjk
                simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_mul, M,
                  Matrix.smul_apply, Matrix.sub_apply, ketbra, vecOuter, Matrix.of_apply, e,
                  Matrix.one_apply_eq, smul_eq_mul]
                have h1 : χ (h j) x * star (χ (h j) x) = 1 := by
                  rw [← hχ_neg, ← hχ_mul, add_neg_cancel, hχ_zero]
                rw [h1, sub_self, mul_zero, mul_zero, mul_zero]
              · simp only [hjk, ne_eq, not_false_eq_true, and_self, ↓reduceIte, M,
                  Matrix.smul_apply, Matrix.sub_apply, ketbra, vecOuter, Matrix.of_apply, e,
                  Matrix.one_apply_ne hjk, sub_zero, smul_eq_mul]
                ring
      exact hswap
    rw [htr_off, Complex.re_sum]
    have hsum_zero : (∑ x : G, (CA * M x).trace).re = 0 := by
      rw [← Matrix.trace_sum, ← Matrix.mul_sum, hM_sum, Matrix.mul_zero, Matrix.trace_zero,
        Complex.zero_re]
    have hneg : ∑ x : G, (CB x x * (CA * M x).trace).re =
        ∑ x : G, (1 - (CB x x).re) * (-(CA * M x).trace.re) := by
      have hterm : ∀ x : G, (CB x x * (CA * M x).trace).re = (CB x x).re * (CA * M x).trace.re := by
        intro x
        rw [Complex.mul_re, posSemidef_diag_im_zero hCB_psd x, zero_mul, sub_zero]
      simp_rw [hterm]
      have h0 : ∑ x : G, (CA * M x).trace.re = 0 := by
        simpa [Complex.re_sum] using hsum_zero
      calc ∑ x : G, (CB x x).re * (CA * M x).trace.re
          = ∑ x : G, (CB x x).re * (CA * M x).trace.re - ∑ x : G, (CA * M x).trace.re := by
            rw [h0, sub_zero]
        _ = ∑ x : G, (1 - (CB x x).re) * (-(CA * M x).trace.re) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
    rw [hneg]
    calc ∑ x : G, (1 - (CB x x).re) * (-(CA * M x).trace.re)
        ≤ ∑ x : G, (1 - (CB x x).re) * ((r : ℝ) * α * p_max) := by
          refine Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (hCB_sub x))
          have hMx : -(CA * M x).trace.re =
              α * (CA.trace.re - (CA * ketbra (e x)).trace.re) := by
            dsimp only [M]
            rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_smul,
              Matrix.trace_sub, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, Complex.sub_re]
            ring
          rw [hMx]
          have hquad : 0 ≤ (CA * ketbra (e x)).trace.re :=
            trace_mul_posSemidef_nonneg hCA_psd (ketbra_posSemidef (e x))
          have htrCA : CA.trace.re ≤ (r : ℝ) * p_max := by
            simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
            calc ∑ j : Fin r, (CA j j).re
                ≤ ∑ _ : Fin r, p_max := Finset.sum_le_sum fun j _ => hp_le j
              _ = (r : ℝ) * p_max := by simp
          nlinarith
      _ = (r : ℝ) * α * p_max * u := by
          rw [← Finset.sum_mul, mul_comm]
  -- Step 3: Add diagonal and off-diagonal bounds
  have hQ_split : (Q * kron CA CB).trace.re =
      (kron (1 : Matrix (Fin r) (Fin r) ℂ) FG * QF_diag *
        kron (1 : Matrix (Fin r) (Fin r) ℂ) FGᴴ * kron CA CB).trace.re +
      (Q_off * kron CA CB).trace.re := by
    dsimp only [Q, Q_off]
    rw [hQF_split, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  rw [hQ_split]
  have hα_prod : (r : ℝ) * α ≤ (d : ℝ)⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_left hα_le (le_of_lt hr_pos)
    have hrne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
    have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
    have hsimp : (r : ℝ) * ((r : ℝ) * (d : ℝ))⁻¹ = (d : ℝ)⁻¹ := by field_simp [hrne, hdne]
    rwa [hsimp] at hmul
  have hdiff : ((d : ℝ)⁻¹ - (r : ℝ) * α) * p_max * u ≥ 0 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hα_prod) hp_nn) hu_nn
  have hdiv : p_max / (d : ℝ) * u = (d : ℝ)⁻¹ * p_max * u := by ring
  linarith

end Lemma1

section ProductExtentLowerBound

/-- **General Harrow–Lowe product-extent lower bound from normalized-HS overlap:**
    If `U` is a bipartite unitary (`‖U‖_HS = 1`) and every product unitary `V ⊗ W` satisfies
    `‖⟨U, V ⊗ W⟩_HS‖ ≤ 1/v` for some `v ≥ √2`, then every finite product-unitary decomposition
    `U = ∑_j c_j V_j ⊗ W_j` satisfies `2‖c‖₁² - ‖c‖₂² ≥ (3/2) v²`. -/
theorem thm_product_extent_lb_of_overlap
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Nonempty α] [Nonempty β]
    (U : Matrix (α × β) (α × β) ℂ) (hU : IsUnitary U)
    (v : ℝ) (hv : Real.sqrt 2 ≤ v)
    (hoverlap : ∀ (V : Matrix α α ℂ) (W : Matrix β β ℂ),
      IsUnitary V → IsUnitary W → ‖hsInner U (kron V W)‖ ≤ v⁻¹)
    {k : ℕ} (c : Fin k → ℂ) (V : Fin k → Matrix α α ℂ) (W : Fin k → Matrix β β ℂ)
    (hVW : ∀ j, IsUnitary (V j) ∧ IsUnitary (W j))
    (hdecomp : U = ∑ j, c j • kron (V j) (W j)) :
    (3 / 2 : ℝ) * v ^ 2 ≤ 2 * (∑ j, ‖c j‖) ^ 2 - ∑ j, ‖c j‖ ^ 2 := by
  have hv_pos : 0 < v := lt_of_lt_of_le (Real.sqrt_pos.mpr zero_lt_two) hv
  have hv2 : 2 ≤ v ^ 2 := by
    have h := mul_self_le_mul_self (Real.sqrt_nonneg 2) hv
    rwa [Real.mul_self_sqrt zero_le_two, ← sq] at h
  have hcard_pos : (0 : ℝ) < (Fintype.card (α × β) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Normalized HS norm of any unitary is 1
  have hhs_unit : ∀ (X : Matrix (α × β) (α × β) ℂ), IsUnitary X → hsInner X X = 1 := by
    intro X hX
    unfold IsUnitary at hX
    dsimp only [hsInner]
    rw [hX, Matrix.trace_one]
    have hne : ((Fintype.card (α × β) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt hcard_pos)
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast hne)
  -- Linearity of hsInner in second argument
  have hhs_sum : ∀ (s : Finset (Fin k)) (f : Fin k → Matrix (α × β) (α × β) ℂ),
      hsInner U (∑ j ∈ s, f j) = ∑ j ∈ s, hsInner U (f j) := by
    intro s f
    simp only [hsInner, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  have hhs_smul : ∀ (z : ℂ) (X : Matrix (α × β) (α × β) ℂ),
      hsInner U (z • X) = z * hsInner U X := by
    intro z X
    simp only [hsInner, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
  -- Set t = ∑ ‖c j‖; prove t ≥ v
  let t : ℝ := ∑ j : Fin k, ‖c j‖
  have ht_ge_v : v ≤ t := by
    have h1 : (1 : ℝ) ≤ t * v⁻¹ := by
      have hU1 : ‖hsInner U U‖ = 1 := by rw [hhs_unit U hU, norm_one]
      have hUeq : hsInner U U = hsInner U (∑ j : Fin k, c j • kron (V j) (W j)) := by
        conv_lhs => rhs; rw [hdecomp]
      rw [← hU1, hUeq, hhs_sum]
      calc ‖∑ j : Fin k, hsInner U (c j • kron (V j) (W j))‖
          ≤ ∑ j : Fin k, ‖hsInner U (c j • kron (V j) (W j))‖ := norm_sum_le _ _
        _ = ∑ j : Fin k, ‖c j‖ * ‖hsInner U (kron (V j) (W j))‖ := by
            refine Finset.sum_congr rfl fun j _ => by rw [hhs_smul, norm_mul]
        _ ≤ ∑ j : Fin k, ‖c j‖ * v⁻¹ :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hoverlap (V j) (W j) (hVW j).1 (hVW j).2) (norm_nonneg _)
        _ = t * v⁻¹ := by rw [← Finset.sum_mul]
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hv_pos)
    rwa [one_mul, inv_mul_cancel_right₀ (ne_of_gt hv_pos)] at hmul
  have hvt_gt1 : 0 < v * t - 1 := by nlinarith
  -- For every term j, ‖c j‖ ≤ v (t² - 1) / (2 (v t - 1))
  have hterm_bound : ∀ j : Fin k, ‖c j‖ ≤ v * (t ^ 2 - 1) / (2 * (v * t - 1)) := by
    intro j
    let a : ℝ := ‖c j‖
    -- Let R = U - c j • (V j ⊗ W j) = ∑_{l ≠ j} c l • (V l ⊗ W l)
    let R : Matrix (α × β) (α × β) ℂ := U - c j • kron (V j) (W j)
    have hR_eq : R = ∑ l ∈ Finset.univ.erase j, c l • kron (V l) (W l) := by
      dsimp only [R]
      rw [hdecomp, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_left]
    -- Upper bound: (hsInner R R).re ≤ (t - a)^2 via triangle inequality on Frobenius norm
    have hhs_nonneg : ∀ X : Matrix (α × β) (α × β) ℂ,
        (hsInner X X).re = (Fintype.card (α × β) : ℝ)⁻¹ * frobNormSq X := by
      intro X
      have hre_mul : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z => by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hcard_c : ((((Fintype.card (α × β) : ℝ)⁻¹ : ℝ) : ℂ)) =
          ((Fintype.card (α × β) : ℝ) : ℂ)⁻¹ := by push_cast; rfl
      dsimp only [hsInner]
      rw [← hcard_c, hre_mul]
      congr 1
      simp only [frobNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [complex_star_mul_self]; norm_cast
    have hR_ub : (hsInner R R).re ≤ (t - a) ^ 2 := by
      -- Use Cauchy-Schwarz: ‖∑ X_l‖_HS ≤ ∑ ‖X_l‖_HS
      -- Equivalently, (hsInner (∑ X_l) (∑ X_l)).re = ∑_{l, l'} Re ⟨X_l, X_l'⟩_HS ≤ ∑_{l, l'} ‖X_l‖_HS ‖X_l'‖_HS = (∑ ‖X_l‖_HS)^2
      have hcs : ∀ X Y : Matrix (α × β) (α × β) ℂ,
          (hsInner X Y).re ≤ Real.sqrt (hsInner X X).re * Real.sqrt (hsInner Y Y).re := by
        intro X Y
        have hsq : ∀ s : ℝ, 0 ≤ (hsInner (X + (s : ℂ) • Y) (X + (s : ℂ) • Y)).re := by
          intro s
          rw [hhs_nonneg]
          exact mul_nonneg (inv_nonneg.mpr (le_of_lt hcard_pos))
            (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg _)
        have hexp : ∀ s : ℝ, (hsInner (X + (s : ℂ) • Y) (X + (s : ℂ) • Y)).re =
            (hsInner X X).re + 2 * s * (hsInner X Y).re + s ^ 2 * (hsInner Y Y).re := by
          intro s
          have h1 : hsInner (X + (s : ℂ) • Y) (X + (s : ℂ) • Y) =
              hsInner X X + (s : ℂ) * (hsInner X Y + hsInner Y X) + (s : ℂ) ^ 2 * hsInner Y Y := by
            simp only [hsInner, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
              Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
            ring
          have hsym : (hsInner Y X).re = (hsInner X Y).re := by
            have hconj : hsInner Y X = star (hsInner X Y) := by
              simp only [hsInner, star_mul, mul_comm, Complex.star_def, map_inv₀, Complex.conj_natCast]
              congr 1
              rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
                Matrix.conjTranspose_conjTranspose]
            rw [hconj, Complex.star_def, Complex.conj_re]
          rw [h1, ← Complex.ofReal_pow]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, hsym]
          ring
        have hX0 : 0 ≤ (hsInner X X).re := by
          rw [hhs_nonneg]; exact mul_nonneg (inv_nonneg.mpr (le_of_lt hcard_pos))
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hY0 : 0 ≤ (hsInner Y Y).re := by
          rw [hhs_nonneg]; exact mul_nonneg (inv_nonneg.mpr (le_of_lt hcard_pos))
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        by_cases hYzero : (hsInner Y Y).re = 0
        · have hlin : ∀ s : ℝ, 0 ≤ (hsInner X X).re + 2 * s * (hsInner X Y).re := by
            intro s; have h := hsq s; rw [hexp, hYzero, mul_zero, add_zero] at h; exact h
          have hXY0 : (hsInner X Y).re = 0 := by
            by_contra hne
            have h := hlin (-((hsInner X X).re + 1) / (2 * (hsInner X Y).re))
            have : 2 * (-((hsInner X X).re + 1) / (2 * (hsInner X Y).re)) * (hsInner X Y).re =
                -((hsInner X X).re + 1) := by field_simp [hne]
            linarith
          rw [hXY0, hYzero, Real.sqrt_zero, mul_zero]
        · have hYpos : 0 < (hsInner Y Y).re := lt_of_le_of_ne hY0 (Ne.symm hYzero)
          have hdisc := hsq (-(hsInner X Y).re / (hsInner Y Y).re)
          rw [hexp] at hdisc
          have hsimp : (hsInner X X).re + 2 * (-(hsInner X Y).re / (hsInner Y Y).re) * (hsInner X Y).re +
              (-(hsInner X Y).re / (hsInner Y Y).re) ^ 2 * (hsInner Y Y).re =
              ((hsInner X X).re * (hsInner Y Y).re - (hsInner X Y).re ^ 2) / (hsInner Y Y).re := by
            field_simp [ne_of_gt hYpos]; ring
          rw [hsimp, div_nonneg_iff] at hdisc
          have hle_sq : (hsInner X Y).re ^ 2 ≤ (hsInner X X).re * (hsInner Y Y).re := by
            rcases hdisc with ⟨h1, _⟩ | ⟨_, h2⟩
            · linarith
            · linarith
          have hsqrt := Real.sqrt_le_sqrt hle_sq
          rw [Real.sqrt_mul hX0] at hsqrt
          exact le_trans (le_abs_self _) (by rwa [Real.sqrt_sq_eq_abs] at hsqrt)
      have hkron_unit : ∀ l : Fin k, IsUnitary (kron (V l) (W l)) := by
        intro l
        unfold IsUnitary at hVW ⊢
        rw [kron_conjTranspose, kron_mul, (hVW l).1, (hVW l).2, kron_one]
      have hterm_norm : ∀ l : Fin k,
          Real.sqrt (hsInner (c l • kron (V l) (W l)) (c l • kron (V l) (W l))).re = ‖c l‖ := by
        intro l
        have h1 : hsInner (c l • kron (V l) (W l)) (c l • kron (V l) (W l)) = (‖c l‖ ^ 2 : ℂ) := by
          simp only [hsInner, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.trace_smul, smul_eq_mul]
          have hu := hhs_unit (kron (V l) (W l)) (hkron_unit l)
          simp only [hsInner] at hu
          calc ((Fintype.card (α × β) : ℝ)⁻¹ : ℂ) * (c l * (star (c l) * ((kron (V l) (W l))ᴴ * kron (V l) (W l)).trace))
              = (star (c l) * c l) * (((Fintype.card (α × β) : ℝ)⁻¹ : ℂ) * ((kron (V l) (W l))ᴴ * kron (V l) (W l)).trace) := by ring
            _ = (‖c l‖ ^ 2 : ℂ) * 1 := by rw [complex_star_mul_self, hu]
            _ = (‖c l‖ ^ 2 : ℂ) := mul_one _
        rw [h1]
        have hre : ((‖c l‖ ^ 2 : ℂ)).re = ‖c l‖ ^ 2 := by norm_cast
        rw [hre, Real.sqrt_sq (norm_nonneg _)]
      rw [hR_eq]
      have hexpR : (hsInner (∑ l ∈ Finset.univ.erase j, c l • kron (V l) (W l))
          (∑ l ∈ Finset.univ.erase j, c l • kron (V l) (W l))).re =
          ∑ l ∈ Finset.univ.erase j, ∑ l' ∈ Finset.univ.erase j,
            (hsInner (c l • kron (V l) (W l)) (c l' • kron (V l') (W l'))).re := by
        simp only [hsInner, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum,
          Matrix.trace_sum, Finset.mul_sum, Complex.re_sum]
        rw [Finset.sum_comm]
      rw [hexpR]
      calc ∑ l ∈ Finset.univ.erase j, ∑ l' ∈ Finset.univ.erase j,
            (hsInner (c l • kron (V l) (W l)) (c l' • kron (V l') (W l'))).re
          ≤ ∑ l ∈ Finset.univ.erase j, ∑ l' ∈ Finset.univ.erase j, ‖c l‖ * ‖c l'‖ := by
            refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun l' _ => ?_
            have h := hcs (c l • kron (V l) (W l)) (c l' • kron (V l') (W l'))
            rwa [hterm_norm l, hterm_norm l'] at h
        _ = (∑ l ∈ Finset.univ.erase j, ‖c l‖) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
        _ = (t - a) ^ 2 := by
            congr 1
            dsimp only [t, a]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_left]
    -- Lower bound: (hsInner R R).re ≥ 1 + a^2 - 2 a / v
    have hR_lb : 1 + a ^ 2 - 2 * a * v⁻¹ ≤ (hsInner R R).re := by
      have hkron_unit : IsUnitary (kron (V j) (W j)) := by
        unfold IsUnitary at hVW ⊢
        rw [kron_conjTranspose, kron_mul, (hVW j).1, (hVW j).2, kron_one]
      have hexp : hsInner R R = hsInner U U + (‖c j‖ ^ 2 : ℂ) -
          c j * hsInner U (kron (V j) (W j)) - star (c j * hsInner U (kron (V j) (W j))) := by
        dsimp only [R]
        have hu := hhs_unit (kron (V j) (W j)) hkron_unit
        have hconj : hsInner (kron (V j) (W j)) U = star (hsInner U (kron (V j) (W j))) := by
          dsimp only [hsInner]
          rw [star_mul, mul_comm (star (Uᴴ * kron (V j) (W j)).trace)]
          have hcard_star : star (((Fintype.card (α × β) : ℝ) : ℂ)⁻¹) =
              ((Fintype.card (α × β) : ℝ) : ℂ)⁻¹ := by
            rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
          rw [hcard_star]
          congr 1
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
        simp only [hsInner, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at hu hconj ⊢
        have h1 : ((Fintype.card (α × β) : ℝ)⁻¹ : ℂ) *
            (star (c j) * (c j * ((kron (V j) (W j))ᴴ * kron (V j) (W j)).trace)) = (‖c j‖ ^ 2 : ℂ) := by
          calc ((Fintype.card (α × β) : ℝ)⁻¹ : ℂ) *
                (star (c j) * (c j * ((kron (V j) (W j))ᴴ * kron (V j) (W j)).trace))
              = (star (c j) * c j) * (((Fintype.card (α × β) : ℝ)⁻¹ : ℂ) *
                  ((kron (V j) (W j))ᴴ * kron (V j) (W j)).trace) := by ring
            _ = (‖c j‖ ^ 2 : ℂ) * 1 := by rw [complex_star_mul_self, hu]
            _ = (‖c j‖ ^ 2 : ℂ) := mul_one _
        have h2 : ((Fintype.card (α × β) : ℝ)⁻¹ : ℂ) * (star (c j) * ((kron (V j) (W j))ᴴ * U).trace) =
            star (c j * (((Fintype.card (α × β) : ℝ)⁻¹ : ℂ) * (Uᴴ * kron (V j) (W j)).trace)) := by
          rw [star_mul, mul_comm (star _) (star (c j)), ← hconj]; ring
        linear_combination h1 - h2
      rw [hexp, hhs_unit U hU]
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.star_def, Complex.conj_re]
      have hre_norm : ((‖c j‖ ^ 2 : ℂ)).re = a ^ 2 := by norm_cast
      rw [hre_norm]
      have hre_le : (c j * hsInner U (kron (V j) (W j))).re ≤ a * v⁻¹ := by
        calc (c j * hsInner U (kron (V j) (W j))).re
            ≤ ‖c j * hsInner U (kron (V j) (W j))‖ := Complex.re_le_norm _
          _ = a * ‖hsInner U (kron (V j) (W j))‖ := norm_mul _ _
          _ ≤ a * v⁻¹ := mul_le_mul_of_nonneg_left (hoverlap (V j) (W j) (hVW j).1 (hVW j).2) (norm_nonneg _)
      linarith
    have hineq : 1 + a ^ 2 - 2 * a * v⁻¹ ≤ (t - a) ^ 2 := le_trans hR_lb hR_ub
    have hmul : 2 * (v * t - 1) * a ≤ v * (t ^ 2 - 1) := by
      have h1 : 2 * (t - v⁻¹) * a ≤ t ^ 2 - 1 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hv_pos)
      have hvne : v ≠ 0 := ne_of_gt hv_pos
      have h3 : v * (2 * (t - v⁻¹) * a) = 2 * (v * t - 1) * a := by field_simp [hvne]
      linarith
    exact (le_div_iff₀ (by linarith : 0 < 2 * (v * t - 1))).mpr (by linarith)
  -- Sum ‖c j‖^2 ≤ (max ‖c j‖) * t ≤ v t (t^2 - 1) / (2 (v t - 1))
  have hl2_le : ∑ j : Fin k, ‖c j‖ ^ 2 ≤ v * t * (t ^ 2 - 1) / (2 * (v * t - 1)) := by
    calc ∑ j : Fin k, ‖c j‖ ^ 2
        = ∑ j : Fin k, ‖c j‖ * ‖c j‖ := Finset.sum_congr rfl fun j _ => sq _
      _ ≤ ∑ j : Fin k, (v * (t ^ 2 - 1) / (2 * (v * t - 1))) * ‖c j‖ :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hterm_bound j) (norm_nonneg _)
      _ = v * t * (t ^ 2 - 1) / (2 * (v * t - 1)) := by rw [← Finset.mul_sum]; ring
  -- Final exact algebraic inequality: 2 t^2 - v t (t^2 - 1) / (2 (v t - 1)) - (3/2) v^2 ≥ 0
  have hfinal : (3 / 2 : ℝ) * v ^ 2 ≤ 2 * t ^ 2 - v * t * (t ^ 2 - 1) / (2 * (v * t - 1)) := by
    have hdenom : 0 < 2 * (v * t - 1) := by linarith
    have halg : 2 * t ^ 2 - v * t * (t ^ 2 - 1) / (2 * (v * t - 1)) - (3 / 2 : ℝ) * v ^ 2 =
        (t - v) / 2 * (3 * (t + v) - t / (v * t - 1)) := by
      apply mul_left_cancel₀ (ne_of_gt hdenom)
      have hne1 : v * t - 1 ≠ 0 := ne_of_gt hvt_gt1
      field_simp [hne1]
      ring
    have hvt_half : (1 / 2 : ℝ) * (v * t) ≤ v * t - 1 := by nlinarith
    have hfrac : t / (v * t - 1) ≤ 2 / v := by
      rw [div_le_div_iff₀ hvt_gt1 hv_pos]
      linarith
    have hbrack : 0 ≤ 3 * (t + v) - t / (v * t - 1) := by
      have h2v : 2 / v ≤ v := by
        rw [div_le_iff₀ hv_pos]; nlinarith
      linarith
    have hprod : 0 ≤ (t - v) / 2 * (3 * (t + v) - t / (v * t - 1)) :=
      mul_nonneg (by linarith) hbrack
    linarith
  linarith

end ProductExtentLowerBound

section Theorem3

/-- Primitive cube root of unity `ω₃ = exp(2πi/3)`. -/
noncomputable def omega3 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

lemma omega3_pow_three : omega3 ^ 3 = 1 := by
  dsimp only [omega3]
  rw [← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma omega3_ne_one : omega3 ≠ 1 := by
  intro h
  dsimp only [omega3] at h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨n, hn⟩
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul := congr_arg (fun z => z * 3) hn
  have hfact : 2 * Real.pi * Complex.I * (1 : ℂ) = 2 * Real.pi * Complex.I * ((n : ℂ) * 3) := by
    linear_combination hmul
  have h1 : (1 : ℂ) = ((3 * n : ℤ) : ℂ) := by
    push_cast; linear_combination mul_left_cancel₀ h2piI hfact
  have hint : (1 : ℤ) = 3 * n := Int.cast_injective h1
  omega

lemma omega3_sum : 1 + omega3 + omega3 ^ 2 = 0 := by
  have hfac : (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = 0 := by
    linear_combination omega3_pow_three
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr omega3_ne_one)

lemma omega3_star : star omega3 = omega3 ^ 2 := by
  have hunit : omega3 * star omega3 = 1 := by
    dsimp only [omega3]
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have h0 : 2 * Real.pi * Complex.I / 3 + (starRingEnd ℂ) (2 * Real.pi * Complex.I / 3) = 0 := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [h0, Complex.exp_zero]
  have hne : omega3 ≠ 0 := by dsimp only [omega3]; exact Complex.exp_ne_zero _
  apply mul_left_cancel₀ hne
  rw [hunit]
  linear_combination omega3_pow_three.symm

lemma omega3_sq : omega3 ^ 2 = -1 - omega3 := by linear_combination omega3_sum
lemma omega3_pow_four : omega3 ^ 4 = omega3 := by
  calc omega3 ^ 4 = omega3 ^ 3 * omega3 := by ring
    _ = 1 * omega3 := by rw [omega3_pow_three]
    _ = omega3 := one_mul _
lemma omega3_pow_five : omega3 ^ 5 = -1 - omega3 := by
  calc omega3 ^ 5 = omega3 ^ 3 * omega3 ^ 2 := by ring
    _ = 1 * (-1 - omega3) := by rw [omega3_pow_three, omega3_sq]
    _ = -1 - omega3 := one_mul _
lemma omega3_pow_six : omega3 ^ 6 = 1 := by
  calc omega3 ^ 6 = (omega3 ^ 3) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [omega3_pow_three]
    _ = 1 := one_pow 2
lemma omega3_pow_seven : omega3 ^ 7 = omega3 := by
  calc omega3 ^ 7 = omega3 ^ 6 * omega3 := by ring
    _ = 1 * omega3 := by rw [omega3_pow_six]
    _ = omega3 := one_mul _
lemma omega3_pow_eight : omega3 ^ 8 = -1 - omega3 := by
  calc omega3 ^ 8 = omega3 ^ 6 * omega3 ^ 2 := by ring
    _ = 1 * (-1 - omega3) := by rw [omega3_pow_six, omega3_sq]
    _ = -1 - omega3 := one_mul _

private lemma omega3_pow_mod (n : ℕ) :
    omega3 ^ n = if n % 3 = 0 then 1 else if n % 3 = 1 then omega3 else -1 - omega3 := by
  have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, omega3_pow_three, one_pow, one_mul]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  interval_cases (n % 3)
  · simp
  · simp
  · simp [omega3_sq]

private lemma omega3_conj : (starRingEnd ℂ) omega3 = -1 - omega3 := by
  rw [← Complex.star_def, omega3_star, omega3_sq]

private lemma cz3_recon_scalar (ai ai' : Fin 2) (bi bi' : Fin 3) :
    (if ai = 0 then (1 : ℂ) else omega3 ^ bi.val) *
      star (if ai' = 0 then (1 : ℂ) else omega3 ^ bi'.val) =
    (2 : ℂ)⁻¹ *
      ((if ai = 0 then 1 else 0) * star (if ai' = 0 then 1 else 0) -
       (if ai = 1 then 1 else 0) * star (if ai' = 1 then 1 else 0)) *
      (1 * star 1 - omega3 ^ bi.val * star (omega3 ^ bi'.val)) +
    ∑ k : Fin 3, (3 / 16 : ℂ) *
      ((if ai = 0 then 1 else omega3 ^ (2 * k.val)) *
        star (if ai' = 0 then 1 else omega3 ^ (2 * k.val))) *
      (((2 / 3 : ℂ) + (2 / 3 : ℂ) * omega3 ^ (bi.val + k.val) -
          (1 / 3 : ℂ) * omega3 ^ (2 * (bi.val + k.val))) *
        star ((2 / 3 : ℂ) + (2 / 3 : ℂ) * omega3 ^ (bi'.val + k.val) -
          (1 / 3 : ℂ) * omega3 ^ (2 * (bi'.val + k.val)))) +
    ∑ k : Fin 3, (25 / 48 : ℂ) *
      ((if ai = 0 then 1 else -omega3 ^ (2 * k.val)) *
        star (if ai' = 0 then 1 else -omega3 ^ (2 * k.val))) *
      ((8 / 25 : ℂ) * ((1 - omega3 ^ (bi.val + k.val)) * star (1 - omega3 ^ (bi'.val + k.val))) -
       (4 / 25 : ℂ) * ((1 + omega3 ^ (bi.val + k.val) + (2 : ℂ)⁻¹ * omega3 ^ (2 * (bi.val + k.val))) *
         star (1 + omega3 ^ (bi'.val + k.val) + (2 : ℂ)⁻¹ * omega3 ^ (2 * (bi'.val + k.val))))) := by
  fin_cases ai <;> fin_cases ai' <;> fin_cases bi <;> fin_cases bi' <;>
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte, zero_add, add_zero, mul_zero, mul_one,
      pow_zero, pow_one, omega3_pow_mod, Complex.star_def, map_one, map_zero, map_neg, map_add,
      map_sub, map_mul, map_div₀, map_inv₀, map_pow, map_ofNat] <;>
    norm_num <;> simp only [omega3_conj] <;> ring_nf <;>
    simp only [omega3_sq, omega3_pow_three, omega3_pow_four] <;> ring

lemma czGate_three_entry (a : Fin 2) (b : Fin 3) :
    czGate 3 (a, b) (a, b) = if a = 0 then 1 else omega3 ^ b.val := by
  simp only [czGate, diagUnitary, Matrix.diagonal_apply_eq]
  split_ifs
  · rfl
  · dsimp only [omega3]
    rw [← Complex.exp_nat_mul]
    congr 1; ring

/-- Helper: Choi matrix of a diagonal operator `diag d` vanishes off the diagonal subspace. -/
lemma krausChoi_diagonal_apply {ι : Type*} [DecidableEq ι] (d : ι → ℂ) (i o i' o' : ι) :
    krausChoi (Matrix.diagonal d) (i, o) (i', o') =
      if i = o ∧ i' = o' then d i * star (d i') else 0 := by
  simp only [krausChoi, ketbra, vecOuter, krausVec, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h1 : o = i <;> by_cases h2 : o' = i'
  · subst h1; subst h2; simp
  · subst h1; simp [h2, Ne.symm h2]
  · subst h2; simp [h1, Ne.symm h1]
  · simp [h1, Ne.symm h1]

/-- **Theorem 3 (Upper bound):** The explicit 7-instrument pure-LO protocol reconstructs `CZ_3` at
    total `ℓ₁` cost `1 + 3*(3/16) + 3*(25/48) = 25/8`, proving `γ_LO(CZ_3) ≤ 25/8`. -/
theorem thm_cz3_gammaLO_le : gammaLO (czGate 3) ≤ 25 / 8 := by
  -- Define the 7 diagonal local instruments
  -- Family 1: M1 (weight 1)
  let P0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun a => if a = 0 then 1 else 0
  let P1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun a => if a = 1 then 1 else 0
  let I3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun _ => (1 : ℂ)
  let Z3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun b => omega3 ^ b.val
  let M1 : Matrix ((Fin 2 × Fin 2) × (Fin 3 × Fin 3)) ((Fin 2 × Fin 2) × (Fin 3 × Fin 3)) ℂ :=
    ((2 : ℂ)⁻¹) • kron (krausChoi P0 - krausChoi P1) (krausChoi I3 - krausChoi Z3)
  have hM1 : IsSignedLO M1 := by
    let c2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    have hc2_sq : c2 * star c2 = (2 : ℂ)⁻¹ := by
      dsimp only [c2]
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt zero_le_two]
      push_cast; rfl
    refine ⟨2, 2, ![krausChoi P0, krausChoi P1],
      ![krausChoi (c2 • I3), krausChoi (c2 • Z3)],
      fun x y => if x = y then 1 else -1,
      fun x => by fin_cases x <;> exact krausChoi_posSemidef _, ?_,
      fun y => by fin_cases y <;> exact krausChoi_posSemidef _, ?_,
      fun x y => by fin_cases x <;> fin_cases y <;> norm_num, ?_⟩
    · rw [partialTraceOut_sum, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, partialTraceOut_krausChoi]
      ext a a'
      fin_cases a <;> fin_cases a' <;>
        simp [P0, P1, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    · rw [partialTraceOut_sum, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, krausChoi_smul, hc2_sq]
      ext b b'
      have hZ : (Z3ᴴ * Z3) = 1 := by
        ext x y
        fin_cases x <;> fin_cases y <;>
          simp [Z3, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
            omega3_conj, omega3_pow_mod] <;> ring_nf <;> simp only [omega3_sq] <;> ring
      have hI : (I3ᴴ * I3) = 1 := by
        have hI1 : I3 = 1 := by ext x y; simp [I3, Matrix.diagonal_apply, Matrix.one_apply]
        rw [hI1, Matrix.conjTranspose_one, Matrix.one_mul]
      have hpt : ∀ K : Matrix (Fin 3) (Fin 3) ℂ, partialTraceOut ((2 : ℂ)⁻¹ • krausChoi K) =
          (2 : ℂ)⁻¹ • (Kᴴ * K)ᵀ := by
        intro K; ext x y
        simp only [partialTraceOut, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
          ← Finset.mul_sum]
        have := congr_fun (congr_fun (partialTraceOut_krausChoi K) x) y
        simpa [partialTraceOut] using congr_arg (fun z => (2 : ℂ)⁻¹ * z) this
      rw [hpt I3, hpt Z3, hI, hZ, Matrix.transpose_one]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    · ext ⟨⟨ai, ao⟩, ⟨bi, bo⟩⟩ ⟨⟨ai', ao'⟩, ⟨bi', bo'⟩⟩
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        krausChoi_smul, hc2_sq, M1, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        kron, Matrix.of_apply, smul_eq_mul]
      norm_num; ring
  -- Family 2: M2 k (k ∈ Fin 3, weight 3/16 each)
  let SA : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
    Matrix.diagonal fun a => if a = 0 then 1 else omega3 ^ (2 * k.val)
  let W0 : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun k =>
    Matrix.diagonal fun b =>
      (2 / 3 : ℂ) + (2 / 3 : ℂ) * omega3 ^ (b.val + k.val) - (1 / 3 : ℂ) * omega3 ^ (2 * (b.val + k.val))
  let M2 : Fin 3 → Matrix ((Fin 2 × Fin 2) × (Fin 3 × Fin 3)) ((Fin 2 × Fin 2) × (Fin 3 × Fin 3)) ℂ :=
    fun k => kron (krausChoi (SA k)) (krausChoi (W0 k))
  have hM2 : ∀ k : Fin 3, IsSignedLO (M2 k) := by
    intro k
    refine ⟨1, 1, fun _ => krausChoi (SA k), fun _ => krausChoi (W0 k), fun _ _ => 1,
      fun _ => krausChoi_posSemidef _, ?_, fun _ => krausChoi_posSemidef _, ?_,
      fun _ _ => by norm_num, by simp [M2]⟩
    · rw [Fintype.sum_unique, partialTraceOut_krausChoi]
      have hU : (SA k)ᴴ * SA k = 1 := by
        ext a a'
        fin_cases a <;> fin_cases a' <;> fin_cases k <;>
          simp [SA, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
            omega3_conj, omega3_pow_mod] <;> ring_nf <;> simp only [omega3_sq] <;> ring
      rw [hU, Matrix.transpose_one]
    · rw [Fintype.sum_unique, partialTraceOut_krausChoi]
      have hU : (W0 k)ᴴ * W0 k = 1 := by
        ext b b'
        fin_cases b <;> fin_cases b' <;> fin_cases k <;>
          simp [W0, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
            map_sub, map_add, map_mul, map_pow, map_div₀, map_ofNat, omega3_conj,
            omega3_pow_mod] <;> ring_nf <;> simp only [omega3_sq] <;> ring
      rw [hU, Matrix.transpose_one]
  -- Family 3: M3 k (k ∈ Fin 3, weight 25/48 each)
  let SAZ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
    Matrix.diagonal fun a => if a = 0 then 1 else -omega3 ^ (2 * k.val)
  let Kp : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun k =>
    (((Real.sqrt (8 / 25 : ℝ) : ℝ) : ℂ)) •
      Matrix.diagonal fun b => 1 - omega3 ^ (b.val + k.val)
  let Km : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun k =>
    (((Real.sqrt (4 / 25 : ℝ) : ℝ) : ℂ)) •
      Matrix.diagonal fun b => 1 + omega3 ^ (b.val + k.val) + (2 : ℂ)⁻¹ * omega3 ^ (2 * (b.val + k.val))
  let M3 : Fin 3 → Matrix ((Fin 2 × Fin 2) × (Fin 3 × Fin 3)) ((Fin 2 × Fin 2) × (Fin 3 × Fin 3)) ℂ :=
    fun k => kron (krausChoi (SAZ k)) (krausChoi (Kp k) - krausChoi (Km k))
  have hM3 : ∀ k : Fin 3, IsSignedLO (M3 k) := by
    intro k
    refine ⟨1, 2, fun _ => krausChoi (SAZ k), ![krausChoi (Kp k), krausChoi (Km k)],
      fun _ y => if y = 0 then 1 else -1,
      fun _ => krausChoi_posSemidef _, ?_,
      fun y => by fin_cases y <;> exact krausChoi_posSemidef _, ?_,
      fun _ y => by fin_cases y <;> norm_num, ?_⟩
    · rw [Fintype.sum_unique, partialTraceOut_krausChoi]
      have hU : (SAZ k)ᴴ * SAZ k = 1 := by
        ext a a'
        fin_cases a <;> fin_cases a' <;> fin_cases k <;>
          simp [SAZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
            omega3_conj, omega3_pow_mod] <;> ring_nf <;> simp only [omega3_sq] <;> ring
      rw [hU, Matrix.transpose_one]
    · rw [partialTraceOut_sum, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        partialTraceOut_krausChoi, ← Matrix.transpose_add]
      have htp : (Kp k)ᴴ * Kp k + (Km k)ᴴ * Km k = 1 := by
        have hsq8 : star (((Real.sqrt (8 / 25 : ℝ) : ℝ) : ℂ)) * (((Real.sqrt (8 / 25 : ℝ) : ℝ) : ℂ)) =
            (8 / 25 : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (by norm_num)]
          push_cast; rfl
        have hsq4 : star (((Real.sqrt (4 / 25 : ℝ) : ℝ) : ℂ)) * (((Real.sqrt (4 / 25 : ℝ) : ℝ) : ℂ)) =
            (4 / 25 : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (by norm_num)]
          push_cast; rfl
        dsimp only [Kp, Km]
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, hsq8, hsq4]
        ext b b'
        fin_cases b <;> fin_cases b' <;> fin_cases k <;>
          simp [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.diagonal_apply, map_sub, map_add, map_mul, map_pow, map_inv₀, map_ofNat,
            omega3_conj, omega3_pow_mod] <;> ring_nf <;> simp only [omega3_sq] <;> ring
      rw [htp, Matrix.transpose_one]
    · ext ⟨⟨ai, ao⟩, ⟨bi, bo⟩⟩ ⟨⟨ai', ao'⟩, ⟨bi', bo'⟩⟩
      simp only [Fintype.sum_unique, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        M3, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, kron, Matrix.of_apply,
        smul_eq_mul]
      norm_num; ring
  -- Reconstruct choiMat (czGate 3) = M1 + ∑ k, (3/16) • M2 k + ∑ k, (25/48) • M3 k
  have hrecon : choiMat (czGate 3) =
      (1 : ℂ) • M1 + ∑ k : Fin 3, ((3 / 16 : ℝ) : ℂ) • M2 k +
        ∑ k : Fin 3, ((25 / 48 : ℝ) : ℂ) • M3 k := by
    have hsq8 : (((Real.sqrt (8 / 25 : ℝ) : ℝ) : ℂ)) * star (((Real.sqrt (8 / 25 : ℝ) : ℝ) : ℂ)) =
        (8 / 25 : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
    have hsq4 : (((Real.sqrt (4 / 25 : ℝ) : ℝ) : ℂ)) * star (((Real.sqrt (4 / 25 : ℝ) : ℝ) : ℂ)) =
        (4 / 25 : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
    ext ⟨⟨ai, ao⟩, ⟨bi, bo⟩⟩ ⟨⟨ai', ao'⟩, ⟨bi', bo'⟩⟩
    by_cases hdiag : ai = ao ∧ bi = bo ∧ ai' = ao' ∧ bi' = bo'
    · rcases hdiag with ⟨rfl, rfl, rfl, rfl⟩
      simp only [choiMat, ketbra, vecOuter, choiVec, czGate_three_entry, M1, M2, M3,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, kron,
        Matrix.of_apply, smul_eq_mul, one_mul, Kp, Km,
        krausChoi_smul, hsq8, hsq4, P0, P1, I3, Z3, SA, W0, SAZ, krausChoi_diagonal_apply,
        and_self, ↓reduceIte]
      have hsc := cz3_recon_scalar ai ai' bi bi'
      rw [hsc]
      have h1 : (2 : ℂ)⁻¹ *
          ((if ai = 0 then (1 : ℂ) else 0) * star (if ai' = 0 then 1 else 0) -
           (if ai = 1 then 1 else 0) * star (if ai' = 1 then 1 else 0)) *
          (1 * star 1 - omega3 ^ bi.val * star (omega3 ^ bi'.val)) =
          (2 : ℂ)⁻¹ *
          (((if ai = 0 then 1 else 0) * star (if ai' = 0 then 1 else 0) -
            (if ai = 1 then 1 else 0) * star (if ai' = 1 then 1 else 0)) *
           (1 * star 1 - omega3 ^ bi.val * star (omega3 ^ bi'.val))) := by ring
      have h2 : ∑ k : Fin 3, (3 / 16 : ℂ) *
            ((if ai = 0 then 1 else omega3 ^ (2 * k.val)) *
              star (if ai' = 0 then 1 else omega3 ^ (2 * k.val))) *
            (((2 / 3 : ℂ) + (2 / 3 : ℂ) * omega3 ^ (bi.val + k.val) -
                (1 / 3 : ℂ) * omega3 ^ (2 * (bi.val + k.val))) *
              star ((2 / 3 : ℂ) + (2 / 3 : ℂ) * omega3 ^ (bi'.val + k.val) -
                (1 / 3 : ℂ) * omega3 ^ (2 * (bi'.val + k.val)))) =
          ∑ k : Fin 3, (((3 / 16 : ℝ) : ℂ) *
            (((if ai = 0 then 1 else omega3 ^ (2 * k.val)) *
              star (if ai' = 0 then 1 else omega3 ^ (2 * k.val))) *
             (((2 / 3 : ℂ) + (2 / 3 : ℂ) * omega3 ^ (bi.val + k.val) -
                (1 / 3 : ℂ) * omega3 ^ (2 * (bi.val + k.val))) *
              star ((2 / 3 : ℂ) + (2 / 3 : ℂ) * omega3 ^ (bi'.val + k.val) -
                (1 / 3 : ℂ) * omega3 ^ (2 * (bi'.val + k.val)))))) := by
        refine Finset.sum_congr rfl fun k _ => by push_cast; ring
      have h3 : ∑ k : Fin 3, (25 / 48 : ℂ) *
            ((if ai = 0 then 1 else -omega3 ^ (2 * k.val)) *
              star (if ai' = 0 then 1 else -omega3 ^ (2 * k.val))) *
            ((8 / 25 : ℂ) * ((1 - omega3 ^ (bi.val + k.val)) * star (1 - omega3 ^ (bi'.val + k.val))) -
             (4 / 25 : ℂ) * ((1 + omega3 ^ (bi.val + k.val) + (2 : ℂ)⁻¹ * omega3 ^ (2 * (bi.val + k.val))) *
               star (1 + omega3 ^ (bi'.val + k.val) + (2 : ℂ)⁻¹ * omega3 ^ (2 * (bi'.val + k.val))))) =
          ∑ k : Fin 3, (((25 / 48 : ℝ) : ℂ) *
            (((if ai = 0 then 1 else -omega3 ^ (2 * k.val)) *
              star (if ai' = 0 then 1 else -omega3 ^ (2 * k.val))) *
             ((8 / 25 : ℂ) * ((1 - omega3 ^ (bi.val + k.val)) * star (1 - omega3 ^ (bi'.val + k.val))) -
              (4 / 25 : ℂ) * ((1 + omega3 ^ (bi.val + k.val) + (2 : ℂ)⁻¹ * omega3 ^ (2 * (bi.val + k.val))) *
                star (1 + omega3 ^ (bi'.val + k.val) + (2 : ℂ)⁻¹ * omega3 ^ (2 * (bi'.val + k.val))))))) := by
        refine Finset.sum_congr rfl fun k _ => by push_cast; ring
      rw [h1, h2, h3, one_mul]
    · -- Off the diagonal subspace, both sides are 0
      have hLHS : choiMat (czGate 3) ((ai, ao), (bi, bo)) ((ai', ao'), (bi', bo')) = 0 := by
        simp only [choiMat, ketbra, vecOuter, choiVec, czGate, diagUnitary, Matrix.of_apply,
          Matrix.diagonal_apply]
        by_cases h1 : (ao, bo) = (ai, bi)
        · have ha : ao = ai := congr_arg Prod.fst h1
          have hb : bo = bi := congr_arg Prod.snd h1
          have h2 : (ao', bo') ≠ (ai', bi') := by
            intro h2
            exact hdiag ⟨ha.symm, hb.symm, (congr_arg Prod.fst h2).symm, (congr_arg Prod.snd h2).symm⟩
          simp [h2]
        · simp [h1]
      rw [hLHS]
      simp only [M1, M2, M3, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
        kron, Matrix.of_apply, smul_eq_mul, Kp, Km, krausChoi_smul, P0, P1, I3, Z3, SA, W0, SAZ,
        krausChoi_diagonal_apply]
      by_cases ha : ai = ao ∧ ai' = ao'
      · have hb : ¬ (bi = bo ∧ bi' = bo') := fun hb => hdiag ⟨ha.1, hb.1, ha.2, hb.2⟩
        simp [hb]
      · simp [ha]
  -- Apply gammaOp_le_of_decomp with 7 instruments
  let a7 : Fin 7 → ℝ := ![1, 3/16, 3/16, 3/16, 25/48, 25/48, 25/48]
  let M7 : Fin 7 → Matrix ((Fin 2 × Fin 2) × (Fin 3 × Fin 3)) ((Fin 2 × Fin 2) × (Fin 3 × Fin 3)) ℂ :=
    ![M1, M2 0, M2 1, M2 2, M3 0, M3 1, M3 2]
  have hle := gammaOp_le_of_decomp
    (F := IsSignedLO) (J := choiMat (czGate 3)) (k := 7) a7 M7
    (fun i => by fin_cases i <;> simp [M7, hM1, hM2, hM3])
    (by
      rw [hrecon]
      simp only [Fin.sum_univ_seven, Fin.sum_univ_three, a7, M7, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, add_assoc]
      norm_num)
  calc gammaLO (czGate 3)
      ≤ ∑ i : Fin 7, |a7 i| := hle
    _ = 25 / 8 := by
        simp only [Fin.sum_univ_seven, a7, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        norm_num

/-- Conjugation by `I_A ⊗ F` commutes with partial transposition `T_A`. -/
lemma partialTransposeA_conj_kron_one {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (F : Matrix β β ℂ) (M : Matrix (α × β) (α × β) ℂ) :
    partialTransposeA (kron (1 : Matrix α α ℂ) F * M * kron (1 : Matrix α α ℂ) Fᴴ) =
      kron (1 : Matrix α α ℂ) F * partialTransposeA M * kron (1 : Matrix α α ℂ) Fᴴ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [partialTransposeA, Matrix.mul_apply, kron, Matrix.of_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  have hL : ∀ (x y : α),
      (∑ k : α, ∑ c : β,
        (∑ j : α, ∑ d : β, (if x = j then (1 : ℂ) else 0) * F b d * M (j, d) (k, c)) *
        ((if k = y then (1 : ℂ) else 0) * star (F b' c))) =
      ∑ c : β, (∑ d : β, F b d * M (x, d) (y, c)) * star (F b' c) := by
    intro x y
    rw [Finset.sum_eq_single y]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro j _ hj; refine Finset.sum_eq_zero fun d _ => by simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ x) h
    · intro k _ hk; refine Finset.sum_eq_zero fun c _ => by simp [hk]
    · intro h; exact absurd (Finset.mem_univ y) h
  rw [hL a' a]
  rw [Finset.sum_eq_single a']
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hj; refine Finset.sum_eq_zero fun d _ => by simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro k _ hk; refine Finset.sum_eq_zero fun c _ => by simp [hk]
  · intro h; exact absurd (Finset.mem_univ a') h

/-- Helper: every controlled unitary `U = ∑_j P_j ⊗ V_j` admits a finite `LO` decomposition
    (using independent single-pair projective instruments on `A` and `B`). -/
lemma exists_lo_decomp_of_controlled
    {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : ι → Matrix α α ℂ) (V : ι → Matrix β β ℂ)
    (hP : IsOrthogonalProjectors P) (hV : ∀ j, IsUnitary (V j)) :
    ∃ (k : ℕ) (a : Fin k → ℝ)
      (M : Fin k → Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
      (∀ i, IsSignedLO (M i)) ∧ choiMat (controlledUnitary P V) = ∑ i, (a i : ℂ) • M i := by
  let OP : ι → ι → Matrix (α × α) (α × α) ℂ := fun j k => vecOuter (krausVec (P j)) (krausVec (P k))
  let OV : ι → ι → Matrix (β × β) (β × β) ℂ := fun j k => vecOuter (krausVec (V j)) (krausVec (V k))
  -- Diagonal terms: for each j, kron (krausChoi (P j)) (krausChoi (V j)) ∈ IsSignedLO
  have hdiag : ∀ j : ι, IsSignedLO (kron (OP j j) (OV j j)) := by
    intro j
    let Qj : Matrix α α ℂ := 1 - P j
    refine ⟨2, 1, ![krausChoi (P j), krausChoi Qj], fun _ => krausChoi (V j),
      fun x _ => if x = 0 then 1 else 0,
      fun x => by fin_cases x <;> exact krausChoi_posSemidef _, ?_,
      fun _ => krausChoi_posSemidef _, ?_,
      fun x _ => by fin_cases x <;> norm_num, ?_⟩
    · rw [partialTraceOut_sum, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        partialTraceOut_krausChoi, ← Matrix.transpose_add]
      have h1 : (P j)ᴴ * P j + Qjᴴ * Qj = 1 := by
        dsimp only [Qj]
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_sub, (hP.1 j).eq, hP.2.1 j j]
        simp only [Matrix.one_mul, Matrix.mul_one, ↓reduceIte]; abel
      rw [h1, Matrix.transpose_one]
    · rw [Fintype.sum_unique, partialTraceOut_krausChoi, hV j, Matrix.transpose_one]
    · simp [Fin.sum_univ_two, OP, OV, krausChoi, ketbra]
  -- Off-diagonal real & imag terms for j ≠ k
  let c2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hc2_sq : c2 * star c2 = (2 : ℂ)⁻¹ := by
    dsimp only [c2]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt zero_le_two]
    push_cast; rfl
  have hoff_re : ∀ j k : ι, j ≠ k →
      IsSignedLO ((2 : ℂ)⁻¹ • kron (OP j k + OP k j) (OV j k + OV k j)) := by
    intro j k hjk
    let Qjk : Matrix α α ℂ := 1 - P j - P k
    refine ⟨3, 2,
      ![krausChoi (c2 • (P j + P k)), krausChoi (c2 • (P j - P k)), krausChoi Qjk],
      ![krausChoi ((2 : ℂ)⁻¹ • (V j + V k)), krausChoi ((2 : ℂ)⁻¹ • (V j - V k))],
      fun x y => if x = 0 then (if y = 0 then 1 else -1) else if x = 1 then (if y = 0 then -1 else 1) else 0,
      fun x => by fin_cases x <;> exact krausChoi_posSemidef _, ?_,
      fun y => by fin_cases y <;> exact krausChoi_posSemidef _, ?_,
      fun x y => by fin_cases x <;> fin_cases y <;> norm_num, ?_⟩
    · rw [partialTraceOut_sum, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        partialTraceOut_krausChoi, ← Matrix.transpose_add]
      have h1 : (c2 • (P j + P k))ᴴ * (c2 • (P j + P k)) +
          (c2 • (P j - P k))ᴴ * (c2 • (P j - P k)) + Qjkᴴ * Qjk = 1 := by
        have hsum : (c2 • (P j + P k))ᴴ * (c2 • (P j + P k)) +
            (c2 • (P j - P k))ᴴ * (c2 • (P j - P k)) = P j + P k := by
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_comm (star c2) c2, hc2_sq]
          rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.add_mul, Matrix.sub_mul,
            Matrix.mul_add, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub,
            (hP.1 j).eq, (hP.1 k).eq, hP.2.1 j j, hP.2.1 k k, hP.2.1 j k, hP.2.1 k j]
          simp only [↓reduceIte, hjk, Ne.symm hjk, add_zero, zero_add, sub_zero, zero_sub, sub_neg_eq_add]
          ext a a'; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        have hQ : Qjkᴴ * Qjk = 1 - P j - P k := by
          dsimp only [Qjk]
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
            Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub,
            Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub,
            (hP.1 j).eq, (hP.1 k).eq, hP.2.1 j j, hP.2.1 k k, hP.2.1 j k, hP.2.1 k j]
          simp only [Matrix.one_mul, Matrix.mul_one, ↓reduceIte, hjk, Ne.symm hjk, sub_zero, zero_sub]; abel
        rw [hsum, hQ]; abel
      rw [h1, Matrix.transpose_one]
    · rw [partialTraceOut_sum, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        partialTraceOut_krausChoi, ← Matrix.transpose_add]
      have hB : ((2 : ℂ)⁻¹ • (V j + V k))ᴴ * ((2 : ℂ)⁻¹ • (V j + V k)) +
          ((2 : ℂ)⁻¹ • (V j - V k))ᴴ * ((2 : ℂ)⁻¹ • (V j - V k)) = 1 := by
        have hsum : ((2 : ℂ)⁻¹ • (V j + V k))ᴴ * ((2 : ℂ)⁻¹ • (V j + V k)) +
            ((2 : ℂ)⁻¹ • (V j - V k))ᴴ * ((2 : ℂ)⁻¹ • (V j - V k)) =
            (2 : ℂ)⁻¹ • ((V j)ᴴ * V j + (V k)ᴴ * V k) := by
          ext b b'
          simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
            Matrix.mul_sub, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            star_inv₀, star_ofNat]
          ring
        unfold IsUnitary at hV
        rw [hsum, hV j, hV k]
        ext b b'; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
      rw [hB, Matrix.transpose_one]
    · ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.add_apply, Matrix.smul_apply, kron, Matrix.of_apply, smul_eq_mul,
        sub_eq_add_neg, krausChoi_smul, hc2_sq]
      have hsub1 : P j + -P k = P j + (-1 : ℂ) • P k := by simp
      have hsub2 : V j + -V k = V j + (-1 : ℂ) • V k := by simp
      have hadd1 : P j + P k = P j + (1 : ℂ) • P k := by simp
      have hadd2 : V j + V k = V j + (1 : ℂ) • V k := by simp
      rw [hsub1, hsub2, hadd1, hadd2]
      simp only [krausChoi_add_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        star_one, star_neg, star_inv₀, star_ofNat, OP, OV]
      norm_num; ring
  have hoff_im : ∀ j k : ι, j ≠ k →
      IsSignedLO ((2 : ℂ)⁻¹ • kron (OP j k - OP k j) (OV j k - OV k j)) := by
    intro j k hjk
    let Qjk : Matrix α α ℂ := 1 - P j - P k
    refine ⟨3, 2,
      ![krausChoi (c2 • (P j + Complex.I • P k)), krausChoi (c2 • (P j + (-Complex.I) • P k)), krausChoi Qjk],
      ![krausChoi ((2 : ℂ)⁻¹ • (V j + Complex.I • V k)), krausChoi ((2 : ℂ)⁻¹ • (V j + (-Complex.I) • V k))],
      fun x y => if x = 0 then (if y = 0 then -1 else 1) else if x = 1 then (if y = 0 then 1 else -1) else 0,
      fun x => by fin_cases x <;> exact krausChoi_posSemidef _, ?_,
      fun y => by fin_cases y <;> exact krausChoi_posSemidef _, ?_,
      fun x y => by fin_cases x <;> fin_cases y <;> norm_num, ?_⟩
    · rw [partialTraceOut_sum, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        partialTraceOut_krausChoi, ← Matrix.transpose_add]
      have h1 : (c2 • (P j + Complex.I • P k))ᴴ * (c2 • (P j + Complex.I • P k)) +
          (c2 • (P j + (-Complex.I) • P k))ᴴ * (c2 • (P j + (-Complex.I) • P k)) + Qjkᴴ * Qjk = 1 := by
        have hsum : (c2 • (P j + Complex.I • P k))ᴴ * (c2 • (P j + Complex.I • P k)) +
            (c2 • (P j + (-Complex.I) • P k))ᴴ * (c2 • (P j + (-Complex.I) • P k)) = P j + P k := by
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_comm (star c2) c2, hc2_sq]
          rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add,
            Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
            Matrix.mul_smul, (hP.1 j).eq, (hP.1 k).eq, hP.2.1 j j, hP.2.1 k k,
            hP.2.1 j k, hP.2.1 k j]
          simp only [↓reduceIte, hjk, Ne.symm hjk, smul_zero, add_zero, zero_add,
            Complex.star_def, star_neg, Complex.conj_I, smul_smul, mul_neg, neg_mul,
            Complex.I_mul_I, neg_neg, one_smul]
          ext a a'; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        have hQ : Qjkᴴ * Qjk = 1 - P j - P k := by
          dsimp only [Qjk]
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
            Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub,
            Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub,
            (hP.1 j).eq, (hP.1 k).eq, hP.2.1 j j, hP.2.1 k k, hP.2.1 j k, hP.2.1 k j]
          simp only [Matrix.one_mul, Matrix.mul_one, ↓reduceIte, hjk, Ne.symm hjk, sub_zero, zero_sub]; abel
        rw [hsum, hQ]; abel
      rw [h1, Matrix.transpose_one]
    · rw [partialTraceOut_sum, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        partialTraceOut_krausChoi, ← Matrix.transpose_add]
      have hB : ((2 : ℂ)⁻¹ • (V j + Complex.I • V k))ᴴ * ((2 : ℂ)⁻¹ • (V j + Complex.I • V k)) +
          ((2 : ℂ)⁻¹ • (V j + (-Complex.I) • V k))ᴴ * ((2 : ℂ)⁻¹ • (V j + (-Complex.I) • V k)) = 1 := by
        have hsum : ((2 : ℂ)⁻¹ • (V j + Complex.I • V k))ᴴ * ((2 : ℂ)⁻¹ • (V j + Complex.I • V k)) +
            ((2 : ℂ)⁻¹ • (V j + (-Complex.I) • V k))ᴴ * ((2 : ℂ)⁻¹ • (V j + (-Complex.I) • V k)) =
            (2 : ℂ)⁻¹ • ((V j)ᴴ * V j + (V k)ᴴ * V k) := by
          ext b b'
          simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul, star_inv₀, star_ofNat, star_neg, Complex.star_def, Complex.conj_I]
          ring_nf; simp only [Complex.I_sq]; ring
        unfold IsUnitary at hV
        rw [hsum, hV j, hV k]
        ext b b'; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
      rw [hB, Matrix.transpose_one]
    · ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, kron,
        Matrix.of_apply, smul_eq_mul, krausChoi_smul, hc2_sq, krausChoi_add_smul,
        star_neg, star_inv₀, star_ofNat, Complex.star_def, Complex.conj_I, OP, OV]
      have hc2_conj : c2 * (starRingEnd ℂ) c2 = (2 : ℂ)⁻¹ := by
        rw [← Complex.star_def, hc2_sq]
      norm_num; ring_nf; simp only [Complex.I_sq]; linear_combination
        (OP j k a a' * OV j k b b' - OP j k a a' * OV k j b b' -
          OP k j a a' * OV j k b b' + OP k j a a' * OV k j b b') * hc2_conj.symm
  -- Combine all terms indexed by `ι × ι × Bool`
  let σ := (ι × ι) × Bool
  let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  let aFn : σ → ℝ := fun ⟨⟨j, k⟩, s⟩ =>
    if j = k then (if s then 1 else 0) else (1 / 2 : ℝ)
  let MFn : σ → Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ := fun ⟨⟨j, k⟩, s⟩ =>
    if hjk : j = k then kron (OP j j) (OV j j)
    else if s then (2 : ℂ)⁻¹ • kron (OP j k + OP k j) (OV j k + OV k j)
    else (2 : ℂ)⁻¹ • kron (OP j k - OP k j) (OV j k - OV k j)
  refine ⟨Fintype.card σ, fun i => aFn (e i), fun i => MFn (e i), ?_, ?_⟩
  · intro i
    rcases h : e i with ⟨⟨j, k⟩, s⟩
    simp only [MFn, h]
    split_ifs with hjk hs
    · exact hdiag j
    · exact hoff_re j k hjk
    · exact hoff_im j k hjk
  · rw [Equiv.sum_comp e (fun p => (aFn p : ℂ) • MFn p), Fintype.sum_prod_type,
      Fintype.sum_prod_type, choiMat_controlledUnitary]
    ext ⟨a, b⟩ ⟨a', b'⟩
    have hswap : (∑ j : ι, ∑ k : ι, if j = k then (0 : ℂ) else OP k j a a' * OV k j b b') =
        ∑ j : ι, ∑ k : ι, if j = k then (0 : ℂ) else OP j k a a' * OV j k b b' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        by_cases hjk : k = j <;> simp [hjk, Ne.symm]
    have hstep1 : (∑ j : ι, ∑ k : ι,
        (((aFn ((j, k), true) : ℂ) • MFn ((j, k), true)) (a, b) (a', b') +
         ((aFn ((j, k), false) : ℂ) • MFn ((j, k), false)) (a, b) (a', b'))) =
        ∑ j : ι, ∑ k : ι,
          if j = k then OP j j a a' * OV j j b b'
          else (2 : ℂ)⁻¹ * (OP j k a a' * OV j k b b' + OP k j a a' * OV k j b b') := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      dsimp only [aFn, MFn]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, ↓reduceDIte, Bool.false_eq_true, Matrix.smul_apply, kron,
          Matrix.of_apply, smul_eq_mul, Complex.ofReal_one, Complex.ofReal_zero, one_mul,
          zero_mul, add_zero]
      · simp only [hjk, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, Matrix.smul_apply, kron,
          Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
        push_cast; ring
    have hsplit : (∑ j : ι, ∑ k : ι, if j = k then OP j j a a' * OV j j b b'
        else (2 : ℂ)⁻¹ * (OP j k a a' * OV j k b b' + OP k j a a' * OV k j b b')) =
        (∑ j : ι, ∑ k : ι, if j = k then OP j j a a' * OV j j b b' else 0) +
        (2 : ℂ)⁻¹ * ((∑ j : ι, ∑ k : ι, if j = k then 0 else OP j k a a' * OV j k b b') +
                     (∑ j : ι, ∑ k : ι, if j = k then 0 else OP k j a a' * OV k j b b')) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    have hcomb : (∑ j : ι, ∑ k : ι, if j = k then OP j j a a' * OV j j b b' else 0) +
        (2 : ℂ)⁻¹ * ((∑ j : ι, ∑ k : ι, if j = k then 0 else OP j k a a' * OV j k b b') +
                     (∑ j : ι, ∑ k : ι, if j = k then 0 else OP j k a a' * OV j k b b')) =
        ∑ j : ι, ∑ k : ι, OP j k a a' * OV j k b b' := by
      have h2 : (2 : ℂ)⁻¹ * ((∑ j : ι, ∑ k : ι, if j = k then 0 else OP j k a a' * OV j k b b') +
          (∑ j : ι, ∑ k : ι, if j = k then 0 else OP j k a a' * OV j k b b')) =
          ∑ j : ι, ∑ k : ι, if j = k then 0 else OP j k a a' * OV j k b b' := by ring
      rw [h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by by_cases hjk : j = k <;> simp [hjk]
    simp only [Matrix.sum_apply, Fintype.sum_bool, kron, Matrix.of_apply]
    change ∑ j : ι, ∑ k : ι, OP j k a a' * OV j k b b' =
      ∑ j : ι, ∑ k : ι,
        (((aFn ((j, k), true) : ℂ) • MFn ((j, k), true)) (a, b) (a', b') +
         ((aFn ((j, k), false) : ℂ) • MFn ((j, k), false)) (a, b) (a', b'))
    rw [hstep1, hsplit, hswap, hcomb]

private noncomputable def cz3_q3 : Fin 2 → Fin 3 → ℝ := fun j c =>
  match j.val, c.val with
  | 0, 0 => 11 / 48
  | 0, 1 => 5 / 48
  | 0, 2 => 8 / 48
  | 1, 0 => 5 / 48
  | 1, 1 => 11 / 48
  | _, _ => 8 / 48

private noncomputable def cz3_QF : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ :=
  Matrix.of fun ⟨j, c⟩ ⟨k, c'⟩ =>
    if j = k then (if c = c' then (cz3_q3 j c : ℂ) else 0)
    else (if c'.val = (c.val + k.val + 3 - j.val) % 3 then (4 / 48 : ℂ) else 0)

private noncomputable def cz3_WF : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ :=
  Matrix.of fun ⟨j, c⟩ ⟨k, c'⟩ =>
    if j = k then
      if c = c' then
        if (j = 0 ∧ c = 0) ∨ (j = 1 ∧ c = 1) then (11 / 48 : ℂ)
        else if (j = 0 ∧ c = 1) ∨ (j = 1 ∧ c = 0) then (-5 / 48 : ℂ)
        else (8 / 48 : ℂ)
      else 0
    else
      if (j = 0 ∧ c = 0 ∧ k = 1 ∧ c' = 1) ∨ (j = 1 ∧ c = 1 ∧ k = 0 ∧ c' = 0) then (14 / 48 : ℂ)
      else if c'.val = (c.val + k.val + 3 - j.val) % 3 then (4 / 48 : ℂ)
      else 0

private def cz3_vP1 : Fin 2 × Fin 3 → ℂ := fun ⟨j, c⟩ =>
  if (j = 0 ∧ c = 0) ∨ (j = 1 ∧ c = 1) then 1 else 0

private def cz3_vR1a : Fin 2 × Fin 3 → ℂ := fun ⟨j, c⟩ =>
  if j = 0 ∧ c = 0 then 1 else if j = 1 ∧ c = 2 then 2 else 0

private def cz3_vR1b : Fin 2 × Fin 3 → ℂ := fun ⟨j, c⟩ =>
  if j = 0 ∧ c = 2 then 2 else if j = 1 ∧ c = 1 then 1 else 0

private def cz3_vR2 : Fin 2 × Fin 3 → ℂ := fun ⟨j, c⟩ =>
  if j = 0 ∧ c = 1 then 1 else if j = 1 ∧ c = 0 then -1 else 0

private noncomputable def cz3_P1F : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ :=
  ((18 / 48 : ℝ) : ℂ) • ketbra cz3_vP1

private noncomputable def cz3_R1F : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ :=
  ((4 / 48 : ℝ) : ℂ) • ketbra cz3_vR1a + ((4 / 48 : ℝ) : ℂ) • ketbra cz3_vR1b

private noncomputable def cz3_R2F : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ :=
  ((10 / 48 : ℝ) : ℂ) • ketbra cz3_vR2

private lemma cz3_hplusF : cz3_QF + cz3_WF = cz3_P1F + partialTransposeA cz3_R1F := by
  have hconj2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  ext ⟨j, c⟩ ⟨k, c'⟩
  simp only [Matrix.add_apply, cz3_QF, cz3_WF, cz3_P1F, cz3_R1F, partialTransposeA, ketbra,
    vecOuter, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, cz3_vP1, cz3_vR1a, cz3_vR1b]
  fin_cases j <;> fin_cases c <;> fin_cases k <;> fin_cases c' <;>
    norm_num [cz3_q3, Complex.star_def, hconj2]

private lemma cz3_hminusF : cz3_QF - cz3_WF = 0 + partialTransposeA cz3_R2F := by
  have hconj2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  ext ⟨j, c⟩ ⟨k, c'⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply, zero_add, cz3_QF, cz3_WF,
    cz3_R2F, partialTransposeA, ketbra, vecOuter, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, cz3_vR2]
  fin_cases j <;> fin_cases c <;> fin_cases k <;> fin_cases c' <;>
    norm_num [cz3_q3, Complex.star_def, hconj2]

set_option maxHeartbeats 800000 in
/-- **Theorem 3 (Lower bound):** Exact integer `(48 W*, 48 Q*)` dual certificate in Lemma 1 gives
    `25/8 ≤ γ_LO(CZ_3)`. -/
theorem thm_cz3_gammaLO_ge : (25 / 8 : ℝ) ≤ gammaLO (czGate 3) := by
  -- Work on G = ZMod 3, identifying Fin 3 ≃ ZMod 3 via val / natCast
  -- Define characters χ c x = omega3 ^ (c.val * x.val) on ZMod 3
  let χ3 : ZMod 3 → ZMod 3 → ℂ := fun c x => omega3 ^ (c.val * x.val)
  have hZ3_cases : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  have hv0 : (0 : ZMod 3).val = 0 := rfl
  have hv1 : (1 : ZMod 3).val = 1 := rfl
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  have hχ3_mul : ∀ c₁ c₂ x : ZMod 3, χ3 (c₁ + c₂) x = χ3 c₁ x * χ3 c₂ x := by
    intro c₁ c₂ x
    rcases hZ3_cases c₁ with rfl | rfl | rfl <;>
      rcases hZ3_cases c₂ with rfl | rfl | rfl <;>
      rcases hZ3_cases x with rfl | rfl | rfl <;>
      simp only [χ3, add_zero, zero_add, show (1 : ZMod 3) + 1 = 2 by decide,
        show (1 : ZMod 3) + 2 = 0 by decide, show (2 : ZMod 3) + 1 = 0 by decide,
        show (2 : ZMod 3) + 2 = 1 by decide, hv0, hv1, hv2, omega3_pow_mod] <;>
      norm_num <;> ring_nf <;> simp only [omega3_sq] <;> ring
  have hχ3_neg : ∀ c x : ZMod 3, χ3 (-c) x = star (χ3 c x) := by
    intro c x
    rcases hZ3_cases c with rfl | rfl | rfl <;>
      rcases hZ3_cases x with rfl | rfl | rfl <;>
      simp only [χ3, neg_zero, show -(1 : ZMod 3) = 2 by decide, show -(2 : ZMod 3) = 1 by decide,
        hv0, hv1, hv2, omega3_pow_mod, Complex.star_def, map_one, map_neg, map_sub] <;>
      norm_num <;> simp only [omega3_conj] <;> ring
  have hχ3_zero : ∀ x : ZMod 3, χ3 0 x = 1 := fun x => by simp [χ3]
  have hχ3_orth : ∀ c : ZMod 3, (∑ x : ZMod 3, χ3 c x) = if c = 0 then (Fintype.card (ZMod 3) : ℂ) else 0 := by
    intro c
    have hsum3 : ∀ f : ZMod 3 → ℂ, (∑ x : ZMod 3, f x) = f 0 + f 1 + f 2 := by
      intro f
      rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
        Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
        Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
        Finset.sum_singleton]
      ring
    rw [hsum3]
    rcases hZ3_cases c with rfl | rfl | rfl <;>
      simp only [χ3, hv0, hv1, hv2, omega3_pow_mod, ZMod.card, ↓reduceIte,
        show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide] <;>
      norm_num <;> ring
  let FG3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun x c =>
    (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * omega3 ^ (c.val * x.val)
  let q3 := cz3_q3
  let QF := cz3_QF
  let WF := cz3_WF
  let P1F := cz3_P1F
  let R1F := cz3_R1F
  let R2F := cz3_R2F
  have hP1F_psd : P1F.PosSemidef := (ketbra_posSemidef cz3_vP1).smul (Complex.zero_le_real.mpr (by norm_num))
  have hR1F_psd : R1F.PosSemidef :=
    ((ketbra_posSemidef cz3_vR1a).smul (Complex.zero_le_real.mpr (by norm_num))).add
      ((ketbra_posSemidef cz3_vR1b).smul (Complex.zero_le_real.mpr (by norm_num)))
  have hR2F_psd : R2F.PosSemidef := (ketbra_posSemidef cz3_vR2).smul (Complex.zero_le_real.mpr (by norm_num))
  have hplusF : QF + WF = P1F + partialTransposeA R1F := cz3_hplusF
  have hminusF : QF - WF = 0 + partialTransposeA R2F := cz3_hminusF
  -- Conjugate back to computational basis by U_F = I_2 ⊗ FG3
  let UF : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ := kron (1 : Matrix (Fin 2) (Fin 2) ℂ) FG3
  let W : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ := UF * WF * UFᴴ
  let Q : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ := UF * QF * UFᴴ
  let P1 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ := UF * P1F * UFᴴ
  let R1 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ := UF * R1F * UFᴴ
  let R2 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ := UF * R2F * UFᴴ
  have hP1_psd : P1.PosSemidef := by
    simpa [P1] using hP1F_psd.mul_mul_conjTranspose_same UF
  have hR1_psd : R1.PosSemidef := by
    simpa [R1] using hR1F_psd.mul_mul_conjTranspose_same UF
  have hR2_psd : R2.PosSemidef := by
    simpa [R2] using hR2F_psd.mul_mul_conjTranspose_same UF
  have hplus : Q + W = P1 + partialTransposeA R1 := by
    dsimp only [Q, W, P1, R1, UF]
    rw [kron_conjTranspose, Matrix.conjTranspose_one, partialTransposeA_conj_kron_one FG3 R1F]
    calc kron 1 FG3 * QF * kron 1 FG3ᴴ + kron 1 FG3 * WF * kron 1 FG3ᴴ
        = kron 1 FG3 * (QF + WF) * kron 1 FG3ᴴ := by
          rw [Matrix.mul_add, Matrix.add_mul]
      _ = kron 1 FG3 * (P1F + partialTransposeA R1F) * kron 1 FG3ᴴ := by rw [hplusF]
      _ = kron 1 FG3 * P1F * kron 1 FG3ᴴ + kron 1 FG3 * partialTransposeA R1F * kron 1 FG3ᴴ := by
          rw [Matrix.mul_add, Matrix.add_mul]
  have hminus : Q - W = 0 + partialTransposeA R2 := by
    dsimp only [Q, W, R2, UF]
    rw [kron_conjTranspose, Matrix.conjTranspose_one, partialTransposeA_conj_kron_one FG3 R2F,
      zero_add]
    calc kron 1 FG3 * QF * kron 1 FG3ᴴ - kron 1 FG3 * WF * kron 1 FG3ᴴ
        = kron 1 FG3 * (QF - WF) * kron 1 FG3ᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = kron 1 FG3 * (0 + partialTransposeA R2F) * kron 1 FG3ᴴ := by rw [hminusF]
      _ = kron 1 FG3 * partialTransposeA R2F * kron 1 FG3ᴴ := by rw [zero_add]
  -- Check Q satisfies the sub-unital bound via Lemma 1(b) on G = ZMod 3
  have hQ_sub : ∀ (CA : Matrix (Fin 2) (Fin 2) ℂ) (CB : Matrix (Fin 3) (Fin 3) ℂ),
      CA.PosSemidef → (∀ a, (CA a a).re ≤ 1) →
      CB.PosSemidef → (∀ b, (CB b b).re ≤ 1) →
      (Q * kron CA CB).trace.re ≤ 1 := by
    intro CA CB hCA_psd hCA_sub hCB_psd hCB_sub
    have hlem := lem_wq_extreme_envelope (G := ZMod 3) (r := 2) (by norm_num) χ3
      hχ3_mul hχ3_neg hχ3_zero hχ3_orth ![0, 1]
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
      q3 (4 / 48)
      (by intro j c; fin_cases j <;> fin_cases c <;> simp [q3, cz3_q3] <;> norm_num)
      (by intro c; fin_cases c <;> simp [q3, cz3_q3, Fin.sum_univ_two] <;> norm_num)
      (by norm_num) (by norm_num)
      CA CB hCA_psd hCA_sub hCB_psd hCB_sub
    dsimp only at hlem
    let FG_z : Matrix (ZMod 3) (ZMod 3) ℂ := Matrix.of fun (x c : ZMod 3) =>
      (((Real.sqrt (Fintype.card (ZMod 3) : ℝ))⁻¹ : ℝ) : ℂ) * χ3 c x
    let QF_z : Matrix (Fin 2 × ZMod 3) (Fin 2 × ZMod 3) ℂ := Matrix.of fun (x x_1 : Fin 2 × ZMod 3) =>
      if x.1 = x_1.1 then (if x.2 = x_1.2 then (q3 x.1 x.2 : ℂ) else 0)
      else (if x_1.2 = x.2 + (![(0 : ZMod 3), 1] x_1.1) - (![(0 : ZMod 3), 1] x.1) then ((4 / 48 : ℝ) : ℂ) else 0)
    have hFG_eq : FG3 = FG_z := by
      ext x c
      change (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * omega3 ^ (c.val * x.val) =
        (((Real.sqrt (Fintype.card (ZMod 3) : ℝ))⁻¹ : ℝ) : ℂ) * omega3 ^ (c.val * x.val)
      simp [ZMod.card]
    have hQF_eq : QF = QF_z := by
      refine Matrix.ext (m := Fin 2 × ZMod 3) (n := Fin 2 × ZMod 3) fun ⟨j, c⟩ ⟨k, c'⟩ => ?_
      change (if j = k then (if c = c' then (q3 j c : ℂ) else 0)
          else (if c'.val = (c.val + k.val + 3 - j.val) % 3 then (4 / 48 : ℂ) else 0)) =
        (if j = k then (if c = c' then (q3 j c : ℂ) else 0)
          else (if c' = c + (![(0 : ZMod 3), 1] k) - (![(0 : ZMod 3), 1] j)
            then ((4 / 48 : ℝ) : ℂ) else 0))
      by_cases hjk : j = k
      · simp [hjk]
      · simp only [hjk, ↓reduceIte]
        have hiff : (c'.val = (c.val + k.val + 3 - j.val) % 3) ↔
            (c' = c + (![(0 : ZMod 3), 1] k) - (![(0 : ZMod 3), 1] j)) := by
          fin_cases j <;> fin_cases k <;>
            rcases hZ3_cases c with rfl | rfl | rfl <;>
            rcases hZ3_cases c' with rfl | rfl | rfl <;>
            simp [hv0, hv1, hv2] <;> decide
        by_cases hcond : c' = c + (![(0 : ZMod 3), 1] k) - (![(0 : ZMod 3), 1] j)
        · have h1 := hiff.mpr hcond
          simp only [h1, ↓reduceIte]; simp only [hcond, ↓reduceIte]; norm_num
        · have h1 : ¬ (c'.val = (c.val + k.val + 3 - j.val) % 3) := fun h => hcond (hiff.mp h)
          simp only [h1, ↓reduceIte]; simp only [hcond, ↓reduceIte]
    have hft : (inferInstance : Fintype (Fin 2 × Fin 3)) = (inferInstance : Fintype (Fin 2 × ZMod 3)) :=
      Subsingleton.elim _ _
    have hmul_ft : ∀ (A B : Matrix (Fin 2 × ZMod 3) (Fin 2 × ZMod 3) ℂ),
        (@HMul.hMul (Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ)
          (Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ)
          (Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) _ A B) = A * B := by
      intro A B; ext p q
      exact congr_arg (fun inst => @Finset.sum _ _ _ (@Finset.univ _ inst) fun k => A p k * B k q) hft
    have htr_ft : ∀ (A : Matrix (Fin 2 × ZMod 3) (Fin 2 × ZMod 3) ℂ),
        (@Matrix.trace (Fin 2 × Fin 3) ℂ _ _ A) = (@Matrix.trace (Fin 2 × ZMod 3) ℂ _ _ A) :=
      fun A => congr_arg (fun inst => @Matrix.trace (Fin 2 × ZMod 3) ℂ inst _ A) hft
    let CB_z : Matrix (ZMod 3) (ZMod 3) ℂ := CB
    have hQeq : Q = kron (1 : Matrix (Fin 2) (Fin 2) ℂ) FG_z * QF_z *
        kron (1 : Matrix (Fin 2) (Fin 2) ℂ) FG_zᴴ := by
      dsimp only [Q, UF]
      rw [kron_conjTranspose, Matrix.conjTranspose_one, hFG_eq, hQF_eq]
      exact (hmul_ft _ _).trans (congr_arg (· * kron 1 FG_zᴴ) (hmul_ft _ _))
    have htr_eq : (Q * kron CA CB).trace.re =
        ((kron (1 : Matrix (Fin 2) (Fin 2) ℂ) FG_z * QF_z *
          kron (1 : Matrix (Fin 2) (Fin 2) ℂ) FG_zᴴ) * kron CA CB_z).trace.re := by
      rw [hQeq]
      exact congr_arg Complex.re ((htr_ft _).trans (congr_arg Matrix.trace (hmul_ft _ _)))
    rw [htr_eq]
    exact hlem
  -- Existence of a finite LO decomposition of czGate 3
  have hne : ∃ (k : ℕ) (a : Fin k → ℝ)
      (M : Fin k → Matrix ((Fin 2 × Fin 2) × (Fin 3 × Fin 3)) ((Fin 2 × Fin 2) × (Fin 3 × Fin 3)) ℂ),
      (∀ i, IsSignedLO (M i)) ∧ choiMat (czGate 3) = ∑ i, (a i : ℂ) • M i := by
    let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun j =>
      Matrix.diagonal fun a => if a = j then 1 else 0
    let V : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ := fun j =>
      Matrix.diagonal fun b => if j = 0 then 1 else omega3 ^ b.val
    have hcz : czGate 3 = controlledUnitary P V := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [czGate, diagUnitary, controlledUnitary, Matrix.diagonal_apply, Matrix.sum_apply,
        Fin.sum_univ_two, kron, Matrix.of_apply, P, V]
      by_cases hEq : (a, b) = (a', b')
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        fin_cases a <;> simp [omega3, ← Complex.exp_nat_mul] <;> congr 1 <;> ring
      · simp only [hEq, ↓reduceIte]
        by_cases ha : a = a'
        · have hb : b ≠ b' := fun hb => hEq (Prod.ext ha hb)
          simp [hb]
        · simp [ha]
    rw [hcz]
    exact exists_lo_decomp_of_controlled P V
      ⟨fun j => by ext a a'; fin_cases j <;> fin_cases a <;> fin_cases a' <;> simp [P],
       fun j k => by
         ext a a'; fin_cases j <;> fin_cases k <;> fin_cases a <;> fin_cases a' <;>
           simp [P, Matrix.mul_apply, Fin.sum_univ_two],
       by ext a a'; fin_cases a <;> fin_cases a' <;> simp [P, Fin.sum_univ_two]⟩
      (fun j => by
        ext b b'; fin_cases j <;> fin_cases b <;> fin_cases b' <;>
          simp [V, Matrix.mul_apply, Fin.sum_univ_three, omega3_conj, omega3_pow_mod] <;>
          ring_nf <;> simp only [omega3_sq] <;> ring)
  -- Apply Lemma 1(a) and evaluate Tr(W J_{CZ_3}) = 25/8
  have hlb := lem_wq_gammaLO_ge
    (fun (a : Fin 2) (b : Fin 3) => if a = 0 then 1 else Complex.exp (2 * Real.pi * Complex.I * (b.val : ℂ) / ((3 : ℕ) : ℂ)))
    W Q P1 R1 0 R2 hP1_psd hR1_psd Matrix.PosSemidef.zero hR2_psd hplus hminus hQ_sub hne
  -- Compute Re Tr(W * |u⟩⟨u|) = Re (⟨u| UF * WF * UFᴴ |u⟩) = 25/8
  -- Note: UFᴴ |u⟩ = √3 * (|0, 0⟩ + |1, 1⟩)!
  have heval : (W * ketbra (fun p : Fin 2 × Fin 3 =>
      if p.1 = 0 then 1 else Complex.exp (2 * Real.pi * Complex.I * (p.2.val : ℂ) / ((3 : ℕ) : ℂ)))).trace.re =
      25 / 8 := by
    let uVec : Fin 2 × Fin 3 → ℂ := fun p => if p.1 = 0 then 1 else omega3 ^ p.2.val
    have hu_eq : (fun p : Fin 2 × Fin 3 =>
        if p.1 = 0 then 1 else Complex.exp (2 * Real.pi * Complex.I * (p.2.val : ℂ) / ((3 : ℕ) : ℂ))) = uVec := by
      ext ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp [uVec, omega3, ← Complex.exp_nat_mul] <;> congr 1 <;> ring
    rw [hu_eq, trace_mul_ketbra]
    have hUFu : UFᴴ.mulVec uVec = fun ⟨j, c⟩ =>
        if (j = 0 ∧ c = 0) ∨ (j = 1 ∧ c = 1) then (Real.sqrt 3 : ℂ) else 0 := by
      ext ⟨j, c⟩
      simp only [Matrix.mulVec, dotProduct, UF, kron_conjTranspose, Matrix.conjTranspose_one,
        kron, Matrix.of_apply, Matrix.one_apply, Matrix.conjTranspose_apply, FG3, uVec,
        Fintype.sum_prod_type]
      have hsq3 : (Real.sqrt 3 : ℂ)⁻¹ * 3 = (Real.sqrt 3 : ℂ) := by
        have h3 : (3 : ℂ) = (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
        rw [h3, ← mul_assoc]
        have hne3 : (Real.sqrt 3 : ℂ) ≠ 0 := by
          exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
        rw [inv_mul_cancel₀ hne3, one_mul]
      have h2 : omega3 ^ 2 = -1 - omega3 := by linear_combination omega3_sq
      fin_cases j <;> fin_cases c <;>
        simp [Fin.sum_univ_two, Fin.sum_univ_three, Complex.conj_ofReal, omega3_conj,
          omega3_pow_mod] <;>
        push_cast <;>
        (try ring_nf) <;>
        (try simp only [h2]) <;>
        (try ring_nf) <;>
        first | exact hsq3 | ring
    have hquad : star uVec ⬝ᵥ W.mulVec uVec = star (UFᴴ.mulVec uVec) ⬝ᵥ WF.mulVec (UFᴴ.mulVec uVec) := by
      dsimp only [W]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hstar : star uVec ᵥ* UF = star (UFᴴ.mulVec uVec) := by
        ext p
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          star_sum, star_mul, mul_comm]
      rw [hstar]
    rw [hquad, hUFu]
    simp only [dotProduct, Matrix.mulVec, WF, cz3_WF, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_three, Pi.star_apply]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.zero_eta, Fin.mk_one,
      Fin.reduceEq, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, mul_zero, zero_mul,
      add_zero, zero_add]
    have hsq3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hval : ((Real.sqrt 3 : ℂ) * ((11 / 48 : ℂ) * (Real.sqrt 3 : ℂ) + (14 / 48 : ℂ) * (Real.sqrt 3 : ℂ)) +
        (Real.sqrt 3 : ℂ) * ((14 / 48 : ℂ) * (Real.sqrt 3 : ℂ) + (11 / 48 : ℂ) * (Real.sqrt 3 : ℂ))) =
        (25 / 8 : ℂ) := by
      linear_combination (25 / 24 : ℂ) * hsq3
    have hre : ((25 / 8 : ℂ)).re = 25 / 8 := by norm_num
    convert hre using 2
    norm_num; linear_combination hval
  rwa [heval] at hlb

/-- **Theorem 3 (Exact local overhead):** `γ_LO(CZ_3) = 25/8`. -/
theorem thm_cz3_exact_gammaLO : gammaLO (czGate 3) = 25 / 8 :=
  le_antisymm thm_cz3_gammaLO_le thm_cz3_gammaLO_ge

end Theorem3

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
