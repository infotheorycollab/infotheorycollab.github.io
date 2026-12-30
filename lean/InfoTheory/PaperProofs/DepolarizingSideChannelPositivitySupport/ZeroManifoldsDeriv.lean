import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ZeroManifolds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Proposition 1: First and Second Variations on Universal Zero Manifolds

Completes Proposition 1 (`prop:zero-manifolds`) of
`paper/depolarizing-side-channel-positivity/main.tex`:

1. **General first and second variation (`bkmFirstVar`, `bkmMetric_taylor_second`,
   `hasDerivAt_bkmMetric`, `tendsto_bkmMetric_second_var`)**:
   For any `S0 ≻ 0` and Hermitian `X, S, Y`,
   `J_BKM(X + ε Y ‖ S0 + ε S) = J_BKM(X ‖ S0) + ε c_1 + ε^2 c_2 + O(ε^3)` as `ε → 0`,
   with `c_1 = bkmFirstVar S0 X S Y` and `c_2 = bkmSecondVar S0 X S Y` (Eq. (17)).
2. **Product manifold first variation (`bkmFirstVar_kronecker_right`,
   `prop_zero_manifolds_product_deriv`)**:
   For `S0 = τ ⊗ ν` (`τ ≻ 0`, `ν ≻ 0`, `Tr ν = 1`) and `X = H ⊗ ν`,
   `bkmFirstVar (τ ⊗ ν) (H ⊗ ν) St Yt = bkmFirstVar τ H (Tr_B St) (Tr_B Yt)`,
   hence independent of any trace-preserving channel `M`.
3. **Commuting manifold first variation (`bkmFirstVar_commuting`,
   `prop_zero_manifolds_commuting_deriv`)**:
   For `S0 ≻ 0` and Hermitian `L` commuting with `S0`,
   `bkmFirstVar S0 (L S0) St Yt = 2 Re Tr(L Yt) - Re Tr(L^2 St)`,
   hence independent of any trace-preserving channel `M` when `L = L_R ⊗ I_B`.
-/

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

noncomputable section

private lemma integrableOn_Ioi_inv_pow {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 2 ≤ k) :
    IntegrableOn (fun t : ℝ => ((c + t) ^ k)⁻¹) (Set.Ioi 0) := by
  have h := integrableOn_Ioi_prod_inv (k := k - 2) (lam := fun _ : Fin (k - 2 + 2) => c) (fun _ => hc)
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 2; omega

private lemma integrableOn_finset_sum' {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    {S : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    IntegrableOn (fun t => ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrableOn_zero
  | @insert a s ha ih =>
    have h1 : IntegrableOn (f a) S := hf a (Finset.mem_insert_self a s)
    have h2 : IntegrableOn (fun t => ∑ i ∈ s, f i t) S :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert ha
    rw [heq]; exact h1.add h2

private lemma setIntegral_finset_sum' {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    {S : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    ∫ t in S, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in S, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : IntegrableOn (f a) S := hf a (Finset.mem_insert_self a s)
    have h2 : IntegrableOn (fun t => ∑ i ∈ s, f i t) S :=
      integrableOn_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert ha
    rw [heq, MeasureTheory.integral_add h1 h2, Finset.sum_insert ha,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_Ioi_inv_sq {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi (0 : ℝ), ((c + t) ^ 2)⁻¹ = c⁻¹ := by
  have h1 : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -((c + t)⁻¹)) (((c + x) ^ 2)⁻¹) x := fun x hx => by
    have hne : c + x ≠ 0 := ne_of_gt (by linarith [Set.mem_Ici.mp hx])
    have hd : HasDerivAt (fun t : ℝ => c + t) 1 x := (hasDerivAt_id x).const_add c
    convert (hd.inv hne).neg using 1
    field_simp [hne]
  have hlimInf : Tendsto (fun t : ℝ => -((c + t)⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => c + t) atTop atTop :=
      tendsto_atTop_add_const_left atTop c tendsto_id
    simpa using (tendsto_inv_atTop_zero.comp h1).neg
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' h1
    (integrableOn_Ioi_inv_pow hc (k := 2) le_rfl) hlimInf
  simp only [add_zero, sub_neg_eq_add, zero_add] at h
  exact h

private lemma integral_Ioi_inv_cube {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi (0 : ℝ), ((c + t) ^ 3)⁻¹ = (2 * c ^ 2)⁻¹ := by
  have h1 : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -((2 * (c + t) ^ 2)⁻¹)) (((c + x) ^ 3)⁻¹) x := fun x hx => by
    have hne : c + x ≠ 0 := ne_of_gt (by linarith [Set.mem_Ici.mp hx])
    have hne2 : 2 * (c + x) ^ 2 ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun t : ℝ => c + t) 1 x := (hasDerivAt_id x).const_add c
    have hd2 : HasDerivAt (fun t : ℝ => 2 * (c + t) ^ 2) (4 * (c + x)) x := by
      have := (hd1.pow 2).const_mul (2 : ℝ)
      convert this using 1; ring
    have hd3 := (hd2.inv hne2).neg
    convert hd3 using 1; field_simp [hne]; ring
  have hlimInf : Tendsto (fun t : ℝ => -((2 * (c + t) ^ 2)⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => c + t) atTop atTop :=
      tendsto_atTop_add_const_left atTop c tendsto_id
    have h2 : Tendsto (fun t : ℝ => 2 * (c + t) ^ 2) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1)
    simpa using (tendsto_inv_atTop_zero.comp h2).neg
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' h1
    (integrableOn_Ioi_inv_pow hc (k := 3) (by norm_num)) hlimInf
  simp only [add_zero, sub_neg_eq_add, zero_add] at h
  exact h

private lemma trace_A_D_B_D {K : Type*} [Fintype K] [DecidableEq K]
    (A B : Matrix K K ℂ) (d : K → ℂ) :
    (A * Matrix.diagonal d * B * Matrix.diagonal d).trace =
      ∑ k1 : K, ∑ k2 : K, A k1 k2 * d k2 * B k2 k1 * d k1 := by
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k2 _ => ?_
  rw [Matrix.mul_diagonal]

private lemma trace_A_D_B_D_C_D {K : Type*} [Fintype K] [DecidableEq K]
    (A B C : Matrix K K ℂ) (d : K → ℂ) :
    (A * Matrix.diagonal d * B * Matrix.diagonal d * C * Matrix.diagonal d).trace =
      ∑ k1 : K, ∑ k2 : K, ∑ k3 : K, A k1 k2 * d k2 * B k2 k3 * d k3 * C k3 k1 * d k1 := by
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
  have hinner : ∀ k3 : K,
      ((A * Matrix.diagonal d * B * Matrix.diagonal d) k1 k3 * C k3 k1) * d k1 =
      ∑ k2 : K, A k1 k2 * d k2 * B k2 k3 * d k3 * C k3 k1 * d k1 := fun k3 => by
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k2 _ => ?_
    rw [Matrix.mul_diagonal]
  simp_rw [hinner]
  rw [Finset.sum_comm]

/-- First-order BKM variation coefficient `c_1(S0, X; S, Y)`:
`∫_0^∞ Re Tr[2 Y G X G - 2 X G S G X G] dt` where `G = (S0 + t I)⁻¹`. -/
def bkmFirstVar {I : Type*} [Fintype I] [DecidableEq I]
    (S0 X S Y : Matrix I I ℂ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ),
    let G := posResolvent S0 t
    ((2 : ℂ) • (Y * G * X * G) - (2 : ℂ) • (X * G * S * G * X * G)).trace.re

/-! ### Section 1: Frobenius-Norm Bounds for Resolvent Integrands -/

/-- Frobenius norm `‖M‖_F = √(∑ i j, ‖M i j‖^2)`. -/
private def frobNorm {I : Type*} [Fintype I] (M : Matrix I I ℂ) : ℝ :=
  Real.sqrt (∑ i : I, ∑ j : I, ‖M i j‖ ^ 2)

private lemma frobNorm_nonneg {I : Type*} [Fintype I] (M : Matrix I I ℂ) : 0 ≤ frobNorm M :=
  Real.sqrt_nonneg _

private lemma frobNorm_mul_le {I : Type*} [Fintype I] (A B : Matrix I I ℂ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  unfold frobNorm
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have hentry : ∀ i j : I, ‖(A * B) i j‖ ^ 2 ≤
      (∑ k : I, ‖A i k‖ ^ 2) * (∑ k : I, ‖B k j‖ ^ 2) := fun i j => by
    have h1 : ‖(A * B) i j‖ ≤ ∑ k : I, ‖A i k‖ * ‖B k j‖ := by
      simp only [Matrix.mul_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) (fun k => ‖A i k‖) (fun k => ‖B k j‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
  calc ∑ i : I, ∑ j : I, ‖(A * B) i j‖ ^ 2
      ≤ ∑ i : I, ∑ j : I, (∑ k : I, ‖A i k‖ ^ 2) * (∑ k : I, ‖B k j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = (∑ i : I, ∑ k : I, ‖A i k‖ ^ 2) * (∑ k : I, ∑ j : I, ‖B k j‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]

private lemma abs_trace_re_mul_le {I : Type*} [Fintype I] (A B : Matrix I I ℂ) :
    |(A * B).trace.re| ≤ frobNorm A * frobNorm B := by
  have h1 : |(A * B).trace.re| ≤ ‖(A * B).trace‖ := Complex.abs_re_le_norm _
  have h2 : ‖(A * B).trace‖ ≤ ∑ i : I, ∑ j : I, ‖A i j‖ * ‖B j i‖ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_mul]))
  have hcs : (∑ i : I, ∑ j : I, ‖A i j‖ * ‖B j i‖) ^ 2 ≤
      (∑ i : I, ∑ j : I, ‖A i j‖ ^ 2) * (∑ i : I, ∑ j : I, ‖B j i‖ ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (I × I))
      (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.2 p.1‖)
    simpa only [Fintype.sum_prod_type] using this
  have hswap : ∑ i : I, ∑ j : I, ‖B j i‖ ^ 2 = ∑ i : I, ∑ j : I, ‖B i j‖ ^ 2 := Finset.sum_comm
  rw [hswap] at hcs
  have h3 : ∑ i : I, ∑ j : I, ‖A i j‖ * ‖B j i‖ ≤ frobNorm A * frobNorm B := by
    unfold frobNorm
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  exact le_trans h1 (le_trans h2 h3)

private lemma frobNorm_posResolvent_le {I : Type*} [Fintype I] [DecidableEq I]
    {S0 : Matrix I I ℂ} (hS0 : IsStrictlyPos S0) {μ : ℝ} (hμ : 0 < μ)
    (hmin : ∀ i : I, μ ≤ hS0.1.1.eigenvalues i) {t : ℝ} (ht : 0 ≤ t) :
    frobNorm (posResolvent S0 t) ≤ Real.sqrt (Fintype.card I) * (μ + t)⁻¹ := by
  have hH := hS0.1.1
  have hspec := spectral_decomp_mat hH
  have hU1 : (hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix I I ℂ) = 1 :=
    hH.eigenvectorUnitary.2.1
  have hU2 : (hH.eigenvectorUnitary : Matrix I I ℂ) * (hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ = 1 :=
    hH.eigenvectorUnitary.2.2
  generalize (hH.eigenvectorUnitary : Matrix I I ℂ) = U at hspec hU1 hU2
  have hres : posResolvent S0 t = U * Matrix.diagonal (fun i => (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
    refine posResolvent_eq_of_mul_right hS0 ht ?_
    have hadd : S0 + (t : ℂ) • (1 : Matrix I I ℂ) =
        U * Matrix.diagonal (fun i => ((hH.eigenvalues i + t : ℝ) : ℂ)) * Uᴴ := by
      have ht1 : (t : ℂ) • (1 : Matrix I I ℂ) = U * Matrix.diagonal (fun _ : I => (t : ℂ)) * Uᴴ := by
        have hd : Matrix.diagonal (fun _ : I => (t : ℂ)) = (t : ℂ) • (1 : Matrix I I ℂ) := by
          ext p q; by_cases h : p = q <;> simp [h]
        rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU2]
      conv_lhs => arg 1; rw [hspec]
      rw [ht1, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext p q; by_cases h : p = q <;> simp [h]
    rw [hadd]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have h1 : Matrix.diagonal (fun i => ((hH.eigenvalues i + t : ℝ) : ℂ) * (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [← Matrix.diagonal_one]; congr 1; ext i
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith [hS0.2 i]), Complex.ofReal_one]
    rw [h1, Matrix.one_mul, hU2]
  -- `frobNorm (U * D * Uᴴ) = frobNorm D` via `Tr(Mᴴ M)`
  have htr : ((posResolvent S0 t)ᴴ * posResolvent S0 t).trace.re =
      ∑ i : I, ((hH.eigenvalues i + t)⁻¹) ^ 2 := by
    rw [hres]
    set D : Matrix I I ℂ := Matrix.diagonal (fun i => (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ))
    have hDH : Dᴴ = D := by
      ext a b; by_cases h : a = b
      · subst h; simp [D, Matrix.conjTranspose_apply]
      · simp [D, h, Ne.symm h, Matrix.conjTranspose_apply]
    have hprod : (U * D * Uᴴ)ᴴ * (U * D * Uᴴ) = U * (D * D) * Uᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDH, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
    rw [hprod, Matrix.trace_mul_cycle, hU1, Matrix.one_mul]
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag, Matrix.diagonal_apply,
      ↓reduceIte, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
  have hfn : frobNorm (posResolvent S0 t) ^ 2 = ∑ i : I, ((hH.eigenvalues i + t)⁻¹) ^ 2 := by
    rw [← htr]
    unfold frobNorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hle : ∑ i : I, ((hH.eigenvalues i + t)⁻¹) ^ 2 ≤ (Fintype.card I : ℝ) * ((μ + t)⁻¹) ^ 2 := by
    calc ∑ i : I, ((hH.eigenvalues i + t)⁻¹) ^ 2
        ≤ ∑ _ : I, ((μ + t)⁻¹) ^ 2 := Finset.sum_le_sum fun i _ => by
          have h1 : (hH.eigenvalues i + t)⁻¹ ≤ (μ + t)⁻¹ :=
            inv_anti₀ (by linarith) (by linarith [hmin i])
          have hpos_i : 0 < hH.eigenvalues i + t := by linarith [hS0.2 i]
          exact pow_le_pow_left₀ (by positivity) h1 2
      _ = (Fintype.card I : ℝ) * ((μ + t)⁻¹) ^ 2 := by simp
  have hsq : frobNorm (posResolvent S0 t) ≤ Real.sqrt ((Fintype.card I : ℝ) * ((μ + t)⁻¹) ^ 2) := by
    rw [← Real.sqrt_sq (frobNorm_nonneg _), hfn]
    exact Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)] at hsq

private lemma exists_min_eig {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {S0 : Matrix I I ℂ} (hS0 : IsStrictlyPos S0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ i : I, μ ≤ hS0.1.1.eigenvalues i := by
  let s : Finset ℝ := Finset.univ.image hS0.1.1.eigenvalues
  have hs : s.Nonempty := Finset.univ_nonempty.image _
  refine ⟨s.min' hs, ?_, fun i => Finset.min'_le s _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  rcases Finset.mem_image.mp (Finset.min'_mem s hs) with ⟨i0, _, hi0⟩
  rw [← hi0]; exact hS0.2 i0

private lemma isStrictlyPos_add_smul_lower {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {S0 S : Matrix I I ℂ} (hS0 : IsStrictlyPos S0) (hSH : S.IsHermitian) :
    ∃ (μ δ : ℝ), 0 < μ ∧ 0 < δ ∧
      (∀ i : I, 2 * μ ≤ hS0.1.1.eigenvalues i) ∧
      ∀ ε : ℝ, |ε| ≤ δ →
        ∃ hSε : IsStrictlyPos (S0 + (ε : ℂ) • S),
          ∀ i : I, μ ≤ hSε.1.1.eigenvalues i := by
  obtain ⟨μ2, hμ2, hmin2⟩ := exists_min_eig hS0
  set μ := μ2 / 2
  have hμ : 0 < μ := by positivity
  set δ := μ / (frobNorm S + 1)
  have hδ : 0 < δ := div_pos hμ (by linarith [frobNorm_nonneg S])
  have h2μ : 2 * μ = μ2 := by dsimp [μ]; ring
  refine ⟨μ, δ, hμ, hδ, fun i => by linarith [hmin2 i, h2μ], fun ε hε => ?_⟩
  have hHε : (S0 + (ε : ℂ) • S).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, hS0.1.1.eq, hSH.eq]
  have hquad : ∀ v : I → ℂ, μ * (∑ i : I, ‖v i‖ ^ 2) ≤ (star v ⬝ᵥ (S0 + (ε : ℂ) • S).mulVec v).re := by
    intro v
    have hv0 : 2 * μ * (∑ i : I, ‖v i‖ ^ 2) ≤ (star v ⬝ᵥ S0.mulVec v).re := by
      have hH := hS0.1.1
      have hspec := spectral_decomp_mat hH
      have hU2 : (hH.eigenvectorUnitary : Matrix I I ℂ) * (hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ = 1 :=
        hH.eigenvectorUnitary.2.2
      generalize (hH.eigenvectorUnitary : Matrix I I ℂ) = U at hspec hU2
      have hdot : ∀ (M : Matrix I I ℂ) (x y : I → ℂ), star x ⬝ᵥ M.mulVec y = star (Mᴴ.mulVec x) ⬝ᵥ y := by
        intro M x y
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
          star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      have hq : star v ⬝ᵥ S0.mulVec v =
          ∑ k : I, (hH.eigenvalues k : ℂ) * ((‖(Uᴴ.mulVec v) k‖ ^ 2 : ℝ) : ℂ) := by
        conv_lhs => rw [hspec]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdot U v _]
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hn : star ((Uᴴ.mulVec v) k) * (Uᴴ.mulVec v) k = ((‖(Uᴴ.mulVec v) k‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc star ((Uᴴ.mulVec v) k) * ((hH.eigenvalues k : ℂ) * (Uᴴ.mulVec v) k)
            = (hH.eigenvalues k : ℂ) * (star ((Uᴴ.mulVec v) k) * (Uᴴ.mulVec v) k) := by ring
          _ = _ := by rw [hn]
      have hnorm_U : ∑ k : I, ‖(Uᴴ.mulVec v) k‖ ^ 2 = ∑ i : I, ‖v i‖ ^ 2 := by
        have hdot_u : star (Uᴴ.mulVec v) ⬝ᵥ Uᴴ.mulVec v = star v ⬝ᵥ v := by
          rw [← hdot U v (Uᴴ.mulVec v), Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
        have hre := congrArg Complex.re hdot_u
        simp only [dotProduct, Pi.star_apply, Complex.re_sum] at hre
        have hn : ∀ w : I → ℂ, ∀ k, (star (w k) * w k).re = ‖w k‖ ^ 2 := fun w k => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        simp_rw [hn] at hre; exact hre
      rw [hq, Complex.re_sum]
      calc 2 * μ * ∑ i : I, ‖v i‖ ^ 2
          = ∑ k : I, (2 * μ) * ‖(Uᴴ.mulVec v) k‖ ^ 2 := by rw [← Finset.mul_sum, hnorm_U]
        _ ≤ ∑ k : I, hH.eigenvalues k * ‖(Uᴴ.mulVec v) k‖ ^ 2 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (by linarith [hmin2 k]) (sq_nonneg _)
        _ = ∑ k : I, ((hH.eigenvalues k : ℂ) * ((‖(Uᴴ.mulVec v) k‖ ^ 2 : ℝ) : ℂ)).re := by
            refine Finset.sum_congr rfl fun k _ => by rw [← Complex.ofReal_mul, Complex.ofReal_re]
    have hSv : |(star v ⬝ᵥ S.mulVec v).re| ≤ frobNorm S * ∑ i : I, ‖v i‖ ^ 2 := by
      have h1 : |(star v ⬝ᵥ S.mulVec v).re| ≤ ‖star v ⬝ᵥ S.mulVec v‖ := Complex.abs_re_le_norm _
      have h2 : ‖star v ⬝ᵥ S.mulVec v‖ ≤ ∑ i : I, ∑ j : I, ‖S i j‖ * (‖v i‖ * ‖v j‖) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
            rw [norm_mul, norm_mul, norm_star]; ring_nf; exact le_rfl))
      have hcs : (∑ i : I, ∑ j : I, ‖S i j‖ * (‖v i‖ * ‖v j‖)) ^ 2 ≤
          (∑ i : I, ∑ j : I, ‖S i j‖ ^ 2) * (∑ i : I, ∑ j : I, (‖v i‖ * ‖v j‖) ^ 2) := by
        have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (I × I))
          (fun p => ‖S p.1 p.2‖) (fun p => ‖v p.1‖ * ‖v p.2‖)
        simpa only [Fintype.sum_prod_type] using this
      have hvsq : ∑ i : I, ∑ j : I, (‖v i‖ * ‖v j‖) ^ 2 = (∑ i : I, ‖v i‖ ^ 2) ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      rw [hvsq] at hcs
      have h3 : ∑ i : I, ∑ j : I, ‖S i j‖ * (‖v i‖ * ‖v j‖) ≤ frobNorm S * ∑ i : I, ‖v i‖ ^ 2 := by
        unfold frobNorm
        rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ => sq_nonneg ‖v i‖),
          ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact Real.le_sqrt_of_sq_le hcs
      exact le_trans h1 (le_trans h2 h3)
    have hsplit : (star v ⬝ᵥ (S0 + (ε : ℂ) • S).mulVec v).re =
        (star v ⬝ᵥ S0.mulVec v).re + ε * (star v ⬝ᵥ S.mulVec v).re := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hsplit]
    have hεS : |ε| * frobNorm S ≤ μ := by
      calc |ε| * frobNorm S ≤ δ * frobNorm S := mul_le_mul_of_nonneg_right hε (frobNorm_nonneg S)
        _ = μ * (frobNorm S / (frobNorm S + 1)) := by unfold δ; ring
        _ ≤ μ * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by linarith [frobNorm_nonneg S])).mpr (by linarith)) hμ.le
        _ = μ := mul_one μ
    have hneg : -(μ * ∑ i : I, ‖v i‖ ^ 2) ≤ ε * (star v ⬝ᵥ S.mulVec v).re := by
      have habs : |ε * (star v ⬝ᵥ S.mulVec v).re| ≤ μ * ∑ i : I, ‖v i‖ ^ 2 := by
        rw [abs_mul]
        calc |ε| * |(star v ⬝ᵥ S.mulVec v).re|
            ≤ |ε| * (frobNorm S * ∑ i : I, ‖v i‖ ^ 2) := mul_le_mul_of_nonneg_left hSv (abs_nonneg ε)
          _ = (|ε| * frobNorm S) * ∑ i : I, ‖v i‖ ^ 2 := by ring
          _ ≤ μ * ∑ i : I, ‖v i‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hεS (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith [(abs_le.mp habs).1]
    linarith
  have hpsd : (S0 + (ε : ℂ) • S).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHε, fun v => ?_⟩
    have him : (star v ⬝ᵥ (S0 + (ε : ℂ) • S).mulVec v).im = 0 := by
      have hconj : star (star v ⬝ᵥ (S0 + (ε : ℂ) • S).mulVec v) = star v ⬝ᵥ (S0 + (ε : ℂ) • S).mulVec v := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hij := congrFun (congrFun hHε.eq i) j
        simp only [Matrix.conjTranspose_apply] at hij
        rw [hij]; ring
      exact Complex.conj_eq_iff_im.mp hconj
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, him, and_true]
    exact le_trans (mul_nonneg hμ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (hquad v)
  have heig_ge : ∀ i : I, μ ≤ hHε.eigenvalues i := fun i => by
    let w : I → ℂ := fun j => (hHε.eigenvectorUnitary : Matrix I I ℂ) j i
    have hw1 : star w ⬝ᵥ w = 1 := eigenvec_norm_one hHε i
    have hsum : ∑ j : I, ‖w j‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hw1
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at hre
      have hn : ∀ j, (star (w j) * w j).re = ‖w j‖ ^ 2 := fun j => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simp_rw [hn] at hre; exact hre
    have hq : (star w ⬝ᵥ (S0 + (ε : ℂ) • S).mulVec w).re = hHε.eigenvalues i := by
      rw [eigenvec_mulVec hHε i, dotProduct_smul, hw1, smul_eq_mul, mul_one, Complex.ofReal_re]
    have h := hquad w
    rw [hsum, mul_one, hq] at h
    exact h
  exact ⟨⟨hpsd, fun i => lt_of_lt_of_le hμ (heig_ge i)⟩, heig_ge⟩

/-! ### Section 2: General First and Second Variation (`bkmMetric_taylor_second`) -/

set_option maxHeartbeats 800000 in
private lemma bkm_integrand_taylor_bound {I : Type*} [Fintype I] [DecidableEq I]
    {X S Y G Gε : Matrix I I ℂ} {μ δ d ε t : ℝ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hd : 0 ≤ d) (ht0 : 0 ≤ t) (hε : |ε| ≤ δ)
    (hG_t : frobNorm G ≤ d * (μ + t)⁻¹) (hGε_t : frobNorm Gε ≤ d * (μ + t)⁻¹)
    (hneum : Gε = G - (ε : ℂ) • (G * S * G) + ((ε : ℂ) ^ 2) • (G * S * G * S * G) -
        ((ε : ℂ) ^ 3) • (G * S * G * S * G * S * Gε)) :
    let nX := frobNorm X
    let nY := frobNorm Y
    let nS := frobNorm S
    let M_op := (nX + nY + δ * nY + 1) * (nS * d * μ⁻¹ + 1) ^ 3 * d
    let K_rem := 16 * (δ + 1) ^ 3 * M_op ^ 2
    |(((X + (ε : ℂ) • Y) * Gε * (X + (ε : ℂ) • Y) * Gε).trace.re -
      ((X * G * X * G).trace.re +
       ε * ((2 : ℂ) • (Y * G * X * G) - (2 : ℂ) • (X * G * S * G * X * G)).trace.re +
       ε ^ 2 * (Y * G * Y * G + (2 : ℂ) • (X * G * X * G * S * G * S * G) +
         X * G * S * G * X * G * S * G - (2 : ℂ) • (Y * G * S * G * X * G) -
         (2 : ℂ) • (Y * G * X * G * S * G)).trace.re))| ≤
      K_rem * |ε| ^ 3 * ((μ + t) ^ 2)⁻¹ := by
  intro nX nY nS M_op K_rem
  have hinv_le : (μ + t)⁻¹ ≤ μ⁻¹ := inv_anti₀ hμ (by linarith)
  -- Write `Xε = X + ε Y`, `Gε = G0 + ε G1 + ε^2 G2 + ε^3 G3` with
  -- `G1 = -(G S G)`, `G2 = G S G S G`, `G3 = -(G S G S G S Gε)`.
  set G1 := -(G * S * G)
  set G2 := G * S * G * S * G
  set G3 := -(G * S * G * S * G * S * Gε)
  have hGε_eq : Gε = G + (ε : ℂ) • G1 + ((ε : ℂ) ^ 2) • G2 + ((ε : ℂ) ^ 3) • G3 := by
    rw [hneum]; simp only [G1, G2, G3, smul_neg, sub_eq_add_neg]
  -- Exact algebraic expansion of `Tr[(X + ε Y) Gε (X + ε Y) Gε] - (A0 + ε A1 + ε^2 A2)`:
  -- Collecting terms of degree ≥ 3 in `ε` using `Matrix.trace_mul_comm` for the degree 1 and 2 terms!
  have hcyc_YX : (X * G * Y * G).trace = (Y * G * X * G).trace := by
    have := Matrix.trace_mul_comm (X * G) (Y * G); simpa only [Matrix.mul_assoc] using this
  have hcyc_1 : (X * G1 * X * G).trace = -(X * G * S * G * X * G).trace := by
    simp only [G1, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
  have hcyc_2 : (X * G * X * G1).trace = -(X * G * S * G * X * G).trace := by
    have := Matrix.trace_mul_comm (X * G) (X * G1)
    simp only [G1, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc] at this ⊢
    exact this
  have hcyc_2a : (X * G2 * X * G).trace = (X * G * X * G * S * G * S * G).trace := by
    have := Matrix.trace_mul_comm (X * G * S * G * S * G) (X * G)
    simpa only [G2, Matrix.mul_assoc] using this
  have hcyc_2b : (X * G * X * G2).trace = (X * G * X * G * S * G * S * G).trace := by
    simp only [G2, Matrix.mul_assoc]
  have hcyc_2c : (X * G1 * X * G1).trace = (X * G * S * G * X * G * S * G).trace := by
    simp only [G1, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have hcyc_2d : (Y * G1 * X * G).trace = -(Y * G * S * G * X * G).trace := by
    simp only [G1, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
  have hcyc_2e : (X * G * Y * G1).trace = -(Y * G * S * G * X * G).trace := by
    have := Matrix.trace_mul_comm (X * G) (Y * G1)
    simp only [G1, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc] at this ⊢
    exact this
  have hcyc_2f : (Y * G * X * G1).trace = -(Y * G * X * G * S * G).trace := by
    simp only [G1, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
  have hcyc_2g : (X * G1 * Y * G).trace = -(Y * G * X * G * S * G).trace := by
    have := Matrix.trace_mul_comm (X * G1) (Y * G)
    simp only [G1, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc] at this ⊢
    exact this
  -- Decompose `A(ε) := (X + ε Y) * Gε` as `P0 + ε P1 + ε^2 P2 + ε^3 P3`!
  set P0 := X * G
  set P1 := X * G1 + Y * G
  set P2 := X * G2 + Y * G1
  set P3 := X * G3 + Y * G2 + (ε : ℂ) • (Y * G3)
  have hXGε : (X + (ε : ℂ) • Y) * Gε =
      P0 + (ε : ℂ) • P1 + ((ε : ℂ) ^ 2) • P2 + ((ε : ℂ) ^ 3) • P3 := by
    rw [hGε_eq]
    simp only [P0, P1, P2, P3, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_smul]
    have h4 : (ε : ℂ) ^ 3 * (ε : ℂ) = (ε : ℂ) * (ε : ℂ) ^ 3 := mul_comm _ _
    have h3 : (ε : ℂ) ^ 2 * (ε : ℂ) = (ε : ℂ) ^ 3 := by ring
    have h2 : (ε : ℂ) * (ε : ℂ) = (ε : ℂ) ^ 2 := by ring
    rw [h2, h3]
    abel
  have hsq_exp : ((X + (ε : ℂ) • Y) * Gε * (X + (ε : ℂ) • Y) * Gε).trace =
      (P0 * P0).trace +
      (ε : ℂ) * (P0 * P1 + P1 * P0).trace +
      (ε : ℂ) ^ 2 * (P0 * P2 + P1 * P1 + P2 * P0).trace +
      (ε : ℂ) ^ 3 * (P0 * P3 + P1 * P2 + P2 * P1 + P3 * P0 +
        (ε : ℂ) • (P1 * P3 + P2 * P2 + P3 * P1) +
        ((ε : ℂ) ^ 2) • (P2 * P3 + P3 * P2) +
        ((ε : ℂ) ^ 3) • (P3 * P3)).trace := by
    have hmul : (X + (ε : ℂ) • Y) * Gε * (X + (ε : ℂ) • Y) * Gε =
        ((X + (ε : ℂ) • Y) * Gε) * ((X + (ε : ℂ) • Y) * Gε) := by simp only [Matrix.mul_assoc]
    rw [hmul, hXGε]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    ring
  have hdeg0 : (P0 * P0).trace = (X * G * X * G).trace := by simp only [P0, Matrix.mul_assoc]
  have hdeg1 : (P0 * P1 + P1 * P0).trace =
      ((2 : ℂ) • (Y * G * X * G) - (2 : ℂ) • (X * G * S * G * X * G)).trace := by
    simp only [P0, P1, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
    simp only [P0, Matrix.mul_assoc] at hcyc_YX hcyc_1 hcyc_2
    rw [hcyc_YX, hcyc_1, hcyc_2]; ring
  have hdeg2 : (P0 * P2 + P1 * P1 + P2 * P0).trace =
      (Y * G * Y * G + (2 : ℂ) • (X * G * X * G * S * G * S * G) +
       X * G * S * G * X * G * S * G - (2 : ℂ) • (Y * G * S * G * X * G) -
       (2 : ℂ) • (Y * G * X * G * S * G)).trace := by
    simp only [P0, P1, P2, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
    simp only [P0, Matrix.mul_assoc] at hcyc_2a hcyc_2b hcyc_2c hcyc_2d hcyc_2e hcyc_2f hcyc_2g
    rw [hcyc_2a, hcyc_2b, hcyc_2c, hcyc_2d, hcyc_2e, hcyc_2f, hcyc_2g]; ring
  have hdiff_eq :
      (((X + (ε : ℂ) • Y) * Gε * (X + (ε : ℂ) • Y) * Gε).trace.re -
       ((X * G * X * G).trace.re +
        ε * ((2 : ℂ) • (Y * G * X * G) - (2 : ℂ) • (X * G * S * G * X * G)).trace.re +
        ε ^ 2 * (Y * G * Y * G + (2 : ℂ) • (X * G * X * G * S * G * S * G) +
          X * G * S * G * X * G * S * G - (2 : ℂ) • (Y * G * S * G * X * G) -
          (2 : ℂ) • (Y * G * X * G * S * G)).trace.re)) =
      ε ^ 3 * (P0 * P3 + P1 * P2 + P2 * P1 + P3 * P0 +
        (ε : ℂ) • (P1 * P3 + P2 * P2 + P3 * P1) +
        ((ε : ℂ) ^ 2) • (P2 * P3 + P3 * P2) +
        ((ε : ℂ) ^ 3) • (P3 * P3)).trace.re := by
    have hre := congrArg Complex.re hsq_exp
    rw [hdeg0, hdeg1, hdeg2] at hre
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ← Complex.ofReal_pow] at hre ⊢
    linarith
  rw [hdiff_eq, abs_mul, abs_pow]
  -- Bound each `frobNorm P_k ≤ M_op * (μ + t)⁻¹`!
  have hG_μ : frobNorm G ≤ d * μ⁻¹ := hG_t.trans (mul_le_mul_of_nonneg_left (hinv_le) hd)
  set q := nS * d * μ⁻¹
  have hq_nn : 0 ≤ q := mul_nonneg (mul_nonneg (frobNorm_nonneg S) hd) (inv_nonneg.mpr hμ.le)
  have hmt_pos : 0 < μ + t := by linarith
  have hnX_nn : 0 ≤ nX := frobNorm_nonneg X
  have hnY_nn : 0 ≤ nY := frobNorm_nonneg Y
  have hnS_nn : 0 ≤ nS := frobNorm_nonneg S
  have hMop_nn : 0 ≤ M_op := by positivity
  have hG1_t : frobNorm G1 ≤ q * d * (μ + t)⁻¹ := by
    have hneg : frobNorm G1 = frobNorm (G * S * G) := by
      unfold G1 frobNorm; congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp
    rw [hneg]
    calc frobNorm (G * S * G) ≤ frobNorm G * nS * frobNorm G :=
          (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _))
      _ ≤ (d * μ⁻¹) * nS * (d * (μ + t)⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hG_μ (frobNorm_nonneg _)) hG_t (frobNorm_nonneg _) (by positivity)
      _ = q * d * (μ + t)⁻¹ := by unfold q; ring
  have hG2_t : frobNorm G2 ≤ q ^ 2 * d * (μ + t)⁻¹ := by
    have h1 : frobNorm (G * S * G) ≤ q * d * μ⁻¹ :=
      ((frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _))).trans
        (by calc _ ≤ (d * μ⁻¹) * nS * (d * μ⁻¹) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hG_μ (frobNorm_nonneg _)) hG_μ (frobNorm_nonneg _) (by positivity)
          _ = q * d * μ⁻¹ := by unfold q; ring)
    calc frobNorm (G * S * G * S * G) ≤ frobNorm (G * S * G) * nS * frobNorm G :=
          (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _))
      _ ≤ (q * d * μ⁻¹) * nS * (d * (μ + t)⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (frobNorm_nonneg _)) hG_t (frobNorm_nonneg _) (by positivity)
      _ = q ^ 2 * d * (μ + t)⁻¹ := by unfold q; ring
  have hG3_t : frobNorm G3 ≤ q ^ 3 * d * (μ + t)⁻¹ := by
    have hneg : frobNorm G3 = frobNorm (G2 * S * Gε) := by
      unfold G3 G2 frobNorm; congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp
    rw [hneg]
    have h2μ : frobNorm G2 ≤ q ^ 2 * d * μ⁻¹ :=
      hG2_t.trans (mul_le_mul_of_nonneg_left (hinv_le) (by positivity))
    calc frobNorm (G2 * S * Gε) ≤ frobNorm G2 * nS * frobNorm Gε :=
          (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _))
      _ ≤ (q ^ 2 * d * μ⁻¹) * nS * (d * (μ + t)⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2μ (frobNorm_nonneg _)) hGε_t (frobNorm_nonneg _) (by positivity)
      _ = q ^ 3 * d * (μ + t)⁻¹ := by unfold q; ring
  have hfn_add : ∀ A B : Matrix I I ℂ, frobNorm (A + B) ≤ frobNorm A + frobNorm B := fun A B => by
    have h1 : ∀ i j, ‖(A + B) i j‖ ≤ ‖A i j‖ + ‖B i j‖ := fun i j => norm_add_le _ _
    have hcs : ∑ i : I, ∑ j : I, ‖A i j‖ * ‖B i j‖ ≤ frobNorm A * frobNorm B := by
      have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (I × I))
        (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
      simp only [Fintype.sum_prod_type] at this
      unfold frobNorm
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le this
    have hsq : frobNorm (A + B) ^ 2 ≤ (frobNorm A + frobNorm B) ^ 2 := by
      unfold frobNorm
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hAB : (Real.sqrt (∑ i : I, ∑ j : I, ‖A i j‖ ^ 2) + Real.sqrt (∑ i : I, ∑ j : I, ‖B i j‖ ^ 2)) ^ 2 =
          (∑ i : I, ∑ j : I, ‖A i j‖ ^ 2) + (∑ i : I, ∑ j : I, ‖B i j‖ ^ 2) +
          2 * (Real.sqrt (∑ i : I, ∑ j : I, ‖A i j‖ ^ 2) * Real.sqrt (∑ i : I, ∑ j : I, ‖B i j‖ ^ 2)) := by
        ring_nf
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rw [hAB]
      have hsum : ∑ i : I, ∑ j : I, ‖(A + B) i j‖ ^ 2 ≤
          (∑ i : I, ∑ j : I, ‖A i j‖ ^ 2) + (∑ i : I, ∑ j : I, ‖B i j‖ ^ 2) +
          2 * ∑ i : I, ∑ j : I, ‖A i j‖ * ‖B i j‖ := by
        have : ∑ i : I, ∑ j : I, ‖(A + B) i j‖ ^ 2 ≤
            ∑ i : I, ∑ j : I, (‖A i j‖ ^ 2 + ‖B i j‖ ^ 2 + 2 * (‖A i j‖ * ‖B i j‖)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            have := pow_le_pow_left₀ (norm_nonneg _) (h1 i j) 2
            linarith [sq (‖A i j‖ + ‖B i j‖)]
        simpa only [Finset.sum_add_distrib, Finset.mul_sum] using this
      unfold frobNorm at hcs
      linarith
    nlinarith [frobNorm_nonneg (A + B), frobNorm_nonneg A, frobNorm_nonneg B]
  have hfn_smul : ∀ (c : ℝ) (A : Matrix I I ℂ), frobNorm ((c : ℂ) • A) = |c| * frobNorm A := fun c A => by
    unfold frobNorm
    have h : ∑ i : I, ∑ j : I, ‖((c : ℂ) • A) i j‖ ^ 2 = c ^ 2 * ∑ i : I, ∑ j : I, ‖A i j‖ ^ 2 := by
      simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs, Finset.mul_sum]
    rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  have hq1_le : ∀ k : ℕ, k ≤ 3 → q ^ k ≤ (q + 1) ^ 3 := fun k hk =>
    le_trans (pow_le_pow_left₀ hq_nn (by linarith) k) (pow_le_pow_right₀ (by linarith) hk)
  have hP0_bd : frobNorm P0 ≤ M_op * (μ + t)⁻¹ := by
    have h1 := (frobNorm_mul_le X G).trans (mul_le_mul_of_nonneg_left hG_t (frobNorm_nonneg _))
    have h2 : nX * d ≤ M_op := by
      have hq3 : (1 : ℝ) ≤ (q + 1) ^ 3 := one_le_pow₀ (by linarith)
      have : nX * 1 * d ≤ (nX + nY + δ * nY + 1) * (q + 1) ^ 3 * d :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [frobNorm_nonneg Y, mul_nonneg hδ.le (frobNorm_nonneg Y)]) hq3 zero_le_one (by positivity)) hd
      simpa only [mul_one] using this
    calc frobNorm P0 ≤ (nX * d) * (μ + t)⁻¹ := by linarith
      _ ≤ M_op * (μ + t)⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
  have hP1_bd : frobNorm P1 ≤ M_op * (μ + t)⁻¹ := by
    have ha := (frobNorm_mul_le X G1).trans (mul_le_mul_of_nonneg_left hG1_t (frobNorm_nonneg _))
    have hb := (frobNorm_mul_le Y G).trans (mul_le_mul_of_nonneg_left hG_t (frobNorm_nonneg _))
    have hsum : nX * q * d + nY * d ≤ M_op := by
      have hq1 : q ≤ (q + 1) ^ 3 := by simpa using hq1_le 1 (by norm_num)
      have hq0 : (1 : ℝ) ≤ (q + 1) ^ 3 := one_le_pow₀ (by linarith)
      calc nX * q * d + nY * d
          ≤ nX * (q + 1) ^ 3 * d + nY * (q + 1) ^ 3 * d :=
            add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 hnX_nn) hd)
              (mul_le_mul_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hq0 hnY_nn) hd)
        _ = (nX + nY) * (q + 1) ^ 3 * d := by ring
        _ ≤ M_op := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hδ.le hnY_nn]) (by positivity)) hd
    calc frobNorm P1 ≤ frobNorm (X * G1) + frobNorm (Y * G) := hfn_add (X * G1) (Y * G)
      _ ≤ (nX * q * d + nY * d) * (μ + t)⁻¹ :=
          (add_le_add ha hb).trans_eq (by dsimp only [nX, nY]; ring)
      _ ≤ M_op * (μ + t)⁻¹ := mul_le_mul_of_nonneg_right hsum (by positivity)
  have hP2_bd : frobNorm P2 ≤ M_op * (μ + t)⁻¹ := by
    have ha := (frobNorm_mul_le X G2).trans (mul_le_mul_of_nonneg_left hG2_t hnX_nn)
    have hb := (frobNorm_mul_le Y G1).trans (mul_le_mul_of_nonneg_left hG1_t hnY_nn)
    have hsum : nX * q ^ 2 * d + nY * q * d ≤ M_op := by
      have hq2 : q ^ 2 ≤ (q + 1) ^ 3 := hq1_le 2 (by norm_num)
      have hq1 : q ≤ (q + 1) ^ 3 := by simpa using hq1_le 1 (by norm_num)
      calc nX * q ^ 2 * d + nY * q * d
          ≤ nX * (q + 1) ^ 3 * d + nY * (q + 1) ^ 3 * d :=
            add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq2 hnX_nn) hd)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 hnY_nn) hd)
        _ = (nX + nY) * (q + 1) ^ 3 * d := by ring
        _ ≤ M_op := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hδ.le hnY_nn]) (by positivity)) hd
    calc frobNorm P2 ≤ frobNorm (X * G2) + frobNorm (Y * G1) := hfn_add (X * G2) (Y * G1)
      _ ≤ (nX * q ^ 2 * d + nY * q * d) * (μ + t)⁻¹ :=
          (add_le_add ha hb).trans_eq (by dsimp only [nX, nY]; ring)
      _ ≤ M_op * (μ + t)⁻¹ := mul_le_mul_of_nonneg_right hsum (by positivity)
  have hP3_bd : frobNorm P3 ≤ M_op * (μ + t)⁻¹ := by
    have ha := (frobNorm_mul_le X G3).trans (mul_le_mul_of_nonneg_left hG3_t hnX_nn)
    have hb := (frobNorm_mul_le Y G2).trans (mul_le_mul_of_nonneg_left hG2_t hnY_nn)
    have hc0 : frobNorm (Y * G3) ≤ nY * q ^ 3 * d * (μ + t)⁻¹ :=
      ((frobNorm_mul_le Y G3).trans (mul_le_mul_of_nonneg_left hG3_t hnY_nn)).trans_eq (by dsimp only [nY]; ring)
    have hc : frobNorm ((ε : ℂ) • (Y * G3)) ≤ δ * (nY * q ^ 3 * d * (μ + t)⁻¹) := by
      rw [hfn_smul]
      exact mul_le_mul hε hc0 (frobNorm_nonneg _) hδ.le
    have hsum : nX * q ^ 3 * d + nY * q ^ 2 * d + δ * (nY * q ^ 3 * d) ≤ M_op := by
      have hq3 : q ^ 3 ≤ (q + 1) ^ 3 := hq1_le 3 le_rfl
      have hq2 : q ^ 2 ≤ (q + 1) ^ 3 := hq1_le 2 (by norm_num)
      calc nX * q ^ 3 * d + nY * q ^ 2 * d + δ * (nY * q ^ 3 * d)
          ≤ nX * (q + 1) ^ 3 * d + nY * (q + 1) ^ 3 * d + δ * nY * (q + 1) ^ 3 * d := by
            have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq3 hnX_nn) hd
            have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq2 hnY_nn) hd
            have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq3 (mul_nonneg hδ.le hnY_nn)) hd
            linarith
        _ = (nX + nY + δ * nY) * (q + 1) ^ 3 * d := by ring
        _ ≤ M_op := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hd
    calc frobNorm P3 ≤ frobNorm (X * G3) + frobNorm (Y * G2) + frobNorm ((ε : ℂ) • (Y * G3)) :=
          (hfn_add (X * G3 + Y * G2) ((ε : ℂ) • (Y * G3))).trans
            (add_le_add (hfn_add (X * G3) (Y * G2)) le_rfl)
      _ ≤ (nX * q ^ 3 * d + nY * q ^ 2 * d + δ * (nY * q ^ 3 * d)) * (μ + t)⁻¹ :=
          (add_le_add (add_le_add ha hb) hc).trans_eq (by dsimp only [nX, nY]; ring)
      _ ≤ M_op * (μ + t)⁻¹ := mul_le_mul_of_nonneg_right hsum (by positivity)
  -- Every product `(P_i * P_j).trace.re` has `|·| ≤ M_op^2 * ((μ + t)^2)⁻¹`!
  have hPP : ∀ A B : Matrix I I ℂ, frobNorm A ≤ M_op * (μ + t)⁻¹ → frobNorm B ≤ M_op * (μ + t)⁻¹ →
      |(A * B).trace.re| ≤ M_op ^ 2 * ((μ + t) ^ 2)⁻¹ := fun A B hA hB => by
    calc |(A * B).trace.re| ≤ frobNorm A * frobNorm B := abs_trace_re_mul_le A B
      _ ≤ (M_op * (μ + t)⁻¹) * (M_op * (μ + t)⁻¹) := mul_le_mul hA hB (frobNorm_nonneg _) (by positivity)
      _ = M_op ^ 2 * ((μ + t) ^ 2)⁻¹ := by rw [← inv_pow]; ring
  have hδ_pow : ∀ k : ℕ, k ≤ 3 → |ε| ^ k ≤ (δ + 1) ^ 3 := fun k hk =>
    le_trans (pow_le_pow_left₀ (abs_nonneg ε) (by linarith) k) (pow_le_pow_right₀ (by linarith) hk)
  have hrem_bd : |(P0 * P3 + P1 * P2 + P2 * P1 + P3 * P0 +
        (ε : ℂ) • (P1 * P3 + P2 * P2 + P3 * P1) +
        ((ε : ℂ) ^ 2) • (P2 * P3 + P3 * P2) +
        ((ε : ℂ) ^ 3) • (P3 * P3)).trace.re| ≤
      K_rem * ((μ + t) ^ 2)⁻¹ := by
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← Complex.ofReal_pow]
    have htri : ∀ a1 a2 a3 a4 b1 b2 b3 c1 c2 d1 : ℝ,
        |a1 + a2 + a3 + a4 + ε * (b1 + b2 + b3) + ε ^ 2 * (c1 + c2) + ε ^ 3 * d1| ≤
        |a1| + |a2| + |a3| + |a4| + |ε| * (|b1| + |b2| + |b3|) +
        |ε| ^ 2 * (|c1| + |c2|) + |ε| ^ 3 * |d1| := by
      intro a1 a2 a3 a4 b1 b2 b3 c1 c2 d1
      have h1 := abs_add_le (a1 + a2 + a3 + a4 + ε * (b1 + b2 + b3) + ε ^ 2 * (c1 + c2)) (ε ^ 3 * d1)
      have h2 := abs_add_le (a1 + a2 + a3 + a4 + ε * (b1 + b2 + b3)) (ε ^ 2 * (c1 + c2))
      have h3 := abs_add_le (a1 + a2 + a3 + a4) (ε * (b1 + b2 + b3))
      have h4 := abs_add_le (a1 + a2 + a3) a4
      have h5 := abs_add_le (a1 + a2) a3
      have h6 := abs_add_le a1 a2
      have h7 := abs_add_le (b1 + b2) b3
      have h8 := abs_add_le b1 b2
      have h9 := abs_add_le c1 c2
      rw [abs_mul, abs_pow] at h1
      rw [abs_mul, abs_pow] at h2
      rw [abs_mul] at h3
      nlinarith [abs_nonneg ε, sq_nonneg |ε|]
    have h03 := hPP P0 P3 hP0_bd hP3_bd
    have h12 := hPP P1 P2 hP1_bd hP2_bd
    have h21 := hPP P2 P1 hP2_bd hP1_bd
    have h30 := hPP P3 P0 hP3_bd hP0_bd
    have h13 := hPP P1 P3 hP1_bd hP3_bd
    have h22 := hPP P2 P2 hP2_bd hP2_bd
    have h31 := hPP P3 P1 hP3_bd hP1_bd
    have h23 := hPP P2 P3 hP2_bd hP3_bd
    have h32 := hPP P3 P2 hP3_bd hP2_bd
    have h33 := hPP P3 P3 hP3_bd hP3_bd
    have he0 : (1 : ℝ) ≤ (δ + 1) ^ 3 := one_le_pow₀ (by linarith)
    have he1 : |ε| ≤ (δ + 1) ^ 3 := by simpa using hδ_pow 1 (by norm_num)
    have he2 : |ε| ^ 2 ≤ (δ + 1) ^ 3 := hδ_pow 2 (by norm_num)
    have he3 : |ε| ^ 3 ≤ (δ + 1) ^ 3 := hδ_pow 3 le_rfl
    have hstep := htri (P0 * P3).trace.re (P1 * P2).trace.re (P2 * P1).trace.re (P3 * P0).trace.re
      (P1 * P3).trace.re (P2 * P2).trace.re (P3 * P1).trace.re
      (P2 * P3).trace.re (P3 * P2).trace.re (P3 * P3).trace.re
    set U := M_op ^ 2 * ((μ + t) ^ 2)⁻¹
    have hU : 0 ≤ U := by positivity
    have hb : |(P0 * P3).trace.re| + |(P1 * P2).trace.re| + |(P2 * P1).trace.re| + |(P3 * P0).trace.re| +
        |ε| * (|(P1 * P3).trace.re| + |(P2 * P2).trace.re| + |(P3 * P1).trace.re|) +
        |ε| ^ 2 * (|(P2 * P3).trace.re| + |(P3 * P2).trace.re|) +
        |ε| ^ 3 * |(P3 * P3).trace.re| ≤ 10 * (δ + 1) ^ 3 * U := by
      have ha4 : |(P0 * P3).trace.re| + |(P1 * P2).trace.re| + |(P2 * P1).trace.re| + |(P3 * P0).trace.re| ≤
          4 * ((δ + 1) ^ 3 * U) := by
        have h4U : 4 * U ≤ 4 * ((δ + 1) ^ 3 * U) :=
          mul_le_mul_of_nonneg_left (by simpa only [one_mul] using mul_le_mul_of_nonneg_right he0 hU) (by norm_num)
        linarith
      have hb3 : |ε| * (|(P1 * P3).trace.re| + |(P2 * P2).trace.re| + |(P3 * P1).trace.re|) ≤
          3 * ((δ + 1) ^ 3 * U) := by
        have h1 : |(P1 * P3).trace.re| + |(P2 * P2).trace.re| + |(P3 * P1).trace.re| ≤ 3 * U := by linarith
        have h2 := mul_le_mul he1 h1 (by positivity) (by positivity)
        linarith
      have hc2 : |ε| ^ 2 * (|(P2 * P3).trace.re| + |(P3 * P2).trace.re|) ≤
          2 * ((δ + 1) ^ 3 * U) := by
        have h1 : |(P2 * P3).trace.re| + |(P3 * P2).trace.re| ≤ 2 * U := by linarith
        have h2 := mul_le_mul he2 h1 (by positivity) (by positivity)
        linarith
      have hd1 : |ε| ^ 3 * |(P3 * P3).trace.re| ≤ 1 * ((δ + 1) ^ 3 * U) := by
        have h2 := mul_le_mul he3 h33 (abs_nonneg _) (by positivity)
        linarith
      linarith
    have h10 : 10 * (δ + 1) ^ 3 * U ≤ K_rem * ((μ + t) ^ 2)⁻¹ := by
      have hpos : 0 ≤ (δ + 1) ^ 3 * M_op ^ 2 * ((μ + t) ^ 2)⁻¹ := by positivity
      have h1 : 10 * (δ + 1) ^ 3 * U = 10 * ((δ + 1) ^ 3 * M_op ^ 2 * ((μ + t) ^ 2)⁻¹) := by
        dsimp only [U]; ring
      have h2 : K_rem * ((μ + t) ^ 2)⁻¹ = 16 * ((δ + 1) ^ 3 * M_op ^ 2 * ((μ + t) ^ 2)⁻¹) := by
        dsimp only [K_rem]; ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right (by norm_num : (10 : ℝ) ≤ 16) hpos
    linarith
  calc |ε| ^ 3 * |(P0 * P3 + P1 * P2 + P2 * P1 + P3 * P0 +
          (ε : ℂ) • (P1 * P3 + P2 * P2 + P3 * P1) +
          ((ε : ℂ) ^ 2) • (P2 * P3 + P3 * P2) +
          ((ε : ℂ) ^ 3) • (P3 * P3)).trace.re|
      ≤ |ε| ^ 3 * (K_rem * ((μ + t) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hrem_bd (pow_nonneg (abs_nonneg ε) 3)
    _ = K_rem * |ε| ^ 3 * ((μ + t) ^ 2)⁻¹ := by ring

private lemma continuousOn_posResolvent {I : Type*} [Fintype I] [DecidableEq I]
    {M0 : Matrix I I ℂ} (hM0 : IsStrictlyPos M0) :
    ContinuousOn (fun t : ℝ => posResolvent M0 t) (Set.Ioi 0) := by
  have hH := hM0.1.1
  have hspec := spectral_decomp_mat hH
  have hU1 : (hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix I I ℂ) = 1 :=
    hH.eigenvectorUnitary.2.1
  have hU2 : (hH.eigenvectorUnitary : Matrix I I ℂ) * (hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ = 1 :=
    hH.eigenvectorUnitary.2.2
  generalize (hH.eigenvectorUnitary : Matrix I I ℂ) = U at hspec hU1 hU2
  have heq : Set.EqOn (fun t : ℝ => posResolvent M0 t)
      (fun t : ℝ => U * Matrix.diagonal (fun i => (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * Uᴴ) (Set.Ioi 0) := by
    intro t ht
    refine posResolvent_eq_of_mul_right hM0 (le_of_lt ht) ?_
    have hadd : M0 + (t : ℂ) • (1 : Matrix I I ℂ) =
        U * Matrix.diagonal (fun i => ((hH.eigenvalues i + t : ℝ) : ℂ)) * Uᴴ := by
      have ht1 : (t : ℂ) • (1 : Matrix I I ℂ) = U * Matrix.diagonal (fun _ : I => (t : ℂ)) * Uᴴ := by
        have hd : Matrix.diagonal (fun _ : I => (t : ℂ)) = (t : ℂ) • (1 : Matrix I I ℂ) := by
          ext p q; by_cases h : p = q <;> simp [h]
        rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU2]
      conv_lhs => arg 1; rw [hspec]
      rw [ht1, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext p q; by_cases h : p = q <;> simp [h]
    rw [hadd]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have h1 : Matrix.diagonal (fun i => ((hH.eigenvalues i + t : ℝ) : ℂ) * (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [← Matrix.diagonal_one]; congr 1; ext i
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith [hM0.2 i, Set.mem_Ioi.mp ht]), Complex.ofReal_one]
    rw [h1, Matrix.one_mul, hU2]
  refine ContinuousOn.congr ?_ heq
  refine (continuousOn_const.mul ?_).mul continuousOn_const
  refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.diagonal_apply_eq]
    exact Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
        show hH.eigenvalues a + t ≠ 0
        exact ne_of_gt (by linarith [hM0.2 a, Set.mem_Ioi.mp ht]))
  · simp only [Matrix.diagonal_apply_ne _ hab]; exact continuousOn_const

private lemma integrableOn_trace_re_of_bound {I : Type*} [Fintype I] [DecidableEq I]
    {μ : ℝ} (hμ : 0 < μ) (M : ℝ → Matrix I I ℂ) (hcont : ContinuousOn M (Set.Ioi 0))
    (K : ℝ) (hK : ∀ t ∈ Set.Ioi (0 : ℝ), |(M t).trace.re| ≤ K * ((μ + t) ^ 2)⁻¹) :
    IntegrableOn (fun t => (M t).trace.re) (Set.Ioi 0) := by
  have hm : AEStronglyMeasurable (fun t => (M t).trace.re) (volume.restrict (Set.Ioi 0)) := by
    have hct : ContinuousOn (fun t => (M t).trace.re) (Set.Ioi 0) := by
      have : Continuous (fun A : Matrix I I ℂ => A.trace.re) := by
        simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
        fun_prop
      exact this.comp_continuousOn hcont
    exact hct.aestronglyMeasurable measurableSet_Ioi
  refine ((integrableOn_Ioi_inv_pow (c := μ) hμ le_rfl).const_mul |K|).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs]
  calc |(M t).trace.re| ≤ K * ((μ + t) ^ 2)⁻¹ := hK t ht
    _ ≤ |K| * ((μ + t) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)

private lemma integrableOn_bkm_monomial2 {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {S0 A B : Matrix I I ℂ} {μ : ℝ} (hS0 : IsStrictlyPos S0) (hμ : 0 < μ)
    (hmin0 : ∀ i : I, 2 * μ ≤ hS0.1.1.eigenvalues i) :
    IntegrableOn (fun t : ℝ => (A * posResolvent S0 t * B * posResolvent S0 t).trace.re) (Set.Ioi 0) := by
  set d : ℝ := Real.sqrt (Fintype.card I)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hG_bd : ∀ t : ℝ, 0 ≤ t → frobNorm (posResolvent S0 t) ≤ d * (μ + t)⁻¹ := fun t ht =>
    frobNorm_posResolvent_le hS0 hμ (fun i => by linarith [hmin0 i]) ht
  have hG := continuousOn_posResolvent hS0
  refine integrableOn_trace_re_of_bound hμ _ (((continuousOn_const.mul hG).mul continuousOn_const).mul hG)
    (frobNorm A * frobNorm B * d ^ 2) fun t ht => ?_
  have ht0 : 0 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
  have h1 : frobNorm (A * posResolvent S0 t) ≤ frobNorm A * (d * (μ + t)⁻¹) :=
    (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hG_bd t ht0) (frobNorm_nonneg _))
  have h2 : frobNorm (B * posResolvent S0 t) ≤ frobNorm B * (d * (μ + t)⁻¹) :=
    (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hG_bd t ht0) (frobNorm_nonneg _))
  rw [show A * posResolvent S0 t * B * posResolvent S0 t =
      (A * posResolvent S0 t) * (B * posResolvent S0 t) by simp only [Matrix.mul_assoc]]
  have hnn : 0 ≤ frobNorm A * (d * (μ + t)⁻¹) :=
    mul_nonneg (frobNorm_nonneg _) (mul_nonneg hd (inv_nonneg.mpr (by linarith)))
  calc _ ≤ _ := (abs_trace_re_mul_le _ _).trans (mul_le_mul h1 h2 (frobNorm_nonneg _) hnn)
    _ = _ := by rw [← inv_pow]; ring

private lemma integrableOn_bkm_monomial3 {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {S0 A B C : Matrix I I ℂ} {μ : ℝ} (hS0 : IsStrictlyPos S0) (hμ : 0 < μ)
    (hmin0 : ∀ i : I, 2 * μ ≤ hS0.1.1.eigenvalues i) :
    IntegrableOn (fun t : ℝ =>
      (A * posResolvent S0 t * B * posResolvent S0 t * C * posResolvent S0 t).trace.re) (Set.Ioi 0) := by
  set d : ℝ := Real.sqrt (Fintype.card I)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hG_bd : ∀ t : ℝ, 0 ≤ t → frobNorm (posResolvent S0 t) ≤ d * (μ + t)⁻¹ := fun t ht =>
    frobNorm_posResolvent_le hS0 hμ (fun i => by linarith [hmin0 i]) ht
  have hG := continuousOn_posResolvent hS0
  refine integrableOn_trace_re_of_bound hμ _
    (((((continuousOn_const.mul hG).mul continuousOn_const).mul hG).mul continuousOn_const).mul hG)
    (frobNorm A * frobNorm B * frobNorm C * d ^ 3 * μ⁻¹) fun t ht => ?_
  have ht0 : 0 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
  have hGμ : frobNorm (posResolvent S0 t) ≤ d * μ⁻¹ :=
    (hG_bd t ht0).trans (mul_le_mul_of_nonneg_left (inv_anti₀ hμ (by linarith)) hd)
  have hA : frobNorm (A * posResolvent S0 t) ≤ frobNorm A * (d * (μ + t)⁻¹) :=
    (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hG_bd t ht0) (frobNorm_nonneg _))
  have hB : frobNorm (B * posResolvent S0 t) ≤ frobNorm B * (d * μ⁻¹) :=
    (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hGμ (frobNorm_nonneg _))
  have hC : frobNorm (C * posResolvent S0 t) ≤ frobNorm C * (d * (μ + t)⁻¹) :=
    (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hG_bd t ht0) (frobNorm_nonneg _))
  have hnnA : 0 ≤ frobNorm A * (d * (μ + t)⁻¹) :=
    mul_nonneg (frobNorm_nonneg _) (mul_nonneg hd (inv_nonneg.mpr (by linarith)))
  have hAB : frobNorm ((A * posResolvent S0 t) * (B * posResolvent S0 t)) ≤
      (frobNorm A * (d * (μ + t)⁻¹)) * (frobNorm B * (d * μ⁻¹)) :=
    (frobNorm_mul_le _ _).trans (mul_le_mul hA hB (frobNorm_nonneg _) hnnA)
  have hnnAB : 0 ≤ (frobNorm A * (d * (μ + t)⁻¹)) * (frobNorm B * (d * μ⁻¹)) :=
    mul_nonneg hnnA (mul_nonneg (frobNorm_nonneg _) (mul_nonneg hd (inv_nonneg.mpr hμ.le)))
  rw [show A * posResolvent S0 t * B * posResolvent S0 t * C * posResolvent S0 t =
      ((A * posResolvent S0 t) * (B * posResolvent S0 t)) * (C * posResolvent S0 t) by
      simp only [Matrix.mul_assoc]]
  calc _ ≤ _ := (abs_trace_re_mul_le _ _).trans (mul_le_mul hAB hC (frobNorm_nonneg _) hnnAB)
    _ = _ := by rw [← inv_pow]; ring

private lemma integrableOn_bkm_monomial4 {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {S0 A B C D : Matrix I I ℂ} {μ : ℝ} (hS0 : IsStrictlyPos S0) (hμ : 0 < μ)
    (hmin0 : ∀ i : I, 2 * μ ≤ hS0.1.1.eigenvalues i) :
    IntegrableOn (fun t : ℝ =>
      (A * posResolvent S0 t * B * posResolvent S0 t *
       C * posResolvent S0 t * D * posResolvent S0 t).trace.re) (Set.Ioi 0) := by
  set d : ℝ := Real.sqrt (Fintype.card I)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hG_bd : ∀ t : ℝ, 0 ≤ t → frobNorm (posResolvent S0 t) ≤ d * (μ + t)⁻¹ := fun t ht =>
    frobNorm_posResolvent_le hS0 hμ (fun i => by linarith [hmin0 i]) ht
  have hG := continuousOn_posResolvent hS0
  refine integrableOn_trace_re_of_bound hμ _
    (((((((continuousOn_const.mul hG).mul continuousOn_const).mul hG).mul continuousOn_const).mul hG).mul continuousOn_const).mul hG)
    (frobNorm A * frobNorm B * frobNorm C * frobNorm D * d ^ 4 * (μ⁻¹) ^ 2) fun t ht => ?_
  have ht0 : 0 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
  have hGμ : frobNorm (posResolvent S0 t) ≤ d * μ⁻¹ :=
    (hG_bd t ht0).trans (mul_le_mul_of_nonneg_left (inv_anti₀ hμ (by linarith)) hd)
  have hA : frobNorm (A * posResolvent S0 t) ≤ frobNorm A * (d * (μ + t)⁻¹) :=
    (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hG_bd t ht0) (frobNorm_nonneg _))
  have hB : frobNorm (B * posResolvent S0 t) ≤ frobNorm B * (d * (μ + t)⁻¹) :=
    (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hG_bd t ht0) (frobNorm_nonneg _))
  have hC : frobNorm (C * posResolvent S0 t) ≤ frobNorm C * (d * μ⁻¹) :=
    (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hGμ (frobNorm_nonneg _))
  have hD : frobNorm (D * posResolvent S0 t) ≤ frobNorm D * (d * μ⁻¹) :=
    (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hGμ (frobNorm_nonneg _))
  have hnnA : 0 ≤ frobNorm A * (d * (μ + t)⁻¹) :=
    mul_nonneg (frobNorm_nonneg _) (mul_nonneg hd (inv_nonneg.mpr (by linarith)))
  have hnnC : 0 ≤ frobNorm C * (d * μ⁻¹) :=
    mul_nonneg (frobNorm_nonneg _) (mul_nonneg hd (inv_nonneg.mpr hμ.le))
  have hAB : frobNorm ((A * posResolvent S0 t) * (B * posResolvent S0 t)) ≤
      (frobNorm A * (d * (μ + t)⁻¹)) * (frobNorm B * (d * (μ + t)⁻¹)) :=
    (frobNorm_mul_le _ _).trans (mul_le_mul hA hB (frobNorm_nonneg _) hnnA)
  have hCD : frobNorm ((C * posResolvent S0 t) * (D * posResolvent S0 t)) ≤
      (frobNorm C * (d * μ⁻¹)) * (frobNorm D * (d * μ⁻¹)) :=
    (frobNorm_mul_le _ _).trans (mul_le_mul hC hD (frobNorm_nonneg _) hnnC)
  have hnnAB : 0 ≤ (frobNorm A * (d * (μ + t)⁻¹)) * (frobNorm B * (d * (μ + t)⁻¹)) :=
    mul_nonneg hnnA (mul_nonneg (frobNorm_nonneg _) (mul_nonneg hd (inv_nonneg.mpr (by linarith))))
  rw [show A * posResolvent S0 t * B * posResolvent S0 t * C * posResolvent S0 t * D * posResolvent S0 t =
      ((A * posResolvent S0 t) * (B * posResolvent S0 t)) *
      ((C * posResolvent S0 t) * (D * posResolvent S0 t)) by simp only [Matrix.mul_assoc]]
  calc _ ≤ _ := (abs_trace_re_mul_le _ _).trans (mul_le_mul hAB hCD (frobNorm_nonneg _) hnnAB)
    _ = _ := by rw [← inv_pow]; ring

private lemma integrableOn_bkm_A012 {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {S0 X S Y : Matrix I I ℂ} {μ : ℝ} (hS0 : IsStrictlyPos S0) (hμ : 0 < μ)
    (hmin0 : ∀ i : I, 2 * μ ≤ hS0.1.1.eigenvalues i) :
    IntegrableOn (fun t : ℝ => (X * posResolvent S0 t * X * posResolvent S0 t).trace.re) (Set.Ioi 0) ∧
    IntegrableOn (fun t : ℝ =>
      ((2 : ℂ) • (Y * posResolvent S0 t * X * posResolvent S0 t) -
       (2 : ℂ) • (X * posResolvent S0 t * S * posResolvent S0 t * X * posResolvent S0 t)).trace.re) (Set.Ioi 0) ∧
    IntegrableOn (fun t : ℝ =>
      let G := posResolvent S0 t
      (Y * G * Y * G + (2 : ℂ) • (X * G * X * G * S * G * S * G) +
       X * G * S * G * X * G * S * G - (2 : ℂ) • (Y * G * S * G * X * G) -
       (2 : ℂ) • (Y * G * X * G * S * G)).trace.re) (Set.Ioi 0) := by
  have hI0 := integrableOn_bkm_monomial2 (A := X) (B := X) hS0 hμ hmin0
  have hI1 : IntegrableOn (fun t : ℝ =>
      ((2 : ℂ) • (Y * posResolvent S0 t * X * posResolvent S0 t) -
       (2 : ℂ) • (X * posResolvent S0 t * S * posResolvent S0 t * X * posResolvent S0 t)).trace.re) (Set.Ioi 0) := by
    have h1 := (integrableOn_bkm_monomial2 (A := Y) (B := X) hS0 hμ hmin0).const_mul 2
    have h2 := (integrableOn_bkm_monomial3 (A := X) (B := S) (C := X) hS0 hμ hmin0).const_mul 2
    refine (MeasureTheory.Integrable.sub h1 h2).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  have hI2 : IntegrableOn (fun t : ℝ =>
      let G := posResolvent S0 t
      (Y * G * Y * G + (2 : ℂ) • (X * G * X * G * S * G * S * G) +
       X * G * S * G * X * G * S * G - (2 : ℂ) • (Y * G * S * G * X * G) -
       (2 : ℂ) • (Y * G * X * G * S * G)).trace.re) (Set.Ioi 0) := by
    have h1 := integrableOn_bkm_monomial2 (A := Y) (B := Y) hS0 hμ hmin0
    have h2 := (integrableOn_bkm_monomial4 (A := X) (B := X) (C := S) (D := S) hS0 hμ hmin0).const_mul 2
    have h3 := integrableOn_bkm_monomial4 (A := X) (B := S) (C := X) (D := S) hS0 hμ hmin0
    have h4 := (integrableOn_bkm_monomial3 (A := Y) (B := S) (C := X) hS0 hμ hmin0).const_mul 2
    have h5 := (integrableOn_bkm_monomial3 (A := Y) (B := X) (C := S) hS0 hμ hmin0).const_mul 2
    have hsum := MeasureTheory.Integrable.sub
      (MeasureTheory.Integrable.sub
        (MeasureTheory.Integrable.add (MeasureTheory.Integrable.add h1 h2) h3) h4) h5
    refine hsum.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero]
  exact ⟨hI0, hI1, hI2⟩

set_option maxHeartbeats 1600000 in
/-- **General second-order Taylor expansion of `bkmMetric`** (Proposition 1, Part 3, Eq. (17)):
For any `S0 ≻ 0` and Hermitian `X, S, Y`, there exist `δ > 0` and `C ≥ 0` such that for all `|ε| ≤ δ`,
`|bkmMetric (X + ε Y) (S0 + ε S) - (bkmMetric X S0 + ε * bkmFirstVar S0 X S Y + ε^2 * bkmSecondVar S0 X S Y)| ≤ C * |ε|^3`. -/
theorem bkmMetric_taylor_second {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {S0 X S Y : Matrix I I ℂ} (hS0 : IsStrictlyPos S0)
    (hXH : X.IsHermitian) (hSH : S.IsHermitian) (hYH : Y.IsHermitian) :
    ∃ (δ C : ℝ), 0 < δ ∧ 0 ≤ C ∧
      ∀ ε : ℝ, |ε| ≤ δ →
        |bkmMetric (X + (ε : ℂ) • Y) (S0 + (ε : ℂ) • S) -
          (bkmMetric X S0 + ε * bkmFirstVar S0 X S Y + ε ^ 2 * bkmSecondVar S0 X S Y)| ≤
          C * |ε| ^ 3 := by
  obtain ⟨μ, δ, hμ, hδ, hmin0, hpert⟩ := isStrictlyPos_add_smul_lower hS0 hSH
  -- Integrability helper for `t ↦ (μ + t)^(-k)` (`k ≥ 2`)
  have hint_pow : ∀ k : ℕ, 2 ≤ k → IntegrableOn (fun t : ℝ => ((μ + t) ^ k)⁻¹) (Set.Ioi 0) :=
    fun k hk => by
      have h := integrableOn_Ioi_inv_pow (c := μ) hμ hk
      exact h
  -- Continuity of `posResolvent` in `t`: we bound each term pointwise by `M * (μ + t)^(-2)`!
  -- Actually, `bkmMetric` is an integral over `Ioi 0`, so let's expand the integrand pointwise using
  -- `resolvent_neumann_second`!
  set d : ℝ := Real.sqrt (Fintype.card I)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hG_bd : ∀ t : ℝ, 0 ≤ t → frobNorm (posResolvent S0 t) ≤ d * (μ + t)⁻¹ := fun t ht =>
    frobNorm_posResolvent_le hS0 hμ (fun i => by linarith [hmin0 i]) ht
  -- Uniform bound `C_int` on `|(rem integrand)(ε, t)| / |ε|^3 ≤ C_rem * ((μ + t)^2)⁻¹` for `|ε| ≤ δ`.
  set nX := frobNorm X
  set nY := frobNorm Y
  set nS := frobNorm S
  have hnX : 0 ≤ nX := frobNorm_nonneg X
  have hnY : 0 ≤ nY := frobNorm_nonneg Y
  have hnS : 0 ≤ nS := frobNorm_nonneg S
  -- Let `A0 = X G X G`, `A1 = 2 Y G X G - 2 X G S G X G`,
  -- `A2 = Y G Y G + 2 X G X G S G S G + X G S G X G S G - 2 Y G S G X G - 2 Y G X G S G`.
  -- By `resolvent_neumann_second`, `Gε = G - ε G S G + ε^2 G S G S G - ε^3 G S G S G S Gε`.
  -- Substituting into `(X + ε Y) Gε (X + ε Y) Gε` and taking trace (using cyclicity!) gives
  -- `Tr[(X + ε Y) Gε (X + ε Y) Gε] = Tr[A0] + ε Tr[A1] + ε^2 Tr[A2] + ε^3 R(ε, t)`!
  -- Even simpler: let `E3 := G S G S G S Gε` (so `Gε = G - ε G S G + ε^2 G S G S G - ε^3 E3`).
  -- Then `R(ε, t)` is an explicit finite sum of products of `X, Y, S, G, Gε` with at least 2 factors of `G`/`Gε`
  -- and powers of `ε` bounded by `δ^k`!
  -- Let's bound `frobNorm G ≤ d / (μ + t)` and `frobNorm Gε ≤ d / (μ + t)` and `(μ + t)⁻¹ ≤ μ⁻¹` for extra factors!
  have hinv_le : ∀ t : ℝ, 0 ≤ t → (μ + t)⁻¹ ≤ μ⁻¹ := fun t ht => inv_anti₀ hμ (by linarith)
  have hterm_int : ∀ (M : ℝ → Matrix I I ℂ), ContinuousOn M (Set.Ioi 0) →
      (∃ K : ℝ, ∀ t ∈ Set.Ioi (0 : ℝ), |(M t).trace.re| ≤ K * ((μ + t) ^ 2)⁻¹) →
      IntegrableOn (fun t => (M t).trace.re) (Set.Ioi 0) := by
    intro M hcont ⟨K, hK⟩
    have hm : AEStronglyMeasurable (fun t => (M t).trace.re) (volume.restrict (Set.Ioi 0)) := by
      have hct : ContinuousOn (fun t => (M t).trace.re) (Set.Ioi 0) := by
        have : Continuous (fun A : Matrix I I ℂ => A.trace.re) := by
          simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
          fun_prop
        exact this.comp_continuousOn hcont
      exact hct.aestronglyMeasurable measurableSet_Ioi
    refine ((hint_pow 2 le_rfl).const_mul |K|).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    calc |(M t).trace.re| ≤ K * ((μ + t) ^ 2)⁻¹ := hK t ht
      _ ≤ |K| * ((μ + t) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
  obtain ⟨hI0, hI1, hI2⟩ := integrableOn_bkm_A012 (X := X) (S := S) (Y := Y) hS0 hμ hmin0
  -- Now compute the uniform remainder constant `K_rem` from `Gε = G - ε G S G + ε^2 G S G S G - ε^3 G S G S G S Gε`!
  have hnX : 0 ≤ nX := frobNorm_nonneg X
  have hnY : 0 ≤ nY := frobNorm_nonneg Y
  have hnS : 0 ≤ nS := frobNorm_nonneg S
  set M_op := (nX + nY + δ * nY + 1) * (nS * d * μ⁻¹ + 1) ^ 3 * d
  set K_rem := 16 * (δ + 1) ^ 3 * M_op ^ 2
  have hM_nn : 0 ≤ M_op := by positivity
  have hK_nn : 0 ≤ K_rem := by positivity
  refine ⟨δ, K_rem * ∫ t in Set.Ioi (0 : ℝ), ((μ + t) ^ 2)⁻¹, hδ,
    mul_nonneg hK_nn (setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity), fun ε hε => ?_⟩
  obtain ⟨hSε, hminε⟩ := hpert ε hε
  have hGε_bd : ∀ t : ℝ, 0 ≤ t → frobNorm (posResolvent (S0 + (ε : ℂ) • S) t) ≤ d * (μ + t)⁻¹ :=
    fun t ht => frobNorm_posResolvent_le hSε hμ hminε ht
  have hIε : IntegrableOn (fun t : ℝ =>
      ((X + (ε : ℂ) • Y) * posResolvent (S0 + (ε : ℂ) • S) t *
       (X + (ε : ℂ) • Y) * posResolvent (S0 + (ε : ℂ) • S) t).trace.re) (Set.Ioi 0) :=
    hterm_int _ (by
      have hG := continuousOn_posResolvent hSε
      exact ((continuousOn_const.mul hG).mul continuousOn_const).mul hG)
      ⟨frobNorm (X + (ε : ℂ) • Y) ^ 2 * d ^ 2, fun t ht => by
        rw [show (X + (ε : ℂ) • Y) * posResolvent (S0 + (ε : ℂ) • S) t * (X + (ε : ℂ) • Y) * posResolvent (S0 + (ε : ℂ) • S) t =
          ((X + (ε : ℂ) • Y) * posResolvent (S0 + (ε : ℂ) • S) t) * ((X + (ε : ℂ) • Y) * posResolvent (S0 + (ε : ℂ) • S) t) by
          simp only [Matrix.mul_assoc]]
        have h := (frobNorm_mul_le (X + (ε : ℂ) • Y) (posResolvent (S0 + (ε : ℂ) • S) t)).trans
          (mul_le_mul_of_nonneg_left (hGε_bd t (le_of_lt ht)) (frobNorm_nonneg _))
        calc _ ≤ _ := (abs_trace_re_mul_le _ _).trans (mul_le_mul h h (frobNorm_nonneg _)
            (mul_nonneg (frobNorm_nonneg _) (mul_nonneg hd (inv_nonneg.mpr (by linarith [Set.mem_Ioi.mp ht])))))
          _ = _ := by rw [← inv_pow]; ring⟩
  -- Rewrite the LHS as a single integral over `Ioi 0`!
  have hXεH : (X + (ε : ℂ) • Y).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, hXH.eq, hYH.eq]
  rw [bkmMetric_eq_resolvent_integral hXεH hSε, bkmMetric_eq_resolvent_integral hXH hS0]
  unfold bkmFirstVar bkmSecondVar
  have hI01 : IntegrableOn (fun t : ℝ =>
      (X * posResolvent S0 t * X * posResolvent S0 t).trace.re +
      ε * ((2 : ℂ) • (Y * posResolvent S0 t * X * posResolvent S0 t) -
           (2 : ℂ) • (X * posResolvent S0 t * S * posResolvent S0 t * X * posResolvent S0 t)).trace.re)
      (Set.Ioi 0) := MeasureTheory.Integrable.add hI0 (hI1.const_mul ε)
  have hI012 : IntegrableOn (fun t : ℝ =>
      ((X * posResolvent S0 t * X * posResolvent S0 t).trace.re +
       ε * ((2 : ℂ) • (Y * posResolvent S0 t * X * posResolvent S0 t) -
            (2 : ℂ) • (X * posResolvent S0 t * S * posResolvent S0 t * X * posResolvent S0 t)).trace.re) +
      ε ^ 2 * (let G := posResolvent S0 t
        (Y * G * Y * G + (2 : ℂ) • (X * G * X * G * S * G * S * G) + X * G * S * G * X * G * S * G -
         (2 : ℂ) • (Y * G * S * G * X * G) - (2 : ℂ) • (Y * G * X * G * S * G)).trace.re))
      (Set.Ioi 0) := MeasureTheory.Integrable.add hI01 (hI2.const_mul (ε ^ 2))
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add hI0 (hI1.const_mul ε),
    ← MeasureTheory.integral_add hI01 (hI2.const_mul (ε ^ 2)),
    ← MeasureTheory.integral_sub hIε hI012]
  refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
  refine (MeasureTheory.setIntegral_mono_on
      (MeasureTheory.Integrable.sub hIε hI012).abs
      ((hint_pow 2 le_rfl).const_mul (K_rem * |ε| ^ 3)) measurableSet_Ioi fun t ht => ?_).trans ?_
  · have ht0 : 0 ≤ t := le_of_lt ht
    set G := posResolvent S0 t
    set Gε := posResolvent (S0 + (ε : ℂ) • S) t
    have hRA : G * (S0 + (t : ℂ) • 1) = 1 := posResolvent_mul_left hS0 ht0
    have hARε : ((S0 + (t : ℂ) • 1) + (ε : ℂ) • S) * Gε = 1 := by
      have h := posResolvent_mul_right hSε ht0
      rwa [show S0 + (ε : ℂ) • S + (t : ℂ) • 1 = (S0 + (t : ℂ) • 1) + (ε : ℂ) • S by abel] at h
    have hneum : Gε = G - (ε : ℂ) • (G * S * G) + ((ε : ℂ) ^ 2) • (G * S * G * S * G) -
        ((ε : ℂ) ^ 3) • (G * S * G * S * G * S * Gε) :=
      resolvent_neumann_second hRA hARε
    simpa only [Pi.sub_apply, M_op, K_rem, nX, nY, nS] using bkm_integrand_taylor_bound hμ hδ hd ht0 hε (hG_bd t ht0) (hGε_bd t ht0) hneum
  · rw [MeasureTheory.integral_const_mul]
    exact le_of_eq (by ring)

/-- **First derivative of `bkmMetric`** at `ε = 0` along any Hermitian direction `(S, Y)`:
`HasDerivAt (fun ε => bkmMetric (X + ε • Y) (S0 + ε • S)) (bkmFirstVar S0 X S Y) 0`. -/
theorem hasDerivAt_bkmMetric {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {S0 X S Y : Matrix I I ℂ} (hS0 : IsStrictlyPos S0)
    (hXH : X.IsHermitian) (hSH : S.IsHermitian) (hYH : Y.IsHermitian) :
    HasDerivAt (fun ε : ℝ => bkmMetric (X + (ε : ℂ) • Y) (S0 + (ε : ℂ) • S))
      (bkmFirstVar S0 X S Y) 0 := by
  obtain ⟨δ, C, hδ, hC, hbd⟩ := bkmMetric_taylor_second hS0 hXH hSH hYH
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Tendsto (fun ε : ℝ =>
      |bkmSecondVar S0 X S Y| * |ε| + C * |ε| ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Continuous (fun ε : ℝ => |bkmSecondVar S0 X S Y| * |ε| + C * |ε| ^ 2) := by fun_prop
    have hval : |bkmSecondVar S0 X S Y| * |(0 : ℝ)| + C * |(0 : ℝ)| ^ 2 = 0 := by simp
    rw [← hval]
    simpa using (h0.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]
  intro r hr
  have hev1 := (Metric.tendsto_nhds.mp hlim) r hr
  have hev2 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), |ε| ≤ δ ∧ ε ≠ 0 := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| < δ := by
      have : Metric.ball (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ
      filter_upwards [this] with ε hε
      simpa [Real.dist_eq] using hε
    exact (h1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin |>.mono fun ε ⟨h1, h2⟩ => ⟨h1.le, h2⟩
  filter_upwards [hev1, hev2] with ε h1 ⟨hεδ, hε0⟩
  rw [Real.dist_eq] at h1 ⊢
  simp only [sub_zero, abs_of_nonneg (by positivity : 0 ≤ |bkmSecondVar S0 X S Y| * |ε| + C * |ε| ^ 2)] at h1
  have h0_eq : X + ((0 : ℝ) : ℂ) • Y = X := by simp
  have h0_S : S0 + ((0 : ℝ) : ℂ) • S = S0 := by simp
  rw [smul_eq_mul, zero_add, h0_eq, h0_S]
  have hdiff : ε⁻¹ * (bkmMetric (X + (ε : ℂ) • Y) (S0 + (ε : ℂ) • S) - bkmMetric X S0) -
      bkmFirstVar S0 X S Y =
      (bkmMetric (X + (ε : ℂ) • Y) (S0 + (ε : ℂ) • S) -
        (bkmMetric X S0 + ε * bkmFirstVar S0 X S Y + ε ^ 2 * bkmSecondVar S0 X S Y)) / ε +
      ε * bkmSecondVar S0 X S Y := by
    field_simp [hε0]; ring
  rw [hdiff]
  have htri := abs_add_le
    ((bkmMetric (X + (ε : ℂ) • Y) (S0 + (ε : ℂ) • S) -
      (bkmMetric X S0 + ε * bkmFirstVar S0 X S Y + ε ^ 2 * bkmSecondVar S0 X S Y)) / ε)
    (ε * bkmSecondVar S0 X S Y)
  rw [abs_div, abs_mul] at htri
  have hdiv_le : |bkmMetric (X + (ε : ℂ) • Y) (S0 + (ε : ℂ) • S) -
      (bkmMetric X S0 + ε * bkmFirstVar S0 X S Y + ε ^ 2 * bkmSecondVar S0 X S Y)| / |ε| ≤ C * |ε| ^ 2 := by
    have hεpos : 0 < |ε| := abs_pos.mpr hε0
    rw [div_le_iff₀ hεpos]
    calc _ ≤ C * |ε| ^ 3 := hbd ε hεδ
      _ = C * |ε| ^ 2 * |ε| := by ring
  linarith

/-- **Exact second-order variation limit** (Proposition 1, Part 3, Eq. (17)):
`(J_BKM(X + ε Y ‖ S0 + ε S) - J_BKM(X ‖ S0) - ε c_1) / ε^2 → bkmSecondVar S0 X S Y` as `ε → 0`. -/
theorem tendsto_bkmMetric_second_var {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {S0 X S Y : Matrix I I ℂ} (hS0 : IsStrictlyPos S0)
    (hXH : X.IsHermitian) (hSH : S.IsHermitian) (hYH : Y.IsHermitian) :
    Tendsto (fun ε : ℝ =>
      (bkmMetric (X + (ε : ℂ) • Y) (S0 + (ε : ℂ) • S) -
        bkmMetric X S0 - ε * bkmFirstVar S0 X S Y) / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (bkmSecondVar S0 X S Y)) := by
  obtain ⟨δ, C, hδ, hC, hbd⟩ := bkmMetric_taylor_second hS0 hXH hSH hYH
  have hlim : Tendsto (fun ε : ℝ => C * |ε|) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Continuous (fun ε : ℝ => C * |ε|) := by fun_prop
    simpa using (h0.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]
  intro r hr
  have hev1 := (Metric.tendsto_nhds.mp hlim) r hr
  have hev2 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), |ε| ≤ δ ∧ ε ≠ 0 := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| < δ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ε hε
      simpa [Real.dist_eq] using hε
    exact (h1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin |>.mono fun ε ⟨h1, h2⟩ => ⟨h1.le, h2⟩
  filter_upwards [hev1, hev2] with ε h1 ⟨hεδ, hε0⟩
  rw [Real.dist_eq] at h1 ⊢
  simp only [sub_zero, abs_of_nonneg (mul_nonneg hC (abs_nonneg ε))] at h1
  have hdiff : (bkmMetric (X + (ε : ℂ) • Y) (S0 + (ε : ℂ) • S) -
      bkmMetric X S0 - ε * bkmFirstVar S0 X S Y) / ε ^ 2 - bkmSecondVar S0 X S Y =
      (bkmMetric (X + (ε : ℂ) • Y) (S0 + (ε : ℂ) • S) -
        (bkmMetric X S0 + ε * bkmFirstVar S0 X S Y + ε ^ 2 * bkmSecondVar S0 X S Y)) / ε ^ 2 := by
    field_simp [hε0]; ring
  rw [hdiff, abs_div, abs_pow, sq_abs]
  have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε0
  have hle : |bkmMetric (X + (ε : ℂ) • Y) (S0 + (ε : ℂ) • S) -
      (bkmMetric X S0 + ε * bkmFirstVar S0 X S Y + ε ^ 2 * bkmSecondVar S0 X S Y)| / ε ^ 2 ≤ C * |ε| := by
    rw [div_le_iff₀ hε2]
    calc _ ≤ C * |ε| ^ 3 := hbd ε hεδ
      _ = C * |ε| * |ε| ^ 2 := by ring
      _ = C * |ε| * ε ^ 2 := by rw [sq_abs]
  linarith

/-! ### Section 3: First Variation on the Commuting Manifold (Proposition 1, Part 2) -/

/-- **Proposition 1, Part 2 (Commuting manifold first variation)**:
For `S0 ≻ 0`, Hermitian `L` commuting with `S0` (`L * S0 = S0 * L`), and any Hermitian `S, Y`,
`bkmFirstVar S0 (L * S0) S Y = 2 Re Tr(L Y) - Re Tr(L^2 S)`.
When `L = L_R ⊗ I_B` and `S, Y` are images under a trace-preserving channel `id_R ⊗ M`,
this depends only on `Tr_B Y = Tr_A Y_in` and `Tr_B S = Tr_A S_in`, hence is independent of `M`. -/
theorem bkmFirstVar_commuting {I : Type*} [Fintype I] [DecidableEq I]
    {S0 L S Y : Matrix I I ℂ} (hS0 : IsStrictlyPos S0)
    (_hLH : L.IsHermitian) (hcomm : L * S0 = S0 * L) :
    bkmFirstVar S0 (L * S0) S Y =
      2 * (L * Y).trace.re - (L * L * S).trace.re := by
  have hH := hS0.1.1
  have hspec := spectral_decomp_mat hH
  have hU1 : (hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix I I ℂ) = 1 :=
    hH.eigenvectorUnitary.2.1
  have hU2 : (hH.eigenvectorUnitary : Matrix I I ℂ) * (hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ = 1 :=
    hH.eigenvectorUnitary.2.2
  generalize (hH.eigenvectorUnitary : Matrix I I ℂ) = U at hspec hU1 hU2
  set L' := Uᴴ * L * U
  set S' := Uᴴ * S * U
  set Y' := Uᴴ * Y * U
  set D0 : Matrix I I ℂ := Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))
  have hcomm' : L' * D0 = D0 * L' := by
    have h1 : Uᴴ * (L * S0) * U = Uᴴ * (S0 * L) * U := by rw [hcomm]
    have hLHS : Uᴴ * (L * S0) * U = L' * D0 := by
      calc Uᴴ * (L * S0) * U
          = Uᴴ * (L * (U * D0 * Uᴴ)) * U := by rw [hspec]
        _ = (Uᴴ * L * U) * D0 * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = L' * D0 := by rw [hU1, Matrix.mul_one]
    have hRHS : Uᴴ * (S0 * L) * U = D0 * L' := by
      calc Uᴴ * (S0 * L) * U
          = Uᴴ * ((U * D0 * Uᴴ) * L) * U := by rw [hspec]
        _ = (Uᴴ * U) * D0 * (Uᴴ * L * U) := by simp only [Matrix.mul_assoc]
        _ = D0 * L' := by rw [hU1, Matrix.one_mul]
    rw [← hLHS, ← hRHS, h1]
  -- Off-diagonal commutation: `L' i j * λ_j = λ_i * L' i j`!
  have hL'_comm : ∀ i j : I, L' i j * (hH.eigenvalues j : ℂ) = (hH.eigenvalues i : ℂ) * L' i j := fun i j => by
    have hij := congrFun (congrFun hcomm' i) j
    simpa [D0, Matrix.mul_diagonal, Matrix.diagonal_mul] using hij
  -- For any `t > 0`, `G(t) = U * Dt * Uᴴ` with `Dt = diag((λ_i + t)⁻¹)`, and `L' * Dt = Dt * L'`!
  have hres_t : ∀ t : ℝ, 0 ≤ t →
      posResolvent S0 t = U * Matrix.diagonal (fun i => (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
    intro t ht
    refine posResolvent_eq_of_mul_right hS0 ht ?_
    have hadd : S0 + (t : ℂ) • (1 : Matrix I I ℂ) =
        U * Matrix.diagonal (fun i => ((hH.eigenvalues i + t : ℝ) : ℂ)) * Uᴴ := by
      have ht1 : (t : ℂ) • (1 : Matrix I I ℂ) = U * Matrix.diagonal (fun _ : I => (t : ℂ)) * Uᴴ := by
        have hd : Matrix.diagonal (fun _ : I => (t : ℂ)) = (t : ℂ) • (1 : Matrix I I ℂ) := by
          ext p q; by_cases h : p = q <;> simp [h]
        rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU2]
      conv_lhs => arg 1; rw [hspec]
      rw [ht1, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext p q; by_cases h : p = q <;> simp [D0, h]
    rw [hadd]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have h1 : Matrix.diagonal (fun i => ((hH.eigenvalues i + t : ℝ) : ℂ) * (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [← Matrix.diagonal_one]; congr 1; ext i
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith [hS0.2 i]), Complex.ofReal_one]
    rw [h1, Matrix.one_mul, hU2]
  have hDt_comm : ∀ t : ℝ, 0 < t →
      L' * Matrix.diagonal (fun i => (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) =
      Matrix.diagonal (fun i => (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * L' := fun t ht => by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hne_i : ((hH.eigenvalues i + t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hS0.2 i] : hH.eigenvalues i + t ≠ 0)
    have hne_j : ((hH.eigenvalues j + t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hS0.2 j] : hH.eigenvalues j + t ≠ 0)
    have h1 : L' i j * ((hH.eigenvalues j + t : ℝ) : ℂ) = ((hH.eigenvalues i + t : ℝ) : ℂ) * L' i j := by
      have := hL'_comm i j
      push_cast; linear_combination this
    have h2 : L' i j * (((hH.eigenvalues j + t)⁻¹ : ℝ) : ℂ) * ((hH.eigenvalues j + t : ℝ) : ℂ) = L' i j := by
      rw [mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith [hS0.2 j]), Complex.ofReal_one, mul_one]
    have h3 : (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ) * ((hH.eigenvalues i + t : ℝ) : ℂ) * L' i j = L' i j := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith [hS0.2 i]), Complex.ofReal_one, one_mul]
    -- Multiply by `((λ_i + t) * (λ_j + t))`
    apply mul_right_cancel₀ hne_j
    apply mul_left_cancel₀ hne_i
    calc ((hH.eigenvalues i + t : ℝ) : ℂ) * (L' i j * (((hH.eigenvalues j + t)⁻¹ : ℝ) : ℂ) * ((hH.eigenvalues j + t : ℝ) : ℂ))
        = ((hH.eigenvalues i + t : ℝ) : ℂ) * L' i j := by rw [h2]
      _ = L' i j * ((hH.eigenvalues j + t : ℝ) : ℂ) := h1.symm
      _ = (((hH.eigenvalues i + t : ℝ) : ℂ) * (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ) * L' i j) * ((hH.eigenvalues j + t : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith [hS0.2 i]), Complex.ofReal_one, one_mul]
      _ = ((hH.eigenvalues i + t : ℝ) : ℂ) * ((((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ) * L' i j * ((hH.eigenvalues j + t : ℝ) : ℂ)) := by ring
  -- Pointwise integrand formula in the eigenbasis of `S0`:
  have hpt : Set.EqOn
      (fun t : ℝ => let G := posResolvent S0 t
        ((2 : ℂ) • (Y * G * (L * S0) * G) - (2 : ℂ) • ((L * S0) * G * S * G * (L * S0) * G)).trace.re)
      (fun t : ℝ =>
        ∑ i : I, (2 * (L' * Y') i i).re * (hH.eigenvalues i * ((hH.eigenvalues i + t) ^ 2)⁻¹) -
        ∑ i : I, (2 * (L' * L' * S') i i).re * (hH.eigenvalues i ^ 2 * ((hH.eigenvalues i + t) ^ 3)⁻¹))
      (Set.Ioi 0) := by
    intro t ht
    set Dt : Matrix I I ℂ := Matrix.diagonal (fun i => (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ))
    have hGt : posResolvent S0 t = U * Dt * Uᴴ := hres_t t (le_of_lt ht)
    have hcomm_Dt : L' * Dt = Dt * L' := hDt_comm t ht
    have ht1 : (Y * (U * Dt * Uᴴ) * (L * S0) * (U * Dt * Uᴴ)).trace = (L' * Y' * (D0 * Dt * Dt)).trace := by
      rw [hspec]
      have h1 : (Y * (U * Dt * Uᴴ) * (L * (U * D0 * Uᴴ)) * (U * Dt * Uᴴ)).trace =
          (Y' * Dt * L' * D0 * Dt).trace := by
        have hcyc := Matrix.trace_mul_comm (Y * (U * Dt * Uᴴ) * (L * (U * D0 * Uᴴ)) * (U * Dt)) Uᴴ
        simp only [Matrix.mul_assoc] at hcyc ⊢
        rw [hcyc]
        simp only [Y', L', D0, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
      rw [h1]
      have h4 : (Y' * Dt * L' * D0 * Dt).trace = (L' * D0 * Dt * Dt * Y').trace := by
        have hc := Matrix.trace_mul_comm Y' (Dt * L' * D0 * Dt)
        simp only [Matrix.mul_assoc] at hc ⊢
        rw [hc, ← Matrix.mul_assoc Dt L', ← hcomm_Dt]
        have hDD : Dt * D0 = D0 * Dt := by
          ext a b; by_cases h : a = b
          · subst h; simp [Dt, D0, mul_comm]
          · simp [Dt, D0, h]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Dt D0, hDD]
        simp only [Matrix.mul_assoc]
      -- And `Tr(L' D0 Dt Dt Y') = Tr(D0 Dt Dt L' Y') = Tr(L' Y' D0 Dt Dt)`!
      have h5 : (L' * D0 * Dt * Dt * Y').trace = (L' * Y' * (D0 * Dt * Dt)).trace := by
        have hc := Matrix.trace_mul_comm (L' * D0 * Dt * Dt) Y'
        have hc2 := Matrix.trace_mul_comm Y' L'
        -- Wait: `(D0 * Dt * Dt)` commutes with `L'`, so `L' * (D0 * Dt * Dt) * Y' = (D0 * Dt * Dt) * (L' * Y')`!
        have hLDD : L' * (D0 * Dt * Dt) = (D0 * Dt * Dt) * L' := by
          calc L' * (D0 * Dt * Dt) = (L' * D0) * Dt * Dt := by simp only [Matrix.mul_assoc]
            _ = (D0 * L') * Dt * Dt := by rw [hcomm']
            _ = D0 * (L' * Dt) * Dt := by simp only [Matrix.mul_assoc]
            _ = D0 * (Dt * L') * Dt := by rw [hcomm_Dt]
            _ = D0 * Dt * (L' * Dt) := by simp only [Matrix.mul_assoc]
            _ = D0 * Dt * (Dt * L') := by rw [hcomm_Dt]
            _ = (D0 * Dt * Dt) * L' := by simp only [Matrix.mul_assoc]
        have hmul : L' * D0 * Dt * Dt * Y' = (D0 * Dt * Dt) * (L' * Y') := by
          calc L' * D0 * Dt * Dt * Y' = (L' * (D0 * Dt * Dt)) * Y' := by simp only [Matrix.mul_assoc]
            _ = ((D0 * Dt * Dt) * L') * Y' := by rw [hLDD]
            _ = (D0 * Dt * Dt) * (L' * Y') := by simp only [Matrix.mul_assoc]
        rw [hmul, Matrix.trace_mul_comm]
      rw [h4, h5]
    have ht2 : ((L * S0) * (U * Dt * Uᴴ) * S * (U * Dt * Uᴴ) * (L * S0) * (U * Dt * Uᴴ)).trace =
        (L' * L' * S' * (D0 * D0 * Dt * Dt * Dt)).trace := by
      rw [hspec]
      have h1 : ((L * (U * D0 * Uᴴ)) * (U * Dt * Uᴴ) * S * (U * Dt * Uᴴ) * (L * (U * D0 * Uᴴ)) * (U * Dt * Uᴴ)).trace =
          (L' * D0 * Dt * S' * Dt * L' * D0 * Dt).trace := by
        have hcyc := Matrix.trace_mul_comm
          ((L * (U * D0 * Uᴴ)) * (U * Dt * Uᴴ) * S * (U * Dt * Uᴴ) * (L * (U * D0 * Uᴴ)) * (U * Dt)) Uᴴ
        have hmid : Uᴴ * ((L * (U * D0 * Uᴴ)) * (U * Dt * Uᴴ) * S * (U * Dt * Uᴴ) * (L * (U * D0 * Uᴴ)) * (U * Dt)) =
            L' * D0 * Dt * S' * Dt * L' * D0 * Dt := by
          calc Uᴴ * ((L * (U * D0 * Uᴴ)) * (U * Dt * Uᴴ) * S * (U * Dt * Uᴴ) * (L * (U * D0 * Uᴴ)) * (U * Dt))
              = (Uᴴ * L * U) * D0 * (Uᴴ * U) * Dt * (Uᴴ * S * U) * Dt * (Uᴴ * L * U) * D0 * (Uᴴ * U) * Dt := by
                simp only [Matrix.mul_assoc]
            _ = L' * D0 * Dt * S' * Dt * L' * D0 * Dt := by
                rw [hU1, Matrix.mul_one, Matrix.mul_one]
        calc ((L * (U * D0 * Uᴴ)) * (U * Dt * Uᴴ) * S * (U * Dt * Uᴴ) * (L * (U * D0 * Uᴴ)) * (U * Dt * Uᴴ)).trace
            = (((L * (U * D0 * Uᴴ)) * (U * Dt * Uᴴ) * S * (U * Dt * Uᴴ) * (L * (U * D0 * Uᴴ)) * (U * Dt)) * Uᴴ).trace := by
              simp only [Matrix.mul_assoc]
          _ = (Uᴴ * ((L * (U * D0 * Uᴴ)) * (U * Dt * Uᴴ) * S * (U * Dt * Uᴴ) * (L * (U * D0 * Uᴴ)) * (U * Dt))).trace := hcyc
          _ = (L' * D0 * Dt * S' * Dt * L' * D0 * Dt).trace := by rw [hmid]
      rw [h1]
      have hDD : Dt * D0 = D0 * Dt := by
        ext a b; by_cases h : a = b
        · subst h; simp [Dt, D0, mul_comm]
        · simp [Dt, D0, h]
      -- Cycle `S'` to the end: `Tr(L' D0 Dt S' Dt L' D0 Dt) = Tr((Dt L' D0 Dt) (L' D0 Dt) S') = Tr(D0^2 Dt^3 L'^2 S')`!
      have hc := Matrix.trace_mul_comm (L' * D0 * Dt * S') (Dt * L' * D0 * Dt)
      simp only [Matrix.mul_assoc] at hc ⊢
      rw [hc]
      have hmove : Dt * (L' * (D0 * (Dt * (L' * (D0 * (Dt * S')))))) =
          (D0 * D0 * Dt * Dt * Dt) * (L' * L' * S') := by
        calc Dt * (L' * (D0 * (Dt * (L' * (D0 * (Dt * S'))))))
            = (Dt * L') * D0 * (Dt * L') * D0 * Dt * S' := by simp only [Matrix.mul_assoc]
          _ = (L' * Dt) * D0 * (L' * Dt) * D0 * Dt * S' := by rw [← hcomm_Dt]
          _ = L' * (Dt * D0) * L' * (Dt * D0) * Dt * S' := by simp only [Matrix.mul_assoc]
          _ = L' * (D0 * Dt) * L' * (D0 * Dt) * Dt * S' := by rw [hDD]
          _ = (L' * D0) * (Dt * L') * D0 * Dt * Dt * S' := by simp only [Matrix.mul_assoc]
          _ = (D0 * L') * (L' * Dt) * D0 * Dt * Dt * S' := by rw [hcomm', ← hcomm_Dt]
          _ = D0 * (L' * (L' * (Dt * D0))) * Dt * Dt * S' := by simp only [Matrix.mul_assoc]
          _ = D0 * (L' * (L' * (D0 * Dt))) * Dt * Dt * S' := by rw [hDD]
          _ = D0 * (L' * ((L' * D0) * Dt)) * Dt * Dt * S' := by simp only [Matrix.mul_assoc]
          _ = D0 * (L' * ((D0 * L') * Dt)) * Dt * Dt * S' := by rw [hcomm']
          _ = D0 * ((L' * D0) * (L' * Dt)) * Dt * Dt * S' := by simp only [Matrix.mul_assoc]
          _ = D0 * ((D0 * L') * (Dt * L')) * Dt * Dt * S' := by rw [hcomm', hcomm_Dt]
          _ = D0 * D0 * (L' * Dt) * L' * Dt * Dt * S' := by simp only [Matrix.mul_assoc]
          _ = D0 * D0 * (Dt * L') * L' * Dt * Dt * S' := by rw [hcomm_Dt]
          _ = D0 * D0 * Dt * (L' * (L' * Dt)) * Dt * S' := by simp only [Matrix.mul_assoc]
          _ = D0 * D0 * Dt * (L' * (Dt * L')) * Dt * S' := by rw [hcomm_Dt]
          _ = D0 * D0 * Dt * ((L' * Dt) * L') * Dt * S' := by simp only [Matrix.mul_assoc]
          _ = D0 * D0 * Dt * ((Dt * L') * L') * Dt * S' := by rw [hcomm_Dt]
          _ = D0 * D0 * Dt * Dt * (L' * (L' * Dt)) * S' := by simp only [Matrix.mul_assoc]
          _ = D0 * D0 * Dt * Dt * (L' * (Dt * L')) * S' := by rw [hcomm_Dt]
          _ = D0 * D0 * Dt * Dt * ((L' * Dt) * L') * S' := by simp only [Matrix.mul_assoc]
          _ = D0 * D0 * Dt * Dt * ((Dt * L') * L') * S' := by rw [hcomm_Dt]
          _ = (D0 * D0 * Dt * Dt * Dt) * (L' * L' * S') := by simp only [Matrix.mul_assoc]
      rw [hmove, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    dsimp only
    rw [hGt, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      ht1, ht2, Complex.sub_re]
    congr 1
    · simp only [D0, Dt, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag,
        Matrix.mul_diagonal, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hreal : ((hH.eigenvalues i : ℂ) * (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ) *
          (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) =
          ((hH.eigenvalues i * ((hH.eigenvalues i + t) ^ 2)⁻¹ : ℝ) : ℂ) := by
        push_cast; rw [← inv_pow]; ring
      rw [← mul_assoc, hreal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    · simp only [D0, Dt, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag,
        Matrix.mul_diagonal, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hreal : ((hH.eigenvalues i : ℂ) * (hH.eigenvalues i : ℂ) *
          (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ) * (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ) *
          (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) =
          ((hH.eigenvalues i ^ 2 * ((hH.eigenvalues i + t) ^ 3)⁻¹ : ℝ) : ℂ) := by
        push_cast; rw [← inv_pow]; ring
      rw [← mul_assoc, hreal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  unfold bkmFirstVar
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  have hint1 : ∀ i : I, IntegrableOn (fun t : ℝ => (2 * (L' * Y') i i).re *
      (hH.eigenvalues i * ((hH.eigenvalues i + t) ^ 2)⁻¹)) (Set.Ioi 0) := fun i =>
    ((integrableOn_Ioi_inv_pow (c := hH.eigenvalues i) (hS0.2 i) le_rfl).const_mul _).const_mul _
  have hint2 : ∀ i : I, IntegrableOn (fun t : ℝ => (2 * (L' * L' * S') i i).re *
      (hH.eigenvalues i ^ 2 * ((hH.eigenvalues i + t) ^ 3)⁻¹)) (Set.Ioi 0) := fun i =>
    ((integrableOn_Ioi_inv_pow (c := hH.eigenvalues i) (hS0.2 i) (by norm_num)).const_mul _).const_mul _
  rw [MeasureTheory.integral_sub (integrableOn_finset_sum' _ fun i _ => hint1 i)
        (integrableOn_finset_sum' _ fun i _ => hint2 i),
      setIntegral_finset_sum' _ fun i _ => hint1 i,
      setIntegral_finset_sum' _ fun i _ => hint2 i]
  have hval1 : ∑ i : I, ∫ t in Set.Ioi (0 : ℝ), (2 * (L' * Y') i i).re *
      (hH.eigenvalues i * ((hH.eigenvalues i + t) ^ 2)⁻¹) = 2 * (L * Y).trace.re := by
    have htr : (L * Y).trace = (L' * Y').trace := by
      calc (L * Y).trace = (L * Y * (U * Uᴴ)).trace := by rw [hU2, Matrix.mul_one]
        _ = ((L * Y * U) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (Uᴴ * (L * Y * U)).trace := Matrix.trace_mul_comm _ _
        _ = (Uᴴ * L * (U * Uᴴ) * Y * U).trace := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (L' * Y').trace := by simp only [L', Y', Matrix.mul_assoc]
    rw [htr]; simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_Ioi_inv_sq (hS0.2 i)]
    have hne : hH.eigenvalues i ≠ 0 := (hS0.2 i).ne'
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    field_simp [hne]
  have hval2 : ∑ i : I, ∫ t in Set.Ioi (0 : ℝ), (2 * (L' * L' * S') i i).re *
      (hH.eigenvalues i ^ 2 * ((hH.eigenvalues i + t) ^ 3)⁻¹) = (L * L * S).trace.re := by
    have htr : (L * L * S).trace = (L' * L' * S').trace := by
      calc (L * L * S).trace = (L * L * S * (U * Uᴴ)).trace := by rw [hU2, Matrix.mul_one]
        _ = ((L * L * S * U) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (Uᴴ * (L * L * S * U)).trace := Matrix.trace_mul_comm _ _
        _ = (Uᴴ * L * (U * Uᴴ) * L * (U * Uᴴ) * S * U).trace := by
            rw [hU2, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (L' * L' * S').trace := by simp only [L', S', Matrix.mul_assoc]
    rw [htr]; simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_Ioi_inv_cube (hS0.2 i)]
    have hne : hH.eigenvalues i ≠ 0 := (hS0.2 i).ne'
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    field_simp [hne]
  rw [hval1, hval2]

/-! ### Section 4: First Variation on the Product Manifold (Proposition 1, Part 1) -/

/-- **Proposition 1, Part 1 (Product manifold first variation)**:
For `τ ≻ 0` on `I`, `ν ≻ 0` on `J` with `Tr ν = 1`, Hermitian `H` on `I`, and arbitrary
perturbations `St, Yt` on `I × J`,
`bkmFirstVar (τ ⊗ ν) (H ⊗ ν) St Yt = bkmFirstVar τ H (partialTraceRight St) (partialTraceRight Yt)`.
For any trace-preserving channel `M`, `partialTraceRight (M_R(S)) = partialTraceRight S`, so the
first variation on the product manifold is completely independent of `M`. -/
theorem bkmFirstVar_kronecker_right {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    {τ H : Matrix I I ℂ} {ν : Matrix J J ℂ} {St Yt : Matrix (I × J) (I × J) ℂ}
    (hτ : IsStrictlyPos τ) (hν : IsStrictlyPos ν) (_hν_tr : ν.trace = 1) :
    bkmFirstVar (τ ⊗ₖ ν) (H ⊗ₖ ν) St Yt =
      bkmFirstVar τ H (partialTraceRight St) (partialTraceRight Yt) := by
  have hHτ := hτ.1.1
  have hHν := hν.1.1
  have hτ_diag := spectral_decomp_mat hHτ
  have hν_diag := spectral_decomp_mat hHν
  have hUτ1 : (hHτ.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hHτ.eigenvectorUnitary : Matrix I I ℂ) = 1 :=
    hHτ.eigenvectorUnitary.2.1
  have hUτ2 : (hHτ.eigenvectorUnitary : Matrix I I ℂ) * (hHτ.eigenvectorUnitary : Matrix I I ℂ)ᴴ = 1 :=
    hHτ.eigenvectorUnitary.2.2
  have hUν1 : (hHν.eigenvectorUnitary : Matrix J J ℂ)ᴴ * (hHν.eigenvectorUnitary : Matrix J J ℂ) = 1 :=
    hHν.eigenvectorUnitary.2.1
  have hUν2 : (hHν.eigenvectorUnitary : Matrix J J ℂ) * (hHν.eigenvectorUnitary : Matrix J J ℂ)ᴴ = 1 :=
    hHν.eigenvectorUnitary.2.2
  generalize (hHτ.eigenvectorUnitary : Matrix I I ℂ) = Uτ at hτ_diag hUτ1 hUτ2
  generalize (hHν.eigenvectorUnitary : Matrix J J ℂ) = Uν at hν_diag hUν1 hUν2
  set U := Uτ ⊗ₖ Uν
  have hU1 : Uᴴ * U = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUτ1, hUν1, Matrix.one_kronecker_one]
  have hU2 : U * Uᴴ = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUτ2, hUν2, Matrix.one_kronecker_one]
  have hτν : IsStrictlyPos (τ ⊗ₖ ν) := isStrictlyPos_kronecker hτ hν
  set H' := Uτᴴ * H * Uτ
  set S' := Uᴴ * St * U
  set Y' := Uᴴ * Yt * U
  -- Partial trace of `S'` in the `Uτ` basis equals `Uτᴴ * partialTraceRight St * Uτ`!
  have hptr_eq : ∀ M : Matrix (I × J) (I × J) ℂ,
      ∀ i1 i2 : I, ∑ j : J, (Uᴴ * M * U) (i1, j) (i2, j) =
        (Uτᴴ * partialTraceRight M * Uτ) i1 i2 := fun M i1 i2 => by
    simp only [U, Matrix.conjTranspose_kronecker, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, partialTraceRight, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    -- Contract `∑ j, Uνᴴ j j1 * Uν j2 j = (Uν * Uνᴴ) j2 j1 = δ_{j2, j1}`!
    have hUν_orth : ∀ j1 j2 : J, ∑ j : J, Uνᴴ j j1 * Uν j2 j = if j2 = j1 then 1 else 0 := fun j1 j2 => by
      have h := congrFun (congrFun hUν2 j2) j1
      simp only [Matrix.mul_apply, Matrix.one_apply] at h
      rw [← h]; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    -- Reorder sums to isolate `j`:
    trans (∑ i' : I, ∑ i'' : I, ∑ j' : J, ∑ j'' : J,
        Uτᴴ i1 i'' * M (i'', j'') (i', j') * Uτ i' i2 * (∑ j : J, Uνᴴ j j'' * Uν j' j))
    · simp only [Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      conv_lhs => rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j'; rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i'' _ => ?_
      conv_lhs => rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j'; rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j'; rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j'' _ =>
        Finset.sum_congr rfl fun j _ => by ring
    · simp_rw [hUν_orth]
      refine Finset.sum_congr rfl fun i' _ => ?_
      have hcoll : ∀ i'' : I,
          ∑ j' : J, ∑ j'' : J, Uτᴴ i1 i'' * M (i'', j'') (i', j') * Uτ i' i2 *
            (if j' = j'' then 1 else 0) =
          ∑ j' : J, Uτᴴ i1 i'' * M (i'', j') (i', j') * Uτ i' i2 := fun i'' => by
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.sum_eq_single j']
        · simp
        · intro j'' _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hcoll]
  -- Evaluate `posResolvent (τ ⊗ₖ ν) t` and `posResolvent τ t` in the eigenbases!
  have hres_kron : ∀ t : ℝ, 0 ≤ t →
      posResolvent (τ ⊗ₖ ν) t =
        U * Matrix.diagonal (fun p : I × J => (((hHτ.eigenvalues p.1 * hHν.eigenvalues p.2 + t)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
    intro t ht
    refine posResolvent_eq_of_mul_right hτν ht ?_
    have hD : τ ⊗ₖ ν = U * Matrix.diagonal (fun p : I × J => ((hHτ.eigenvalues p.1 * hHν.eigenvalues p.2 : ℝ) : ℂ)) * Uᴴ := by
      have h1 : τ ⊗ₖ ν = (Uτ * Matrix.diagonal (fun i => (hHτ.eigenvalues i : ℂ)) * Uτᴴ) ⊗ₖ
          (Uν * Matrix.diagonal (fun j => (hHν.eigenvalues j : ℂ)) * Uνᴴ) := by rw [← hτ_diag, ← hν_diag]
      rw [h1, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
      simp only [U, Matrix.conjTranspose_kronecker]
      congr 2; ext ⟨a1, b1⟩ ⟨a2, b2⟩
      by_cases h1 : a1 = a2 <;> by_cases h2 : b1 = b2 <;> simp [h1, h2]
    have ht1 : (t : ℂ) • (1 : Matrix (I × J) (I × J) ℂ) = U * Matrix.diagonal (fun _ : I × J => (t : ℂ)) * Uᴴ := by
      have hd : Matrix.diagonal (fun _ : I × J => (t : ℂ)) = (t : ℂ) • (1 : Matrix (I × J) (I × J) ℂ) := by
        ext p q; by_cases h : p = q <;> simp [h]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU2]
    have hadd : τ ⊗ₖ ν + (t : ℂ) • (1 : Matrix (I × J) (I × J) ℂ) =
        U * Matrix.diagonal (fun p : I × J => ((hHτ.eigenvalues p.1 * hHν.eigenvalues p.2 + t : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => arg 1; rw [hD]
      rw [ht1, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext p q; by_cases h : p = q <;> simp [h]
    rw [hadd]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have h1 : Matrix.diagonal (fun p : I × J =>
        ((hHτ.eigenvalues p.1 * hHν.eigenvalues p.2 + t : ℝ) : ℂ) *
        (((hHτ.eigenvalues p.1 * hHν.eigenvalues p.2 + t)⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [← Matrix.diagonal_one]; congr 1; ext p
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity [hτ.2 p.1, hν.2 p.2]), Complex.ofReal_one]
    rw [h1, Matrix.one_mul, hU2]
  have hres_τ : ∀ t : ℝ, 0 ≤ t →
      posResolvent τ t = Uτ * Matrix.diagonal (fun i => (((hHτ.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * Uτᴴ := by
    intro t ht
    refine posResolvent_eq_of_mul_right hτ ht ?_
    have ht1 : (t : ℂ) • (1 : Matrix I I ℂ) = Uτ * Matrix.diagonal (fun _ : I => (t : ℂ)) * Uτᴴ := by
      have hd : Matrix.diagonal (fun _ : I => (t : ℂ)) = (t : ℂ) • (1 : Matrix I I ℂ) := by
        ext p q; by_cases h : p = q <;> simp [h]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUτ2]
    have hadd : τ + (t : ℂ) • (1 : Matrix I I ℂ) =
        Uτ * Matrix.diagonal (fun i => ((hHτ.eigenvalues i + t : ℝ) : ℂ)) * Uτᴴ := by
      conv_lhs => arg 1; rw [hτ_diag]
      rw [ht1, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext p q; by_cases h : p = q <;> simp [h]
    rw [hadd]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uτᴴ Uτ, hUτ1, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have h1 : Matrix.diagonal (fun i => ((hHτ.eigenvalues i + t : ℝ) : ℂ) * (((hHτ.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [← Matrix.diagonal_one]; congr 1; ext i
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith [hτ.2 i]), Complex.ofReal_one]
    rw [h1, Matrix.one_mul, hUτ2]
  -- Expand both integrands in eigenbases and integrate term-by-term using scale invariance of `∫_0^∞`!
  have hscale2 : ∀ (a b n : ℝ), 0 < a → 0 < b → 0 < n →
      ∫ t in Set.Ioi (0 : ℝ), n * ((a * n + t) * (b * n + t))⁻¹ =
        ∫ t in Set.Ioi (0 : ℝ), ((a + t) * (b + t))⁻¹ := fun a b n ha hb hn => by
    rw [MeasureTheory.integral_const_mul,
      integral_Ioi_inv_mul_eq_inv_logMean (mul_pos ha hn) (mul_pos hb hn),
      integral_Ioi_inv_mul_eq_inv_logMean ha hb]
    have hL : logMean (a * n) (b * n) = n * logMean a b := by
      rw [mul_comm a n, mul_comm b n]; exact logMean_mul_left hn ha hb
    rw [hL, mul_inv]; field_simp [hn.ne']
  have hscale3 : ∀ (a b c n : ℝ), 0 < a → 0 < b → 0 < c → 0 < n →
      ∫ t in Set.Ioi (0 : ℝ), n ^ 2 * ((a * n + t) * (b * n + t) * (c * n + t))⁻¹ =
        ∫ t in Set.Ioi (0 : ℝ), ((a + t) * (b + t) * (c + t))⁻¹ := fun a b c n ha hb hc hn => by
    -- Change of variable `t = n * u`: `∫_0^∞ f(n u) du = n⁻¹ ∫_0^∞ f(t) dt`!
    have hcv := MeasureTheory.integral_comp_mul_left_Ioi (fun t : ℝ => ((a * n + t) * (b * n + t) * (c * n + t))⁻¹) (0 : ℝ) hn
    simp only [mul_zero, smul_eq_mul] at hcv
    rw [MeasureTheory.integral_const_mul]
    have hpt' : Set.EqOn (fun u : ℝ => ((a * n + n * u) * (b * n + n * u) * (c * n + n * u))⁻¹)
        (fun u : ℝ => (n ^ 3)⁻¹ * ((a + u) * (b + u) * (c + u))⁻¹) (Set.Ioi 0) := fun u _ => by
      dsimp only
      have : (a * n + n * u) * (b * n + n * u) * (c * n + n * u) = n ^ 3 * ((a + u) * (b + u) * (c + u)) := by ring
      rw [this, mul_inv]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt', MeasureTheory.integral_const_mul] at hcv
    -- `hcv : (n^3)⁻¹ * I_base = n⁻¹ * I_scaled`, so `n^2 * I_scaled = I_base`!
    have hne : n ≠ 0 := hn.ne'
    have hmul : n ^ 2 * (n⁻¹ * ∫ t in Set.Ioi (0 : ℝ), ((a * n + t) * (b * n + t) * (c * n + t))⁻¹) =
        n ^ 2 * ((n ^ 3)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), ((a + u) * (b + u) * (c + u))⁻¹) := by rw [← hcv]
    have hL : n ^ 2 * (n⁻¹ * ∫ t in Set.Ioi (0 : ℝ), ((a * n + t) * (b * n + t) * (c * n + t))⁻¹) =
        n * ∫ t in Set.Ioi (0 : ℝ), ((a * n + t) * (b * n + t) * (c * n + t))⁻¹ := by field_simp [hne]
    have hR : n ^ 2 * ((n ^ 3)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), ((a + u) * (b + u) * (c + u))⁻¹) =
        n⁻¹ * ∫ u in Set.Ioi (0 : ℝ), ((a + u) * (b + u) * (c + u))⁻¹ := by field_simp [hne]
    have heq := hL.symm.trans (hmul.trans hR)
    have hmul2 := congrArg (fun x => n * x) heq
    field_simp [hne] at hmul2 ⊢
    linarith
  -- Compute both `bkmFirstVar` integrals in the eigenbases!
  have hHkron : Uᴴ * (H ⊗ₖ ν) * U = H' ⊗ₖ Matrix.diagonal (fun j => (hHν.eigenvalues j : ℂ)) := by
    have hν2 : Uνᴴ * ν * Uν = Matrix.diagonal (fun j => (hHν.eigenvalues j : ℂ)) := by
      calc Uνᴴ * ν * Uν
          = Uνᴴ * (Uν * Matrix.diagonal (fun j => (hHν.eigenvalues j : ℂ)) * Uνᴴ) * Uν := by rw [← hν_diag]
        _ = (Uνᴴ * Uν) * Matrix.diagonal (fun j => (hHν.eigenvalues j : ℂ)) * (Uνᴴ * Uν) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j => (hHν.eigenvalues j : ℂ)) := by rw [hUν1, Matrix.one_mul, Matrix.mul_one]
    simp only [U, H', Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hν2]
  have hint_kron : Set.EqOn
      (fun t : ℝ => let G := posResolvent (τ ⊗ₖ ν) t
        ((2 : ℂ) • (Yt * G * (H ⊗ₖ ν) * G) - (2 : ℂ) • ((H ⊗ₖ ν) * G * St * G * (H ⊗ₖ ν) * G)).trace.re)
      (fun t : ℝ =>
        ∑ i1 : I, ∑ i2 : I, ∑ j : J,
          (2 * (Y' (i1, j) (i2, j) * H' i2 i1)).re *
            (hHν.eigenvalues j * ((hHτ.eigenvalues i1 * hHν.eigenvalues j + t) *
              (hHτ.eigenvalues i2 * hHν.eigenvalues j + t))⁻¹) -
        ∑ i1 : I, ∑ i2 : I, ∑ i3 : I, ∑ j : J,
          (2 * (H' i1 i2 * S' (i2, j) (i3, j) * H' i3 i1)).re *
            (hHν.eigenvalues j ^ 2 * ((hHτ.eigenvalues i1 * hHν.eigenvalues j + t) *
              (hHτ.eigenvalues i2 * hHν.eigenvalues j + t) *
              (hHτ.eigenvalues i3 * hHν.eigenvalues j + t))⁻¹))
      (Set.Ioi 0) := by
    intro t ht
    set Dt : Matrix (I × J) (I × J) ℂ :=
      Matrix.diagonal (fun p : I × J => (((hHτ.eigenvalues p.1 * hHν.eigenvalues p.2 + t)⁻¹ : ℝ) : ℂ))
    have hGt := hres_kron t (le_of_lt ht)
    dsimp only
    rw [hGt, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.sub_re]
    congr 1
    · have hc : (Yt * (U * Dt * Uᴴ) * (H ⊗ₖ ν) * (U * Dt * Uᴴ)).trace =
          (Y' * Dt * (H' ⊗ₖ Matrix.diagonal (fun j => (hHν.eigenvalues j : ℂ))) * Dt).trace := by
        have h1 := Matrix.trace_mul_comm (Yt * (U * Dt * Uᴴ) * (H ⊗ₖ ν) * (U * Dt)) Uᴴ
        simp only [Matrix.mul_assoc] at h1 ⊢
        rw [h1, ← hHkron]
        simp only [Y', Matrix.mul_assoc]
      rw [hc]; dsimp only [Dt]; rw [trace_A_D_B_D]
      simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
        Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i1 _ => ?_
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i2 _ => ?_
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        have hr : (2 : ℂ) * (Y' (i1, j) (i2, j) * (((hHτ.eigenvalues i2 * hHν.eigenvalues j + t)⁻¹ : ℝ) : ℂ) *
            (H' i2 i1 * (hHν.eigenvalues j : ℂ)) * (((hHτ.eigenvalues i1 * hHν.eigenvalues j + t)⁻¹ : ℝ) : ℂ)) =
            (2 * (Y' (i1, j) (i2, j) * H' i2 i1)) *
            ((hHν.eigenvalues j * ((hHτ.eigenvalues i1 * hHν.eigenvalues j + t) *
              (hHτ.eigenvalues i2 * hHν.eigenvalues j + t))⁻¹ : ℝ) : ℂ) := by
          push_cast; rw [mul_inv]; ring
        rw [hr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      · intro j' _ hj'; simp [Ne.symm hj']
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hc : ((H ⊗ₖ ν) * (U * Dt * Uᴴ) * St * (U * Dt * Uᴴ) * (H ⊗ₖ ν) * (U * Dt * Uᴴ)).trace =
          ((H' ⊗ₖ Matrix.diagonal (fun j => (hHν.eigenvalues j : ℂ))) * Dt * S' * Dt *
           (H' ⊗ₖ Matrix.diagonal (fun j => (hHν.eigenvalues j : ℂ))) * Dt).trace := by
        have h1 := Matrix.trace_mul_comm ((H ⊗ₖ ν) * (U * Dt * Uᴴ) * St * (U * Dt * Uᴴ) * (H ⊗ₖ ν) * (U * Dt)) Uᴴ
        simp only [Matrix.mul_assoc] at h1 ⊢
        rw [h1, ← hHkron]
        simp only [S', Matrix.mul_assoc]
      rw [hc]; dsimp only [Dt]; rw [trace_A_D_B_D_C_D]
      simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
        Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i1 _ => ?_
      have hcoll : ∀ j1 : J,
          (∑ i2 : I, ∑ j2 : J, ∑ i3 : I, ∑ j3 : J,
            ((2 : ℂ) * ((H' i1 i2 * if j1 = j2 then (hHν.eigenvalues j1 : ℂ) else 0) *
              (((hHτ.eigenvalues i2 * hHν.eigenvalues j2 + t)⁻¹ : ℝ) : ℂ) * S' (i2, j2) (i3, j3) *
              (((hHτ.eigenvalues i3 * hHν.eigenvalues j3 + t)⁻¹ : ℝ) : ℂ) *
              (H' i3 i1 * if j3 = j1 then (hHν.eigenvalues j3 : ℂ) else 0) *
              (((hHτ.eigenvalues i1 * hHν.eigenvalues j1 + t)⁻¹ : ℝ) : ℂ))).re) =
          ∑ i2 : I, ∑ i3 : I,
            (2 * (H' i1 i2 * S' (i2, j1) (i3, j1) * H' i3 i1)).re *
              (hHν.eigenvalues j1 ^ 2 * ((hHτ.eigenvalues i1 * hHν.eigenvalues j1 + t) *
                (hHτ.eigenvalues i2 * hHν.eigenvalues j1 + t) *
                (hHτ.eigenvalues i3 * hHν.eigenvalues j1 + t))⁻¹) := fun j1 => by
        refine Finset.sum_congr rfl fun i2 _ => ?_
        rw [Finset.sum_eq_single j1]
        · refine Finset.sum_congr rfl fun i3 _ => ?_
          rw [Finset.sum_eq_single j1]
          · simp only [↓reduceIte]
            have hr : (2 : ℂ) * ((H' i1 i2 * (hHν.eigenvalues j1 : ℂ)) *
                (((hHτ.eigenvalues i2 * hHν.eigenvalues j1 + t)⁻¹ : ℝ) : ℂ) * S' (i2, j1) (i3, j1) *
                (((hHτ.eigenvalues i3 * hHν.eigenvalues j1 + t)⁻¹ : ℝ) : ℂ) *
                (H' i3 i1 * (hHν.eigenvalues j1 : ℂ)) *
                (((hHτ.eigenvalues i1 * hHν.eigenvalues j1 + t)⁻¹ : ℝ) : ℂ)) =
                (2 * (H' i1 i2 * S' (i2, j1) (i3, j1) * H' i3 i1)) *
                ((hHν.eigenvalues j1 ^ 2 * ((hHτ.eigenvalues i1 * hHν.eigenvalues j1 + t) *
                  (hHτ.eigenvalues i2 * hHν.eigenvalues j1 + t) *
                  (hHτ.eigenvalues i3 * hHν.eigenvalues j1 + t))⁻¹ : ℝ) : ℂ) := by
              push_cast; rw [mul_inv, mul_inv]; ring
            rw [hr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          · intro j3 _ hj3; simp [hj3]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro j2 _ hj2; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hj2]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hcoll]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i2 _ => ?_
      conv_lhs => rw [Finset.sum_comm]
  have hint_base : Set.EqOn
      (fun t : ℝ => let G := posResolvent τ t
        ((2 : ℂ) • (partialTraceRight Yt * G * H * G) -
         (2 : ℂ) • (H * G * partialTraceRight St * G * H * G)).trace.re)
      (fun t : ℝ =>
        ∑ i1 : I, ∑ i2 : I,
          (2 * ((Uτᴴ * partialTraceRight Yt * Uτ) i1 i2 * H' i2 i1)).re *
            ((hHτ.eigenvalues i1 + t) * (hHτ.eigenvalues i2 + t))⁻¹ -
        ∑ i1 : I, ∑ i2 : I, ∑ i3 : I,
          (2 * (H' i1 i2 * (Uτᴴ * partialTraceRight St * Uτ) i2 i3 * H' i3 i1)).re *
            ((hHτ.eigenvalues i1 + t) * (hHτ.eigenvalues i2 + t) * (hHτ.eigenvalues i3 + t))⁻¹)
      (Set.Ioi 0) := by
    intro t ht
    set Dt : Matrix I I ℂ := Matrix.diagonal (fun i => (((hHτ.eigenvalues i + t)⁻¹ : ℝ) : ℂ))
    have hGt := hres_τ t (le_of_lt ht)
    dsimp only
    rw [hGt, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.sub_re]
    congr 1
    · have hc : (partialTraceRight Yt * (Uτ * Dt * Uτᴴ) * H * (Uτ * Dt * Uτᴴ)).trace =
          ((Uτᴴ * partialTraceRight Yt * Uτ) * Dt * H' * Dt).trace := by
        have h1 := Matrix.trace_mul_comm (partialTraceRight Yt * (Uτ * Dt * Uτᴴ) * H * (Uτ * Dt)) Uτᴴ
        simp only [Matrix.mul_assoc] at h1 ⊢; rw [h1]; simp only [H', Matrix.mul_assoc]
      rw [hc]; dsimp only [Dt]; rw [trace_A_D_B_D]
      simp only [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ => ?_
      have hr : (2 : ℂ) * ((Uτᴴ * partialTraceRight Yt * Uτ) i1 i2 * (((hHτ.eigenvalues i2 + t)⁻¹ : ℝ) : ℂ) *
          H' i2 i1 * (((hHτ.eigenvalues i1 + t)⁻¹ : ℝ) : ℂ)) =
          (2 * ((Uτᴴ * partialTraceRight Yt * Uτ) i1 i2 * H' i2 i1)) *
          ((((hHτ.eigenvalues i1 + t) * (hHτ.eigenvalues i2 + t))⁻¹ : ℝ) : ℂ) := by
        push_cast; rw [mul_inv]; ring
      rw [hr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    · have hc : (H * (Uτ * Dt * Uτᴴ) * partialTraceRight St * (Uτ * Dt * Uτᴴ) * H * (Uτ * Dt * Uτᴴ)).trace =
          (H' * Dt * (Uτᴴ * partialTraceRight St * Uτ) * Dt * H' * Dt).trace := by
        have h1 := Matrix.trace_mul_comm (H * (Uτ * Dt * Uτᴴ) * partialTraceRight St * (Uτ * Dt * Uτᴴ) * H * (Uτ * Dt)) Uτᴴ
        simp only [Matrix.mul_assoc] at h1 ⊢; rw [h1]; simp only [H', Matrix.mul_assoc]
      rw [hc]; dsimp only [Dt]; rw [trace_A_D_B_D_C_D]
      simp only [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun i3 _ => ?_
      have hr : (2 : ℂ) * (H' i1 i2 * (((hHτ.eigenvalues i2 + t)⁻¹ : ℝ) : ℂ) *
          (Uτᴴ * partialTraceRight St * Uτ) i2 i3 * (((hHτ.eigenvalues i3 + t)⁻¹ : ℝ) : ℂ) *
          H' i3 i1 * (((hHτ.eigenvalues i1 + t)⁻¹ : ℝ) : ℂ)) =
          (2 * (H' i1 i2 * (Uτᴴ * partialTraceRight St * Uτ) i2 i3 * H' i3 i1)) *
          ((((hHτ.eigenvalues i1 + t) * (hHτ.eigenvalues i2 + t) * (hHτ.eigenvalues i3 + t))⁻¹ : ℝ) : ℂ) := by
        push_cast; rw [mul_inv, mul_inv]; ring
      rw [hr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hint3 : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      IntegrableOn (fun t : ℝ => ((a + t) * (b + t) * (c + t))⁻¹) (Set.Ioi 0) := fun a b c ha hb hc => by
    have h := integrableOn_Ioi_prod_inv (k := 1) (lam := ![a, b, c]) (fun j => by fin_cases j <;> simpa)
    refine h.congr_fun (fun t _ => by simp [Fin.prod_univ_three]) measurableSet_Ioi
  unfold bkmFirstVar
  rw [setIntegral_congr_fun measurableSet_Ioi hint_kron,
      setIntegral_congr_fun measurableSet_Ioi hint_base]
  rw [MeasureTheory.integral_sub
        (integrableOn_finset_sum' _ fun i1 _ => integrableOn_finset_sum' _ fun i2 _ => integrableOn_finset_sum' _ fun j _ =>
          ((integrableOn_Ioi_inv_mul (mul_pos (hτ.2 i1) (hν.2 j)) (mul_pos (hτ.2 i2) (hν.2 j))).const_mul _).const_mul _)
        (integrableOn_finset_sum' _ fun i1 _ => integrableOn_finset_sum' _ fun i2 _ =>
          integrableOn_finset_sum' _ fun i3 _ => integrableOn_finset_sum' _ fun j _ =>
            ((hint3 _ _ _ (mul_pos (hτ.2 i1) (hν.2 j)) (mul_pos (hτ.2 i2) (hν.2 j)) (mul_pos (hτ.2 i3) (hν.2 j))).const_mul _).const_mul _),
      MeasureTheory.integral_sub
        (integrableOn_finset_sum' _ fun i1 _ => integrableOn_finset_sum' _ fun i2 _ =>
          (integrableOn_Ioi_inv_mul (hτ.2 i1) (hτ.2 i2)).const_mul _)
        (integrableOn_finset_sum' _ fun i1 _ => integrableOn_finset_sum' _ fun i2 _ =>
          integrableOn_finset_sum' _ fun i3 _ => (hint3 _ _ _ (hτ.2 i1) (hτ.2 i2) (hτ.2 i3)).const_mul _)]
  congr 1
  · rw [setIntegral_finset_sum' _ fun i1 _ => integrableOn_finset_sum' _ fun i2 _ => integrableOn_finset_sum' _ fun j _ =>
          ((integrableOn_Ioi_inv_mul (mul_pos (hτ.2 i1) (hν.2 j)) (mul_pos (hτ.2 i2) (hν.2 j))).const_mul _).const_mul _,
        setIntegral_finset_sum' _ fun i1 _ => integrableOn_finset_sum' _ fun i2 _ =>
          (integrableOn_Ioi_inv_mul (hτ.2 i1) (hτ.2 i2)).const_mul _]
    refine Finset.sum_congr rfl fun i1 _ => ?_
    rw [setIntegral_finset_sum' _ fun i2 _ => integrableOn_finset_sum' _ fun j _ =>
          ((integrableOn_Ioi_inv_mul (mul_pos (hτ.2 i1) (hν.2 j)) (mul_pos (hτ.2 i2) (hν.2 j))).const_mul _).const_mul _,
        setIntegral_finset_sum' _ fun i2 _ => (integrableOn_Ioi_inv_mul (hτ.2 i1) (hτ.2 i2)).const_mul _]
    refine Finset.sum_congr rfl fun i2 _ => ?_
    rw [setIntegral_finset_sum' _ fun j _ =>
          ((integrableOn_Ioi_inv_mul (mul_pos (hτ.2 i1) (hν.2 j)) (mul_pos (hτ.2 i2) (hν.2 j))).const_mul _).const_mul _,
        MeasureTheory.integral_const_mul]
    have hterm : ∀ j : J,
        ∫ t in Set.Ioi (0 : ℝ), (2 * (Y' (i1, j) (i2, j) * H' i2 i1)).re *
          (hHν.eigenvalues j * ((hHτ.eigenvalues i1 * hHν.eigenvalues j + t) *
            (hHτ.eigenvalues i2 * hHν.eigenvalues j + t))⁻¹) =
        (2 * (Y' (i1, j) (i2, j) * H' i2 i1)).re *
          ∫ t in Set.Ioi (0 : ℝ), ((hHτ.eigenvalues i1 + t) * (hHτ.eigenvalues i2 + t))⁻¹ := fun j => by
      rw [MeasureTheory.integral_const_mul, hscale2 _ _ _ (hτ.2 i1) (hτ.2 i2) (hν.2 j)]
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← Complex.re_sum, ← Finset.mul_sum, ← Finset.sum_mul, hptr_eq Yt i1 i2]
  · rw [setIntegral_finset_sum' _ fun i1 _ => integrableOn_finset_sum' _ fun i2 _ =>
          integrableOn_finset_sum' _ fun i3 _ => integrableOn_finset_sum' _ fun j _ =>
            ((hint3 _ _ _ (mul_pos (hτ.2 i1) (hν.2 j)) (mul_pos (hτ.2 i2) (hν.2 j)) (mul_pos (hτ.2 i3) (hν.2 j))).const_mul _).const_mul _,
        setIntegral_finset_sum' _ fun i1 _ => integrableOn_finset_sum' _ fun i2 _ =>
          integrableOn_finset_sum' _ fun i3 _ => (hint3 _ _ _ (hτ.2 i1) (hτ.2 i2) (hτ.2 i3)).const_mul _]
    refine Finset.sum_congr rfl fun i1 _ => ?_
    rw [setIntegral_finset_sum' _ fun i2 _ => integrableOn_finset_sum' _ fun i3 _ => integrableOn_finset_sum' _ fun j _ =>
          ((hint3 _ _ _ (mul_pos (hτ.2 i1) (hν.2 j)) (mul_pos (hτ.2 i2) (hν.2 j)) (mul_pos (hτ.2 i3) (hν.2 j))).const_mul _).const_mul _,
        setIntegral_finset_sum' _ fun i2 _ => integrableOn_finset_sum' _ fun i3 _ =>
          (hint3 _ _ _ (hτ.2 i1) (hτ.2 i2) (hτ.2 i3)).const_mul _]
    refine Finset.sum_congr rfl fun i2 _ => ?_
    rw [setIntegral_finset_sum' _ fun i3 _ => integrableOn_finset_sum' _ fun j _ =>
          ((hint3 _ _ _ (mul_pos (hτ.2 i1) (hν.2 j)) (mul_pos (hτ.2 i2) (hν.2 j)) (mul_pos (hτ.2 i3) (hν.2 j))).const_mul _).const_mul _,
        setIntegral_finset_sum' _ fun i3 _ => (hint3 _ _ _ (hτ.2 i1) (hτ.2 i2) (hτ.2 i3)).const_mul _]
    refine Finset.sum_congr rfl fun i3 _ => ?_
    rw [setIntegral_finset_sum' _ fun j _ =>
          ((hint3 _ _ _ (mul_pos (hτ.2 i1) (hν.2 j)) (mul_pos (hτ.2 i2) (hν.2 j)) (mul_pos (hτ.2 i3) (hν.2 j))).const_mul _).const_mul _,
        MeasureTheory.integral_const_mul]
    have hterm : ∀ j : J,
        ∫ t in Set.Ioi (0 : ℝ), (2 * (H' i1 i2 * S' (i2, j) (i3, j) * H' i3 i1)).re *
          (hHν.eigenvalues j ^ 2 * ((hHτ.eigenvalues i1 * hHν.eigenvalues j + t) *
            (hHτ.eigenvalues i2 * hHν.eigenvalues j + t) *
            (hHτ.eigenvalues i3 * hHν.eigenvalues j + t))⁻¹) =
        (2 * (H' i1 i2 * S' (i2, j) (i3, j) * H' i3 i1)).re *
          ∫ t in Set.Ioi (0 : ℝ), ((hHτ.eigenvalues i1 + t) * (hHτ.eigenvalues i2 + t) * (hHτ.eigenvalues i3 + t))⁻¹ := fun j => by
      rw [MeasureTheory.integral_const_mul, hscale3 _ _ _ _ (hτ.2 i1) (hτ.2 i2) (hτ.2 i3) (hν.2 j)]
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← Complex.re_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hptr_eq St i2 i3]

end

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

