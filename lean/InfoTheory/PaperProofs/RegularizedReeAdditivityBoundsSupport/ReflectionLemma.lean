import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.Core
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Reflection Inequality for the Separable Support Function (Lemma 1)

Proves Lemma 1 (`lem:reflection`) of `regularized-ree-additivity-bounds`:
for any finite-dimensional bipartite systems `A₁B₁` and `A₂B₂` and any positive
semidefinite operators `X ≥ 0` on `A₁B₁` and `Y ≥ 0` on `A₂B₂`,
```
  hSEP (tensorBipartite X Y) ^ 2
    ≤ hSEP (tensorBipartite X (conjMat X)) * hSEP (tensorBipartite (conjMat Y) Y).
```
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

section ReflectionLemma

variable {A₁ B₁ A₂ B₂ : Type*}
  [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
  [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]

private lemma quad_mul_conjTranspose {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (x y : I → ℂ) :
    star x ⬝ᵥ (M * Mᴴ).mulVec y = ∑ j : J, star (Mᴴ.mulVec x j) * (Mᴴ.mulVec y j) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  trans (∑ j : J, ∑ i : I, ∑ l : I,
    star (x i) * M i j * star (M l j) * y l)
  · trans (∑ i : I, ∑ j : J, ∑ l : I, star (x i) * M i j * star (M l j) * y l)
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    · rw [Finset.sum_comm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring

private lemma mul_conjTranspose_posSemidef {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] (M : Matrix I J ℂ) : (M * Mᴴ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose],
    fun x => ?_⟩
  rw [quad_mul_conjTranspose]
  exact Finset.sum_nonneg (s := Finset.univ) fun j _ => star_mul_self_nonneg _

private lemma vecNormSq_sum_outer {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    (σ : K → ℝ) (w : K → I → ℂ) (hσ : ∀ k, 0 ≤ σ k)
    (horth : ∀ k k', 0 < σ k → 0 < σ k' →
      ∑ i : I, star (w k i) * w k' i = if k = k' then 1 else 0) :
    vecNormSq (fun p : I × I => ∑ k : K, (σ k : ℂ) * w k p.1 * star (w k p.2)) =
      ∑ k : K, σ k ^ 2 := by
  have hc : ((vecNormSq (fun p : I × I => ∑ k : K, (σ k : ℂ) * w k p.1 * star (w k p.2)) : ℝ) : ℂ) =
      ((∑ k : K, σ k ^ 2 : ℝ) : ℂ) := by
    simp only [vecNormSq, Complex.ofReal_sum, Fintype.sum_prod_type]
    calc ∑ i : I, ∑ j : I, ((‖∑ k : K, (σ k : ℂ) * w k i * star (w k j)‖ ^ 2 : ℝ) : ℂ)
        = ∑ i : I, ∑ j : I, (∑ k : K, (σ k : ℂ) * w k i * star (w k j)) *
            star (∑ k' : K, (σ k' : ℂ) * w k' i * star (w k' j)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ∑ k : K, ∑ k' : K,
            (σ k : ℂ) * (σ k' : ℂ) *
            (∑ i : I, star (w k' i) * w k i) * (∑ j : I, star (w k j) * w k' j) := by
          have hexp : ∀ i j,
              (∑ k : K, (σ k : ℂ) * w k i * star (w k j)) *
                star (∑ k' : K, (σ k' : ℂ) * w k' i * star (w k' j)) =
              ∑ k : K, ∑ k' : K,
                (σ k : ℂ) * (σ k' : ℂ) * (star (w k' i) * w k i) * (star (w k j) * w k' j) := by
            intro i j
            simp only [star_sum, star_mul', star_star, Complex.star_def, Complex.conj_ofReal,
              Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by
              simp only [starRingEnd_self_apply]; ring
          simp_rw [hexp]
          trans (∑ k : K, ∑ k' : K, ∑ i : I, ∑ j : I,
            (σ k : ℂ) * (σ k' : ℂ) * (star (w k' i) * w k i) * (star (w k j) * w k' j))
          · trans (∑ i : I, ∑ k : K, ∑ j : I, ∑ k' : K,
              (σ k : ℂ) * (σ k' : ℂ) * (star (w k' i) * w k i) * (star (w k j) * w k' j))
            · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              trans (∑ i : I, ∑ k' : K, ∑ j : I,
                (σ k : ℂ) * (σ k' : ℂ) * (star (w k' i) * w k i) * (star (w k j) * w k' j))
              · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
              · rw [Finset.sum_comm]
          · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
      _ = ∑ k : K, ((σ k ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : 0 < σ k
          · rw [Finset.sum_eq_single k]
            · rw [horth k k hk hk, if_pos rfl]
              simp [sq]
            · intro k' _ hne
              by_cases hk' : 0 < σ k'
              · rw [horth k' k hk' hk, if_neg hne]; simp
              · have h0 : σ k' = 0 := le_antisymm (not_lt.mp hk') (hσ k')
                simp [h0]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have h0 : σ k = 0 := le_antisymm (not_lt.mp hk) (hσ k)
            simp [h0]
  exact_mod_cast hc

/-- Singular-vector decomposition of a rectangular matrix `M : Matrix I J ℂ` with
`∑ i j, ‖M i j‖² = 1`. -/
private lemma exists_singular_decomp {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (M : Matrix I J ℂ)
    (hM : ∑ i : I, ∑ j : J, ‖M i j‖ ^ 2 = 1) :
    ∃ (σ : I → ℝ) (u : I → I → ℂ) (v : I → J → ℂ),
      (∀ k, 0 ≤ σ k) ∧
      (∀ i j, M i j = ∑ k : I, (σ k : ℂ) * u k i * star (v k j)) ∧
      (vecNormSq (fun p : I × I => ∑ k : I, (σ k : ℂ) * u k p.1 * star (u k p.2)) = 1) ∧
      (vecNormSq (fun q : J × J => ∑ k : I, (σ k : ℂ) * v k q.1 * star (v k q.2)) = 1) := by
  have hPos : (M * Mᴴ).PosSemidef := mul_conjTranspose_posSemidef M
  have hH : (M * Mᴴ).IsHermitian := hPos.isHermitian
  let U : Matrix I I ℂ := hH.eigenvectorUnitary
  let ev : I → ℝ := hH.eigenvalues
  let σ : I → ℝ := fun k => Real.sqrt (ev k)
  let u : I → I → ℂ := fun k i => U i k
  let v : I → J → ℂ := fun k j =>
    if 0 < σ k then ((σ k)⁻¹ : ℂ) * (Mᴴ.mulVec (u k) j) else 0
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
  have hspec : M * Mᴴ = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have h_eig : ∀ k, (M * Mᴴ).mulVec (u k) = (ev k : ℂ) • u k := by
    intro k
    have h1 := congrFun (congrArg Matrix.mulVec hspec) (u k)
    ext i
    have hmul : (U * Matrix.diagonal (fun l => (ev l : ℂ)) * Uᴴ).mulVec (u k) i =
        (ev k : ℂ) * u k i := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hUhu : Uᴴ.mulVec (u k) = Pi.single k 1 := by
        ext l
        have h := congrFun (congrFun hU'U l) k
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, u, Matrix.one_apply,
          Pi.single_apply, eq_comm] using h
      rw [hUhu]
      simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, u, mul_comm]
    simpa [hmul] using congrFun h1 i
  have hu_orth : ∀ k k', ∑ i : I, star (u k i) * u k' i = if k = k' then 1 else 0 := by
    intro k k'
    have h := congrFun (congrFun hU'U k) k'
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, u] using h
  have hv_orth : ∀ k k', 0 < σ k → 0 < σ k' →
      ∑ j : J, star (v k j) * v k' j = if k = k' then 1 else 0 := by
    intro k k' hk hk'
    have hinner : ∑ j : J, star (Mᴴ.mulVec (u k) j) * (Mᴴ.mulVec (u k') j) =
        (ev k' : ℂ) * (if k = k' then 1 else 0) := by
      rw [← quad_mul_conjTranspose, h_eig k', dotProduct_smul, smul_eq_mul]
      simpa [dotProduct, Pi.star_apply] using congrArg ((ev k' : ℂ) * ·) (hu_orth k k')
    have hσk : (σ k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hσk' : (σ k' : ℂ) ≠ 0 := by exact_mod_cast hk'.ne'
    calc ∑ j : J, star (v k j) * v k' j
        = ((σ k)⁻¹ : ℂ) * ((σ k')⁻¹ : ℂ) *
            ∑ j : J, star (Mᴴ.mulVec (u k) j) * (Mᴴ.mulVec (u k') j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [v, hk, hk', ↓reduceIte, star_mul', Complex.star_def,
            map_inv₀, Complex.conj_ofReal]
          ring
      _ = ((σ k)⁻¹ : ℂ) * ((σ k')⁻¹ : ℂ) * ((ev k' : ℂ) * (if k = k' then 1 else 0)) := by
          rw [hinner]
      _ = if k = k' then 1 else 0 := by
          by_cases heq : k = k'
          · subst heq
            have hsq : (ev k : ℂ) = (σ k : ℂ) * (σ k : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hPos.eigenvalues_nonneg k)]
            simp only [↓reduceIte, mul_one, hsq]
            field_simp [hσk]
          · simp [heq]
  have htr_ev : ∑ k : I, ev k = 1 := by
    have htr1 : (M * Mᴴ).trace = ((∑ k : I, ev k : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; exact hH.trace_eq_sum_eigenvalues
    have htr2 : (M * Mᴴ).trace = ((∑ i : I, ∑ j : J, ‖M i j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hM, Complex.ofReal_one] at htr2
    have h3 : ((∑ k : I, ev k : ℝ) : ℂ) = 1 := htr1.symm.trans htr2
    exact_mod_cast h3
  have hsum_σ2 : ∑ k : I, σ k ^ 2 = 1 := by
    rw [← htr_ev]
    exact Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hPos.eigenvalues_nonneg k)
  have hσ_v : ∀ k j, (σ k : ℂ) * star (v k j) = star (Mᴴ.mulVec (u k) j) := by
    intro k j
    by_cases hk : 0 < σ k
    · have hσne : (σ k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      simp only [v, hk, ↓reduceIte, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]
      rw [← mul_assoc, mul_inv_cancel₀ hσne, one_mul]
    · have hσ0 : σ k = 0 := le_antisymm (not_lt.mp hk) (Real.sqrt_nonneg _)
      have hev0 : ev k = 0 := by
        have hsq := Real.sq_sqrt (hPos.eigenvalues_nonneg k)
        dsimp [σ] at hσ0
        rw [hσ0, sq, zero_mul] at hsq
        exact hsq.symm
      have hnorm0 : ∑ j' : J, ‖Mᴴ.mulVec (u k) j'‖ ^ 2 = 0 := by
        have h1 : ((∑ j' : J, ‖Mᴴ.mulVec (u k) j'‖ ^ 2 : ℝ) : ℂ) =
            star (u k) ⬝ᵥ (M * Mᴴ).mulVec (u k) := by
          rw [quad_mul_conjTranspose, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h_eig k, hev0, Complex.ofReal_zero, zero_smul, dotProduct_zero] at h1
        exact_mod_cast h1
      have hvec0 : Mᴴ.mulVec (u k) j = 0 := by
        have hle : ‖Mᴴ.mulVec (u k) j‖ ^ 2 ≤ 0 := by
          rw [← hnorm0]
          exact Finset.single_le_sum (f := fun j' => ‖Mᴴ.mulVec (u k) j'‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (Mᴴ.mulVec (u k) j)])
      simp [hσ0, hvec0]
  refine ⟨σ, u, v, fun k => Real.sqrt_nonneg _, ?_, ?_, ?_⟩
  · intro i j
    calc M i j = ∑ l : I, (if i = l then (1 : ℂ) else 0) * M l j := by simp
      _ = ∑ l : I, (∑ k : I, u k i * star (u k l)) * M l j := by
          refine Finset.sum_congr rfl fun l _ => ?_
          have h := congrFun (congrFun hUU' i) l
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
          rw [h]
      _ = ∑ k : I, u k i * (∑ l : I, star (u k l) * M l j) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ k : I, (σ k : ℂ) * u k i * star (v k j) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hstar : star (Mᴴ.mulVec (u k) j) = ∑ l : I, star (u k l) * M l j := by
            simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
              star_mul', star_star]
            refine Finset.sum_congr rfl fun l _ => by ring
          rw [← hstar, ← hσ_v k j]
          ring
  · rw [vecNormSq_sum_outer σ u (fun k => Real.sqrt_nonneg _) (fun k k' _ _ => hu_orth k k'),
        hsum_σ2]
  · rw [vecNormSq_sum_outer σ v (fun k => Real.sqrt_nonneg _) hv_orth, hsum_σ2]

/-- Bilinear expansion of a product-state quadratic form on `tensorBipartite X Y` when
`α (a₁, a₂) = ∑ k, fA k a₁ * gA k a₂` and `β (b₁, b₂) = ∑ l, fB l b₁ * gB l b₂`. -/
private lemma quad_tensorBipartite_sum {K L : Type*} [Fintype K] [Fintype L]
    (X : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (Y : Matrix (A₂ × B₂) (A₂ × B₂) ℂ)
    (fA : K → A₁ → ℂ) (gA : K → A₂ → ℂ) (fB : L → B₁ → ℂ) (gB : L → B₂ → ℂ) :
    star (prodVec (fun p : A₁ × A₂ => ∑ k : K, fA k p.1 * gA k p.2)
                  (fun q : B₁ × B₂ => ∑ l : L, fB l q.1 * gB l q.2)) ⬝ᵥ
      (tensorBipartite X Y).mulVec
        (prodVec (fun p : A₁ × A₂ => ∑ k : K, fA k p.1 * gA k p.2)
                 (fun q : B₁ × B₂ => ∑ l : L, fB l q.1 * gB l q.2)) =
      ∑ p : (K × L) × (K × L),
        (star (prodVec (fA p.2.1) (fB p.2.2)) ⬝ᵥ X.mulVec (prodVec (fA p.1.1) (fB p.1.2))) *
        (star (prodVec (gA p.2.1) (gB p.2.2)) ⬝ᵥ Y.mulVec (prodVec (gA p.1.1) (gB p.1.2))) := by
  have hprod : prodVec (fun p : A₁ × A₂ => ∑ k : K, fA k p.1 * gA k p.2)
                       (fun q : B₁ × B₂ => ∑ l : L, fB l q.1 * gB l q.2) = fun x =>
      ∑ kl : K × L, prodVec (fA kl.1) (fB kl.2) (x.1.1, x.2.1) *
        prodVec (gA kl.1) (gB kl.2) (x.1.2, x.2.2) := by
    ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
    simp only [prodVec, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hprod]
  simp only [dotProduct, Matrix.mulVec, tensorBipartite, Matrix.of_apply, Pi.star_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  have hstep1 :
      (∑ x : (A₁ × A₂) × (B₁ × B₂), ∑ y : (A₁ × A₂) × (B₁ × B₂), ∑ kl : K × L, ∑ kl' : K × L,
        star (prodVec (fA kl'.1) (fB kl'.2) (x.1.1, x.2.1)) *
        star (prodVec (gA kl'.1) (gB kl'.2) (x.1.2, x.2.2)) *
        (X (x.1.1, x.2.1) (y.1.1, y.2.1) * Y (x.1.2, x.2.2) (y.1.2, y.2.2) *
          (prodVec (fA kl.1) (fB kl.2) (y.1.1, y.2.1) *
            prodVec (gA kl.1) (gB kl.2) (y.1.2, y.2.2)))) =
      ∑ kl' : K × L, ∑ kl : K × L,
        ∑ x : (A₁ × A₂) × (B₁ × B₂), ∑ y : (A₁ × A₂) × (B₁ × B₂),
          (star (prodVec (fA kl'.1) (fB kl'.2) (x.1.1, x.2.1)) *
            X (x.1.1, x.2.1) (y.1.1, y.2.1) * prodVec (fA kl.1) (fB kl.2) (y.1.1, y.2.1)) *
          (star (prodVec (gA kl'.1) (gB kl'.2) (x.1.2, x.2.2)) *
            Y (x.1.2, x.2.2) (y.1.2, y.2.2) * prodVec (gA kl.1) (gB kl.2) (y.1.2, y.2.2)) := by
    trans (∑ x : (A₁ × A₂) × (B₁ × B₂), ∑ kl' : K × L, ∑ y : (A₁ × A₂) × (B₁ × B₂), ∑ kl : K × L,
      (star (prodVec (fA kl'.1) (fB kl'.2) (x.1.1, x.2.1)) *
        X (x.1.1, x.2.1) (y.1.1, y.2.1) * prodVec (fA kl.1) (fB kl.2) (y.1.1, y.2.1)) *
      (star (prodVec (gA kl'.1) (gB kl'.2) (x.1.2, x.2.2)) *
        Y (x.1.2, x.2.2) (y.1.2, y.2.2) * prodVec (gA kl.1) (gB kl.2) (y.1.2, y.2.2)))
    · refine Finset.sum_congr rfl fun x _ => ?_
      trans (∑ y : (A₁ × A₂) × (B₁ × B₂), ∑ kl' : K × L, ∑ kl : K × L,
        (star (prodVec (fA kl'.1) (fB kl'.2) (x.1.1, x.2.1)) *
          X (x.1.1, x.2.1) (y.1.1, y.2.1) * prodVec (fA kl.1) (fB kl.2) (y.1.1, y.2.1)) *
        (star (prodVec (gA kl'.1) (gB kl'.2) (x.1.2, x.2.2)) *
          Y (x.1.2, x.2.2) (y.1.2, y.2.2) * prodVec (gA kl.1) (gB kl.2) (y.1.2, y.2.2)))
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun kl' _ => Finset.sum_congr rfl fun kl _ => by ring
      · rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun kl' _ => ?_
      trans (∑ x : (A₁ × A₂) × (B₁ × B₂), ∑ kl : K × L, ∑ y : (A₁ × A₂) × (B₁ × B₂),
        (star (prodVec (fA kl'.1) (fB kl'.2) (x.1.1, x.2.1)) *
          X (x.1.1, x.2.1) (y.1.1, y.2.1) * prodVec (fA kl.1) (fB kl.2) (y.1.1, y.2.1)) *
        (star (prodVec (gA kl'.1) (gB kl'.2) (x.1.2, x.2.2)) *
          Y (x.1.2, x.2.2) (y.1.2, y.2.2) * prodVec (gA kl.1) (gB kl.2) (y.1.2, y.2.2)))
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · rw [Finset.sum_comm]
  rw [hstep1]
  trans (∑ p : (K × L) × (K × L),
    (∑ x₁ : A₁ × B₁, ∑ y₁ : A₁ × B₁,
      star (prodVec (fA p.2.1) (fB p.2.2) x₁) * X x₁ y₁ * prodVec (fA p.1.1) (fB p.1.2) y₁) *
    (∑ x₂ : A₂ × B₂, ∑ y₂ : A₂ × B₂,
      star (prodVec (gA p.2.1) (gB p.2.2) x₂) * Y x₂ y₂ * prodVec (gA p.1.1) (gB p.1.2) y₂))
  · conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun kl' _ => Finset.sum_congr rfl fun kl _ => ?_
    rw [← (regroupEquiv A₁ B₁ A₂ B₂).sum_comp]
    trans (∑ x : (A₁ × B₁) × (A₂ × B₂), ∑ y : (A₁ × B₁) × (A₂ × B₂),
      (star (prodVec (fA kl'.1) (fB kl'.2) x.1) * X x.1 y.1 * prodVec (fA kl.1) (fB kl.2) y.1) *
      (star (prodVec (gA kl'.1) (gB kl'.2) x.2) * Y x.2 y.2 * prodVec (gA kl.1) (gB kl.2) y.2))
    · refine Finset.sum_congr rfl fun x _ => ((regroupEquiv A₁ B₁ A₂ B₂).sum_comp _).symm
    · rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type (f := fun y : (A₁ × B₁) × (A₂ × B₂) => _)]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.mul_sum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ =>
      Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun y₂ _ => by ring

private lemma quad_star_eq_transpose {I : Type*} [Fintype I] (M : Matrix I I ℂ)
    (hM : M.IsHermitian) (u v : I → ℂ) :
    star (fun i => star (u i)) ⬝ᵥ M.mulVec (fun i => star (v i)) =
      star v ⬝ᵥ (conjMat M).mulVec u := by
  have hT : ∀ i j, M i j = conjMat M j i := fun i j => by
    have h := congrFun (congrFun (conjMat_eq_transpose_of_isHermitian hM) j) i
    simpa [Matrix.transpose_apply] using h.symm
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hT i j]; ring

private lemma quad_conjMat_star {I : Type*} [Fintype I] (M : Matrix I I ℂ) (u v : I → ℂ) :
    star (fun i => star (u i)) ⬝ᵥ (conjMat M).mulVec (fun i => star (v i)) =
      star (star u ⬝ᵥ M.mulVec v) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, conjMat, Matrix.map_apply,
    star_sum, star_mul', star_star, Finset.mul_sum]

/-- **Lemma 1 (Reflection inequality for `h_SEP`)**:
For any positive semidefinite operators `X ≥ 0` on `A₁B₁` and `Y ≥ 0` on `A₂B₂`,
`h_SEP(X ⊗ Y)² ≤ h_SEP(X ⊗ X̄) · h_SEP(Ȳ ⊗ Y)`. -/
theorem reflection_inequality [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]
    (X : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (Y : Matrix (A₂ × B₂) (A₂ × B₂) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    hSEP (tensorBipartite X Y) ^ 2 ≤
      hSEP (tensorBipartite X (conjMat X)) * hSEP (tensorBipartite (conjMat Y) Y) := by
  have hXY_nonneg : 0 ≤ hSEP (tensorBipartite X Y) :=
    hSEP_nonneg (tensorBipartite_posSemidef hX hY)
  have hXX_nonneg : 0 ≤ hSEP (tensorBipartite X (conjMat X)) :=
    hSEP_nonneg (tensorBipartite_posSemidef hX (conjMat_posSemidef hX))
  have hYY_nonneg : 0 ≤ hSEP (tensorBipartite (conjMat Y) Y) :=
    hSEP_nonneg (tensorBipartite_posSemidef (conjMat_posSemidef hY) hY)
  have hRHS_nonneg : 0 ≤ hSEP (tensorBipartite X (conjMat X)) *
      hSEP (tensorBipartite (conjMat Y) Y) :=
    mul_nonneg hXX_nonneg hYY_nonneg
  suffices hsqrt : hSEP (tensorBipartite X Y) ≤
      Real.sqrt (hSEP (tensorBipartite X (conjMat X)) * hSEP (tensorBipartite (conjMat Y) Y)) by
    calc hSEP (tensorBipartite X Y) ^ 2
        ≤ Real.sqrt (hSEP (tensorBipartite X (conjMat X)) *
            hSEP (tensorBipartite (conjMat Y) Y)) ^ 2 :=
          pow_le_pow_left₀ hXY_nonneg hsqrt 2
      _ = hSEP (tensorBipartite X (conjMat X)) * hSEP (tensorBipartite (conjMat Y) Y) :=
          Real.sq_sqrt hRHS_nonneg
  have hne : { r : ℝ | ∃ (α : A₁ × A₂ → ℂ) (β : B₁ × B₂ → ℂ),
      vecNormSq α = 1 ∧ vecNormSq β = 1 ∧
      r = (star (prodVec α β) ⬝ᵥ (tensorBipartite X Y).mulVec (prodVec α β)).re }.Nonempty := by
    obtain ⟨a₁⟩ := ‹Nonempty A₁›; obtain ⟨a₂⟩ := ‹Nonempty A₂›
    obtain ⟨b₁⟩ := ‹Nonempty B₁›; obtain ⟨b₂⟩ := ‹Nonempty B₂›
    refine ⟨_, Pi.single (a₁, a₂) 1, Pi.single (b₁, b₂) 1, ?_, ?_, rfl⟩
    · simp only [vecNormSq]; rw [Finset.sum_eq_single (a₁, a₂)]
      · simp
      · intro x _ hx; simp [Pi.single_eq_of_ne hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [vecNormSq]; rw [Finset.sum_eq_single (b₁, b₂)]
      · simp
      · intro x _ hx; simp [Pi.single_eq_of_ne hx]
      · intro h; exact absurd (Finset.mem_univ _) h
  refine csSup_le hne ?_
  rintro r ⟨α, β, hα, hβ, rfl⟩
  have hMα : ∑ i : A₁, ∑ j : A₂, ‖(Matrix.of fun a₁ a₂ => α (a₁, a₂)) i j‖ ^ 2 = 1 := by
    simpa [vecNormSq, Fintype.sum_prod_type] using hα
  have hMβ : ∑ i : B₁, ∑ j : B₂, ‖(Matrix.of fun b₁ b₂ => β (b₁, b₂)) i j‖ ^ 2 = 1 := by
    simpa [vecNormSq, Fintype.sum_prod_type] using hβ
  obtain ⟨σA, uA, vA, hσA, hA_eq, hNA_norm, hNA'_norm⟩ :=
    exists_singular_decomp (Matrix.of fun a₁ a₂ => α (a₁, a₂)) hMα
  obtain ⟨σB, uB, vB, hσB, hB_eq, hNB_norm, hNB'_norm⟩ :=
    exists_singular_decomp (Matrix.of fun b₁ b₂ => β (b₁, b₂)) hMβ
  let xTerm : (A₁ × B₁) × (A₁ × B₁) → ℂ := fun p =>
    star (prodVec (uA p.2.1) (uB p.2.2)) ⬝ᵥ X.mulVec (prodVec (uA p.1.1) (uB p.1.2))
  let yTerm : (A₁ × B₁) × (A₁ × B₁) → ℂ := fun p =>
    star (prodVec (vA p.1.1) (vB p.1.2)) ⬝ᵥ (conjMat Y).mulVec (prodVec (vA p.2.1) (vB p.2.2))
  let w : (A₁ × B₁) × (A₁ × B₁) → ℝ := fun p =>
    σA p.1.1 * σB p.1.2 * σA p.2.1 * σB p.2.2
  have hw_nonneg : ∀ p, 0 ≤ w p := fun p => by
    dsimp [w]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hσA _) (hσB _)) (hσA _)) (hσB _)
  have hα_fun : α = fun p => ∑ k : A₁, ((σA k : ℂ) * uA k p.1) * star (vA k p.2) := by
    ext ⟨a₁, a₂⟩; exact hA_eq a₁ a₂
  have hβ_fun : β = fun q => ∑ l : B₁, ((σB l : ℂ) * uB l q.1) * star (vB l q.2) := by
    ext ⟨b₁, b₂⟩; exact hB_eq b₁ b₂
  have hexpand : star (prodVec α β) ⬝ᵥ (tensorBipartite X Y).mulVec (prodVec α β) =
      ∑ p : (A₁ × B₁) × (A₁ × B₁), ((w p : ℝ) : ℂ) * xTerm p * yTerm p := by
    rw [hα_fun, hβ_fun, quad_tensorBipartite_sum X Y
      (fun k a₁ => (σA k : ℂ) * uA k a₁) (fun k a₂ => star (vA k a₂))
      (fun l b₁ => (σB l : ℂ) * uB l b₁) (fun l b₂ => star (vB l b₂))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 : prodVec (fun a₁ => (σA p.1.1 : ℂ) * uA p.1.1 a₁)
        (fun b₁ => (σB p.1.2 : ℂ) * uB p.1.2 b₁) =
        ((σA p.1.1 * σB p.1.2 : ℝ) : ℂ) • prodVec (uA p.1.1) (uB p.1.2) := by
      ext ⟨a₁, b₁⟩; simp [prodVec, Complex.ofReal_mul]; ring
    have h2 : prodVec (fun a₁ => (σA p.2.1 : ℂ) * uA p.2.1 a₁)
        (fun b₁ => (σB p.2.2 : ℂ) * uB p.2.2 b₁) =
        ((σA p.2.1 * σB p.2.2 : ℝ) : ℂ) • prodVec (uA p.2.1) (uB p.2.2) := by
      ext ⟨a₁, b₁⟩; simp [prodVec, Complex.ofReal_mul]; ring
    have h3 : prodVec (fun a₂ => star (vA p.1.1 a₂)) (fun b₂ => star (vB p.1.2 b₂)) =
        fun q => star (prodVec (vA p.1.1) (vB p.1.2) q) := by
      ext ⟨a₂, b₂⟩; simp [prodVec, star_mul', mul_comm]
    have h4 : prodVec (fun a₂ => star (vA p.2.1 a₂)) (fun b₂ => star (vB p.2.2 b₂)) =
        fun q => star (prodVec (vA p.2.1) (vB p.2.2) q) := by
      ext ⟨a₂, b₂⟩; simp [prodVec, star_mul', mul_comm]
    rw [h1, h2, h3, h4, quad_star_eq_transpose Y hY.isHermitian,
      Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    dsimp [w, xTerm, yTerm]
    simp only [Complex.ofReal_mul]
    ring
  have hre_sq : (star (prodVec α β) ⬝ᵥ (tensorBipartite X Y).mulVec (prodVec α β)).re ^ 2 ≤
      (∑ p : (A₁ × B₁) × (A₁ × B₁), w p * ‖xTerm p‖ ^ 2) *
      (∑ p : (A₁ × B₁) × (A₁ × B₁), w p * ‖yTerm p‖ ^ 2) := by
    have hnorm : |(star (prodVec α β) ⬝ᵥ (tensorBipartite X Y).mulVec (prodVec α β)).re| ≤
        ∑ p : (A₁ × B₁) × (A₁ × B₁), (Real.sqrt (w p) * ‖xTerm p‖) * (Real.sqrt (w p) * ‖yTerm p‖) := by
      calc |(star (prodVec α β) ⬝ᵥ (tensorBipartite X Y).mulVec (prodVec α β)).re|
          ≤ ‖star (prodVec α β) ⬝ᵥ (tensorBipartite X Y).mulVec (prodVec α β)‖ :=
            Complex.abs_re_le_norm _
        _ = ‖∑ p : (A₁ × B₁) × (A₁ × B₁), ((w p : ℝ) : ℂ) * xTerm p * yTerm p‖ := by rw [hexpand]
        _ ≤ ∑ p : (A₁ × B₁) × (A₁ × B₁), ‖((w p : ℝ) : ℂ) * xTerm p * yTerm p‖ :=
            norm_sum_le _ _
        _ = ∑ p : (A₁ × B₁) × (A₁ × B₁), (Real.sqrt (w p) * ‖xTerm p‖) * (Real.sqrt (w p) * ‖yTerm p‖) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg p)]
            calc w p * ‖xTerm p‖ * ‖yTerm p‖
                = (Real.sqrt (w p) * Real.sqrt (w p)) * ‖xTerm p‖ * ‖yTerm p‖ := by
                  rw [Real.mul_self_sqrt (hw_nonneg p)]
              _ = (Real.sqrt (w p) * ‖xTerm p‖) * (Real.sqrt (w p) * ‖yTerm p‖) := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : (A₁ × B₁) × (A₁ × B₁) => Real.sqrt (w p) * ‖xTerm p‖)
      (fun p : (A₁ × B₁) × (A₁ × B₁) => Real.sqrt (w p) * ‖yTerm p‖)
    have h1 : (∑ p, (Real.sqrt (w p) * ‖xTerm p‖) ^ 2) = ∑ p, w p * ‖xTerm p‖ ^ 2 := by
      refine Finset.sum_congr rfl fun p _ => by rw [mul_pow, Real.sq_sqrt (hw_nonneg p)]
    have h2 : (∑ p, (Real.sqrt (w p) * ‖yTerm p‖) ^ 2) = ∑ p, w p * ‖yTerm p‖ ^ 2 := by
      refine Finset.sum_congr rfl fun p _ => by rw [mul_pow, Real.sq_sqrt (hw_nonneg p)]
    rw [h1, h2] at hcs
    calc (star (prodVec α β) ⬝ᵥ (tensorBipartite X Y).mulVec (prodVec α β)).re ^ 2
        = |(star (prodVec α β) ⬝ᵥ (tensorBipartite X Y).mulVec (prodVec α β)).re| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (∑ p, (Real.sqrt (w p) * ‖xTerm p‖) * (Real.sqrt (w p) * ‖yTerm p‖)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hnorm 2
      _ ≤ (∑ p, w p * ‖xTerm p‖ ^ 2) * (∑ p, w p * ‖yTerm p‖ ^ 2) := hcs
  let vecNA : A₁ × A₁ → ℂ := fun p => ∑ k : A₁, ((σA k : ℂ) * uA k p.1) * star (uA k p.2)
  let vecNB : B₁ × B₁ → ℂ := fun p => ∑ l : B₁, ((σB l : ℂ) * uB l p.1) * star (uB l p.2)
  let vecNA' : A₂ × A₂ → ℂ := fun p => ∑ k : A₁, ((σA k : ℂ) * vA k p.1) * star (vA k p.2)
  let vecNB' : B₂ × B₂ → ℂ := fun p => ∑ l : B₁, ((σB l : ℂ) * vB l p.1) * star (vB l p.2)
  have hX_fac : ∑ p : (A₁ × B₁) × (A₁ × B₁), w p * ‖xTerm p‖ ^ 2 =
      (star (prodVec vecNA vecNB) ⬝ᵥ (tensorBipartite X (conjMat X)).mulVec (prodVec vecNA vecNB)).re := by
    have hc : ((∑ p : (A₁ × B₁) × (A₁ × B₁), w p * ‖xTerm p‖ ^ 2 : ℝ) : ℂ) =
        star (prodVec vecNA vecNB) ⬝ᵥ (tensorBipartite X (conjMat X)).mulVec (prodVec vecNA vecNB) := by
      dsimp only [vecNA, vecNB]
      rw [quad_tensorBipartite_sum X (conjMat X)
        (fun k a₁ => (σA k : ℂ) * uA k a₁) (fun k a₁ => star (uA k a₁))
        (fun l b₁ => (σB l : ℂ) * uB l b₁) (fun l b₁ => star (uB l b₁)), Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h1 : prodVec (fun a₁ => (σA p.1.1 : ℂ) * uA p.1.1 a₁)
          (fun b₁ => (σB p.1.2 : ℂ) * uB p.1.2 b₁) =
          ((σA p.1.1 * σB p.1.2 : ℝ) : ℂ) • prodVec (uA p.1.1) (uB p.1.2) := by
        ext ⟨a₁, b₁⟩; simp [prodVec, Complex.ofReal_mul]; ring
      have h2 : prodVec (fun a₁ => (σA p.2.1 : ℂ) * uA p.2.1 a₁)
          (fun b₁ => (σB p.2.2 : ℂ) * uB p.2.2 b₁) =
          ((σA p.2.1 * σB p.2.2 : ℝ) : ℂ) • prodVec (uA p.2.1) (uB p.2.2) := by
        ext ⟨a₁, b₁⟩; simp [prodVec, Complex.ofReal_mul]; ring
      have h3 : prodVec (fun a₁ => star (uA p.1.1 a₁)) (fun b₁ => star (uB p.1.2 b₁)) =
          fun q => star (prodVec (uA p.1.1) (uB p.1.2) q) := by
        ext ⟨a₁, b₁⟩; simp [prodVec, star_mul', mul_comm]
      have h4 : prodVec (fun a₁ => star (uA p.2.1 a₁)) (fun b₁ => star (uB p.2.2 b₁)) =
          fun q => star (prodVec (uA p.2.1) (uB p.2.2) q) := by
        ext ⟨a₁, b₁⟩; simp [prodVec, star_mul', mul_comm]
      rw [h1, h2, h3, h4, quad_conjMat_star, Matrix.mulVec_smul, dotProduct_smul, star_smul,
        smul_dotProduct, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      have hnorm : ((‖xTerm p‖ ^ 2 : ℝ) : ℂ) = xTerm p * star (xTerm p) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_mul, hnorm]
      dsimp [w, xTerm]
      simp only [Complex.ofReal_mul]
      ring
    have hre := congrArg Complex.re hc
    rw [Complex.ofReal_re] at hre
    exact hre
  have hY_fac : ∑ p : (A₁ × B₁) × (A₁ × B₁), w p * ‖yTerm p‖ ^ 2 =
      (star (prodVec vecNA' vecNB') ⬝ᵥ (tensorBipartite (conjMat Y) Y).mulVec (prodVec vecNA' vecNB')).re := by
    have hc : ((∑ p : (A₁ × B₁) × (A₁ × B₁), w p * ‖yTerm p‖ ^ 2 : ℝ) : ℂ) =
        star (prodVec vecNA' vecNB') ⬝ᵥ (tensorBipartite (conjMat Y) Y).mulVec (prodVec vecNA' vecNB') := by
      dsimp only [vecNA', vecNB']
      rw [quad_tensorBipartite_sum (conjMat Y) Y
        (fun k a₂ => (σA k : ℂ) * vA k a₂) (fun k a₂ => star (vA k a₂))
        (fun l b₂ => (σB l : ℂ) * vB l b₂) (fun l b₂ => star (vB l b₂)), Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h1 : prodVec (fun a₂ => (σA p.1.1 : ℂ) * vA p.1.1 a₂)
          (fun b₂ => (σB p.1.2 : ℂ) * vB p.1.2 b₂) =
          ((σA p.1.1 * σB p.1.2 : ℝ) : ℂ) • prodVec (vA p.1.1) (vB p.1.2) := by
        ext ⟨a₂, b₂⟩; simp [prodVec, Complex.ofReal_mul]; ring
      have h2 : prodVec (fun a₂ => (σA p.2.1 : ℂ) * vA p.2.1 a₂)
          (fun b₂ => (σB p.2.2 : ℂ) * vB p.2.2 b₂) =
          ((σA p.2.1 * σB p.2.2 : ℝ) : ℂ) • prodVec (vA p.2.1) (vB p.2.2) := by
        ext ⟨a₂, b₂⟩; simp [prodVec, Complex.ofReal_mul]; ring
      have h3 : prodVec (fun a₂ => star (vA p.1.1 a₂)) (fun b₂ => star (vB p.1.2 b₂)) =
          fun q => star (prodVec (vA p.1.1) (vB p.1.2) q) := by
        ext ⟨a₂, b₂⟩; simp [prodVec, star_mul', mul_comm]
      have h4 : prodVec (fun a₂ => star (vA p.2.1 a₂)) (fun b₂ => star (vB p.2.2 b₂)) =
          fun q => star (prodVec (vA p.2.1) (vB p.2.2) q) := by
        ext ⟨a₂, b₂⟩; simp [prodVec, star_mul', mul_comm]
      rw [h1, h2, h3, h4, quad_star_eq_transpose Y hY.isHermitian,
        Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
        smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      have hsym : star (prodVec (vA p.2.1) (vB p.2.2)) ⬝ᵥ
          (conjMat Y).mulVec (prodVec (vA p.1.1) (vB p.1.2)) = star (yTerm p) := by
        have hY' := (conjMat_posSemidef hY).isHermitian
        change star (prodVec (vA p.2.1) (vB p.2.2)) ⬝ᵥ
            (conjMat Y).mulVec (prodVec (vA p.1.1) (vB p.1.2)) =
          star (star (prodVec (vA p.1.1) (vB p.1.2)) ⬝ᵥ
            (conjMat Y).mulVec (prodVec (vA p.2.1) (vB p.2.2)))
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hij := congrFun (congrFun hY'.eq i) j
        simp only [Matrix.conjTranspose_apply] at hij
        rw [← hij, star_star]; ring
      rw [hsym]
      have hnorm : ((‖yTerm p‖ ^ 2 : ℝ) : ℂ) = star (yTerm p) * yTerm p := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_mul, hnorm]
      dsimp [w]
      simp only [Complex.ofReal_mul]
      ring
    have hre := congrArg Complex.re hc
    rw [Complex.ofReal_re] at hre
    exact hre
  have hX_le : ∑ p : (A₁ × B₁) × (A₁ × B₁), w p * ‖xTerm p‖ ^ 2 ≤
      hSEP (tensorBipartite X (conjMat X)) := by
    rw [hX_fac]
    exact quad_form_le_hSEP (tensorBipartite X (conjMat X)) vecNA vecNB hNA_norm hNB_norm
  have hY_le : ∑ p : (A₁ × B₁) × (A₁ × B₁), w p * ‖yTerm p‖ ^ 2 ≤
      hSEP (tensorBipartite (conjMat Y) Y) := by
    rw [hY_fac]
    exact quad_form_le_hSEP (tensorBipartite (conjMat Y) Y) vecNA' vecNB' hNA'_norm hNB'_norm
  have hsq_le : (star (prodVec α β) ⬝ᵥ (tensorBipartite X Y).mulVec (prodVec α β)).re ^ 2 ≤
      hSEP (tensorBipartite X (conjMat X)) * hSEP (tensorBipartite (conjMat Y) Y) :=
    hre_sq.trans (mul_le_mul hX_le hY_le
      (Finset.sum_nonneg fun p _ => mul_nonneg (hw_nonneg p) (sq_nonneg _)) hXX_nonneg)
  calc (star (prodVec α β) ⬝ᵥ (tensorBipartite X Y).mulVec (prodVec α β)).re
      ≤ |(star (prodVec α β) ⬝ᵥ (tensorBipartite X Y).mulVec (prodVec α β)).re| := le_abs_self _
    _ = Real.sqrt ((star (prodVec α β) ⬝ᵥ (tensorBipartite X Y).mulVec (prodVec α β)).re ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (hSEP (tensorBipartite X (conjMat X)) * hSEP (tensorBipartite (conjMat Y) Y)) :=
        Real.sqrt_le_sqrt hsq_le

end ReflectionLemma

end InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
