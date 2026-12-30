import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.Core
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Exact Tensor-Product Multiplicativity for Generalized Privacy Tests (Theorem 4)

Proves Theorem 4 (`thm:privacy-mult`) of `regularized-ree-additivity-bounds`:
for any pure bipartite state `|ψ⟩_{A₀B₀} = ∑_i √λ_i |a_i⟩|b_i⟩` with largest Schmidt
coefficient `λ₁`, any controlled shield unitary `U_twist = ∑_{i,j} |a_i⟩⟨a_i| ⊗ |b_j⟩⟨b_j| ⊗ U_{ij}`,
and any positive semidefinite operator `G₂ ≥ 0` on `A₂B₂`,
```
  hSEP (P_{ψ,twist} ⊗ G₂) = λ₁ * hSEP G₂ = hSEP P_{ψ,twist} * hSEP G₂.
```
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

section PrivacyMult

lemma kron_conjTranspose {I₁ J₁ I₂ J₂ : Type*}
    (A : Matrix I₁ J₁ ℂ) (B : Matrix I₂ J₂ ℂ) :
    (kron A B)ᴴ = kron Aᴴ Bᴴ := by
  ext ⟨j₁, j₂⟩ ⟨i₁, i₂⟩
  simp [kron, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul', mul_comm]

lemma kron_mul {I₁ J₁ K₁ I₂ J₂ K₂ : Type*} [Fintype J₁] [Fintype J₂]
    (A₁ : Matrix I₁ J₁ ℂ) (B₁ : Matrix I₂ J₂ ℂ)
    (A₂ : Matrix J₁ K₁ ℂ) (B₂ : Matrix J₂ K₂ ℂ) :
    kron A₁ B₁ * kron A₂ B₂ = kron (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
  simp only [Matrix.mul_apply, kron, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₂ _ => by ring

lemma kron_one {I₁ I₂ : Type*} [DecidableEq I₁] [DecidableEq I₂] :
    kron (1 : Matrix I₁ I₁ ℂ) (1 : Matrix I₂ I₂ ℂ) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [kron, Matrix.one_apply, h1, h2]

lemma kron_unitary {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    {U : Matrix I₁ I₁ ℂ} {V : Matrix I₂ I₂ ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (kron U V)ᴴ * kron U V = 1 := by
  rw [kron_conjTranspose, kron_mul, hU, hV, kron_one]

private lemma quad_conjTranspose_mul {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix J I ℂ) (x : I → ℂ) :
    star x ⬝ᵥ (Mᴴ * M).mulVec x = ((vecNormSq (M.mulVec x) : ℝ) : ℂ) := by
  have h1 : ((vecNormSq (M.mulVec x) : ℝ) : ℂ) = star (M.mulVec x) ⬝ᵥ M.mulVec x := by
    simp only [vecNormSq, dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1]
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  trans (∑ j : J, ∑ i : I, ∑ k : I, star (x i) * star (M j i) * (M j k * x k))
  · trans (∑ i : I, ∑ j : J, ∑ k : I, star (x i) * star (M j i) * (M j k * x k))
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_comm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

private lemma vecNormSq_unitary_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℂ} (hU : Uᴴ * U = 1) (u : I → ℂ) :
    vecNormSq (U.mulVec u) = vecNormSq u := by
  have hc : ((vecNormSq (U.mulVec u) : ℝ) : ℂ) = ((vecNormSq u : ℝ) : ℂ) := by
    rw [← quad_conjTranspose_mul, hU, Matrix.one_mulVec]
    simp only [vecNormSq, dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast hc

/-- Local unitary conjugation preserves `hSEP`. -/
lemma hSEP_localUnitary_conj {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    (UA : Matrix A A ℂ) (UB : Matrix B B ℂ)
    (hUA : UAᴴ * UA = 1) (hUB : UBᴴ * UB = 1)
    (X : Matrix (A × B) (A × B) ℂ) :
    hSEP (kron UA UB * X * (kron UA UB)ᴴ) = hSEP X := by
  have hUA' : UAᴴᴴ * UAᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hUA
  have hUB' : UBᴴᴴ * UBᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hUB
  have hquad : ∀ (u : A → ℂ) (v : B → ℂ),
      star (prodVec u v) ⬝ᵥ (kron UA UB * X * (kron UA UB)ᴴ).mulVec (prodVec u v) =
      star (prodVec (UAᴴ.mulVec u) (UBᴴ.mulVec v)) ⬝ᵥ
        X.mulVec (prodVec (UAᴴ.mulVec u) (UBᴴ.mulVec v)) := by
    intro u v
    have hprod_mul : (kron UA UB)ᴴ.mulVec (prodVec u v) =
        prodVec (UAᴴ.mulVec u) (UBᴴ.mulVec v) := by
      ext ⟨a, b⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, kron,
        Matrix.kroneckerMap_apply, prodVec, Fintype.sum_prod_type, star_mul',
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
    rw [← hprod_mul]
    set U := kron UA UB
    set w := prodVec u v
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    trans (∑ r : A × B, ∑ s : A × B, ∑ p : A × B, ∑ q : A × B,
      star (w p) * U p r * X r s * star (U q s) * w q)
    · trans (∑ p : A × B, ∑ r : A × B, ∑ s : A × B, ∑ q : A × B,
        star (w p) * U p r * X r s * star (U q s) * w q)
      · refine Finset.sum_congr rfl fun p _ => ?_
        trans (∑ q : A × B, ∑ r : A × B, ∑ s : A × B,
          star (w p) * U p r * X r s * star (U q s) * w q)
        · refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
    · refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  unfold hSEP
  congr 1
  ext r
  constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    refine ⟨UAᴴ.mulVec u, UBᴴ.mulVec v, ?_, ?_, ?_⟩
    · rw [vecNormSq_unitary_mulVec hUA' u, hu]
    · rw [vecNormSq_unitary_mulVec hUB' v, hv]
    · rw [hquad]
  · rintro ⟨u, v, hu, hv, rfl⟩
    refine ⟨UA.mulVec u, UB.mulVec v, ?_, ?_, ?_⟩
    · rw [vecNormSq_unitary_mulVec hUA u, hu]
    · rw [vecNormSq_unitary_mulVec hUB v, hv]
    · rw [hquad, Matrix.mulVec_mulVec, hUA, Matrix.one_mulVec,
          Matrix.mulVec_mulVec, hUB, Matrix.one_mulVec]

/-- Standard-basis controlled shield unitary `U_twist = ∑_{i,j} |i⟩⟨i| ⊗ |j⟩⟨j| ⊗ U_{ij}`
on `(A₀ × A₁) × (B₀ × B₁)`. -/
def stdTwistUnitary {A₀ B₀ A₁ B₁ : Type*} [DecidableEq A₀] [DecidableEq B₀]
    (U_shield : A₀ → B₀ → Matrix (A₁ × B₁) (A₁ × B₁) ℂ) :
    Matrix ((A₀ × A₁) × (B₀ × B₁)) ((A₀ × A₁) × (B₀ × B₁)) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = q.1.1 ∧ p.2.1 = q.2.1 then
      U_shield p.1.1 p.2.1 (p.1.2, p.2.2) (q.1.2, q.2.2)
    else 0

/-- Generalized privacy-test projector `P_{ψ,twist} = U_twist (|ψ⟩⟨ψ| ⊗ I) U_twist†`
in the standard Schmidt basis `|ψ⟩ = ∑_i √λ_i |eA i⟩|eB i⟩`. -/
noncomputable def stdPrivacyTest {A₀ B₀ A₁ B₁ I : Type*}
    [Fintype A₀] [DecidableEq A₀] [Fintype B₀] [DecidableEq B₀]
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    [Fintype I] [DecidableEq I]
    (eA : I → A₀) (eB : I → B₀) (lam : I → ℝ)
    (U_shield : A₀ → B₀ → Matrix (A₁ × B₁) (A₁ × B₁) ℂ) :
    Matrix ((A₀ × A₁) × (B₀ × B₁)) ((A₀ × A₁) × (B₀ × B₁)) ℂ :=
  let ψ : A₀ × B₀ → ℂ := fun p =>
    ∑ i : I, if p = (eA i, eB i) then (Real.sqrt (lam i) : ℂ) else 0
  let U := stdTwistUnitary U_shield
  U * tensorBipartite (outerProd ψ) (1 : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) * Uᴴ

/-- **Theorem 4 (Exact tensor-product multiplicativity for generalized privacy tests — standard basis)**:
`h_SEP(P_{ψ,twist} ⊗ G₂) = λ_max · h_SEP(G₂)`. -/
theorem privacy_test_multiplicativity_std {A₀ B₀ A₁ B₁ A₂ B₂ I : Type*}
    [Fintype A₀] [DecidableEq A₀] [Nonempty A₀]
    [Fintype B₀] [DecidableEq B₀] [Nonempty B₀]
    [Fintype A₁] [DecidableEq A₁] [Nonempty A₁]
    [Fintype B₁] [DecidableEq B₁] [Nonempty B₁]
    [Fintype A₂] [DecidableEq A₂] [Nonempty A₂]
    [Fintype B₂] [DecidableEq B₂] [Nonempty B₂]
    [Fintype I] [DecidableEq I]
    (eA : I → A₀) (eB : I → B₀) (heA : Function.Injective eA) (heB : Function.Injective eB)
    (lam : I → ℝ) (hlam_nn : ∀ i, 0 ≤ lam i)
    (lamMax : ℝ) (hlam_le : ∀ i, lam i ≤ lamMax) (hlam_att : ∃ i₀ : I, lam i₀ = lamMax)
    (U_shield : A₀ → B₀ → Matrix (A₁ × B₁) (A₁ × B₁) ℂ)
    (hU_unit : ∀ a₀ b₀, (U_shield a₀ b₀)ᴴ * U_shield a₀ b₀ = 1)
    (G₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) (hG₂ : G₂.PosSemidef) :
    hSEP (tensorBipartite (stdPrivacyTest eA eB lam U_shield) G₂) = lamMax * hSEP G₂ := by
  have hlamMax_nn : 0 ≤ lamMax := by
    obtain ⟨i₀, hi₀⟩ := hlam_att
    rw [← hi₀]; exact hlam_nn i₀
  have hG₂_nn : 0 ≤ hSEP G₂ := hSEP_nonneg hG₂
  let P := stdPrivacyTest eA eB lam U_shield
  let ψ : A₀ × B₀ → ℂ := fun p =>
    ∑ i : I, if p = (eA i, eB i) then (Real.sqrt (lam i) : ℂ) else 0
  -- Spectral square root of G₂: G₂ = Sᴴ * S with S Hermitian
  let hG := hG₂.isHermitian
  let UG : Matrix (A₂ × B₂) (A₂ × B₂) ℂ := hG.eigenvectorUnitary
  let DG : Matrix (A₂ × B₂) (A₂ × B₂) ℂ :=
    Matrix.diagonal (fun k => (Real.sqrt (hG.eigenvalues k) : ℂ))
  let S : Matrix (A₂ × B₂) (A₂ × B₂) ℂ := UG * DG * UGᴴ
  have hS_herm : Sᴴ = S := by
    have hDG : DGᴴ = DG := by
      ext i j; by_cases h : i = j
      · subst h; simp [DG]
      · simp [DG, h, Ne.symm h]
    simp [S, Matrix.conjTranspose_mul, hDG, Matrix.mul_assoc]
  have hS_sq : Sᴴ * S = G₂ := by
    rw [hS_herm]
    have hU'U : UGᴴ * UG = 1 := by
      simpa [UG, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp hG.eigenvectorUnitary.2)
    have hDG2 : DG * DG = Matrix.diagonal (fun k => (hG.eigenvalues k : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext k
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hG₂.eigenvalues_nonneg k)]
    have hspec : G₂ = UG * Matrix.diagonal (fun k => (hG.eigenvalues k : ℂ)) * UGᴴ := by
      simpa [UG, Unitary.conjStarAlgAut_apply, Function.comp_def,
        Matrix.star_eq_conjTranspose] using hG.spectral_theorem
    calc S * S = UG * DG * (UGᴴ * UG) * DG * UGᴴ := by simp [S, Matrix.mul_assoc]
      _ = UG * (DG * DG) * UGᴴ := by rw [hU'U, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = G₂ := by rw [hDG2, ← hspec]
  -- Factor `P = Mᴴ * M` where `M k₁ ((a₀, a₁), (b₀, b₁)) = star (ψ (a₀, b₀)) * star (U_shield a₀ b₀ (a₁, b₁) k₁)`
  let M : Matrix (A₁ × B₁) ((A₀ × A₁) × (B₀ × B₁)) ℂ :=
    Matrix.of fun k₁ p => star (ψ (p.1.1, p.2.1)) * star (U_shield p.1.1 p.2.1 (p.1.2, p.2.2) k₁)
  have hP_factor : P = Mᴴ * M := by
    ext p q
    simp only [P, stdPrivacyTest, stdTwistUnitary, tensorBipartite, outerProd, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, M, star_mul', star_star]
    have hinner : ∀ s : (A₀ × A₁) × (B₀ × B₁),
        (∑ r : (A₀ × A₁) × (B₀ × B₁),
          (if p.1.1 = r.1.1 ∧ p.2.1 = r.2.1 then
            U_shield p.1.1 p.2.1 (p.1.2, p.2.2) (r.1.2, r.2.2) else 0) *
          (ψ (r.1.1, r.2.1) * star (ψ (s.1.1, s.2.1)) *
            if (r.1.2, r.2.2) = (s.1.2, s.2.2) then 1 else 0)) =
        U_shield p.1.1 p.2.1 (p.1.2, p.2.2) (s.1.2, s.2.2) *
          (ψ (p.1.1, p.2.1) * star (ψ (s.1.1, s.2.1))) := by
      intro s
      rw [Finset.sum_eq_single ((p.1.1, s.1.2), (p.2.1, s.2.2))]
      · simp
      · intro r _ hr
        by_cases h1 : p.1.1 = r.1.1 ∧ p.2.1 = r.2.1
        · by_cases h2 : (r.1.2, r.2.2) = (s.1.2, s.2.2)
          · exfalso; apply hr
            rcases r with ⟨⟨ra₀, ra₁⟩, ⟨rb₀, rb₁⟩⟩
            simp only [Prod.mk.injEq] at h1 h2
            simp [h1.1, h1.2, h2.1, h2.2]
          · simp [h2]
        · simp [h1]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    let f : (A₀ × A₁) × (B₀ × B₁) → ℂ := fun s =>
      U_shield p.1.1 p.2.1 (p.1.2, p.2.2) (s.1.2, s.2.2) *
        (ψ (p.1.1, p.2.1) * star (ψ (s.1.1, s.2.1))) *
        star (if q.1.1 = s.1.1 ∧ q.2.1 = s.2.1 then
          U_shield q.1.1 q.2.1 (q.1.2, q.2.2) (s.1.2, s.2.2) else 0)
    trans (∑ s : (A₀ × A₁) × (B₀ × B₁), f s)
    · refine Finset.sum_congr rfl fun s _ => ?_
      change (∑ r : (A₀ × A₁) × (B₀ × B₁),
          (if p.1.1 = r.1.1 ∧ p.2.1 = r.2.1 then
            U_shield p.1.1 p.2.1 (p.1.2, p.2.2) (r.1.2, r.2.2) else 0) *
          (ψ (r.1.1, r.2.1) * star (ψ (s.1.1, s.2.1)) *
            if (r.1.2, r.2.2) = (s.1.2, s.2.2) then 1 else 0)) * _ = _
      rw [hinner s]
    rw [← (regroupEquiv A₀ B₀ A₁ B₁).sum_comp f, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (q.1.1, q.2.1)]
    · refine Finset.sum_congr rfl fun k₁ _ => by simp [f, regroupEquiv]; ring
    · intro ab _ hab
      refine Finset.sum_eq_zero fun k₁ _ => ?_
      have hne : ¬ (q.1.1 = ab.1 ∧ q.2.1 = ab.2) := by
        rintro ⟨h1, h2⟩; exact hab (Prod.ext h1.symm h2.symm)
      change U_shield p.1.1 p.2.1 (p.1.2, p.2.2) (k₁.1, k₁.2) *
          (ψ (p.1.1, p.2.1) * star (ψ (ab.1, ab.2))) *
          star (if q.1.1 = ab.1 ∧ q.2.1 = ab.2 then
            U_shield q.1.1 q.2.1 (q.1.2, q.2.2) (k₁.1, k₁.2) else 0) = 0
      rw [if_neg hne]; simp
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Factor `tensorBipartite P G₂ = Lᴴ * L`
  let L : Matrix ((A₁ × B₁) × (A₂ × B₂)) (((A₀ × A₁) × A₂) × ((B₀ × B₁) × B₂)) ℂ :=
    Matrix.of fun k x => M k.1 (x.1.1, x.2.1) * S k.2 (x.1.2, x.2.2)
  have hPG_factor : tensorBipartite P G₂ = Lᴴ * L := by
    ext x y
    simp only [tensorBipartite, hP_factor, ← hS_sq, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, L]
    rw [Fintype.sum_prod_type (f := fun k : (A₁ × B₁) × (A₂ × B₂) => _), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => by rw [star_mul']; ring
  -- Now prove both inequalities cleanly!
  apply le_antisymm
  · -- Upper bound
    have hne : { r : ℝ | ∃ (α : (A₀ × A₁) × A₂ → ℂ) (β : (B₀ × B₁) × B₂ → ℂ),
        vecNormSq α = 1 ∧ vecNormSq β = 1 ∧
        r = (star (prodVec α β) ⬝ᵥ (tensorBipartite P G₂).mulVec (prodVec α β)).re }.Nonempty := by
      obtain ⟨a₀⟩ := ‹Nonempty A₀›; obtain ⟨a₁⟩ := ‹Nonempty A₁›; obtain ⟨a₂⟩ := ‹Nonempty A₂›
      obtain ⟨b₀⟩ := ‹Nonempty B₀›; obtain ⟨b₁⟩ := ‹Nonempty B₁›; obtain ⟨b₂⟩ := ‹Nonempty B₂›
      refine ⟨_, Pi.single ((a₀, a₁), a₂) 1, Pi.single ((b₀, b₁), b₂) 1, ?_, ?_, rfl⟩
      · simp only [vecNormSq]; rw [Finset.sum_eq_single ((a₀, a₁), a₂)]
        · simp
        · intro x _ hx; simp [Pi.single_eq_of_ne hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [vecNormSq]; rw [Finset.sum_eq_single ((b₀, b₁), b₂)]
        · simp
        · intro x _ hx; simp [Pi.single_eq_of_ne hx]
        · intro h; exact absurd (Finset.mem_univ _) h
    refine csSup_le hne ?_
    rintro r ⟨α, β, hα, hβ, rfl⟩
    let α_slice (a₀ : A₀) : A₁ × A₂ → ℂ := fun p => α ((a₀, p.1), p.2)
    let β_slice (b₀ : B₀) : B₁ × B₂ → ℂ := fun q => β ((b₀, q.1), q.2)
    let w (i : I) : (A₁ × B₁) × (A₂ × B₂) → ℂ :=
      (kron (U_shield (eA i) (eB i))ᴴ S).mulVec
        (fun p => α_slice (eA i) (p.1.1, p.2.1) * β_slice (eB i) (p.1.2, p.2.2))
    -- Step 1: `L.mulVec (prodVec α β) = ∑ i, √λ_i • w i`
    have hL_mul : L.mulVec (prodVec α β) = fun k => ∑ i : I, (Real.sqrt (lam i) : ℂ) * w i k := by
      ext ⟨k₁, k₂⟩
      simp only [Matrix.mulVec, dotProduct, L, M, prodVec, Matrix.of_apply, w, kron,
        Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      let e : ((A₀ × A₁) × A₂) × ((B₀ × B₁) × B₂) ≃
          (A₀ × B₀) × ((A₁ × B₁) × (A₂ × B₂)) :=
        { toFun := fun x => ((x.1.1.1, x.2.1.1), ((x.1.1.2, x.2.1.2), (x.1.2, x.2.2)))
          invFun := fun z => (((z.1.1, z.2.1.1), z.2.2.1), ((z.1.2, z.2.1.2), z.2.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hsum_e : (∑ a₀ : A₀, ∑ a₁ : A₁, ∑ a₂ : A₂, ∑ b₀ : B₀, ∑ b₁ : B₁, ∑ b₂ : B₂,
          star (ψ (a₀, b₀)) * star (U_shield a₀ b₀ (a₁, b₁) k₁) * S k₂ (a₂, b₂) *
            (α ((a₀, a₁), a₂) * β ((b₀, b₁), b₂))) =
          ∑ ab : A₀ × B₀, star (ψ ab) *
            ∑ p₁ : A₁ × B₁, ∑ p₂ : A₂ × B₂,
              star (U_shield ab.1 ab.2 p₁ k₁) * S k₂ p₂ *
                (α_slice ab.1 (p₁.1, p₂.1) * β_slice ab.2 (p₁.2, p₂.2)) := by
        have h1 := (e.sum_comp (fun z =>
          star (ψ z.1) * star (U_shield z.1.1 z.1.2 z.2.1 k₁) * S k₂ z.2.2 *
            (α_slice z.1.1 (z.2.1.1, z.2.2.1) * β_slice z.1.2 (z.2.1.2, z.2.2.2))))
        simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type, α_slice, β_slice] at h1
        rw [h1]
        simp only [Fintype.sum_prod_type, Finset.mul_sum, α_slice, β_slice]
        refine Finset.sum_congr rfl fun a₀ _ => Finset.sum_congr rfl fun b₀ _ =>
          Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
          Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => by ring
      rw [hsum_e]
      have hψ_star : ∀ ab : A₀ × B₀,
          star (ψ ab) = ∑ i : I, if ab = (eA i, eB i) then (Real.sqrt (lam i) : ℂ) else 0 := by
        intro ab
        simp only [ψ, star_sum]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      simp_rw [hψ_star, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (eA i, eB i)]
      · simp only [↓reduceIte, Fintype.sum_prod_type, Finset.mul_sum]
      · intro ab _ hab; simp [hab]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hnorm_eq : (star (prodVec α β) ⬝ᵥ (tensorBipartite P G₂).mulVec (prodVec α β)).re =
        vecNormSq (fun k => ∑ i : I, (Real.sqrt (lam i) : ℂ) * w i k) := by
      rw [hPG_factor, quad_conjTranspose_mul, hL_mul, Complex.ofReal_re]
    -- Step 2: `vecNormSq (w i) ≤ vecNormSq (α_slice (eA i)) * vecNormSq (β_slice (eB i)) * hSEP G₂`
    have hw_bound : ∀ i : I,
        vecNormSq (w i) ≤ vecNormSq (α_slice (eA i)) * vecNormSq (β_slice (eB i)) * hSEP G₂ := by
      intro i
      let vi : (A₁ × B₁) × (A₂ × B₂) → ℂ := fun p =>
        α_slice (eA i) (p.1.1, p.2.1) * β_slice (eB i) (p.1.2, p.2.2)
      have hU_mul : U_shield (eA i) (eB i) * (U_shield (eA i) (eB i))ᴴ = 1 :=
        mul_eq_one_comm.mp (hU_unit (eA i) (eB i))
      have hw_eq : vecNormSq (w i) =
          ∑ a₁ : A₁, ∑ b₁ : B₁,
            (star (prodVec (fun a₂ => α_slice (eA i) (a₁, a₂)) (fun b₂ => β_slice (eB i) (b₁, b₂))) ⬝ᵥ
              G₂.mulVec (prodVec (fun a₂ => α_slice (eA i) (a₁, a₂)) (fun b₂ => β_slice (eB i) (b₁, b₂)))).re := by
        have hc : ((vecNormSq (w i) : ℝ) : ℂ) =
            ∑ a₁ : A₁, ∑ b₁ : B₁,
              star (prodVec (fun a₂ => α_slice (eA i) (a₁, a₂)) (fun b₂ => β_slice (eB i) (b₁, b₂))) ⬝ᵥ
                G₂.mulVec (prodVec (fun a₂ => α_slice (eA i) (a₁, a₂)) (fun b₂ => β_slice (eB i) (b₁, b₂))) := by
          change ((vecNormSq ((kron (U_shield (eA i) (eB i))ᴴ S).mulVec vi) : ℝ) : ℂ) = _
          rw [← quad_conjTranspose_mul, kron_conjTranspose, kron_mul,
            Matrix.conjTranspose_conjTranspose, hU_mul, hS_sq]
          simp only [dotProduct, Matrix.mulVec, kron, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Pi.star_apply, vi, prodVec, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_comm]
          trans (∑ a₂ : A₂, ∑ b₂ : B₂,
            star (α_slice (eA i) (a₁, a₂) * β_slice (eB i) (b₁, b₂)) *
            ∑ a₂' : A₂, ∑ b₂' : B₂,
              G₂ (a₂, b₂) (a₂', b₂') * (α_slice (eA i) (a₁, a₂') * β_slice (eB i) (b₁, b₂')))
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
            congr 1
            rw [Finset.sum_eq_single a₁]
            · rw [Finset.sum_eq_single b₁]
              · simp
              · intro b₁' _ hb₁'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                  by simp [Ne.symm hb₁']
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro a₁' _ ha₁'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha₁']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rfl
        have hre := congrArg Complex.re hc
        rw [Complex.ofReal_re] at hre
        simpa [Complex.re_sum] using hre
      rw [hw_eq]
      calc ∑ a₁ : A₁, ∑ b₁ : B₁,
            (star (prodVec (fun a₂ => α_slice (eA i) (a₁, a₂)) (fun b₂ => β_slice (eB i) (b₁, b₂))) ⬝ᵥ
              G₂.mulVec (prodVec (fun a₂ => α_slice (eA i) (a₁, a₂)) (fun b₂ => β_slice (eB i) (b₁, b₂)))).re
          ≤ ∑ a₁ : A₁, ∑ b₁ : B₁,
              vecNormSq (fun a₂ => α_slice (eA i) (a₁, a₂)) *
              vecNormSq (fun b₂ => β_slice (eB i) (b₁, b₂)) * hSEP G₂ := by
            refine Finset.sum_le_sum fun a₁ _ => Finset.sum_le_sum fun b₁ _ =>
              quad_form_le_hSEP_unnorm G₂ _ _
        _ = vecNormSq (α_slice (eA i)) * vecNormSq (β_slice (eB i)) * hSEP G₂ := by
            simp only [vecNormSq, Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum]
    -- Step 3: Minkowski triangle inequality + Cauchy-Schwarz
    have htri : vecNormSq (fun k => ∑ i : I, (Real.sqrt (lam i) : ℂ) * w i k) ≤
        (∑ i : I, Real.sqrt (lam i) * Real.sqrt (vecNormSq (w i))) ^ 2 := by
      have h1 : ∀ k, ‖∑ i : I, (Real.sqrt (lam i) : ℂ) * w i k‖ ^ 2 ≤
          (∑ i : I, Real.sqrt (lam i) * ‖w i k‖) ^ 2 := fun k => by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        calc ‖∑ i : I, (Real.sqrt (lam i) : ℂ) * w i k‖
            ≤ ∑ i : I, ‖(Real.sqrt (lam i) : ℂ) * w i k‖ := norm_sum_le _ _
          _ = ∑ i : I, Real.sqrt (lam i) * ‖w i k‖ := by
              refine Finset.sum_congr rfl fun i _ => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc vecNormSq (fun k => ∑ i : I, (Real.sqrt (lam i) : ℂ) * w i k)
          ≤ ∑ k, (∑ i : I, Real.sqrt (lam i) * ‖w i k‖) ^ 2 := Finset.sum_le_sum fun k _ => h1 k
        _ = ∑ i : I, ∑ j : I, Real.sqrt (lam i) * Real.sqrt (lam j) *
              ∑ k, ‖w i k‖ * ‖w j k‖ := by
            simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ∑ i : I, ∑ j : I, Real.sqrt (lam i) * Real.sqrt (lam j) *
              (Real.sqrt (vecNormSq (w i)) * Real.sqrt (vecNormSq (w j))) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖w i k‖) (fun k => ‖w j k‖)
            have hnn1 : 0 ≤ ∑ k, ‖w i k‖ * ‖w j k‖ := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
            have hnn2 : 0 ≤ vecNormSq (w i) := Finset.sum_nonneg fun _ _ => sq_nonneg _
            calc ∑ k, ‖w i k‖ * ‖w j k‖
                = Real.sqrt ((∑ k, ‖w i k‖ * ‖w j k‖) ^ 2) := (Real.sqrt_sq hnn1).symm
              _ ≤ Real.sqrt (vecNormSq (w i) * vecNormSq (w j)) := Real.sqrt_le_sqrt hcs
              _ = Real.sqrt (vecNormSq (w i)) * Real.sqrt (vecNormSq (w j)) := Real.sqrt_mul hnn2 _
        _ = (∑ i : I, Real.sqrt (lam i) * Real.sqrt (vecNormSq (w i))) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
    rw [hnorm_eq]
    have hsum_le : ∑ i : I, Real.sqrt (lam i) * Real.sqrt (vecNormSq (w i)) ≤
        Real.sqrt lamMax * Real.sqrt (hSEP G₂) *
          ∑ i : I, Real.sqrt (vecNormSq (α_slice (eA i))) * Real.sqrt (vecNormSq (β_slice (eB i))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hαi : 0 ≤ vecNormSq (α_slice (eA i)) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hβi : 0 ≤ vecNormSq (β_slice (eB i)) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 : Real.sqrt (lam i) ≤ Real.sqrt lamMax := Real.sqrt_le_sqrt (hlam_le i)
      have h2 : Real.sqrt (vecNormSq (w i)) ≤
          Real.sqrt (vecNormSq (α_slice (eA i))) * Real.sqrt (vecNormSq (β_slice (eB i))) *
            Real.sqrt (hSEP G₂) := by
        calc Real.sqrt (vecNormSq (w i))
            ≤ Real.sqrt (vecNormSq (α_slice (eA i)) * vecNormSq (β_slice (eB i)) * hSEP G₂) :=
              Real.sqrt_le_sqrt (hw_bound i)
          _ = Real.sqrt (vecNormSq (α_slice (eA i)) * vecNormSq (β_slice (eB i))) * Real.sqrt (hSEP G₂) :=
              Real.sqrt_mul (mul_nonneg hαi hβi) _
          _ = Real.sqrt (vecNormSq (α_slice (eA i))) * Real.sqrt (vecNormSq (β_slice (eB i))) *
                Real.sqrt (hSEP G₂) := by rw [Real.sqrt_mul hαi]
      have hprod := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      linarith
    have hcs_ab : (∑ i : I, Real.sqrt (vecNormSq (α_slice (eA i))) *
        Real.sqrt (vecNormSq (β_slice (eB i)))) ^ 2 ≤ 1 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : I => Real.sqrt (vecNormSq (α_slice (eA i))))
        (fun i : I => Real.sqrt (vecNormSq (β_slice (eB i))))
      have hA_le : ∑ i : I, Real.sqrt (vecNormSq (α_slice (eA i))) ^ 2 ≤ 1 := by
        calc ∑ i : I, Real.sqrt (vecNormSq (α_slice (eA i))) ^ 2
            = ∑ i : I, vecNormSq (α_slice (eA i)) := Finset.sum_congr rfl fun i _ =>
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = ∑ a₀ ∈ Finset.univ.image eA, vecNormSq (α_slice a₀) :=
                (Finset.sum_image (f := fun a₀ => vecNormSq (α_slice a₀))
                  (fun x _ y _ h => heA h)).symm
          _ ≤ ∑ a₀ : A₀, vecNormSq (α_slice a₀) :=
                Finset.sum_le_univ_sum_of_nonneg fun a₀ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          _ = vecNormSq α := by simp only [vecNormSq, α_slice, Fintype.sum_prod_type]
          _ = 1 := hα
      have hB_le : ∑ i : I, Real.sqrt (vecNormSq (β_slice (eB i))) ^ 2 ≤ 1 := by
        calc ∑ i : I, Real.sqrt (vecNormSq (β_slice (eB i))) ^ 2
            = ∑ i : I, vecNormSq (β_slice (eB i)) := Finset.sum_congr rfl fun i _ =>
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = ∑ b₀ ∈ Finset.univ.image eB, vecNormSq (β_slice b₀) :=
                (Finset.sum_image (f := fun b₀ => vecNormSq (β_slice b₀))
                  (fun x _ y _ h => heB h)).symm
          _ ≤ ∑ b₀ : B₀, vecNormSq (β_slice b₀) :=
                Finset.sum_le_univ_sum_of_nonneg fun b₀ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          _ = vecNormSq β := by simp only [vecNormSq, β_slice, Fintype.sum_prod_type]
          _ = 1 := hβ
      calc (∑ i : I, Real.sqrt (vecNormSq (α_slice (eA i))) *
              Real.sqrt (vecNormSq (β_slice (eB i)))) ^ 2
          ≤ (∑ i : I, Real.sqrt (vecNormSq (α_slice (eA i))) ^ 2) *
            (∑ i : I, Real.sqrt (vecNormSq (β_slice (eB i))) ^ 2) := hcs
        _ ≤ 1 * 1 := mul_le_mul hA_le hB_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc vecNormSq (fun k => ∑ i : I, (Real.sqrt (lam i) : ℂ) * w i k)
        ≤ (∑ i : I, Real.sqrt (lam i) * Real.sqrt (vecNormSq (w i))) ^ 2 := htri
      _ ≤ (Real.sqrt lamMax * Real.sqrt (hSEP G₂) *
            ∑ i : I, Real.sqrt (vecNormSq (α_slice (eA i))) * Real.sqrt (vecNormSq (β_slice (eB i)))) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsum_le 2
      _ = lamMax * hSEP G₂ *
            (∑ i : I, Real.sqrt (vecNormSq (α_slice (eA i))) * Real.sqrt (vecNormSq (β_slice (eB i)))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hlamMax_nn, Real.sq_sqrt hG₂_nn]
      _ ≤ lamMax * hSEP G₂ * 1 :=
          mul_le_mul_of_nonneg_left hcs_ab (mul_nonneg hlamMax_nn hG₂_nn)
      _ = lamMax * hSEP G₂ := mul_one _
  · -- Lower bound
    obtain ⟨i₀, hi₀⟩ := hlam_att
    obtain ⟨a₁₀⟩ := ‹Nonempty A₁›
    obtain ⟨b₁₀⟩ := ‹Nonempty B₁›
    by_cases hlam0 : lamMax = 0
    · rw [hlam0, zero_mul]
      have hP_pos : P.PosSemidef := by
        have h1 : (tensorBipartite (outerProd ψ)
            (1 : Matrix (A₁ × B₁) (A₁ × B₁) ℂ)).PosSemidef :=
          tensorBipartite_posSemidef (outerProd_posSemidef _) Matrix.PosSemidef.one
        have h2 := h1.mul_mul_conjTranspose_same (stdTwistUnitary U_shield)
        simpa [P, stdPrivacyTest, ψ, Matrix.mul_assoc] using h2
      exact hSEP_nonneg (tensorBipartite_posSemidef hP_pos hG₂)
    · have hlam_pos : 0 < lamMax := lt_of_le_of_ne hlamMax_nn (Ne.symm hlam0)
      have hne2 : { r : ℝ | ∃ (x : A₂ → ℂ) (y : B₂ → ℂ),
          vecNormSq x = 1 ∧ vecNormSq y = 1 ∧
          r = (star (prodVec x y) ⬝ᵥ G₂.mulVec (prodVec x y)).re }.Nonempty := by
        obtain ⟨a₂⟩ := ‹Nonempty A₂›; obtain ⟨b₂⟩ := ‹Nonempty B₂›
        refine ⟨_, Pi.single a₂ 1, Pi.single b₂ 1, ?_, ?_, rfl⟩
        · simp only [vecNormSq]; rw [Finset.sum_eq_single a₂]
          · simp
          · intro z _ hz; simp [Pi.single_eq_of_ne hz]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [vecNormSq]; rw [Finset.sum_eq_single b₂]
          · simp
          · intro z _ hz; simp [Pi.single_eq_of_ne hz]
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [show lamMax * hSEP G₂ ≤ hSEP (tensorBipartite P G₂) ↔
          hSEP G₂ ≤ hSEP (tensorBipartite P G₂) / lamMax by
        rw [le_div_iff₀ hlam_pos, mul_comm]]
      refine csSup_le hne2 ?_
      rintro r ⟨x, y, hx, hy, rfl⟩
      rw [le_div_iff₀ hlam_pos, mul_comm]
      let α : (A₀ × A₁) × A₂ → ℂ := fun p =>
        (if p.1 = (eA i₀, a₁₀) then (1 : ℂ) else 0) * x p.2
      let β : (B₀ × B₁) × B₂ → ℂ := fun q =>
        (if q.1 = (eB i₀, b₁₀) then (1 : ℂ) else 0) * y q.2
      have hα : vecNormSq α = 1 := by
        simp only [vecNormSq, α, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (eA i₀)]
        · rw [Finset.sum_eq_single a₁₀]
          · simpa [vecNormSq] using hx
          · intro z _ hz; refine Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hz]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro z _ hz; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            by simp [Prod.mk.injEq, hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hβ : vecNormSq β = 1 := by
        simp only [vecNormSq, β, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (eB i₀)]
        · rw [Finset.sum_eq_single b₁₀]
          · simpa [vecNormSq] using hy
          · intro z _ hz; refine Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hz]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro z _ hz; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            by simp [Prod.mk.injEq, hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hP_diag : P ((eA i₀, a₁₀), (eB i₀, b₁₀)) ((eA i₀, a₁₀), (eB i₀, b₁₀)) = (lamMax : ℂ) := by
        rw [hP_factor, Matrix.mul_apply]
        simp only [Matrix.conjTranspose_apply, M, Matrix.of_apply, star_mul', star_star]
        have hψ0 : ψ (eA i₀, eB i₀) = (Real.sqrt lamMax : ℂ) := by
          simp only [ψ]
          rw [Finset.sum_eq_single i₀]
          · simp [hi₀]
          · intro j _ hj
            have hne : (eA i₀, eB i₀) ≠ (eA j, eB j) := fun h => hj (heA (Prod.mk.inj h).1).symm
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hUU : U_shield (eA i₀) (eB i₀) * (U_shield (eA i₀) (eB i₀))ᴴ = 1 :=
          mul_eq_one_comm.mp (hU_unit (eA i₀) (eB i₀))
        have h1 := congrFun (congrFun hUU (a₁₀, b₁₀)) (a₁₀, b₁₀)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
        calc ∑ k : A₁ × B₁,
              ψ (eA i₀, eB i₀) * U_shield (eA i₀) (eB i₀) (a₁₀, b₁₀) k *
                (star (ψ (eA i₀, eB i₀)) * star (U_shield (eA i₀) (eB i₀) (a₁₀, b₁₀) k))
            = (ψ (eA i₀, eB i₀) * star (ψ (eA i₀, eB i₀))) *
              ∑ k : A₁ × B₁, U_shield (eA i₀) (eB i₀) (a₁₀, b₁₀) k *
                star (U_shield (eA i₀) (eB i₀) (a₁₀, b₁₀) k) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = (lamMax : ℂ) := by
              rw [h1, mul_one, hψ0, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
                Real.mul_self_sqrt hlamMax_nn]
      have heval : (star (prodVec α β) ⬝ᵥ (tensorBipartite P G₂).mulVec (prodVec α β)).re =
          lamMax * (star (prodVec x y) ⬝ᵥ G₂.mulVec (prodVec x y)).re := by
        have hc : star (prodVec α β) ⬝ᵥ (tensorBipartite P G₂).mulVec (prodVec α β) =
            (lamMax : ℂ) * (star (prodVec x y) ⬝ᵥ G₂.mulVec (prodVec x y)) := by
          let e := regroupEquiv (A₀ × A₁) A₂ (B₀ × B₁) B₂
          simp only [dotProduct, Matrix.mulVec, prodVec, α, β, tensorBipartite, Matrix.of_apply,
            Pi.star_apply, Finset.mul_sum]
          rw [← e.symm.sum_comp, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single ((eA i₀, a₁₀), (eB i₀, b₁₀))]
          · refine Finset.sum_congr rfl fun p₂ _ => ?_
            rw [← e.symm.sum_comp, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single ((eA i₀, a₁₀), (eB i₀, b₁₀))]
            · refine Finset.sum_congr rfl fun q₂ _ => ?_
              simp only [e, regroupEquiv, Equiv.coe_fn_symm_mk, ↓reduceIte, one_mul, hP_diag]
              ring
            · intro pq _ hpq
              refine Finset.sum_eq_zero fun q₂ _ => ?_
              have hne : ¬ (pq.1 = (eA i₀, a₁₀) ∧ pq.2 = (eB i₀, b₁₀)) := by
                rintro ⟨h1, h2⟩; exact hpq (Prod.ext h1 h2)
              by_cases h1 : pq.1 = (eA i₀, a₁₀)
              · have h2 : pq.2 ≠ (eB i₀, b₁₀) := fun h => hne ⟨h1, h⟩
                simp [e, regroupEquiv, h1, h2]
              · simp [e, regroupEquiv, h1]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro pq _ hpq
            refine Finset.sum_eq_zero fun p₂ _ => Finset.sum_eq_zero fun y _ => ?_
            have hne : ¬ (pq.1 = (eA i₀, a₁₀) ∧ pq.2 = (eB i₀, b₁₀)) := by
              rintro ⟨h1, h2⟩; exact hpq (Prod.ext h1 h2)
            by_cases h1 : pq.1 = (eA i₀, a₁₀)
            · have h2 : pq.2 ≠ (eB i₀, b₁₀) := fun h => hne ⟨h1, h⟩
              simp [e, regroupEquiv, h1, h2]
            · simp [e, regroupEquiv, h1]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hre := congrArg Complex.re hc
        simpa [Complex.re_ofReal_mul] using hre
      rw [← heval]
      exact quad_form_le_hSEP (tensorBipartite P G₂) α β hα hβ

/-- Single-system privacy-test support value: `h_SEP(P_{ψ,twist}) = λ_max`. -/
theorem privacy_test_hSEP_std {A₀ B₀ A₁ B₁ I : Type*}
    [Fintype A₀] [DecidableEq A₀] [Nonempty A₀]
    [Fintype B₀] [DecidableEq B₀] [Nonempty B₀]
    [Fintype A₁] [DecidableEq A₁] [Nonempty A₁]
    [Fintype B₁] [DecidableEq B₁] [Nonempty B₁]
    [Fintype I] [DecidableEq I]
    (eA : I → A₀) (eB : I → B₀) (heA : Function.Injective eA) (heB : Function.Injective eB)
    (lam : I → ℝ) (hlam_nn : ∀ i, 0 ≤ lam i)
    (lamMax : ℝ) (hlam_le : ∀ i, lam i ≤ lamMax) (hlam_att : ∃ i₀ : I, lam i₀ = lamMax)
    (U_shield : A₀ → B₀ → Matrix (A₁ × B₁) (A₁ × B₁) ℂ)
    (hU_unit : ∀ a₀ b₀, (U_shield a₀ b₀)ᴴ * U_shield a₀ b₀ = 1) :
    hSEP (stdPrivacyTest eA eB lam U_shield) = lamMax := by
  have h1 := privacy_test_multiplicativity_std (A₂ := Unit) (B₂ := Unit)
    eA eB heA heB lam hlam_nn lamMax hlam_le hlam_att U_shield hU_unit
    (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ) Matrix.PosSemidef.one
  have hG1 : hSEP (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ) = 1 := by
    apply le_antisymm
    · refine csSup_le ⟨1, fun _ => 1, fun _ => 1, by simp [vecNormSq], by simp [vecNormSq],
          by simp [prodVec, dotProduct]⟩ ?_
      rintro r ⟨u, v, hu, hv, rfl⟩
      have hu1 : ‖u ()‖ ^ 2 = 1 := by simpa [vecNormSq] using hu
      have hv1 : ‖v ()‖ ^ 2 = 1 := by simpa [vecNormSq] using hv
      have hq : (star (prodVec u v) ⬝ᵥ (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ).mulVec (prodVec u v)).re =
          ‖u ()‖ ^ 2 * ‖v ()‖ ^ 2 := by
        have hc : star (prodVec u v) ⬝ᵥ (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ).mulVec (prodVec u v) =
            ((‖u ()‖ ^ 2 * ‖v ()‖ ^ 2 : ℝ) : ℂ) := by
          simp only [Matrix.one_mulVec, dotProduct, prodVec, Pi.star_apply,
            Fintype.sum_prod_type, Fintype.sum_unique, star_mul', Complex.ofReal_mul]
          have h1 : ((‖u ()‖ ^ 2 : ℝ) : ℂ) = star (u ()) * u () := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have h2 : ((‖v ()‖ ^ 2 : ℝ) : ℂ) = star (v ()) * v () := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [h1, h2]; ring
        have hre := congrArg Complex.re hc
        rw [Complex.ofReal_re] at hre
        exact hre
      rw [hq, hu1, hv1, mul_one]
    · have h := quad_form_le_hSEP (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ)
        (fun _ => 1) (fun _ => 1) (by simp [vecNormSq]) (by simp [vecNormSq])
      simpa [prodVec, dotProduct] using h
  have hP_eq : hSEP (tensorBipartite (stdPrivacyTest eA eB lam U_shield)
      (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ)) = hSEP (stdPrivacyTest eA eB lam U_shield) := by
    unfold hSEP
    congr 1
    ext r
    constructor
    · rintro ⟨α, β, hα, hβ, rfl⟩
      refine ⟨fun p => α (p, ()), fun q => β (q, ()),
        by simpa [vecNormSq, Fintype.sum_prod_type] using hα,
        by simpa [vecNormSq, Fintype.sum_prod_type] using hβ, ?_⟩
      congr 1
      simp only [dotProduct, Matrix.mulVec, tensorBipartite, prodVec, Matrix.of_apply,
        Pi.star_apply, Fintype.sum_prod_type, Fintype.sum_unique, PUnit.default_eq_unit,
        Matrix.one_apply_eq, mul_one]
    · rintro ⟨u, v, hu, hv, rfl⟩
      refine ⟨fun p => u p.1, fun q => v q.1,
        by simpa [vecNormSq, Fintype.sum_prod_type] using hu,
        by simpa [vecNormSq, Fintype.sum_prod_type] using hv, ?_⟩
      congr 1
      simp only [dotProduct, Matrix.mulVec, tensorBipartite, prodVec, Matrix.of_apply,
        Pi.star_apply, Fintype.sum_prod_type, Fintype.sum_unique, PUnit.default_eq_unit,
        Matrix.one_apply_eq, mul_one]
  rw [← hP_eq, h1, hG1, mul_one]

/-- **Theorem 4 (Exact tensor-product multiplicativity for generalized privacy tests — full form)**:
For arbitrary orthonormal bases given by unitaries `VA`, `VB`,
`h_SEP(P_{ψ,twist} ⊗ G₂) = λ_max · h_SEP(G₂) = h_SEP(P_{ψ,twist}) · h_SEP(G₂)`. -/
theorem privacy_test_multiplicativity {A₀ B₀ A₁ B₁ A₂ B₂ I : Type*}
    [Fintype A₀] [DecidableEq A₀] [Nonempty A₀]
    [Fintype B₀] [DecidableEq B₀] [Nonempty B₀]
    [Fintype A₁] [DecidableEq A₁] [Nonempty A₁]
    [Fintype B₁] [DecidableEq B₁] [Nonempty B₁]
    [Fintype A₂] [DecidableEq A₂] [Nonempty A₂]
    [Fintype B₂] [DecidableEq B₂] [Nonempty B₂]
    [Fintype I] [DecidableEq I]
    (VA : Matrix A₀ A₀ ℂ) (VB : Matrix B₀ B₀ ℂ)
    (hVA : VAᴴ * VA = 1) (hVB : VBᴴ * VB = 1)
    (eA : I → A₀) (eB : I → B₀) (heA : Function.Injective eA) (heB : Function.Injective eB)
    (lam : I → ℝ) (hlam_nn : ∀ i, 0 ≤ lam i)
    (lamMax : ℝ) (hlam_le : ∀ i, lam i ≤ lamMax) (hlam_att : ∃ i₀ : I, lam i₀ = lamMax)
    (U_shield : A₀ → B₀ → Matrix (A₁ × B₁) (A₁ × B₁) ℂ)
    (hU_unit : ∀ a₀ b₀, (U_shield a₀ b₀)ᴴ * U_shield a₀ b₀ = 1)
    (G₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) (hG₂ : G₂.PosSemidef) :
    let UA : Matrix (A₀ × A₁) (A₀ × A₁) ℂ := kron VA 1
    let UB : Matrix (B₀ × B₁) (B₀ × B₁) ℂ := kron VB 1
    let P := kron UA UB * stdPrivacyTest eA eB lam U_shield * (kron UA UB)ᴴ
    hSEP (tensorBipartite P G₂) = lamMax * hSEP G₂ ∧
    hSEP (tensorBipartite P G₂) = hSEP P * hSEP G₂ := by
  intro UA UB P
  have hUA : UAᴴ * UA = 1 := kron_unitary hVA (by simp)
  have hUB : UBᴴ * UB = 1 := kron_unitary hVB (by simp)
  have hUA2 : (kron UA (1 : Matrix A₂ A₂ ℂ))ᴴ * kron UA (1 : Matrix A₂ A₂ ℂ) = 1 :=
    kron_unitary hUA (by simp)
  have hUB2 : (kron UB (1 : Matrix B₂ B₂ ℂ))ᴴ * kron UB (1 : Matrix B₂ B₂ ℂ) = 1 :=
    kron_unitary hUB (by simp)
  have hP_conj : hSEP P = lamMax := by
    dsimp [P]
    rw [hSEP_localUnitary_conj UA UB hUA hUB]
    exact privacy_test_hSEP_std eA eB heA heB lam hlam_nn lamMax hlam_le hlam_att U_shield hU_unit
  have hPG_eq : tensorBipartite P G₂ =
      kron (kron UA (1 : Matrix A₂ A₂ ℂ)) (kron UB (1 : Matrix B₂ B₂ ℂ)) *
        tensorBipartite (stdPrivacyTest eA eB lam U_shield) G₂ *
        (kron (kron UA (1 : Matrix A₂ A₂ ℂ)) (kron UB (1 : Matrix B₂ B₂ ℂ)))ᴴ := by
    let e := regroupEquiv (A₀ × A₁) (B₀ × B₁) A₂ B₂
    have hK : kron (kron UA (1 : Matrix A₂ A₂ ℂ)) (kron UB (1 : Matrix B₂ B₂ ℂ)) =
        (kron (kron UA UB) (1 : Matrix (A₂ × B₂) (A₂ × B₂) ℂ)).submatrix e.symm e.symm := by
      ext ⟨⟨p₁, a₂⟩, ⟨q₁, b₂⟩⟩ ⟨⟨p₁', a₂'⟩, ⟨q₁', b₂'⟩⟩
      simp only [kron, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, e, regroupEquiv,
        Equiv.coe_fn_symm_mk, Matrix.one_apply]
      by_cases ha : a₂ = a₂' <;> by_cases hb : b₂ = b₂' <;> simp [ha, hb, Prod.mk.injEq] <;> ring
    rw [hK]
    have hsub_mul : ∀ (X Y : Matrix (((A₀ × A₁) × (B₀ × B₁)) × (A₂ × B₂))
        (((A₀ × A₁) × (B₀ × B₁)) × (A₂ × B₂)) ℂ),
        X.submatrix e.symm e.symm * Y.submatrix e.symm e.symm = (X * Y).submatrix e.symm e.symm := by
      intro X Y; ext i j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact e.symm.sum_comp (fun k => X (e.symm i) k * Y k (e.symm j))
    have hsub_conj : ∀ (X : Matrix (((A₀ × A₁) × (B₀ × B₁)) × (A₂ × B₂))
        (((A₀ × A₁) × (B₀ × B₁)) × (A₂ × B₂)) ℂ),
        (X.submatrix e.symm e.symm)ᴴ = Xᴴ.submatrix e.symm e.symm := by
      intro X; ext i j; rfl
    rw [tensorBipartite_eq_submatrix, tensorBipartite_eq_submatrix, hsub_conj, hsub_mul, hsub_mul]
    congr 1
    rw [kron_conjTranspose, kron_mul, kron_mul, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one]
  have hmain : hSEP (tensorBipartite P G₂) = lamMax * hSEP G₂ := by
    rw [hPG_eq, hSEP_localUnitary_conj _ _ hUA2 hUB2]
    exact privacy_test_multiplicativity_std eA eB heA heB lam hlam_nn lamMax hlam_le hlam_att
      U_shield hU_unit G₂ hG₂
  exact ⟨hmain, by rw [hP_conj]; exact hmain⟩

end PrivacyMult

end InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
