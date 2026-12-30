import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.ReflectionLemma
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.ReeRegularized
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.QuditBell
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.GqslDistillableKey

/-!
# Reflection and Sector-Padding Strong Superadditivity (Theorem 1)

Formalizes Definition 1 (`def:eligible`), Theorem 1 (`thm:reflection`), and the
Proposition 1(b) rate-equivalence corollary of `regularized-ree-additivity-bounds`:
- `LUEligibleTwirl` / `IsLUEligible`: multiplicity-free LU-twirl eligibility (finite
  convex combination of local-unitary conjugations implementing an orthogonal-projection
  twirl `T(X) = ∑_i (Tr(P_i X) / Tr(P_i)) P_i`).
- `conjPairRate_basis_indep` and `conjPairRate_eq_of_LU_conj`: basis-independence of
  `c(r) = (1/2) E_R^∞(r ⊗ r̄)` and `c(r) = E_R^∞(r)` when `r̄ ≅_LU r`.
- `quditBell_conjPairRate_iff`: Proposition 1(b) corollary
  `c(r) = E_R^∞(r) ↔ E_R^∞(r ⊗ F r F) = 2 E_R^∞(r)`.
- `reflection_strong_superadditivity`: for any LU-eligible states `r, s` and any joint
  state `z` with marginals `marginal1 z = r` and `marginal2 z = s`,
  `E_R^∞(z) ≥ c(r) + c(s) = (1/2) E_R^∞(r ⊗ r̄) + (1/2) E_R^∞(s ⊗ s̄)`.
- `reflection_cross_additivity_iff`: full cross-state additivity on the LU-eligible
  class holds iff `c(r) = E_R^∞(r)` for every LU-eligible state `r`.
- `reflection_LU_self_conj_ssa`: when `r̄ ≅_LU r` and `s̄ ≅_LU s`, every joint state `z`
  with marginals `r, s` satisfies `E_R^∞(z) ≥ E_R^∞(r) + E_R^∞(s)` and
  `E_R^∞(r ⊗ s) = E_R^∞(r) + E_R^∞(s)`.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

open InfoTheory

section ReflectionTheorem

private lemma trace_mul_re_nonneg_of_posSemidef {I : Type*} [Fintype I] [DecidableEq I]
    {X Y : Matrix I I ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace.re := by
  have hYH := hY.isHermitian
  have hcyc : (X * Y).trace =
      ∑ j, (hYH.eigenvalues j : ℂ) * (hYH.eigenvectorUnitary.1ᴴ * X * hYH.eigenvectorUnitary.1) j j := by
    conv_lhs => rw [spectral_decomp_mat hYH]
    calc (X * (hYH.eigenvectorUnitary.1 * Matrix.diagonal (fun j => (hYH.eigenvalues j : ℂ)) * hYH.eigenvectorUnitary.1ᴴ)).trace
        = (hYH.eigenvectorUnitary.1ᴴ * (X * (hYH.eigenvectorUnitary.1 * Matrix.diagonal (fun j => (hYH.eigenvalues j : ℂ))))).trace := by
            rw [← Matrix.mul_assoc X, Matrix.trace_mul_comm]
      _ = ((hYH.eigenvectorUnitary.1ᴴ * X * hYH.eigenvectorUnitary.1) * Matrix.diagonal (fun j => (hYH.eigenvalues j : ℂ))).trace := by
            simp only [Matrix.mul_assoc]
      _ = _ := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_eq_single j] <;> simp +contextual [mul_comm]
  rw [hcyc, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Complex.re_ofReal_mul]
  refine mul_nonneg (hY.eigenvalues_nonneg j) ?_
  have hq : ((hYH.eigenvectorUnitary.1ᴴ * X * hYH.eigenvectorUnitary.1) j j).re =
      (star (fun i => hYH.eigenvectorUnitary.1 i j) ⬝ᵥ X.mulVec (fun i => hYH.eigenvectorUnitary.1 i j)).re := by
    congr 1; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
      Pi.star_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
  rw [hq]; simpa [RCLike.re_to_complex] using hX.re_dotProduct_nonneg _

private lemma trace_mul_eq_zero_of_suppIncluded {I : Type*} [Fintype I] [DecidableEq I]
    {M ρ σ : Matrix I I ℂ} (hM : M.PosSemidef) (hσ : σ.PosSemidef)
    (hsupp : suppIncluded ρ σ) (h0 : (M * σ).trace.re = 0) :
    (M * ρ).trace.re = 0 := by
  have hMH := hM.isHermitian
  have htr_eq : ∀ Z : Matrix I I ℂ, (M * Z).trace.re =
      ∑ j, hMH.eigenvalues j * ((hMH.eigenvectorUnitary.1ᴴ * Z * hMH.eigenvectorUnitary.1) j j).re := fun Z => by
    have hcyc : (M * Z).trace =
        ∑ j, (hMH.eigenvalues j : ℂ) * (hMH.eigenvectorUnitary.1ᴴ * Z * hMH.eigenvectorUnitary.1) j j := by
      conv_lhs => arg 1; rw [spectral_decomp_mat hMH]
      calc ((hMH.eigenvectorUnitary.1 * Matrix.diagonal (fun j => (hMH.eigenvalues j : ℂ)) * hMH.eigenvectorUnitary.1ᴴ) * Z).trace
          = (Matrix.diagonal (fun j => (hMH.eigenvalues j : ℂ)) * (hMH.eigenvectorUnitary.1ᴴ * Z * hMH.eigenvectorUnitary.1)).trace := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = _ := by
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_eq_single j]
              · simp
              · intro k _ hk; simp [Ne.symm hk]
              · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hcyc, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => Complex.re_ofReal_mul _ _
  have hq : ∀ (Z : Matrix I I ℂ) (k : I),
      ((hMH.eigenvectorUnitary.1ᴴ * Z * hMH.eigenvectorUnitary.1) k k).re =
      (star (fun i => hMH.eigenvectorUnitary.1 i k) ⬝ᵥ Z.mulVec (fun i => hMH.eigenvectorUnitary.1 i k)).re := fun Z k => by
    congr 1; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
      Pi.star_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
  rw [htr_eq σ] at h0; rw [htr_eq ρ]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : hMH.eigenvalues j = 0
  · rw [hj, zero_mul]
  · have hj_pos : 0 < hMH.eigenvalues j := lt_of_le_of_ne (hM.eigenvalues_nonneg j) (Ne.symm hj)
    have hterm0 : hMH.eigenvalues j * ((hMH.eigenvectorUnitary.1ᴴ * σ * hMH.eigenvectorUnitary.1) j j).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hM.eigenvalues_nonneg k)
        (by rw [hq σ k]; simpa [RCLike.re_to_complex] using hσ.re_dotProduct_nonneg _)).mp h0 j (Finset.mem_univ j)
    have hσv0 : σ.mulVec (fun i => hMH.eigenvectorUnitary.1 i j) = 0 :=
      posSemidef_mulVec_eq_zero_of_quad_eq_zero hσ
        (by rw [← hq σ j]; exact (mul_eq_zero.mp hterm0).resolve_left hj_pos.ne')
    have hρv0 : ρ.mulVec (fun i => hMH.eigenvectorUnitary.1 i j) = 0 := hsupp _ hσv0
    rw [hq ρ j, hρv0, dotProduct_zero, Complex.zero_re, mul_zero]

/-! ### Part 1: `LUEligibleTwirl`, Conjugation, and `conjPairRate` Identities -/

/-- A multiplicity-free orthogonal-projection twirl `T(X) = ∑_i (Tr(P_i X) / Tr(P_i)) P_i`
implemented as a finite convex combination of local-unitary conjugations
`X ↦ (U_k ⊗ V_k) X (U_k ⊗ V_k)ᴴ` (Definition 1 in `main.tex`). -/
structure LUEligibleTwirl (A B : Type*) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    extends EligibleTwirl A B where
  numLU : ℕ
  weight : Fin numLU → ℝ
  unitA : Fin numLU → Matrix A A ℂ
  unitB : Fin numLU → Matrix B B ℂ
  weight_nonneg : ∀ k, 0 ≤ weight k
  weight_sum : ∑ k : Fin numLU, weight k = 1
  unitA_unitary : ∀ k, (unitA k)ᴴ * unitA k = 1
  unitB_unitary : ∀ k, (unitB k)ᴴ * unitB k = 1
  apply_eq_lu_avg : ∀ X : Matrix (A × B) (A × B) ℂ,
    toEligibleTwirl.apply X =
      ∑ k : Fin numLU, (weight k : ℂ) •
        (kron (unitA k) (unitB k) * X * (kron (unitA k) (unitB k))ᴴ)

/-- A bipartite state `r` is LU-eligible if it is fixed by some `LUEligibleTwirl`. -/
def IsLUEligible {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (r : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∃ T : LUEligibleTwirl A B, T.toEligibleTwirl.apply r = r

lemma IsLUEligible.toIsEligible {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {r : Matrix (A × B) (A × B) ℂ} (h : IsLUEligible r) : IsEligible r :=
  let ⟨T, hT⟩ := h; ⟨T.toEligibleTwirl, hT⟩

private lemma conjMat_unitary {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℂ} (hU : Uᴴ * U = 1) : (conjMat U)ᴴ * conjMat U = 1 := by
  rw [← conjMat_conjTranspose, ← conjMat_mul, hU]
  ext i j; by_cases h : i = j <;> simp [conjMat, Matrix.one_apply, h]

private lemma conjMat_kron {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    conjMat (kron X Y) = kron (conjMat X) (conjMat Y) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [conjMat, kron, Matrix.kroneckerMap_apply, star_mul']

private lemma conjMat_smul {I : Type*} (c : ℂ) (X : Matrix I I ℂ) :
    conjMat (c • X) = star c • conjMat X := by
  ext i j; simp [conjMat, star_mul']

private lemma conjMat_sum {I ι : Type*} (s : Finset ι) (f : ι → Matrix I I ℂ) :
    conjMat (∑ k ∈ s, f k) = ∑ k ∈ s, conjMat (f k) := by
  ext i j; simp [conjMat, Matrix.sum_apply, star_sum]

private lemma conjMat_trace {I : Type*} [Fintype I] (X : Matrix I I ℂ) :
    (conjMat X).trace = star X.trace := by
  simp [Matrix.trace, Matrix.diag, conjMat, star_sum]

private lemma conjMat_isHermitian {I : Type*} {X : Matrix I I ℂ} (hX : X.IsHermitian) :
    (conjMat X).IsHermitian := by
  rw [Matrix.IsHermitian, ← conjMat_conjTranspose, hX.eq]

private lemma conjMat_one {I : Type*} [DecidableEq I] :
    conjMat (1 : Matrix I I ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [conjMat, Matrix.one_apply, h]

private lemma tensorBipartite_mul' {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]
    (X₁ X₂ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (Y₁ Y₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    tensorBipartite X₁ Y₁ * tensorBipartite X₂ Y₂ = tensorBipartite (X₁ * X₂) (Y₁ * Y₂) := by
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
  simp only [Matrix.mul_apply, tensorBipartite, Matrix.of_apply, Fintype.sum_prod_type]
  calc ∑ x₁ : A₁, ∑ x₂ : A₂, ∑ y₁ : B₁, ∑ y₂ : B₂,
        (X₁ (a₁, b₁) (x₁, y₁) * Y₁ (a₂, b₂) (x₂, y₂)) *
        (X₂ (x₁, y₁) (c₁, d₁) * Y₂ (x₂, y₂) (c₂, d₂))
      = ∑ x₁ : A₁, ∑ y₁ : B₁, ∑ x₂ : A₂, ∑ y₂ : B₂,
        (X₁ (a₁, b₁) (x₁, y₁) * X₂ (x₁, y₁) (c₁, d₁)) *
        (Y₁ (a₂, b₂) (x₂, y₂) * Y₂ (x₂, y₂) (c₂, d₂)) := by
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun x₂ _ =>
            Finset.sum_congr rfl fun y₂ _ => by ring
    _ = (∑ x₁ : A₁, ∑ y₁ : B₁, X₁ (a₁, b₁) (x₁, y₁) * X₂ (x₁, y₁) (c₁, d₁)) *
        (∑ x₂ : A₂, ∑ y₂ : B₂, Y₁ (a₂, b₂) (x₂, y₂) * Y₂ (x₂, y₂) (c₂, d₂)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ => (Finset.mul_sum ..).symm

private lemma tensorBipartite_conjTranspose' {A₁ B₁ A₂ B₂ : Type*}
    (X : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (Y : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    (tensorBipartite X Y)ᴴ = tensorBipartite Xᴴ Yᴴ := by
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
  simp [Matrix.conjTranspose_apply, tensorBipartite, star_mul']

private lemma tensorBipartite_kron' {A₁ B₁ A₂ B₂ : Type*}
    (UA₁ : Matrix A₁ A₁ ℂ) (UB₁ : Matrix B₁ B₁ ℂ)
    (UA₂ : Matrix A₂ A₂ ℂ) (UB₂ : Matrix B₂ B₂ ℂ) :
    tensorBipartite (kron UA₁ UB₁) (kron UA₂ UB₂) =
      kron (kron UA₁ UA₂) (kron UB₁ UB₂) := by
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
  simp only [tensorBipartite, kron, Matrix.kroneckerMap_apply, Matrix.of_apply]; ring

/-- Helper: local unitary conjugation preserves `ConeSEP` and `SEP`. -/
lemma localUnitary_conj_mem_coneSEP {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    (UA : Matrix A A ℂ) (UB : Matrix B B ℂ)
    {σ : Matrix (A × B) (A × B) ℂ} (hσ : σ ∈ ConeSEP A B) :
    kron UA UB * σ * (kron UA UB)ᴴ ∈ ConeSEP A B := by
  rcases hσ with ⟨m, c, u, v, hc, rfl⟩
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine sum_mem_coneSEP Finset.univ _ fun k _ => smul_mem_coneSEP ?_ (hc k)
  have h1 : kron UA UB * kron (outerProd (u k)) (outerProd (v k)) * (kron UA UB)ᴴ =
      kron (outerProd (UA.mulVec (u k))) (outerProd (UB.mulVec (v k))) := by
    rw [kron_conjTranspose, kron_mul, kron_mul]
    congr 1
    · ext a₁ a₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, outerProd, Matrix.of_apply,
        Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    · ext b₁ b₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, outerProd, Matrix.of_apply,
        Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  rw [h1]
  exact outerProd_prodVec_mem_coneSEP _ _

private lemma localUnitary_conj_mem_SEP' {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    {UA : Matrix A A ℂ} {UB : Matrix B B ℂ}
    (hUA : UAᴴ * UA = 1) (hUB : UBᴴ * UB = 1)
    {σ : Matrix (A × B) (A × B) ℂ} (hσ : σ ∈ SEP A B) :
    kron UA UB * σ * (kron UA UB)ᴴ ∈ SEP A B := by
  refine ⟨localUnitary_conj_mem_coneSEP UA UB hσ.1, ?_⟩
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, kron_unitary hUA hUB, Matrix.one_mul, hσ.2]

/-- Entrywise complex conjugate of an `LUEligibleTwirl`. -/
noncomputable def LUEligibleTwirl.conj {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (T : LUEligibleTwirl A B) : LUEligibleTwirl A B where
  m := T.m
  proj := fun i => conjMat (T.proj i)
  herm := fun i => conjMat_isHermitian (T.herm i)
  idem := fun i => by rw [← conjMat_mul, T.idem i]
  orth := fun i j hij => by rw [← conjMat_mul, T.orth i j hij]; ext p q; simp [conjMat]
  sum_one := by rw [← conjMat_sum, T.sum_one, conjMat_one]
  trace_pos := fun i => by
    rw [conjMat_trace, Complex.star_def, Complex.conj_re]; exact T.trace_pos i
  preserves_SEP := fun σ hσ => by
    have hconj_eq : (∑ i : Fin T.m, (((conjMat (T.proj i) * σ).trace / (conjMat (T.proj i)).trace) : ℂ) •
        conjMat (T.proj i)) = conjMat (T.toEligibleTwirl.apply (conjMat σ)) := by
      unfold EligibleTwirl.apply
      rw [conjMat_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [conjMat_smul]
      congr 1
      rw [star_div₀, ← conjMat_trace, ← conjMat_trace, conjMat_mul, conjMat_conjMat]
    rw [hconj_eq]
    exact conjMat_mem_SEP (T.preserves_SEP _ (conjMat_mem_SEP hσ))
  numLU := T.numLU
  weight := T.weight
  unitA := fun k => conjMat (T.unitA k)
  unitB := fun k => conjMat (T.unitB k)
  weight_nonneg := T.weight_nonneg
  weight_sum := T.weight_sum
  unitA_unitary := fun k => conjMat_unitary (T.unitA_unitary k)
  unitB_unitary := fun k => conjMat_unitary (T.unitB_unitary k)
  apply_eq_lu_avg := fun X => by
    have h1 : (∑ i : Fin T.m, (((conjMat (T.proj i) * X).trace / (conjMat (T.proj i)).trace) : ℂ) •
        conjMat (T.proj i)) = conjMat (T.toEligibleTwirl.apply (conjMat X)) := by
      unfold EligibleTwirl.apply
      rw [conjMat_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [conjMat_smul]
      congr 1
      rw [star_div₀, ← conjMat_trace, ← conjMat_trace, conjMat_mul, conjMat_conjMat]
    change (∑ i : Fin T.m, (((conjMat (T.proj i) * X).trace / (conjMat (T.proj i)).trace) : ℂ) •
        conjMat (T.proj i)) = _
    rw [h1, T.apply_eq_lu_avg (conjMat X), conjMat_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjMat_smul, Complex.star_def, Complex.conj_ofReal, conjMat_mul, conjMat_mul,
      conjMat_conjMat, conjMat_conjTranspose, conjMat_kron]

lemma IsLUEligible.conj {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {r : Matrix (A × B) (A × B) ℂ} (h : IsLUEligible r) : IsLUEligible (conjMat r) := by
  rcases h with ⟨T, hT⟩
  refine ⟨T.conj, ?_⟩
  have h1 : T.conj.toEligibleTwirl.apply (conjMat r) = conjMat (T.toEligibleTwirl.apply r) := by
    unfold EligibleTwirl.apply LUEligibleTwirl.conj
    dsimp only
    rw [conjMat_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjMat_smul]
    congr 1
    rw [star_div₀, ← conjMat_trace, ← conjMat_trace, conjMat_mul]
  rw [h1, hT]

/-- `E_R^∞(r ⊗ r) = 2 * E_R^∞(r)` for any density matrix `r`. -/
lemma regRelEntEntang_tensor_self {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B]
    {r : Matrix (A × B) (A × B) ℂ} (hr : IsDensityMatrix r) :
    regRelEntEntang (tensorBipartite r r) = 2 * regRelEntEntang r := by
  have hrr : IsDensityMatrix (tensorBipartite r r) :=
    ⟨tensorBipartite_posSemidef hr.1 hr.1, by rw [tensorBipartite_trace, hr.2, one_mul]⟩
  have hpow2 : ∀ n : ℕ, relEntEntang (bipartitePower n (tensorBipartite r r)) =
      relEntEntang (bipartitePower (2 * n) r) := fun n => by
    let eA : (Fin n → A × A) ≃ (Fin (2 * n) → A) :=
      (funProdEquiv A A n).trans ((finAddFunEquiv A n n).symm.trans
        (Equiv.arrowCongr (finCongr (by omega : n + n = 2 * n)) (Equiv.refl A)))
    let eB : (Fin n → B × B) ≃ (Fin (2 * n) → B) :=
      (funProdEquiv B B n).trans ((finAddFunEquiv B n n).symm.trans
        (Equiv.arrowCongr (finCongr (by omega : n + n = 2 * n)) (Equiv.refl B)))
    have hsub : bipartitePower n (tensorBipartite r r) =
        (bipartitePower (2 * n) r).submatrix (Prod.map eA eB) (Prod.map eA eB) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [bipartitePower, tensorBipartite, Matrix.submatrix_apply, Matrix.of_apply, Prod.map_apply]
      have hprod : ∏ t : Fin (2 * n), r (eA a₁ t, eB b₁ t) (eA a₂ t, eB b₂ t) =
          (∏ t : Fin n, r ((a₁ t).1, (b₁ t).1) ((a₂ t).1, (b₂ t).1)) *
          (∏ t : Fin n, r ((a₁ t).2, (b₁ t).2) ((a₂ t).2, (b₂ t).2)) := by
        rw [← (finCongr (by omega : n + n = 2 * n)).prod_comp, Fin.prod_univ_add]
        congr 1
        · refine Finset.prod_congr rfl fun t _ => ?_
          simp [eA, eB, funProdEquiv, finAddFunEquiv]
        · refine Finset.prod_congr rfl fun t _ => ?_
          have hna : t.addNat n = Fin.natAdd n t := by ext; simp [add_comm]
          have hcc : ∀ x : Fin (n + n), (finCongr (by omega : n + n = 2 * n)).symm
              ((finCongr (by omega : n + n = 2 * n)) x) = x :=
            fun x => Equiv.symm_apply_apply _ x
          simp only [eA, eB, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
            Function.comp_apply, hcc, finAddFunEquiv, Equiv.coe_fn_symm_mk, funProdEquiv,
            Equiv.coe_fn_mk, hna, Fin.addCases_right]
      rw [hprod, ← Finset.prod_mul_distrib]
    rw [hsub, relEntEntang_submatrix_bipartite eA eB (bipartitePower_isDensityMatrix (2 * n) hr)]
  have ht1 := regRelEntEntang_tendsto hrr
  have ht2' : Tendsto (fun n : ℕ => relEntEntang (bipartitePower (2 * n) r) / (n : ℝ))
      atTop (𝓝 (2 * regRelEntEntang r)) := by
    have h := (regRelEntEntang_tendsto hr).comp
      (tendsto_atTop_atTop.mpr fun N => ⟨N, fun n hn => by omega⟩ : Tendsto (fun n : ℕ => 2 * n) atTop atTop)
    have h2 := h.const_mul 2
    refine h2.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    dsimp only [Function.comp_def]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hn0]
  have heq : (fun n : ℕ => relEntEntang (bipartitePower n (tensorBipartite r r)) / (n : ℝ)) =
      fun n : ℕ => relEntEntang (bipartitePower (2 * n) r) / (n : ℝ) :=
    funext fun n => by rw [hpow2 n]
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2'

/-- If `r̄ = (U_A ⊗ U_B) r (U_A ⊗ U_B)ᴴ` for local unitaries `U_A, U_B`, then `c(r) = E_R^∞(r)`. -/
theorem conjPairRate_eq_of_LU_conj {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B]
    {r : Matrix (A × B) (A × B) ℂ} (hr : IsDensityMatrix r)
    (UA : Matrix A A ℂ) (UB : Matrix B B ℂ)
    (hUA : UAᴴ * UA = 1) (hUB : UBᴴ * UB = 1)
    (hconj : kron UA UB * r * (kron UA UB)ᴴ = conjMat r) :
    conjPairRate r = regRelEntEntang r := by
  unfold conjPairRate
  have h1 : tensorBipartite r (conjMat r) =
      kron (kron (1 : Matrix A A ℂ) UA) (kron (1 : Matrix B B ℂ) UB) *
        tensorBipartite r r *
        (kron (kron (1 : Matrix A A ℂ) UA) (kron (1 : Matrix B B ℂ) UB))ᴴ := by
    rw [← hconj, ← tensorBipartite_kron', tensorBipartite_conjTranspose',
      tensorBipartite_mul', tensorBipartite_mul']
    congr 1
    have hone : kron (1 : Matrix A A ℂ) (1 : Matrix B B ℂ) = 1 := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;>
        simp [kron, Matrix.kroneckerMap_apply, Matrix.one_apply, h1, h2]
    rw [hone, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  have hrr : IsDensityMatrix (tensorBipartite r r) :=
    ⟨tensorBipartite_posSemidef hr.1 hr.1, by rw [tensorBipartite_trace, hr.2, one_mul]⟩
  rw [h1, regRelEntEntang_localUnitary_conj (kron_unitary (by simp) hUA) (kron_unitary (by simp) hUB) hrr,
    regRelEntEntang_tensor_self hr]
  ring

/-- Basis-independence of `c(r)` (remark after Definition 1 in `main.tex`):
changing orthonormal product bases by `W_A ⊗ W_B` preserves `c(r)`. -/
theorem conjPairRate_basis_indep {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B]
    {r : Matrix (A × B) (A × B) ℂ} (hr : IsDensityMatrix r)
    (WA : Matrix A A ℂ) (WB : Matrix B B ℂ)
    (hWA : WAᴴ * WA = 1) (hWB : WBᴴ * WB = 1) :
    conjPairRate (kron WA WB * r * (kron WA WB)ᴴ) = conjPairRate r := by
  unfold conjPairRate
  have hconj : conjMat (kron WA WB * r * (kron WA WB)ᴴ) =
      kron (conjMat WA) (conjMat WB) * conjMat r * (kron (conjMat WA) (conjMat WB))ᴴ := by
    rw [conjMat_mul, conjMat_mul, conjMat_conjTranspose, conjMat_kron]
  have htb : tensorBipartite (kron WA WB * r * (kron WA WB)ᴴ)
        (conjMat (kron WA WB * r * (kron WA WB)ᴴ)) =
      kron (kron WA (conjMat WA)) (kron WB (conjMat WB)) *
        tensorBipartite r (conjMat r) *
        (kron (kron WA (conjMat WA)) (kron WB (conjMat WB)))ᴴ := by
    rw [hconj, ← tensorBipartite_kron', tensorBipartite_conjTranspose',
      tensorBipartite_mul', tensorBipartite_mul']
  have hrbar : IsDensityMatrix (conjMat r) :=
    ⟨conjMat_posSemidef hr.1, by rw [conjMat_trace, hr.2, star_one]⟩
  have hrrbar : IsDensityMatrix (tensorBipartite r (conjMat r)) :=
    ⟨tensorBipartite_posSemidef hr.1 hrbar.1, by rw [tensorBipartite_trace, hr.2, hrbar.2, one_mul]⟩
  rw [htb, regRelEntEntang_localUnitary_conj
    (kron_unitary hWA (conjMat_unitary hWA)) (kron_unitary hWB (conjMat_unitary hWB)) hrrbar]

/-- **Proposition 1(b) corollary**: for any qudit Bell-diagonal state `r`,
`c(r) = E_R^∞(r)` if and only if `E_R^∞(r ⊗ F r F) = 2 E_R^∞(r)`. -/
theorem quditBell_conjPairRate_iff (d : ℕ) [NeZero d]
    (p : ZMod d × ZMod d → ℝ)
    (hr : IsDensityMatrix (quditBellDiag d p)) :
    conjPairRate (quditBellDiag d p) = regRelEntEntang (quditBellDiag d p) ↔
      regRelEntEntang (tensorBipartite (quditBellDiag d p)
        (swapOp (ZMod d) * quditBellDiag d p * swapOp (ZMod d))) =
        2 * regRelEntEntang (quditBellDiag d p) := by
  have hC : (negationUnitary d)ᴴ * negationUnitary d = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, negationUnitary, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (-i)]
    · by_cases h : i = j
      · subst h; simp
      · have hne : -i ≠ -j := fun h' => h (neg_injective h')
        simp [h, hne]
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hF_herm : (swapOp (ZMod d))ᴴ = swapOp (ZMod d) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp only [Matrix.conjTranspose_apply, swapOp, Matrix.of_apply]
    by_cases h : a₂ = b₁ ∧ b₂ = a₁
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬(a₁ = b₂ ∧ b₁ = a₂) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
      simp [h, h']
  have hF_unit : (swapOp (ZMod d))ᴴ * swapOp (ZMod d) = 1 := by
    rw [hF_herm]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.mul_apply, swapOp, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b₁]
    · rw [Finset.sum_eq_single a₁]
      · by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;> simp [h1, h2]
      · intro y _ hy; simp [Ne.symm hy]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hFrF_dm : IsDensityMatrix (swapOp (ZMod d) * quditBellDiag d p * swapOp (ZMod d)) := by
    refine ⟨?_, ?_⟩
    · have h1 : swapOp (ZMod d) * quditBellDiag d p * swapOp (ZMod d) =
          swapOp (ZMod d) * quditBellDiag d p * (swapOp (ZMod d))ᴴ := by rw [hF_herm]
      rw [h1]
      exact hr.1.mul_mul_conjTranspose_same _
    · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      have hF2 : swapOp (ZMod d) * swapOp (ZMod d) = 1 := by
        calc swapOp (ZMod d) * swapOp (ZMod d) = (swapOp (ZMod d))ᴴ * swapOp (ZMod d) := by rw [hF_herm]
          _ = 1 := hF_unit
      rw [hF2, Matrix.one_mul, hr.2]
  have htb : tensorBipartite (quditBellDiag d p) (conjMat (quditBellDiag d p)) =
      kron (kron (1 : Matrix (ZMod d) (ZMod d) ℂ) (negationUnitary d))
           (kron (1 : Matrix (ZMod d) (ZMod d) ℂ) (negationUnitary d)) *
        tensorBipartite (quditBellDiag d p) (swapOp (ZMod d) * quditBellDiag d p * swapOp (ZMod d)) *
        (kron (kron (1 : Matrix (ZMod d) (ZMod d) ℂ) (negationUnitary d))
              (kron (1 : Matrix (ZMod d) (ZMod d) ℂ) (negationUnitary d)))ᴴ := by
    rw [(quditBell_conj_eq_swap d p).2, ← tensorBipartite_kron', tensorBipartite_conjTranspose',
      tensorBipartite_mul', tensorBipartite_mul']
    congr 1
    have hone : kron (1 : Matrix (ZMod d) (ZMod d) ℂ) (1 : Matrix (ZMod d) (ZMod d) ℂ) = 1 := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;>
        simp [kron, Matrix.kroneckerMap_apply, Matrix.one_apply, h1, h2]
    rw [hone, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  have hprod_dm : IsDensityMatrix (tensorBipartite (quditBellDiag d p)
      (swapOp (ZMod d) * quditBellDiag d p * swapOp (ZMod d))) :=
    ⟨tensorBipartite_posSemidef hr.1 hFrF_dm.1, by rw [tensorBipartite_trace, hr.2, hFrF_dm.2, one_mul]⟩
  unfold conjPairRate
  rw [htb, regRelEntEntang_localUnitary_conj (kron_unitary (by simp) hC) (kron_unitary (by simp) hC) hprod_dm]
  constructor <;> intro h <;> linarith

/-! ### Part 2: Multi-Copy Sector Projections, Count Vectors, and Chebyshev Typicality -/

/-- `n`-fold tensor product of a sequence of bipartite operators `M : Fin n → Matrix (A × B) (A × B) ℂ`. -/
def bipartiteSeq {A B : Type*} (n : ℕ) (M : Fin n → Matrix (A × B) (A × B) ℂ) :
    Matrix ((Fin n → A) × (Fin n → B)) ((Fin n → A) × (Fin n → B)) ℂ :=
  Matrix.of fun p q => ∏ t : Fin n, M t (p.1 t, p.2 t) (q.1 t, q.2 t)

lemma bipartiteSeq_mul {A B : Type*} [Fintype A] [Fintype B] (n : ℕ)
    (M N : Fin n → Matrix (A × B) (A × B) ℂ) :
    bipartiteSeq n M * bipartiteSeq n N = bipartiteSeq n (fun t => M t * N t) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.mul_apply, bipartiteSeq, Matrix.of_apply]
  let e : ((Fin n → A) × (Fin n → B)) ≃ (Fin n → A × B) :=
    { toFun := fun r t => (r.1 t, r.2 t)
      invFun := fun f => (fun t => (f t).1, fun t => (f t).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc ∑ r : (Fin n → A) × (Fin n → B),
        (∏ t, M t (a₁ t, b₁ t) (r.1 t, r.2 t)) * (∏ t, N t (r.1 t, r.2 t) (a₂ t, b₂ t))
      = ∑ r : (Fin n → A) × (Fin n → B),
        ∏ t, M t (a₁ t, b₁ t) (r.1 t, r.2 t) * N t (r.1 t, r.2 t) (a₂ t, b₂ t) :=
          Finset.sum_congr rfl fun r _ => Finset.prod_mul_distrib.symm
    _ = ∑ f : Fin n → A × B, ∏ t, M t (a₁ t, b₁ t) (f t) * N t (f t) (a₂ t, b₂ t) :=
          e.sum_comp (fun f => ∏ t, M t (a₁ t, b₁ t) (f t) * N t (f t) (a₂ t, b₂ t))
    _ = ∏ t : Fin n, ∑ k : A × B, M t (a₁ t, b₁ t) k * N t k (a₂ t, b₂ t) :=
          (Fintype.prod_sum (fun (t : Fin n) (k : A × B) => M t (a₁ t, b₁ t) k * N t k (a₂ t, b₂ t))).symm

lemma bipartiteSeq_trace {A B : Type*} [Fintype A] [Fintype B] (n : ℕ)
    (M : Fin n → Matrix (A × B) (A × B) ℂ) :
    (bipartiteSeq n M).trace = ∏ t : Fin n, (M t).trace := by
  simp only [Matrix.trace, Matrix.diag, bipartiteSeq, Matrix.of_apply]
  let e : ((Fin n → A) × (Fin n → B)) ≃ (Fin n → A × B) :=
    { toFun := fun r t => (r.1 t, r.2 t)
      invFun := fun f => (fun t => (f t).1, fun t => (f t).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : (∑ r : (Fin n → A) × (Fin n → B), ∏ t : Fin n, M t (r.1 t, r.2 t) (r.1 t, r.2 t)) =
      ∑ f : Fin n → A × B, ∏ t : Fin n, M t (f t) (f t) :=
    e.sum_comp (fun f => ∏ t, M t (f t) (f t))
  rw [h1, ← Fintype.prod_sum (fun (t : Fin n) (k : A × B) => M t k k)]

lemma bipartiteSeq_isHermitian {A B : Type*} (n : ℕ)
    (M : Fin n → Matrix (A × B) (A × B) ℂ) (hM : ∀ t, (M t).IsHermitian) :
    (bipartiteSeq n M).IsHermitian := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.conjTranspose_apply, bipartiteSeq, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  have h := congrFun (congrFun (hM t).eq (a₁ t, b₁ t)) (a₂ t, b₂ t)
  simpa [Matrix.conjTranspose_apply] using h

lemma bipartiteSeq_conjMat {A B : Type*} (n : ℕ) (M : Fin n → Matrix (A × B) (A × B) ℂ) :
    conjMat (bipartiteSeq n M) = bipartiteSeq n (fun t => conjMat (M t)) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [conjMat, bipartiteSeq, star_prod]

lemma bipartiteSeq_posSemidef {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (n : ℕ)
    (M : Fin n → Matrix (A × B) (A × B) ℂ) (hM : ∀ t, (M t).PosSemidef) :
    (bipartiteSeq n M).PosSemidef := by
  induction n with
  | zero =>
    have h1 : bipartiteSeq 0 M = 1 := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [bipartiteSeq, Matrix.one_apply, Subsingleton.elim a₁ a₂, Subsingleton.elim b₁ b₂]
    rw [h1]; exact Matrix.PosSemidef.one
  | succ k ih =>
    let M₁ : Fin k → Matrix (A × B) (A × B) ℂ := fun t => M (Fin.castAdd 1 t)
    let M₂ : Matrix (A × B) (A × B) ℂ := M (Fin.last k)
    let eA : (Fin (k + 1) → A) ≃ (Fin k → A) × A :=
      (finAddFunEquiv A k 1).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) A))
    let eB : (Fin (k + 1) → B) ≃ (Fin k → B) × B :=
      (finAddFunEquiv B k 1).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) B))
    have hsub : bipartiteSeq (k + 1) M =
        (tensorBipartite (bipartiteSeq k M₁) M₂).submatrix (Prod.map eA eB) (Prod.map eA eB) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [bipartiteSeq, tensorBipartite, Matrix.submatrix_apply, Matrix.of_apply,
        Prod.map_apply, Fin.prod_univ_castSucc]
      rfl
    rw [hsub]
    exact (tensorBipartite_posSemidef (ih M₁ fun t => hM _) (hM _)).submatrix _

/-- Sector product projector `P_x = ⨂_{t=1}^n P_{x_t}` for `x : Fin n → Fin T.m`. -/
def sectorProj {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T : EligibleTwirl A B) (n : ℕ) (x : Fin n → Fin T.m) :
    Matrix ((Fin n → A) × (Fin n → B)) ((Fin n → A) × (Fin n → B)) ℂ :=
  bipartiteSeq n (fun t => T.proj (x t))

lemma sectorProj_herm {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T : EligibleTwirl A B) (n : ℕ) (x : Fin n → Fin T.m) :
    (sectorProj T n x).IsHermitian :=
  bipartiteSeq_isHermitian n _ fun t => T.herm (x t)

lemma sectorProj_idem {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T : EligibleTwirl A B) (n : ℕ) (x : Fin n → Fin T.m) :
    sectorProj T n x * sectorProj T n x = sectorProj T n x := by
  unfold sectorProj; rw [bipartiteSeq_mul]; congr 1; funext t; exact T.idem (x t)

lemma sectorProj_orth {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T : EligibleTwirl A B) (n : ℕ) {x y : Fin n → Fin T.m} (hxy : x ≠ y) :
    sectorProj T n x * sectorProj T n y = 0 := by
  unfold sectorProj; rw [bipartiteSeq_mul]
  have ⟨t₀, ht₀⟩ : ∃ t : Fin n, x t ≠ y t := by
    by_contra h; push_neg at h; exact hxy (funext h)
  ext p q
  simp only [bipartiteSeq, Matrix.of_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ t₀) (by rw [T.orth _ _ ht₀]; rfl)

lemma sectorProj_sum_one {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T : EligibleTwirl A B) (n : ℕ) :
    ∑ x : Fin n → Fin T.m, sectorProj T n x = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.sum_apply, sectorProj, bipartiteSeq, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [← Fintype.prod_sum (fun (t : Fin n) (i : Fin T.m) => T.proj i (a₁ t, b₁ t) (a₂ t, b₂ t))]
  have h1 : ∀ t : Fin n, (∑ i : Fin T.m, T.proj i (a₁ t, b₁ t) (a₂ t, b₂ t)) =
      if a₁ t = a₂ t ∧ b₁ t = b₂ t then 1 else 0 := fun t => by
    have h := congrFun (congrFun T.sum_one (a₁ t, b₁ t)) (a₂ t, b₂ t)
    simpa [Matrix.sum_apply, Matrix.one_apply, Prod.mk.injEq] using h
  simp_rw [h1]
  by_cases h : a₁ = a₂ ∧ b₁ = b₂
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [if_neg h]
    have ⟨t₀, ht₀⟩ : ∃ t : Fin n, ¬(a₁ t = a₂ t ∧ b₁ t = b₂ t) := by
      by_contra hall; push_neg at hall
      exact h ⟨funext fun t => (hall t).1, funext fun t => (hall t).2⟩
    exact Finset.prod_eq_zero (Finset.mem_univ t₀) (if_neg ht₀)

lemma sectorProj_trace_real {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T : EligibleTwirl A B) (n : ℕ) (x : Fin n → Fin T.m) :
    (sectorProj T n x).trace = ((∏ t : Fin n, (T.proj (x t)).trace.re : ℝ) : ℂ) := by
  unfold sectorProj; rw [bipartiteSeq_trace, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]; exact hermitian_trace_im (T.herm (x t))

lemma sectorProj_trace_pos {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T : EligibleTwirl A B) (n : ℕ) (x : Fin n → Fin T.m) :
    0 < (sectorProj T n x).trace.re := by
  rw [sectorProj_trace_real, Complex.ofReal_re]
  exact Finset.prod_pos fun t _ => T.trace_pos (x t)

/-- Count vector `k(x)_i = |{ t : Fin n | x t = i }|`. -/
def countVec {m : ℕ} {n : ℕ} (x : Fin n → Fin m) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun t : Fin n => x t = i).card

lemma countVec_sum {m n : ℕ} (x : Fin n → Fin m) : ∑ i : Fin m, countVec x i = n := by
  unfold countVec
  have h := Finset.card_eq_sum_card_fiberwise (f := x) (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin m))) (fun _ _ => Finset.mem_univ _)
  simpa using h.symm

lemma countVec_perm {m n : ℕ} (x : Fin n → Fin m) (π : Equiv.Perm (Fin n)) (i : Fin m) :
    countVec (x ∘ π) i = countVec x i := by
  unfold countVec
  refine Finset.card_bij (fun t _ => π t) ?_ ?_ ?_
  · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at ht ⊢; exact ht
  · intro t₁ _ t₂ _ h; exact π.injective h
  · intro t ht; refine ⟨π.symm t, ?_, π.apply_symm_apply t⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, Equiv.apply_symm_apply] at ht ⊢
    exact ht

/-- Typical count set `A_n` from Eq. (10) of `main.tex`. -/
def typCounts {m : ℕ} (p : Fin m → ℝ) (n : ℕ) : Set (Fin m → ℕ) :=
  { k | (∑ i : Fin m, k i = n) ∧
        (∀ i : Fin m, |(k i : ℝ) - (n : ℝ) * p i| ≤ (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
        (∀ i : Fin m, p i = 0 → k i = 0) }

/-- Typical-sector projector `T_n = ∑_{x : k(x) ∈ A_n} P_x`. -/
noncomputable def typProj {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T : EligibleTwirl A B) (p : Fin T.m → ℝ) (n : ℕ) :
    Matrix ((Fin n → A) × (Fin n → B)) ((Fin n → A) × (Fin n → B)) ℂ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin T.m => countVec x ∈ typCounts p n),
    sectorProj T n x

lemma typProj_posSemidef_and_le_one {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (T : EligibleTwirl A B) (p : Fin T.m → ℝ) (n : ℕ) :
    (typProj T p n).PosSemidef ∧ (1 - typProj T p n).PosSemidef := by
  classical
  have hP_psd : ∀ x : Fin n → Fin T.m, (sectorProj T n x).PosSemidef := fun x => by
    rw [← sectorProj_idem T n x]
    simpa [(sectorProj_herm T n x).eq] using Matrix.posSemidef_conjTranspose_mul_self (sectorProj T n x)
  refine ⟨posSemidef_sum _ _ fun x _ => hP_psd x, ?_⟩
  have hcompl : 1 - typProj T p n =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin T.m => countVec x ∉ typCounts p n),
        sectorProj T n x := by
    unfold typProj
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n → Fin T.m)))
      (p := fun x => countVec x ∈ typCounts p n) (f := fun x => sectorProj T n x)
    rw [sectorProj_sum_one T n] at hsplit
    rw [← hsplit, add_sub_cancel_left]
  rw [hcompl]
  exact posSemidef_sum _ _ fun x _ => hP_psd x

/-- Elementary binomial variance identity for `Fin n → Fin m`:
`∑ x, (∏ t, p (x t)) * (countVec x i - n * p i)^2 = n * p i * (1 - p i)`. -/
private lemma binomial_variance {m n : ℕ} (p : Fin m → ℝ) (hp_sum : ∑ j : Fin m, p j = 1) (i : Fin m) :
    ∑ x : Fin n → Fin m, (∏ t : Fin n, p (x t)) * ((countVec x i : ℝ) - (n : ℝ) * p i) ^ 2 =
      (n : ℝ) * p i * (1 - p i) := by
  let ind : Fin m → ℝ := fun j => if j = i then 1 - p i else -p i
  have hind_mean : ∑ j : Fin m, p j * ind j = 0 := by
    have h1 : ∀ j : Fin m, p j * ind j = (if j = i then p i else 0) - p j * p i := fun j => by
      dsimp [ind]; split_ifs with h
      · subst h; ring
      · ring
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i (fun _ => p i),
      if_pos (Finset.mem_univ i), ← Finset.sum_mul, hp_sum, one_mul, sub_self]
  have hind_var : ∑ j : Fin m, p j * (ind j) ^ 2 = p i * (1 - p i) := by
    have h1 : ∀ j : Fin m, p j * (ind j) ^ 2 =
        (if j = i then p i * (1 - 2 * p i) else 0) + p j * p i ^ 2 := fun j => by
      dsimp [ind]; split_ifs with h
      · subst h; ring
      · ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i (fun _ => p i * (1 - 2 * p i)),
      if_pos (Finset.mem_univ i), ← Finset.sum_mul, hp_sum, one_mul]; ring
  have hdev : ∀ x : Fin n → Fin m, (countVec x i : ℝ) - (n : ℝ) * p i = ∑ t : Fin n, ind (x t) := fun x => by
    have hcard : (countVec x i : ℝ) = ∑ t : Fin n, if x t = i then (1 : ℝ) else 0 := by
      unfold countVec; simp [Finset.sum_boole]
    rw [hcard]
    have hnp : (n : ℝ) * p i = ∑ _t : Fin n, p i := by simp
    rw [hnp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => by dsimp [ind]; split_ifs <;> ring
  simp_rw [hdev, sq, Finset.sum_mul, Finset.mul_sum]
  calc ∑ x : Fin n → Fin m, ∑ t₁ : Fin n, ∑ t₂ : Fin n,
        (∏ t : Fin n, p (x t)) * (ind (x t₁) * ind (x t₂))
      = ∑ t₁ : Fin n, ∑ t₂ : Fin n, ∑ x : Fin n → Fin m,
        (∏ t : Fin n, p (x t)) * (ind (x t₁) * ind (x t₂)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_comm
    _ = ∑ t₁ : Fin n, ∑ t₂ : Fin n, if t₁ = t₂ then p i * (1 - p i) else 0 := by
          refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
          by_cases h12 : t₁ = t₂
          · subst h12; rw [if_pos rfl]
            have hfac : ∀ x : Fin n → Fin m,
                (∏ t : Fin n, p (x t)) * (ind (x t₁) * ind (x t₁)) =
                ∏ t : Fin n, if t = t₁ then p (x t) * (ind (x t)) ^ 2 else p (x t) := fun x => by
              rw [← Finset.mul_prod_erase Finset.univ (fun t => p (x t)) (Finset.mem_univ t₁),
                  ← Finset.mul_prod_erase Finset.univ
                    (fun t => if t = t₁ then p (x t) * (ind (x t)) ^ 2 else p (x t)) (Finset.mem_univ t₁),
                  if_pos rfl]
              have hrest : ∏ t ∈ Finset.univ.erase t₁, (if t = t₁ then p (x t) * (ind (x t)) ^ 2 else p (x t)) =
                  ∏ t ∈ Finset.univ.erase t₁, p (x t) :=
                Finset.prod_congr rfl fun t ht => if_neg (Finset.mem_erase.mp ht).1
              rw [hrest]; ring
            rw [Finset.sum_congr rfl fun x _ => hfac x,
                ← Fintype.prod_sum (fun (t : Fin n) (j : Fin m) =>
                  if t = t₁ then p j * (ind j) ^ 2 else p j)]
            rw [Finset.prod_eq_single t₁]
            · simp only [↓reduceIte, hind_var]
            · intro t _ ht; simp only [ht, ↓reduceIte, hp_sum]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [if_neg h12]
            have hfac : ∀ x : Fin n → Fin m,
                (∏ t : Fin n, p (x t)) * (ind (x t₁) * ind (x t₂)) =
                ∏ t : Fin n, if t = t₁ then p (x t) * ind (x t)
                  else if t = t₂ then p (x t) * ind (x t) else p (x t) := fun x => by
              have h1 : ∏ t : Fin n, p (x t) =
                  p (x t₁) * (p (x t₂) * ∏ t ∈ (Finset.univ.erase t₁).erase t₂, p (x t)) := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₁),
                    ← Finset.mul_prod_erase (Finset.univ.erase t₁) _ (Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ t₂⟩)]
              have h2 : ∏ t : Fin n, (if t = t₁ then p (x t) * ind (x t)
                    else if t = t₂ then p (x t) * ind (x t) else p (x t)) =
                  (p (x t₁) * ind (x t₁)) * ((p (x t₂) * ind (x t₂)) *
                    ∏ t ∈ (Finset.univ.erase t₁).erase t₂, p (x t)) := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₁), if_pos rfl,
                    ← Finset.mul_prod_erase (Finset.univ.erase t₁) _ (Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ t₂⟩),
                    if_neg (Ne.symm h12), if_pos rfl]
                congr 2; refine Finset.prod_congr rfl fun t ht => ?_
                have ht2 : t ≠ t₂ := (Finset.mem_erase.mp ht).1
                have ht1 : t ≠ t₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
                simp [ht1, ht2]
              rw [h1, h2]; ring
            rw [Finset.sum_congr rfl fun x _ => hfac x,
                ← Fintype.prod_sum (fun (t : Fin n) (j : Fin m) =>
                  if t = t₁ then p j * ind j else if t = t₂ then p j * ind j else p j)]
            refine Finset.prod_eq_zero (Finset.mem_univ t₁) ?_
            simp only [↓reduceIte, hind_mean]
    _ = (n : ℝ) * p i * (1 - p i) := by
          simp [Finset.sum_ite_eq, mul_assoc]

open Classical in
/-- **Chebyshev tail bound (Eq. (11) of `main.tex`)**:
for any distribution `p` on `Fin m` and `n ≥ 1`,
`∑_{x : k(x) ∉ A_n} ∏_t p(x_t) ≤ (m / 4) * n^{-1/3}`. -/
lemma chebyshev_typCounts_tail {m n : ℕ} (hn : 1 ≤ n)
    (p : Fin m → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin m => countVec x ∉ typCounts p n),
      (∏ t : Fin n, p (x t)) ≤ ((m : ℝ) / 4) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hzero_prob : ∀ x : Fin n → Fin m, (∃ i, p i = 0 ∧ countVec x i ≠ 0) → ∏ t : Fin n, p (x t) = 0 := by
    intro x ⟨i, hi0, hne⟩
    have hnonempty : (Finset.univ.filter fun t : Fin n => x t = i).Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨t₀, ht₀⟩ := hnonempty
    exact Finset.prod_eq_zero (Finset.mem_univ t₀) (by rw [(Finset.mem_filter.mp ht₀).2, hi0])
  have hcheb_i : ∀ i : Fin m,
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin m => (n : ℝ) ^ ((2 : ℝ) / 3) < |(countVec x i : ℝ) - (n : ℝ) * p i|),
        (∏ t : Fin n, p (x t)) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := fun i => by
    have hthr_pos : 0 < ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by positivity
    have hle : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin m => (n : ℝ) ^ ((2 : ℝ) / 3) < |(countVec x i : ℝ) - (n : ℝ) * p i|),
          ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 * (∏ t : Fin n, p (x t)) ≤
        ∑ x : Fin n → Fin m, (∏ t : Fin n, p (x t)) * ((countVec x i : ℝ) - (n : ℝ) * p i) ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun x hx => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Finset.univ) fun x _ _ =>
          mul_nonneg (Finset.prod_nonneg fun t _ => hp_nn (x t)) (sq_nonneg _))
      have hgt := (Finset.mem_filter.mp hx).2
      have hsq : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 ≤ ((countVec x i : ℝ) - (n : ℝ) * p i) ^ 2 := by
        rw [← sq_abs ((countVec x i : ℝ) - (n : ℝ) * p i)]
        exact sq_le_sq' (by linarith [Real.rpow_pos_of_pos hn_pos ((2 : ℝ) / 3)]) hgt.le
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hsq (Finset.prod_nonneg fun t _ => hp_nn (x t))
    rw [← Finset.mul_sum, binomial_variance p hp_sum i] at hle
    have hp_le1 : p i ≤ 1 := by
      rw [← hp_sum]; exact Finset.single_le_sum (fun j _ => hp_nn j) (Finset.mem_univ i)
    have hpi_quad : p i * (1 - p i) ≤ 1 / 4 := by nlinarith [sq_nonneg (p i - 1 / 2)]
    have hnum_le : (n : ℝ) * p i * (1 - p i) ≤ (n : ℝ) / 4 := by nlinarith
    have hpow_eq : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
    rw [hpow_eq] at hle
    have hdiv := (le_div_iff₀' (Real.rpow_pos_of_pos hn_pos ((4 : ℝ) / 3))).mpr (le_trans hle hnum_le)
    refine le_trans hdiv ?_
    have hrhs : (n : ℝ) / 4 / (n : ℝ) ^ ((4 : ℝ) / 3) = (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have h1 : (n : ℝ) / (n : ℝ) ^ ((4 : ℝ) / 3) = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn_pos]; congr 1; norm_num
      linarith [show (n : ℝ) / 4 / (n : ℝ) ^ ((4 : ℝ) / 3) = (1 / 4 : ℝ) * ((n : ℝ) / (n : ℝ) ^ ((4 : ℝ) / 3)) by ring, h1]
    exact hrhs.le
  -- Union bound over `i : Fin m`:
  have hunion : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Fin m => countVec x ∉ typCounts p n),
      ∏ t : Fin n, p (x t) ≤
        ∑ i : Fin m, if (n : ℝ) ^ ((2 : ℝ) / 3) < |(countVec x i : ℝ) - (n : ℝ) * p i| then
          ∏ t : Fin n, p (x t) else 0 := fun x hx => by
    by_cases h0 : ∃ i, p i = 0 ∧ countVec x i ≠ 0
    · rw [hzero_prob x h0]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> exact le_rfl
    · push_neg at h0
      have hnot := (Finset.mem_filter.mp hx).2
      have hex : ∃ i : Fin m, (n : ℝ) ^ ((2 : ℝ) / 3) < |(countVec x i : ℝ) - (n : ℝ) * p i| := by
        by_contra hall; push_neg at hall
        exact hnot ⟨countVec_sum x, hall, h0⟩
      obtain ⟨i₀, hi₀⟩ := hex
      calc ∏ t : Fin n, p (x t)
          = if (n : ℝ) ^ ((2 : ℝ) / 3) < |(countVec x i₀ : ℝ) - (n : ℝ) * p i₀| then
              ∏ t : Fin n, p (x t) else 0 := (if_pos hi₀).symm
        _ ≤ ∑ i : Fin m, if (n : ℝ) ^ ((2 : ℝ) / 3) < |(countVec x i : ℝ) - (n : ℝ) * p i| then
              ∏ t : Fin n, p (x t) else 0 :=
            Finset.single_le_sum (f := fun i =>
              if (n : ℝ) ^ ((2 : ℝ) / 3) < |(countVec x i : ℝ) - (n : ℝ) * p i| then
                ∏ t : Fin n, p (x t) else 0)
              (fun i _ => by
                split_ifs
                · exact Finset.prod_nonneg fun t _ => hp_nn _
                · exact le_rfl)
              (Finset.mem_univ i₀)
  calc ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin m => countVec x ∉ typCounts p n), ∏ t : Fin n, p (x t)
      ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin m => countVec x ∉ typCounts p n),
          ∑ i : Fin m, if (n : ℝ) ^ ((2 : ℝ) / 3) < |(countVec x i : ℝ) - (n : ℝ) * p i| then
            ∏ t : Fin n, p (x t) else 0 := Finset.sum_le_sum hunion
    _ ≤ ∑ x : Fin n → Fin m,
          ∑ i : Fin m, if (n : ℝ) ^ ((2 : ℝ) / 3) < |(countVec x i : ℝ) - (n : ℝ) * p i| then
            ∏ t : Fin n, p (x t) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Finset.univ) fun x _ _ =>
            Finset.sum_nonneg fun i _ => by split_ifs <;> [exact Finset.prod_nonneg fun t _ => hp_nn _; exact le_rfl]
    _ = ∑ i : Fin m, ∑ x ∈ Finset.univ.filter
          (fun x : Fin n → Fin m => (n : ℝ) ^ ((2 : ℝ) / 3) < |(countVec x i : ℝ) - (n : ℝ) * p i|),
          ∏ t : Fin n, p (x t) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ _i : Fin m, (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := Finset.sum_le_sum fun i _ => hcheb_i i
    _ = ((m : ℝ) / 4) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by simp [div_eq_mul_inv]; ring

/-- Decomposition of an eligible state `r = T(r)` into its orthogonal sectors. -/
lemma eligible_state_decomp {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T : EligibleTwirl A B) {r : Matrix (A × B) (A × B) ℂ}
    (hr : IsDensityMatrix r) (hfix : T.apply r = r) :
    let p : Fin T.m → ℝ := fun i => (T.proj i * r).trace.re
    (∀ i, 0 ≤ p i) ∧
    (∑ i : Fin T.m, p i = 1) ∧
    r = ∑ i : Fin T.m, (((p i / (T.proj i).trace.re : ℝ) : ℂ) • T.proj i) := by
  intro p
  have hP_psd : ∀ i, (T.proj i).PosSemidef := fun i => by
    rw [← T.idem i]; simpa [(T.herm i).eq] using Matrix.posSemidef_conjTranspose_mul_self (T.proj i)
  have hP_tr_real : ∀ i, (T.proj i).trace = ((T.proj i).trace.re : ℂ) := fun i => by
    apply Complex.ext; · simp
    · simp only [Complex.ofReal_im]; exact hermitian_trace_im (T.herm i)
  have hPr_real : ∀ i, (T.proj i * r).trace = (p i : ℂ) := fun i => by
    have hconj : star (T.proj i * r).trace = (T.proj i * r).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (T.herm i).eq, hr.1.isHermitian.eq,
        Matrix.trace_mul_comm]
    apply Complex.ext; · simp [p]
    · simp only [Complex.ofReal_im]
      have h2 := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at h2; linarith
  have hp_nn : ∀ i, 0 ≤ p i := fun i => by
    have h1 : (T.proj i * r).trace.re = (T.proj i * r * (T.proj i)ᴴ).trace.re := by
      rw [Matrix.trace_mul_comm (T.proj i * r), ← Matrix.mul_assoc, (T.herm i).eq, T.idem i]
    rw [show p i = (T.proj i * r).trace.re from rfl, h1]
    have hpsd := hr.1.mul_mul_conjTranspose_same (T.proj i)
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_nonneg fun k _ => by
      have h0 : 0 ≤ (star (Pi.single k (1 : ℂ)) ⬝ᵥ (T.proj i * r * (T.proj i)ᴴ).mulVec (Pi.single k 1)).re := by
        simpa [RCLike.re_to_complex] using hpsd.re_dotProduct_nonneg (Pi.single k 1)
      have heq : star (Pi.single k (1 : ℂ)) ⬝ᵥ (T.proj i * r * (T.proj i)ᴴ).mulVec (Pi.single k 1) =
          (T.proj i * r * (T.proj i)ᴴ) k k := by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      simpa [Matrix.diag, heq] using h0
  have hp_sum : ∑ i : Fin T.m, p i = 1 := by
    have hc : (∑ i : Fin T.m, (T.proj i * r).trace) = 1 := by
      rw [← Matrix.trace_sum, ← Matrix.sum_mul, T.sum_one, Matrix.one_mul, hr.2]
    simpa [p, Complex.re_sum] using congrArg Complex.re hc
  refine ⟨hp_nn, hp_sum, ?_⟩
  rw [← hfix]; unfold EligibleTwirl.apply
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hPr_real i, hP_tr_real i, Complex.ofReal_re, Complex.ofReal_div]

/-- `bipartitePower n r = ∑ x, (∏ t, p (x t) / Tr(P_x)) • P_x` when `r = T(r)`. -/
lemma bipartitePower_eligible_decomp {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (T : EligibleTwirl A B) {r : Matrix (A × B) (A × B) ℂ}
    (hr : IsDensityMatrix r) (hfix : T.apply r = r) (n : ℕ) :
    let p : Fin T.m → ℝ := fun i => (T.proj i * r).trace.re
    bipartitePower n r =
      ∑ x : Fin n → Fin T.m,
        (((∏ t : Fin n, p (x t)) / (sectorProj T n x).trace.re : ℝ) : ℂ) • sectorProj T n x := by
  intro p
  have hr_eq := (eligible_state_decomp T hr hfix).2.2
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [bipartitePower, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  conv_lhs =>
    arg 2; ext t
    rw [hr_eq, Matrix.sum_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sectorProj_trace_real, Complex.ofReal_re]
  simp only [sectorProj, bipartiteSeq, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Complex.ofReal_div, Complex.ofReal_prod, Finset.prod_div_distrib, p]

/-- Trace of `typProj T p n * bipartitePower n r` equals the sum of typical probabilities,
hence is `≥ 1 - (T.m / 4) * n^{-1/3}`. -/
lemma trace_typProj_bipartitePower_ge {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (T : EligibleTwirl A B) {r : Matrix (A × B) (A × B) ℂ}
    (hr : IsDensityMatrix r) (hfix : T.apply r = r) {n : ℕ} (hn : 1 ≤ n) :
    let p : Fin T.m → ℝ := fun i => (T.proj i * r).trace.re
    1 - ((T.m : ℝ) / 4) * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤
      (typProj T p n * bipartitePower n r).trace.re := by
  classical
  intro p
  obtain ⟨hp_nn, hp_sum, _⟩ := eligible_state_decomp T hr hfix
  have htr : (typProj T p n * bipartitePower n r).trace.re =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin T.m => countVec x ∈ typCounts p n),
        ∏ t : Fin n, p (x t) := by
    rw [bipartitePower_eligible_decomp T hr hfix n]
    unfold typProj
    rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single x]
    · rw [Matrix.mul_smul, Matrix.trace_smul, sectorProj_idem, smul_eq_mul,
        sectorProj_trace_real, Complex.ofReal_re, ← Complex.ofReal_mul,
        div_mul_cancel₀ _ (Finset.prod_pos fun t _ => T.trace_pos (x t)).ne', Complex.ofReal_re]
    · intro y _ hne
      rw [Matrix.mul_smul, Matrix.trace_smul, sectorProj_orth T n (Ne.symm hne), Matrix.trace_zero, smul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [htr]
  have htot : ∑ x : Fin n → Fin T.m, ∏ t : Fin n, p (x t) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Fin T.m) => p i)]
    have hps : ∑ i : Fin T.m, p i = 1 := hp_sum
    simp [hps]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n → Fin T.m)))
    (p := fun x => countVec x ∈ typCounts p n) (f := fun x => ∏ t : Fin n, p (x t))
  rw [htot] at hsplit
  have htail : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin T.m => countVec x ∉ typCounts p n),
      ∏ t : Fin n, p (x t) ≤ ((T.m : ℝ) / 4) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
    convert chebyshev_typCounts_tail hn p hp_nn hp_sum
  linarith

/-! ### Part 3: Multi-Copy Twirl `T^{⊗n} ⊗ T̄^{⊗n}` and Sector-Padding Exponent Bound -/

private lemma luTwirl_1copy_entry {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T : LUEligibleTwirl A B) (a₁ : A) (b₁ : B) (a₂ : A) (b₂ : B) (r₁ : A) (s₁ : B) (r₂ : A) (s₂ : B) :
    (∑ i : Fin T.m, (T.proj i (r₂, s₂) (r₁, s₁) / (T.proj i).trace) * T.proj i (a₁, b₁) (a₂, b₂)) =
    ∑ c : Fin T.numLU, (T.weight c : ℂ) *
      (T.unitA c a₁ r₁ * T.unitB c b₁ s₁ * star (T.unitA c a₂ r₂ * T.unitB c b₂ s₂)) := by
  let E : Matrix (A × B) (A × B) ℂ := Matrix.of fun p q => if p = (r₁, s₁) ∧ q = (r₂, s₂) then 1 else 0
  have hE := congrFun (congrFun (T.apply_eq_lu_avg E) (a₁, b₁)) (a₂, b₂)
  simp only [EligibleTwirl.apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hE
  have hlhs : ∀ i : Fin T.m, (T.proj i * E).trace = T.proj i (r₂, s₂) (r₁, s₁) := fun i => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, E, Matrix.of_apply]
    rw [Finset.sum_eq_single (r₂, s₂)]
    · rw [Finset.sum_eq_single (r₁, s₁)] <;> simp +contextual [Ne.symm]
    · intro p _ hp; exact Finset.sum_eq_zero fun q _ => by simp [hp]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hrhs : ∀ c : Fin T.numLU,
      (kron (T.unitA c) (T.unitB c) * E * (kron (T.unitA c) (T.unitB c))ᴴ) (a₁, b₁) (a₂, b₂) =
      T.unitA c a₁ r₁ * T.unitB c b₁ s₁ * star (T.unitA c a₂ r₂ * T.unitB c b₂ s₂) := fun c => by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kron, Matrix.kroneckerMap_apply, E, Matrix.of_apply]
    rw [Finset.sum_eq_single (r₂, s₂)]
    · rw [Finset.sum_eq_single (r₁, s₁)]
      · simp
      · intro q _ hq; simp [hq]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro p _ hp; rw [Finset.sum_eq_zero fun q _ => by simp [hp], zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hlhs, hrhs] at hE
  exact hE

private lemma luTwirl_1copy_conj_entry {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T : LUEligibleTwirl A B) (a₁ : A) (b₁ : B) (a₂ : A) (b₂ : B) (r₁ : A) (s₁ : B) (r₂ : A) (s₂ : B) :
    (∑ i : Fin T.m, (star (T.proj i (r₂, s₂) (r₁, s₁)) / star (T.proj i).trace) *
        star (T.proj i (a₁, b₁) (a₂, b₂))) =
    ∑ c : Fin T.numLU, (T.weight c : ℂ) *
      (star (T.unitA c a₁ r₁) * star (T.unitB c b₁ s₁) *
       star (star (T.unitA c a₂ r₂) * star (T.unitB c b₂ s₂))) := by
  have h := congrArg star (luTwirl_1copy_entry T a₁ b₁ a₂ b₂ r₁ s₁ r₂ s₂)
  simp only [star_sum, star_mul', star_div₀, Complex.star_def, Complex.conj_ofReal, star_star] at h
  simpa [Complex.star_def] using h

set_option maxHeartbeats 800000 in
/-- The `n`-copy product twirl `T^{⊗n}(X) = ∑_x (Tr(P_x X) / Tr(P_x)) P_x` preserves `SEP`
for any `LUEligibleTwirl`. -/
lemma luTwirl_power_conjPair_mem_SEP {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (T : LUEligibleTwirl A B) (n : ℕ)
    {σ : Matrix (((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)))
                (((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B))) ℂ}
    (hσ : σ ∈ SEP ((Fin n → A) × (Fin n → A)) ((Fin n → B) × (Fin n → B))) :
    (∑ x : Fin n → Fin T.m, ∑ y : Fin n → Fin T.m,
      (((tensorBipartite (sectorProj T.toEligibleTwirl n x) (conjMat (sectorProj T.toEligibleTwirl n y)) * σ).trace /
        (tensorBipartite (sectorProj T.toEligibleTwirl n x) (conjMat (sectorProj T.toEligibleTwirl n y))).trace) : ℂ) •
      tensorBipartite (sectorProj T.toEligibleTwirl n x) (conjMat (sectorProj T.toEligibleTwirl n y))) ∈
      SEP ((Fin n → A) × (Fin n → A)) ((Fin n → B) × (Fin n → B)) := by
  -- Express as the finite convex combination over `(k, l) : (Fin n → Fin T.numLU) × (Fin n → Fin T.numLU)`
  -- of local-unitary conjugations `(⨂ U_{k_t} ⊗ ⨂ Ū_{l_t}) ⊗ (⨂ V_{k_t} ⊗ ⨂ V̄_{l_t})`!
  let UA_seq : (Fin n → Fin T.numLU) → Matrix (Fin n → A) (Fin n → A) ℂ :=
    fun k => Matrix.of fun a₁ a₂ => ∏ t : Fin n, T.unitA (k t) (a₁ t) (a₂ t)
  let UB_seq : (Fin n → Fin T.numLU) → Matrix (Fin n → B) (Fin n → B) ℂ :=
    fun k => Matrix.of fun b₁ b₂ => ∏ t : Fin n, T.unitB (k t) (b₁ t) (b₂ t)
  have hUA_unit : ∀ k, (UA_seq k)ᴴ * UA_seq k = 1 := fun k => by
    ext a₁ a₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, UA_seq, Matrix.of_apply,
      Matrix.one_apply, star_prod]
    calc ∑ a : Fin n → A, (∏ t, star (T.unitA (k t) (a t) (a₁ t))) * (∏ t, T.unitA (k t) (a t) (a₂ t))
        = ∑ a : Fin n → A, ∏ t, star (T.unitA (k t) (a t) (a₁ t)) * T.unitA (k t) (a t) (a₂ t) :=
            Finset.sum_congr rfl fun a _ => Finset.prod_mul_distrib.symm
      _ = ∏ t : Fin n, ∑ c : A, star (T.unitA (k t) c (a₁ t)) * T.unitA (k t) c (a₂ t) :=
            (Fintype.prod_sum (fun (t : Fin n) (c : A) =>
              star (T.unitA (k t) c (a₁ t)) * T.unitA (k t) c (a₂ t))).symm
      _ = ∏ t : Fin n, if a₁ t = a₂ t then 1 else 0 :=
            Finset.prod_congr rfl fun t _ => by
              have h := congrFun (congrFun (T.unitA_unitary (k t)) (a₁ t)) (a₂ t)
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      _ = if a₁ = a₂ then 1 else 0 := by
            by_cases h : a₁ = a₂
            · subst h; simp
            · rw [if_neg h]
              have ⟨t₀, ht₀⟩ : ∃ t, a₁ t ≠ a₂ t := by by_contra hall; push_neg at hall; exact h (funext hall)
              exact Finset.prod_eq_zero (Finset.mem_univ t₀) (if_neg ht₀)
  have hUB_unit : ∀ k, (UB_seq k)ᴴ * UB_seq k = 1 := fun k => by
    ext b₁ b₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, UB_seq, Matrix.of_apply,
      Matrix.one_apply, star_prod]
    calc ∑ b : Fin n → B, (∏ t, star (T.unitB (k t) (b t) (b₁ t))) * (∏ t, T.unitB (k t) (b t) (b₂ t))
        = ∑ b : Fin n → B, ∏ t, star (T.unitB (k t) (b t) (b₁ t)) * T.unitB (k t) (b t) (b₂ t) :=
            Finset.sum_congr rfl fun b _ => Finset.prod_mul_distrib.symm
      _ = ∏ t : Fin n, ∑ c : B, star (T.unitB (k t) c (b₁ t)) * T.unitB (k t) c (b₂ t) :=
            (Fintype.prod_sum (fun (t : Fin n) (c : B) =>
              star (T.unitB (k t) c (b₁ t)) * T.unitB (k t) c (b₂ t))).symm
      _ = ∏ t : Fin n, if b₁ t = b₂ t then 1 else 0 :=
            Finset.prod_congr rfl fun t _ => by
              have h := congrFun (congrFun (T.unitB_unitary (k t)) (b₁ t)) (b₂ t)
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      _ = if b₁ = b₂ then 1 else 0 := by
            by_cases h : b₁ = b₂
            · subst h; simp
            · rw [if_neg h]
              have ⟨t₀, ht₀⟩ : ∃ t, b₁ t ≠ b₂ t := by by_contra hall; push_neg at hall; exact h (funext hall)
              exact Finset.prod_eq_zero (Finset.mem_univ t₀) (if_neg ht₀)
  -- Entrywise equality of the two linear superoperators on any matrix `X`:
  -- test on the standard matrix units `E_{pq}` (where both sides factor as a `∏ t` of single-copy `T.apply_eq_lu_avg`!)
  have heq :
      (∑ x : Fin n → Fin T.m, ∑ y : Fin n → Fin T.m,
        (((tensorBipartite (sectorProj T.toEligibleTwirl n x) (conjMat (sectorProj T.toEligibleTwirl n y)) * σ).trace /
          (tensorBipartite (sectorProj T.toEligibleTwirl n x) (conjMat (sectorProj T.toEligibleTwirl n y))).trace) : ℂ) •
        tensorBipartite (sectorProj T.toEligibleTwirl n x) (conjMat (sectorProj T.toEligibleTwirl n y))) =
      ∑ k : Fin n → Fin T.numLU, ∑ l : Fin n → Fin T.numLU,
        (((∏ t : Fin n, T.weight (k t)) * (∏ t : Fin n, T.weight (l t)) : ℝ) : ℂ) •
        (kron (kron (UA_seq k) (conjMat (UA_seq l))) (kron (UB_seq k) (conjMat (UB_seq l))) * σ *
         (kron (kron (UA_seq k) (conjMat (UA_seq l))) (kron (UB_seq k) (conjMat (UB_seq l))))ᴴ) := by
    ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨a₂, a₂'⟩, ⟨b₂, b₂'⟩⟩
    -- Both sides are linear in `σ (p, q)` with matching `∏ t` kernel coefficients!
    have htr_num : ∀ (x y : Fin n → Fin T.m),
        (tensorBipartite (sectorProj T.toEligibleTwirl n x) (conjMat (sectorProj T.toEligibleTwirl n y)) * σ).trace =
        ∑ q : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
          ∑ p : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
            ((∏ t, T.proj (x t) (q.1.1 t, q.2.1 t) (p.1.1 t, p.2.1 t)) *
             (∏ t, star (T.proj (y t) (q.1.2 t, q.2.2 t) (p.1.2 t, p.2.2 t)))) * σ p q := fun x y => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorBipartite, conjMat,
        Matrix.map_apply, sectorProj, bipartiteSeq, Matrix.of_apply, star_prod]
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, htr_num]
    simp only [tensorBipartite_trace, conjMat_trace, bipartiteSeq_trace, sectorProj, star_prod]
    simp only [tensorBipartite, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      kron, Matrix.kroneckerMap_apply, UA_seq, UB_seq, conjMat, Matrix.map_apply, bipartiteSeq,
      Complex.ofReal_mul, Complex.ofReal_prod, star_prod]
    -- Pull the outer sum over `p = ((r₁, r₁'), (s₁, s₁'))` and `q = ((r₂, r₂'), (s₂, s₂'))` outside!
    have hLHS_rew :
        (∑ x : Fin n → Fin T.m, ∑ y : Fin n → Fin T.m,
          ((∑ q : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
             ∑ p : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
               ((∏ t, T.proj (x t) (q.1.1 t, q.2.1 t) (p.1.1 t, p.2.1 t)) *
                (∏ t, star (T.proj (y t) (q.1.2 t, q.2.2 t) (p.1.2 t, p.2.2 t)))) * σ p q) /
           ((∏ t, (T.proj (x t)).trace) * (∏ t, star (T.proj (y t)).trace))) *
          ((∏ t, T.proj (x t) (a₁ t, b₁ t) (a₂ t, b₂ t)) *
           (∏ t, star (T.proj (y t) (a₁' t, b₁' t) (a₂' t, b₂' t))))) =
        ∑ q : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
          ∑ p : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
            σ p q *
            ((∏ t : Fin n, ∑ i : Fin T.m,
                (T.proj i (q.1.1 t, q.2.1 t) (p.1.1 t, p.2.1 t) / (T.proj i).trace) *
                  T.proj i (a₁ t, b₁ t) (a₂ t, b₂ t)) *
             (∏ t : Fin n, ∑ j : Fin T.m,
                (star (T.proj j (q.1.2 t, q.2.2 t) (p.1.2 t, p.2.2 t)) / star (T.proj j).trace) *
                  star (T.proj j (a₁' t, b₁' t) (a₂' t, b₂' t)))) := by
      simp_rw [Finset.sum_div, Finset.sum_mul]
      calc (∑ x : Fin n → Fin T.m, ∑ y : Fin n → Fin T.m,
              ∑ q : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
              ∑ p : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
                (((∏ t, T.proj (x t) (q.1.1 t, q.2.1 t) (p.1.1 t, p.2.1 t)) *
                  (∏ t, star (T.proj (y t) (q.1.2 t, q.2.2 t) (p.1.2 t, p.2.2 t)))) * σ p q) /
                 ((∏ t, (T.proj (x t)).trace) * (∏ t, star (T.proj (y t)).trace)) *
                ((∏ t, T.proj (x t) (a₁ t, b₁ t) (a₂ t, b₂ t)) *
                 (∏ t, star (T.proj (y t) (a₁' t, b₁' t) (a₂' t, b₂' t)))))
          = ∑ x : Fin n → Fin T.m,
              ∑ q : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
              ∑ y : Fin n → Fin T.m,
              ∑ p : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
                (((∏ t, T.proj (x t) (q.1.1 t, q.2.1 t) (p.1.1 t, p.2.1 t)) *
                  (∏ t, star (T.proj (y t) (q.1.2 t, q.2.2 t) (p.1.2 t, p.2.2 t)))) * σ p q) /
                 ((∏ t, (T.proj (x t)).trace) * (∏ t, star (T.proj (y t)).trace)) *
                ((∏ t, T.proj (x t) (a₁ t, b₁ t) (a₂ t, b₂ t)) *
                 (∏ t, star (T.proj (y t) (a₁' t, b₁' t) (a₂' t, b₂' t)))) :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ q : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
              ∑ x : Fin n → Fin T.m, ∑ y : Fin n → Fin T.m,
              ∑ p : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
                (((∏ t, T.proj (x t) (q.1.1 t, q.2.1 t) (p.1.1 t, p.2.1 t)) *
                  (∏ t, star (T.proj (y t) (q.1.2 t, q.2.2 t) (p.1.2 t, p.2.2 t)))) * σ p q) /
                 ((∏ t, (T.proj (x t)).trace) * (∏ t, star (T.proj (y t)).trace)) *
                ((∏ t, T.proj (x t) (a₁ t, b₁ t) (a₂ t, b₂ t)) *
                 (∏ t, star (T.proj (y t) (a₁' t, b₁' t) (a₂' t, b₂' t)))) := Finset.sum_comm
        _ = ∑ q : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
              ∑ x : Fin n → Fin T.m,
              ∑ p : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
              ∑ y : Fin n → Fin T.m,
                (((∏ t, T.proj (x t) (q.1.1 t, q.2.1 t) (p.1.1 t, p.2.1 t)) *
                  (∏ t, star (T.proj (y t) (q.1.2 t, q.2.2 t) (p.1.2 t, p.2.2 t)))) * σ p q) /
                 ((∏ t, (T.proj (x t)).trace) * (∏ t, star (T.proj (y t)).trace)) *
                ((∏ t, T.proj (x t) (a₁ t, b₁ t) (a₂ t, b₂ t)) *
                 (∏ t, star (T.proj (y t) (a₁' t, b₁' t) (a₂' t, b₂' t)))) :=
              Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ q : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
              ∑ p : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
              ∑ x : Fin n → Fin T.m, ∑ y : Fin n → Fin T.m,
                (((∏ t, T.proj (x t) (q.1.1 t, q.2.1 t) (p.1.1 t, p.2.1 t)) *
                  (∏ t, star (T.proj (y t) (q.1.2 t, q.2.2 t) (p.1.2 t, p.2.2 t)))) * σ p q) /
                 ((∏ t, (T.proj (x t)).trace) * (∏ t, star (T.proj (y t)).trace)) *
                ((∏ t, T.proj (x t) (a₁ t, b₁ t) (a₂ t, b₂ t)) *
                 (∏ t, star (T.proj (y t) (a₁' t, b₁' t) (a₂' t, b₂' t)))) :=
              Finset.sum_congr rfl fun q _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
              rw [Fintype.prod_sum (fun (t : Fin n) (i : Fin T.m) =>
                    (T.proj i (q.1.1 t, q.2.1 t) (p.1.1 t, p.2.1 t) / (T.proj i).trace) *
                      T.proj i (a₁ t, b₁ t) (a₂ t, b₂ t)),
                  Fintype.prod_sum (fun (t : Fin n) (j : Fin T.m) =>
                    (star (T.proj j (q.1.2 t, q.2.2 t) (p.1.2 t, p.2.2 t)) / star (T.proj j).trace) *
                      star (T.proj j (a₁' t, b₁' t) (a₂' t, b₂' t))),
                  Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib]
              ring
    have hRHS_rew :
        (∑ k : Fin n → Fin T.numLU, ∑ l : Fin n → Fin T.numLU,
          (∏ t, (T.weight (k t) : ℂ)) * (∏ t, (T.weight (l t) : ℂ)) *
          ∑ q : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
            (∑ p : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
              ((∏ t, T.unitA (k t) (a₁ t) (p.1.1 t)) * (∏ t, star (T.unitA (l t) (a₁' t) (p.1.2 t))) *
               ((∏ t, T.unitB (k t) (b₁ t) (p.2.1 t)) * (∏ t, star (T.unitB (l t) (b₁' t) (p.2.2 t))))) *
              σ p q) *
            star ((∏ t, T.unitA (k t) (a₂ t) (q.1.1 t)) * (∏ t, star (T.unitA (l t) (a₂' t) (q.1.2 t))) *
              ((∏ t, T.unitB (k t) (b₂ t) (q.2.1 t)) * (∏ t, star (T.unitB (l t) (b₂' t) (q.2.2 t)))))) =
        ∑ q : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
          ∑ p : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
            σ p q *
            ((∏ t : Fin n, ∑ c : Fin T.numLU, (T.weight c : ℂ) *
                (T.unitA c (a₁ t) (p.1.1 t) * T.unitB c (b₁ t) (p.2.1 t) *
                 star (T.unitA c (a₂ t) (q.1.1 t) * T.unitB c (b₂ t) (q.2.1 t)))) *
             (∏ t : Fin n, ∑ d : Fin T.numLU, (T.weight d : ℂ) *
                (star (T.unitA d (a₁' t) (p.1.2 t)) * star (T.unitB d (b₁' t) (p.2.2 t)) *
                 star (star (T.unitA d (a₂' t) (q.1.2 t)) * star (T.unitB d (b₂' t) (q.2.2 t)))))) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc (∑ k : Fin n → Fin T.numLU, ∑ l : Fin n → Fin T.numLU,
              ∑ q : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
              ∑ p : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
                (∏ t, (T.weight (k t) : ℂ)) * (∏ t, (T.weight (l t) : ℂ)) *
                (((∏ t, T.unitA (k t) (a₁ t) (p.1.1 t)) * (∏ t, star (T.unitA (l t) (a₁' t) (p.1.2 t))) *
                  ((∏ t, T.unitB (k t) (b₁ t) (p.2.1 t)) * (∏ t, star (T.unitB (l t) (b₁' t) (p.2.2 t))))) *
                 σ p q *
                 star ((∏ t, T.unitA (k t) (a₂ t) (q.1.1 t)) * (∏ t, star (T.unitA (l t) (a₂' t) (q.1.2 t))) *
                   ((∏ t, T.unitB (k t) (b₂ t) (q.2.1 t)) * (∏ t, star (T.unitB (l t) (b₂' t) (q.2.2 t)))))))
          = ∑ k : Fin n → Fin T.numLU,
              ∑ q : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
              ∑ l : Fin n → Fin T.numLU,
              ∑ p : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
                (∏ t, (T.weight (k t) : ℂ)) * (∏ t, (T.weight (l t) : ℂ)) *
                (((∏ t, T.unitA (k t) (a₁ t) (p.1.1 t)) * (∏ t, star (T.unitA (l t) (a₁' t) (p.1.2 t))) *
                  ((∏ t, T.unitB (k t) (b₁ t) (p.2.1 t)) * (∏ t, star (T.unitB (l t) (b₁' t) (p.2.2 t))))) *
                 σ p q *
                 star ((∏ t, T.unitA (k t) (a₂ t) (q.1.1 t)) * (∏ t, star (T.unitA (l t) (a₂' t) (q.1.2 t))) *
                   ((∏ t, T.unitB (k t) (b₂ t) (q.2.1 t)) * (∏ t, star (T.unitB (l t) (b₂' t) (q.2.2 t)))))) :=
              Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ q : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
              ∑ k : Fin n → Fin T.numLU, ∑ l : Fin n → Fin T.numLU,
              ∑ p : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
                (∏ t, (T.weight (k t) : ℂ)) * (∏ t, (T.weight (l t) : ℂ)) *
                (((∏ t, T.unitA (k t) (a₁ t) (p.1.1 t)) * (∏ t, star (T.unitA (l t) (a₁' t) (p.1.2 t))) *
                  ((∏ t, T.unitB (k t) (b₁ t) (p.2.1 t)) * (∏ t, star (T.unitB (l t) (b₁' t) (p.2.2 t))))) *
                 σ p q *
                 star ((∏ t, T.unitA (k t) (a₂ t) (q.1.1 t)) * (∏ t, star (T.unitA (l t) (a₂' t) (q.1.2 t))) *
                   ((∏ t, T.unitB (k t) (b₂ t) (q.2.1 t)) * (∏ t, star (T.unitB (l t) (b₂' t) (q.2.2 t)))))) := Finset.sum_comm
        _ = ∑ q : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
              ∑ k : Fin n → Fin T.numLU,
              ∑ p : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
              ∑ l : Fin n → Fin T.numLU,
                (∏ t, (T.weight (k t) : ℂ)) * (∏ t, (T.weight (l t) : ℂ)) *
                (((∏ t, T.unitA (k t) (a₁ t) (p.1.1 t)) * (∏ t, star (T.unitA (l t) (a₁' t) (p.1.2 t))) *
                  ((∏ t, T.unitB (k t) (b₁ t) (p.2.1 t)) * (∏ t, star (T.unitB (l t) (b₁' t) (p.2.2 t))))) *
                 σ p q *
                 star ((∏ t, T.unitA (k t) (a₂ t) (q.1.1 t)) * (∏ t, star (T.unitA (l t) (a₂' t) (q.1.2 t))) *
                   ((∏ t, T.unitB (k t) (b₂ t) (q.2.1 t)) * (∏ t, star (T.unitB (l t) (b₂' t) (q.2.2 t)))))) :=
              Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ q : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
              ∑ p : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)),
              ∑ k : Fin n → Fin T.numLU, ∑ l : Fin n → Fin T.numLU,
                (∏ t, (T.weight (k t) : ℂ)) * (∏ t, (T.weight (l t) : ℂ)) *
                (((∏ t, T.unitA (k t) (a₁ t) (p.1.1 t)) * (∏ t, star (T.unitA (l t) (a₁' t) (p.1.2 t))) *
                  ((∏ t, T.unitB (k t) (b₁ t) (p.2.1 t)) * (∏ t, star (T.unitB (l t) (b₁' t) (p.2.2 t))))) *
                 σ p q *
                 star ((∏ t, T.unitA (k t) (a₂ t) (q.1.1 t)) * (∏ t, star (T.unitA (l t) (a₂' t) (q.1.2 t))) *
                   ((∏ t, T.unitB (k t) (b₂ t) (q.2.1 t)) * (∏ t, star (T.unitB (l t) (b₂' t) (q.2.2 t)))))) :=
              Finset.sum_congr rfl fun q _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
              rw [Fintype.prod_sum (fun (t : Fin n) (c : Fin T.numLU) => (T.weight c : ℂ) *
                    (T.unitA c (a₁ t) (p.1.1 t) * T.unitB c (b₁ t) (p.2.1 t) *
                     star (T.unitA c (a₂ t) (q.1.1 t) * T.unitB c (b₂ t) (q.2.1 t)))),
                  Fintype.prod_sum (fun (t : Fin n) (d : Fin T.numLU) => (T.weight d : ℂ) *
                    (star (T.unitA d (a₁' t) (p.1.2 t)) * star (T.unitB d (b₁' t) (p.2.2 t)) *
                     star (star (T.unitA d (a₂' t) (q.1.2 t)) * star (T.unitB d (b₂' t) (q.2.2 t))))),
                  Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              simp only [star_mul', star_prod, Finset.prod_mul_distrib]
              ring
    rw [hLHS_rew, hRHS_rew]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    congr 1; congr 1
    · refine Finset.prod_congr rfl fun t _ => luTwirl_1copy_entry T _ _ _ _ _ _ _ _
    · refine Finset.prod_congr rfl fun t _ => luTwirl_1copy_conj_entry T _ _ _ _ _ _ _ _
  rw [heq]
  have hterm_SEP : ∀ k l : Fin n → Fin T.numLU,
      kron (kron (UA_seq k) (conjMat (UA_seq l))) (kron (UB_seq k) (conjMat (UB_seq l))) * σ *
       (kron (kron (UA_seq k) (conjMat (UA_seq l))) (kron (UB_seq k) (conjMat (UB_seq l))))ᴴ ∈
        SEP ((Fin n → A) × (Fin n → A)) ((Fin n → B) × (Fin n → B)) := fun k l =>
    localUnitary_conj_mem_SEP' (kron_unitary (hUA_unit k) (conjMat_unitary (hUA_unit l)))
      (kron_unitary (hUB_unit k) (conjMat_unitary (hUB_unit l))) hσ
  refine ⟨sum_mem_coneSEP Finset.univ _ fun k _ => sum_mem_coneSEP Finset.univ _ fun l _ =>
    smul_mem_coneSEP (hterm_SEP k l).1
      (mul_nonneg (Finset.prod_nonneg fun t _ => T.weight_nonneg (k t))
        (Finset.prod_nonneg fun t _ => T.weight_nonneg (l t))), ?_⟩
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, (hterm_SEP _ _).2, mul_one,
    ← Complex.ofReal_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  have hw : ∑ k : Fin n → Fin T.numLU, ∏ t : Fin n, T.weight (k t) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (c : Fin T.numLU) => T.weight c)]
    simp [T.weight_sum]
  rw [hw, one_mul, Complex.ofReal_one]

private lemma exists_perm_of_countVec_eq {m N : ℕ} (u v : Fin N → Fin m)
    (hcv : countVec u = countVec v) : ∃ π : Equiv.Perm (Fin N), u ∘ π = v := by
  have hbij : ∀ i : Fin m, Nonempty ({ t : Fin N // v t = i } ≃ { t : Fin N // u t = i }) := fun i => by
    apply Fintype.card_eq.mp
    have h1 := congrFun hcv i
    simp only [countVec, Fintype.card_subtype] at h1 ⊢
    exact h1.symm
  let e_i : ∀ i : Fin m, { t : Fin N // v t = i } ≃ { t : Fin N // u t = i } :=
    fun i => Classical.choice (hbij i)
  let π : Equiv.Perm (Fin N) :=
    (Equiv.sigmaFiberEquiv v).symm.trans ((Equiv.sigmaCongrRight e_i).trans (Equiv.sigmaFiberEquiv u))
  exact ⟨π, funext fun t => (e_i (v t) ⟨t, rfl⟩).2⟩

private lemma symm_avg_const_of_countVec_eq {m N : ℕ}
    (f : (Fin N → Fin m) × (Fin N → Fin m) → ℝ)
    {u x' v y' : Fin N → Fin m}
    (hu : countVec u = countVec x') (hv : countVec v = countVec y') :
    (∑ π₁ : Equiv.Perm (Fin N), ∑ π₂ : Equiv.Perm (Fin N), f (u ∘ π₁, v ∘ π₂)) =
    (∑ π₁ : Equiv.Perm (Fin N), ∑ π₂ : Equiv.Perm (Fin N), f (x' ∘ π₁, y' ∘ π₂)) := by
  obtain ⟨π₁, hπ₁⟩ := exists_perm_of_countVec_eq x' u hu.symm
  obtain ⟨π₂, hπ₂⟩ := exists_perm_of_countVec_eq y' v hv.symm
  rw [← hπ₁, ← hπ₂]
  refine Finset.sum_equiv (Equiv.mulLeft π₁) (by simp) fun σ₁ _ => ?_
  refine Finset.sum_equiv (Equiv.mulLeft π₂) (by simp) fun σ₂ _ => ?_
  refine congrArg f (Prod.ext ?_ ?_) <;>
    exact funext fun t => by simp [Equiv.Perm.mul_apply]

set_option maxHeartbeats 3200000 in
/-- **Core sector-padding exponent bound (Eq. (12) of `main.tex`)**:
for any LU-eligible density matrix `r = T(r)`, letting `T_n = typProj T p n`,
there is an explicit `o(n)` error term `E(n)` (with `E(n) / n → 0`) such that for all
sufficiently large `n`,
`0 < hSEP (tensorBipartite T_n (conjMat T_n))` and
`n * E_R^∞(r ⊗ r̄) - E(n) ≤ -log2 (hSEP (tensorBipartite T_n (conjMat T_n)))`. -/
lemma sector_exponent_bound {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B]
    (T : LUEligibleTwirl A B) {r : Matrix (A × B) (A × B) ℂ}
    (hr : IsDensityMatrix r) (hfix : T.toEligibleTwirl.apply r = r) :
    let p : Fin T.m → ℝ := fun i => (T.proj i * r).trace.re
    ∃ E : ℕ → ℝ, Tendsto (fun n : ℕ => E n / (n : ℝ)) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        0 < hSEP (tensorBipartite (typProj T.toEligibleTwirl p n)
              (conjMat (typProj T.toEligibleTwirl p n))) ∧
        (n : ℝ) * regRelEntEntang (tensorBipartite r (conjMat r)) - E n ≤
          -log2 (hSEP (tensorBipartite (typProj T.toEligibleTwirl p n)
              (conjMat (typProj T.toEligibleTwirl p n)))) := by
  classical
  intro p
  obtain ⟨hp_nn, hp_sum, hr_decomp⟩ := eligible_state_decomp T.toEligibleTwirl hr hfix
  have hm_pos : 0 < T.m := by
    by_contra hm0; push_neg at hm0
    have h0 : T.m = 0 := Nat.eq_zero_of_le_zero hm0
    have : ∑ i : Fin T.m, p i = 0 := by
      haveI : IsEmpty (Fin T.m) := by rw [h0]; infer_instance
      simp
    linarith
  haveI : Nonempty (Fin T.m) := ⟨⟨0, hm_pos⟩⟩
  let D : ℕ := Fintype.card A * Fintype.card B
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  let q : Fin T.m → ℝ := fun i => (T.proj i).trace.re / (D : ℝ)
  have hq_pos : ∀ i : Fin T.m, 0 < q i := fun i => div_pos (T.trace_pos i) hD_pos
  have hq_sum : ∑ i : Fin T.m, q i = 1 := by
    have htr1 : ∑ i : Fin T.m, (T.proj i).trace.re = (D : ℝ) := by
      have hc : (∑ i : Fin T.m, (T.proj i).trace) = ((D : ℝ) : ℂ) := by
        rw [← Matrix.trace_sum, T.sum_one, Matrix.trace_one, Fintype.card_prod]
        simp [D]
      simpa [Complex.re_sum] using congrArg Complex.re hc
    dsimp [q]; rw [← Finset.sum_div, htr1, div_self hD_pos.ne']
  let qMin : ℝ := Finset.univ.inf' Finset.univ_nonempty q
  have hqMin_pos : 0 < qMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hq_pos i
  have hqMin_le : ∀ i, qMin ≤ q i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  have hqMin_le1 : qMin ≤ 1 := by
    have ⟨i₀⟩ := ‹Nonempty (Fin T.m)›
    have hle1 : q i₀ ≤ 1 := by
      rw [← hq_sum]; exact Finset.single_le_sum (fun j _ => (hq_pos j).le) (Finset.mem_univ i₀)
    exact le_trans (hqMin_le i₀) hle1
  -- Positive support of `p` is nonempty (since `∑ p_i = 1`), giving `pMin > 0`
  let suppP : Finset (Fin T.m) := Finset.univ.filter (fun i => 0 < p i)
  have hsuppP_ne : suppP.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : ∑ i : Fin T.m, p i = 0 := Finset.sum_eq_zero fun i _ => by
      have : ¬ 0 < p i := fun h => by
        have hm : i ∈ suppP := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
        rw [hempty] at hm; exact Finset.notMem_empty _ hm
      exact le_antisymm (not_lt.mp this) (hp_nn i)
    linarith
  let pMin : ℝ := suppP.inf' hsuppP_ne p
  have hpMin_pos : 0 < pMin := (Finset.lt_inf'_iff hsuppP_ne).mpr fun i hi => (Finset.mem_filter.mp hi).2
  -- Define `s_n = ⌈n^{3/4}⌉₊`, `N_n = n + s_n`, and the explicit `o(n)` error function `E n`:
  let sn : ℕ → ℕ := fun n => Nat.ceil ((n : ℝ) ^ ((3 : ℝ) / 4))
  let Nn : ℕ → ℕ := fun n => n + sn n
  let Cq : ℝ := log2 (1 / qMin)
  have hCq_nn : 0 ≤ Cq := by
    unfold Cq log2
    exact div_nonneg (Real.log_nonneg ((one_le_div hqMin_pos).mpr hqMin_le1)) (Real.log_pos one_lt_two).le
  let E : ℕ → ℝ := fun n =>
    2 * (T.m : ℝ) * log2 ((n : ℝ) + 1) + 2 + 2 * (sn n : ℝ) * Cq +
    ((T.m : ℝ) / 2) * ((Nn n : ℝ) ^ (-(1 / 3 : ℝ))) * (1 + 2 * (Nn n : ℝ) * Cq)
  refine ⟨E, ?_, ?_⟩
  · -- Show `E n / n → 0` as `n → ∞`!
    have hterm1 : Tendsto (fun n : ℕ => (2 * (T.m : ℝ) * log2 ((n : ℝ) + 1) + 2) / (n : ℝ)) atTop (𝓝 0) := by
      have hlog_div : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
          have h := (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := (1 : ℝ))).const_add 1
          refine (by simpa using h : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1)).congr'
            (eventually_atTop.mpr ⟨1, fun n hn => by
              have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp [hn0]⟩)
        simpa using (h2.mul hratio).congr' (eventually_atTop.mpr ⟨1, fun n hn => by
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn1]⟩)
      have h2 := ((hlog_div.div_const (Real.log 2)).const_mul (2 * (T.m : ℝ))).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := (2 : ℝ)))
      have h2' : Tendsto (fun n : ℕ => 2 * (T.m : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ) / Real.log 2) + 2 / (n : ℝ))
          atTop (𝓝 0) := by simpa using h2
      exact h2'.congr' (eventually_atTop.mpr ⟨1, fun n _ => by unfold log2; ring⟩)
    have hsn_div : Tendsto (fun n : ℕ => (sn n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h12 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ)) + 1 / (n : ℝ)) atTop (𝓝 0) := by
        simpa using h1.add h2
      refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩) h12
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hceil : (sn n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hdiv := div_le_div_of_nonneg_right hceil hn_pos.le
      rw [add_div] at hdiv
      have hpow : (n : ℝ) ^ ((3 : ℝ) / 4) / (n : ℝ) = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn_pos]; congr 1; norm_num
      rwa [hpow] at hdiv
    have hterm2 : Tendsto (fun n : ℕ => (2 * (sn n : ℝ) * Cq) / (n : ℝ)) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => 2 * Cq * ((sn n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
        simpa using hsn_div.const_mul (2 * Cq)
      exact h.congr' (Eventually.of_forall fun n => by ring)
    have hterm3 : Tendsto (fun n : ℕ =>
        (((T.m : ℝ) / 2) * ((Nn n : ℝ) ^ (-(1 / 3 : ℝ))) * (1 + 2 * (Nn n : ℝ) * Cq)) / (n : ℝ)) atTop (𝓝 0) := by
      have hN_ge : ∀ n : ℕ, (n : ℝ) ≤ (Nn n : ℝ) := fun n => by dsimp [Nn]; exact_mod_cast Nat.le_add_right n (sn n)
      have hN_div : Tendsto (fun n : ℕ => (Nn n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        have h : Tendsto (fun n : ℕ => 1 + (sn n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
          simpa using hsn_div.const_add 1
        exact h.congr' (eventually_atTop.mpr ⟨1, fun n hn => by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          dsimp [Nn]; push_cast; field_simp [hn0]⟩)
      have hN_atTop : Tendsto (fun n : ℕ => (Nn n : ℝ)) atTop atTop :=
        tendsto_atTop_mono hN_ge tendsto_natCast_atTop_atTop
      have hpow_zero : Tendsto (fun n : ℕ => (Nn n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp hN_atTop
      have h1 : Tendsto (fun n : ℕ => (1 + 2 * (Nn n : ℝ) * Cq) / (n : ℝ)) atTop (𝓝 (2 * Cq)) := by
        have ha : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hb : Tendsto (fun n : ℕ => 2 * Cq * ((Nn n : ℝ) / (n : ℝ))) atTop (𝓝 (2 * Cq)) := by
          simpa using hN_div.const_mul (2 * Cq)
        have hab : Tendsto (fun n : ℕ => 1 / (n : ℝ) + 2 * Cq * ((Nn n : ℝ) / (n : ℝ))) atTop (𝓝 (2 * Cq)) := by
          simpa using ha.add hb
        exact hab.congr' (Eventually.of_forall fun n => by ring)
      have hprod : Tendsto (fun n : ℕ => ((T.m : ℝ) / 2) * (Nn n : ℝ) ^ (-(1 / 3 : ℝ)) * ((1 + 2 * (Nn n : ℝ) * Cq) / (n : ℝ)))
          atTop (𝓝 0) := by simpa using (hpow_zero.const_mul ((T.m : ℝ) / 2)).mul h1
      exact hprod.congr' (Eventually.of_forall fun n => by ring)
    have hsum : Tendsto (fun n : ℕ =>
        (2 * (T.m : ℝ) * log2 ((n : ℝ) + 1) + 2) / (n : ℝ) + (2 * (sn n : ℝ) * Cq) / (n : ℝ) +
        (((T.m : ℝ) / 2) * ((Nn n : ℝ) ^ (-(1 / 3 : ℝ))) * (1 + 2 * (Nn n : ℝ) * Cq)) / (n : ℝ)) atTop (𝓝 0) := by
      simpa using (hterm1.add hterm2).add hterm3
    exact hsum.congr' (Eventually.of_forall fun n => by dsimp [E]; ring)
  · -- For all sufficiently large `n`:
    have hcond1 : ∀ᶠ n : ℕ in atTop, ((T.m : ℝ) / 4) * (n : ℝ) ^ (-(1 / 3 : ℝ)) < 1 / 2 := by
      have h := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
        tendsto_natCast_atTop_atTop).const_mul ((T.m : ℝ) / 4)
      rw [mul_zero] at h
      exact h.eventually (Iio_mem_nhds (by norm_num))
    have hcond2 : ∀ᶠ n : ℕ in atTop,
        ((Nn n : ℝ) ^ ((2 : ℝ) / 3) + (n : ℝ) ^ ((2 : ℝ) / 3)) < (sn n : ℝ) * pMin := by
      have hN_le : ∀ᶠ n : ℕ in atTop, (Nn n : ℝ) ≤ 2 * (n : ℝ) := by
        have h : ∀ᶠ n : ℕ in atTop, (sn n : ℝ) ≤ (n : ℝ) := by
          have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ)) + 1 / (n : ℝ)) atTop (𝓝 0) := by
            simpa using ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
              tendsto_natCast_atTop_atTop).add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := (1 : ℝ)))
          filter_upwards [eventually_ge_atTop 1, h1.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn hlt
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
          have hceil : (sn n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
          have hmul := (mul_lt_mul_of_pos_right hlt hn_pos)
          rw [add_mul, one_div_mul_cancel hn_pos.ne', one_mul] at hmul
          have hpow : (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 4) := by
            conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; congr 1; norm_num
          rw [hpow] at hmul
          linarith
        filter_upwards [h] with n hsn
        dsimp [Nn]; push_cast; linarith
      have hgap : ∀ᶠ n : ℕ in atTop, ((2 : ℝ) ^ ((2 : ℝ) / 3) + 1) * (n : ℝ) ^ (-(1 / 12 : ℝ)) < pMin := by
        have h := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 12 by norm_num)).comp
          tendsto_natCast_atTop_atTop).const_mul ((2 : ℝ) ^ ((2 : ℝ) / 3) + 1)
        rw [mul_zero] at h
        exact h.eventually (Iio_mem_nhds hpMin_pos)
      filter_upwards [eventually_ge_atTop 1, hN_le, hgap] with n hn hN2 hlt
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hN_rpow : (Nn n : ℝ) ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.mul_rpow (by norm_num) hn_pos.le]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) hN2 (by norm_num)
      have hsn_ge : (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (sn n : ℝ) := Nat.le_ceil _
      have hmul := mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hn_pos ((3 : ℝ) / 4))
      have hpow : (n : ℝ) ^ (-(1 / 12 : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 4) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hn_pos]; congr 1; norm_num
      rw [mul_assoc, hpow, add_mul, one_mul] at hmul
      nlinarith [mul_le_mul_of_nonneg_right hsn_ge hpMin_pos.le]
    filter_upwards [eventually_ge_atTop 1, hcond1, hcond2] with n hn hc1 hc2
    let Tn := typProj T.toEligibleTwirl p n
    let Tn2 := tensorBipartite Tn (conjMat Tn)
    have hTn_psd : Tn.PosSemidef := (typProj_posSemidef_and_le_one T.toEligibleTwirl p n).1
    have hTn2_psd : Tn2.PosSemidef := tensorBipartite_posSemidef hTn_psd (conjMat_posSemidef hTn_psd)
    -- Step A: `0 < hSEP Tn2` (since `Tr(Tn r^{⊗n}) > 1/2 > 0`, there is at least one typical string `x₀`)
    have htyp_ne : (Finset.univ.filter (fun x : Fin n → Fin T.m => countVec x ∈ typCounts p n)).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have htr0 : (Tn * bipartitePower n r).trace.re = 0 := by
        dsimp [Tn, typProj]; rw [hempty, Finset.sum_empty, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
      linarith [trace_typProj_bipartitePower_ge T.toEligibleTwirl hr hfix hn]
    have hTn2_hsep_pos : 0 < hSEP Tn2 := by
      obtain ⟨x₀, hx₀⟩ := htyp_ne
      have htr_Tn_pos : 0 < Tn.trace.re := by
        dsimp [Tn, typProj]; rw [Matrix.trace_sum, Complex.re_sum]
        exact lt_of_lt_of_le (sectorProj_trace_pos T.toEligibleTwirl n x₀)
          (Finset.single_le_sum (fun x _ => (sectorProj_trace_pos T.toEligibleTwirl n x).le) hx₀)
      have hmix_SEP : (((1 / ((D : ℝ) ^ (2 * n)) : ℝ) : ℂ) •
          (1 : Matrix (((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)))
                      (((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B))) ℂ)) ∈
          SEP ((Fin n → A) × (Fin n → A)) ((Fin n → B) × (Fin n → B)) := by
        have h := maxMixed_mem_SEP (A := (Fin n → A) × (Fin n → A)) (B := (Fin n → B) × (Fin n → B))
        have hcard : Fintype.card ((Fin n → A) × (Fin n → A)) * Fintype.card ((Fin n → B) × (Fin n → B)) =
            D ^ (2 * n) := by
          simp only [D, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
          rw [two_mul, pow_add]; ring
        rwa [hcard, Nat.cast_pow] at h
      have hle := trace_mul_le_hSEP Tn2 hmix_SEP
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at hle
      have htr2 : Tn2.trace.re = Tn.trace.re ^ 2 := by
        dsimp [Tn2]; rw [tensorBipartite_trace, conjMat_trace]
        have hre : Tn.trace = (Tn.trace.re : ℂ) := by
          apply Complex.ext; · simp
          · simp only [Complex.ofReal_im]; exact hermitian_trace_im hTn_psd.isHermitian
        rw [hre, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
          Complex.ofReal_re, sq]
      rw [htr2] at hle
      have hpos : 0 < (1 / (D : ℝ) ^ (2 * n)) * Tn.trace.re ^ 2 := by positivity
      linarith
    refine ⟨hTn2_hsep_pos, ?_⟩
    -- Step B: For any `δ ∈ (0, hSEP Tn2)`, pick `σ_n ∈ SEP` with `Tr(Tn2 σ_n) ≥ hSEP Tn2 - δ`!
    -- Even better: pick `σ_n ∈ SEP` with `Tr(Tn2 σ_n) ≥ (1 - ε) * hSEP Tn2` for EVERY `ε ∈ (0, 1)`
    -- and let `ε → 0`, OR just prove the bound with `-log2 (Tr(Tn2 σ_n))` for ANY `σ_n ∈ SEP` with `Tr(Tn2 σ_n) > 0`!
    have hfor_any_σ : ∀ σ : Matrix (((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)))
        (((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B))) ℂ,
        σ ∈ SEP ((Fin n → A) × (Fin n → A)) ((Fin n → B) × (Fin n → B)) →
        0 < (Tn2 * σ).trace.re →
        (n : ℝ) * regRelEntEntang (tensorBipartite r (conjMat r)) - E n ≤
          -log2 (Tn2 * σ).trace.re := by
      intro σ hσ htrσ_pos
      -- Twirl `σ` by `T^{⊗n} ⊗ T̄^{⊗n}`:
      let α : (Fin n → Fin T.m) → (Fin n → Fin T.m) → ℝ := fun x y =>
        (tensorBipartite (sectorProj T.toEligibleTwirl n x)
          (conjMat (sectorProj T.toEligibleTwirl n y)) * σ).trace.re
      have hα_nn : ∀ x y, 0 ≤ α x y := fun x y => by
        have hPxy : (tensorBipartite (sectorProj T.toEligibleTwirl n x)
            (conjMat (sectorProj T.toEligibleTwirl n y))).PosSemidef := by
          have hx : (sectorProj T.toEligibleTwirl n x).PosSemidef := by
            rw [← sectorProj_idem T.toEligibleTwirl n x]
            simpa [(sectorProj_herm T.toEligibleTwirl n x).eq] using
              Matrix.posSemidef_conjTranspose_mul_self (sectorProj T.toEligibleTwirl n x)
          have hy : (sectorProj T.toEligibleTwirl n y).PosSemidef := by
            rw [← sectorProj_idem T.toEligibleTwirl n y]
            simpa [(sectorProj_herm T.toEligibleTwirl n y).eq] using
              Matrix.posSemidef_conjTranspose_mul_self (sectorProj T.toEligibleTwirl n y)
          exact tensorBipartite_posSemidef hx (conjMat_posSemidef hy)
        exact trace_mul_re_nonneg_of_posSemidef hPxy (posSemidef_of_mem_coneSEP hσ.1)
      have hα_real : ∀ x y,
          (tensorBipartite (sectorProj T.toEligibleTwirl n x)
            (conjMat (sectorProj T.toEligibleTwirl n y)) * σ).trace = (α x y : ℂ) := fun x y => by
        have hPxyH : (tensorBipartite (sectorProj T.toEligibleTwirl n x)
            (conjMat (sectorProj T.toEligibleTwirl n y))).IsHermitian := by
          rw [Matrix.IsHermitian, tensorBipartite_conjTranspose',
            (sectorProj_herm T.toEligibleTwirl n x).eq,
            (conjMat_isHermitian (sectorProj_herm T.toEligibleTwirl n y)).eq]
        have hconj : star (tensorBipartite (sectorProj T.toEligibleTwirl n x)
            (conjMat (sectorProj T.toEligibleTwirl n y)) * σ).trace =
            (tensorBipartite (sectorProj T.toEligibleTwirl n x)
              (conjMat (sectorProj T.toEligibleTwirl n y)) * σ).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hPxyH.eq,
            (posSemidef_of_mem_coneSEP hσ.1).isHermitian.eq, Matrix.trace_mul_comm]
        apply Complex.ext; · simp [α]
        · simp only [Complex.ofReal_im]
          have h2 := congrArg Complex.im hconj
          simp only [Complex.star_def, Complex.conj_im] at h2; linarith
      let σtilde := ∑ x : Fin n → Fin T.m, ∑ y : Fin n → Fin T.m,
        (((α x y / ((sectorProj T.toEligibleTwirl n x).trace.re *
                    (sectorProj T.toEligibleTwirl n y).trace.re) : ℝ) : ℂ) •
          tensorBipartite (sectorProj T.toEligibleTwirl n x) (conjMat (sectorProj T.toEligibleTwirl n y)))
      have hσtilde_SEP : σtilde ∈ SEP ((Fin n → A) × (Fin n → A)) ((Fin n → B) × (Fin n → B)) := by
        have h := luTwirl_power_conjPair_mem_SEP T n hσ
        convert h using 1
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [hα_real x y, tensorBipartite_trace, conjMat_trace,
          sectorProj_trace_real, sectorProj_trace_real, Complex.ofReal_re, Complex.ofReal_re,
          Complex.star_def, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_mul]
      -- Sum of `α x y` over typical `(x, y)` equals `(Tn2 * σ).trace.re`:
      let typStr : Finset (Fin n → Fin T.m) := Finset.univ.filter (fun x => countVec x ∈ typCounts p n)
      have hsum_typ : ∑ x ∈ typStr, ∑ y ∈ typStr, α x y = (Tn2 * σ).trace.re := by
        dsimp [Tn2, Tn, typProj, α]
        have h1 : tensorBipartite (∑ x ∈ typStr, sectorProj T.toEligibleTwirl n x)
            (conjMat (∑ y ∈ typStr, sectorProj T.toEligibleTwirl n y)) =
            ∑ x ∈ typStr, ∑ y ∈ typStr, tensorBipartite (sectorProj T.toEligibleTwirl n x)
              (conjMat (sectorProj T.toEligibleTwirl n y)) := by
          ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
          simp only [tensorBipartite, conjMat_sum, Matrix.of_apply, Matrix.sum_apply,
            Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
        rw [h1, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      -- Pigeonhole over typical count pairs `(k, l)` (there are at most `(n + 1)^{2m}` such pairs!):
      let cntSet : Finset (Fin T.m → Fin (n + 1)) := Finset.univ
      let countFin : (Fin n → Fin T.m) → (Fin T.m → Fin (n + 1)) := fun x i =>
        ⟨countVec x i, Nat.lt_succ_of_le (calc
          countVec x i ≤ ∑ j : Fin T.m, countVec x j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          _ = n := countVec_sum x)⟩
      have hcard_cnt : (cntSet.card : ℝ) = ((n : ℝ) + 1) ^ T.m := by
        simp [cntSet, Fintype.card_fun, Fintype.card_fin]
      -- Group `∑ x ∈ typStr, ∑ y ∈ typStr, α x y` by `(countFin x, countFin y)`:
      let classMass : (Fin T.m → Fin (n + 1)) × (Fin T.m → Fin (n + 1)) → ℝ := fun kl =>
        ∑ x ∈ typStr.filter (fun x => countFin x = kl.1),
          ∑ y ∈ typStr.filter (fun y => countFin y = kl.2), α x y
      have hsum_class : ∑ kl : (Fin T.m → Fin (n + 1)) × (Fin T.m → Fin (n + 1)), classMass kl =
          (Tn2 * σ).trace.re := by
        rw [← hsum_typ]
        have hfib : ∀ f : (Fin n → Fin T.m) → ℝ,
            ∑ k : Fin T.m → Fin (n + 1), ∑ x ∈ typStr.filter (fun x => countFin x = k), f x =
            ∑ x ∈ typStr, f x := fun f =>
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
        rw [Fintype.sum_prod_type]
        calc ∑ k, ∑ l, ∑ x ∈ typStr.filter (fun x => countFin x = k),
              ∑ y ∈ typStr.filter (fun y => countFin y = l), α x y
            = ∑ k, ∑ x ∈ typStr.filter (fun x => countFin x = k),
                ∑ l, ∑ y ∈ typStr.filter (fun y => countFin y = l), α x y :=
                Finset.sum_congr rfl fun k _ => Finset.sum_comm
          _ = ∑ k, ∑ x ∈ typStr.filter (fun x => countFin x = k), ∑ y ∈ typStr, α x y :=
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => hfib _
          _ = ∑ x ∈ typStr, ∑ y ∈ typStr, α x y := hfib _
      have hex_kl : ∃ kl : (Fin T.m → Fin (n + 1)) × (Fin T.m → Fin (n + 1)),
          (Tn2 * σ).trace.re / (((n : ℝ) + 1) ^ (2 * T.m)) ≤ classMass kl := by
        by_contra hall; push_neg at hall
        have hsum_lt : ∑ kl : (Fin T.m → Fin (n + 1)) × (Fin T.m → Fin (n + 1)), classMass kl <
            ∑ _kl : (Fin T.m → Fin (n + 1)) × (Fin T.m → Fin (n + 1)),
              (Tn2 * σ).trace.re / (((n : ℝ) + 1) ^ (2 * T.m)) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun kl _ => hall kl
        have hrhs : ∑ _kl : (Fin T.m → Fin (n + 1)) × (Fin T.m → Fin (n + 1)),
            (Tn2 * σ).trace.re / (((n : ℝ) + 1) ^ (2 * T.m)) = (Tn2 * σ).trace.re := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
          have hpow : ((n : ℝ) + 1) ^ T.m * ((n : ℝ) + 1) ^ T.m = ((n : ℝ) + 1) ^ (2 * T.m) := by
            rw [← pow_add, two_mul]
          rw [hpow, mul_div_cancel₀ _ (by positivity)]
        linarith
      obtain ⟨⟨k₀, l₀⟩, hkl_ge⟩ := hex_kl
      let b : ℝ := classMass (k₀, l₀)
      have hb_pos : 0 < b := lt_of_lt_of_le (div_pos htrσ_pos (by positivity)) hkl_ge
      -- Both `typStr.filter (countFin = k₀)` and `typStr.filter (countFin = l₀)` are nonempty (since `b > 0`)!
      have hk₀_typ : (fun i => (k₀ i).val) ∈ typCounts p n := by
        have hne : (typStr.filter (fun x => countFin x = k₀)).Nonempty := by
          by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
          have : b = 0 := by dsimp [b, classMass]; rw [he, Finset.sum_empty]
          linarith
        obtain ⟨x, hx⟩ := hne
        have ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        have hcv : (fun i => (k₀ i).val) = countVec x := by
          funext i; rw [← hx2]
        rw [hcv]; exact (Finset.mem_filter.mp hx1).2
      have hl₀_typ : (fun i => (l₀ i).val) ∈ typCounts p n := by
        have hne : (typStr.filter (fun y => countFin y = l₀)).Nonempty := by
          by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
          have : b = 0 := by
            dsimp [b, classMass]
            exact Finset.sum_eq_zero fun x _ => by rw [he, Finset.sum_empty]
          linarith
        obtain ⟨y, hy⟩ := hne
        have ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
        have hcv : (fun i => (l₀ i).val) = countVec y := by
          funext i; rw [← hy2]
        rw [hcv]; exact (Finset.mem_filter.mp hy1).2
      -- Step C: Padding to `N = Nn n = n + sn n` and `S_N × S_N` permutation symmetrization!
      let s := sn n
      let N := Nn n
      have hN_eq : N = n + s := rfl
      -- Build the padded state `padState := σtilde ⊗ (I/D)^{⊗ 2s}` reindexed to `Fin N`,
      -- then average over `π₁, π₂ ∈ Equiv.Perm (Fin N)`!
      -- The normalized sector states on `Fin N`:
      let PxyN : (Fin N → Fin T.m) × (Fin N → Fin T.m) →
          Matrix (((Fin N → A) × (Fin N → A)) × ((Fin N → B) × (Fin N → B)))
                 (((Fin N → A) × (Fin N → A)) × ((Fin N → B) × (Fin N → B))) ℂ :=
        fun xy => tensorBipartite (sectorProj T.toEligibleTwirl N xy.1)
                    (conjMat (sectorProj T.toEligibleTwirl N xy.2))
      have hPxyN_herm : ∀ xy, (PxyN xy).IsHermitian := fun xy => by
        dsimp [PxyN]; rw [Matrix.IsHermitian, tensorBipartite_conjTranspose',
          (sectorProj_herm T.toEligibleTwirl N xy.1).eq,
          (conjMat_isHermitian (sectorProj_herm T.toEligibleTwirl N xy.2)).eq]
      have hPxyN_idem : ∀ xy, PxyN xy * PxyN xy = PxyN xy := fun xy => by
        dsimp [PxyN]; rw [tensorBipartite_mul', sectorProj_idem, ← conjMat_mul, sectorProj_idem]
      have hPxyN_orth : ∀ xy₁ xy₂, xy₁ ≠ xy₂ → PxyN xy₁ * PxyN xy₂ = 0 := fun xy₁ xy₂ hne => by
        dsimp [PxyN]; rw [tensorBipartite_mul', ← conjMat_mul]
        by_cases h1 : xy₁.1 = xy₂.1
        · have h2 : xy₁.2 ≠ xy₂.2 := fun h2 => hne (Prod.ext h1 h2)
          rw [sectorProj_orth T.toEligibleTwirl N h2]
          ext p q; simp [tensorBipartite, conjMat]
        · rw [sectorProj_orth T.toEligibleTwirl N h1]
          ext p q; simp [tensorBipartite]
      have hPxyN_tr : ∀ xy, (PxyN xy).trace.re =
          (sectorProj T.toEligibleTwirl N xy.1).trace.re * (sectorProj T.toEligibleTwirl N xy.2).trace.re := fun xy => by
        dsimp [PxyN]; rw [tensorBipartite_trace, conjMat_trace, sectorProj_trace_real, sectorProj_trace_real,
          Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
          Complex.ofReal_re, Complex.ofReal_re]
      have hPxyN_tr_pos : ∀ xy, 0 < (PxyN xy).trace.re := fun xy => by
        rw [hPxyN_tr]; exact mul_pos (sectorProj_trace_pos T.toEligibleTwirl N xy.1)
          (sectorProj_trace_pos T.toEligibleTwirl N xy.2)
      -- Split `Fin N → X` into `(Fin n → X) × (Fin s → X)` via `finAddFunEquiv`:
      -- Define the padded raw weights `β (x', y') := α (x'_1) (y'_1) * (∏ t : Fin s, q (x'_2 t) * q (y'_2 t))`
      let β : (Fin N → Fin T.m) × (Fin N → Fin T.m) → ℝ := fun xy =>
        α (fun t => xy.1 (Fin.castAdd s t)) (fun t => xy.2 (Fin.castAdd s t)) *
        (∏ t : Fin s, q (xy.1 (Fin.natAdd n t))) *
        (∏ t : Fin s, q (xy.2 (Fin.natAdd n t)))
      have hβ_nn : ∀ xy, 0 ≤ β xy := fun xy =>
        mul_nonneg (mul_nonneg (hα_nn _ _) (Finset.prod_nonneg fun t _ => (hq_pos _).le))
          (Finset.prod_nonneg fun t _ => (hq_pos _).le)
      -- Symmetrized weights `Q_str (x', y') := (1 / (N!^2)) ∑_{π₁, π₂} β (x' ∘ π₁, y' ∘ π₂)`:
      let facN : ℝ := (Nat.factorial N : ℝ)
      have hfacN_pos : 0 < facN := Nat.cast_pos.mpr (Nat.factorial_pos N)
      let Qstr : (Fin N → Fin T.m) × (Fin N → Fin T.m) → ℝ := fun xy =>
        (1 / facN ^ 2) * ∑ π₁ : Equiv.Perm (Fin N), ∑ π₂ : Equiv.Perm (Fin N),
          β (xy.1 ∘ π₁, xy.2 ∘ π₂)
      have hQstr_nn : ∀ xy, 0 ≤ Qstr xy := fun xy =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hβ_nn _)
      -- Mixed weights `Rstr (x', y') := (1/2) Qstr (x', y') + (1/2) (∏ t, q (x' t)) * (∏ t, q (y' t))`
      let Rstr : (Fin N → Fin T.m) × (Fin N → Fin T.m) → ℝ := fun xy =>
        (1 / 2 : ℝ) * Qstr xy + (1 / 2 : ℝ) * ((∏ t : Fin N, q (xy.1 t)) * (∏ t : Fin N, q (xy.2 t)))
      have hRstr_pos : ∀ xy, 0 < Rstr xy := fun xy => by
        have h1 : 0 ≤ (1 / 2 : ℝ) * Qstr xy := mul_nonneg (by norm_num) (hQstr_nn xy)
        have h2 : 0 < (1 / 2 : ℝ) * ((∏ t : Fin N, q (xy.1 t)) * (∏ t : Fin N, q (xy.2 t))) :=
          mul_pos (by norm_num) (mul_pos (Finset.prod_pos fun t _ => hq_pos _) (Finset.prod_pos fun t _ => hq_pos _))
        dsimp only [Rstr]; linarith
      -- Target weights `Pstr (x', y') := (∏ t, p (x' t)) * (∏ t, p (y' t))`
      let Pstr : (Fin N → Fin T.m) × (Fin N → Fin T.m) → ℝ := fun xy =>
        (∏ t : Fin N, p (xy.1 t)) * (∏ t : Fin N, p (xy.2 t))
      have hPstr_nn : ∀ xy, 0 ≤ Pstr xy := fun xy =>
        mul_nonneg (Finset.prod_nonneg fun t _ => hp_nn _) (Finset.prod_nonneg fun t _ => hp_nn _)
      -- The padded & symmetrized & mixed state `ζ_N := ∑ xy, (Rstr xy / Tr(PxyN xy)) • PxyN xy` lies in `SEP`!
      let ζN := ∑ xy : (Fin N → Fin T.m) × (Fin N → Fin T.m),
        (((Rstr xy / (PxyN xy).trace.re : ℝ) : ℂ) • PxyN xy)
      have hζN_SEP : ζN ∈ SEP ((Fin N → A) × (Fin N → A)) ((Fin N → B) × (Fin N → B)) := by
        -- First show `padState := ∑ xy, (β xy / Tr(PxyN xy)) • PxyN xy ∈ SEP` (it is `σtilde ⊗ (I/D)^{⊗2s}` reindexed!)
        let mixS : Matrix (((Fin s → A) × (Fin s → A)) × ((Fin s → B) × (Fin s → B)))
                          (((Fin s → A) × (Fin s → A)) × ((Fin s → B) × (Fin s → B))) ℂ :=
          ((1 / (D : ℝ) ^ (2 * s) : ℝ) : ℂ) • 1
        have hmixS_SEP : mixS ∈ SEP ((Fin s → A) × (Fin s → A)) ((Fin s → B) × (Fin s → B)) := by
          have h := maxMixed_mem_SEP (A := (Fin s → A) × (Fin s → A)) (B := (Fin s → B) × (Fin s → B))
          have hcard : Fintype.card ((Fin s → A) × (Fin s → A)) * Fintype.card ((Fin s → B) × (Fin s → B)) =
              D ^ (2 * s) := by
            simp only [D, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
            rw [two_mul, pow_add]; ring
          rwa [hcard, Nat.cast_pow] at h
        let eA : ((Fin N → A) × (Fin N → A)) ≃ ((Fin n → A) × (Fin n → A)) × ((Fin s → A) × (Fin s → A)) :=
          (Equiv.prodCongr (finAddFunEquiv A n s) (finAddFunEquiv A n s)).trans
            (Equiv.prodProdProdComm _ _ _ _)
        let eB : ((Fin N → B) × (Fin N → B)) ≃ ((Fin n → B) × (Fin n → B)) × ((Fin s → B) × (Fin s → B)) :=
          (Equiv.prodCongr (finAddFunEquiv B n s) (finAddFunEquiv B n s)).trans
            (Equiv.prodProdProdComm _ _ _ _)
        let padState := ∑ xy : (Fin N → Fin T.m) × (Fin N → Fin T.m),
          (((β xy / (PxyN xy).trace.re : ℝ) : ℂ) • PxyN xy)
        have hpad_eq : padState = (tensorBipartite σtilde mixS).submatrix (Prod.map eA eB) (Prod.map eA eB) := by
          -- Both `mixS` and `σtilde` decompose over `sectorProj` on `Fin s` and `Fin n`!
          have hmixS_decomp : mixS = ∑ u : Fin s → Fin T.m, ∑ v : Fin s → Fin T.m,
              ((((∏ t : Fin s, q (u t)) * (∏ t : Fin s, q (v t))) /
                ((sectorProj T.toEligibleTwirl s u).trace.re *
                 (sectorProj T.toEligibleTwirl s v).trace.re) : ℝ) : ℂ) •
              tensorBipartite (sectorProj T.toEligibleTwirl s u) (conjMat (sectorProj T.toEligibleTwirl s v)) := by
            have hq_tr : ∀ u : Fin s → Fin T.m,
                (∏ t : Fin s, q (u t)) / (sectorProj T.toEligibleTwirl s u).trace.re = 1 / (D : ℝ) ^ s := fun u => by
              rw [sectorProj_trace_real, Complex.ofReal_re]
              dsimp [q]; rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              have htr_pos : 0 < ∏ t : Fin s, (T.proj (u t)).trace.re := Finset.prod_pos fun t _ => T.trace_pos _
              field_simp [htr_pos.ne', hD_pos.ne']
            have hcoeff : ∀ u v : Fin s → Fin T.m,
                ((∏ t : Fin s, q (u t)) * (∏ t : Fin s, q (v t))) /
                  ((sectorProj T.toEligibleTwirl s u).trace.re *
                   (sectorProj T.toEligibleTwirl s v).trace.re) = 1 / (D : ℝ) ^ (2 * s) := fun u v => by
              rw [mul_div_mul_comm, hq_tr u, hq_tr v, one_div_mul_one_div, ← pow_add, two_mul]
            simp_rw [hcoeff, ← Finset.smul_sum]
            dsimp [mixS]; congr 1
            ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
            have hs1 := congrFun (congrFun (sectorProj_sum_one T.toEligibleTwirl s) (a₁, b₁)) (c₁, d₁)
            have hs2 := congrFun (congrFun (congrArg conjMat (sectorProj_sum_one T.toEligibleTwirl s)) (a₂, b₂)) (c₂, d₂)
            rw [conjMat_sum, conjMat_one] at hs2
            simp only [Matrix.sum_apply, tensorBipartite, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq] at hs1 hs2 ⊢
            simp only [← Finset.mul_sum]
            rw [← Finset.sum_mul, hs1, hs2]
            by_cases ha1 : a₁ = c₁ <;> by_cases ha2 : a₂ = c₂ <;> by_cases hb1 : b₁ = d₁ <;> by_cases hb2 : b₂ = d₂ <;>
              simp [ha1, ha2, hb1, hb2]
          ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
          rw [hmixS_decomp]
          dsimp only [padState, σtilde, β, eA, eB]
          simp only [Matrix.submatrix_apply, Prod.map_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
            Equiv.prodProdProdComm_apply, finAddFunEquiv, Equiv.coe_fn_mk,
            Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          let eStr : ((Fin N → Fin T.m) × (Fin N → Fin T.m)) ≃
              ((Fin n → Fin T.m) × (Fin n → Fin T.m)) × ((Fin s → Fin T.m) × (Fin s → Fin T.m)) :=
            (Equiv.prodCongr (finAddFunEquiv (Fin T.m) n s) (finAddFunEquiv (Fin T.m) n s)).trans
              (Equiv.prodProdProdComm _ _ _ _)
          rw [← eStr.symm.sum_comp, Fintype.sum_prod_type]
          simp only [Fintype.sum_prod_type, tensorBipartite, Matrix.of_apply, Matrix.sum_apply,
            Matrix.smul_apply, smul_eq_mul]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₂ _ => ?_
          have hsp_split : ∀ (z₁ : Fin n → Fin T.m) (z₂ : Fin s → Fin T.m)
              (f₁ f₂ : Fin N → A) (g₁ g₂ : Fin N → B),
              sectorProj T.toEligibleTwirl N (Fin.addCases z₁ z₂) (f₁, g₁) (f₂, g₂) =
              sectorProj T.toEligibleTwirl n z₁ (fun t => f₁ (Fin.castAdd s t), fun t => g₁ (Fin.castAdd s t))
                (fun t => f₂ (Fin.castAdd s t), fun t => g₂ (Fin.castAdd s t)) *
              sectorProj T.toEligibleTwirl s z₂ (fun t => f₁ (Fin.natAdd n t), fun t => g₁ (Fin.natAdd n t))
                (fun t => f₂ (Fin.natAdd n t), fun t => g₂ (Fin.natAdd n t)) := fun z₁ z₂ f₁ f₂ g₁ g₂ => by
            dsimp only [N, Nn]
            simp only [sectorProj, bipartiteSeq, Matrix.of_apply, Fin.prod_univ_add,
              Fin.addCases_left, Fin.addCases_right]
            rfl
          have htr_split : ∀ (z₁ : Fin n → Fin T.m) (z₂ : Fin s → Fin T.m),
              (sectorProj T.toEligibleTwirl N (Fin.addCases z₁ z₂)).trace.re =
              (sectorProj T.toEligibleTwirl n z₁).trace.re * (sectorProj T.toEligibleTwirl s z₂).trace.re := fun z₁ z₂ => by
            dsimp only [N, Nn]
            simp only [sectorProj_trace_real, Complex.ofReal_re, Fin.prod_univ_add,
              Fin.addCases_left, Fin.addCases_right]
            rfl
          have htr_Pxy : (PxyN (Fin.addCases x₁ x₂, Fin.addCases y₁ y₂)).trace.re =
              ((sectorProj T.toEligibleTwirl n x₁).trace.re * (sectorProj T.toEligibleTwirl n y₁).trace.re) *
              ((sectorProj T.toEligibleTwirl s x₂).trace.re * (sectorProj T.toEligibleTwirl s y₂).trace.re) := by
            rw [hPxyN_tr (Fin.addCases x₁ x₂, Fin.addCases y₁ y₂), htr_split x₁ x₂, htr_split y₁ y₂]; ring
          have heStr_symm : eStr.symm ((x₁, y₁), (x₂, y₂)) =
              (Fin.addCases x₁ x₂, Fin.addCases y₁ y₂) := rfl
          have hfl1 : (fun t : Fin n => Fin.addCases x₁ x₂ (Fin.castAdd s t)) = x₁ :=
            funext fun t => Fin.addCases_left t
          have hfl2 : (fun t : Fin n => Fin.addCases y₁ y₂ (Fin.castAdd s t)) = y₁ :=
            funext fun t => Fin.addCases_left t
          rw [heStr_symm, htr_Pxy]
          simp only [PxyN, tensorBipartite, Matrix.of_apply, hfl1, hfl2, Fin.addCases_right,
            hsp_split, conjMat, Matrix.map_apply, star_mul']
          push_cast; ring
        have hpad_SEP : padState ∈ SEP ((Fin N → A) × (Fin N → A)) ((Fin N → B) × (Fin N → B)) := by
          rw [hpad_eq]
          exact submatrix_bipartite_mem_SEP eA eB (tensorBipartite_mem_SEP hσtilde_SEP hmixS_SEP)
        -- Next, `ηN := ∑ xy, (Qstr xy / Tr(PxyN xy)) • PxyN xy` is the uniform average over `π₁, π₂ ∈ S_N`
        -- of `padState` permuted by `π₁, π₂`, hence lies in `SEP`!
        let ηN := ∑ xy : (Fin N → Fin T.m) × (Fin N → Fin T.m),
          (((Qstr xy / (PxyN xy).trace.re : ℝ) : ℂ) • PxyN xy)
        have hηN_SEP : ηN ∈ SEP ((Fin N → A) × (Fin N → A)) ((Fin N → B) × (Fin N → B)) := by
          let permA : Equiv.Perm (Fin N) → Equiv.Perm (Fin N) →
              ((Fin N → A) × (Fin N → A)) ≃ ((Fin N → A) × (Fin N → A)) := fun π₁ π₂ =>
            Equiv.prodCongr (Equiv.arrowCongr π₁.symm (Equiv.refl A)) (Equiv.arrowCongr π₂.symm (Equiv.refl A))
          let permB : Equiv.Perm (Fin N) → Equiv.Perm (Fin N) →
              ((Fin N → B) × (Fin N → B)) ≃ ((Fin N → B) × (Fin N → B)) := fun π₁ π₂ =>
            Equiv.prodCongr (Equiv.arrowCongr π₁.symm (Equiv.refl B)) (Equiv.arrowCongr π₂.symm (Equiv.refl B))
          have hη_eq : ηN = ((1 / facN ^ 2 : ℝ) : ℂ) •
              ∑ π₁ : Equiv.Perm (Fin N), ∑ π₂ : Equiv.Perm (Fin N),
                padState.submatrix (Prod.map (permA π₁ π₂) (permB π₁ π₂))
                                   (Prod.map (permA π₁ π₂) (permB π₁ π₂)) := by
            ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
            dsimp only [ηN, Qstr, padState]
            simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply, Prod.map_apply,
              smul_eq_mul, Finset.mul_sum]
            trans (∑ π₁ : Equiv.Perm (Fin N), ∑ π₂ : Equiv.Perm (Fin N),
              ∑ xy : (Fin N → Fin T.m) × (Fin N → Fin T.m),
                (((1 / facN ^ 2 : ℝ) : ℂ) * ((β (xy.1 ∘ π₁, xy.2 ∘ π₂) / (PxyN xy).trace.re : ℝ) : ℂ)) *
                PxyN xy ((a₁, a₂), (b₁, b₂)) ((c₁, c₂), (d₁, d₂)))
            · trans (∑ xy : (Fin N → Fin T.m) × (Fin N → Fin T.m),
                ∑ π₁ : Equiv.Perm (Fin N), ∑ π₂ : Equiv.Perm (Fin N),
                  (((1 / facN ^ 2 : ℝ) : ℂ) * ((β (xy.1 ∘ π₁, xy.2 ∘ π₂) / (PxyN xy).trace.re : ℝ) : ℂ)) *
                  PxyN xy ((a₁, a₂), (b₁, b₂)) ((c₁, c₂), (d₁, d₂)))
              · refine Finset.sum_congr rfl fun xy _ => ?_
                simp only [mul_div_assoc, Finset.sum_div, Complex.ofReal_mul,
                  Complex.ofReal_sum, Finset.sum_mul]
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun π₁ _ => Finset.sum_comm
            · refine Finset.sum_congr rfl fun π₁ _ => ?_
              refine Finset.sum_congr rfl fun π₂ _ => ?_
              let eπ : ((Fin N → Fin T.m) × (Fin N → Fin T.m)) ≃ ((Fin N → Fin T.m) × (Fin N → Fin T.m)) :=
                Equiv.prodCongr (Equiv.arrowCongr π₁ (Equiv.refl _)) (Equiv.arrowCongr π₂ (Equiv.refl _))
              rw [← eπ.sum_comp]
              refine Finset.sum_congr rfl fun xy _ => ?_
              have hxy1 : (eπ xy).1 ∘ π₁ = xy.1 := funext fun t => by
                simp only [Function.comp_apply, eπ, Equiv.prodCongr_apply, Prod.map_fst,
                  Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.symm_apply_apply]
              have hxy2 : (eπ xy).2 ∘ π₂ = xy.2 := funext fun t => by
                simp only [Function.comp_apply, eπ, Equiv.prodCongr_apply, Prod.map_snd,
                  Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.symm_apply_apply]
              have htr_perm : (PxyN (eπ xy)).trace.re = (PxyN xy).trace.re := by
                simp only [hPxyN_tr, sectorProj_trace_real, Complex.ofReal_re, eπ,
                  Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.arrowCongr_apply,
                  Equiv.refl_apply]
                congr 1
                · exact Equiv.prod_comp π₁.symm (fun t => (T.proj (xy.1 t)).trace.re)
                · exact Equiv.prod_comp π₂.symm (fun t => (T.proj (xy.2 t)).trace.re)
              have hentry_perm : PxyN (eπ xy) ((a₁, a₂), (b₁, b₂)) ((c₁, c₂), (d₁, d₂)) =
                  PxyN xy (permA π₁ π₂ (a₁, a₂), permB π₁ π₂ (b₁, b₂))
                          (permA π₁ π₂ (c₁, c₂), permB π₁ π₂ (d₁, d₂)) := by
                simp only [PxyN, tensorBipartite, conjMat, Matrix.map_apply, sectorProj, bipartiteSeq,
                  Matrix.of_apply, eπ, permA, permB, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
                  Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.symm_symm, Prod.map_apply, star_prod]
                congr 1
                · exact Equiv.prod_comp π₁.symm (fun t => T.proj (xy.1 t) (a₁ (π₁ t), b₁ (π₁ t))
                    (c₁ (π₁ t), d₁ (π₁ t))) |> fun h => by simpa using h
                · exact Equiv.prod_comp π₂.symm (fun t => star (T.proj (xy.2 t) (a₂ (π₂ t), b₂ (π₂ t))
                    (c₂ (π₂ t), d₂ (π₂ t)))) |> fun h => by simpa using h
              rw [hxy1, hxy2, htr_perm, hentry_perm]; ring
          rw [hη_eq]
          have hterm : ∀ π₁ π₂ : Equiv.Perm (Fin N),
              padState.submatrix (Prod.map (permA π₁ π₂) (permB π₁ π₂))
                                 (Prod.map (permA π₁ π₂) (permB π₁ π₂)) ∈
                SEP ((Fin N → A) × (Fin N → A)) ((Fin N → B) × (Fin N → B)) := fun π₁ π₂ =>
            submatrix_bipartite_mem_SEP (permA π₁ π₂) (permB π₁ π₂) hpad_SEP
          refine ⟨smul_mem_coneSEP (sum_mem_coneSEP Finset.univ _ fun π₁ _ =>
            sum_mem_coneSEP Finset.univ _ fun π₂ _ => (hterm π₁ π₂).1) (by positivity), ?_⟩
          simp only [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, (hterm _ _).2,
            Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
          dsimp [facN]; push_cast; field_simp [hfacN_pos.ne']
        -- Finally, `ζN = (1/2) • ηN + (1/2) • (I/D)^{⊗2N} ∈ SEP`!
        let mixN : Matrix (((Fin N → A) × (Fin N → A)) × ((Fin N → B) × (Fin N → B)))
                          (((Fin N → A) × (Fin N → A)) × ((Fin N → B) × (Fin N → B))) ℂ :=
          ((1 / (D : ℝ) ^ (2 * N) : ℝ) : ℂ) • 1
        have hmixN_SEP : mixN ∈ SEP ((Fin N → A) × (Fin N → A)) ((Fin N → B) × (Fin N → B)) := by
          have h := maxMixed_mem_SEP (A := (Fin N → A) × (Fin N → A)) (B := (Fin N → B) × (Fin N → B))
          have hcard : Fintype.card ((Fin N → A) × (Fin N → A)) * Fintype.card ((Fin N → B) × (Fin N → B)) =
              D ^ (2 * N) := by
            simp only [D, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
            rw [two_mul, pow_add]; ring
          rwa [hcard, Nat.cast_pow] at h
        have hζ_eq : ζN = ((1 / 2 : ℝ) : ℂ) • ηN + ((1 / 2 : ℝ) : ℂ) • mixN := by
          have hmixN_decomp : mixN = ∑ xy : (Fin N → Fin T.m) × (Fin N → Fin T.m),
              ((((∏ t : Fin N, q (xy.1 t)) * (∏ t : Fin N, q (xy.2 t))) / (PxyN xy).trace.re : ℝ) : ℂ) • PxyN xy := by
            have hq_tr : ∀ u : Fin N → Fin T.m,
                (∏ t : Fin N, q (u t)) / (sectorProj T.toEligibleTwirl N u).trace.re = 1 / (D : ℝ) ^ N := fun u => by
              rw [sectorProj_trace_real, Complex.ofReal_re]
              dsimp [q]; rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              have htr_pos : 0 < ∏ t : Fin N, (T.proj (u t)).trace.re := Finset.prod_pos fun t _ => T.trace_pos _
              field_simp [htr_pos.ne', hD_pos.ne']
            have hcoeff : ∀ xy : (Fin N → Fin T.m) × (Fin N → Fin T.m),
                ((∏ t : Fin N, q (xy.1 t)) * (∏ t : Fin N, q (xy.2 t))) / (PxyN xy).trace.re =
                1 / (D : ℝ) ^ (2 * N) := fun xy => by
              rw [hPxyN_tr, mul_div_mul_comm, hq_tr xy.1, hq_tr xy.2, one_div_mul_one_div, ← pow_add, two_mul]
            simp_rw [hcoeff, ← Finset.smul_sum]
            dsimp [mixN]; congr 1
            ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
            have hs1 := congrFun (congrFun (sectorProj_sum_one T.toEligibleTwirl N) (a₁, b₁)) (c₁, d₁)
            have hs2 := congrFun (congrFun (congrArg conjMat (sectorProj_sum_one T.toEligibleTwirl N)) (a₂, b₂)) (c₂, d₂)
            rw [conjMat_sum, conjMat_one] at hs2
            simp only [Fintype.sum_prod_type, Matrix.sum_apply, PxyN, tensorBipartite, Matrix.of_apply,
              Matrix.one_apply, Prod.mk.injEq] at hs1 hs2 ⊢
            simp only [← Finset.mul_sum]
            rw [← Finset.sum_mul, hs1, hs2]
            by_cases ha1 : a₁ = c₁ <;> by_cases ha2 : a₂ = c₂ <;> by_cases hb1 : b₁ = d₁ <;> by_cases hb2 : b₂ = d₂ <;>
              simp [ha1, ha2, hb1, hb2]
          rw [hmixN_decomp]
          dsimp only [ζN, ηN, Rstr]
          rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun xy _ => ?_
          rw [smul_smul, smul_smul, ← add_smul]
          congr 1; push_cast; ring
        rw [hζ_eq]
        refine ⟨add_mem_coneSEP (smul_mem_coneSEP hηN_SEP.1 (by norm_num))
          (smul_mem_coneSEP hmixN_SEP.1 (by norm_num)), ?_⟩
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hηN_SEP.2, hmixN_SEP.2]; norm_num
      -- Step D: Lower bound `Rstr xy` on typical `(x', y')` and on all `(x', y')`!
      -- Notice: for EVERY `(x', y')`, `Qstr (x', y') = Q_class(K, L) / (|T_K| * |T_L|)` where `K = countVec x'`, `L = countVec y'`!
      -- More directly, for any `x'` with `countVec x' ∈ typCounts p N` and `y'` with `countVec y' ∈ typCounts p N`:
      --   `(countVec x' i) ≥ (k₀ i).val` and `(countVec y' i) ≥ (l₀ i).val` for all `i`,
      --   so `∑_{π₁, π₂} β (x' ∘ π₁, y' ∘ π₂) ≥ ...`
      -- WAIT: even cleaner! We know `∑_{x' ∈ T_K, y' ∈ T_L} β (x', y') ≥ b * qMin^{2 s}`,
      -- AND by `S_N × S_N` transitivity on `T_K × T_L`, for EVERY `(x', y') ∈ T_K × T_L`:
      --   `Qstr (x', y') = (1 / (|T_K| * |T_L|)) * ∑_{u' ∈ T_K, v' ∈ T_L} β (u', v') ≥ b * qMin^{2 s} / (|T_K| * |T_L|)`!!
      -- AND `Pstr (x', y') * |T_K| * |T_L| = P_class(K, L) ≤ 1`, so
      --   `Pstr (x', y') / Qstr (x', y') ≤ P_class(K, L) / (b * qMin^{2 s}) ≤ 1 / (b * qMin^{2 s})`!!
      -- AND for ANY `(x', y')` (even atypical!), `Pstr (x', y') / Rstr (x', y') ≤ 2 / qMin^{2 N}`!!
      -- WAIT A SECOND!! CHECK THAT:
      --   For ANY `(x', y')`: `Pstr (x', y') ≤ 1` and `(∏ t, q (x' t)) * (∏ t, q (y' t)) ≥ qMin^{2 N}`,
      --   so `Pstr (x', y') / Rstr (x', y') ≤ 1 / ((1/2) * qMin^{2 N}) = 2 / qMin^{2 N}`!!
      -- AND for `(x', y')` with `countVec x' ∈ typCounts p N` and `countVec y' ∈ typCounts p N`:
      --   Let `TK = { u' | countVec u' = countVec x' }`, `TL = { v' | countVec v' = countVec y' }`.
      --   Since `Qstr` is constant on `TK × TL` and `∑_{(u',v') ∈ TK × TL} Qstr (u', v') = ∑_{(u',v') ∈ TK × TL} β (u', v')`:
      --   `Qstr (x', y') * (TK.card * TL.card) = ∑_{(u',v') ∈ TK × TL} β (u', v') ≥ b * qMin^{2 s}`!
      --   And `Pstr` is ALSO constant on `TK × TL` (it depends only on `countVec`), so
      --   `Pstr (x', y') * (TK.card * TL.card) = ∑_{(u',v') ∈ TK × TL} Pstr (u', v') ≤ 1`!
      --   DIVIDING: `Pstr (x', y') / Qstr (x', y') ≤ 1 / (b * qMin^{2 s})`!
      --   SO `Pstr (x', y') / Rstr (x', y') ≤ 2 / (b * qMin^{2 s})`!!
      have htyp_ratio : ∀ xy : (Fin N → Fin T.m) × (Fin N → Fin T.m),
          countVec xy.1 ∈ typCounts p N → countVec xy.2 ∈ typCounts p N →
          Pstr xy / Rstr xy ≤ 2 / (b * qMin ^ (2 * s)) := by
        intro ⟨x', y'⟩ hx' hy'
        let TK : Finset (Fin N → Fin T.m) := Finset.univ.filter (fun u => countVec u = countVec x')
        let TL : Finset (Fin N → Fin T.m) := Finset.univ.filter (fun v => countVec v = countVec y')
        have hTK_pos : (0 : ℝ) < TK.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
        have hTL_pos : (0 : ℝ) < TL.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨y', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
        -- `Qstr` is constant on `TK × TL`:
        have hQ_const : ∀ u ∈ TK, ∀ v ∈ TL, Qstr (u, v) = Qstr (x', y') := fun u hu v hv => by
          dsimp only [Qstr]
          exact congrArg ((1 / facN ^ 2) * ·)
            (symm_avg_const_of_countVec_eq β (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2)
        -- `∑_{u ∈ TK, v ∈ TL} Qstr (u, v) = ∑_{u ∈ TK, v ∈ TL} β (u, v)`:
        have hQ_sum : ∑ u ∈ TK, ∑ v ∈ TL, Qstr (u, v) = ∑ u ∈ TK, ∑ v ∈ TL, β (u, v) := by
          dsimp [Qstr]
          simp only [Finset.mul_sum]
          trans (∑ π₁ : Equiv.Perm (Fin N), ∑ π₂ : Equiv.Perm (Fin N),
              (1 / facN ^ 2) * ∑ u ∈ TK, ∑ v ∈ TL, β (u ∘ π₁, v ∘ π₂))
          · simp only [Finset.mul_sum]
            trans (∑ u ∈ TK, ∑ π₁ : Equiv.Perm (Fin N), ∑ π₂ : Equiv.Perm (Fin N),
                ∑ v ∈ TL, (1 / facN ^ 2) * β (u ∘ π₁, v ∘ π₂))
            · refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun π₁ _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun π₁ _ => Finset.sum_comm
          · have hinv : ∀ π₁ π₂ : Equiv.Perm (Fin N),
                ∑ u ∈ TK, ∑ v ∈ TL, β (u ∘ π₁, v ∘ π₂) = ∑ u ∈ TK, ∑ v ∈ TL, β (u, v) := fun π₁ π₂ => by
              refine Finset.sum_bij (fun u _ => u ∘ π₁) ?_ ?_ ?_ ?_
              · intro u hu; simp only [TK, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
                funext i; rw [countVec_perm]; exact congrFun hu i
              · intro u₁ _ u₂ _ h; funext t; have := congrFun h (π₁.symm t); simpa using this
              · intro u hu; refine ⟨u ∘ π₁.symm, ?_, by funext t; simp⟩
                simp only [TK, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
                funext i; rw [countVec_perm]; exact congrFun hu i
              · intro u _
                refine Finset.sum_bij (fun v _ => v ∘ π₂) ?_ ?_ ?_ (fun _ _ => rfl)
                · intro v hv; simp only [TL, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                  funext i; rw [countVec_perm]; exact congrFun hv i
                · intro v₁ _ v₂ _ h; funext t; have := congrFun h (π₂.symm t); simpa using this
                · intro v hv; refine ⟨v ∘ π₂.symm, ?_, by funext t; simp⟩
                  simp only [TL, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                  funext i; rw [countVec_perm]; exact congrFun hv i
            simp_rw [hinv]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
            dsimp [facN]; field_simp [hfacN_pos.ne']
        -- `countVec x' i ≥ (k₀ i).val` and `countVec y' i ≥ (l₀ i).val` for all `i` (by `hc2`)!
        have hge_k : ∀ i : Fin T.m, (k₀ i).val ≤ countVec x' i := fun i => by
          by_cases hpi : p i = 0
          · have h1 : (k₀ i).val = 0 := hk₀_typ.2.2 i hpi
            omega
          · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp_nn i) (Ne.symm hpi)
            have hpi_ge : pMin ≤ p i := Finset.inf'_le p (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpi_pos⟩)
            have hk_up : ((k₀ i).val : ℝ) ≤ (n : ℝ) * p i + (n : ℝ) ^ ((2 : ℝ) / 3) := by
              linarith [(abs_le.mp (hk₀_typ.2.1 i)).2]
            have hx_lo : (N : ℝ) * p i - (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (countVec x' i : ℝ) := by
              linarith [(abs_le.mp (hx'.2.1 i)).1]
            have hN_cast : (N : ℝ) = (n : ℝ) + (s : ℝ) := by dsimp [N, Nn, s]; push_cast; rfl
            have hlt : ((k₀ i).val : ℝ) < (countVec x' i : ℝ) := by
              nlinarith [mul_le_mul_of_nonneg_left hpi_ge (Nat.cast_nonneg s)]
            exact_mod_cast hlt.le
        have hge_l : ∀ i : Fin T.m, (l₀ i).val ≤ countVec y' i := fun i => by
          by_cases hpi : p i = 0
          · have h1 : (l₀ i).val = 0 := hl₀_typ.2.2 i hpi
            omega
          · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp_nn i) (Ne.symm hpi)
            have hpi_ge : pMin ≤ p i := Finset.inf'_le p (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpi_pos⟩)
            have hl_up : ((l₀ i).val : ℝ) ≤ (n : ℝ) * p i + (n : ℝ) ^ ((2 : ℝ) / 3) := by
              linarith [(abs_le.mp (hl₀_typ.2.1 i)).2]
            have hy_lo : (N : ℝ) * p i - (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (countVec y' i : ℝ) := by
              linarith [(abs_le.mp (hy'.2.1 i)).1]
            have hN_cast : (N : ℝ) = (n : ℝ) + (s : ℝ) := by dsimp [N, Nn, s]; push_cast; rfl
            have hlt : ((l₀ i).val : ℝ) < (countVec y' i : ℝ) := by
              nlinarith [mul_le_mul_of_nonneg_left hpi_ge (Nat.cast_nonneg s)]
            exact_mod_cast hlt.le
        -- Pick fixed padding strings `uPad, vPad : Fin s → Fin T.m` with `countVec uPad i = countVec x' i - (k₀ i).val`
        have hex_str : ∀ (c : Fin T.m → ℕ), ∑ i : Fin T.m, c i = s →
            ∃ u : Fin s → Fin T.m, ∀ i, countVec u i = c i := fun c hc => by
          let S_dep : Type := Σ i : Fin T.m, Fin (c i)
          have hcard : Fintype.card S_dep = s := by simp [S_dep, Fintype.card_sigma, hc]
          let e : Fin s ≃ S_dep := (Fintype.equivFinOfCardEq hcard).symm
          refine ⟨fun t => (e t).1, fun i => ?_⟩
          unfold countVec
          have h1 : (Finset.univ.filter fun t : Fin s => (e t).1 = i).card =
              (Finset.univ.filter fun p : S_dep => p.1 = i).card :=
            Finset.card_bij (fun t _ => e t) (fun t ht => by simpa using ht)
              (fun t₁ _ t₂ _ h => e.injective h)
              (fun p hp => ⟨e.symm p, by simpa using hp, e.apply_symm_apply p⟩)
          rw [h1]
          have h2 : (Finset.univ.filter fun p : S_dep => p.1 = i).card = Fintype.card (Fin (c i)) :=
            Finset.card_bij (fun p hp => cast (by rw [(Finset.mem_filter.mp hp).2]) p.2)
              (fun _ _ => Finset.mem_univ _)
              (fun ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq => by
                have hi₁ : i₁ = i := (Finset.mem_filter.mp h₁).2
                have hi₂ : i₂ = i := (Finset.mem_filter.mp h₂).2
                subst hi₁; subst hi₂; exact Sigma.ext rfl (heq_of_eq (by simpa using heq)))
              (fun j _ => ⟨⟨i, j⟩, by simp, rfl⟩)
          simpa using h2
        have hsum_dk : ∑ i : Fin T.m, (countVec x' i - (k₀ i).val) = s := by
          have h1 := Finset.sum_tsub_distrib Finset.univ (fun i _ => hge_k i)
          rw [countVec_sum x', hk₀_typ.1] at h1
          omega
        have hsum_dl : ∑ i : Fin T.m, (countVec y' i - (l₀ i).val) = s := by
          have h1 := Finset.sum_tsub_distrib Finset.univ (fun i _ => hge_l i)
          rw [countVec_sum y', hl₀_typ.1] at h1
          omega
        obtain ⟨uPad, huPad⟩ := hex_str _ hsum_dk
        obtain ⟨vPad, hvPad⟩ := hex_str _ hsum_dl
        -- Concatenation `(x, y) ↦ (Fin.addCases x uPad, Fin.addCases y vPad)` injects into `TK × TL`!
        have hβ_sum_ge : b * qMin ^ (2 * s) ≤ ∑ u ∈ TK, ∑ v ∈ TL, β (u, v) := by
          have hqPad : qMin ^ (2 * s) ≤ (∏ t : Fin s, q (uPad t)) * (∏ t : Fin s, q (vPad t)) := by
            rw [two_mul, pow_add]
            have hqu : qMin ^ s ≤ ∏ t : Fin s, q (uPad t) := by
              calc qMin ^ s = ∏ _t : Fin s, qMin := by simp [Finset.prod_const]
                _ ≤ ∏ t : Fin s, q (uPad t) := by gcongr; exact hqMin_le _
            have hqv : qMin ^ s ≤ ∏ t : Fin s, q (vPad t) := by
              calc qMin ^ s = ∏ _t : Fin s, qMin := by simp [Finset.prod_const]
                _ ≤ ∏ t : Fin s, q (vPad t) := by gcongr; exact hqMin_le _
            exact mul_le_mul hqu hqv (pow_nonneg hqMin_pos.le _) (Finset.prod_nonneg fun t _ => (hq_pos _).le)
          have hcount_add : ∀ (x : Fin n → Fin T.m) (u : Fin s → Fin T.m) (i : Fin T.m),
              countVec (Fin.addCases x u) i = countVec x i + countVec u i := fun x u i => by
            unfold countVec
            have h1 : (Finset.univ.filter fun t : Fin (n + s) => Fin.addCases x u t = i).card =
                ((Finset.univ.filter fun t : Fin n => x t = i).image (Fin.castAdd s) ∪
                 (Finset.univ.filter fun t : Fin s => u t = i).image (Fin.natAdd n)).card := by
              congr 1; ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
              refine Fin.addCases (fun a => ?_) (fun b => ?_) t
              · simp only [Fin.addCases_left]
                constructor
                · intro h; left; exact ⟨a, h, rfl⟩
                · rintro (⟨a', ha', heq⟩ | ⟨b', _, heq⟩)
                  · have : a' = a := Fin.castAdd_injective n s heq; rwa [← this]
                  · exact absurd (congrArg Fin.val heq) (by simp; omega)
              · simp only [Fin.addCases_right]
                constructor
                · intro h; right; exact ⟨b, h, rfl⟩
                · rintro (⟨a', _, heq⟩ | ⟨b', hb', heq⟩)
                  · exact absurd (congrArg Fin.val heq) (by simp; omega)
                  · have : b' = b := Fin.natAdd_injective s n heq; rwa [← this]
            rw [h1, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (Fin.castAdd_injective n s),
                Finset.card_image_of_injective _ (Fin.natAdd_injective s n)]
            rw [Finset.disjoint_left]
            intro t ht1 ht2
            rcases Finset.mem_image.mp ht1 with ⟨a, _, rfl⟩
            rcases Finset.mem_image.mp ht2 with ⟨b, _, heq⟩
            exact absurd (congrArg Fin.val heq) (by simp; omega)
          have hinj_k : ∀ x ∈ typStr.filter (fun x => countFin x = k₀), Fin.addCases x uPad ∈ TK := fun x hx => by
            simp only [TK, Finset.mem_filter, Finset.mem_univ, true_and]
            funext i
            rw [hcount_add x uPad i, huPad i]
            have hcv : countVec x i = (k₀ i).val := by
              have h := congrFun (Finset.mem_filter.mp hx).2 i
              exact congrArg Fin.val h
            rw [hcv]; exact Nat.add_sub_of_le (hge_k i)
          have hinj_l : ∀ y ∈ typStr.filter (fun y => countFin y = l₀), Fin.addCases y vPad ∈ TL := fun y hy => by
            simp only [TL, Finset.mem_filter, Finset.mem_univ, true_and]
            funext i
            rw [hcount_add y vPad i, hvPad i]
            have hcv : countVec y i = (l₀ i).val := by
              have h := congrFun (Finset.mem_filter.mp hy).2 i
              exact congrArg Fin.val h
            rw [hcv]; exact Nat.add_sub_of_le (hge_l i)
          have hadd_inj_u : ∀ x₁ x₂ : Fin n → Fin T.m,
              (Fin.addCases x₁ uPad : Fin (n + s) → Fin T.m) = Fin.addCases x₂ uPad → x₁ = x₂ :=
            fun x₁ x₂ h => funext fun t => by have := congrFun h (Fin.castAdd s t); simpa using this
          have hadd_inj_v : ∀ y₁ y₂ : Fin n → Fin T.m,
              (Fin.addCases y₁ vPad : Fin (n + s) → Fin T.m) = Fin.addCases y₂ vPad → y₁ = y₂ :=
            fun y₁ y₂ h => funext fun t => by have := congrFun h (Fin.castAdd s t); simpa using this
          have hsum_img : ∑ x ∈ typStr.filter (fun x => countFin x = k₀),
              ∑ y ∈ typStr.filter (fun y => countFin y = l₀),
                β (Fin.addCases x uPad, Fin.addCases y vPad) ≤
              ∑ u ∈ TK, ∑ v ∈ TL, β (u, v) := by
            let SK : Finset (Fin N → Fin T.m) := (typStr.filter (fun x => countFin x = k₀)).image
              (fun x => (Fin.addCases x uPad : Fin N → Fin T.m))
            let SL : Finset (Fin N → Fin T.m) := (typStr.filter (fun y => countFin y = l₀)).image
              (fun y => (Fin.addCases y vPad : Fin N → Fin T.m))
            have hSK_sub : SK ⊆ TK := Finset.image_subset_iff.mpr hinj_k
            have hSL_sub : SL ⊆ TL := Finset.image_subset_iff.mpr hinj_l
            calc ∑ x ∈ typStr.filter (fun x => countFin x = k₀),
                  ∑ y ∈ typStr.filter (fun y => countFin y = l₀), β (Fin.addCases x uPad, Fin.addCases y vPad)
                = ∑ u ∈ SK, ∑ v ∈ SL, β (u, v) := by
                    rw [Finset.sum_image (fun x₁ _ x₂ _ h => hadd_inj_u x₁ x₂ h)]
                    refine Finset.sum_congr rfl fun x _ => ?_
                    rw [Finset.sum_image (fun y₁ _ y₂ _ h => hadd_inj_v y₁ y₂ h)]
              _ ≤ ∑ u ∈ SK, ∑ v ∈ TL, β (u, v) :=
                    Finset.sum_le_sum fun u _ =>
                      Finset.sum_le_sum_of_subset_of_nonneg hSL_sub fun v _ _ => hβ_nn (u, v)
              _ ≤ ∑ u ∈ TK, ∑ v ∈ TL, β (u, v) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hSK_sub fun u _ _ =>
                      Finset.sum_nonneg fun v _ => hβ_nn (u, v)
          have hβ_eval : ∀ x y : Fin n → Fin T.m,
              β (Fin.addCases x uPad, Fin.addCases y vPad) =
              α x y * ((∏ t : Fin s, q (uPad t)) * (∏ t : Fin s, q (vPad t))) := fun x y => by
            have hfl1 : (fun t : Fin n => (Fin.addCases x uPad : Fin N → Fin T.m) (Fin.castAdd s t)) = x :=
              funext fun t => Fin.addCases_left t
            have hfl2 : (fun t : Fin n => (Fin.addCases y vPad : Fin N → Fin T.m) (Fin.castAdd s t)) = y :=
              funext fun t => Fin.addCases_left t
            dsimp only [β]; rw [hfl1, hfl2]; simp only [Fin.addCases_right]; ring
          simp_rw [hβ_eval, ← Finset.sum_mul] at hsum_img
          exact le_trans (mul_le_mul_of_nonneg_left hqPad hb_pos.le) hsum_img
        -- Combine `Qstr (x', y') * (TK.card * TL.card) ≥ b * qMin^{2s}` with `Pstr (x', y') * (TK.card * TL.card) ≤ 1`:
        have hQ_ge : b * qMin ^ (2 * s) / ((TK.card : ℝ) * (TL.card : ℝ)) ≤ Qstr (x', y') := by
          have h1 : ∑ u ∈ TK, ∑ v ∈ TL, Qstr (u, v) = (TK.card : ℝ) * (TL.card : ℝ) * Qstr (x', y') := by
            rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hQ_const u hu v hv]
            simp [mul_assoc]
          rw [div_le_iff₀ (mul_pos hTK_pos hTL_pos)]
          linarith [hQ_sum, hβ_sum_ge]
        have hP_const : ∀ u ∈ TK, ∀ v ∈ TL, Pstr (u, v) = Pstr (x', y') := fun u hu v hv => by
          obtain ⟨π₁, hπ₁⟩ := exists_perm_of_countVec_eq x' u (Finset.mem_filter.mp hu).2.symm
          obtain ⟨π₂, hπ₂⟩ := exists_perm_of_countVec_eq y' v (Finset.mem_filter.mp hv).2.symm
          dsimp [Pstr]; rw [← hπ₁, ← hπ₂]
          congr 1
          · exact Equiv.prod_comp π₁ (fun t => p (x' t))
          · exact Equiv.prod_comp π₂ (fun t => p (y' t))
        have hP_le : Pstr (x', y') * ((TK.card : ℝ) * (TL.card : ℝ)) ≤ 1 := by
          have h1 : ∑ u ∈ TK, ∑ v ∈ TL, Pstr (u, v) = Pstr (x', y') * ((TK.card : ℝ) * (TL.card : ℝ)) := by
            rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hP_const u hu v hv]
            simp; ring
          rw [← h1]
          have htot : ∑ u : Fin N → Fin T.m, ∑ v : Fin N → Fin T.m, Pstr (u, v) = 1 := by
            dsimp [Pstr]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            have h1' : ∑ u : Fin N → Fin T.m, ∏ t : Fin N, p (u t) = 1 := by
              rw [← Fintype.prod_sum (fun (_ : Fin N) (i : Fin T.m) => p i)]
              exact Finset.prod_eq_one fun _ _ => hp_sum
            rw [h1', one_mul]
          rw [← htot]
          exact le_trans (Finset.sum_le_sum fun u _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Finset.univ) fun v _ _ => hPstr_nn (u, v))
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Finset.univ) fun u _ _ =>
              Finset.sum_nonneg fun v _ => hPstr_nn (u, v))
        have hR_ge : (1 / 2 : ℝ) * (b * qMin ^ (2 * s) / ((TK.card : ℝ) * (TL.card : ℝ))) ≤ Rstr (x', y') := by
          have h2 : 0 ≤ (1 / 2 : ℝ) * ((∏ t : Fin N, q (x' t)) * (∏ t : Fin N, q (y' t))) :=
            mul_nonneg (by norm_num) (mul_nonneg (Finset.prod_nonneg fun t _ => (hq_pos _).le)
              (Finset.prod_nonneg fun t _ => (hq_pos _).le))
          dsimp [Rstr]; linarith
        have hR_pos := hRstr_pos (x', y')
        rw [div_le_div_iff₀ hR_pos (mul_pos hb_pos (pow_pos hqMin_pos _))]
        have hmul := mul_le_mul_of_nonneg_left hR_ge (show (0 : ℝ) ≤ 2 by norm_num)
        have h1 : b * qMin ^ (2 * s) / ((TK.card : ℝ) * (TL.card : ℝ)) ≤ 2 * Rstr (x', y') := by linarith
        have h2 : Pstr (x', y') * (b * qMin ^ (2 * s)) ≤
            ((TK.card : ℝ) * (TL.card : ℝ))⁻¹ * (b * qMin ^ (2 * s)) := by
          have hP' : Pstr (x', y') ≤ ((TK.card : ℝ) * (TL.card : ℝ))⁻¹ := by
            rw [← one_div, le_div_iff₀ (mul_pos hTK_pos hTL_pos)]; exact hP_le
          exact mul_le_mul_of_nonneg_right hP' (mul_nonneg hb_pos.le (pow_nonneg hqMin_pos.le _))
        rw [inv_mul_eq_div] at h2
        exact le_trans h2 h1
      have hall_ratio : ∀ xy : (Fin N → Fin T.m) × (Fin N → Fin T.m),
          Pstr xy / Rstr xy ≤ 2 / qMin ^ (2 * N) := fun xy => by
        have hP1 : Pstr xy ≤ 1 := by
          dsimp [Pstr]
          have h1 : ∀ u : Fin N → Fin T.m, ∏ t : Fin N, p (u t) ≤ 1 := fun u => by
            calc ∏ t : Fin N, p (u t) ≤ ∏ _t : Fin N, (1 : ℝ) := by
                  gcongr
                  · exact fun t _ => hp_nn (u t)
                  · rw [← hp_sum]; exact Finset.single_le_sum (fun j _ => hp_nn j) (Finset.mem_univ _)
              _ = 1 := by simp
          exact mul_le_one₀ (h1 xy.1) (Finset.prod_nonneg fun t _ => hp_nn _) (h1 xy.2)
        have hqN : qMin ^ (2 * N) ≤ (∏ t : Fin N, q (xy.1 t)) * (∏ t : Fin N, q (xy.2 t)) := by
          rw [two_mul, pow_add]
          have hq1 : qMin ^ N ≤ ∏ t : Fin N, q (xy.1 t) := by
            calc qMin ^ N = ∏ _t : Fin N, qMin := by simp [Finset.prod_const]
              _ ≤ ∏ t : Fin N, q (xy.1 t) := by gcongr; exact hqMin_le _
          have hq2 : qMin ^ N ≤ ∏ t : Fin N, q (xy.2 t) := by
            calc qMin ^ N = ∏ _t : Fin N, qMin := by simp [Finset.prod_const]
              _ ≤ ∏ t : Fin N, q (xy.2 t) := by gcongr; exact hqMin_le _
          exact mul_le_mul hq1 hq2 (pow_nonneg hqMin_pos.le _) (Finset.prod_nonneg fun t _ => (hq_pos _).le)
        have hR_ge : (1 / 2 : ℝ) * qMin ^ (2 * N) ≤ Rstr xy := by
          dsimp [Rstr]; linarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (hQstr_nn xy)]
        rw [div_le_div_iff₀ (hRstr_pos xy) (pow_pos hqMin_pos _)]
        nlinarith [pow_pos hqMin_pos (2 * N)]
      -- Step E: Apply Fekete + `qRelEnt_classical_orthogonal` to `(r ⊗ r̄)^{⊗N}` and `ζN`!
      have hrbar_dm : IsDensityMatrix (conjMat r) :=
        ⟨conjMat_posSemidef hr.1, by rw [conjMat_trace, hr.2, star_one]⟩
      have hrrbar_dm : IsDensityMatrix (tensorBipartite r (conjMat r)) :=
        ⟨tensorBipartite_posSemidef hr.1 hrbar_dm.1, by rw [tensorBipartite_trace, hr.2, hrbar_dm.2, one_mul]⟩
      -- Reindex `bipartitePower N (tensorBipartite r (conjMat r))` to `∑ xy, (Pstr xy / Tr(PxyN xy)) • PxyN xy`:
      let eA_N : (Fin N → A × A) ≃ (Fin N → A) × (Fin N → A) := funProdEquiv A A N
      let eB_N : (Fin N → B × B) ≃ (Fin N → B) × (Fin N → B) := funProdEquiv B B N
      let targetN := ∑ xy : (Fin N → Fin T.m) × (Fin N → Fin T.m),
        (((Pstr xy / (PxyN xy).trace.re : ℝ) : ℂ) • PxyN xy)
      have htarget_eq : bipartitePower N (tensorBipartite r (conjMat r)) =
          targetN.submatrix (Prod.map eA_N eB_N) (Prod.map eA_N eB_N) := by
        have h1 := bipartitePower_eligible_decomp T.toEligibleTwirl hr hfix N
        have h2 := bipartitePower_eligible_decomp T.conj.toEligibleTwirl hrbar_dm (by
          have h := IsLUEligible.conj ⟨T, hfix⟩
          -- Direct computation of `T.conj.toEligibleTwirl.apply (conjMat r) = conjMat r`:
          have hc : T.conj.toEligibleTwirl.apply (conjMat r) = conjMat (T.toEligibleTwirl.apply r) := by
            unfold EligibleTwirl.apply LUEligibleTwirl.conj; dsimp only
            rw [conjMat_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [conjMat_smul]; congr 1
            rw [star_div₀, ← conjMat_trace, ← conjMat_trace, conjMat_mul]
          rw [hc, hfix]) N
        have hp_conj : (fun i => (T.conj.toEligibleTwirl.proj i * conjMat r).trace.re) = p := by
          funext i; dsimp [LUEligibleTwirl.conj, p]
          rw [← conjMat_mul, conjMat_trace, Complex.star_def, Complex.conj_re]
        rw [hp_conj] at h2
        have htb_eq : targetN = tensorBipartite (bipartitePower N r) (bipartitePower N (conjMat r)) := by
          rw [h1, h2]
          ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
          dsimp only [targetN, Pstr]
          simp only [Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          symm
          simp only [tensorBipartite, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          symm
          have hsp_c : sectorProj T.conj.toEligibleTwirl N y = conjMat (sectorProj T.toEligibleTwirl N y) := by
            unfold sectorProj; rw [bipartiteSeq_conjMat]; rfl
          have htr_c : (sectorProj T.conj.toEligibleTwirl N y).trace.re =
              (sectorProj T.toEligibleTwirl N y).trace.re := by
            rw [hsp_c, conjMat_trace, Complex.star_def, Complex.conj_re]
          rw [htr_c, hsp_c, hPxyN_tr (x, y)]
          simp only [PxyN, tensorBipartite, Matrix.of_apply]
          push_cast; ring
        rw [htb_eq]
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [bipartitePower, tensorBipartite, Matrix.submatrix_apply, Matrix.of_apply,
          Prod.map_apply, eA_N, eB_N, funProdEquiv, Equiv.coe_fn_mk, Finset.prod_mul_distrib]
      have htarget_dm : IsDensityMatrix targetN := by
        have h := bipartitePower_isDensityMatrix N hrrbar_dm
        rw [htarget_eq] at h
        have hback : targetN = (targetN.submatrix (Prod.map eA_N eB_N) (Prod.map eA_N eB_N)).submatrix
            (Prod.map eA_N.symm eB_N.symm) (Prod.map eA_N.symm eB_N.symm) := by
          ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.submatrix_apply]
        rw [hback]
        refine ⟨h.1.submatrix _, ?_⟩
        simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
        exact ((Equiv.prodCongr eA_N.symm eB_N.symm).sum_comp _).trans h.2
      have hsupp_N : suppIncluded targetN ζN := by
        -- `ζN ≥ (1/2) * (I/D^{2N}) > 0`, so `ζN` is strictly positive!
        intro v hv
        -- Every `PxyN xy` has `Rstr xy > 0`, and `∑ PxyN xy = 1`, so `ζN.mulVec v = 0 → v = 0`!
        have hsum0 : ∑ xy : (Fin N → Fin T.m) × (Fin N → Fin T.m),
            (Rstr xy / (PxyN xy).trace.re) * (star v ⬝ᵥ (PxyN xy).mulVec v).re = 0 := by
          have hc : star v ⬝ᵥ ζN.mulVec v = 0 := by rw [hv, dotProduct_zero]
          have hre := congrArg Complex.re hc
          dsimp only [ζN] at hre
          simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
            smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul, Complex.zero_re] at hre
          exact hre
        have hP_psd : ∀ xy, (PxyN xy).PosSemidef := fun xy => by
          rw [← hPxyN_idem xy]
          simpa [(hPxyN_herm xy).eq] using Matrix.posSemidef_conjTranspose_mul_self (PxyN xy)
        have hterm0 : ∀ xy, (star v ⬝ᵥ (PxyN xy).mulVec v).re = 0 := fun xy => by
          have hnn : ∀ xy' ∈ Finset.univ, 0 ≤ (Rstr xy' / (PxyN xy').trace.re) * (star v ⬝ᵥ (PxyN xy').mulVec v).re :=
            fun xy' _ => mul_nonneg (div_nonneg (hRstr_pos xy').le (hPxyN_tr_pos xy').le)
              (by simpa [RCLike.re_to_complex] using (hP_psd xy').re_dotProduct_nonneg v)
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 xy (Finset.mem_univ xy)
          exact (mul_eq_zero.mp h0).resolve_left (div_pos (hRstr_pos xy) (hPxyN_tr_pos xy)).ne'
        have hPxy_v : ∀ xy, (PxyN xy).mulVec v = 0 := fun xy =>
          posSemidef_mulVec_eq_zero_of_quad_eq_zero (hP_psd xy) (hterm0 xy)
        dsimp only [targetN]
        rw [Matrix.sum_mulVec]
        exact Finset.sum_eq_zero fun xy _ => by rw [Matrix.smul_mulVec, hPxy_v xy, smul_zero]
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by dsimp [N, Nn]; omega)
      have hER_le : (N : ℝ) * regRelEntEntang (tensorBipartite r (conjMat r)) ≤ qRelEnt targetN ζN := by
        have h1 := regRelEntEntang_le_div hrrbar_dm (show 0 < N by dsimp [N, Nn]; omega)
        have h2 : relEntEntang (bipartitePower N (tensorBipartite r (conjMat r))) = relEntEntang targetN := by
          rw [htarget_eq]; exact relEntEntang_submatrix_bipartite eA_N eB_N htarget_dm
        have h3 := relEntEntang_le_qRelEnt htarget_dm hζN_SEP hsupp_N
        rw [le_div_iff₀ hN_pos] at h1
        linarith
      have hqRel_eq := qRelEnt_classical_orthogonal PxyN hPxyN_herm hPxyN_idem hPxyN_orth hPxyN_tr_pos
        Pstr Rstr hPstr_nn (fun xy => (hRstr_pos xy).le) (fun xy _ => hRstr_pos xy)
      -- Bound the classical divergence sum by splitting into `typN × typN` and its complement!
      let typN : Finset (Fin N → Fin T.m) := Finset.univ.filter (fun u => countVec u ∈ typCounts p N)
      let typPairN : Finset ((Fin N → Fin T.m) × (Fin N → Fin T.m)) :=
        Finset.univ.filter (fun xy => countVec xy.1 ∈ typCounts p N ∧ countVec xy.2 ∈ typCounts p N)
      have hlog_bound : ∑ xy : (Fin N → Fin T.m) × (Fin N → Fin T.m),
          (if 0 < Pstr xy then Pstr xy * log2 (Pstr xy / Rstr xy) else 0) ≤
          -log2 b + 1 + 2 * (s : ℝ) * Cq +
          ((T.m : ℝ) / 2) * ((N : ℝ) ^ (-(1 / 3 : ℝ))) * (1 + 2 * (N : ℝ) * Cq) := by
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hlog_typ : log2 (2 / (b * qMin ^ (2 * s))) = -log2 b + 1 + 2 * (s : ℝ) * Cq := by
          unfold Cq log2
          rw [Real.log_div (by norm_num) (mul_pos hb_pos (pow_pos hqMin_pos _)).ne',
              Real.log_mul hb_pos.ne' (pow_pos hqMin_pos _).ne',
              Real.log_pow, Real.log_div one_ne_zero hqMin_pos.ne', Real.log_one, zero_sub]
          push_cast; field_simp [hlog2_pos.ne']; ring
        have hlog_all : log2 (2 / qMin ^ (2 * N)) = 1 + 2 * (N : ℝ) * Cq := by
          unfold Cq log2
          rw [Real.log_div (by norm_num) (pow_pos hqMin_pos _).ne',
              Real.log_pow, Real.log_div one_ne_zero hqMin_pos.ne', Real.log_one, zero_sub]
          push_cast; field_simp [hlog2_pos.ne']; ring
        have hsplit := (Finset.sum_filter_add_sum_filter_not
          (s := (Finset.univ : Finset ((Fin N → Fin T.m) × (Fin N → Fin T.m))))
          (p := fun xy => countVec xy.1 ∈ typCounts p N ∧ countVec xy.2 ∈ typCounts p N)
          (f := fun xy => if 0 < Pstr xy then Pstr xy * log2 (Pstr xy / Rstr xy) else 0)).symm
        rw [hsplit]
        have hpart1 : ∑ xy ∈ typPairN, (if 0 < Pstr xy then Pstr xy * log2 (Pstr xy / Rstr xy) else 0) ≤
            -log2 b + 1 + 2 * (s : ℝ) * Cq := by
          have hle1 : ∑ xy ∈ typPairN, (if 0 < Pstr xy then Pstr xy * log2 (Pstr xy / Rstr xy) else 0) ≤
              ∑ xy ∈ typPairN, Pstr xy * (-log2 b + 1 + 2 * (s : ℝ) * Cq) := by
            refine Finset.sum_le_sum fun xy hxy => ?_
            have ⟨hx', hy'⟩ := (Finset.mem_filter.mp hxy).2
            by_cases hP0 : 0 < Pstr xy
            · rw [if_pos hP0, ← hlog_typ]
              refine mul_le_mul_of_nonneg_left ?_ hP0.le
              unfold log2
              exact div_le_div_of_nonneg_right
                (Real.log_le_log (div_pos hP0 (hRstr_pos xy)) (htyp_ratio xy hx' hy')) hlog2_pos.le
            · rw [if_neg hP0]
              have hPeq0 : Pstr xy = 0 := le_antisymm (not_lt.mp hP0) (hPstr_nn xy)
              rw [hPeq0, zero_mul]
          refine le_trans hle1 ?_
          rw [← Finset.sum_mul]
          have hPsum_le1 : ∑ xy ∈ typPairN, Pstr xy ≤ 1 := by
            have htot : ∑ xy : (Fin N → Fin T.m) × (Fin N → Fin T.m), Pstr xy = 1 := by
              rw [Fintype.sum_prod_type]; dsimp [Pstr]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
              have h1' : ∑ u : Fin N → Fin T.m, ∏ t : Fin N, p (u t) = 1 := by
                rw [← Fintype.prod_sum (fun (_ : Fin N) (i : Fin T.m) => p i)]
                exact Finset.prod_eq_one fun _ _ => hp_sum
              rw [h1', one_mul]
            rw [← htot]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Finset.univ) fun xy _ _ => hPstr_nn xy
          have hcoeff_nn : 0 ≤ -log2 b + 1 + 2 * (s : ℝ) * Cq := by
            have hb_le1 : b ≤ 1 := by
              have h1 : b ≤ (Tn2 * σ).trace.re := by
                rw [← hsum_class]
                exact Finset.single_le_sum (fun kl _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hα_nn x y)
                  (Finset.mem_univ (k₀, l₀))
              have h2 : (Tn2 * σ).trace.re ≤ 1 := by
                have h1m : (1 - Tn2).PosSemidef := by
                  have h1mTn := (typProj_posSemidef_and_le_one T.toEligibleTwirl p n).2
                  have hrew : 1 - Tn2 = tensorBipartite (1 - Tn) 1 + tensorBipartite Tn (1 - conjMat Tn) := by
                    ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
                    simp only [Tn2, Matrix.sub_apply, Matrix.add_apply, tensorBipartite, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
                    by_cases ha1 : a₁ = c₁ <;> by_cases ha2 : a₂ = c₂ <;> by_cases hb1 : b₁ = d₁ <;> by_cases hb2 : b₂ = d₂ <;>
                      simp [ha1, ha2, hb1, hb2] <;> ring
                  rw [hrew]
                  refine (tensorBipartite_posSemidef h1mTn Matrix.PosSemidef.one).add
                    (tensorBipartite_posSemidef hTn_psd ?_)
                  have hcs : 1 - conjMat Tn = conjMat (1 - Tn) := by
                    ext p q; by_cases h : p = q <;> simp [conjMat, Matrix.one_apply, h]
                  rw [hcs]; exact conjMat_posSemidef h1mTn
                have hdiff_nn : 0 ≤ ((1 - Tn2) * σ).trace.re :=
                  trace_mul_re_nonneg_of_posSemidef h1m (posSemidef_of_mem_coneSEP hσ.1)
                rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hσ.2, Complex.sub_re, Complex.one_re] at hdiff_nn
                linarith
              linarith
            have hneg_log_nn : 0 ≤ -log2 b := by
              unfold log2; rw [← neg_div]
              exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hb_pos.le hb_le1)) hlog2_pos.le
            nlinarith [mul_nonneg (Nat.cast_nonneg s) hCq_nn]
          nlinarith
        have hpart2 : ∑ xy ∈ Finset.univ.filter (fun xy : (Fin N → Fin T.m) × (Fin N → Fin T.m) =>
              ¬(countVec xy.1 ∈ typCounts p N ∧ countVec xy.2 ∈ typCounts p N)),
              (if 0 < Pstr xy then Pstr xy * log2 (Pstr xy / Rstr xy) else 0) ≤
            ((T.m : ℝ) / 2) * ((N : ℝ) ^ (-(1 / 3 : ℝ))) * (1 + 2 * (N : ℝ) * Cq) := by
          have hle2 : ∑ xy ∈ Finset.univ.filter (fun xy : (Fin N → Fin T.m) × (Fin N → Fin T.m) =>
                ¬(countVec xy.1 ∈ typCounts p N ∧ countVec xy.2 ∈ typCounts p N)),
                (if 0 < Pstr xy then Pstr xy * log2 (Pstr xy / Rstr xy) else 0) ≤
              ∑ xy ∈ Finset.univ.filter (fun xy : (Fin N → Fin T.m) × (Fin N → Fin T.m) =>
                ¬(countVec xy.1 ∈ typCounts p N ∧ countVec xy.2 ∈ typCounts p N)),
                Pstr xy * (1 + 2 * (N : ℝ) * Cq) := by
            refine Finset.sum_le_sum fun xy _ => ?_
            by_cases hP0 : 0 < Pstr xy
            · rw [if_pos hP0, ← hlog_all]
              refine mul_le_mul_of_nonneg_left ?_ hP0.le
              unfold log2
              exact div_le_div_of_nonneg_right
                (Real.log_le_log (div_pos hP0 (hRstr_pos xy)) (hall_ratio xy)) hlog2_pos.le
            · rw [if_neg hP0]
              have hPeq0 : Pstr xy = 0 := le_antisymm (not_lt.mp hP0) (hPstr_nn xy)
              rw [hPeq0, zero_mul]
          refine le_trans hle2 ?_
          rw [← Finset.sum_mul]
          have htail2 : ∑ xy ∈ Finset.univ.filter (fun xy : (Fin N → Fin T.m) × (Fin N → Fin T.m) =>
                ¬(countVec xy.1 ∈ typCounts p N ∧ countVec xy.2 ∈ typCounts p N)), Pstr xy ≤
              ((T.m : ℝ) / 2) * ((N : ℝ) ^ (-(1 / 3 : ℝ))) := by
            have hchebN := chebyshev_typCounts_tail (show 1 ≤ N by dsimp [N, Nn]; omega) p hp_nn hp_sum
            have h1' : ∑ u : Fin N → Fin T.m, ∏ t : Fin N, p (u t) = 1 := by
              rw [← Fintype.prod_sum (fun (_ : Fin N) (i : Fin T.m) => p i)]
              exact Finset.prod_eq_one fun _ _ => hp_sum
            have hunion : ∀ xy ∈ Finset.univ.filter (fun xy : (Fin N → Fin T.m) × (Fin N → Fin T.m) =>
                ¬(countVec xy.1 ∈ typCounts p N ∧ countVec xy.2 ∈ typCounts p N)),
                Pstr xy ≤ (if countVec xy.1 ∉ typCounts p N then Pstr xy else 0) +
                          (if countVec xy.2 ∉ typCounts p N then Pstr xy else 0) := fun xy hxy => by
              have hnot := (Finset.mem_filter.mp hxy).2
              by_cases h1 : countVec xy.1 ∈ typCounts p N
              · have h2 : countVec xy.2 ∉ typCounts p N := fun h2 => hnot ⟨h1, h2⟩
                simp [h1, h2]
              · simp only [h1, not_false_eq_true, ↓reduceIte]
                split_ifs <;> linarith [hPstr_nn xy]
            calc ∑ xy ∈ Finset.univ.filter (fun xy : (Fin N → Fin T.m) × (Fin N → Fin T.m) =>
                    ¬(countVec xy.1 ∈ typCounts p N ∧ countVec xy.2 ∈ typCounts p N)), Pstr xy
                ≤ ∑ xy : (Fin N → Fin T.m) × (Fin N → Fin T.m),
                    ((if countVec xy.1 ∉ typCounts p N then Pstr xy else 0) +
                     (if countVec xy.2 ∉ typCounts p N then Pstr xy else 0)) :=
                    le_trans (Finset.sum_le_sum hunion)
                      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Finset.univ) fun xy _ _ =>
                        add_nonneg (by by_cases h1 : countVec xy.1 ∉ typCounts p N <;> simp [h1, hPstr_nn xy])
                          (by by_cases h2 : countVec xy.2 ∉ typCounts p N <;> simp [h2, hPstr_nn xy]))
              _ = (∑ u ∈ Finset.univ.filter (fun u : Fin N → Fin T.m => countVec u ∉ typCounts p N),
                    ∏ t : Fin N, p (u t)) +
                  (∑ v ∈ Finset.univ.filter (fun v : Fin N → Fin T.m => countVec v ∉ typCounts p N),
                    ∏ t : Fin N, p (v t)) := by
                    rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
                    congr 1
                    · rw [Finset.sum_filter]
                      refine Finset.sum_congr rfl fun u _ => ?_
                      by_cases hu : countVec u ∉ typCounts p N
                      · simp only [if_pos hu, Pstr]; rw [← Finset.mul_sum, h1', mul_one]
                      · simp [hu]
                    · rw [Finset.sum_comm, Finset.sum_filter]
                      refine Finset.sum_congr rfl fun v _ => ?_
                      by_cases hv : countVec v ∉ typCounts p N
                      · simp only [if_pos hv, Pstr]; rw [← Finset.sum_mul, h1', one_mul]
                      · simp [hv]
              _ ≤ ((T.m : ℝ) / 4) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
                  ((T.m : ℝ) / 4) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := add_le_add hchebN hchebN
              _ = ((T.m : ℝ) / 2) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
          exact mul_le_mul_of_nonneg_right htail2 (by linarith [mul_nonneg (Nat.cast_nonneg N) hCq_nn])
        linarith
      -- Finally, relate `-log2 b ≤ -log2 (Tn2 * σ).trace.re + 2 m log2 (n + 1)` and `n ≤ N`:
      have hlogb_le : -log2 b ≤ -log2 (Tn2 * σ).trace.re + 2 * (T.m : ℝ) * log2 ((n : ℝ) + 1) := by
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hle := Real.log_le_log (div_pos htrσ_pos (by positivity)) hkl_ge
        rw [Real.log_div htrσ_pos.ne' (by positivity), Real.log_pow] at hle
        unfold log2
        have h1 : (Real.log (Tn2 * σ).trace.re - ↑(2 * T.m) * Real.log ((n : ℝ) + 1)) / Real.log 2 ≤
            Real.log b / Real.log 2 := div_le_div_of_nonneg_right hle hlog2_pos.le
        push_cast at h1
        have h2 : -(Real.log (Tn2 * σ).trace.re / Real.log 2) + 2 * (T.m : ℝ) * (Real.log ((n : ℝ) + 1) / Real.log 2) =
            -((Real.log (Tn2 * σ).trace.re - 2 * (T.m : ℝ) * Real.log ((n : ℝ) + 1)) / Real.log 2) := by ring
        linarith
      have hn_le_N : (n : ℝ) * regRelEntEntang (tensorBipartite r (conjMat r)) ≤
          (N : ℝ) * regRelEntEntang (tensorBipartite r (conjMat r)) :=
        mul_le_mul_of_nonneg_right (by dsimp [N, Nn]; exact_mod_cast Nat.le_add_right n s)
          (regRelEntEntang_nonneg hrrbar_dm)
      dsimp only [E]
      linarith [hER_le, hqRel_eq, hlog_bound, hlogb_le, hn_le_N]
    -- Step F: Since `hSEP Tn2 = sSup { ⟨uv | Tn2 | uv⟩ }`, take a sequence of rank-1 product states
    -- `σ_k ∈ SEP` with `(Tn2 * σ_k).trace.re → hSEP Tn2` (in fact `> hSEP Tn2 - ε` for every `ε > 0`)!
    by_contra hlt; push_neg at hlt
    set gap : ℝ := (-log2 (hSEP Tn2)) - ((n : ℝ) * regRelEntEntang (tensorBipartite r (conjMat r)) - E n) with hgap_def
    have hgap_neg : gap < 0 := by linarith
    -- For `δ := hSEP Tn2 * (1 - 2 ^ (gap / 2)) > 0`, pick `u, v` unit vectors with `hSEP Tn2 - δ < ⟨uv | Tn2 | uv⟩`:
    have hrpow_lt1 : (2 : ℝ) ^ (gap / 2) < 1 := by
      rw [Real.rpow_def_of_pos two_pos]
      exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (Real.log_pos one_lt_two) (by linarith))
    have hlt_hsep : hSEP Tn2 * (2 : ℝ) ^ (gap / 2) < hSEP Tn2 := by
      nlinarith [hTn2_hsep_pos, hrpow_lt1]
    have hne_set : { x : ℝ | ∃ (u : (Fin n → A) × (Fin n → A) → ℂ) (v : (Fin n → B) × (Fin n → B) → ℂ),
        vecNormSq u = 1 ∧ vecNormSq v = 1 ∧ x = (star (prodVec u v) ⬝ᵥ Tn2.mulVec (prodVec u v)).re }.Nonempty := by
      let a₀ : (Fin n → A) × (Fin n → A) := (fun _ => Classical.arbitrary A, fun _ => Classical.arbitrary A)
      let b₀ : (Fin n → B) × (Fin n → B) := (fun _ => Classical.arbitrary B, fun _ => Classical.arbitrary B)
      refine ⟨_, Pi.single a₀ 1, Pi.single b₀ 1, ?_, ?_, rfl⟩
      · unfold vecNormSq; rw [Finset.sum_eq_single a₀]
        · simp only [Pi.single_eq_same, norm_one, one_pow]
        · intro a _ ha; simp only [Pi.single_eq_of_ne ha, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · unfold vecNormSq; rw [Finset.sum_eq_single b₀]
        · simp only [Pi.single_eq_same, norm_one, one_pow]
        · intro b _ hb; simp only [Pi.single_eq_of_ne hb, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    obtain ⟨x, ⟨u, v, hu, hv, rfl⟩, hx_gt⟩ := exists_lt_of_lt_csSup hne_set hlt_hsep
    let σuv := kron (outerProd u) (outerProd v)
    have hσuv_SEP : σuv ∈ SEP ((Fin n → A) × (Fin n → A)) ((Fin n → B) × (Fin n → B)) := by
      refine ⟨outerProd_prodVec_mem_coneSEP u v, ?_⟩
      rw [kron_trace, outerProd_trace, outerProd_trace, hu, hv, Complex.ofReal_one, one_mul]
    have htr_uv : (Tn2 * σuv).trace.re = (star (prodVec u v) ⬝ᵥ Tn2.mulVec (prodVec u v)).re := by
      dsimp [σuv]; rw [← outerProd_prodVec, trace_mul_outerProd]
    have htr_uv_pos : 0 < (Tn2 * σuv).trace.re := by
      rw [htr_uv]; exact lt_trans (mul_pos hTn2_hsep_pos (Real.rpow_pos_of_pos two_pos _)) hx_gt
    have hbound_uv := hfor_any_σ σuv hσuv_SEP htr_uv_pos
    have hlog_uv : -log2 (Tn2 * σuv).trace.re < -log2 (hSEP Tn2) - gap / 2 := by
      rw [htr_uv]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlt_log := Real.log_lt_log (mul_pos hTn2_hsep_pos (Real.rpow_pos_of_pos two_pos _)) hx_gt
      rw [Real.log_mul hTn2_hsep_pos.ne' (Real.rpow_pos_of_pos two_pos _).ne', Real.log_rpow two_pos] at hlt_log
      unfold log2
      have hdiv := div_lt_div_of_pos_right hlt_log hlog2_pos
      rw [add_div, mul_div_cancel_right₀ _ hlog2_pos.ne'] at hdiv
      linarith
    linarith

/-! ### Part 4: Main Theorem 1 (`thm:reflection`) -/

private lemma hSEP_tensorBipartite_comm {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂]
    (X : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (Y : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    hSEP (tensorBipartite X Y) = hSEP (tensorBipartite Y X) := by
  unfold hSEP
  refine congrArg sSup (Set.ext fun x => ?_)
  constructor <;>
  · rintro ⟨u, v, hu, hv, rfl⟩
    refine ⟨fun p => u (p.2, p.1), fun q => v (q.2, q.1), ?_, ?_, ?_⟩
    · unfold vecNormSq at hu ⊢; rw [← hu]
      exact (Equiv.prodComm _ _).sum_comp (fun p => ‖u p‖ ^ 2)
    · unfold vecNormSq at hv ⊢; rw [← hv]
      exact (Equiv.prodComm _ _).sum_comp (fun q => ‖v q‖ ^ 2)
    · congr 1
      simp only [dotProduct, Matrix.mulVec, prodVec, tensorBipartite, Matrix.of_apply, Pi.star_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun b₁ _ => ?_
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun d₁ _ => by ring

set_option maxHeartbeats 1200000 in
/-- **Theorem 1 (`thm:reflection`, Eq. (8))**:
For any LU-eligible states `r ∈ D(A₁B₁)` and `s ∈ D(A₂B₂)` and any joint density matrix
`z ∈ D(A₁A₂ : B₁B₂)` with marginals `marginal1 z = r` and `marginal2 z = s`,
`E_R^∞(z) ≥ c(r) + c(s) = (1/2) E_R^∞(r ⊗ r̄) + (1/2) E_R^∞(s ⊗ s̄)`. -/
theorem reflection_strong_superadditivity {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [DecidableEq A₁] [Nonempty A₁]
    [Fintype B₁] [DecidableEq B₁] [Nonempty B₁]
    [Fintype A₂] [DecidableEq A₂] [Nonempty A₂]
    [Fintype B₂] [DecidableEq B₂] [Nonempty B₂]
    {r : Matrix (A₁ × B₁) (A₁ × B₁) ℂ} {s : Matrix (A₂ × B₂) (A₂ × B₂) ℂ}
    {z : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ}
    (hz : IsDensityMatrix z) (hm1 : marginal1 z = r) (hm2 : marginal2 z = s)
    (hr_elig : IsLUEligible r) (hs_elig : IsLUEligible s) :
    conjPairRate r + conjPairRate s ≤ regRelEntEntang z := by
  have hr : IsDensityMatrix r := hm1 ▸ marginal1_isDensityMatrix hz
  have hs : IsDensityMatrix s := hm2 ▸ marginal2_isDensityMatrix hz
  rcases hr_elig with ⟨Tr, hTr⟩
  rcases hs_elig with ⟨Ts, hTs⟩
  let pr : Fin Tr.m → ℝ := fun i => (Tr.proj i * r).trace.re
  let ps : Fin Ts.m → ℝ := fun i => (Ts.proj i * s).trace.re
  obtain ⟨Er, hEr_tend, hEr_ev⟩ := sector_exponent_bound Tr hr hTr
  obtain ⟨Es, hEs_tend, hEs_ev⟩ := sector_exponent_bound Ts hs hTs
  -- Acceptance probability `v_n = Tr((T_n^(r) ⊗ T_n^(s)) z^{⊗n}) ≥ 1 - ((Tr.m + Ts.m)/4) n^{-1/3} → 1`:
  let vseq : ℕ → ℝ := fun n => 1 - (((Tr.m : ℝ) + (Ts.m : ℝ)) / 4) * (n : ℝ) ^ (-(1 / 3 : ℝ))
  have hvseq_tend : Tendsto vseq atTop (𝓝 1) := by
    have h := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (((Tr.m : ℝ) + (Ts.m : ℝ)) / 4)
    simpa [vseq] using tendsto_const_nhds.sub h
  have hlower_tend : Tendsto (fun n : ℕ =>
      vseq n * (conjPairRate r + conjPairRate s - (Er n / (n : ℝ) + Es n / (n : ℝ)) / 2) - 1 / (n : ℝ))
      atTop (𝓝 (conjPairRate r + conjPairRate s)) := by
    have h1 : Tendsto (fun n : ℕ => conjPairRate r + conjPairRate s - (Er n / (n : ℝ) + Es n / (n : ℝ)) / 2)
        atTop (𝓝 (conjPairRate r + conjPairRate s)) := by
      simpa using tendsto_const_nhds.sub ((hEr_tend.add hEs_tend).div_const 2)
    have h2 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (hvseq_tend.mul h1).sub h2
  refine le_of_tendsto_of_tendsto hlower_tend (regRelEntEntang_tendsto hz) ?_
  filter_upwards [eventually_ge_atTop 1, hEr_ev, hEs_ev,
    hvseq_tend.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn hEr_n hEs_n hv_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  -- Reindex `bipartitePower n z` from `(Fin n → A₁ × A₂) × (Fin n → B₁ × B₂)` to
  -- `((Fin n → A₁) × (Fin n → A₂)) × ((Fin n → B₁) × (Fin n → B₂))`:
  let eA := funProdEquiv A₁ A₂ n
  let eB := funProdEquiv B₁ B₂ n
  let zn : Matrix (((Fin n → A₁) × (Fin n → A₂)) × ((Fin n → B₁) × (Fin n → B₂)))
                  (((Fin n → A₁) × (Fin n → A₂)) × ((Fin n → B₁) × (Fin n → B₂))) ℂ :=
    (bipartitePower n z).submatrix (Prod.map eA.symm eB.symm) (Prod.map eA.symm eB.symm)
  have hzn_dm : IsDensityMatrix zn := by
    have h := bipartitePower_isDensityMatrix n hz
    refine ⟨h.1.submatrix _, ?_⟩
    simp only [Matrix.trace, Matrix.diag, zn, Matrix.submatrix_apply]
    exact ((Equiv.prodCongr eA.symm eB.symm).sum_comp _).trans h.2
  have hzn_ER : relEntEntang zn = relEntEntang (bipartitePower n z) :=
    relEntEntang_submatrix_bipartite eA.symm eB.symm (bipartitePower_isDensityMatrix n hz)
  have hm1_zn : marginal1 zn = bipartitePower n r := by
    rw [← hm1]
    ext ⟨a₁, b₁⟩ ⟨a₁', b₁'⟩
    simp only [marginal1, partialTraceRight, zn, bipartitePower, Matrix.of_apply, Matrix.submatrix_apply,
      regroupEquiv, Equiv.coe_fn_mk, Prod.map_apply, eA, eB, funProdEquiv, Equiv.coe_fn_symm_mk]
    calc ∑ p : (Fin n → A₂) × (Fin n → B₂),
          ∏ t : Fin n, z ((a₁ t, p.1 t), (b₁ t, p.2 t)) ((a₁' t, p.1 t), (b₁' t, p.2 t))
        = ∑ f : Fin n → A₂ × B₂,
          ∏ t : Fin n, z ((a₁ t, (f t).1), (b₁ t, (f t).2)) ((a₁' t, (f t).1), (b₁' t, (f t).2)) :=
            (funProdEquiv A₂ B₂ n).symm.sum_comp (fun f =>
              ∏ t : Fin n, z ((a₁ t, (f t).1), (b₁ t, (f t).2)) ((a₁' t, (f t).1), (b₁' t, (f t).2)))
      _ = ∏ t : Fin n, ∑ p : A₂ × B₂, z ((a₁ t, p.1), (b₁ t, p.2)) ((a₁' t, p.1), (b₁' t, p.2)) :=
            (Fintype.prod_sum (fun (t : Fin n) (p : A₂ × B₂) =>
              z ((a₁ t, p.1), (b₁ t, p.2)) ((a₁' t, p.1), (b₁' t, p.2)))).symm
  have hm2_zn : marginal2 zn = bipartitePower n s := by
    rw [← hm2]; exact (bipartitePower_marginal2_eq n z).symm
  let Trn := typProj Tr.toEligibleTwirl pr n
  let Tsn := typProj Ts.toEligibleTwirl ps n
  let Mn := tensorBipartite Trn Tsn
  have hTrn_pair := typProj_posSemidef_and_le_one Tr.toEligibleTwirl pr n
  have hTsn_pair := typProj_posSemidef_and_le_one Ts.toEligibleTwirl ps n
  have hMn_psd : Mn.PosSemidef := tensorBipartite_posSemidef hTrn_pair.1 hTsn_pair.1
  have h1mMn_psd : (1 - Mn).PosSemidef := by
    have hrew : 1 - Mn = tensorBipartite (1 - Trn) 1 + tensorBipartite Trn (1 - Tsn) := by
      ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
      simp only [Mn, Matrix.sub_apply, Matrix.add_apply, tensorBipartite, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases ha1 : a₁ = c₁ <;> by_cases ha2 : a₂ = c₂ <;> by_cases hb1 : b₁ = d₁ <;> by_cases hb2 : b₂ = d₂ <;>
        simp [ha1, ha2, hb1, hb2] <;> ring
    rw [hrew]
    exact (tensorBipartite_posSemidef hTrn_pair.2 Matrix.PosSemidef.one).add
      (tensorBipartite_posSemidef hTrn_pair.1 hTsn_pair.2)
  -- Operator union bound: `(Mn * zn).trace.re ≥ (Trn * r^{⊗n}).trace.re + (Tsn * s^{⊗n}).trace.re - 1 ≥ vseq n`!
  have hvn_ge : vseq n ≤ (Mn * zn).trace.re := by
    have hU : (tensorBipartite (1 - Trn) 1 + tensorBipartite 1 (1 - Tsn) - (1 - Mn)).PosSemidef := by
      have hrew : tensorBipartite (1 - Trn) 1 + tensorBipartite 1 (1 - Tsn) - (1 - Mn) =
          tensorBipartite (1 - Trn) (1 - Tsn) := by
        ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
        simp only [Mn, Matrix.sub_apply, Matrix.add_apply, tensorBipartite, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
        by_cases ha1 : a₁ = c₁ <;> by_cases ha2 : a₂ = c₂ <;> by_cases hb1 : b₁ = d₁ <;> by_cases hb2 : b₂ = d₂ <;>
          simp [ha1, ha2, hb1, hb2] <;> ring
      rw [hrew]; exact tensorBipartite_posSemidef hTrn_pair.2 hTsn_pair.2
    -- `Tr((tensorBipartite (1 - Trn) 1) * zn) = 1 - Tr(Trn * r^{⊗n})` and similarly for `s`:
    have htr1 : (tensorBipartite Trn (1 : Matrix ((Fin n → A₂) × (Fin n → B₂)) ((Fin n → A₂) × (Fin n → B₂)) ℂ) * zn).trace =
        (Trn * bipartitePower n r).trace := by
      rw [← hm1_zn]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorBipartite, Matrix.of_apply,
        Matrix.one_apply, marginal1, partialTraceRight, Matrix.submatrix_apply, regroupEquiv,
        Equiv.coe_fn_mk, Fintype.sum_prod_type]
      calc ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, ∑ c₁, ∑ c₂, ∑ d₁, ∑ d₂,
            (Trn (a₁, b₁) (c₁, d₁) * if (a₂, b₂) = (c₂, d₂) then 1 else 0) * zn ((c₁, c₂), (d₁, d₂)) ((a₁, a₂), (b₁, b₂))
          = ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, ∑ c₁, ∑ d₁,
              Trn (a₁, b₁) (c₁, d₁) * zn ((c₁, a₂), (d₁, b₂)) ((a₁, a₂), (b₁, b₂)) := by
              refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
                Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ =>
                Finset.sum_congr rfl fun c₁ _ => ?_
              rw [Finset.sum_eq_single a₂]
              · refine Finset.sum_congr rfl fun d₁ _ => ?_
                rw [Finset.sum_eq_single b₂] <;> simp +contextual [Ne.symm]
              · intro c₂ _ hc₂; refine Finset.sum_eq_zero fun d₁ _ => Finset.sum_eq_zero fun d₂ _ => by
                  simp [Prod.mk.injEq, Ne.symm hc₂]
              · intro hm; exact absurd (Finset.mem_univ _) hm
        _ = ∑ a₁, ∑ b₁, ∑ c₁, ∑ d₁,
              Trn (a₁, b₁) (c₁, d₁) * ∑ a₂, ∑ b₂, zn ((c₁, a₂), (d₁, b₂)) ((a₁, a₂), (b₁, b₂)) := by
              refine Finset.sum_congr rfl fun a₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b₁ _ => ?_
              trans (∑ a₂, ∑ c₁, ∑ b₂, ∑ d₁, Trn (a₁, b₁) (c₁, d₁) * zn ((c₁, a₂), (d₁, b₂)) ((a₁, a₂), (b₁, b₂)))
              · refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c₁ _ => ?_
                trans (∑ a₂, ∑ d₁, ∑ b₂, Trn (a₁, b₁) (c₁, d₁) * zn ((c₁, a₂), (d₁, b₂)) ((a₁, a₂), (b₁, b₂)))
                · refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun d₁ _ => by simp only [Finset.mul_sum]
    have htr2 : (tensorBipartite (1 : Matrix ((Fin n → A₁) × (Fin n → B₁)) ((Fin n → A₁) × (Fin n → B₁)) ℂ) Tsn * zn).trace =
        (Tsn * bipartitePower n s).trace := by
      rw [← hm2_zn]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorBipartite, Matrix.of_apply,
        Matrix.one_apply, marginal2, partialTraceLeft, Matrix.submatrix_apply, regroupEquiv,
        Equiv.coe_fn_mk, Fintype.sum_prod_type]
      calc ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, ∑ c₁, ∑ c₂, ∑ d₁, ∑ d₂,
            ((if (a₁, b₁) = (c₁, d₁) then 1 else 0) * Tsn (a₂, b₂) (c₂, d₂)) * zn ((c₁, c₂), (d₁, d₂)) ((a₁, a₂), (b₁, b₂))
          = ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, ∑ c₂, ∑ d₂,
              Tsn (a₂, b₂) (c₂, d₂) * zn ((a₁, c₂), (b₁, d₂)) ((a₁, a₂), (b₁, b₂)) := by
              refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
                Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
              rw [Finset.sum_eq_single a₁]
              · refine Finset.sum_congr rfl fun c₂ _ => ?_
                rw [Finset.sum_eq_single b₁]
                · refine Finset.sum_congr rfl fun d₂ _ => by simp
                · intro d₁ _ hd₁; refine Finset.sum_eq_zero fun d₂ _ => by simp [Prod.mk.injEq, Ne.symm hd₁]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro c₁ _ hc₁; refine Finset.sum_eq_zero fun c₂ _ => Finset.sum_eq_zero fun d₁ _ =>
                  Finset.sum_eq_zero fun d₂ _ => by simp [Prod.mk.injEq, Ne.symm hc₁]
              · intro hm; exact absurd (Finset.mem_univ _) hm
        _ = ∑ a₂, ∑ b₂, ∑ c₂, ∑ d₂,
              Tsn (a₂, b₂) (c₂, d₂) * ∑ a₁, ∑ b₁, zn ((a₁, c₂), (b₁, d₂)) ((a₁, a₂), (b₁, b₂)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a₂ _ => ?_
              trans (∑ a₁, ∑ b₂, ∑ b₁, ∑ c₂, ∑ d₂, Tsn (a₂, b₂) (c₂, d₂) * zn ((a₁, c₂), (b₁, d₂)) ((a₁, a₂), (b₁, b₂)))
              · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b₂ _ => ?_
                trans (∑ a₁, ∑ c₂, ∑ b₁, ∑ d₂, Tsn (a₂, b₂) (c₂, d₂) * zn ((a₁, c₂), (b₁, d₂)) ((a₁, a₂), (b₁, b₂)))
                · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun c₂ _ => ?_
                  trans (∑ a₁, ∑ d₂, ∑ b₁, Tsn (a₂, b₂) (c₂, d₂) * zn ((a₁, c₂), (b₁, d₂)) ((a₁, a₂), (b₁, b₂)))
                  · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
                  · rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun d₂ _ => by simp only [Finset.mul_sum]
    have hU_tr_nn : 0 ≤ ((tensorBipartite (1 - Trn) 1 + tensorBipartite 1 (1 - Tsn) - (1 - Mn)) * zn).trace.re :=
      trace_mul_re_nonneg_of_posSemidef hU hzn_dm.1
    have h1m1 : tensorBipartite (1 - Trn) (1 : Matrix ((Fin n → A₂) × (Fin n → B₂)) ((Fin n → A₂) × (Fin n → B₂)) ℂ) =
        1 - tensorBipartite Trn 1 := by
      ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
      simp only [Matrix.sub_apply, tensorBipartite, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases ha1 : a₁ = c₁ <;> by_cases ha2 : a₂ = c₂ <;> by_cases hb1 : b₁ = d₁ <;> by_cases hb2 : b₂ = d₂ <;>
        simp [ha1, ha2, hb1, hb2]
    have h1m2 : tensorBipartite (1 : Matrix ((Fin n → A₁) × (Fin n → B₁)) ((Fin n → A₁) × (Fin n → B₁)) ℂ) (1 - Tsn) =
        1 - tensorBipartite 1 Tsn := by
      ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
      simp only [Matrix.sub_apply, tensorBipartite, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases ha1 : a₁ = c₁ <;> by_cases ha2 : a₂ = c₂ <;> by_cases hb1 : b₁ = d₁ <;> by_cases hb2 : b₂ = d₂ <;>
        simp [ha1, ha2, hb1, hb2]
    rw [h1m1, h1m2, Matrix.sub_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.one_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, hzn_dm.2, htr1, htr2, Complex.sub_re, Complex.add_re, Complex.sub_re,
      Complex.sub_re, Complex.sub_re, Complex.one_re] at hU_tr_nn
    have hcr := trace_typProj_bipartitePower_ge Tr.toEligibleTwirl hr hTr hn
    have hcs := trace_typProj_bipartitePower_ge Ts.toEligibleTwirl hs hTs hn
    dsimp [vseq]; linarith
  -- Now bound `qRelEnt zn σ` for EVERY `σ ∈ SEP` with `suppIncluded zn σ` using Lemma 1 + binary DPI!
  rw [← hzn_ER, le_div_iff₀ hn_pos]
  refine le_relEntEntang_of_forall fun σ hσ hsupp => ?_
  have hσ_dm := isDensityMatrix_of_mem_SEP hσ
  have hvn_pos : 0 < (Mn * zn).trace.re := lt_of_lt_of_le hv_pos hvn_ge
  have hvn_le1 : (Mn * zn).trace.re ≤ 1 := by
    have h1 : 0 ≤ ((1 - Mn) * zn).trace.re := trace_mul_re_nonneg_of_posSemidef h1mMn_psd hzn_dm.1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hzn_dm.2, Complex.sub_re, Complex.one_re] at h1
    linarith
  have hwn_le_hsep : (Mn * σ).trace.re ≤ hSEP Mn := trace_mul_le_hSEP Mn hσ
  -- Lemma 1 (Reflection inequality) gives `hSEP Mn ^ 2 ≤ hSEP (Trn ⊗ T̄rn) * hSEP (T̄sn ⊗ Tsn)`:
  have hrefl := reflection_inequality Trn Tsn hTrn_pair.1 hTsn_pair.1
  rw [hSEP_tensorBipartite_comm (conjMat Tsn) Tsn] at hrefl
  -- Binary DPI on `(zn, σ, Mn)`:
  have hq0 : 0 < (Mn * zn).trace.re → 0 < (Mn * σ).trace.re := fun hpos => by
    have hwn_nn : 0 ≤ (Mn * σ).trace.re := trace_mul_re_nonneg_of_posSemidef hMn_psd hσ_dm.1
    by_contra hle0
    have h0 : (Mn * σ).trace.re = 0 := le_antisymm (not_lt.mp hle0) hwn_nn
    have hMn_zn0 : (Mn * zn).trace.re = 0 :=
      trace_mul_eq_zero_of_suppIncluded hMn_psd hσ_dm.1 hsupp h0
    linarith
  have hq1 : 0 < 1 - (Mn * zn).trace.re → 0 < 1 - (Mn * σ).trace.re := fun hpos => by
    have h1m_nn : 0 ≤ ((1 - Mn) * σ).trace.re := trace_mul_re_nonneg_of_posSemidef h1mMn_psd hσ_dm.1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hσ.2, Complex.sub_re, Complex.one_re] at h1m_nn
    by_contra hle0
    have h0 : ((1 - Mn) * σ).trace.re = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hσ.2, Complex.sub_re, Complex.one_re]
      linarith
    have h1m_zn0 : ((1 - Mn) * zn).trace.re = 0 :=
      trace_mul_eq_zero_of_suppIncluded h1mMn_psd hσ_dm.1 hsupp h0
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hzn_dm.2, Complex.sub_re, Complex.one_re] at h1m_zn0
    linarith
  have hwn_pos : 0 < (Mn * σ).trace.re := hq0 hvn_pos
  have hwn_le1 : (Mn * σ).trace.re ≤ 1 := by
    have h1 : 0 ≤ ((1 - Mn) * σ).trace.re := trace_mul_re_nonneg_of_posSemidef h1mMn_psd hσ_dm.1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hσ.2, Complex.sub_re, Complex.one_re] at h1
    linarith
  have hdpi := qRelEnt_binary_measurement_le hzn_dm hσ_dm hsupp hMn_psd h1mMn_psd hq0 hq1
  have hbin := binRelEnt_ge_neg_mul_log2_sub_one hvn_pos hvn_le1 hwn_pos hwn_le1
    (fun h1 => by by_contra hne; have hlt : (Mn * zn).trace.re < 1 := lt_of_le_of_ne hvn_le1 hne
                  have := hq1 (by linarith); linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hneg_log_wn : (n : ℝ) * (conjPairRate r + conjPairRate s) - (Er n + Es n) / 2 ≤
      -log2 (Mn * σ).trace.re := by
    have h1 : log2 ((Mn * σ).trace.re) ≤ log2 (hSEP Mn) := by
      unfold log2; exact div_le_div_of_nonneg_right (Real.log_le_log hwn_pos hwn_le_hsep) hlog2_pos.le
    have h2 : 2 * log2 (hSEP Mn) ≤ log2 (hSEP (tensorBipartite Trn (conjMat Trn))) +
        log2 (hSEP (tensorBipartite Tsn (conjMat Tsn))) := by
      have hM_pos : 0 < hSEP Mn := lt_of_lt_of_le hwn_pos hwn_le_hsep
      have hlog := Real.log_le_log (sq_pos_of_pos hM_pos) hrefl
      rw [Real.log_pow, Real.log_mul hEr_n.1.ne' hEs_n.1.ne'] at hlog
      unfold log2
      have hdiv := div_le_div_of_nonneg_right hlog hlog2_pos.le
      rw [add_div] at hdiv; push_cast at hdiv
      linarith [show (2 * Real.log (hSEP Mn)) / Real.log 2 = 2 * (Real.log (hSEP Mn) / Real.log 2) by ring]
    unfold conjPairRate
    linarith [hEr_n.2, hEs_n.2]
  have hneg_log_nn : 0 ≤ -log2 (Mn * σ).trace.re := by
    unfold log2; rw [← neg_div]
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hwn_pos.le hwn_le1)) hlog2_pos.le
  have hmul1 : vseq n * ((n : ℝ) * (conjPairRate r + conjPairRate s) - (Er n + Es n) / 2) ≤
      (Mn * zn).trace.re * (-log2 (Mn * σ).trace.re) :=
    le_trans (mul_le_mul_of_nonneg_left hneg_log_wn hv_pos.le)
      (mul_le_mul_of_nonneg_right hvn_ge hneg_log_nn)
  have hrew : (vseq n * (conjPairRate r + conjPairRate s - (Er n / (n : ℝ) + Es n / (n : ℝ)) / 2) - 1 / (n : ℝ)) * (n : ℝ) =
      vseq n * ((n : ℝ) * (conjPairRate r + conjPairRate s) - (Er n + Es n) / 2) - 1 := by
    field_simp [hn_pos.ne']
  rw [hrew]
  linarith [hdpi, hbin, hmul1]

/-- **Theorem 1 (Cross-state additivity equivalence)**:
Full cross-state additivity `E_R^∞(r ⊗ s) = E_R^∞(r) + E_R^∞(s)` holds across all LU-eligible
states if and only if `c(r) = E_R^∞(r)` for every LU-eligible state `r`. -/
theorem reflection_cross_additivity_iff :
    (∀ (A₁ B₁ A₂ B₂ : Type) [Fintype A₁] [DecidableEq A₁] [Nonempty A₁]
        [Fintype B₁] [DecidableEq B₁] [Nonempty B₁]
        [Fintype A₂] [DecidableEq A₂] [Nonempty A₂]
        [Fintype B₂] [DecidableEq B₂] [Nonempty B₂]
        (r : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (s : Matrix (A₂ × B₂) (A₂ × B₂) ℂ),
        IsDensityMatrix r → IsDensityMatrix s → IsLUEligible r → IsLUEligible s →
        regRelEntEntang (tensorBipartite r s) = regRelEntEntang r + regRelEntEntang s) ↔
    (∀ (A B : Type) [Fintype A] [DecidableEq A] [Nonempty A]
        [Fintype B] [DecidableEq B] [Nonempty B]
        (r : Matrix (A × B) (A × B) ℂ),
        IsDensityMatrix r → IsLUEligible r → conjPairRate r = regRelEntEntang r) := by
  constructor
  · intro hadd A B _ _ _ _ _ _ r hr hrelig
    have hrbar : IsDensityMatrix (conjMat r) :=
      ⟨conjMat_posSemidef hr.1, by rw [conjMat_trace, hr.2, star_one]⟩
    have h := hadd A B A B r (conjMat r) hr hrbar hrelig hrelig.conj
    unfold conjPairRate
    rw [h, regRelEntEntang_conjMat hr]; ring
  · intro hcr A₁ B₁ A₂ B₂ _ _ _ _ _ _ _ _ _ _ _ _ r s hr hs hrelig hselig
    have hz : IsDensityMatrix (tensorBipartite r s) :=
      ⟨tensorBipartite_posSemidef hr.1 hs.1, by rw [tensorBipartite_trace, hr.2, hs.2, one_mul]⟩
    have hm1 : marginal1 (tensorBipartite r s) = r := by
      ext ⟨a₁, b₁⟩ ⟨a₁', b₁'⟩
      simp only [marginal1, partialTraceRight, tensorBipartite, Matrix.of_apply, Matrix.submatrix_apply,
        regroupEquiv, Equiv.coe_fn_mk, ← Finset.mul_sum]
      have htr : ∑ p : A₂ × B₂, s p p = 1 := hs.2
      rw [htr, mul_one]
    have hm2 : marginal2 (tensorBipartite r s) = s := by
      ext ⟨a₂, b₂⟩ ⟨a₂', b₂'⟩
      simp only [marginal2, partialTraceLeft, tensorBipartite, Matrix.of_apply, Matrix.submatrix_apply,
        regroupEquiv, Equiv.coe_fn_mk, ← Finset.sum_mul]
      have htr : ∑ p : A₁ × B₁, r p p = 1 := hr.2
      rw [htr, one_mul]
    have hlow := reflection_strong_superadditivity hz hm1 hm2 hrelig hselig
    rw [hcr A₁ B₁ r hr hrelig, hcr A₂ B₂ s hs hselig] at hlow
    exact le_antisymm (regRelEntEntang_subadd hr hs) hlow

/-- **Theorem 1 (LU-self-conjugate strong superadditivity & cross-state additivity)**:
Whenever `r` and `s` are LU-eligible and each is locally unitarily equivalent to its complex
conjugate (`r̄ ≅_LU r` and `s̄ ≅_LU s`), every joint state `z` with marginals `r, s` satisfies
`E_R^∞(z) ≥ E_R^∞(r) + E_R^∞(s)` and `E_R^∞(r ⊗ s) = E_R^∞(r) + E_R^∞(s)`. -/
theorem reflection_LU_self_conj_ssa {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [DecidableEq A₁] [Nonempty A₁]
    [Fintype B₁] [DecidableEq B₁] [Nonempty B₁]
    [Fintype A₂] [DecidableEq A₂] [Nonempty A₂]
    [Fintype B₂] [DecidableEq B₂] [Nonempty B₂]
    {r : Matrix (A₁ × B₁) (A₁ × B₁) ℂ} {s : Matrix (A₂ × B₂) (A₂ × B₂) ℂ}
    {z : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ}
    (hz : IsDensityMatrix z) (hm1 : marginal1 z = r) (hm2 : marginal2 z = s)
    (hr_elig : IsLUEligible r) (hs_elig : IsLUEligible s)
    (UA₁ : Matrix A₁ A₁ ℂ) (UB₁ : Matrix B₁ B₁ ℂ) (hUA₁ : UA₁ᴴ * UA₁ = 1) (hUB₁ : UB₁ᴴ * UB₁ = 1)
    (hr_conj : kron UA₁ UB₁ * r * (kron UA₁ UB₁)ᴴ = conjMat r)
    (UA₂ : Matrix A₂ A₂ ℂ) (UB₂ : Matrix B₂ B₂ ℂ) (hUA₂ : UA₂ᴴ * UA₂ = 1) (hUB₂ : UB₂ᴴ * UB₂ = 1)
    (hs_conj : kron UA₂ UB₂ * s * (kron UA₂ UB₂)ᴴ = conjMat s) :
    regRelEntEntang r + regRelEntEntang s ≤ regRelEntEntang z ∧
    regRelEntEntang (tensorBipartite r s) = regRelEntEntang r + regRelEntEntang s := by
  have hr : IsDensityMatrix r := hm1 ▸ marginal1_isDensityMatrix hz
  have hs : IsDensityMatrix s := hm2 ▸ marginal2_isDensityMatrix hz
  have hcr := conjPairRate_eq_of_LU_conj hr UA₁ UB₁ hUA₁ hUB₁ hr_conj
  have hcs := conjPairRate_eq_of_LU_conj hs UA₂ UB₂ hUA₂ hUB₂ hs_conj
  have hssa := reflection_strong_superadditivity hz hm1 hm2 hr_elig hs_elig
  rw [hcr, hcs] at hssa
  refine ⟨hssa, ?_⟩
  have hprod : IsDensityMatrix (tensorBipartite r s) :=
    ⟨tensorBipartite_posSemidef hr.1 hs.1, by rw [tensorBipartite_trace, hr.2, hs.2, one_mul]⟩
  have hm1' : marginal1 (tensorBipartite r s) = r := by
    ext ⟨a₁, b₁⟩ ⟨a₁', b₁'⟩
    simp only [marginal1, partialTraceRight, tensorBipartite, Matrix.of_apply, Matrix.submatrix_apply,
      regroupEquiv, Equiv.coe_fn_mk, ← Finset.mul_sum]
    have htr : ∑ p : A₂ × B₂, s p p = 1 := hs.2
    rw [htr, mul_one]
  have hm2' : marginal2 (tensorBipartite r s) = s := by
    ext ⟨a₂, b₂⟩ ⟨a₂', b₂'⟩
    simp only [marginal2, partialTraceLeft, tensorBipartite, Matrix.of_apply, Matrix.submatrix_apply,
      regroupEquiv, Equiv.coe_fn_mk, ← Finset.sum_mul]
    have htr : ∑ p : A₁ × B₁, r p p = 1 := hr.2
    rw [htr, one_mul]
  have hlow := reflection_strong_superadditivity hprod hm1' hm2' hr_elig hs_elig
  rw [hcr, hcs] at hlow
  exact le_antisymm (regRelEntEntang_subadd hr hs) hlow

end ReflectionTheorem

end InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
