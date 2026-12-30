import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.RelativeEntropyBasics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Effros Variational Formula and Joint Convexity of `qRelEnt`

Self-contained Lean 4 proofs of:
- `IsStrictlyPos`, `posSemidef_add_smul_one_strictlyPos`, `isStrictlyPos_add`
- `qRelEnt_add_smul_one_tendsto`: continuity of `δ ↦ D(ρ ‖ σ + δ I)` as `δ → 0+`
- `harmonicTerm_le_variational` & `harmonicTerm_eq_attained`: Effros (2009) variational formula
- `qRelEnt_add_le`: subadditivity `D(ρ₁ + ρ₂ ‖ σ₁ + σ₂) ≤ D(ρ₁ ‖ σ₁) + D(ρ₂ ‖ σ₂)`
- `qRelEnt_smul_both` & `qRelEnt_convex_sum`: positive homogeneity & full joint convexity
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology MeasureTheory intervalIntegral

namespace InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

open InfoTheory

section Helpers

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

lemma tendsto_sum_finset {α β : Type*} {l : Filter α} {s : Finset β}
    {f : β → α → ℝ} {a : β → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuousOn_sum_finset {β : Type*} {s : Finset β} {S : Set ℝ}
    {f : β → ℝ → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma intervalIntegrable_sum_finset {β : Type*} {s : Finset β} {a b : ℝ}
    {f : β → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    simp_rw [Finset.sum_insert hc]
    exact (hf c (Finset.mem_insert_self c s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_sum_finset {β : Type*} {s : Finset β} {a b : ℝ}
    {f : β → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    simp_rw [Finset.sum_insert hc]
    have hc_int := hf c (Finset.mem_insert_self c s)
    have hs_int := intervalIntegrable_sum_finset fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add hc_int hs_int,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma dotProduct_mulVec_conjTranspose (A : Matrix J I ℂ) (u : J → ℂ) (v : I → ℂ) :
    star u ⬝ᵥ A.mulVec v = star (Aᴴ.mulVec u) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma eigenvec_mulVec {M : Matrix I I ℂ} (hM : M.IsHermitian) (j : I) :
    M.mulVec (fun k => (hM.eigenvectorUnitary : Matrix I I ℂ) k j) =
      (hM.eigenvalues j : ℂ) • (fun k => (hM.eigenvectorUnitary : Matrix I I ℂ) k j) := by
  let U : Matrix I I ℂ := hM.eigenvectorUnitary
  let u : I → ℂ := fun k => U k j
  have hU'u : Uᴴ.mulVec u = Pi.single j 1 := by
    ext k
    have h := congrFun (congrFun (eigenvectorUnitary_mul_left hM) k) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply, U, u]
    rw [eq_comm]; exact h.symm
  have hspec := spectral_decomp_mat hM
  conv_lhs => arg 1; rw [hspec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change U.mulVec ((Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))).mulVec (Uᴴ.mulVec u)) = _
  rw [hU'u]
  ext k
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, u, U, mul_comm]

lemma eigenvec_norm_one {M : Matrix I I ℂ} (hM : M.IsHermitian) (j : I) :
    star (fun k => (hM.eigenvectorUnitary : Matrix I I ℂ) k j) ⬝ᵥ
      (fun k => (hM.eigenvectorUnitary : Matrix I I ℂ) k j) = 1 := by
  have h := congrFun (congrFun (eigenvectorUnitary_mul_left hM) j) j
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using h

lemma posSemidef_quad_eq_spectral {M : Matrix I I ℂ} (hM : M.IsHermitian) (v : I → ℂ) :
    let w := (hM.eigenvectorUnitary : Matrix I I ℂ)ᴴ.mulVec v
    (star v ⬝ᵥ M.mulVec v).re = ∑ j : I, hM.eigenvalues j * ‖w j‖ ^ 2 := by
  intro w
  let V : Matrix I I ℂ := hM.eigenvectorUnitary
  have h1 : star v ⬝ᵥ M.mulVec v = ∑ j : I, (hM.eigenvalues j : ℂ) * ((‖w j‖ ^ 2 : ℝ) : ℂ) := by
    have hspec := spectral_decomp_mat hM
    conv_lhs => arg 2; arg 1; rw [hspec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_conjTranspose]
    change star w ⬝ᵥ (Matrix.diagonal (fun j => (hM.eigenvalues j : ℂ))).mulVec w = _
    simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.star_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, ← mul_assoc, mul_comm ((starRingEnd ℂ) (w j)), mul_assoc,
      mul_comm ((starRingEnd ℂ) (w j)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => by rw [← Complex.ofReal_mul, Complex.ofReal_re]

lemma posSemidef_mulVec_eq_zero_of_quad_eq_zero {M : Matrix I I ℂ}
    (hM : M.PosSemidef) {v : I → ℂ} (hv : (star v ⬝ᵥ M.mulVec v).re = 0) :
    M.mulVec v = 0 := by
  have hH := hM.isHermitian
  let V : Matrix I I ℂ := hH.eigenvectorUnitary
  let w : I → ℂ := Vᴴ.mulVec v
  have hsum : ∑ j : I, hH.eigenvalues j * ‖w j‖ ^ 2 = 0 := by
    rw [← posSemidef_quad_eq_spectral hH v]; exact hv
  have hdw : (Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ))).mulVec w = 0 := by
    ext j
    have hj0 : hH.eigenvalues j * ‖w j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (hM.eigenvalues_nonneg k) (sq_nonneg _)).mp hsum j (Finset.mem_univ j)
    simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
    rcases mul_eq_zero.mp hj0 with h0 | hw0
    · simp [h0]
    · have : w j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw0)
      simp [this]
  conv_lhs => arg 1; rw [spectral_decomp_mat hH]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change V.mulVec ((Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ))).mulVec w) = 0
  rw [hdw, Matrix.mulVec_zero]

end Helpers

section RelativeEntropyConvexity

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Strict positivity of a Hermitian matrix (all eigenvalues strictly positive). -/
def IsStrictlyPos (σ : Matrix I I ℂ) : Prop :=
  ∃ hσ : σ.PosSemidef, ∀ j : I, 0 < hσ.isHermitian.eigenvalues j

lemma IsStrictlyPos.posSemidef {σ : Matrix I I ℂ} (h : IsStrictlyPos σ) : σ.PosSemidef := h.1

lemma IsStrictlyPos.isHermitian {σ : Matrix I I ℂ} (h : IsStrictlyPos σ) : σ.IsHermitian :=
  h.1.isHermitian

lemma IsStrictlyPos.eigenvalues_pos {σ : Matrix I I ℂ} (h : IsStrictlyPos σ) (j : I) :
    0 < h.isHermitian.eigenvalues j := h.2 j

lemma suppIncluded_of_isStrictlyPos (ρ : Matrix I I ℂ) {σ : Matrix I I ℂ} (hσ : IsStrictlyPos σ) :
    suppIncluded ρ σ := by
  intro v hv
  have hσH := hσ.isHermitian
  let V : Matrix I I ℂ := hσH.eigenvectorUnitary
  have hV'V : Vᴴ * V = 1 := eigenvectorUnitary_mul_left hσH
  have hVV' : V * Vᴴ = 1 := eigenvectorUnitary_mul_right hσH
  have h1 : (Vᴴ * σ).mulVec v = 0 := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hVσ : Vᴴ * σ = Matrix.diagonal (fun j => (hσH.eigenvalues j : ℂ)) * Vᴴ := by
    have hspec := spectral_decomp_mat hσH
    calc Vᴴ * σ = Vᴴ * (V * Matrix.diagonal (fun j => (hσH.eigenvalues j : ℂ)) * Vᴴ) := by rw [← hspec]
      _ = (Vᴴ * V) * Matrix.diagonal (fun j => (hσH.eigenvalues j : ℂ)) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV'V, Matrix.one_mul]
  rw [hVσ, ← Matrix.mulVec_mulVec] at h1
  have hVv : Vᴴ.mulVec v = 0 := by
    ext j
    have hj := congrFun h1 j
    simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hj
    have hpos : (hσH.eigenvalues j : ℂ) ≠ 0 := by exact_mod_cast (hσ.eigenvalues_pos j).ne'
    exact (mul_eq_zero.mp hj).resolve_left hpos
  have hv0 : v = 0 := by
    calc v = (V * Vᴴ).mulVec v := by rw [hVV', Matrix.one_mulVec]
      _ = V.mulVec (Vᴴ.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hVv, Matrix.mulVec_zero]
  rw [hv0, Matrix.mulVec_zero]

lemma posSemidef_add_smul_one_strictlyPos {σ : Matrix I I ℂ} (hσ : σ.PosSemidef)
    {δ : ℝ} (hδ : 0 < δ) :
    IsStrictlyPos (σ + (δ : ℂ) • (1 : Matrix I I ℂ)) := by
  have h1 : ((δ : ℂ) • (1 : Matrix I I ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hδ.le)
  have hpos : (σ + (δ : ℂ) • (1 : Matrix I I ℂ)).PosSemidef := hσ.add h1
  refine ⟨hpos, fun j => ?_⟩
  have hH := hpos.isHermitian
  let u : I → ℂ := fun k => (hH.eigenvectorUnitary : Matrix I I ℂ) k j
  have hu_norm : star u ⬝ᵥ u = 1 := eigenvec_norm_one hH j
  have hquad : star u ⬝ᵥ (σ + (δ : ℂ) • (1 : Matrix I I ℂ)).mulVec u = (hH.eigenvalues j : ℂ) := by
    rw [eigenvec_mulVec hH j, dotProduct_smul, hu_norm, smul_eq_mul, mul_one]
  have hsplit : star u ⬝ᵥ (σ + (δ : ℂ) • (1 : Matrix I I ℂ)).mulVec u =
      star u ⬝ᵥ σ.mulVec u + (δ : ℂ) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, hu_norm, smul_eq_mul, mul_one]
  have hre : hH.eigenvalues j = (star u ⬝ᵥ σ.mulVec u).re + δ := by
    have h := congrArg Complex.re (hquad.symm.trans hsplit)
    simpa [Complex.add_re] using h
  change 0 < hH.eigenvalues j
  have hnn : 0 ≤ (star u ⬝ᵥ σ.mulVec u).re := hσ.re_dotProduct_nonneg u
  linarith

lemma isStrictlyPos_add {σ₁ σ₂ : Matrix I I ℂ}
    (h₁ : IsStrictlyPos σ₁) (h₂ : IsStrictlyPos σ₂) :
    IsStrictlyPos (σ₁ + σ₂) := by
  have hpos : (σ₁ + σ₂).PosSemidef := h₁.posSemidef.add h₂.posSemidef
  refine ⟨hpos, fun j => ?_⟩
  have hH := hpos.isHermitian
  let u : I → ℂ := fun k => (hH.eigenvectorUnitary : Matrix I I ℂ) k j
  have hu_norm : star u ⬝ᵥ u = 1 := eigenvec_norm_one hH j
  have hquad : (star u ⬝ᵥ (σ₁ + σ₂).mulVec u).re = hH.eigenvalues j := by
    rw [eigenvec_mulVec hH j, dotProduct_smul, hu_norm, smul_eq_mul, mul_one, Complex.ofReal_re]
  change 0 < hH.eigenvalues j
  rw [← hquad, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  have h1_pos : 0 < (star u ⬝ᵥ σ₁.mulVec u).re := by
    have h₁H := h₁.isHermitian
    let V : Matrix I I ℂ := h₁H.eigenvectorUnitary
    let w : I → ℂ := Vᴴ.mulVec u
    have hw_norm : ∑ k : I, ‖w k‖ ^ 2 = 1 := by
      have h1' : star w ⬝ᵥ w = 1 := by
        calc star w ⬝ᵥ w = star u ⬝ᵥ V.mulVec w := (dotProduct_mulVec_conjTranspose V u w).symm
          _ = star u ⬝ᵥ (V * Vᴴ).mulVec u := by rw [Matrix.mulVec_mulVec]
          _ = 1 := by rw [eigenvectorUnitary_mul_right h₁H, Matrix.one_mulVec, hu_norm]
      have h2' : ((∑ k : I, ‖w k‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
        rw [Complex.ofReal_sum]
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact_mod_cast h2'.trans h1'
    rw [posSemidef_quad_eq_spectral h₁H u]
    have hex : ∃ k : I, 0 < ‖w k‖ ^ 2 := by
      by_contra h
      push_neg at h
      have h0 : ∑ k : I, ‖w k‖ ^ 2 ≤ 0 := Finset.sum_nonpos fun k _ => h k
      linarith
    rcases hex with ⟨k₀, hk₀⟩
    exact Finset.sum_pos' (fun k _ => mul_nonneg (h₁.eigenvalues_pos k).le (sq_nonneg _))
      ⟨k₀, Finset.mem_univ k₀, mul_pos (h₁.eigenvalues_pos k₀) hk₀⟩
  have h2_nn : 0 ≤ (star u ⬝ᵥ σ₂.mulVec u).re := h₂.posSemidef.re_dotProduct_nonneg u
  linarith

/-- `qRelEnt ρ (σ + δ • 1)` in the eigenbasis of `σ`. -/
lemma qRelEnt_add_smul_one_eq {ρ σ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {δ : ℝ} (hδ : 0 < δ) :
    let hρH := hρ.isHermitian
    let hσH := hσ.isHermitian
    let W := (hρH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hσH.eigenvectorUnitary : Matrix I I ℂ)
    qRelEnt ρ (σ + (δ : ℂ) • 1) =
      ∑ i : I, ∑ j : I, ‖W i j‖ ^ 2 *
        (if 0 < hρH.eigenvalues i then
          hρH.eigenvalues i * log2 (hρH.eigenvalues i / (hσH.eigenvalues j + δ))
        else 0) := by
  intro hρH hσH W
  have hσδ := posSemidef_add_smul_one_strictlyPos hσ hδ
  have hσδH := hσδ.isHermitian
  have hsupp := suppIncluded_of_isStrictlyPos ρ hσδ
  rw [qRelEnt_eq_trace_log hρ hσδ.posSemidef hsupp]
  let U : Matrix I I ℂ := hρH.eigenvectorUnitary
  let V : Matrix I I ℂ := hσH.eigenvectorUnitary
  let V₁ : Matrix I I ℂ := hσδH.eigenvectorUnitary
  let Q : Matrix I I ℂ := V₁ᴴ * V
  have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hρH
  have hV'V : Vᴴ * V = 1 := eigenvectorUnitary_mul_left hσH
  have hVV' : V * Vᴴ = 1 := eigenvectorUnitary_mul_right hσH
  have hV₁'V₁ : V₁ᴴ * V₁ = 1 := eigenvectorUnitary_mul_left hσδH
  have hV₁V₁' : V₁ * V₁ᴴ = 1 := eigenvectorUnitary_mul_right hσδH
  have hspecδ : σ + (δ : ℂ) • 1 =
      V * Matrix.diagonal (fun j => ((hσH.eigenvalues j + δ : ℝ) : ℂ)) * Vᴴ := by
    have h1 := spectral_decomp_mat hσH
    calc σ + (δ : ℂ) • 1
        = V * Matrix.diagonal (fun j => (hσH.eigenvalues j : ℂ)) * Vᴴ +
          V * ((δ : ℂ) • 1) * Vᴴ := by
            rw [← h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV']
      _ = V * (Matrix.diagonal (fun j => (hσH.eigenvalues j : ℂ)) + (δ : ℂ) • 1) * Vᴴ := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = _ := by
            congr 2; ext a b; by_cases h : a = b
            · subst h; simp [Complex.ofReal_add]
            · simp [h]
  have hdiag_eq : Matrix.diagonal (fun i => (hσδH.eigenvalues i : ℂ)) * Q =
      Q * Matrix.diagonal (fun j => ((hσH.eigenvalues j + δ : ℝ) : ℂ)) := by
    have h1 := spectral_decomp_mat hσδH
    calc Matrix.diagonal (fun i => (hσδH.eigenvalues i : ℂ)) * Q
        = V₁ᴴ * (V₁ * Matrix.diagonal (fun i => (hσδH.eigenvalues i : ℂ)) * V₁ᴴ) * V := by
          simp [Q, ← Matrix.mul_assoc, hV₁'V₁]
      _ = V₁ᴴ * (σ + (δ : ℂ) • 1) * V := by rw [← h1]
      _ = V₁ᴴ * (V * Matrix.diagonal (fun j => ((hσH.eigenvalues j + δ : ℝ) : ℂ)) * Vᴴ) * V := by
          rw [hspecδ]
      _ = Q * Matrix.diagonal (fun j => ((hσH.eigenvalues j + δ : ℝ) : ℂ)) * (Vᴴ * V) := by
          dsimp only [Q]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV'V, Matrix.mul_one]
  have hf_eq : Matrix.diagonal (fun i => ((if 0 < hσδH.eigenvalues i then log2 (hσδH.eigenvalues i) else 0 : ℝ) : ℂ)) * Q =
      Q * Matrix.diagonal (fun j => ((log2 (hσH.eigenvalues j + δ) : ℝ) : ℂ)) := by
    ext i j
    have hij := congrFun (congrFun hdiag_eq i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij ⊢
    by_cases heq : hσδH.eigenvalues i = hσH.eigenvalues j + δ
    · have hpos : 0 < hσδH.eigenvalues i := hσδ.eigenvalues_pos i
      rw [if_pos hpos, heq, mul_comm]
    · have hne : (hσδH.eigenvalues i : ℂ) ≠ ((hσH.eigenvalues j + δ : ℝ) : ℂ) := by exact_mod_cast heq
      have hQ0 : Q i j = 0 := by
        have hsub : ((hσδH.eigenvalues i : ℂ) - ((hσH.eigenvalues j + δ : ℝ) : ℂ)) * Q i j = 0 := by
          rw [sub_mul, hij, mul_comm, sub_self]
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
      simp [hQ0]
  have hlogδ : matLog (σ + (δ : ℂ) • 1) =
      V * Matrix.diagonal (fun j => ((log2 (hσH.eigenvalues j + δ) : ℝ) : ℂ)) * Vᴴ := by
    rw [matLog_eq_of_isHermitian hσδH]
    exact unitary_intertwine_eq hV₁V₁' hVV' hf_eq
  have htr1 : (ρ * matLog ρ).trace =
      ((∑ i : I, if 0 < hρH.eigenvalues i then hρH.eigenvalues i * log2 (hρH.eigenvalues i) else 0 : ℝ) : ℂ) := by
    let D₁ := Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ))
    let D₂ := Matrix.diagonal (fun i => ((if 0 < hρH.eigenvalues i then log2 (hρH.eigenvalues i) else 0 : ℝ) : ℂ))
    have h1 : ρ * matLog ρ = U * (D₁ * D₂) * Uᴴ := by
      rw [matLog_eq_of_isHermitian hρH]
      conv_lhs => arg 1; rw [spectral_decomp_mat hρH]
      calc U * D₁ * Uᴴ * (U * D₂ * Uᴴ) = U * (D₁ * (Uᴴ * U) * D₂) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (D₁ * D₂) * Uᴴ := by rw [hU'U, Matrix.mul_one]
    rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU'U, Matrix.one_mul]
    dsimp only [D₁, D₂]
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp [Complex.ofReal_mul]
  have htr2 : (ρ * matLog (σ + (δ : ℂ) • 1)).trace =
      ((∑ i : I, ∑ j : I, ‖W i j‖ ^ 2 * (hρH.eigenvalues i * log2 (hσH.eigenvalues j + δ)) : ℝ) : ℂ) := by
    rw [hlogδ]
    let Dρ := Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ))
    let Dδ := Matrix.diagonal (fun j => ((log2 (hσH.eigenvalues j + δ) : ℝ) : ℂ))
    have hcyc : (ρ * (V * Dδ * Vᴴ)).trace = (Dρ * W * Dδ * Wᴴ).trace := by
      have hspecρ : ρ = U * Dρ * Uᴴ := spectral_decomp_mat hρH
      have hW' : Wᴴ = Vᴴ * U := by dsimp only [W, U, V]; simp [Matrix.conjTranspose_mul]
      calc (ρ * (V * Dδ * Vᴴ)).trace
          = (U * (Dρ * Uᴴ * (V * Dδ * Vᴴ))).trace := by rw [hspecρ]; simp only [Matrix.mul_assoc]
        _ = ((Dρ * Uᴴ * (V * Dδ * Vᴴ)) * U).trace := Matrix.trace_mul_comm _ _
        _ = (Dρ * W * Dδ * Wᴴ).trace := by rw [hW']; dsimp only [W, U, V]; simp only [Matrix.mul_assoc]
    rw [hcyc, Complex.ofReal_sum]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Dρ, Dδ, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnorm : ((‖W i j‖ ^ 2 : ℝ) : ℂ) = W i j * star (W i j) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Complex.ofReal_mul, hnorm]; ring
  rw [Matrix.mul_sub, Matrix.trace_sub, htr1, htr2, ← Complex.ofReal_sub, Complex.ofReal_re]
  have h1 : (∑ i : I, if 0 < hρH.eigenvalues i then hρH.eigenvalues i * log2 (hρH.eigenvalues i) else 0) =
      ∑ i : I, ∑ j : I, ‖W i j‖ ^ 2 *
        (if 0 < hρH.eigenvalues i then hρH.eigenvalues i * log2 (hρH.eigenvalues i) else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, overlap_row_sum hU'U hVV' i, one_mul]
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlam : 0 < hρH.eigenvalues i
  · have hμδ : 0 < hσH.eigenvalues j + δ := add_pos_of_nonneg_of_pos (hσ.eigenvalues_nonneg j) hδ
    simp only [hlam, ↓reduceIte]
    have hlog : log2 (hρH.eigenvalues i / (hσH.eigenvalues j + δ)) =
        log2 (hρH.eigenvalues i) - log2 (hσH.eigenvalues j + δ) := by
      simp only [log2, Real.log_div hlam.ne' hμδ.ne', sub_div]
    rw [hlog]; ring
  · have hlam0 : hρH.eigenvalues i = 0 := le_antisymm (not_lt.mp hlam) (hρ.eigenvalues_nonneg i)
    simp [hlam0]

/-- Continuity of `δ ↦ qRelEnt ρ (σ + δ • 1)` as `δ → 0+` whenever `supp ρ ⊆ supp σ`. -/
lemma qRelEnt_add_smul_one_tendsto {ρ σ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hsupp : suppIncluded ρ σ) :
    Tendsto (fun n : ℕ => qRelEnt ρ (σ + (((1 / (n + 1 : ℝ)) : ℝ) : ℂ) • 1))
      atTop (𝓝 (qRelEnt ρ σ)) := by
  have hρH := hρ.isHermitian
  have hσH := hσ.isHermitian
  let W := (hρH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hσH.eigenvectorUnitary : Matrix I I ℂ)
  have heq : (fun n : ℕ => qRelEnt ρ (σ + (((1 / (n + 1 : ℝ)) : ℝ) : ℂ) • 1)) =
      fun n : ℕ => ∑ i : I, ∑ j : I, ‖W i j‖ ^ 2 *
        (if 0 < hρH.eigenvalues i then
          hρH.eigenvalues i * log2 (hρH.eigenvalues i / (hσH.eigenvalues j + 1 / (n + 1 : ℝ)))
        else 0) := by
    funext n
    exact qRelEnt_add_smul_one_eq hρ hσ (by positivity)
  rw [heq]
  have hlim : qRelEnt ρ σ = ∑ i : I, ∑ j : I, ‖W i j‖ ^ 2 *
      (if 0 < hρH.eigenvalues i ∧ 0 < hσH.eigenvalues j then
        hρH.eigenvalues i * log2 (hρH.eigenvalues i / hσH.eigenvalues j)
      else 0) := by
    simp only [qRelEnt, hρH, hσH, and_self, ↓reduceDIte]; rfl
  rw [hlim]
  refine tendsto_sum_finset fun i _ => tendsto_sum_finset fun j _ => ?_
  by_cases hlam : 0 < hρH.eigenvalues i
  · by_cases hμ : 0 < hσH.eigenvalues j
    · simp only [hlam, hμ, and_self, ↓reduceIte, log2]
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hden : Tendsto (fun n : ℕ => hσH.eigenvalues j + 1 / ((n : ℝ) + 1)) atTop
          (𝓝 (hσH.eigenvalues j)) := by
        simpa using tendsto_const_nhds.add hinv
      have hdiv : Tendsto (fun n : ℕ => hρH.eigenvalues i / (hσH.eigenvalues j + 1 / ((n : ℝ) + 1)))
          atTop (𝓝 (hρH.eigenvalues i / hσH.eigenvalues j)) :=
        tendsto_const_nhds.div hden hμ.ne'
      have hlog := (Real.continuousAt_log (div_pos hlam hμ).ne').tendsto.comp hdiv
      exact ((hlog.div_const (Real.log 2)).const_mul (hρH.eigenvalues i)).const_mul (‖W i j‖ ^ 2)
    · have hμ0 : hσH.eigenvalues j = 0 := le_antisymm (not_lt.mp hμ) (hσ.eigenvalues_nonneg j)
      have hW0 : W i j = 0 := overlap_eq_zero_of_suppIncluded hρH hσH hsupp i j hlam hμ0
      simp [hW0]
  · simp [hlam]

/-- Harmonic-mean functional `H_t(ρ, σ) = ∑_{i,j} |⟨u_i|v_j⟩|² · (λ_i μ_j / (λ_i + t μ_j))`. -/
noncomputable def harmonicTerm (t : ℝ) (ρ σ : Matrix I I ℂ) : ℝ := by
  classical
  exact if h : ρ.IsHermitian ∧ σ.IsHermitian then
    let W := (h.1.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (h.2.eigenvectorUnitary : Matrix I I ℂ)
    ∑ i : I, ∑ j : I,
      ‖W i j‖ ^ 2 * (h.1.eigenvalues i * h.2.eigenvalues j / (h.1.eigenvalues i + t * h.2.eigenvalues j))
  else 0

private lemma complex_harmonic_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (w z : ℂ) :
    (a * b / (a + b)) * ‖w‖ ^ 2 ≤ a * ‖z‖ ^ 2 + b * ‖w - z‖ ^ 2 := by
  have hab : 0 < a + b := by linarith
  let c : ℝ := b / (a + b)
  have hsq : 0 ≤ (a + b) * ‖z - (c : ℂ) * w‖ ^ 2 := mul_nonneg hab.le (sq_nonneg _)
  have hid : (a + b) * ‖z - (c : ℂ) * w‖ ^ 2 =
      a * ‖z‖ ^ 2 + b * ‖w - z‖ ^ 2 - (a * b / (a + b)) * ‖w‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero]
    dsimp only [c]
    field_simp [hab.ne']
    ring
  linarith

private lemma trace_diag_conj_re {M : Matrix I I ℂ} (d : I → ℝ) :
    (M * Matrix.diagonal (fun i => (d i : ℂ)) * Mᴴ).trace.re =
      ∑ j : I, ∑ i : I, d i * ‖M j i‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hnorm : M j i * (d i : ℂ) * star (M j i) = ((d i * ‖M j i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.star_def, mul_right_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, mul_comm]
  rw [hnorm, Complex.ofReal_re]

private lemma trace_conj_diag_re {M : Matrix I I ℂ} (d : I → ℝ) :
    (Mᴴ * Matrix.diagonal (fun j => (d j : ℂ)) * M).trace.re =
      ∑ j : I, ∑ i : I, d j * ‖M j i‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hnorm : star (M j i) * (d j : ℂ) * M j i = ((d j * ‖M j i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
    ring
  rw [hnorm, Complex.ofReal_re]

/-- **Effros variational inequality**. -/
lemma harmonicTerm_le_variational {t : ℝ} (ht : 0 < t)
    {ρ σ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (hσ : IsStrictlyPos σ) (X : Matrix I I ℂ) :
    harmonicTerm t ρ σ ≤
      t⁻¹ * (X * ρ * Xᴴ).trace.re + ((1 - X)ᴴ * σ * (1 - X)).trace.re := by
  have hρH := hρ.isHermitian
  have hσH := hσ.isHermitian
  let U : Matrix I I ℂ := hρH.eigenvectorUnitary
  let V : Matrix I I ℂ := hσH.eigenvectorUnitary
  let Z : Matrix I I ℂ := Vᴴ * X * U
  let W₀ : Matrix I I ℂ := Vᴴ * U
  have hUU' : U * Uᴴ = 1 := eigenvectorUnitary_mul_right hρH
  have hVV' : V * Vᴴ = 1 := eigenvectorUnitary_mul_right hσH
  have htr1 : (X * ρ * Xᴴ).trace.re = ∑ j : I, ∑ i : I, hρH.eigenvalues i * ‖Z j i‖ ^ 2 := by
    have h1 : (X * ρ * Xᴴ).trace = (Z * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * Zᴴ).trace := by
      have hspec := spectral_decomp_mat hρH
      have hZ' : Zᴴ = Uᴴ * Xᴴ * V := by simp [Z, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      calc (X * ρ * Xᴴ).trace
          = (V * Vᴴ * (X * (U * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * Uᴴ) * Xᴴ)).trace := by
            rw [hVV', Matrix.one_mul, ← hspec]
        _ = (Vᴴ * (X * (U * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * Uᴴ) * Xᴴ) * V).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        _ = (Z * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * Zᴴ).trace := by
            rw [hZ']; simp [Z, Matrix.mul_assoc]
    rw [h1]; exact trace_diag_conj_re hρH.eigenvalues
  have htr2 : ((1 - X)ᴴ * σ * (1 - X)).trace.re =
      ∑ j : I, ∑ i : I, hσH.eigenvalues j * ‖W₀ j i - Z j i‖ ^ 2 := by
    have h1 : ((1 - X)ᴴ * σ * (1 - X)).trace =
        ((W₀ - Z)ᴴ * Matrix.diagonal (fun j => (hσH.eigenvalues j : ℂ)) * (W₀ - Z)).trace := by
      have hspec := spectral_decomp_mat hσH
      have hWZ : W₀ - Z = Vᴴ * (1 - X) * U := by
        simp [W₀, Z, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      have hWZ' : (W₀ - Z)ᴴ = Uᴴ * (1 - X)ᴴ * V := by
        rw [hWZ]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      calc ((1 - X)ᴴ * σ * (1 - X)).trace
          = (U * Uᴴ * ((1 - X)ᴴ * (V * Matrix.diagonal (fun j => (hσH.eigenvalues j : ℂ)) * Vᴴ) * (1 - X))).trace := by
            rw [hUU', Matrix.one_mul, ← hspec]
        _ = (Uᴴ * ((1 - X)ᴴ * (V * Matrix.diagonal (fun j => (hσH.eigenvalues j : ℂ)) * Vᴴ) * (1 - X)) * U).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        _ = ((W₀ - Z)ᴴ * Matrix.diagonal (fun j => (hσH.eigenvalues j : ℂ)) * (W₀ - Z)).trace := by
            rw [hWZ', hWZ]; simp only [Matrix.mul_assoc]
    rw [h1]; simpa [Matrix.sub_apply] using trace_conj_diag_re (M := W₀ - Z) hσH.eigenvalues
  rw [htr1, htr2]
  simp only [harmonicTerm, hρH, hσH, and_self, ↓reduceDIte]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hW_norm : ‖(Uᴴ * V) i j‖ = ‖W₀ j i‖ := by
    have h1 : W₀ j i = star ((Uᴴ * V) i j) := by
      have h2 : W₀ = (Uᴴ * V)ᴴ := by simp [W₀, Matrix.conjTranspose_mul]
      rw [h2, Matrix.conjTranspose_apply]
    rw [h1, norm_star]
  rw [hW_norm]
  have hlam : 0 ≤ hρH.eigenvalues i := hρ.eigenvalues_nonneg i
  have hμ : 0 < hσH.eigenvalues j := hσ.eigenvalues_pos j
  have hstep := complex_harmonic_le (div_nonneg hlam ht.le) hμ (W₀ j i) (Z j i)
  have halg : (hρH.eigenvalues i / t) * hσH.eigenvalues j / (hρH.eigenvalues i / t + hσH.eigenvalues j) =
      hρH.eigenvalues i * hσH.eigenvalues j / (hρH.eigenvalues i + t * hσH.eigenvalues j) := by
    have hden1 : hρH.eigenvalues i / t + hσH.eigenvalues j ≠ 0 := by positivity
    have hden2 : hρH.eigenvalues i + t * hσH.eigenvalues j ≠ 0 := by positivity
    field_simp [ht.ne', hden1, hden2]
  rw [halg] at hstep
  have hrhs : t⁻¹ * (hρH.eigenvalues i * ‖Z j i‖ ^ 2) + hσH.eigenvalues j * ‖W₀ j i - Z j i‖ ^ 2 =
      hρH.eigenvalues i / t * ‖Z j i‖ ^ 2 + hσH.eigenvalues j * ‖W₀ j i - Z j i‖ ^ 2 := by ring
  rw [hrhs, mul_comm (‖W₀ j i‖ ^ 2)]
  exact hstep

/-- **Attainment in Effros's variational formula**. -/
lemma harmonicTerm_eq_attained {t : ℝ} (ht : 0 < t)
    {ρ σ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (hσ : IsStrictlyPos σ) :
    ∃ X : Matrix I I ℂ,
      harmonicTerm t ρ σ =
        t⁻¹ * (X * ρ * Xᴴ).trace.re + ((1 - X)ᴴ * σ * (1 - X)).trace.re := by
  have hρH := hρ.isHermitian
  have hσH := hσ.isHermitian
  let U : Matrix I I ℂ := hρH.eigenvectorUnitary
  let V : Matrix I I ℂ := hσH.eigenvectorUnitary
  let W₀ : Matrix I I ℂ := Vᴴ * U
  let Z : Matrix I I ℂ := Matrix.of fun j i =>
    ((t * hσH.eigenvalues j / (hρH.eigenvalues i + t * hσH.eigenvalues j) : ℝ) : ℂ) * W₀ j i
  refine ⟨V * Z * Uᴴ, ?_⟩
  have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hρH
  have hUU' : U * Uᴴ = 1 := eigenvectorUnitary_mul_right hρH
  have hV'V : Vᴴ * V = 1 := eigenvectorUnitary_mul_left hσH
  have hVZ : Vᴴ * (V * Z * Uᴴ) * U = Z := by
    calc Vᴴ * (V * Z * Uᴴ) * U = (Vᴴ * V) * Z * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = Z := by rw [hV'V, hU'U, Matrix.one_mul, Matrix.mul_one]
  have htr1 : ((V * Z * Uᴴ) * ρ * (V * Z * Uᴴ)ᴴ).trace.re =
      ∑ j : I, ∑ i : I, hρH.eigenvalues i * ‖Z j i‖ ^ 2 := by
    have h1 : ((V * Z * Uᴴ) * ρ * (V * Z * Uᴴ)ᴴ).trace =
        (Z * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * Zᴴ).trace := by
      have hspec := spectral_decomp_mat hρH
      have hX' : (V * Z * Uᴴ)ᴴ = U * Zᴴ * Vᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      calc ((V * Z * Uᴴ) * ρ * (V * Z * Uᴴ)ᴴ).trace
          = (V * Z * (Uᴴ * U) * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * (Uᴴ * U) * Zᴴ * Vᴴ).trace := by
            rw [hX']
            have h1' : (V * Z * Uᴴ) * ρ * (U * Zᴴ * Vᴴ) =
                (V * Z * Uᴴ) * (U * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * Uᴴ) * (U * Zᴴ * Vᴴ) := by
              rw [← hspec]
            rw [h1']; simp only [Matrix.mul_assoc]
        _ = (V * (Z * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * Zᴴ) * Vᴴ).trace := by
            rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc, Matrix.one_mul]
        _ = (Vᴴ * (V * (Z * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * Zᴴ))).trace :=
            Matrix.trace_mul_comm _ _
        _ = (Z * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * Zᴴ).trace := by
            rw [← Matrix.mul_assoc, hV'V, Matrix.one_mul]
    rw [h1]; exact trace_diag_conj_re hρH.eigenvalues
  have htr2 : ((1 - V * Z * Uᴴ)ᴴ * σ * (1 - V * Z * Uᴴ)).trace.re =
      ∑ j : I, ∑ i : I, hσH.eigenvalues j * ‖W₀ j i - Z j i‖ ^ 2 := by
    have h1 : ((1 - V * Z * Uᴴ)ᴴ * σ * (1 - V * Z * Uᴴ)).trace =
        ((W₀ - Z)ᴴ * Matrix.diagonal (fun j => (hσH.eigenvalues j : ℂ)) * (W₀ - Z)).trace := by
      have hspec := spectral_decomp_mat hσH
      have hWZ : W₀ - Z = Vᴴ * (1 - V * Z * Uᴴ) * U := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hVZ]
      have hWZ' : (W₀ - Z)ᴴ = Uᴴ * (1 - V * Z * Uᴴ)ᴴ * V := by
        rw [hWZ]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      calc ((1 - V * Z * Uᴴ)ᴴ * σ * (1 - V * Z * Uᴴ)).trace
          = (U * Uᴴ * ((1 - V * Z * Uᴴ)ᴴ * (V * Matrix.diagonal (fun j => (hσH.eigenvalues j : ℂ)) * Vᴴ) * (1 - V * Z * Uᴴ))).trace := by
            rw [hUU', Matrix.one_mul, ← hspec]
        _ = (Uᴴ * ((1 - V * Z * Uᴴ)ᴴ * (V * Matrix.diagonal (fun j => (hσH.eigenvalues j : ℂ)) * Vᴴ) * (1 - V * Z * Uᴴ)) * U).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        _ = ((W₀ - Z)ᴴ * Matrix.diagonal (fun j => (hσH.eigenvalues j : ℂ)) * (W₀ - Z)).trace := by
            rw [hWZ', hWZ]; simp only [Matrix.mul_assoc]
    rw [h1]; simpa [Matrix.sub_apply] using trace_conj_diag_re (M := W₀ - Z) hσH.eigenvalues
  rw [htr1, htr2]
  simp only [harmonicTerm, hρH, hσH, and_self, ↓reduceDIte]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hW_norm : ‖(Uᴴ * V) i j‖ = ‖W₀ j i‖ := by
    have h1 : W₀ j i = star ((Uᴴ * V) i j) := by
      have h2 : W₀ = (Uᴴ * V)ᴴ := by simp [W₀, Matrix.conjTranspose_mul]
      rw [h2, Matrix.conjTranspose_apply]
    rw [h1, norm_star]
  rw [hW_norm]
  have hlam : 0 ≤ hρH.eigenvalues i := hρ.eigenvalues_nonneg i
  have hμ : 0 < hσH.eigenvalues j := hσ.eigenvalues_pos j
  have hden : 0 < hρH.eigenvalues i + t * hσH.eigenvalues j := by positivity
  have hZji : Z j i = ((t * hσH.eigenvalues j / (hρH.eigenvalues i + t * hσH.eigenvalues j) : ℝ) : ℂ) * W₀ j i := rfl
  have hsubji : W₀ j i - Z j i =
      ((hρH.eigenvalues i / (hρH.eigenvalues i + t * hσH.eigenvalues j) : ℝ) : ℂ) * W₀ j i := by
    rw [hZji]
    have h1 : (1 : ℂ) - ((t * hσH.eigenvalues j / (hρH.eigenvalues i + t * hσH.eigenvalues j) : ℝ) : ℂ) =
        ((hρH.eigenvalues i / (hρH.eigenvalues i + t * hσH.eigenvalues j) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      congr 1; field_simp [hden.ne']; ring
    calc W₀ j i - ((t * hσH.eigenvalues j / (hρH.eigenvalues i + t * hσH.eigenvalues j) : ℝ) : ℂ) * W₀ j i
        = ((1 : ℂ) - ((t * hσH.eigenvalues j / (hρH.eigenvalues i + t * hσH.eigenvalues j) : ℝ) : ℂ)) * W₀ j i := by ring
      _ = _ := by rw [h1]
  rw [hsubji, hZji, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  field_simp [ht.ne', hden.ne']
  ring

lemma harmonicTerm_add_ge {t : ℝ} (ht : 0 < t)
    {ρ₁ ρ₂ σ₁ σ₂ : Matrix I I ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    (hσ₁ : IsStrictlyPos σ₁) (hσ₂ : IsStrictlyPos σ₂) :
    harmonicTerm t ρ₁ σ₁ + harmonicTerm t ρ₂ σ₂ ≤
      harmonicTerm t (ρ₁ + ρ₂) (σ₁ + σ₂) := by
  obtain ⟨X, hX⟩ := harmonicTerm_eq_attained ht (hρ₁.add hρ₂) (isStrictlyPos_add hσ₁ hσ₂)
  rw [hX]
  have h1 := harmonicTerm_le_variational ht hρ₁ hσ₁ X
  have h2 := harmonicTerm_le_variational ht hρ₂ hσ₂ X
  have hlin1 : (X * (ρ₁ + ρ₂) * Xᴴ).trace.re = (X * ρ₁ * Xᴴ).trace.re + (X * ρ₂ * Xᴴ).trace.re := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  have hlin2 : ((1 - X)ᴴ * (σ₁ + σ₂) * (1 - X)).trace.re =
      ((1 - X)ᴴ * σ₁ * (1 - X)).trace.re + ((1 - X)ᴴ * σ₂ * (1 - X)).trace.re := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  rw [hlin1, hlin2]
  linarith

private lemma integral_harmonic_term {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 < μ) :
    ∫ t in a..b, (lam / (1 + t) - lam * μ / (lam + t * μ)) =
      if 0 < lam then
        lam * (Real.log ((1 + b) / (lam / μ + b)) - Real.log ((1 + a) / (lam / μ + a)))
      else 0 := by
  by_cases hpos : 0 < lam
  · rw [if_pos hpos]
    let c : ℝ := lam / μ
    have hc : 0 < c := div_pos hpos hμ
    have hcongr : ∀ t ∈ Set.uIcc a b,
        lam / (1 + t) - lam * μ / (lam + t * μ) = lam * (1 / (1 + t) - 1 / (c + t)) := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have hden1 : 1 + t ≠ 0 := by linarith [ht.1, ha]
      have hden2 : c + t ≠ 0 := by linarith [ht.1, ha]
      have hden3 : lam + t * μ ≠ 0 := by nlinarith [ht.1, ha]
      dsimp only [c]
      field_simp [hμ.ne', hden1, hden2, hden3]
    rw [intervalIntegral.integral_congr hcongr]
    let F : ℝ → ℝ := fun t => lam * (Real.log (1 + t) - Real.log (c + t))
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt F (lam * (1 / (1 + t) - 1 / (c + t))) t := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have h1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log (by linarith [ht.1, ha] : 1 + t ≠ 0)
      have h2 : HasDerivAt (fun x => Real.log (c + x)) (1 / (c + t)) t := by
        simpa using ((hasDerivAt_id t).const_add c).log (by linarith [ht.1, ha] : c + t ≠ 0)
      exact (h1.sub h2).const_mul lam
    have hcont : ContinuousOn (fun t => lam * (1 / (1 + t) - 1 / (c + t))) (Set.uIcc a b) := by
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub ?_ ?_)
      · exact continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun t ht => by
          rw [Set.uIcc_of_le hab] at ht
          exact (add_pos one_pos (lt_of_lt_of_le ha ht.1)).ne')
      · exact continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun t ht => by
          rw [Set.uIcc_of_le hab] at ht
          exact (add_pos hc (lt_of_lt_of_le ha ht.1)).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [F]
    rw [Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
    ring
  · have hlam0 : lam = 0 := le_antisymm (not_lt.mp hpos) hlam
    simp [hpos, hlam0]

/-- **Subadditivity of `qRelEnt`** for strictly positive second arguments. -/
theorem qRelEnt_add_le_strictlyPos {ρ₁ ρ₂ σ₁ σ₂ : Matrix I I ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    (hσ₁ : IsStrictlyPos σ₁) (hσ₂ : IsStrictlyPos σ₂) :
    qRelEnt (ρ₁ + ρ₂) (σ₁ + σ₂) ≤ qRelEnt ρ₁ σ₁ + qRelEnt ρ₂ σ₂ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htend : ∀ (ρ σ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (hσ : IsStrictlyPos σ),
      Tendsto (fun n : ℕ =>
        ∫ t in (1 / ((n : ℝ) + 1))..((n : ℝ) + 1), (ρ.trace.re / (1 + t) - harmonicTerm t ρ σ))
        atTop (𝓝 (Real.log 2 * qRelEnt ρ σ)) := by
    intro ρ σ hρ hσ
    have hρH := hρ.isHermitian
    have hσH := hσ.isHermitian
    let W := (hρH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hσH.eigenvectorUnitary : Matrix I I ℂ)
    have htr : ρ.trace.re = ∑ i : I, ∑ j : I, ‖W i j‖ ^ 2 * hρH.eigenvalues i := by
      have h1 : ρ.trace.re = ∑ i : I, hρH.eigenvalues i := by
        rw [hρH.trace_eq_sum_eigenvalues, Complex.re_sum]; simp
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul,
        overlap_row_sum (eigenvectorUnitary_mul_left hρH) (eigenvectorUnitary_mul_right hσH) i,
        one_mul]
    have hfn : (fun n : ℕ =>
        ∫ t in (1 / ((n : ℝ) + 1))..((n : ℝ) + 1), (ρ.trace.re / (1 + t) - harmonicTerm t ρ σ)) =
        fun n : ℕ => ∑ i : I, ∑ j : I, ‖W i j‖ ^ 2 *
          (if 0 < hρH.eigenvalues i then
            hρH.eigenvalues i *
              (Real.log ((1 + ((n : ℝ) + 1)) / (hρH.eigenvalues i / hσH.eigenvalues j + ((n : ℝ) + 1))) -
               Real.log ((1 + 1 / ((n : ℝ) + 1)) / (hρH.eigenvalues i / hσH.eigenvalues j + 1 / ((n : ℝ) + 1))))
          else 0) := by
      funext n
      have ha : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hab : (1 : ℝ) / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; nlinarith
      have hexp : ∀ t : ℝ, ρ.trace.re / (1 + t) - harmonicTerm t ρ σ =
          ∑ i : I, ∑ j : I, ‖W i j‖ ^ 2 *
            (hρH.eigenvalues i / (1 + t) -
             hρH.eigenvalues i * hσH.eigenvalues j / (hρH.eigenvalues i + t * hσH.eigenvalues j)) := by
        intro t
        simp only [harmonicTerm, hρH, hσH, and_self, ↓reduceDIte]
        rw [htr, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hexp]
      have hint_term : ∀ i j : I, IntervalIntegrable (fun t => ‖W i j‖ ^ 2 *
          (hρH.eigenvalues i / (1 + t) -
           hρH.eigenvalues i * hσH.eigenvalues j / (hρH.eigenvalues i + t * hσH.eigenvalues j)))
          volume (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
        intro i j
        refine ContinuousOn.intervalIntegrable ?_
        refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub ?_ ?_)
        · exact continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun t ht => by
            rw [Set.uIcc_of_le hab] at ht
            exact (add_pos one_pos (lt_of_lt_of_le ha ht.1)).ne')
        · exact continuousOn_const.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
            (fun t ht => by
              rw [Set.uIcc_of_le hab] at ht
              exact (add_pos_of_nonneg_of_pos (hρ.eigenvalues_nonneg i)
                (mul_pos (lt_of_lt_of_le ha ht.1) (hσ.eigenvalues_pos j))).ne')
      rw [integral_sum_finset fun i _ => intervalIntegrable_sum_finset fun j _ => hint_term i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_sum_finset fun j _ => hint_term i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul,
        integral_harmonic_term ha hab (hρ.eigenvalues_nonneg i) (hσ.eigenvalues_pos j)]
    rw [hfn]
    have hlim : Real.log 2 * qRelEnt ρ σ =
        ∑ i : I, ∑ j : I, ‖W i j‖ ^ 2 *
          (if 0 < hρH.eigenvalues i then
            hρH.eigenvalues i * Real.log (hρH.eigenvalues i / hσH.eigenvalues j)
          else 0) := by
      simp only [qRelEnt, hρH, hσH, and_self, ↓reduceDIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hlam : 0 < hρH.eigenvalues i
      · simp only [hlam, hσ.eigenvalues_pos j, and_self, ↓reduceIte, log2]
        field_simp [hlog2_pos.ne']; ring
      · simp [hlam]
    rw [hlim]
    refine tendsto_sum_finset fun i _ => tendsto_sum_finset fun j _ => ?_
    by_cases hlam : 0 < hρH.eigenvalues i
    · simp only [hlam, ↓reduceIte]
      let c := hρH.eigenvalues i / hσH.eigenvalues j
      have hc : 0 < c := div_pos hlam (hσ.eigenvalues_pos j)
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have ht1 : Tendsto (fun n : ℕ => Real.log ((1 + ((n : ℝ) + 1)) / (c + ((n : ℝ) + 1))))
          atTop (𝓝 0) := by
        have hrew : (fun n : ℕ => (1 + ((n : ℝ) + 1)) / (c + ((n : ℝ) + 1))) =
            fun n : ℕ => (1 / ((n : ℝ) + 1) + 1) / (c * (1 / ((n : ℝ) + 1)) + 1) := by
          funext n; have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hn]
        rw [show (0 : ℝ) = Real.log 1 from Real.log_one.symm]
        refine (Real.continuousAt_log one_ne_zero).tendsto.comp ?_
        rw [hrew]
        have hnum : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) + 1) atTop (𝓝 1) := by
          simpa using hinv.add tendsto_const_nhds
        have hden : Tendsto (fun n : ℕ => c * (1 / ((n : ℝ) + 1)) + 1) atTop (𝓝 1) := by
          simpa using (hinv.const_mul c).add tendsto_const_nhds
        have hdiv := hnum.div hden one_ne_zero
        rwa [div_one] at hdiv
      have ht2 : Tendsto (fun n : ℕ => Real.log ((1 + 1 / ((n : ℝ) + 1)) / (c + 1 / ((n : ℝ) + 1))))
          atTop (𝓝 (-Real.log c)) := by
        rw [show -Real.log c = Real.log (1 / c) from by rw [Real.log_div one_ne_zero hc.ne', Real.log_one, zero_sub]]
        refine (Real.continuousAt_log (div_pos one_pos hc).ne').tendsto.comp ?_
        have hnum : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add hinv
        have hden : Tendsto (fun n : ℕ => c + 1 / ((n : ℝ) + 1)) atTop (𝓝 c) := by
          simpa using tendsto_const_nhds.add hinv
        exact hnum.div hden hc.ne'
      have hsub := ht1.sub ht2
      rw [zero_sub, neg_neg] at hsub
      exact (hsub.const_mul (hρH.eigenvalues i)).const_mul (‖W i j‖ ^ 2)
    · simp only [hlam, ↓reduceIte, mul_zero]; exact tendsto_const_nhds
  have hle_mul : Real.log 2 * qRelEnt (ρ₁ + ρ₂) (σ₁ + σ₂) ≤
      Real.log 2 * qRelEnt ρ₁ σ₁ + Real.log 2 * qRelEnt ρ₂ σ₂ := by
    refine le_of_tendsto_of_tendsto
      (htend (ρ₁ + ρ₂) (σ₁ + σ₂) (hρ₁.add hρ₂) (isStrictlyPos_add hσ₁ hσ₂))
      ((htend ρ₁ σ₁ hρ₁ hσ₁).add (htend ρ₂ σ₂ hρ₂ hσ₂))
      (Eventually.of_forall fun n => ?_)
    have ha : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hab : (1 : ℝ) / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; nlinarith
    have hint : ∀ (ρ σ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (hσ : IsStrictlyPos σ),
        IntervalIntegrable (fun t => ρ.trace.re / (1 + t) - harmonicTerm t ρ σ)
          volume (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      intro ρ σ hρ hσ
      refine ContinuousOn.intervalIntegrable ?_
      have hρH := hρ.isHermitian
      have hσH := hσ.isHermitian
      simp only [harmonicTerm, hρH, hσH, and_self, ↓reduceDIte]
      refine ContinuousOn.sub
        (continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun t ht => by
          rw [Set.uIcc_of_le hab] at ht
          exact (add_pos one_pos (lt_of_lt_of_le ha ht.1)).ne'))
        (continuousOn_sum_finset fun i _ => continuousOn_sum_finset fun j _ =>
          continuousOn_const.mul (continuousOn_const.div
            (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
            (fun t ht => by
              rw [Set.uIcc_of_le hab] at ht
              exact (add_pos_of_nonneg_of_pos (hρ.eigenvalues_nonneg i)
                (mul_pos (lt_of_lt_of_le ha ht.1) (hσ.eigenvalues_pos j))).ne')))
    dsimp only
    rw [← intervalIntegral.integral_add (hint ρ₁ σ₁ hρ₁ hσ₁) (hint ρ₂ σ₂ hρ₂ hσ₂)]
    refine intervalIntegral.integral_mono_on hab
      (hint (ρ₁ + ρ₂) (σ₁ + σ₂) (hρ₁.add hρ₂) (isStrictlyPos_add hσ₁ hσ₂))
      ((hint ρ₁ σ₁ hρ₁ hσ₁).add (hint ρ₂ σ₂ hρ₂ hσ₂)) fun t ht => ?_
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have htr_add : (ρ₁ + ρ₂).trace.re = ρ₁.trace.re + ρ₂.trace.re := by
      rw [Matrix.trace_add, Complex.add_re]
    have hhar := harmonicTerm_add_ge ht_pos hρ₁ hρ₂ hσ₁ hσ₂
    rw [htr_add, add_div]
    linarith
  nlinarith

/-- **General subadditivity of `qRelEnt`** (allowing singular `σ₁, σ₂`). -/
theorem qRelEnt_add_le {ρ₁ ρ₂ σ₁ σ₂ : Matrix I I ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    (hsupp₁ : suppIncluded ρ₁ σ₁) (hsupp₂ : suppIncluded ρ₂ σ₂) :
    qRelEnt (ρ₁ + ρ₂) (σ₁ + σ₂) ≤ qRelEnt ρ₁ σ₁ + qRelEnt ρ₂ σ₂ := by
  have hsupp_add : suppIncluded (ρ₁ + ρ₂) (σ₁ + σ₂) := by
    intro v hv
    have hq : (star v ⬝ᵥ (σ₁ + σ₂).mulVec v).re = 0 := by rw [hv, dotProduct_zero, Complex.zero_re]
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re] at hq
    have h1nn : 0 ≤ (star v ⬝ᵥ σ₁.mulVec v).re := hσ₁.re_dotProduct_nonneg v
    have h2nn : 0 ≤ (star v ⬝ᵥ σ₂.mulVec v).re := hσ₂.re_dotProduct_nonneg v
    have hv1 : σ₁.mulVec v = 0 :=
      posSemidef_mulVec_eq_zero_of_quad_eq_zero hσ₁ (by linarith)
    have hv2 : σ₂.mulVec v = 0 := by
      have : σ₁.mulVec v + σ₂.mulVec v = 0 := by simpa [Matrix.add_mulVec] using hv
      rw [hv1, zero_add] at this; exact this
    rw [Matrix.add_mulVec, hsupp₁ v hv1, hsupp₂ v hv2, add_zero]
  have hcomp : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
  have hcast : ∀ n : ℕ, ((2 * n + 1 : ℕ) : ℝ) + 1 = 2 * ((n : ℝ) + 1) := fun n => by push_cast; ring
  have ht1 : Tendsto (fun n : ℕ => qRelEnt ρ₁ (σ₁ + (((1 / (2 * ((n : ℝ) + 1))) : ℝ) : ℂ) • 1))
      atTop (𝓝 (qRelEnt ρ₁ σ₁)) := by
    have heq : (fun n : ℕ => qRelEnt ρ₁ (σ₁ + (((1 / (2 * ((n : ℝ) + 1))) : ℝ) : ℂ) • 1)) =
        (fun m : ℕ => qRelEnt ρ₁ (σ₁ + (((1 / ((m : ℝ) + 1)) : ℝ) : ℂ) • 1)) ∘ (fun n : ℕ => 2 * n + 1) := by
      funext n; simp only [Function.comp_apply, hcast]
    rw [heq]; exact (qRelEnt_add_smul_one_tendsto hρ₁ hσ₁ hsupp₁).comp hcomp
  have ht2 : Tendsto (fun n : ℕ => qRelEnt ρ₂ (σ₂ + (((1 / (2 * ((n : ℝ) + 1))) : ℝ) : ℂ) • 1))
      atTop (𝓝 (qRelEnt ρ₂ σ₂)) := by
    have heq : (fun n : ℕ => qRelEnt ρ₂ (σ₂ + (((1 / (2 * ((n : ℝ) + 1))) : ℝ) : ℂ) • 1)) =
        (fun m : ℕ => qRelEnt ρ₂ (σ₂ + (((1 / ((m : ℝ) + 1)) : ℝ) : ℂ) • 1)) ∘ (fun n : ℕ => 2 * n + 1) := by
      funext n; simp only [Function.comp_apply, hcast]
    rw [heq]; exact (qRelEnt_add_smul_one_tendsto hρ₂ hσ₂ hsupp₂).comp hcomp
  refine le_of_tendsto_of_tendsto
    (qRelEnt_add_smul_one_tendsto (hρ₁.add hρ₂) (hσ₁.add hσ₂) hsupp_add)
    (ht1.add ht2) (Eventually.of_forall fun n => ?_)
  have hδ : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  have hsum_eq : (σ₁ + σ₂) + (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) • 1 =
      (σ₁ + (((1 / (2 * ((n : ℝ) + 1))) : ℝ) : ℂ) • 1) +
      (σ₂ + (((1 / (2 * ((n : ℝ) + 1))) : ℝ) : ℂ) • 1) := by
    have hc : (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) =
        (((1 / (2 * ((n : ℝ) + 1))) : ℝ) : ℂ) + (((1 / (2 * ((n : ℝ) + 1))) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_add]; congr 1
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn]; ring
    rw [hc, add_smul]; abel
  dsimp only
  rw [hsum_eq]
  exact qRelEnt_add_le_strictlyPos hρ₁ hρ₂
    (posSemidef_add_smul_one_strictlyPos hσ₁ hδ)
    (posSemidef_add_smul_one_strictlyPos hσ₂ hδ)

/-- Positive homogeneity of `qRelEnt`: `D(c ρ ‖ c σ) = c · D(ρ ‖ σ)` for `c > 0`. -/
theorem qRelEnt_smul_both {ρ σ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hsupp : suppIncluded ρ σ)
    {c : ℝ} (hc : 0 < c) :
    qRelEnt ((c : ℂ) • ρ) ((c : ℂ) • σ) = c * qRelEnt ρ σ := by
  have hρc : ((c : ℂ) • ρ).PosSemidef := hρ.smul (Complex.zero_le_real.mpr hc.le)
  have hsupp_l : suppIncluded ((c : ℂ) • ρ) σ := by
    intro v hv; rw [Matrix.smul_mulVec, hsupp v hv, smul_zero]
  rw [qRelEnt_smul_right hρc hσ hsupp_l hc]
  have hleft : qRelEnt ((c : ℂ) • ρ) σ = c * qRelEnt ρ σ + c * ρ.trace.re * log2 c := by
    rw [qRelEnt_eq_trace_log hρc hσ hsupp_l, qRelEnt_eq_trace_log hρ hσ hsupp]
    have hlog_c : ((c : ℂ) • ρ * matLog ((c : ℂ) • ρ)).trace =
        (c : ℂ) * ((ρ * matLog ρ).trace + ((log2 c : ℝ) : ℂ) * ρ.trace) := by
      have hρH := hρ.isHermitian
      have hρcH := hρc.isHermitian
      let U : Matrix I I ℂ := hρH.eigenvectorUnitary
      let Uc : Matrix I I ℂ := hρcH.eigenvectorUnitary
      let Q : Matrix I I ℂ := Ucᴴ * U
      have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hρH
      have hUU' : U * Uᴴ = 1 := eigenvectorUnitary_mul_right hρH
      have hUc'Uc : Ucᴴ * Uc = 1 := eigenvectorUnitary_mul_left hρcH
      have hUcUc' : Uc * Ucᴴ = 1 := eigenvectorUnitary_mul_right hρcH
      have hdiag_eq : Matrix.diagonal (fun i => (hρcH.eigenvalues i : ℂ)) * Q =
          Q * Matrix.diagonal (fun j => ((c * hρH.eigenvalues j : ℝ) : ℂ)) := by
        have h2 : (c : ℂ) • ρ = U * Matrix.diagonal (fun j => ((c * hρH.eigenvalues j : ℝ) : ℂ)) * Uᴴ := by
          conv_lhs => arg 2; rw [spectral_decomp_mat hρH]
          rw [← Matrix.smul_mul, ← Matrix.mul_smul]
          congr 2; ext i j; by_cases h : i = j <;> simp [h, Complex.ofReal_mul]
        calc Matrix.diagonal (fun i => (hρcH.eigenvalues i : ℂ)) * Q
            = Ucᴴ * (Uc * Matrix.diagonal (fun i => (hρcH.eigenvalues i : ℂ)) * Ucᴴ) * U := by
              simp [Q, ← Matrix.mul_assoc, hUc'Uc]
          _ = Ucᴴ * ((c : ℂ) • ρ) * U := by rw [← spectral_decomp_mat hρcH]
          _ = Ucᴴ * (U * Matrix.diagonal (fun j => ((c * hρH.eigenvalues j : ℝ) : ℂ)) * Uᴴ) * U := by rw [h2]
          _ = Q * Matrix.diagonal (fun j => ((c * hρH.eigenvalues j : ℝ) : ℂ)) * (Uᴴ * U) := by
              dsimp only [Q]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [hU'U, Matrix.mul_one]
      have hf_eq : Matrix.diagonal (fun i => ((if 0 < hρcH.eigenvalues i then log2 (hρcH.eigenvalues i) else 0 : ℝ) : ℂ)) * Q =
          Q * Matrix.diagonal (fun j => ((if 0 < hρH.eigenvalues j then log2 (hρH.eigenvalues j) + log2 c else 0 : ℝ) : ℂ)) := by
        ext i j
        have hij := congrFun (congrFun hdiag_eq i) j
        simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij ⊢
        by_cases heq : hρcH.eigenvalues i = c * hρH.eigenvalues j
        · rw [heq]
          by_cases hpos : 0 < hρH.eigenvalues j
          · rw [if_pos (mul_pos hc hpos), if_pos hpos]
            have hlog : log2 (c * hρH.eigenvalues j) = log2 (hρH.eigenvalues j) + log2 c := by
              simp only [log2, Real.log_mul hc.ne' hpos.ne', add_div, add_comm]
            rw [hlog, mul_comm]
          · have h0 : hρH.eigenvalues j = 0 := le_antisymm (not_lt.mp hpos) (hρ.eigenvalues_nonneg j)
            simp [h0]
        · have hne : (hρcH.eigenvalues i : ℂ) ≠ ((c * hρH.eigenvalues j : ℝ) : ℂ) := by exact_mod_cast heq
          have hQ0 : Q i j = 0 := by
            have hsub : ((hρcH.eigenvalues i : ℂ) - ((c * hρH.eigenvalues j : ℝ) : ℂ)) * Q i j = 0 := by
              rw [sub_mul, hij, mul_comm, sub_self]
            exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
          simp [hQ0]
      let Psupp : Matrix I I ℂ := U * Matrix.diagonal (fun j => if 0 < hρH.eigenvalues j then (1 : ℂ) else 0) * Uᴴ
      have hmat : matLog ((c : ℂ) • ρ) = matLog ρ + ((log2 c : ℝ) : ℂ) • Psupp := by
        rw [matLog_eq_of_isHermitian hρcH, matLog_eq_of_isHermitian hρH]
        have h1' := unitary_intertwine_eq hUcUc' hUU' hf_eq
        change Uc * _ * Ucᴴ = _
        rw [h1']
        dsimp only [Psupp, U]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext i j
        by_cases h : i = j
        · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          split_ifs <;> simp [Complex.ofReal_add]
        · simp [h]
      have hρP : ρ * Psupp = ρ := by
        dsimp only [Psupp, U]; exact mul_support_proj hρ hρH (fun _ h => h)
      rw [hmat, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add,
        Matrix.mul_smul, Matrix.trace_smul, hρP, smul_eq_mul, smul_eq_mul]
    rw [Matrix.mul_sub, Matrix.trace_sub, hlog_c, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.mul_sub, Matrix.trace_sub]
    simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  rw [hleft, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  ring

/-- **Joint convexity of `qRelEnt`** over arbitrary finite convex combinations. -/
theorem qRelEnt_convex_sum {K : Type*} (s : Finset K)
    (w : K → ℝ) (ρ σ : K → Matrix I I ℂ)
    (hw : ∀ k ∈ s, 0 ≤ w k)
    (hρ : ∀ k ∈ s, (ρ k).PosSemidef)
    (hσ : ∀ k ∈ s, (σ k).PosSemidef)
    (hsupp : ∀ k ∈ s, suppIncluded (ρ k) (σ k)) :
    qRelEnt (∑ k ∈ s, (w k : ℂ) • ρ k) (∑ k ∈ s, (w k : ℂ) • σ k) ≤
      ∑ k ∈ s, w k * qRelEnt (ρ k) (σ k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [qRelEnt_eq_trace_log Matrix.PosSemidef.zero Matrix.PosSemidef.zero (fun _ _ => by simp)]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hρa : (ρ a).PosSemidef := hρ a (Finset.mem_insert_self a s)
    have hσa : (σ a).PosSemidef := hσ a (Finset.mem_insert_self a s)
    have hsuppa : suppIncluded (ρ a) (σ a) := hsupp a (Finset.mem_insert_self a s)
    have hρs : (∑ k ∈ s, (w k : ℂ) • ρ k).PosSemidef :=
      posSemidef_sum s _ fun k hk =>
        (hρ k (Finset.mem_insert_of_mem hk)).smul (Complex.zero_le_real.mpr (hw k (Finset.mem_insert_of_mem hk)))
    have hσs : (∑ k ∈ s, (w k : ℂ) • σ k).PosSemidef :=
      posSemidef_sum s _ fun k hk =>
        (hσ k (Finset.mem_insert_of_mem hk)).smul (Complex.zero_le_real.mpr (hw k (Finset.mem_insert_of_mem hk)))
    have hsupps : suppIncluded (∑ k ∈ s, (w k : ℂ) • ρ k) (∑ k ∈ s, (w k : ℂ) • σ k) := by
      intro v hv
      have hq : (star v ⬝ᵥ (∑ k ∈ s, (w k : ℂ) • σ k).mulVec v).re = 0 := by
        rw [hv, dotProduct_zero, Complex.zero_re]
      rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum] at hq
      have hterm0 : ∀ k ∈ s, (star v ⬝ᵥ ((w k : ℂ) • σ k).mulVec v).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k hk =>
          ((hσ k (Finset.mem_insert_of_mem hk)).smul
            (Complex.zero_le_real.mpr (hw k (Finset.mem_insert_of_mem hk)))).re_dotProduct_nonneg v).mp hq
      rw [Matrix.sum_mulVec]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Matrix.smul_mulVec]
      by_cases hwk : w k = 0
      · simp [hwk]
      · have hqk : (star v ⬝ᵥ (σ k).mulVec v).re = 0 := by
          have h1 := hterm0 k hk
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at h1
          exact (mul_eq_zero.mp h1).resolve_left hwk
        have hσkv : (σ k).mulVec v = 0 :=
          posSemidef_mulVec_eq_zero_of_quad_eq_zero (hσ k (Finset.mem_insert_of_mem hk)) hqk
        rw [hsupp k (Finset.mem_insert_of_mem hk) v hσkv, smul_zero]
    have hih := ih
      (fun k hk => hw k (Finset.mem_insert_of_mem hk))
      (fun k hk => hρ k (Finset.mem_insert_of_mem hk))
      (fun k hk => hσ k (Finset.mem_insert_of_mem hk))
      (fun k hk => hsupp k (Finset.mem_insert_of_mem hk))
    by_cases hwa0 : w a = 0
    · simp only [hwa0, Complex.ofReal_zero, zero_smul, zero_add, zero_mul]; exact hih
    · have hwa_pos : 0 < w a := lt_of_le_of_ne hwa (Ne.symm hwa0)
      have hsuppa' : suppIncluded ((w a : ℂ) • ρ a) ((w a : ℂ) • σ a) := by
        intro v hv
        rw [Matrix.smul_mulVec] at hv ⊢
        have hc : (w a : ℂ) ≠ 0 := by exact_mod_cast hwa0
        rw [hsuppa v ((smul_eq_zero.mp hv).resolve_left hc), smul_zero]
      calc qRelEnt ((w a : ℂ) • ρ a + ∑ k ∈ s, (w k : ℂ) • ρ k)
              ((w a : ℂ) • σ a + ∑ k ∈ s, (w k : ℂ) • σ k)
          ≤ qRelEnt ((w a : ℂ) • ρ a) ((w a : ℂ) • σ a) +
              qRelEnt (∑ k ∈ s, (w k : ℂ) • ρ k) (∑ k ∈ s, (w k : ℂ) • σ k) :=
            qRelEnt_add_le (hρa.smul (Complex.zero_le_real.mpr hwa)) hρs
              (hσa.smul (Complex.zero_le_real.mpr hwa)) hσs hsuppa' hsupps
        _ = w a * qRelEnt (ρ a) (σ a) +
              qRelEnt (∑ k ∈ s, (w k : ℂ) • ρ k) (∑ k ∈ s, (w k : ℂ) • σ k) := by
            rw [qRelEnt_smul_both hρa hσa hsuppa hwa_pos]
        _ ≤ w a * qRelEnt (ρ a) (σ a) + ∑ k ∈ s, w k * qRelEnt (ρ k) (σ k) := by linarith

end RelativeEntropyConvexity

end InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
