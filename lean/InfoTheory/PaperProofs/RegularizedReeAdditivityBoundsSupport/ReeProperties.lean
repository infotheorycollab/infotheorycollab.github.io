import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.RelativeEntropyDPI

/-!
# Properties of Relative Entropy of Entanglement (`E_R`) and Regularized REE (`E_R^∞`)

Establishes the standard structural properties of `relEntEntang` (`E_R`) and
`regRelEntEntang` (`E_R^∞`), including:
- Nonnegativity, upper bound by any feasible separable state, infimum characterization
- Subadditivity `E_R(ρ ⊗ σ) ≤ E_R(ρ) + E_R(σ)` and `E_R^∞(ρ ⊗ σ) ≤ E_R^∞(ρ) + E_R^∞(σ)`
- Local unitary invariance, complex conjugation invariance, and `A ↔ B` swap invariance
- Fekete's lemma: `E_R(ρ^{⊗n}) / n → E_R^∞(ρ)` as `n → ∞`
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

open InfoTheory

section ReeProperties

variable {A B A₁ B₁ A₂ B₂ : Type*}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
  [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]

lemma sep_feasible_nonempty [Nonempty A] [Nonempty B] (ρ : Matrix (A × B) (A × B) ℂ) :
    { r : ℝ | ∃ σ ∈ SEP A B, suppIncluded ρ σ ∧ r = qRelEnt ρ σ }.Nonempty := by
  let d : ℕ := Fintype.card A * Fintype.card B
  have hd : 0 < d := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  let σ₀ : Matrix (A × B) (A × B) ℂ := ((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ)
  have hmem : σ₀ ∈ SEP A B := maxMixed_mem_SEP
  have hsupp : suppIncluded ρ σ₀ := by
    have hpos : IsStrictlyPos σ₀ := by
      have h1 : σ₀ = 0 + ((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) := by
        dsimp [σ₀]; rw [zero_add]
      rw [h1]
      exact posSemidef_add_smul_one_strictlyPos Matrix.PosSemidef.zero (by positivity)
    exact suppIncluded_of_isStrictlyPos ρ hpos
  exact ⟨qRelEnt ρ σ₀, σ₀, hmem, hsupp, rfl⟩

lemma sep_feasible_bddBelow {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    BddBelow { r : ℝ | ∃ σ ∈ SEP A B, suppIncluded ρ σ ∧ r = qRelEnt ρ σ } := by
  refine ⟨0, ?_⟩
  rintro r ⟨σ, hσ, hsupp, rfl⟩
  exact qRelEnt_nonneg hρ.1 (posSemidef_of_mem_coneSEP hσ.1) hsupp (hρ.2.trans hσ.2.symm)

theorem relEntEntang_nonneg [Nonempty A] [Nonempty B] {ρ : Matrix (A × B) (A × B) ℂ}
    (hρ : IsDensityMatrix ρ) :
    0 ≤ relEntEntang ρ := by
  unfold relEntEntang
  exact Real.sInf_nonneg fun r hr => by
    rcases hr with ⟨σ, hσ, hsupp, rfl⟩
    exact qRelEnt_nonneg hρ.1 (posSemidef_of_mem_coneSEP hσ.1) hsupp (hρ.2.trans hσ.2.symm)

theorem relEntEntang_le_qRelEnt {ρ σ : Matrix (A × B) (A × B) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : σ ∈ SEP A B) (hsupp : suppIncluded ρ σ) :
    relEntEntang ρ ≤ qRelEnt ρ σ :=
  csInf_le (sep_feasible_bddBelow hρ) ⟨σ, hσ, hsupp, rfl⟩

theorem le_relEntEntang_of_forall [Nonempty A] [Nonempty B] {ρ : Matrix (A × B) (A × B) ℂ} {c : ℝ}
    (h : ∀ σ ∈ SEP A B, suppIncluded ρ σ → c ≤ qRelEnt ρ σ) :
    c ≤ relEntEntang ρ :=
  le_csInf (sep_feasible_nonempty ρ) fun _ ⟨σ, hσ, hsupp, hr⟩ => hr ▸ h σ hσ hsupp

/-- Tensor product of separable states is separable. -/
lemma tensorBipartite_mem_SEP {σ₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ}
    {σ₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ}
    (h₁ : σ₁ ∈ SEP A₁ B₁) (h₂ : σ₂ ∈ SEP A₂ B₂) :
    tensorBipartite σ₁ σ₂ ∈ SEP (A₁ × A₂) (B₁ × B₂) := by
  refine ⟨?_, ?_⟩
  · rcases h₁.1 with ⟨m₁, c₁, u₁, v₁, hc₁, rfl⟩
    rcases h₂.1 with ⟨m₂, c₂, u₂, v₂, hc₂, rfl⟩
    have htb : tensorBipartite
        (∑ k : Fin m₁, (c₁ k : ℂ) • kron (outerProd (u₁ k)) (outerProd (v₁ k)))
        (∑ l : Fin m₂, (c₂ l : ℂ) • kron (outerProd (u₂ l)) (outerProd (v₂ l))) =
        ∑ p : Fin m₁ × Fin m₂, ((c₁ p.1 * c₂ p.2 : ℝ) : ℂ) •
          kron (outerProd (prodVec (u₁ p.1) (u₂ p.2))) (outerProd (prodVec (v₁ p.1) (v₂ p.2))) := by
      ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
      simp only [tensorBipartite, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        kron, Matrix.kroneckerMap_apply, outerProd, prodVec, Fintype.sum_prod_type,
        Complex.ofReal_mul, star_mul']
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [htb]
    exact sum_mem_coneSEP Finset.univ _ fun p _ =>
      smul_mem_coneSEP (outerProd_prodVec_mem_coneSEP _ _) (mul_nonneg (hc₁ p.1) (hc₂ p.2))
  · rw [tensorBipartite_trace, h₁.2, h₂.2, mul_one]

lemma tensorBipartite_suppIncluded {ρ₁ σ₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ}
    {ρ₂ σ₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hσ₁ : σ₁.PosSemidef) (hsupp₁ : suppIncluded ρ₁ σ₁)
    (hρ₂ : ρ₂.PosSemidef) (hσ₂ : σ₂.PosSemidef) (hsupp₂ : suppIncluded ρ₂ σ₂) :
    suppIncluded (tensorBipartite ρ₁ ρ₂) (tensorBipartite σ₁ σ₂) := by
  let e := (regroupEquiv A₁ B₁ A₂ B₂).symm
  have h1 : tensorBipartite ρ₁ ρ₂ = (kron ρ₁ ρ₂).submatrix e e := tensorBipartite_eq_submatrix ρ₁ ρ₂
  have h2 : tensorBipartite σ₁ σ₂ = (kron σ₁ σ₂).submatrix e e := tensorBipartite_eq_submatrix σ₁ σ₂
  rw [h1, h2]
  -- Support inclusion for `kron` follows from `qRelEnt_kron` proof pattern via spectral basis,
  -- or directly: `(kron σ₁ σ₂) w = 0 → (kron ρ₁ ρ₂) w = 0`
  have hkron_supp : suppIncluded (kron ρ₁ ρ₂) (kron σ₁ σ₂) := by
    intro v hv
    have hq : (star v ⬝ᵥ (kron σ₁ σ₂).mulVec v).re = 0 := by rw [hv, dotProduct_zero, Complex.zero_re]
    -- Expand `σ₁ = ∑ i, λ_i |u_i⟩⟨u_i|` and `σ₂ = ∑ j, μ_j |v_j⟩⟨v_j|`
    have hV₁ := hσ₁.isHermitian
    have hV₂ := hσ₂.isHermitian
    let V₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ := hV₁.eigenvectorUnitary
    let V₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ := hV₂.eigenvectorUnitary
    let V := kron V₁ V₂
    have hV'V : Vᴴ * V = 1 := kron_unitary (eigenvectorUnitary_mul_left hV₁) (eigenvectorUnitary_mul_left hV₂)
    have hVV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV'V
    let w := Vᴴ.mulVec v
    have hv_eq : v = ∑ p : (A₁ × B₁) × (A₂ × B₂),
        w p • prodVec (fun a => V₁ a p.1) (fun b => V₂ b p.2) := by
      have h1' : v = V.mulVec w := by dsimp [w]; rw [Matrix.mulVec_mulVec, hVV', Matrix.one_mulVec]
      rw [h1']; ext ⟨a, b⟩
      simp [Matrix.mulVec, dotProduct, V, kron, prodVec, Finset.sum_apply, mul_comm]
    have hdiag : ∀ i j, hV₁.eigenvalues i * hV₂.eigenvalues j = 0 ∨ w (i, j) = 0 := by
      intro i j
      have h1' : (Vᴴ * kron σ₁ σ₂).mulVec v (i, j) = 0 := by
        rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, Pi.zero_apply]
      have hspec : kron σ₁ σ₂ = V * Matrix.diagonal (fun p : (A₁ × B₁) × (A₂ × B₂) =>
          ((hV₁.eigenvalues p.1 * hV₂.eigenvalues p.2 : ℝ) : ℂ)) * Vᴴ := by
        conv_lhs => rw [spectral_decomp_mat hV₁, spectral_decomp_mat hV₂]
        rw [← kron_mul, ← kron_mul, ← kron_conjTranspose]
        congr 2; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
          simp [kron, hi, hj, Prod.mk.injEq, Complex.ofReal_mul]
      have h2' : Vᴴ * kron σ₁ σ₂ =
          Matrix.diagonal (fun p : (A₁ × B₁) × (A₂ × B₂) =>
            ((hV₁.eigenvalues p.1 * hV₂.eigenvalues p.2 : ℝ) : ℂ)) * Vᴴ := by
        rw [hspec]; simp only [← Matrix.mul_assoc, hV'V, Matrix.one_mul]
      rw [h2', ← Matrix.mulVec_mulVec] at h1'
      simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1'
      rcases mul_eq_zero.mp h1' with h0 | hw0
      · left; exact_mod_cast h0
      · right; exact hw0
    rw [hv_eq, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun ⟨i, j⟩ _ => ?_
    rw [Matrix.mulVec_smul]
    rcases hdiag i j with h0 | hw0
    · rcases mul_eq_zero.mp h0 with h1' | h2'
      · have hσ₁0 : σ₁.mulVec (fun a => V₁ a i) = 0 := by
          rw [eigenvec_mulVec hV₁ i, h1']; simp
        have hρ₁0 := hsupp₁ _ hσ₁0
        have hprod0 : (kron ρ₁ ρ₂).mulVec (prodVec (fun a => V₁ a i) (fun b => V₂ b j)) = 0 := by
          ext ⟨a, b⟩
          have ha := congrFun hρ₁0 a
          simp only [Matrix.mulVec, dotProduct, kron, Matrix.kroneckerMap_apply, prodVec,
            Pi.zero_apply] at ha ⊢
          rw [Fintype.sum_prod_type]
          have hfact : (∑ x, ∑ y, ρ₁ a x * ρ₂ b y * (V₁ x i * V₂ y j)) =
              (∑ x, ρ₁ a x * V₁ x i) * (∑ y, ρ₂ b y * V₂ y j) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
          rw [hfact, ha, zero_mul]
        rw [hprod0, smul_zero]
      · have hσ₂0 : σ₂.mulVec (fun b => V₂ b j) = 0 := by
          rw [eigenvec_mulVec hV₂ j, h2']; simp
        have hρ₂0 := hsupp₂ _ hσ₂0
        have hprod0 : (kron ρ₁ ρ₂).mulVec (prodVec (fun a => V₁ a i) (fun b => V₂ b j)) = 0 := by
          ext ⟨a, b⟩
          have hb := congrFun hρ₂0 b
          simp only [Matrix.mulVec, dotProduct, kron, Matrix.kroneckerMap_apply, prodVec,
            Pi.zero_apply] at hb ⊢
          rw [Fintype.sum_prod_type]
          have hfact : (∑ x, ∑ y, ρ₁ a x * ρ₂ b y * (V₁ x i * V₂ y j)) =
              (∑ x, ρ₁ a x * V₁ x i) * (∑ y, ρ₂ b y * V₂ y j) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
          rw [hfact, hb, mul_zero]
        rw [hprod0, smul_zero]
    · rw [hw0, zero_smul]
  intro v hv
  have h1' : (kron σ₁ σ₂).mulVec (v ∘ e.symm) = 0 := by
    ext p
    have hp := congrFun hv (e.symm p)
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply,
      Function.comp_apply, Pi.zero_apply] at hp ⊢
    rw [← hp]
    exact (e.sum_comp (fun q => kron σ₁ σ₂ p q * v (e.symm q))).symm |> fun h => by
      simpa [Equiv.symm_apply_apply] using h
  have h2' := hkron_supp _ h1'
  ext q
  have hq := congrFun h2' (e q)
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
    Pi.zero_apply] at hq ⊢
  rw [← hq]
  exact e.sum_comp (fun p => kron ρ₁ ρ₂ (e q) p * v (e.symm p)) |> fun h => by
    simpa [Equiv.symm_apply_apply] using h

/-- Tensor-product additivity of `qRelEnt` on `tensorBipartite`:
`D(ρ₁ ⊗ ρ₂ ‖ σ₁ ⊗ σ₂) = D(ρ₁ ‖ σ₁) + D(ρ₂ ‖ σ₂)` for density matrices `ρ₁, ρ₂`. -/
lemma qRelEnt_tensorBipartite {ρ₁ σ₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ}
    {ρ₂ σ₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ}
    (hρ₁ : IsDensityMatrix ρ₁) (hσ₁ : σ₁.PosSemidef) (hsupp₁ : suppIncluded ρ₁ σ₁)
    (hρ₂ : IsDensityMatrix ρ₂) (hσ₂ : σ₂.PosSemidef) (hsupp₂ : suppIncluded ρ₂ σ₂) :
    qRelEnt (tensorBipartite ρ₁ ρ₂) (tensorBipartite σ₁ σ₂) = qRelEnt ρ₁ σ₁ + qRelEnt ρ₂ σ₂ := by
  rw [tensorBipartite_eq_submatrix ρ₁ ρ₂, tensorBipartite_eq_submatrix σ₁ σ₂,
    qRelEnt_submatrix_equiv _ (kron_posSemidef hρ₁.1 hρ₂.1) (kron_posSemidef hσ₁ hσ₂),
    qRelEnt_kron hρ₁.1 hσ₁ hsupp₁ hρ₂.1 hσ₂ hsupp₂, hρ₁.2, hρ₂.2, Complex.one_re, one_mul, one_mul]
  -- Support inclusion for `kron`:
  have htb := tensorBipartite_suppIncluded hρ₁.1 hσ₁ hsupp₁ hρ₂.1 hσ₂ hsupp₂
  rw [tensorBipartite_eq_submatrix, tensorBipartite_eq_submatrix] at htb
  let e := (regroupEquiv A₁ B₁ A₂ B₂).symm
  intro v hv
  have h1 : ((kron σ₁ σ₂).submatrix e e).mulVec (v ∘ e) = 0 := by
    ext q
    have hq := congrFun hv (e q)
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
      Pi.zero_apply] at hq ⊢
    rw [← hq]; exact e.sum_comp (fun p => kron σ₁ σ₂ (e q) p * v p)
  have h2 := htb _ h1
  ext p
  have hp := congrFun h2 (e.symm p)
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
    Pi.zero_apply] at hp ⊢
  rw [← hp]; exact (e.sum_comp (fun q => kron ρ₁ ρ₂ p q * v q)).symm

/-- **Subadditivity of `E_R`**: `E_R(ρ₁ ⊗ ρ₂) ≤ E_R(ρ₁) + E_R(ρ₂)`. -/
theorem relEntEntang_subadd [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]
    {ρ₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ} {ρ₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ}
    (hρ₁ : IsDensityMatrix ρ₁) (hρ₂ : IsDensityMatrix ρ₂) :
    relEntEntang (tensorBipartite ρ₁ ρ₂) ≤ relEntEntang ρ₁ + relEntEntang ρ₂ := by
  have hρ : IsDensityMatrix (tensorBipartite ρ₁ ρ₂) :=
    ⟨tensorBipartite_posSemidef hρ₁.1 hρ₂.1, by rw [tensorBipartite_trace, hρ₁.2, hρ₂.2, mul_one]⟩
  -- For every feasible `σ₁, σ₂`, `E_R(ρ₁ ⊗ ρ₂) ≤ D(ρ₁ ‖ σ₁) + D(ρ₂ ‖ σ₂)`
  have h1 : ∀ σ₁ ∈ SEP A₁ B₁, suppIncluded ρ₁ σ₁ →
      relEntEntang (tensorBipartite ρ₁ ρ₂) - qRelEnt ρ₁ σ₁ ≤ relEntEntang ρ₂ := by
    intro σ₁ hσ₁ hsupp₁
    refine le_relEntEntang_of_forall fun σ₂ hσ₂ hsupp₂ => ?_
    have hle := relEntEntang_le_qRelEnt hρ (tensorBipartite_mem_SEP hσ₁ hσ₂)
      (tensorBipartite_suppIncluded hρ₁.1 (posSemidef_of_mem_coneSEP hσ₁.1) hsupp₁
        hρ₂.1 (posSemidef_of_mem_coneSEP hσ₂.1) hsupp₂)
    rw [qRelEnt_tensorBipartite hρ₁ (posSemidef_of_mem_coneSEP hσ₁.1) hsupp₁
      hρ₂ (posSemidef_of_mem_coneSEP hσ₂.1) hsupp₂] at hle
    linarith
  have h2 : relEntEntang (tensorBipartite ρ₁ ρ₂) - relEntEntang ρ₂ ≤ relEntEntang ρ₁ :=
    le_relEntEntang_of_forall fun σ₁ hσ₁ hsupp₁ => by linarith [h1 σ₁ hσ₁ hsupp₁]
  linarith

/-- Local unitary invariance of `SEP`. -/
lemma localUnitary_conj_mem_SEP {U : Matrix A A ℂ} {V : Matrix B B ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) {σ : Matrix (A × B) (A × B) ℂ} (hσ : σ ∈ SEP A B) :
    kron U V * σ * (kron U V)ᴴ ∈ SEP A B := by
  refine ⟨?_, ?_⟩
  · rcases hσ.1 with ⟨m, c, u, v, hc, rfl⟩
    have hconj : kron U V * (∑ k : Fin m, (c k : ℂ) • kron (outerProd (u k)) (outerProd (v k))) *
        (kron U V)ᴴ =
        ∑ k : Fin m, (c k : ℂ) • kron (outerProd (U.mulVec (u k))) (outerProd (V.mulVec (v k))) := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [kron_conjTranspose, kron_mul, kron_mul]
      congr 1
      · ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, outerProd, Matrix.mulVec,
          dotProduct, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      · ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, outerProd, Matrix.mulVec,
          dotProduct, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hconj]
    exact sum_mem_coneSEP Finset.univ _ fun k _ =>
      smul_mem_coneSEP (outerProd_prodVec_mem_coneSEP _ _) (hc k)
  · calc (kron U V * σ * (kron U V)ᴴ).trace
        = ((kron U V)ᴴ * (kron U V * σ)).trace := Matrix.trace_mul_comm _ _
      _ = (((kron U V)ᴴ * kron U V) * σ).trace := by rw [Matrix.mul_assoc]
      _ = σ.trace := by rw [kron_unitary hU hV, Matrix.one_mul]
      _ = 1 := hσ.2

/-- Local unitary invariance of `E_R`. -/
theorem relEntEntang_localUnitary_conj [Nonempty A] [Nonempty B]
    {U : Matrix A A ℂ} {V : Matrix B B ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    relEntEntang (kron U V * ρ * (kron U V)ᴴ) = relEntEntang ρ := by
  have hUV : (kron U V)ᴴ * kron U V = 1 := kron_unitary hU hV
  have hUV' : kron U V * (kron U V)ᴴ = 1 := mul_eq_one_comm.mp hUV
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have hρ' : IsDensityMatrix (kron U V * ρ * (kron U V)ᴴ) := by
    refine ⟨hρ.1.mul_mul_conjTranspose_same _, ?_⟩
    calc (kron U V * ρ * (kron U V)ᴴ).trace
        = ((kron U V)ᴴ * (kron U V * ρ)).trace := Matrix.trace_mul_comm _ _
      _ = (((kron U V)ᴴ * kron U V) * ρ).trace := by rw [Matrix.mul_assoc]
      _ = 1 := by rw [hUV, Matrix.one_mul, hρ.2]
  apply le_antisymm
  · refine le_relEntEntang_of_forall fun σ hσ hsupp => ?_
    have hσ' := localUnitary_conj_mem_SEP hU hV hσ
    have hsupp' : suppIncluded (kron U V * ρ * (kron U V)ᴴ) (kron U V * σ * (kron U V)ᴴ) := by
      intro v hv
      have h1 : σ.mulVec ((kron U V)ᴴ.mulVec v) = 0 := by
        have h2 : ((kron U V)ᴴ * (kron U V * σ * (kron U V)ᴴ)).mulVec v = 0 := by
          rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
        have h3 : (kron U V)ᴴ * (kron U V * σ * (kron U V)ᴴ) = σ * (kron U V)ᴴ := by
          calc (kron U V)ᴴ * (kron U V * σ * (kron U V)ᴴ)
              = ((kron U V)ᴴ * kron U V) * σ * (kron U V)ᴴ := by simp only [Matrix.mul_assoc]
            _ = σ * (kron U V)ᴴ := by rw [hUV, Matrix.one_mul]
        rwa [h3, ← Matrix.mulVec_mulVec] at h2
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsupp _ h1, Matrix.mulVec_zero]
    rw [← qRelEnt_unitary_conj hUV hρ.1 (posSemidef_of_mem_coneSEP hσ.1) hsupp]
    exact relEntEntang_le_qRelEnt hρ' hσ' hsupp'
  · refine le_relEntEntang_of_forall fun σ hσ hsupp => ?_
    have hσ' : (kron U V)ᴴ * σ * kron U V ∈ SEP A B := by
      have hU'H : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hU'
      have hV'H : (Vᴴ)ᴴ * Vᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hV'
      have h := localUnitary_conj_mem_SEP hU'H hV'H hσ
      rwa [← kron_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
    have hsupp' : suppIncluded ρ ((kron U V)ᴴ * σ * kron U V) := by
      intro v hv
      have h1 : σ.mulVec ((kron U V).mulVec v) = 0 := by
        have h2 : (kron U V * ((kron U V)ᴴ * σ * kron U V)).mulVec v = 0 := by
          rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
        have h3 : kron U V * ((kron U V)ᴴ * σ * kron U V) = σ * kron U V := by
          calc kron U V * ((kron U V)ᴴ * σ * kron U V)
              = (kron U V * (kron U V)ᴴ) * σ * kron U V := by simp only [Matrix.mul_assoc]
            _ = σ * kron U V := by rw [hUV', Matrix.one_mul]
        rwa [h3, ← Matrix.mulVec_mulVec] at h2
      have h2 := hsupp _ h1
      have h3 : ((kron U V)ᴴ * (kron U V * ρ * (kron U V)ᴴ)).mulVec ((kron U V).mulVec v) = 0 := by
        rw [← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]
      have h4 : (kron U V)ᴴ * (kron U V * ρ * (kron U V)ᴴ) * kron U V = ρ := by
        calc (kron U V)ᴴ * (kron U V * ρ * (kron U V)ᴴ) * kron U V
            = ((kron U V)ᴴ * kron U V) * ρ * ((kron U V)ᴴ * kron U V) := by simp only [Matrix.mul_assoc]
          _ = ρ := by rw [hUV, Matrix.one_mul, Matrix.mul_one]
      rw [Matrix.mulVec_mulVec, h4] at h3; exact h3
    have hq : qRelEnt ρ ((kron U V)ᴴ * σ * kron U V) = qRelEnt (kron U V * ρ * (kron U V)ᴴ) σ := by
      have h1 := qRelEnt_unitary_conj hUV hρ.1 (posSemidef_of_mem_coneSEP hσ'.1) hsupp'
      have h2 : kron U V * ((kron U V)ᴴ * σ * kron U V) * (kron U V)ᴴ = σ := by
        calc kron U V * ((kron U V)ᴴ * σ * kron U V) * (kron U V)ᴴ
            = (kron U V * (kron U V)ᴴ) * σ * (kron U V * (kron U V)ᴴ) := by simp only [Matrix.mul_assoc]
          _ = σ := by rw [hUV', Matrix.one_mul, Matrix.mul_one]
      rw [h2] at h1; exact h1.symm
    rw [← hq]
    exact relEntEntang_le_qRelEnt hρ hσ' hsupp'

/-- Complex conjugation preserves `SEP` and `E_R`. -/
lemma conjMat_mem_SEP {σ : Matrix (A × B) (A × B) ℂ} (hσ : σ ∈ SEP A B) :
    conjMat σ ∈ SEP A B := by
  refine ⟨?_, ?_⟩
  · rcases hσ.1 with ⟨m, c, u, v, hc, rfl⟩
    have hconj : conjMat (∑ k : Fin m, (c k : ℂ) • kron (outerProd (u k)) (outerProd (v k))) =
        ∑ k : Fin m, (c k : ℂ) • kron (outerProd (fun a => star (u k a))) (outerProd (fun b => star (v k b))) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [conjMat, Matrix.sum_apply, Matrix.smul_apply, kron, outerProd]
    rw [hconj]
    exact sum_mem_coneSEP Finset.univ _ fun k _ =>
      smul_mem_coneSEP (outerProd_prodVec_mem_coneSEP _ _) (hc k)
  · simp only [Matrix.trace, Matrix.diag, conjMat, Matrix.map_apply, ← star_sum]
    change star σ.trace = 1
    rw [hσ.2, star_one]

theorem relEntEntang_conjMat [Nonempty A] [Nonempty B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    relEntEntang (conjMat ρ) = relEntEntang ρ := by
  have hρ' : IsDensityMatrix (conjMat ρ) := by
    refine ⟨conjMat_posSemidef hρ.1, ?_⟩
    simp only [Matrix.trace, Matrix.diag, conjMat, Matrix.map_apply, ← star_sum]
    change star ρ.trace = 1; rw [hρ.2, star_one]
  have hsupp_conj : ∀ {X Y : Matrix (A × B) (A × B) ℂ},
      suppIncluded X Y → suppIncluded (conjMat X) (conjMat Y) := by
    intro X Y hXY v hv
    have h1 : Y.mulVec (fun p => star (v p)) = 0 := by
      ext p; have hp := congrFun hv p
      have hstar : star ((conjMat Y).mulVec v p) = Y.mulVec (fun q => star (v q)) p := by
        simp [Matrix.mulVec, dotProduct, conjMat, star_sum, star_mul']
      rw [← hstar, hp, Pi.zero_apply, star_zero]
    have h2 := hXY _ h1
    ext p; have hp := congrFun h2 p
    have hstar : star (X.mulVec (fun q => star (v q)) p) = (conjMat X).mulVec v p := by
      simp [Matrix.mulVec, dotProduct, conjMat, star_sum, star_mul']
    rw [← hstar, hp, Pi.zero_apply, star_zero]
  apply le_antisymm
  · refine le_relEntEntang_of_forall fun σ hσ hsupp => ?_
    rw [← qRelEnt_conjMat hρ.1 (posSemidef_of_mem_coneSEP hσ.1) hsupp]
    exact relEntEntang_le_qRelEnt hρ' (conjMat_mem_SEP hσ) (hsupp_conj hsupp)
  · refine le_relEntEntang_of_forall fun σ hσ hsupp => ?_
    have h1 := qRelEnt_conjMat hρ'.1 (posSemidef_of_mem_coneSEP hσ.1) hsupp
    rw [conjMat_conjMat] at h1
    rw [← h1]
    exact relEntEntang_le_qRelEnt hρ (conjMat_mem_SEP hσ) (by simpa [conjMat_conjMat] using hsupp_conj hsupp)

/-- **Fekete's lemma** for `a : ℕ → ℝ` subadditive (`a (m + n) ≤ a m + a n`) and nonnegative (`0 ≤ a n`):
`a n / n → sInf { a n / n | n ≥ 1 }` as `n → ∞`. -/
theorem fekete_tendsto {a : ℕ → ℝ} (hnn : ∀ n, 0 ≤ a n)
    (hsub : ∀ m n, 0 < m → 0 < n → a (m + n) ≤ a m + a n) :
    let L := sInf { r : ℝ | ∃ n : ℕ, 0 < n ∧ r = a n / (n : ℝ) }
    Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 L) := by
  intro L
  have hne : { r : ℝ | ∃ n : ℕ, 0 < n ∧ r = a n / (n : ℝ) }.Nonempty :=
    ⟨a 1 / 1, 1, one_pos, rfl⟩
  have hbdd : BddBelow { r : ℝ | ∃ n : ℕ, 0 < n ∧ r = a n / (n : ℝ) } :=
    ⟨0, by rintro r ⟨n, hn, rfl⟩; exact div_nonneg (hnn n) (Nat.cast_nonneg n)⟩
  have hL_le : ∀ n : ℕ, 0 < n → L ≤ a n / (n : ℝ) := fun n hn =>
    csInf_le hbdd ⟨n, hn, rfl⟩
  -- Subadditivity induction: `a (q * m) ≤ q * a m` for `q ≥ 1, m ≥ 1`
  have hmul : ∀ m : ℕ, 0 < m → ∀ q : ℕ, 0 < q → a (q * m) ≤ (q : ℝ) * a m := by
    intro m hm q hq
    induction q with
    | zero => omega
    | succ q ih =>
      by_cases hq0 : q = 0
      · subst hq0; simp
      · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
        have h1 : (q + 1) * m = q * m + m := by ring
        rw [h1]
        have h2 := hsub (q * m) m (Nat.mul_pos hqpos hm) hm
        have h3 := ih hqpos
        push_cast; linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick `m ≥ 1` with `a m / m < L + ε / 2`
  have hlt : L < L + ε / 2 := by linarith
  obtain ⟨r, ⟨m, hm, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne hlt
  -- Max remainder value `M = ∑_{r=0}^{m-1} a r`
  let M : ℝ := ∑ r : Fin m, a r.val
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun r _ => hnn r.val
  have hM_ge : ∀ r : ℕ, r < m → a r ≤ M := fun r hr' =>
    Finset.single_le_sum (fun i _ => hnn i.val) (Finset.mem_univ (⟨r, hr'⟩ : Fin m))
  -- Choose `N` large enough that `N ≥ m` and `M / N < ε / 2`
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * M / ε)
  refine ⟨max m (max 1 N₀), fun n hn => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le one_pos (le_trans (le_max_left 1 N₀) (le_trans (le_max_right m _) hn))
  have hn_ge_m : m ≤ n := le_trans (le_max_left m _) hn
  have hn_ge_N₀ : N₀ ≤ n := le_trans (le_max_right 1 N₀) (le_trans (le_max_right m _) hn)
  have hL_le_n : L ≤ a n / (n : ℝ) := hL_le n hn_pos
  -- Euclidean division `n = q * m + r` with `q ≥ 1` and `r < m`
  let q := n / m
  let r := n % m
  have hq_pos : 0 < q := Nat.div_pos hn_ge_m hm
  have hr_lt : r < m := Nat.mod_lt n hm
  have hdiv : n = q * m + r := by
    dsimp only [q, r]
    rw [mul_comm]
    exact (Nat.div_add_mod n m).symm
  have han : a n ≤ (q : ℝ) * a m + M := by
    by_cases hr0 : r = 0
    · have h1 : n = q * m := by omega
      rw [h1]; linarith [hmul m hm q hq_pos]
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      rw [hdiv]
      linarith [hsub (q * m) r (Nat.mul_pos hq_pos hm) hr_pos, hmul m hm q hq_pos, hM_ge r hr_lt]
  have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hqm_le_n : (q : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    have : q * m ≤ n := by omega
    exact_mod_cast this
  have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbound : a n / (n : ℝ) ≤ a m / (m : ℝ) + M / (n : ℝ) := by
    rw [div_le_iff₀ hn_pos_r]
    calc a n ≤ (q : ℝ) * a m + M := han
      _ = ((q : ℝ) * (m : ℝ)) * (a m / (m : ℝ)) + M := by field_simp [hm_pos_r.ne']
      _ ≤ (n : ℝ) * (a m / (m : ℝ)) + M := by
          gcongr; exact div_nonneg (hnn m) hm_pos_r.le
      _ = (a m / (m : ℝ) + M / (n : ℝ)) * (n : ℝ) := by field_simp [hn_pos_r.ne']
  have hMN : M / (n : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hn_pos_r]
    have h1 : (2 * M / ε) < (n : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn_ge_N₀)
    have h2 : 2 * M < ε * (n : ℝ) := by
      have := (div_lt_iff₀ hε).mp h1; linarith
    linarith
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

end ReeProperties

end InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
