import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.ReeProperties

/-!
# Regularized REE (`E_R^∞`), Bipartite Marginals, and Monotonicity under Partial Trace

Establishes:
- Bipartite relabeling invariance `relEntEntang_submatrix_bipartite`
- Positivity, density-matrix closure, and splitting of `bipartitePower n ρ`
- Fekete convergence `regRelEntEntang_tendsto`
- Subadditivity, nonnegativity, LU invariance, and complex-conjugation invariance of `E_R^∞`
- Bipartite marginals `marginal1` (`z_{A₁B₁}`) and `marginal2` (`z_{A₂B₂}`), and monotonicity
  of `E_R` and `E_R^∞` under discarding either bipartite slot.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

open InfoTheory

section ReeRegularized

variable {A B A₁ B₁ A₂ B₂ : Type*}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
  [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]

/-- Relabeling `A` and `B` independently preserves `ConeSEP`. -/
lemma submatrix_bipartite_mem_coneSEP (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂)
    {σ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ} (hσ : σ ∈ ConeSEP A₂ B₂) :
    σ.submatrix (Prod.map eA eB) (Prod.map eA eB) ∈ ConeSEP A₁ B₁ := by
  rcases hσ with ⟨m, c, u, v, hc, rfl⟩
  refine ⟨m, c, fun k a => u k (eA a), fun k b => v k (eB b), hc, ?_⟩
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, kron, outerProd]

lemma submatrix_bipartite_mem_SEP (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂)
    {σ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ} (hσ : σ ∈ SEP A₂ B₂) :
    σ.submatrix (Prod.map eA eB) (Prod.map eA eB) ∈ SEP A₁ B₁ := by
  refine ⟨submatrix_bipartite_mem_coneSEP eA eB hσ.1, ?_⟩
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  have h1 := (Equiv.prodCongr eA eB).sum_comp (fun p : A₂ × B₂ => σ p p)
  exact h1.trans hσ.2

lemma suppIncluded_submatrix_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) {X Y : Matrix J J ℂ} (h : suppIncluded X Y) :
    suppIncluded (X.submatrix e e) (Y.submatrix e e) := by
  intro v hv
  have h1 : Y.mulVec (v ∘ e.symm) = 0 := by
    ext j
    have hj := congrFun hv (e.symm j)
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply,
      Function.comp_apply, Pi.zero_apply] at hj ⊢
    rw [← hj]
    exact (e.sum_comp (fun j' => Y j j' * v (e.symm j'))).symm |> fun h' => by
      simpa [Equiv.symm_apply_apply] using h'
  have h2 := h _ h1
  ext i
  have hi := congrFun h2 (e i)
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
    Pi.zero_apply] at hi ⊢
  rw [← hi]
  exact e.sum_comp (fun j => X (e i) j * v (e.symm j)) |> fun h' => by
    simpa [Equiv.symm_apply_apply] using h'

/-- Relabeling `A` and `B` independently preserves `E_R`. -/
theorem relEntEntang_submatrix_bipartite [Nonempty A₁] [Nonempty B₁]
    (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂)
    {ρ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ} (hρ : IsDensityMatrix ρ) :
    relEntEntang (ρ.submatrix (Prod.map eA eB) (Prod.map eA eB)) = relEntEntang ρ := by
  haveI : Nonempty A₂ := ⟨eA (Classical.arbitrary A₁)⟩
  haveI : Nonempty B₂ := ⟨eB (Classical.arbitrary B₁)⟩
  let e : A₁ × B₁ ≃ A₂ × B₂ := Equiv.prodCongr eA eB
  have he_fn : (e : A₁ × B₁ → A₂ × B₂) = Prod.map eA eB := rfl
  have hρ' : IsDensityMatrix (ρ.submatrix e e) := by
    refine ⟨hρ.1.submatrix _, ?_⟩
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact (e.sum_comp (fun p => ρ p p)).trans hρ.2
  rw [← he_fn]
  apply le_antisymm
  · refine le_relEntEntang_of_forall fun σ hσ hsupp => ?_
    have hσ' : σ.submatrix e e ∈ SEP A₁ B₁ := submatrix_bipartite_mem_SEP eA eB hσ
    have hsupp' : suppIncluded (ρ.submatrix e e) (σ.submatrix e e) :=
      suppIncluded_submatrix_equiv e hsupp
    rw [← qRelEnt_submatrix_equiv e hρ.1 (posSemidef_of_mem_coneSEP hσ.1) hsupp]
    exact relEntEntang_le_qRelEnt hρ' hσ' hsupp'
  · refine le_relEntEntang_of_forall fun σ hσ hsupp => ?_
    have hσ' : σ.submatrix e.symm e.symm ∈ SEP A₂ B₂ :=
      submatrix_bipartite_mem_SEP eA.symm eB.symm hσ
    have hsupp' : suppIncluded ρ (σ.submatrix e.symm e.symm) := by
      have h1 := suppIncluded_submatrix_equiv e.symm hsupp
      have hρ_back : (ρ.submatrix e e).submatrix e.symm e.symm = ρ := by
        ext p q; simp [Matrix.submatrix_apply]
      rwa [hρ_back] at h1
    have hq : qRelEnt ρ (σ.submatrix e.symm e.symm) = qRelEnt (ρ.submatrix e e) σ := by
      have h1 := qRelEnt_submatrix_equiv e hρ.1 (posSemidef_of_mem_coneSEP hσ'.1) hsupp'
      have hσ_back : (σ.submatrix e.symm e.symm).submatrix e e = σ := by
        ext p q; simp [Matrix.submatrix_apply]
      rw [hσ_back] at h1; exact h1.symm
    rw [← hq]
    exact relEntEntang_le_qRelEnt hρ hσ' hsupp'

/-- Equivalence splitting `Fin (m + n) → X` into `(Fin m → X) × (Fin n → X)`. -/
def finAddFunEquiv (X : Type*) (m n : ℕ) : (Fin (m + n) → X) ≃ (Fin m → X) × (Fin n → X) where
  toFun f := (fun i => f (Fin.castAdd n i), fun j => f (Fin.natAdd m j))
  invFun p := Fin.addCases p.1 p.2
  left_inv f := by
    ext k
    refine Fin.addCases (fun i => by simp) (fun j => by simp) k
  right_inv p := by
    ext k <;> simp

lemma bipartitePower_add_eq_submatrix (m n : ℕ) (ρ : Matrix (A × B) (A × B) ℂ) :
    bipartitePower (m + n) ρ =
      (tensorBipartite (bipartitePower m ρ) (bipartitePower n ρ)).submatrix
        (Prod.map (finAddFunEquiv A m n) (finAddFunEquiv B m n))
        (Prod.map (finAddFunEquiv A m n) (finAddFunEquiv B m n)) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [bipartitePower, tensorBipartite, Matrix.submatrix_apply, Matrix.of_apply,
    Prod.map_apply, finAddFunEquiv, Equiv.coe_fn_mk]
  exact Fin.prod_univ_add (fun t => ρ (a₁ t, b₁ t) (a₂ t, b₂ t))

lemma bipartitePower_zero_eq_one (ρ : Matrix (A × B) (A × B) ℂ) :
    bipartitePower 0 ρ = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  have ha : a₁ = a₂ := Subsingleton.elim _ _
  have hb : b₁ = b₂ := Subsingleton.elim _ _
  subst ha; subst hb
  simp [bipartitePower]

lemma bipartitePower_one_eq_submatrix (ρ : Matrix (A × B) (A × B) ℂ) :
    bipartitePower 1 ρ =
      ρ.submatrix (Prod.map (Equiv.funUnique (Fin 1) A) (Equiv.funUnique (Fin 1) B))
                  (Prod.map (Equiv.funUnique (Fin 1) A) (Equiv.funUnique (Fin 1) B)) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [bipartitePower, Equiv.funUnique]

lemma bipartitePower_posSemidef (n : ℕ) {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) :
    (bipartitePower n ρ).PosSemidef := by
  induction n with
  | zero => rw [bipartitePower_zero_eq_one]; exact Matrix.PosSemidef.one
  | succ k ih =>
    rw [bipartitePower_add_eq_submatrix k 1 ρ]
    have h1psd : (bipartitePower 1 ρ).PosSemidef := by
      rw [bipartitePower_one_eq_submatrix]; exact hρ.submatrix _
    exact (tensorBipartite_posSemidef ih h1psd).submatrix _

lemma bipartitePower_isDensityMatrix (n : ℕ) {ρ : Matrix (A × B) (A × B) ℂ}
    (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (bipartitePower n ρ) :=
  ⟨bipartitePower_posSemidef n hρ.1, by rw [bipartitePower_trace, hρ.2, one_pow]⟩

lemma relEntEntang_bipartitePower_one [Nonempty A] [Nonempty B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    relEntEntang (bipartitePower 1 ρ) = relEntEntang ρ := by
  rw [bipartitePower_one_eq_submatrix]
  exact relEntEntang_submatrix_bipartite (Equiv.funUnique (Fin 1) A) (Equiv.funUnique (Fin 1) B) hρ

lemma relEntEntang_bipartitePower_subadd [Nonempty A] [Nonempty B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) (m n : ℕ) :
    relEntEntang (bipartitePower (m + n) ρ) ≤
      relEntEntang (bipartitePower m ρ) + relEntEntang (bipartitePower n ρ) := by
  rw [bipartitePower_add_eq_submatrix m n ρ,
    relEntEntang_submatrix_bipartite (finAddFunEquiv A m n) (finAddFunEquiv B m n)
      ⟨tensorBipartite_posSemidef (bipartitePower_posSemidef m hρ.1) (bipartitePower_posSemidef n hρ.1),
        by rw [tensorBipartite_trace, bipartitePower_trace, bipartitePower_trace, hρ.2, one_pow, one_pow, mul_one]⟩]
  exact relEntEntang_subadd (bipartitePower_isDensityMatrix m hρ) (bipartitePower_isDensityMatrix n hρ)

/-- **Fekete convergence for `E_R^∞`**: `E_R(ρ^{⊗n}) / n → E_R^∞(ρ)` as `n → ∞`. -/
theorem regRelEntEntang_tendsto [Nonempty A] [Nonempty B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    Tendsto (fun n : ℕ => relEntEntang (bipartitePower n ρ) / (n : ℝ)) atTop
      (𝓝 (regRelEntEntang ρ)) :=
  fekete_tendsto (fun n => relEntEntang_nonneg (bipartitePower_isDensityMatrix n hρ))
    (fun m n _ _ => relEntEntang_bipartitePower_subadd hρ m n)

lemma regRelEntEntang_nonneg [Nonempty A] [Nonempty B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ regRelEntEntang ρ := by
  unfold regRelEntEntang
  exact Real.sInf_nonneg fun r ⟨n, _, hr⟩ =>
    hr ▸ div_nonneg (relEntEntang_nonneg (bipartitePower_isDensityMatrix n hρ)) (Nat.cast_nonneg n)

lemma regRelEntEntang_le_div [Nonempty A] [Nonempty B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) {n : ℕ} (hn : 0 < n) :
    regRelEntEntang ρ ≤ relEntEntang (bipartitePower n ρ) / (n : ℝ) := by
  unfold regRelEntEntang
  refine csInf_le ⟨0, ?_⟩ ⟨n, hn, rfl⟩
  rintro r ⟨k, _, rfl⟩
  exact div_nonneg (relEntEntang_nonneg (bipartitePower_isDensityMatrix k hρ)) (Nat.cast_nonneg k)

lemma regRelEntEntang_le_relEntEntang [Nonempty A] [Nonempty B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    regRelEntEntang ρ ≤ relEntEntang ρ := by
  have h := regRelEntEntang_le_div hρ one_pos
  rwa [relEntEntang_bipartitePower_one hρ, Nat.cast_one, div_one] at h

/-- Relabeling invariance of `E_R^∞`. -/
theorem regRelEntEntang_submatrix_bipartite [Nonempty A₁] [Nonempty B₁]
    (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂)
    {ρ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ} (hρ : IsDensityMatrix ρ) :
    regRelEntEntang (ρ.submatrix (Prod.map eA eB) (Prod.map eA eB)) = regRelEntEntang ρ := by
  have hpow : ∀ n : ℕ,
      relEntEntang (bipartitePower n (ρ.submatrix (Prod.map eA eB) (Prod.map eA eB))) =
        relEntEntang (bipartitePower n ρ) := by
    intro n
    have heq : bipartitePower n (ρ.submatrix (Prod.map eA eB) (Prod.map eA eB)) =
        (bipartitePower n ρ).submatrix
          (Prod.map (Equiv.arrowCongr (Equiv.refl (Fin n)) eA)
                    (Equiv.arrowCongr (Equiv.refl (Fin n)) eB))
          (Prod.map (Equiv.arrowCongr (Equiv.refl (Fin n)) eA)
                    (Equiv.arrowCongr (Equiv.refl (Fin n)) eB)) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [bipartitePower, Matrix.submatrix_apply]
    rw [heq]
    exact relEntEntang_submatrix_bipartite _ _ (bipartitePower_isDensityMatrix n hρ)
  unfold regRelEntEntang
  simp only [hpow]

/-- Equivalence splitting `Fin n → X × Y` into `(Fin n → X) × (Fin n → Y)`. -/
def funProdEquiv (X Y : Type*) (n : ℕ) : (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) where
  toFun f := (fun t => (f t).1, fun t => (f t).2)
  invFun p t := (p.1 t, p.2 t)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Subadditivity of `E_R^∞`**: `E_R^∞(ρ₁ ⊗ ρ₂) ≤ E_R^∞(ρ₁) + E_R^∞(ρ₂)`. -/
theorem regRelEntEntang_subadd [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]
    {ρ₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ} {ρ₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ}
    (hρ₁ : IsDensityMatrix ρ₁) (hρ₂ : IsDensityMatrix ρ₂) :
    regRelEntEntang (tensorBipartite ρ₁ ρ₂) ≤ regRelEntEntang ρ₁ + regRelEntEntang ρ₂ := by
  have hρ : IsDensityMatrix (tensorBipartite ρ₁ ρ₂) :=
    ⟨tensorBipartite_posSemidef hρ₁.1 hρ₂.1, by rw [tensorBipartite_trace, hρ₁.2, hρ₂.2, mul_one]⟩
  have hle : ∀ n : ℕ, 0 < n →
      relEntEntang (bipartitePower n (tensorBipartite ρ₁ ρ₂)) / (n : ℝ) ≤
        relEntEntang (bipartitePower n ρ₁) / (n : ℝ) +
          relEntEntang (bipartitePower n ρ₂) / (n : ℝ) := by
    intro n hn
    have hsplit : bipartitePower n (tensorBipartite ρ₁ ρ₂) =
        (tensorBipartite (bipartitePower n ρ₁) (bipartitePower n ρ₂)).submatrix
          (Prod.map (funProdEquiv A₁ A₂ n) (funProdEquiv B₁ B₂ n))
          (Prod.map (funProdEquiv A₁ A₂ n) (funProdEquiv B₁ B₂ n)) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [bipartitePower, tensorBipartite, Matrix.submatrix_apply, Matrix.of_apply,
        Prod.map_apply, funProdEquiv, Equiv.coe_fn_mk]
      exact Finset.prod_mul_distrib
    rw [hsplit, relEntEntang_submatrix_bipartite _ _
      ⟨tensorBipartite_posSemidef (bipartitePower_posSemidef n hρ₁.1) (bipartitePower_posSemidef n hρ₂.1),
        by simp [tensorBipartite_trace, bipartitePower_trace, hρ₁.2, hρ₂.2]⟩]
    have hsub := relEntEntang_subadd (bipartitePower_isDensityMatrix n hρ₁)
      (bipartitePower_isDensityMatrix n hρ₂)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc relEntEntang (tensorBipartite (bipartitePower n ρ₁) (bipartitePower n ρ₂)) / (n : ℝ)
        ≤ (relEntEntang (bipartitePower n ρ₁) + relEntEntang (bipartitePower n ρ₂)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hsub hn_pos.le
      _ = relEntEntang (bipartitePower n ρ₁) / (n : ℝ) +
            relEntEntang (bipartitePower n ρ₂) / (n : ℝ) := add_div _ _ _
  exact le_of_tendsto_of_tendsto (regRelEntEntang_tendsto hρ)
    ((regRelEntEntang_tendsto hρ₁).add (regRelEntEntang_tendsto hρ₂))
    (eventually_atTop.mpr ⟨1, fun n hn => hle n hn⟩)

/-- Complex conjugation invariance of `E_R^∞`. -/
theorem regRelEntEntang_conjMat [Nonempty A] [Nonempty B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    regRelEntEntang (conjMat ρ) = regRelEntEntang ρ := by
  have hpow : ∀ n : ℕ, bipartitePower n (conjMat ρ) = conjMat (bipartitePower n ρ) := by
    intro n; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [bipartitePower, conjMat, map_prod]
  unfold regRelEntEntang
  simp only [hpow]
  have hE : ∀ n : ℕ, relEntEntang (conjMat (bipartitePower n ρ)) = relEntEntang (bipartitePower n ρ) :=
    fun n => relEntEntang_conjMat (bipartitePower_isDensityMatrix n hρ)
  simp only [hE]

/-- Local unitary invariance of `E_R^∞`. -/
theorem regRelEntEntang_localUnitary_conj [Nonempty A] [Nonempty B]
    {U : Matrix A A ℂ} {V : Matrix B B ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    regRelEntEntang (kron U V * ρ * (kron U V)ᴴ) = regRelEntEntang ρ := by
  have hpow : ∀ n : ℕ,
      bipartitePower n (kron U V * ρ * (kron U V)ᴴ) =
        kron (matPower n U) (matPower n V) * bipartitePower n ρ *
          (kron (matPower n U) (matPower n V))ᴴ := by
    intro n
    have hUV : bipartitePower n (kron U V) = kron (matPower n U) (matPower n V) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [bipartitePower, kron, Matrix.kroneckerMap_apply, matPower, Matrix.of_apply]
      exact Finset.prod_mul_distrib
    have hUVH : bipartitePower n (kron U V)ᴴ = (kron (matPower n U) (matPower n V))ᴴ := by
      rw [← hUV]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [bipartitePower, Matrix.conjTranspose_apply, map_prod]
    rw [← bipartitePower_mul, ← bipartitePower_mul, hUV, hUVH]
  have hmatU : ∀ n : ℕ, (matPower n U)ᴴ * matPower n U = 1 := by
    intro n; ext a₁ a₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matPower, Matrix.of_apply,
      Matrix.one_apply, star_prod]
    calc ∑ f : Fin n → A, (∏ t, star (U (f t) (a₁ t))) * (∏ t, U (f t) (a₂ t))
        = ∑ f : Fin n → A, ∏ t, star (U (f t) (a₁ t)) * U (f t) (a₂ t) :=
          Finset.sum_congr rfl fun f _ => (Finset.prod_mul_distrib).symm
      _ = ∏ t : Fin n, ∑ a : A, star (U a (a₁ t)) * U a (a₂ t) :=
          (Fintype.prod_sum (fun (t : Fin n) (a : A) => star (U a (a₁ t)) * U a (a₂ t))).symm
      _ = ∏ t : Fin n, (if a₁ t = a₂ t then (1 : ℂ) else 0) := by
          refine Finset.prod_congr rfl fun t _ => ?_
          have h := congrFun (congrFun hU (a₁ t)) (a₂ t)
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      _ = if a₁ = a₂ then 1 else 0 := by
          by_cases heq : a₁ = a₂
          · subst heq; simp
          · rw [if_neg heq]
            obtain ⟨t, ht⟩ : ∃ t, a₁ t ≠ a₂ t := by
              by_contra h; push_neg at h; exact heq (funext h)
            exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)
  have hmatV : ∀ n : ℕ, (matPower n V)ᴴ * matPower n V = 1 := by
    intro n; ext b₁ b₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matPower, Matrix.of_apply,
      Matrix.one_apply, star_prod]
    calc ∑ f : Fin n → B, (∏ t, star (V (f t) (b₁ t))) * (∏ t, V (f t) (b₂ t))
        = ∑ f : Fin n → B, ∏ t, star (V (f t) (b₁ t)) * V (f t) (b₂ t) :=
          Finset.sum_congr rfl fun f _ => (Finset.prod_mul_distrib).symm
      _ = ∏ t : Fin n, ∑ b : B, star (V b (b₁ t)) * V b (b₂ t) :=
          (Fintype.prod_sum (fun (t : Fin n) (b : B) => star (V b (b₁ t)) * V b (b₂ t))).symm
      _ = ∏ t : Fin n, (if b₁ t = b₂ t then (1 : ℂ) else 0) := by
          refine Finset.prod_congr rfl fun t _ => ?_
          have h := congrFun (congrFun hV (b₁ t)) (b₂ t)
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      _ = if b₁ = b₂ then 1 else 0 := by
          by_cases heq : b₁ = b₂
          · subst heq; simp
          · rw [if_neg heq]
            obtain ⟨t, ht⟩ : ∃ t, b₁ t ≠ b₂ t := by
              by_contra h; push_neg at h; exact heq (funext h)
            exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)
  unfold regRelEntEntang
  simp only [hpow]
  have hE : ∀ n : ℕ,
      relEntEntang (kron (matPower n U) (matPower n V) * bipartitePower n ρ *
        (kron (matPower n U) (matPower n V))ᴴ) =
        relEntEntang (bipartitePower n ρ) :=
    fun n => relEntEntang_localUnitary_conj (hmatU n) (hmatV n) (bipartitePower_isDensityMatrix n hρ)
  simp only [hE]

/-! ### Bipartite Marginals and Monotonicity under Partial Trace -/

/-- First bipartite marginal `z_{A₁B₁} = Tr_{A₂B₂}(z)`. -/
def marginal1 (z : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ) :
    Matrix (A₁ × B₁) (A₁ × B₁) ℂ :=
  partialTraceRight (z.submatrix (regroupEquiv A₁ B₁ A₂ B₂) (regroupEquiv A₁ B₁ A₂ B₂))

/-- Second bipartite marginal `z_{A₂B₂} = Tr_{A₁B₁}(z)`. -/
def marginal2 (z : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ) :
    Matrix (A₂ × B₂) (A₂ × B₂) ℂ :=
  partialTraceLeft (z.submatrix (regroupEquiv A₁ B₁ A₂ B₂) (regroupEquiv A₁ B₁ A₂ B₂))

/-- Data processing for `partialTraceLeft`. -/
theorem qRelEnt_partialTraceLeft_le [Nonempty A]
    {ρ σ : Matrix (A × B) (A × B) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hsupp : suppIncluded ρ σ) :
    qRelEnt (partialTraceLeft ρ) (partialTraceLeft σ) ≤ qRelEnt ρ σ := by
  have hpt : ∀ M : Matrix (A × B) (A × B) ℂ,
      partialTraceLeft M = partialTraceRight (M.submatrix (Equiv.prodComm B A) (Equiv.prodComm B A)) := by
    intro M; ext b₁ b₂; rfl
  rw [hpt ρ, hpt σ]
  have h1 := qRelEnt_partialTraceRight_le (hρ.submatrix _) (hσ.submatrix _)
    (suppIncluded_submatrix_equiv (Equiv.prodComm B A) hsupp)
  rwa [qRelEnt_submatrix_equiv (Equiv.prodComm B A) hρ hσ hsupp] at h1

private lemma sum_quad_prodVec_single (M : Matrix (A × B) (A × B) ℂ) (v : A → ℂ) :
    ∑ b : B, (star (prodVec v (Pi.single b 1)) ⬝ᵥ M.mulVec (prodVec v (Pi.single b 1))) =
      star v ⬝ᵥ (partialTraceRight M).mulVec v := by
  have hterm : ∀ b : B,
      star (prodVec v (Pi.single b 1)) ⬝ᵥ M.mulVec (prodVec v (Pi.single b 1)) =
        ∑ a₁ : A, ∑ a₂ : A, star (v a₁) * M (a₁, b) (a₂, b) * v a₂ := by
    intro b
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, prodVec, Fintype.sum_prod_type, star_mul']
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_eq_single b]
    · simp only [Pi.single_eq_same, star_one, mul_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_eq_single b]
      · simp [Pi.single_eq_same]; ring
      · intro b' _ hb'; simp [Pi.single_eq_of_ne hb']
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro b' _ hb'; simp [Pi.single_eq_of_ne hb']
    · intro h; exact absurd (Finset.mem_univ b) h
  simp_rw [hterm]
  simp only [dotProduct, Matrix.mulVec, partialTraceRight, Matrix.of_apply, Pi.star_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  refine Finset.sum_congr rfl fun b _ => by ring

lemma partialTraceRight_posSemidef {M : Matrix (A × B) (A × B) ℂ} (hM : M.PosSemidef) :
    (partialTraceRight M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext a₁ a₂
    simp only [Matrix.conjTranspose_apply, partialTraceRight, Matrix.of_apply, star_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h := congrFun (congrFun hM.isHermitian.eq (a₁, b)) (a₂, b)
    simpa [Matrix.conjTranspose_apply] using h
  · rw [← sum_quad_prodVec_single]
    exact Finset.sum_nonneg fun b _ => hM.dotProduct_mulVec_nonneg _

lemma partialTraceLeft_posSemidef {M : Matrix (A × B) (A × B) ℂ} (hM : M.PosSemidef) :
    (partialTraceLeft M).PosSemidef := by
  have hpt : partialTraceLeft M =
      partialTraceRight (M.submatrix (Equiv.prodComm B A) (Equiv.prodComm B A)) := by
    ext b₁ b₂; rfl
  rw [hpt]; exact partialTraceRight_posSemidef (hM.submatrix _)

lemma partialTraceLeft_trace (M : Matrix (A × B) (A × B) ℂ) :
    (partialTraceLeft M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTraceLeft, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma partialTraceRight_trace (M : Matrix (A × B) (A × B) ℂ) :
    (partialTraceRight M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTraceRight, Matrix.of_apply, Fintype.sum_prod_type]

lemma marginal1_isDensityMatrix {z : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ}
    (hz : IsDensityMatrix z) : IsDensityMatrix (marginal1 z) := by
  refine ⟨partialTraceRight_posSemidef (hz.1.submatrix _), ?_⟩
  rw [marginal1, partialTraceRight_trace]
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact ((regroupEquiv A₁ B₁ A₂ B₂).sum_comp (fun p => z p p)).trans hz.2

lemma marginal2_isDensityMatrix {z : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ}
    (hz : IsDensityMatrix z) : IsDensityMatrix (marginal2 z) := by
  refine ⟨partialTraceLeft_posSemidef (hz.1.submatrix _), ?_⟩
  rw [marginal2, partialTraceLeft_trace]
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact ((regroupEquiv A₁ B₁ A₂ B₂).sum_comp (fun p => z p p)).trans hz.2

lemma marginal1_mem_coneSEP {σ : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ}
    (hσ : σ ∈ ConeSEP (A₁ × A₂) (B₁ × B₂)) :
    marginal1 σ ∈ ConeSEP A₁ B₁ := by
  rcases hσ with ⟨m, c, u, v, hc, rfl⟩
  have hEq : marginal1 (∑ k : Fin m, (c k : ℂ) • kron (outerProd (u k)) (outerProd (v k))) =
      ∑ k : Fin m, ∑ a₂ : A₂, ∑ b₂ : B₂,
        (c k : ℂ) • kron (outerProd (fun a₁ => u k (a₁, a₂))) (outerProd (fun b₁ => v k (b₁, b₂))) := by
    ext ⟨a₁, b₁⟩ ⟨a₁', b₁'⟩
    simp only [marginal1, partialTraceRight, Matrix.of_apply, Matrix.submatrix_apply,
      regroupEquiv, Equiv.coe_fn_mk, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      kron, Matrix.kroneckerMap_apply, outerProd]
    rw [Fintype.sum_prod_type]
    calc ∑ a₂ : A₂, ∑ b₂ : B₂, ∑ k : Fin m,
          (c k : ℂ) * (u k (a₁, a₂) * star (u k (a₁', a₂)) * (v k (b₁, b₂) * star (v k (b₁', b₂))))
        = ∑ a₂ : A₂, ∑ k : Fin m, ∑ b₂ : B₂,
          (c k : ℂ) * (u k (a₁, a₂) * star (u k (a₁', a₂)) * (v k (b₁, b₂) * star (v k (b₁', b₂)))) :=
          Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm
      _ = ∑ k : Fin m, ∑ a₂ : A₂, ∑ b₂ : B₂,
          (c k : ℂ) * (u k (a₁, a₂) * star (u k (a₁', a₂)) * (v k (b₁, b₂) * star (v k (b₁', b₂)))) :=
          Finset.sum_comm
  rw [hEq]
  exact sum_mem_coneSEP Finset.univ _ fun k _ =>
    sum_mem_coneSEP Finset.univ _ fun a₂ _ =>
      sum_mem_coneSEP Finset.univ _ fun b₂ _ =>
        smul_mem_coneSEP (outerProd_prodVec_mem_coneSEP _ _) (hc k)

lemma marginal2_mem_coneSEP {σ : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ}
    (hσ : σ ∈ ConeSEP (A₁ × A₂) (B₁ × B₂)) :
    marginal2 σ ∈ ConeSEP A₂ B₂ := by
  rcases hσ with ⟨m, c, u, v, hc, rfl⟩
  have hEq : marginal2 (∑ k : Fin m, (c k : ℂ) • kron (outerProd (u k)) (outerProd (v k))) =
      ∑ k : Fin m, ∑ a₁ : A₁, ∑ b₁ : B₁,
        (c k : ℂ) • kron (outerProd (fun a₂ => u k (a₁, a₂))) (outerProd (fun b₂ => v k (b₁, b₂))) := by
    ext ⟨a₂, b₂⟩ ⟨a₂', b₂'⟩
    simp only [marginal2, partialTraceLeft, Matrix.of_apply, Matrix.submatrix_apply,
      regroupEquiv, Equiv.coe_fn_mk, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      kron, Matrix.kroneckerMap_apply, outerProd]
    rw [Fintype.sum_prod_type]
    calc ∑ a₁ : A₁, ∑ b₁ : B₁, ∑ k : Fin m,
          (c k : ℂ) * (u k (a₁, a₂) * star (u k (a₁, a₂')) * (v k (b₁, b₂) * star (v k (b₁, b₂'))))
        = ∑ a₁ : A₁, ∑ k : Fin m, ∑ b₁ : B₁,
          (c k : ℂ) * (u k (a₁, a₂) * star (u k (a₁, a₂')) * (v k (b₁, b₂) * star (v k (b₁, b₂')))) :=
          Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
      _ = ∑ k : Fin m, ∑ a₁ : A₁, ∑ b₁ : B₁,
          (c k : ℂ) * (u k (a₁, a₂) * star (u k (a₁, a₂')) * (v k (b₁, b₂) * star (v k (b₁, b₂')))) :=
          Finset.sum_comm
  rw [hEq]
  exact sum_mem_coneSEP Finset.univ _ fun k _ =>
    sum_mem_coneSEP Finset.univ _ fun a₁ _ =>
      sum_mem_coneSEP Finset.univ _ fun b₁ _ =>
        smul_mem_coneSEP (outerProd_prodVec_mem_coneSEP _ _) (hc k)

lemma marginal1_mem_SEP {σ : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ}
    (hσ : σ ∈ SEP (A₁ × A₂) (B₁ × B₂)) : marginal1 σ ∈ SEP A₁ B₁ :=
  ⟨marginal1_mem_coneSEP hσ.1, (marginal1_isDensityMatrix (isDensityMatrix_of_mem_SEP hσ)).2⟩

lemma marginal2_mem_SEP {σ : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ}
    (hσ : σ ∈ SEP (A₁ × A₂) (B₁ × B₂)) : marginal2 σ ∈ SEP A₂ B₂ :=
  ⟨marginal2_mem_coneSEP hσ.1, (marginal2_isDensityMatrix (isDensityMatrix_of_mem_SEP hσ)).2⟩

lemma suppIncluded_partialTraceRight {ρ σ : Matrix (A × B) (A × B) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hsupp : suppIncluded ρ σ) :
    suppIncluded (partialTraceRight ρ) (partialTraceRight σ) := by
  intro v hv
  have hsum0 : ∑ b : B, (star (prodVec v (Pi.single b 1)) ⬝ᵥ σ.mulVec (prodVec v (Pi.single b 1))).re = 0 := by
    rw [← Complex.re_sum, sum_quad_prodVec_single, hv, dotProduct_zero, Complex.zero_re]
  have hterm0 : ∀ b : B, (star (prodVec v (Pi.single b 1)) ⬝ᵥ σ.mulVec (prodVec v (Pi.single b 1))).re = 0 := by
    have hnn : ∀ b ∈ Finset.univ, 0 ≤ (star (prodVec v (Pi.single b 1)) ⬝ᵥ σ.mulVec (prodVec v (Pi.single b 1))).re :=
      fun b _ => hσ.re_dotProduct_nonneg _
    intro b
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 b (Finset.mem_univ b)
  have hρ_zero : ∀ b : B, ρ.mulVec (prodVec v (Pi.single b 1)) = 0 := fun b =>
    hsupp _ (posSemidef_mulVec_eq_zero_of_quad_eq_zero hσ (hterm0 b))
  have hquad_ρ : (star v ⬝ᵥ (partialTraceRight ρ).mulVec v).re = 0 := by
    rw [← sum_quad_prodVec_single]
    simp [hρ_zero]
  exact posSemidef_mulVec_eq_zero_of_quad_eq_zero (partialTraceRight_posSemidef hρ) hquad_ρ

lemma suppIncluded_partialTraceLeft {ρ σ : Matrix (A × B) (A × B) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hsupp : suppIncluded ρ σ) :
    suppIncluded (partialTraceLeft ρ) (partialTraceLeft σ) := by
  have hpt : ∀ M : Matrix (A × B) (A × B) ℂ,
      partialTraceLeft M = partialTraceRight (M.submatrix (Equiv.prodComm B A) (Equiv.prodComm B A)) := by
    intro M; ext b₁ b₂; rfl
  rw [hpt ρ, hpt σ]
  exact suppIncluded_partialTraceRight (hρ.submatrix _) (hσ.submatrix _)
    (suppIncluded_submatrix_equiv (Equiv.prodComm B A) hsupp)

/-- **Monotonicity of `E_R` under discarding the second bipartite slot**: `E_R(z_{A₁B₁}) ≤ E_R(z)`. -/
theorem relEntEntang_marginal1_le [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]
    {z : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ}
    (hz : IsDensityMatrix z) :
    relEntEntang (marginal1 z) ≤ relEntEntang z := by
  refine le_relEntEntang_of_forall fun σ hσ hsupp => ?_
  have hσ_psd := posSemidef_of_mem_coneSEP hσ.1
  have h1 := relEntEntang_le_qRelEnt (marginal1_isDensityMatrix hz) (marginal1_mem_SEP hσ)
    (suppIncluded_partialTraceRight (hz.1.submatrix _) (hσ_psd.submatrix _)
      (suppIncluded_submatrix_equiv (regroupEquiv A₁ B₁ A₂ B₂) hsupp))
  have h2 := qRelEnt_partialTraceRight_le (hz.1.submatrix _) (hσ_psd.submatrix _)
    (suppIncluded_submatrix_equiv (regroupEquiv A₁ B₁ A₂ B₂) hsupp)
  rw [qRelEnt_submatrix_equiv (regroupEquiv A₁ B₁ A₂ B₂) hz.1 hσ_psd hsupp] at h2
  exact le_trans h1 h2

/-- **Monotonicity of `E_R` under discarding the first bipartite slot**: `E_R(z_{A₂B₂}) ≤ E_R(z)`. -/
theorem relEntEntang_marginal2_le [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]
    {z : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ}
    (hz : IsDensityMatrix z) :
    relEntEntang (marginal2 z) ≤ relEntEntang z := by
  refine le_relEntEntang_of_forall fun σ hσ hsupp => ?_
  have hσ_psd := posSemidef_of_mem_coneSEP hσ.1
  have h1 := relEntEntang_le_qRelEnt (marginal2_isDensityMatrix hz) (marginal2_mem_SEP hσ)
    (suppIncluded_partialTraceLeft (hz.1.submatrix _) (hσ_psd.submatrix _)
      (suppIncluded_submatrix_equiv (regroupEquiv A₁ B₁ A₂ B₂) hsupp))
  have h2 := qRelEnt_partialTraceLeft_le (hz.1.submatrix _) (hσ_psd.submatrix _)
    (suppIncluded_submatrix_equiv (regroupEquiv A₁ B₁ A₂ B₂) hsupp)
  rw [qRelEnt_submatrix_equiv (regroupEquiv A₁ B₁ A₂ B₂) hz.1 hσ_psd hsupp] at h2
  exact le_trans h1 h2

/-- `marginal2 (bipartitePower n z)` is `bipartitePower n (marginal2 z)` up to relabeling. -/
lemma bipartitePower_marginal2_eq (n : ℕ)
    (z : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ) :
    bipartitePower n (marginal2 z) =
      marginal2 ((bipartitePower n z).submatrix
        (Prod.map (funProdEquiv A₁ A₂ n).symm (funProdEquiv B₁ B₂ n).symm)
        (Prod.map (funProdEquiv A₁ A₂ n).symm (funProdEquiv B₁ B₂ n).symm)) := by
  ext ⟨a₂, b₂⟩ ⟨a₂', b₂'⟩
  simp only [bipartitePower, marginal2, partialTraceLeft, Matrix.of_apply, Matrix.submatrix_apply,
    regroupEquiv, Equiv.coe_fn_mk, Prod.map_apply, funProdEquiv, Equiv.coe_fn_symm_mk]
  calc ∏ t : Fin n, ∑ p : A₁ × B₁, z ((p.1, a₂ t), (p.2, b₂ t)) ((p.1, a₂' t), (p.2, b₂' t))
      = ∑ f : Fin n → A₁ × B₁,
          ∏ t : Fin n, z (((f t).1, a₂ t), ((f t).2, b₂ t)) (((f t).1, a₂' t), ((f t).2, b₂' t)) :=
        Fintype.prod_sum _
    _ = ∑ p : (Fin n → A₁) × (Fin n → B₁),
          ∏ t : Fin n, z ((p.1 t, a₂ t), (p.2 t, b₂ t)) ((p.1 t, a₂' t), (p.2 t, b₂' t)) :=
        ((funProdEquiv A₁ B₁ n).symm.sum_comp _).symm

/-- **Monotonicity of `E_R^∞` under discarding the first bipartite slot**: `E_R^∞(z_{A₂B₂}) ≤ E_R^∞(z)`. -/
theorem regRelEntEntang_marginal2_le [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]
    {z : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ}
    (hz : IsDensityMatrix z) :
    regRelEntEntang (marginal2 z) ≤ regRelEntEntang z := by
  have hle : ∀ n : ℕ, 0 < n →
      relEntEntang (bipartitePower n (marginal2 z)) / (n : ℝ) ≤
        relEntEntang (bipartitePower n z) / (n : ℝ) := by
    intro n _
    rw [bipartitePower_marginal2_eq n z]
    have hzn := bipartitePower_isDensityMatrix n hz
    let eA := (funProdEquiv A₁ A₂ n).symm
    let eB := (funProdEquiv B₁ B₂ n).symm
    have hzn' : IsDensityMatrix ((bipartitePower n z).submatrix (Prod.map eA eB) (Prod.map eA eB)) := by
      refine ⟨hzn.1.submatrix _, ?_⟩
      simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
      exact ((Equiv.prodCongr eA eB).sum_comp (fun p => bipartitePower n z p p)).trans hzn.2
    have h1 := relEntEntang_marginal2_le hzn'
    rw [relEntEntang_submatrix_bipartite eA eB hzn] at h1
    exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg n)
  exact le_of_tendsto_of_tendsto (regRelEntEntang_tendsto (marginal2_isDensityMatrix hz))
    (regRelEntEntang_tendsto hz) (eventually_atTop.mpr ⟨1, fun n hn => hle n hn⟩)

end ReeRegularized

end InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
