import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.ChanEF
import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.Kraft

/-!
# Heralded channels: strong additivity of the entanglement of formation
-/

open scoped BigOperators Matrix ComplexOrder Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc

open InfoTheory

variable {A D₀ D₁ R κ : Type} [Fintype A] [DecidableEq A] [Fintype D₀] [DecidableEq D₀]
  [Fintype D₁] [DecidableEq D₁] [Fintype R] [DecidableEq R] [Fintype κ]

/-- Kraus family of `σ ↦ K₀ σ K₀ᴴ ⊕ ∑ ⟨a_μ|σ|a_μ⟩ |b_μ⟩⟨b_μ|`. -/
def herK (K₀ : Matrix D₀ A ℂ) (b : κ → D₁ → ℂ) (a : κ → A → ℂ) :
    Option κ → Matrix (D₀ ⊕ D₁) A ℂ
  | none => Matrix.of fun d x => Sum.elim (fun d => K₀ d x) (fun _ => 0) d
  | some μ => Matrix.of fun d x => Sum.elim (fun _ => 0) (fun e => b μ e * star (a μ x)) d

/-- The heralded channel `σ ↦ K₀ σ K₀ᴴ ⊕ E(σ)` with `E` entanglement breaking, that is, a
completely positive map with rank-one Kraus operators `|b_μ⟩⟨a_μ|`. -/
def her (K₀ : Matrix D₀ A ℂ) (b : κ → D₁ → ℂ) (a : κ → A → ℂ)
    (h : ∑ i, (herK K₀ b a i)ᴴ * herK K₀ b a i = 1) : Chan A (D₀ ⊕ D₁) where
  κ := Option κ
  K := herK K₀ b a
  tp := h

/-- The map implemented by `her`. -/
theorem her_app (K₀ : Matrix D₀ A ℂ) (b : κ → D₁ → ℂ) (a : κ → A → ℂ)
    (h : ∑ i, (herK K₀ b a i)ᴴ * herK K₀ b a i = 1) (σ : Matrix A A ℂ) :
    (her K₀ b a h).app σ = Matrix.fromBlocks (K₀ * σ * K₀ᴴ) 0 0
      (∑ μ, (star (a μ) ⬝ᵥ (σ *ᵥ a μ)) • Matrix.vecMulVec (b μ) (star (b μ))) := by
  change ∑ i : Option κ, herK K₀ b a i * σ * (herK K₀ b a i)ᴴ = _
  rw [Fintype.sum_option]
  ext x y
  rcases x with x | x <;> rcases y with y | y
  · simp [herK, Matrix.mul_apply, Matrix.sum_apply]
  · simp [herK, Matrix.mul_apply, Matrix.sum_apply]
  · simp [herK, Matrix.mul_apply, Matrix.sum_apply]
  · simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Pi.star_apply]
    have h0 : (herK K₀ b a none * σ * (herK K₀ b a none)ᴴ) (Sum.inr x) (Sum.inr y) = 0 := by
      simp [herK, Matrix.mul_apply]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [herK, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Sum.elim_inr,
      star_mul', star_star, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {K₀ : Matrix D₀ A ℂ} {b : κ → D₁ → ℂ} {a : κ → A → ℂ}
  {h : ∑ i, (herK K₀ b a i)ᴴ * herK K₀ b a i = 1}

theorem mul_herK_none (X : Matrix R A ℂ) (r : R) (d : D₀ ⊕ D₁) :
    (X * (herK K₀ b a none)ᵀ) r d = Sum.elim (fun d => (X * K₀ᵀ) r d) (fun _ => 0) d := by
  rcases d with d | d <;> simp [herK, Function.swap, Matrix.mul_apply]

theorem mul_herK_some (X : Matrix R A ℂ) (μ : κ) :
    X * (herK K₀ b a (some μ))ᵀ =
      Matrix.vecMulVec (X *ᵥ star (a μ)) (Sum.elim (fun _ => 0) (b μ)) := by
  ext r d
  rcases d with d | d
  · simp [herK, Function.swap, Matrix.mul_apply, Matrix.vecMulVec_apply]
  · simp only [herK, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inr,
      Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.star_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem ent_mul_none (X : Matrix R A ℂ) : ent (X * (herK K₀ b a none)ᵀ) = ent (X * K₀ᵀ) := by
  refine ent_gram_eq ?_
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.conjTranspose_apply, mul_herK_none, Sum.elim_inl, Sum.elim_inr, star_zero,
    mul_zero, Finset.sum_const_zero, add_zero]

/-- `E_F` of an output is at least the coherent entropy. -/
theorem her_EF_ge {X : Matrix R A ℂ} (hX : hs X = 1) :
    ent (X * K₀ᵀ) ≤ EF ((her K₀ b a h).ext (proj X)) := by
  refine le_roof ent_homog (ext_isState _ (isState_proj hX)) fun m ψ hψ => ?_
  let t : Matrix R (D₀ ⊕ D₁) ℂ → Matrix R D₀ ℂ := fun M => M.submatrix id Sum.inl
  have h1 : ∑ k, proj (t (ψ k)) = proj (X * K₀ᵀ) := by
    ext x y
    have := congrFun (congrFun hψ (x.1, Sum.inl x.2)) (y.1, Sum.inl y.2)
    rw [ext_proj, Matrix.sum_apply, Matrix.sum_apply] at this
    change ∑ i : Option κ, proj (X * (herK K₀ b a i)ᵀ) _ _ = _ at this
    rw [Fintype.sum_option] at this
    simp only [proj, Matrix.of_apply, mul_herK_none, mul_herK_some, Sum.elim_inl,
      Matrix.vecMulVec_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at this
    rw [Matrix.sum_apply]
    exact this.symm
  obtain ⟨c, hc, hc1⟩ := extremal h1
  have h2 : ent (X * K₀ᵀ) = ∑ k, ent (t (ψ k)) := by
    by_cases h0 : X * K₀ᵀ = 0
    · have : ent (0 : Matrix R D₀ ℂ) = 0 := ent_of_hs_zero (by simp [hs])
      simp only [hc, h0, smul_zero, this, Finset.sum_const_zero]
    · simp only [hc, ent_homog.smul, ← Finset.sum_mul, hc1 h0, one_mul]
  rw [h2]
  refine Finset.sum_le_sum fun k _ => ?_
  have h3 := ent_superadd₂ (ψ k) (t (ψ k)) ((ψ k).submatrix id Sum.inr) (by
    ext x y; simp [Matrix.mul_apply, Fintype.sum_sum_type, t])
  linarith [ent_nonneg ((ψ k).submatrix id (Sum.inr : D₁ → D₀ ⊕ D₁))]

/-- `E_F` of the output of a pure input is exactly the coherent entropy. -/
theorem her_EF {X : Matrix R A ℂ} (hX : hs X = 1) :
    EF ((her K₀ b a h).ext (proj X)) = ent (X * K₀ᵀ) := by
  refine le_antisymm ?_ (her_EF_ge hX)
  have h1 : ∑ i, hs (X * (herK K₀ b a i)ᵀ) = 1 := by rw [sum_hs_kraus h, hX]
  have e : (her K₀ b a h).ext (proj X) = ∑ i, proj (X * (herK K₀ b a i)ᵀ) := ext_proj _ _
  rw [e]
  refine (roof_le ent_homog _ h1).trans (le_of_eq ?_)
  rw [Fintype.sum_option, ent_mul_none]
  simp only [mul_herK_some, ent_vecMulVec, Finset.sum_const_zero, add_zero]

/-- Any coherent output is a lower bound on `E_F` of the channel. -/
theorem her_lower {X : Matrix R A ℂ} (hX : hs X = 1) : ent (X * K₀ᵀ) ≤ chanEF (her K₀ b a h) :=
  (her_EF_ge hX).trans (EF_le_chanEF (her K₀ b a h) (isState_proj hX))

/-- A homogeneous bound on coherent outputs bounds `E_F` of the channel. -/
theorem her_upper [Nonempty A] {E : ℝ}
    (hE : ∀ (n : ℕ) (X : Matrix (Fin n) A ℂ), ent (X * K₀ᵀ) ≤ E * hs X) :
    chanEF (her K₀ b a h) ≤ E := by
  obtain ⟨ρ, hρ⟩ := exists_state A
  refine csSup_le ⟨_, 1, ρ, hρ, rfl⟩ ?_
  rintro r ⟨n, ρ, hρ, rfl⟩
  obtain ⟨X, hX, hX1⟩ := hρ.ensemble
  have e : (her K₀ b a h).ext ρ =
      ∑ x : (Fin n × A) × Option κ, proj (X x.1 * (herK K₀ b a x.2)ᵀ) := by
    rw [hX, ext_sum_proj]
    symm
    rw [Fintype.sum_prod_type]; rfl
  have h1 : ∑ x : (Fin n × A) × Option κ, hs (X x.1 * (herK K₀ b a x.2)ᵀ) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [sum_hs_kraus h]; exact hX1
  rw [e]
  refine (roof_le ent_homog _ h1).trans ?_
  rw [Fintype.sum_prod_type]
  calc ∑ j, ∑ i, ent (X j * (herK K₀ b a i)ᵀ) = ∑ j, ent (X j * K₀ᵀ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_option, ent_mul_none]
        simp only [mul_herK_some, ent_vecMulVec, Finset.sum_const_zero, add_zero]
    _ ≤ ∑ j, E * hs (X j) := Finset.sum_le_sum fun j _ => hE n (X j)
    _ = E := by rw [← Finset.mul_sum, hX1, mul_one]

section tensor
variable {A' B' : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']

set_option maxHeartbeats 1000000 in
/-- Lower bound for `E_F` of a product with an arbitrary channel. -/
theorem tensor_lower [Nonempty A'] {X : Matrix R A ℂ} (hX : hs X = 1) (M : Chan A' B') :
    ent (X * K₀ᵀ) + chanEF M ≤ chanEF ((her K₀ b a h).tensor M) := by
  rw [← le_sub_iff_add_le']
  obtain ⟨ρ, hρ⟩ := exists_state A'
  refine csSup_le ⟨_, 1, ρ, hρ, rfl⟩ ?_
  rintro v ⟨n, ρ, hρ, rfl⟩
  rw [le_sub_iff_add_le']
  obtain ⟨Y, hY, hY1⟩ := hρ.ensemble
  let ρ' := ∑ j, proj (X ⊗ₖ Y j)
  have hρ' : IsState ρ' := isState_sum (by
    simp only [hs_kron, hX, one_mul]; exact hY1)
  refine le_trans ?_ (EF_le_chanEF _ hρ')
  set σ := M.ext ρ with hσdef
  have hσ : IsState σ := ext_isState M hρ
  let I := (Fin n × A') × M.κ
  let Z : I → Matrix (Fin n) B' ℂ := fun z => Y z.1 * (M.K z.2)ᵀ
  have hZ : σ = ∑ z, proj (Z z) := by
    rw [hσdef, hY, ext_sum_proj]
    symm
    rw [Fintype.sum_prod_type]
  have hZ1 : ∑ z, hs (Z z) = 1 := sum_hs_of_state hσ hZ
  let χ : Matrix R D₀ ℂ := X * K₀ᵀ
  let V : Option κ → Matrix R (D₀ ⊕ D₁) ℂ := fun i => X * (herK K₀ b a i)ᵀ
  have hout : ((her K₀ b a h).tensor M).ext ρ' = ∑ i, ∑ z, proj (V i ⊗ₖ Z z) := by
    rw [ext_sum_proj, Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    change ∑ x : Option κ × M.κ, ∑ j, proj ((X ⊗ₖ Y j) * (herK K₀ b a x.1 ⊗ₖ M.K x.2)ᵀ) = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul]
  refine le_roof ent_homog (ext_isState _ hρ') fun m ψ hψ => ?_
  rw [hout] at hψ
  have hentry : ∀ x y : (R × Fin n) × ((D₀ ⊕ D₁) × B'), ∑ i, ∑ z, (V i ⊗ₖ Z z) x.1 x.2 * star ((V i ⊗ₖ Z z) y.1 y.2) =
      ∑ k, ψ k x.1 x.2 * star (ψ k y.1 y.2) := fun x y => by
    have := congrFun (congrFun hψ x) y
    simpa only [Matrix.sum_apply, proj, Matrix.of_apply] using this
  -- the coherent block
  let ψ₀ : Fin m → Matrix (R × Fin n) (D₀ × B') ℂ := fun k =>
    Matrix.of fun x y => ψ k x (Sum.inl y.1, y.2)
  let ψ₁ : Fin m → Matrix (R × Fin n) (D₁ × B') ℂ := fun k =>
    Matrix.of fun x y => ψ k x (Sum.inr y.1, y.2)
  have hsplit : ∀ k, ent (ψ₀ k) + ent (ψ₁ k) ≤ ent (ψ k) := fun k =>
    ent_superadd₂ _ _ _ (by
      ext x y
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, ψ₀, ψ₁])
  have h0 : ∑ k, proj (ψ₀ k) = ∑ z, proj (χ ⊗ₖ Z z) := by
    ext ⟨⟨r, s⟩, d, c⟩ ⟨⟨r', s'⟩, d', c'⟩
    have := hentry ((r, s), (Sum.inl d, c)) ((r', s'), (Sum.inl d', c'))
    rw [Fintype.sum_option] at this
    simp only [V, Matrix.kroneckerMap_apply, mul_herK_none, mul_herK_some, Sum.elim_inl,
      Matrix.vecMulVec_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at this
    simp only [Matrix.sum_apply, proj, Matrix.of_apply, ψ₀, Matrix.kroneckerMap_apply]
    exact this.symm
  -- the flagged block
  let w₁ : ℝ := ∑ i, ∑ r, ∑ d : D₁, ‖V i r (Sum.inr d)‖ ^ 2
  have hw₁ : 0 ≤ w₁ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw : hs χ + w₁ = 1 := by
    have h2 := sum_hs_kraus h X
    rw [hX] at h2
    rw [← h2]
    change _ = ∑ i, hs (V i)
    have h3 : ∀ i, hs (V i) = ∑ r, ∑ d : D₀, ‖V i r (Sum.inl d)‖ ^ 2 +
        ∑ r, ∑ d : D₁, ‖V i r (Sum.inr d)‖ ^ 2 := fun i => by
      simp only [hs, Fintype.sum_sum_type, Finset.sum_add_distrib]
    simp only [h3, Finset.sum_add_distrib]
    congr 1
    rw [Fintype.sum_option]
    simp only [V, mul_herK_none, mul_herK_some, Sum.elim_inl, Matrix.vecMulVec_apply, mul_zero,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      add_zero]
    rfl
  let η₁ : Fin m × R × D₁ → Matrix (Fin n) B' ℂ := fun x =>
    Matrix.of fun s c => ψ x.1 (x.2.1, s) (Sum.inr x.2.2, c)
  have h1 : ∑ x, proj (η₁ x) = (w₁ : ℂ) • σ := by
    ext ⟨s, c⟩ ⟨s', c'⟩
    rw [Matrix.sum_apply, Matrix.smul_apply, hZ, Matrix.sum_apply]
    simp only [proj, Matrix.of_apply, η₁, Fintype.sum_prod_type, smul_eq_mul]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm]
    have h4 : ∀ r d, ∑ k, ψ k (r, s) (Sum.inr d, c) * star (ψ k (r, s') (Sum.inr d, c')) =
        ∑ i, ((‖V i r (Sum.inr d)‖ ^ 2 : ℝ) : ℂ) * ∑ z, Z z s c * star (Z z s' c') := fun r d => by
      rw [← hentry ((r, s), (Sum.inr d, c)) ((r, s'), (Sum.inr d, c'))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [Matrix.kroneckerMap_apply, star_mul']
      push_cast
      rw [← Complex.mul_conj' (V i r (Sum.inr d))]
      simp only [RCLike.star_def]; ring
    simp only [h4, ← Finset.sum_mul]
    have h5 : ∑ r, ∑ d : D₁, ∑ i, ((‖V i r (Sum.inr d)‖ ^ 2 : ℝ) : ℂ) = (w₁ : ℂ) := by
      simp only [w₁]; push_cast
      rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm, Finset.sum_comm]
    rw [h5]
  have h1' : w₁ * EF σ ≤ ∑ k, ent (ψ₁ k) := by
    refine (scaled_EF hσ hw₁ h1).trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h6 := ent_superadd (ψ₁ k)
      (fun d : D₁ => (Matrix.of fun x c => ψ k x (Sum.inr d, c) : Matrix (R × Fin n) B' ℂ)) (by
        ext x y
        simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, ψ₁])
    refine le_trans (Finset.sum_le_sum fun d _ => ?_) h6
    exact ent_rows (Matrix.of fun x c => ψ k x (Sum.inr d, c) : Matrix (R × Fin n) B' ℂ)
  have h0' : ent χ + hs χ * EF σ ≤ ∑ k, ent (ψ₀ k) := by
    by_cases hχ : χ = 0
    · have e1 : ent χ = 0 := by rw [hχ]; exact ent_of_hs_zero (by simp [hs])
      have e2 : hs χ = 0 := by rw [hχ]; simp [hs]
      rw [e1, e2, zero_mul, add_zero]; exact Finset.sum_nonneg fun k _ => ent_nonneg _
    · obtain ⟨η, hη, hη'⟩ := factor hχ h0
      have h7 : σ = ∑ k, proj (η k) := by rw [hη', ← hZ]
      have h8 := sum_hs_of_state hσ h7
      have h9 := roof_le ent_homog η h8
      rw [← h7] at h9
      simp only [hη, ent_kron, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h8,
        one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h9 (hs_nonneg _))
  calc ent (X * K₀ᵀ) + EF σ = (ent χ + hs χ * EF σ) + w₁ * EF σ := by
        rw [add_assoc, ← add_mul, hw, one_mul]
    _ ≤ ∑ k, ent (ψ₀ k) + ∑ k, ent (ψ₁ k) := add_le_add h0' h1'
    _ = ∑ k, (ent (ψ₀ k) + ent (ψ₁ k)) := Finset.sum_add_distrib.symm
    _ ≤ _ := Finset.sum_le_sum fun k _ => hsplit k

/-- One pure joint input: a near-optimal ensemble of the product output. -/
theorem tensor_upper_one {E : ℝ}
    (hE : ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix R A ℂ),
      ent (X * K₀ᵀ) ≤ E * hs X)
    (M : Chan A' B') (X : Matrix R (A × A') ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (φ : ι → Matrix R ((D₀ ⊕ D₁) × B') ℂ),
      ∑ k, proj (φ k) = ((her K₀ b a h).tensor M).ext (proj X) ∧
      ∑ k, ent (φ k) ≤ (E + chanEF M) * hs X + ε := by
  -- coherent branch
  let Y₀ : Matrix (R × D₀) A' ℂ := Matrix.of fun x a' => ∑ a, X x.1 (a, a') * K₀ x.2 a
  let Y : κ → Matrix R A' ℂ := fun μ => Matrix.of fun r a' => ∑ x, X r (x, a') * star (a μ x)
  let β : ℝ := ∑ μ, hv (b μ)
  have hβ : 0 ≤ β := Finset.sum_nonneg fun _ _ => hv_nonneg _
  let δ := ε / (1 + β)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨m₀, φ₀, hφ₀, hφ₀'⟩ := exists_near M Y₀ hδ
  choose m φ hφ hφ' using fun μ => exists_near M (Y μ) hδ
  let T₀ : Matrix (R × D₀) B' ℂ → Matrix R ((D₀ ⊕ D₁) × B') ℂ := fun P =>
    Matrix.of fun r y => Sum.elim (fun d => P (r, d) y.2) (fun _ => 0) y.1
  let T : κ → Matrix R B' ℂ → Matrix R ((D₀ ⊕ D₁) × B') ℂ := fun μ P =>
    Matrix.of fun r y => Sum.elim (fun _ => 0) (fun d => b μ d * P r y.2) y.1
  have hT₀ : ∀ {ι ι' : Type} [Fintype ι] [Fintype ι'] (P : ι → Matrix (R × D₀) B' ℂ)
      (Q : ι' → Matrix (R × D₀) B' ℂ), ∑ k, proj (P k) = ∑ k, proj (Q k) →
      ∑ k, proj (T₀ (P k)) = ∑ k, proj (T₀ (Q k)) := by
    intro ι ι' _ _ P Q hPQ
    ext ⟨r, d, c⟩ ⟨r', d', c'⟩
    rw [Matrix.sum_apply, Matrix.sum_apply]
    rcases d with d | d <;> rcases d' with d' | d'
    · have := congrFun (congrFun hPQ ((r, d), c)) ((r', d'), c')
      simpa [Matrix.sum_apply, proj, T₀] using this
    all_goals simp [proj, T₀]
  have hT : ∀ (μ : κ) {ι ι' : Type} [Fintype ι] [Fintype ι'] (P : ι → Matrix R B' ℂ)
      (Q : ι' → Matrix R B' ℂ), ∑ k, proj (P k) = ∑ k, proj (Q k) →
      ∑ k, proj (T μ (P k)) = ∑ k, proj (T μ (Q k)) := by
    intro μ ι ι' _ _ P Q hPQ
    ext ⟨r, d, c⟩ ⟨r', d', c'⟩
    rw [Matrix.sum_apply, Matrix.sum_apply]
    rcases d with d | d <;> rcases d' with d' | d'
    · simp [proj, T]
    · simp [proj, T]
    · simp [proj, T]
    · have := congrFun (congrFun hPQ (r, c)) (r', c')
      simp only [Matrix.sum_apply, proj, Matrix.of_apply] at this
      simp only [proj, T, Matrix.of_apply, Sum.elim_inr, star_mul']
      calc _ = b μ d * star (b μ d') * ∑ k, P k r c * star (P k r' c') := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = b μ d * star (b μ d') * ∑ k, Q k r c * star (Q k r' c') := by rw [this]
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have eT₀ : ∀ l, X * (herK K₀ b a none ⊗ₖ M.K l)ᵀ = T₀ (Y₀ * (M.K l)ᵀ) := fun l => by
    ext r ⟨d, c⟩
    rcases d with d | d
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply, herK,
        Matrix.of_apply, Sum.elim_inl, Fintype.sum_prod_type, T₀, Y₀, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · simp [Matrix.mul_apply, herK, T₀]
  have eT : ∀ μ l, X * (herK K₀ b a (some μ) ⊗ₖ M.K l)ᵀ = T μ (Y μ * (M.K l)ᵀ) := fun μ l => by
    ext r ⟨d, c⟩
    rcases d with d | d
    · simp [Matrix.mul_apply, herK, T]
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply, herK,
        Matrix.of_apply, Sum.elim_inr, Fintype.sum_prod_type, T, Y, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨Fin m₀ ⊕ (Σ μ, Fin (m μ)), inferInstance,
    Sum.elim (fun k => T₀ (φ₀ k)) (fun x => T x.1 (φ x.1 x.2)), ?_, ?_⟩
  · rw [Fintype.sum_sum_type, Fintype.sum_sigma, ext_proj]
    change _ = ∑ x : Option κ × M.κ, proj (X * (herK K₀ b a x.1 ⊗ₖ M.K x.2)ᵀ)
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    simp only [Sum.elim_inl, Sum.elim_inr, eT₀, eT]
    congr 1
    · exact hT₀ _ _ (by rw [hφ₀, ext_proj])
    · exact Finset.sum_congr rfl fun μ _ => hT μ _ _ (by rw [hφ, ext_proj])
  · -- entropies
    have hent : ∀ μ (P : Matrix R B' ℂ), ent (T μ P) = hv (b μ) * ent P := fun μ P => by
      let c : ℂ := ((Real.sqrt (hv (b μ)) : ℝ) : ℂ)
      have hc : ‖c‖ ^ 2 = hv (b μ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hv_nonneg _)]
      rw [← hc, ← ent_homog.smul]
      refine ent_gram_eq ?_
      rw [smul_gram, hc]
      have hb : ∑ x, b μ x * star (b μ x) = (hv (b μ) : ℂ) := by
        rw [← star_dot_self, dotProduct]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      ext x y
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, T, Matrix.of_apply,
        Fintype.sum_prod_type, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, star_zero,
        mul_zero, Finset.sum_const_zero, zero_add, Matrix.smul_apply, smul_eq_mul, star_mul']
      rw [← hb, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    let W : Matrix (R × D₀) B' ℂ → Matrix R (D₀ × B') ℂ := fun P =>
      Matrix.of fun r y => P (r, y.1) y.2
    let U : Matrix (R × D₀) B' ℂ → Matrix (R × B') D₀ ℂ := fun P =>
      Matrix.of fun x d => P (x.1, d) x.2
    have hent₀ : ∀ P, ent (T₀ P) ≤ ent (U P) + ent P := fun P => by
      have e1 : ent (T₀ P) = ent (W P) := ent_gram_eq (by
        ext x y
        simp [Matrix.mul_apply, T₀, W, Fintype.sum_prod_type, Fintype.sum_sum_type])
      rw [e1]; exact ent_subadd (W P)
    let X' : Matrix (R × A') A ℂ := Matrix.of fun x a => X x.1 (a, x.2)
    have hX' : hs X' = hs X := by
      simp only [hs, X', Matrix.of_apply, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hU : ∑ k, ent (U (φ₀ k)) ≤ E * hs X := by
      rw [← hX']
      refine le_trans ?_ (hE (R × A') X')
      have hsup := ent_superadd (X' * K₀ᵀ)ᵀ (fun k => (U (φ₀ k))ᵀ) (by
        ext d d'
        rw [Matrix.sum_apply]
        have e1 : ∀ k, ((U (φ₀ k))ᵀ * (U (φ₀ k))ᵀᴴ) d d' =
            ∑ r, ∑ c, proj (φ₀ k) ((r, d), c) ((r, d'), c) := fun k => by
          simp [Matrix.mul_apply, U, proj, Fintype.sum_prod_type]
        have e2 : ∑ k, ∑ r, ∑ c, proj (φ₀ k) ((r, d), c) ((r, d'), c) =
            ∑ r, ∑ c, (∑ k, proj (φ₀ k)) ((r, d), c) ((r, d'), c) := by
          simp only [Matrix.sum_apply]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
        simp only [e1]
        rw [e2, hφ₀, ext_proj]
        have e3 : ∀ r, ∑ c, (∑ l, proj (Y₀ * (M.K l)ᵀ)) ((r, d), c) ((r, d'), c) =
            ∑ a', Y₀ (r, d) a' * star (Y₀ (r, d') a') := fun r => by
          have htp : ∀ x y, ∑ l, ∑ c, star (M.K l c x) * M.K l c y = if x = y then 1 else 0 :=
            fun x y => by
              have := congrFun (congrFun M.tp x) y
              simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply] using this
          simp only [Matrix.sum_apply, proj, Matrix.of_apply, Matrix.mul_apply,
            Matrix.transpose_apply, star_sum, star_mul', Finset.sum_mul_sum]
          calc _ = ∑ x, ∑ y, Y₀ (r, d) x * star (Y₀ (r, d') y) *
                ∑ l, ∑ c, star (M.K l c y) * M.K l c x := by
                simp only [Finset.mul_sum]
                rw [Finset.sum_comm]
                rw [Finset.sum_congr rfl fun l _ => Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.sum_congr rfl fun l _ => Finset.sum_comm, Finset.sum_comm]
                exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun l _ =>
                  Finset.sum_congr rfl fun c _ => by ring
            _ = _ := by
                simp only [htp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
                  if_true]
        simp only [e3]
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a' _ => ?_
        rfl)
      simpa only [ent_transpose] using hsup
    have hsum : hs Y₀ + ∑ μ, hv (b μ) * hs (Y μ) = hs X := by
      have h2 := sum_hs_kraus h X'
      rw [hX', Fintype.sum_option] at h2
      rw [← h2]
      congr 1
      · simp only [hs, Fintype.sum_prod_type, Fintype.sum_sum_type, mul_herK_none, Sum.elim_inl,
          Sum.elim_inr, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun d _ => ?_
        simp [Matrix.mul_apply, X', Y₀]
      · refine Finset.sum_congr rfl fun μ _ => ?_
        rw [mul_herK_some]
        simp only [hs, Matrix.vecMulVec_apply, norm_mul, mul_pow, ← Finset.mul_sum,
          ← Finset.sum_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add,
          Fintype.sum_prod_type]
        rw [mul_comm]
        congr 1
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [Sum.elim_inl, Sum.elim_inr, hent, ← Finset.mul_sum]
    have h3 : ∑ k, ent (T₀ (φ₀ k)) ≤ E * hs X + (hs Y₀ * chanEF M + δ) := by
      refine (Finset.sum_le_sum fun k _ => hent₀ (φ₀ k)).trans ?_
      rw [Finset.sum_add_distrib]
      exact add_le_add hU hφ₀'
    have h4 : ∑ μ, hv (b μ) * ∑ k, ent (φ μ k) ≤
        (∑ μ, hv (b μ) * hs (Y μ)) * chanEF M + β * δ := by
      calc _ ≤ ∑ μ, hv (b μ) * (hs (Y μ) * chanEF M + δ) :=
            Finset.sum_le_sum fun μ _ => mul_le_mul_of_nonneg_left (hφ' μ) (hv_nonneg _)
        _ = _ := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, β, mul_assoc]
    have h5 : δ + β * δ = ε := by simp only [δ]; field_simp
    calc _ ≤ (E * hs X + (hs Y₀ * chanEF M + δ)) +
          ((∑ μ, hv (b μ) * hs (Y μ)) * chanEF M + β * δ) := add_le_add h3 h4
      _ = E * hs X + (hs Y₀ + ∑ μ, hv (b μ) * hs (Y μ)) * chanEF M + (δ + β * δ) := by ring
      _ = _ := by rw [hsum, h5]; ring

/-- Upper bound for `E_F` of a product with an arbitrary channel. -/
theorem tensor_upper [Nonempty A] [Nonempty A'] {E : ℝ}
    (hE : ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix R A ℂ),
      ent (X * K₀ᵀ) ≤ E * hs X)
    (M : Chan A' B') : chanEF ((her K₀ b a h).tensor M) ≤ E + chanEF M := by
  obtain ⟨ρ, hρ⟩ := exists_state (A × A')
  refine csSup_le ⟨_, 1, ρ, hρ, rfl⟩ ?_
  rintro v ⟨n, ρ, hρ, rfl⟩
  obtain ⟨X, hX, hX1⟩ := hρ.ensemble
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let J := Fin n × (A × A')
  let c : ℝ := 1 + Fintype.card J
  have hc : 0 < c := by positivity
  choose ι hι φ hφ hφ' using fun j => tensor_upper_one (h := h) hE M (X j) (div_pos hε hc)
  have e : ((her K₀ b a h).tensor M).ext ρ = ∑ x : (Σ j, ι j), proj (φ x.1 x.2) := by
    rw [Fintype.sum_sigma]
    simp only [hφ]
    rw [hX, ext_sum_proj]
    exact Finset.sum_congr rfl fun j _ => (ext_proj _ _).symm
  have h1 := sum_hs_of_state (ext_isState _ hρ) e
  rw [e]
  refine (roof_le ent_homog _ h1).trans ?_
  rw [Fintype.sum_sigma]
  calc ∑ j, ∑ k, ent (φ j k) ≤ ∑ j, ((E + chanEF M) * hs (X j) + ε / c) :=
        Finset.sum_le_sum fun j _ => hφ' j
    _ = (E + chanEF M) + Fintype.card J * (ε / c) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hX1, mul_one]; simp [J]
    _ ≤ _ := by
        have : (Fintype.card J : ℝ) * (ε / c) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ hc]
          simp only [c]; nlinarith
        linarith

end tensor

end InfoTheory.PaperProofs.QubitLocc
