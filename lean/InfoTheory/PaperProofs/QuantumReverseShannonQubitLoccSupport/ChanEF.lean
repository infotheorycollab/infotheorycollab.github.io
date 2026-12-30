import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.EntTools

/-!
# General facts on the channel entanglement of formation, and tensor products of channels
-/

open scoped BigOperators Matrix ComplexOrder Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc

open InfoTheory

variable {A B A' B' R S : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Fintype R] [DecidableEq R]
  [Fintype S] [DecidableEq S]

theorem hs_submatrix (M : Matrix A B ℂ) (f : A' ≃ A) (e : B' ≃ B) :
    hs (M.submatrix f e) = hs M := by
  simp only [hs, Matrix.submatrix_apply]
  rw [← f.sum_comp fun a => ∑ b, ‖M a b‖ ^ 2]
  exact Finset.sum_congr rfl fun a _ => e.sum_comp fun b => ‖M (f a) b‖ ^ 2

theorem ent_eq_vN {M : Matrix A B ℂ} (h : hs M = 1) : ent M = vN (M * Mᴴ) := ent_homog.unit M h

theorem EF_reindex_le (f : S ≃ R) (σ : Matrix (R × B) (R × B) ℂ) (hσ : IsState σ) :
    EF (σ.submatrix (Prod.map f id) (Prod.map f id)) ≤ EF σ := by
  refine le_EF hσ fun m p ψ hp hp1 hψ hσ' => ?_
  refine (EF_le p (fun k => (ψ k).submatrix f id) hp hp1
    (fun k => (hs_submatrix (ψ k) f (Equiv.refl B)).trans (hψ k)) ?_).trans (le_of_eq ?_)
  · rw [hσ']; ext x y; simp [Matrix.sum_apply, proj]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := ent_submatrix (ψ k) f (Equiv.refl B)
    rw [ent_eq_vN (hψ k), ent_eq_vN ((hs_submatrix (ψ k) f (Equiv.refl B)).trans (hψ k))] at h1
    rw [← h1]; rfl

theorem EF_le_log [Nonempty B] {σ : Matrix (R × B) (R × B) ℂ} (hσ : IsState σ) :
    EF σ ≤ log2 (Fintype.card B) := by
  obtain ⟨r, m, p, ψ, hp, hp1, hψ, hσ', rfl⟩ := roof_nonempty hσ (fun M => vN (M * Mᴴ))
  refine (EF_le p ψ hp hp1 hψ hσ').trans ?_
  calc ∑ k, p k * vN (ψ k * (ψ k)ᴴ) ≤ ∑ k, p k * log2 (Fintype.card B) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hp k)
        rw [← ent_eq_vN (hψ k), ← ent_transpose]
        have := ent_le_log (ψ k)ᵀ
        rwa [hs_transpose, hψ k, one_mul] at this
    _ = _ := by rw [← Finset.sum_mul, hp1, one_mul]

theorem nonempty_out {σ : Matrix (R × B) (R × B) ℂ} (hσ : IsState σ) : Nonempty B := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hσ.2
  rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at this
  exact zero_ne_one this

theorem chanEF_bdd (N : Chan A B) : BddAbove {r : ℝ | ∃ (n : ℕ)
    (ρ : Matrix (Fin n × A) (Fin n × A) ℂ), IsState ρ ∧ r = EF (N.ext ρ)} := by
  refine ⟨log2 (Fintype.card B), ?_⟩
  rintro r ⟨n, ρ, hρ, rfl⟩
  haveI := nonempty_out (ext_isState N hρ)
  exact EF_le_log (ext_isState N hρ)

/-- Any finite reference system is allowed. -/
theorem EF_le_chanEF (N : Chan A B) {ρ : Matrix (R × A) (R × A) ℂ} (hρ : IsState ρ) :
    EF (N.ext ρ) ≤ chanEF N := by
  let f := Fintype.equivFin R
  obtain ⟨X, hX, hX1⟩ := hρ.ensemble
  let ρ' : Matrix (Fin (Fintype.card R) × A) (Fin (Fintype.card R) × A) ℂ :=
    ∑ k, proj ((X k).submatrix f.symm id)
  have hρ' : IsState ρ' := isState_sum (by
    rw [← hX1]; exact Finset.sum_congr rfl fun k _ => hs_submatrix (X k) f.symm (Equiv.refl A))
  have h1 : N.ext ρ = (N.ext ρ').submatrix (Prod.map f id) (Prod.map f id) := by
    rw [hX, ext_sum_proj, ext_sum_proj]
    ext x y
    simp [Matrix.sum_apply, proj, Matrix.mul_apply]
  rw [h1]
  exact (EF_reindex_le f _ (ext_isState N hρ')).trans (le_csSup (chanEF_bdd N) ⟨_, ρ', hρ', rfl⟩)

theorem chanEF_nonneg (N : Chan A B) : 0 ≤ chanEF N :=
  Real.sSup_nonneg (by rintro r ⟨n, ρ, -, rfl⟩; exact roof_nonneg ent_homog _)

/-- `E_F` of a channel depends only on the map. -/
theorem chanEF_congr {N M : Chan A B} (h : N.choi = M.choi) : chanEF N = chanEF M := by
  have hfam : SameFam N.K M.K := by unfold SameFam; rw [← N.choi_eq, ← M.choi_eq, h]
  have : ∀ (n : ℕ) (ρ : Matrix (Fin n × A) (Fin n × A) ℂ), IsState ρ → N.ext ρ = M.ext ρ := by
    intro n ρ hρ
    obtain ⟨X, hX, -⟩ := hρ.ensemble
    rw [hX, ext_sum_proj, ext_sum_proj]
    exact Finset.sum_congr rfl fun k _ => hfam.mul (X k)
  unfold chanEF
  congr 1
  ext r
  constructor
  · rintro ⟨n, ρ, hρ, rfl⟩; exact ⟨n, ρ, hρ, by rw [this n ρ hρ]⟩
  · rintro ⟨n, ρ, hρ, rfl⟩; exact ⟨n, ρ, hρ, by rw [this n ρ hρ]⟩

/-- Near-optimal ensembles for the output of an unnormalized pure input. -/
theorem exists_near (N : Chan A B) (Y : Matrix R A ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (φ : Fin m → Matrix R B ℂ), ∑ k, proj (φ k) = N.ext (proj Y) ∧
      ∑ k, ent (φ k) ≤ hs Y * chanEF N + ε := by
  by_cases h0 : hs Y = 0
  · refine ⟨0, fun k => k.elim0, ?_, by simp [h0, hε.le]⟩
    rw [ext_proj, hs_eq_zero h0]
    ext x y; simp [Matrix.sum_apply, proj]
  have hp : 0 < hs Y := lt_of_le_of_ne (hs_nonneg _) (Ne.symm h0)
  have hst : IsState (N.ext (proj (nrm Y))) := ext_isState N (isState_proj (hs_nrm h0))
  have h1 := EF_le_chanEF N (isState_proj (hs_nrm h0))
  obtain ⟨r, ⟨m, p, ψ, hp0, hp1, hψ, hσ, rfl⟩, hr⟩ := exists_lt_of_csInf_lt
    (roof_nonempty hst (fun M => vN (M * Mᴴ)))
    (show EF (N.ext (proj (nrm Y))) < chanEF N + ε / hs Y by linarith [div_pos hε hp])
  have hn : ∀ k, ‖((Real.sqrt (hs Y * p k) : ℝ) : ℂ)‖ ^ 2 = hs Y * p k := fun k => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (mul_nonneg hp.le (hp0 k))]
  refine ⟨m, fun k => ((Real.sqrt (hs Y * p k) : ℝ) : ℂ) • ψ k, ?_, ?_⟩
  · have h2 : ∑ k, proj (((Real.sqrt (hs Y * p k) : ℝ) : ℂ) • ψ k) =
        (hs Y : ℂ) • N.ext (proj (nrm Y)) := by
      rw [hσ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [proj_smul, hn, smul_smul]; push_cast; rfl
    rw [h2, ext_proj, ext_proj, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [nrm, Matrix.smul_mul, proj_smul, smul_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      div_pow, one_pow, Real.sq_sqrt hp.le, ← Complex.ofReal_mul, mul_one_div_cancel h0]
    simp
  · have h3 : ∀ k, ent (((Real.sqrt (hs Y * p k) : ℝ) : ℂ) • ψ k) =
        hs Y * (p k * vN (ψ k * (ψ k)ᴴ)) := fun k => by
      rw [ent_homog.smul, hn, ent_eq_vN (hψ k)]; ring
    simp only [h3, ← Finset.mul_sum]
    calc _ ≤ hs Y * (chanEF N + ε / hs Y) := mul_le_mul_of_nonneg_left hr.le hp.le
      _ = _ := by field_simp

/-- Unnormalized ensembles bound `E_F` with the correct weight. -/
theorem scaled_EF {σ : Matrix (R × B) (R × B) ℂ} (hσ : IsState σ) {w : ℝ} (hw : 0 ≤ w)
    {ι : Type} [Fintype ι] {η : ι → Matrix R B ℂ} (h : ∑ k, proj (η k) = (w : ℂ) • σ) :
    w * EF σ ≤ ∑ k, ent (η k) := by
  rcases hw.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact Finset.sum_nonneg fun k _ => ent_nonneg _
  have hn : ‖((1 / Real.sqrt w : ℝ) : ℂ)‖ ^ 2 = 1 / w := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt h0.le]
  have h1 : σ = ∑ k, proj (((1 / Real.sqrt w : ℝ) : ℂ) • η k) := by
    simp only [proj_smul, hn, ← Finset.smul_sum]
    rw [h, smul_smul, ← Complex.ofReal_mul, one_div_mul_cancel h0.ne']; simp
  have h2 := roof_le ent_homog _ (sum_hs_of_state hσ h1)
  rw [← h1] at h2
  simp only [ent_homog.smul, hn, ← Finset.mul_sum] at h2
  calc w * EF σ ≤ w * (1 / w * ∑ k, ent (η k)) := mul_le_mul_of_nonneg_left h2 h0.le
    _ = _ := by field_simp

/-! ### Product channels -/

/-- The product channel `N ⊗ M`. -/
def Chan.tensor (N : Chan A B) (M : Chan A' B') : Chan (A × A') (B × B') where
  κ := N.κ × M.κ
  K := fun i => N.K i.1 ⊗ₖ M.K i.2
  tp := by
    have h : ∀ i : N.κ × M.κ, (N.K i.1 ⊗ₖ M.K i.2)ᴴ * (N.K i.1 ⊗ₖ M.K i.2) =
        ((N.K i.1)ᴴ * N.K i.1) ⊗ₖ ((M.K i.2)ᴴ * M.K i.2) := fun i => by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    simp only [h]
    rw [← Matrix.one_kronecker_one, ← N.tp, ← M.tp]
    ext x y
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Finset.sum_mul_sum]

/-- The product channel acts as a product on product operators. -/
theorem tensor_app (N : Chan A B) (M : Chan A' B') (X : Matrix A A ℂ) (Y : Matrix A' A' ℂ) :
    (N.tensor M).app (X ⊗ₖ Y) = N.app X ⊗ₖ M.app Y := by
  have h : ∀ i : N.κ × M.κ, (N.K i.1 ⊗ₖ M.K i.2) * (X ⊗ₖ Y) * (N.K i.1 ⊗ₖ M.K i.2)ᴴ =
      (N.K i.1 * X * (N.K i.1)ᴴ) ⊗ₖ (M.K i.2 * Y * (M.K i.2)ᴴ) := fun i => by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  change ∑ i : N.κ × M.κ, (N.K i.1 ⊗ₖ M.K i.2) * (X ⊗ₖ Y) * (N.K i.1 ⊗ₖ M.K i.2)ᴴ = _
  simp only [h, Chan.app]
  ext x y
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]

/-! ### Block tools -/

theorem ent_superadd₂ {C₁ C₂ : Type} [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    (M : Matrix R B ℂ) (N₁ : Matrix R C₁ ℂ) (N₂ : Matrix R C₂ ℂ)
    (h : M * Mᴴ = N₁ * N₁ᴴ + N₂ * N₂ᴴ) : ent N₁ + ent N₂ ≤ ent M := by
  let P₁ : Matrix R (C₁ ⊕ C₂) ℂ := Matrix.of fun r c => Sum.elim (N₁ r) (fun _ => 0) c
  let P₂ : Matrix R (C₁ ⊕ C₂) ℂ := Matrix.of fun r c => Sum.elim (fun _ => 0) (N₂ r) c
  have h1 : P₁ * P₁ᴴ = N₁ * N₁ᴴ := by
    ext x y; simp [P₁, Matrix.mul_apply, Fintype.sum_sum_type]
  have h2 : P₂ * P₂ᴴ = N₂ * N₂ᴴ := by
    ext x y; simp [P₂, Matrix.mul_apply, Fintype.sum_sum_type]
  have := ent_superadd M (fun b : Bool => if b then P₁ else P₂) (by
    rw [Fintype.sum_bool]; simp [h1, h2, h])
  rw [Fintype.sum_bool] at this
  simpa [ent_gram_eq h1, ent_gram_eq h2] using this

theorem ent_rows (M : Matrix (R × S) B ℂ) :
    ∑ r, ent (Matrix.of fun s b => M (r, s) b : Matrix S B ℂ) ≤ ent M := by
  rw [← ent_transpose M]
  have := ent_superadd Mᵀ (fun r => (Matrix.of fun s b => M (r, s) b : Matrix S B ℂ)ᵀ) (by
    ext x y
    simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type])
  simpa only [ent_transpose] using this

theorem ent_vecMulVec (a : R → ℂ) (b : B → ℂ) : ent (Matrix.vecMulVec a b) = 0 := by
  refine le_antisymm ?_ (ent_nonneg _)
  let c : ℂ := ((Real.sqrt (hv b) : ℝ) : ℂ)
  let N : Matrix R Unit ℂ := Matrix.of fun r _ => c * a r
  have hc : c * star c = (hv b : ℂ) := by
    simp only [c, RCLike.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hv_nonneg _)]
  have hb : ∑ x, b x * star (b x) = (hv b : ℂ) := by
    rw [← star_dot_self, dotProduct]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h : Matrix.vecMulVec a b * (Matrix.vecMulVec a b)ᴴ = N * Nᴴ := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, star_mul', N,
      Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton]
    calc ∑ j, a x * b j * (star (a y) * star (b j)) = a x * star (a y) * ∑ j, b j * star (b j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hb, ← hc]; ring
  rw [ent_gram_eq h, ← ent_transpose]
  refine (ent_le_log Nᵀ).trans ?_
  simp [log2]

/-- If a sum of projections has a fixed pure tensor factor then every term does. -/
theorem factor {D₀ : Type} [Fintype D₀] [DecidableEq D₀] {χ : Matrix R D₀ ℂ} (hχ : χ ≠ 0)
    {ι κ : Type} [Fintype ι] [Fintype κ] {ψ : ι → Matrix (R × S) (D₀ × B) ℂ}
    {Z : κ → Matrix S B ℂ} (h : ∑ k, proj (ψ k) = ∑ z, proj (χ ⊗ₖ Z z)) :
    ∃ η : ι → Matrix S B ℂ, (∀ k, ψ k = χ ⊗ₖ η k) ∧ ∑ k, proj (η k) = ∑ z, proj (Z z) := by
  have hent : ∀ (r r' : R) (s s' : S) (d d' : D₀) (b b' : B),
      ∑ k, ψ k (r, s) (d, b) * star (ψ k (r', s') (d', b')) =
        ∑ z, (χ r d * Z z s b) * star (χ r' d' * Z z s' b') := fun r r' s s' d d' b b' => by
    have := congrFun (congrFun h ((r, s), (d, b))) ((r', s'), (d', b'))
    simpa [Matrix.sum_apply, proj] using this
  have hsl : ∀ (s : S) (b : B), ∃ c : ι → ℂ, ∀ k r d, ψ k (r, s) (d, b) = c k * χ r d := by
    intro s b
    let w : ℝ := ∑ z, ‖Z z s b‖ ^ 2
    have hw : 0 ≤ w := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ∑ k, proj (Matrix.of fun r d => ψ k (r, s) (d, b)) =
        proj (((Real.sqrt w : ℝ) : ℂ) • χ) := by
      rw [proj_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hw]
      ext x y
      rw [Matrix.sum_apply]
      simp only [proj, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hent]
      simp only [w]; push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Complex.mul_conj' (Z z s b), star_mul', RCLike.star_def]; ring
    obtain ⟨c, hc, -⟩ := extremal h1
    refine ⟨fun k => c k * ((Real.sqrt w : ℝ) : ℂ), fun k r d => ?_⟩
    have := congrFun (congrFun (hc k) r) d
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [this]; ring
  choose c hc using hsl
  obtain ⟨r₀, d₀, hne⟩ : ∃ r d, χ r d ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hχ (by ext r d; exact hcon r d)
  refine ⟨fun k => Matrix.of fun s b => c s b k, fun k => ?_, ?_⟩
  · ext ⟨r, s⟩ ⟨d, b⟩
    rw [hc, Matrix.kroneckerMap_apply]; exact mul_comm _ _
  · ext ⟨s, b⟩ ⟨s', b'⟩
    have h1 := hent r₀ r₀ s s' d₀ d₀ b b'
    simp only [hc] at h1
    have hu : χ r₀ d₀ * star (χ r₀ d₀) ≠ 0 := mul_ne_zero hne (star_ne_zero.2 hne)
    refine mul_left_cancel₀ hu ?_
    simp only [Matrix.sum_apply, proj, Matrix.of_apply, Finset.mul_sum]
    calc _ = ∑ k, c s b k * χ r₀ d₀ * star (c s' b' k * χ r₀ d₀) :=
          Finset.sum_congr rfl fun _ _ => by rw [star_mul']; ring
      _ = _ := h1
      _ = _ := Finset.sum_congr rfl fun _ _ => by rw [star_mul']; ring

end InfoTheory.PaperProofs.QubitLocc
