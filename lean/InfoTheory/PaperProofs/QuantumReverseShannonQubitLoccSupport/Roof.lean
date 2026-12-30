import Mathlib.Analysis.Matrix.Order
import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.Tail

/-!
# Convex roofs through unnormalized ensembles, and Kraus families
-/

open scoped BigOperators Matrix ComplexOrder Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc

variable {A B C D R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype R]

theorem proj_smul (c : ℂ) (M : Matrix A B ℂ) : proj (c • M) = ((‖c‖ ^ 2 : ℝ) : ℂ) • proj M := by
  ext p q
  simp only [proj, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, star_mul']
  rw [show c * M p.1 p.2 * (star c * star (M q.1 q.2)) =
    (c * star c) * (M p.1 p.2 * star (M q.1 q.2)) by ring]
  congr 1
  rw [RCLike.star_def, Complex.mul_conj']; push_cast; rfl

theorem proj_trace (M : Matrix A B ℂ) : (proj M).trace = (hs M : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, proj, Matrix.of_apply, hs_eq_hv, hv,
    Complex.ofReal_sum, Complex.ofReal_pow, RCLike.star_def]
  exact Finset.sum_congr rfl fun p _ => Complex.mul_conj' _

theorem proj_posSemidef (M : Matrix A B ℂ) : (proj M).PosSemidef := by
  have : proj M = Matrix.vecMulVec (fun p : A × B => M p.1 p.2) (star fun p : A × B => M p.1 p.2) := by
    ext p q; rfl
  rw [this]; exact Matrix.posSemidef_vecMulVec_self_star _

section factor
open scoped MatrixOrder Matrix.Norms.L2Operator

theorem psd_factor {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (h : M.PosSemidef) : ∃ V : Matrix n n ℂ, M = Vᴴ * V :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg

end factor

/-- Every positive semidefinite operator is a finite sum of rank-one ones. -/
theorem exists_ensemble [DecidableEq A] [DecidableEq B] {σ : Matrix (A × B) (A × B) ℂ}
    (h : σ.PosSemidef) : ∃ ψ : A × B → Matrix A B ℂ, σ = ∑ k, proj (ψ k) := by
  obtain ⟨V, hV⟩ := psd_factor h
  refine ⟨fun k => Matrix.of fun a b => star (V k (a, b)), ?_⟩
  ext p q
  rw [hV]
  simp [Matrix.mul_apply, Matrix.sum_apply, proj]

/-- `e'` is the degree-two homogeneous extension of `e`. -/
structure Homog (e e' : Matrix A B ℂ → ℝ) : Prop where
  unit : ∀ M, hs M = 1 → e' M = e M
  smul : ∀ (c : ℂ) M, e' (c • M) = ‖c‖ ^ 2 * e' M
  nonneg : ∀ M, 0 ≤ e' M

theorem hs_eq_zero {M : Matrix A B ℂ} (h : hs M = 0) : M = 0 := by
  rw [hs_eq_hv] at h
  have := hv_eq_zero h
  ext a b; exact congrFun this (a, b)

theorem roof_bddBelow {e e' : Matrix A B ℂ → ℝ} (he : Homog e e')
    (σ : Matrix (A × B) (A × B) ℂ) :
    BddBelow {r : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (ψ : Fin m → Matrix A B ℂ),
      (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧ (∀ k, hs (ψ k) = 1) ∧
      σ = ∑ k, (p k : ℂ) • proj (ψ k) ∧ r = ∑ k, p k * e (ψ k)} := by
  refine ⟨0, ?_⟩
  rintro r ⟨m, p, ψ, hp, -, hu, -, rfl⟩
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (by
    rw [← he.unit _ (hu k)]; exact he.nonneg _)

theorem roof_nonneg {e e' : Matrix A B ℂ → ℝ} (he : Homog e e')
    (σ : Matrix (A × B) (A × B) ℂ) : 0 ≤ roof e σ := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨m, p, ψ, hp, -, hu, -, rfl⟩
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (by
    rw [← he.unit _ (hu k)]; exact he.nonneg _)

/-- An unnormalized ensemble bounds the convex roof from above. -/
theorem roof_le {e e' : Matrix A B ℂ → ℝ} (he : Homog e e') {ι : Type} [Fintype ι]
    (ψ : ι → Matrix A B ℂ) (h1 : ∑ i, hs (ψ i) = 1) :
    roof e (∑ i, proj (ψ i)) ≤ ∑ i, e' (ψ i) := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, hs (ψ i) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    simp [hcon] at h1
  let nrm : ι → Matrix A B ℂ := fun i => ((1 / Real.sqrt (hs (ψ i)) : ℝ) : ℂ) • ψ i
  have hsq : ∀ i, hs (ψ i) ≠ 0 → ‖((1 / Real.sqrt (hs (ψ i)) : ℝ) : ℂ)‖ ^ 2 = 1 / hs (ψ i) :=
    fun i _ => by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt (hs_nonneg _)]
  have hnrm : ∀ i, hs (ψ i) ≠ 0 → hs (nrm i) = 1 := fun i hi => by
    simp only [nrm]; rw [hs_smul, hsq i hi]; field_simp
  let u : ι → Matrix A B ℂ := fun i => if hs (ψ i) = 0 then nrm i₀ else nrm i
  have hu : ∀ i, hs (u i) = 1 := fun i => by
    simp only [u]; split
    · exact hnrm _ hi₀
    · exact hnrm _ ‹_›
  have hproj : ∀ i, (hs (ψ i) : ℂ) • proj (u i) = proj (ψ i) := fun i => by
    by_cases hi : hs (ψ i) = 0
    · have h0 := hs_eq_zero hi
      rw [hi, h0]; ext p q; simp [proj]
    · simp only [u, if_neg hi, nrm]
      rw [proj_smul, hsq i hi, smul_smul, ← Complex.ofReal_mul]
      rw [mul_one_div_cancel hi]; simp
  have hval : ∀ i, hs (ψ i) * e (u i) = e' (ψ i) := fun i => by
    rw [← he.unit _ (hu i)]
    by_cases hi : hs (ψ i) = 0
    · have h0 := hs_eq_zero hi
      have : e' (ψ i) = 0 := by
        have := he.smul 0 (ψ i)
        rw [h0] at this ⊢; simpa using this
      rw [this, hi, zero_mul]
    · simp only [u, if_neg hi, nrm]
      rw [he.smul, hsq i hi]; field_simp
  let q := (Fintype.equivFin ι).symm
  refine csInf_le (roof_bddBelow he _) ⟨Fintype.card ι, fun k => hs (ψ (q k)), fun k => u (q k),
    fun k => hs_nonneg _, ?_, fun k => hu _, ?_, ?_⟩
  · rw [← h1]; exact q.sum_comp fun i => hs (ψ i)
  · rw [← q.sum_comp fun i => proj (ψ i)]
    exact Finset.sum_congr rfl fun k _ => (hproj _).symm
  · rw [← q.sum_comp fun i => e' (ψ i)]
    exact Finset.sum_congr rfl fun k _ => (hval _).symm

/-- A state has a normalized pure-state ensemble. -/
theorem roof_nonempty [DecidableEq A] [DecidableEq B] {σ : Matrix (A × B) (A × B) ℂ}
    (hσ : IsState σ) (e : Matrix A B ℂ → ℝ) :
    {r : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (ψ : Fin m → Matrix A B ℂ),
      (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧ (∀ k, hs (ψ k) = 1) ∧
      σ = ∑ k, (p k : ℂ) • proj (ψ k) ∧ r = ∑ k, p k * e (ψ k)}.Nonempty := by
  obtain ⟨ψ, hψ⟩ := exists_ensemble hσ.1
  classical
  have h1 : ∑ i, hs (ψ i) = 1 := by
    have := hσ.2
    rw [hψ, Matrix.trace_sum] at this
    simp_rw [proj_trace] at this
    exact_mod_cast this
  by_contra hne
  -- the ensemble built in `roof_le` is a member
  have hroof : ∀ x, ¬ (∃ (m : ℕ) (p : Fin m → ℝ) (φ : Fin m → Matrix A B ℂ),
    (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧ (∀ k, hs (φ k) = 1) ∧
    σ = ∑ k, (p k : ℂ) • proj (φ k) ∧ x = ∑ k, p k * e (φ k)) := fun x hx => hne ⟨x, hx⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i, hs (ψ i) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    simp [hcon] at h1
  let nrm : A × B → Matrix A B ℂ := fun i => ((1 / Real.sqrt (hs (ψ i)) : ℝ) : ℂ) • ψ i
  have hsq : ∀ i, ‖((1 / Real.sqrt (hs (ψ i)) : ℝ) : ℂ)‖ ^ 2 = 1 / hs (ψ i) := fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt (hs_nonneg _)]
  have hnrm : ∀ i, hs (ψ i) ≠ 0 → hs (nrm i) = 1 := fun i hi => by
    simp only [nrm]; rw [hs_smul, hsq i]; field_simp
  let u : A × B → Matrix A B ℂ := fun i => if hs (ψ i) = 0 then nrm i₀ else nrm i
  let q := (Fintype.equivFin (A × B)).symm
  refine hroof _ ⟨_, fun k => hs (ψ (q k)), fun k => u (q k), fun k => hs_nonneg _, ?_, ?_, ?_, rfl⟩
  · rw [← h1]; exact q.sum_comp fun i => hs (ψ i)
  · intro k; simp only [u]; split
    · exact hnrm _ hi₀
    · exact hnrm _ ‹_›
  · rw [hψ, ← q.sum_comp fun i => proj (ψ i)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hi : hs (ψ (q k)) = 0
    · have h0 := hs_eq_zero hi
      simp only [h0]; ext p q; simp [proj, hs]
    · simp only [u, if_neg hi, nrm]
      rw [proj_smul, hsq, smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel hi]; simp

/-- A bound valid for all unnormalized ensembles bounds the convex roof from below. -/
theorem le_roof [DecidableEq A] [DecidableEq B] {e e' : Matrix A B ℂ → ℝ} (he : Homog e e')
    {σ : Matrix (A × B) (A × B) ℂ} (hσ : IsState σ) {c : ℝ}
    (h : ∀ (m : ℕ) (ψ : Fin m → Matrix A B ℂ), σ = ∑ k, proj (ψ k) → c ≤ ∑ k, e' (ψ k)) :
    c ≤ roof e σ := by
  refine le_csInf (roof_nonempty hσ e) ?_
  · rintro r ⟨m, p, φ, hp, hp1, hu, hs', rfl⟩
    have key := h m (fun k => ((Real.sqrt (p k) : ℝ) : ℂ) • φ k) (by
      rw [hs']
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [proj_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hp k)])
    refine key.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [he.smul, he.unit _ (hu k), Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hp k)]

/-! ### The tail -/

/-- Homogeneous tail `‖Ψ‖² - λ_max(Ψ)`. -/
noncomputable def tail [DecidableEq B] (M : Matrix A B ℂ) : ℝ := hs M - lamMax M

theorem tail_nonneg [DecidableEq A] [DecidableEq B] (M : Matrix A B ℂ) : 0 ≤ tail M :=
  sub_nonneg.2 (lamMax_le_hs M)

theorem tail_homog [DecidableEq A] [DecidableEq B] :
    Homog (fun M : Matrix A B ℂ => 1 - lamMax M) tail where
  unit M h := by rw [tail, h]
  smul c M := by rw [tail, tail, hs_smul, lamMax_smul]; ring
  nonneg := tail_nonneg

/-! ### Kraus families acting on coefficient matrices -/

theorem kron_proj [DecidableEq R] (K : Matrix B A ℂ) (X : Matrix R A ℂ) :
    ((1 : Matrix R R ℂ) ⊗ₖ K) * proj X * ((1 : Matrix R R ℂ) ⊗ₖ K)ᴴ = proj (X * Kᵀ) := by
  have h : ((1 : Matrix R R ℂ) ⊗ₖ K) *ᵥ (fun p : R × A => X p.1 p.2) =
      fun p : R × B => (X * Kᵀ) p.1 p.2 := by
    funext p
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.mul_apply, ite_mul, mul_comm]
  have e1 : proj X = Matrix.vecMulVec (fun p : R × A => X p.1 p.2)
      (star fun p : R × A => X p.1 p.2) := rfl
  have e2 : proj (X * Kᵀ) = Matrix.vecMulVec (fun p : R × B => (X * Kᵀ) p.1 p.2)
      (star fun p : R × B => (X * Kᵀ) p.1 p.2) := rfl
  rw [e1, e2, ← h, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

theorem ext_sum_proj [DecidableEq A] [DecidableEq R] (N : Chan A B) {ι : Type} [Fintype ι]
    (X : ι → Matrix R A ℂ) :
    N.ext (∑ k, proj (X k)) = ∑ k, ∑ i, proj (X k * (N.K i)ᵀ) := by
  unfold Chan.ext
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ => kron_proj _ _

theorem ext_proj [DecidableEq A] [DecidableEq R] (N : Chan A B) (X : Matrix R A ℂ) :
    N.ext (proj X) = ∑ i, proj (X * (N.K i)ᵀ) := by
  have := ext_sum_proj N (fun _ : Unit => X)
  simpa using this

/-- Two Kraus families give the same map. -/
def SameFam {ι κ : Type} [Fintype ι] [Fintype κ] (K : ι → Matrix B A ℂ) (L : κ → Matrix B A ℂ) :
    Prop := ∑ i, proj (K i)ᵀ = ∑ j, proj (L j)ᵀ

theorem sameFam_iff {ι κ : Type} [Fintype ι] [Fintype κ] (K : ι → Matrix B A ℂ)
    (L : κ → Matrix B A ℂ) :
    SameFam K L ↔ ∀ σ : Matrix A A ℂ, ∑ i, K i * σ * (K i)ᴴ = ∑ j, L j * σ * (L j)ᴴ := by
  classical
  have expand : ∀ {ι : Type} [Fintype ι] (K : ι → Matrix B A ℂ) (σ : Matrix A A ℂ) (b b' : B),
      (∑ i, K i * σ * (K i)ᴴ) b b' =
        ∑ a, ∑ a', σ a a' * (∑ i, proj (K i)ᵀ) (a, b) (a', b') := fun K σ b b' => by
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, proj,
      Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [fun x => Finset.sum_comm (s := Finset.univ (α := _))
      (t := Finset.univ (α := A)) (f := fun i j => K i b j * σ j x * star (K i b' x))]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  constructor
  · intro h σ
    ext b b'
    rw [expand, expand, h]
  · intro h
    unfold SameFam
    ext ⟨a, b⟩ ⟨a', b'⟩
    have := congrFun (congrFun (h (Matrix.single a a' 1)) b) b'
    rw [expand, expand] at this
    simpa [Matrix.single_apply, Finset.sum_ite_eq, ite_and, Finset.sum_ite_irrel] using this

theorem SameFam.mul {ι κ : Type} [Fintype ι] [Fintype κ] {K : ι → Matrix B A ℂ}
    {L : κ → Matrix B A ℂ} (h : SameFam K L) (X : Matrix R A ℂ) :
    ∑ i, proj (X * (K i)ᵀ) = ∑ j, proj (X * (L j)ᵀ) := by
  have expand : ∀ {ι : Type} [Fintype ι] (K : ι → Matrix B A ℂ) (r r' : R) (b b' : B),
      (∑ i, proj (X * (K i)ᵀ)) (r, b) (r', b') =
        (∑ i, K i * (Matrix.of fun a a' => X r a * star (X r' a')) * (K i)ᴴ) b b' :=
    fun K r r' b b' => by
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, proj,
        Matrix.of_apply, Matrix.transpose_apply, star_sum, star_mul']
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
  ext ⟨r, b⟩ ⟨r', b'⟩
  rw [expand, expand, (sameFam_iff K L).1 h]

theorem SameFam.complete [DecidableEq A] {ι κ : Type} [Fintype ι] [Fintype κ]
    {K : ι → Matrix B A ℂ} {L : κ → Matrix B A ℂ} (h : SameFam K L)
    (hK : ∑ i, (K i)ᴴ * K i = 1) : ∑ j, (L j)ᴴ * L j = 1 := by
  have expand : ∀ {ι : Type} [Fintype ι] (K : ι → Matrix B A ℂ) (a a' : A),
      (∑ i, (K i)ᴴ * K i) a a' = ∑ b, (∑ i, proj (K i)ᵀ) (a', b) (a, b) := fun K a a' => by
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, proj,
      Matrix.of_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  ext a a'
  rw [expand, ← h, ← expand, hK]

theorem Chan.choi_eq [DecidableEq A] (N : Chan A B) : N.choi = ∑ i, proj (N.K i)ᵀ := by
  ext p q; simp [Chan.choi, proj, Matrix.sum_apply]

theorem same_iff_choi [DecidableEq A] (N M : Chan A B) : N.Same M ↔ N.choi = M.choi := by
  rw [N.choi_eq, M.choi_eq]
  exact (sameFam_iff N.K M.K).symm

theorem isState_proj {X : Matrix A B ℂ} (h : hs X = 1) : IsState (proj X) :=
  ⟨proj_posSemidef _, by rw [proj_trace, h]; simp⟩

theorem isState_sum {ι : Type} [Fintype ι] {ψ : ι → Matrix A B ℂ} (h : ∑ i, hs (ψ i) = 1) :
    IsState (∑ i, proj (ψ i)) :=
  ⟨Matrix.posSemidef_sum _ fun i _ => proj_posSemidef _, by
    rw [Matrix.trace_sum]; simp_rw [proj_trace]; exact_mod_cast h⟩

/-- Every state is a normalized finite sum of rank-one terms. -/
theorem IsState.ensemble [DecidableEq A] [DecidableEq B] {σ : Matrix (A × B) (A × B) ℂ}
    (h : IsState σ) : ∃ ψ : A × B → Matrix A B ℂ, σ = ∑ k, proj (ψ k) ∧ ∑ k, hs (ψ k) = 1 := by
  obtain ⟨ψ, hψ⟩ := exists_ensemble h.1
  refine ⟨ψ, hψ, ?_⟩
  have := h.2
  rw [hψ, Matrix.trace_sum] at this
  simp_rw [proj_trace] at this
  exact_mod_cast this

theorem sum_hs_of_state [DecidableEq A] [DecidableEq B] {σ : Matrix (A × B) (A × B) ℂ}
    (h : IsState σ) {ι : Type} [Fintype ι] {ψ : ι → Matrix A B ℂ} (hψ : σ = ∑ k, proj (ψ k)) :
    ∑ k, hs (ψ k) = 1 := by
  have := h.2
  rw [hψ, Matrix.trace_sum] at this
  simp_rw [proj_trace] at this
  exact_mod_cast this

/-- Kraus families preserve total weight on coefficient matrices. -/
theorem sum_hs_kraus [DecidableEq A] {ι : Type} [Fintype ι] {K : ι → Matrix B A ℂ}
    (hK : ∑ i, (K i)ᴴ * K i = 1) (X : Matrix R A ℂ) : ∑ i, hs (X * (K i)ᵀ) = hs X := by
  classical
  exact sum_hs_mul_right (X := fun _ : ι => B) K hK X

end InfoTheory.PaperProofs.QubitLocc
