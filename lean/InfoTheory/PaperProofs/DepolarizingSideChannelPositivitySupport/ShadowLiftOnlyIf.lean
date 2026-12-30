import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ObservableShadowing
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lemma 3 "Only If" Direction (`lem:shadow-lift`)

Completes Lemma 3 (`lem:shadow-lift`) of `paper/depolarizing-side-channel-positivity/main.tex`
by proving the converse (`⇒`) direction:

If a Hermiticity-preserving linear map `J : L(B) → L(E)` is unbiased with respect to the
Stinespring isometry `V : A → B ⊗ E` and obeys the complete `u`-relaxed second-moment bound
for all finite references `R`, pure inputs `ψ ∈ R ⊗ A`, and Hermitian observables `H ∈ L(RB)`,
then there exists `T : Matrix (B × E) (B × E) ℂ` with `OpNormLe T u` and
`SatisfiesLiftConstraints V T J`.

Together with `lem_shadow_lift_of_opNorm` and `lem_shadow_lift_norm_ge_one` in
`ObservableShadowing.lean`, this establishes the full bidirectional characterization
`lem_shadow_lift_iff`.
-/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped Matrix ComplexOrder BigOperators Kronecker

noncomputable section

/-- Action of `(id_R ⊗ J)` on a matrix `H : Matrix (R × B) (R × B) ℂ`. -/
def idTensorLift {R B E : Type*} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (J : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ) (H : Matrix (R × B) (R × B) ℂ) :
    Matrix (R × E) (R × E) ℂ :=
  Matrix.of fun ⟨r1, e1⟩ ⟨r2, e2⟩ =>
    J (Matrix.of fun b1 b2 => H (r1, b1) (r2, b2)) e1 e2

/-- Receiver action vector `(H ⊗ I_E)(I_R ⊗ V) ψ ∈ R × (B × E)`. -/
def recvActionVec {R B E A : Type*} [Fintype R] [Fintype B] [Fintype E] [Fintype A]
    (V : Matrix (B × E) A ℂ) (H : Matrix (R × B) (R × B) ℂ) (ψ : R × A → ℂ) :
    R × (B × E) → ℂ :=
  fun ⟨r, b, e⟩ =>
    ∑ r' : R, ∑ b' : B, H (r, b) (r', b') * (∑ a : A, V (b', e) a * ψ (r', a))

/-- Environment action vector `((id_R ⊗ J)(H) ⊗ I_B)(I_R ⊗ V) ψ ∈ R × (B × E)`. -/
def envActionVec {R B E A : Type*} [Fintype R] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A]
    (V : Matrix (B × E) A ℂ) (J : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ)
    (H : Matrix (R × B) (R × B) ℂ) (ψ : R × A → ℂ) :
    R × (B × E) → ℂ :=
  fun ⟨r, b, e⟩ =>
    ∑ r' : R, ∑ e' : E, idTensorLift J H (r, e) (r', e') * (∑ a : A, V (b, e') a * ψ (r', a))

/-- Hermiticity-preserving predicate for `J : L(B) → L(E)`. -/
def IsHermitianPreserving {B E : Type*} (J : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ) : Prop :=
  ∀ Y : Matrix B B ℂ, J Yᴴ = (J Y)ᴴ

/-- Complete `u`-relaxed second-moment bound on all finite reference systems `R` (encoded as
`Fin d`) and all Hermitian observables `H` and pure inputs `ψ`. -/
def RelaxedSecondMomentBound {B E A : Type*} [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    (V : Matrix (B × E) A ℂ) (J : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ) (u : ℝ) : Prop :=
  ∀ (d : ℕ) (H : Matrix (Fin d × B) (Fin d × B) ℂ) (ψ : Fin d × A → ℂ),
    H.IsHermitian →
    vecNormSq (envActionVec V J H ψ) ≤ u ^ 2 * vecNormSq (recvActionVec V H ψ)

/-- Step 1: Extending the relaxed second-moment bound from Hermitian `H` to arbitrary
(not necessarily Hermitian) `M : Matrix (Fin d × B) (Fin d × B) ℂ` via the Hermitian dilation
`H̃ = |0⟩⟨1| ⊗ M + |1⟩⟨0| ⊗ M†` on `Fin (2 * d)`. -/
private lemma relaxedSecondMoment_nonHermitian {B E A : Type*} [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    {V : Matrix (B × E) A ℂ} {J : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ} {u : ℝ}
    (hJ : IsHermitianPreserving J) (hbd : RelaxedSecondMomentBound V J u)
    {d : ℕ} (M : Matrix (Fin d × B) (Fin d × B) ℂ) (ψ : Fin d × A → ℂ) :
    vecNormSq (envActionVec V J M ψ) ≤ u ^ 2 * vecNormSq (recvActionVec V M ψ) := by
  -- Encode `Fin 2 × Fin d` into `Fin (2 * d)` via `finProdFinEquiv`.
  let e : Fin 2 × Fin d ≃ Fin (2 * d) := finProdFinEquiv
  let H : Matrix (Fin (2 * d) × B) (Fin (2 * d) × B) ℂ :=
    Matrix.of fun ⟨i1, b1⟩ ⟨i2, b2⟩ =>
      let ⟨c1, r1⟩ := e.symm i1
      let ⟨c2, r2⟩ := e.symm i2
      if c1 = 0 ∧ c2 = 1 then M (r1, b1) (r2, b2)
      else if c1 = 1 ∧ c2 = 0 then star (M (r2, b2) (r1, b1))
      else 0
  have hH : H.IsHermitian := by
    ext ⟨i1, b1⟩ ⟨i2, b2⟩
    simp only [H, Matrix.conjTranspose_apply, Matrix.of_apply]
    rcases h1 : e.symm i1 with ⟨c1, r1⟩
    rcases h2 : e.symm i2 with ⟨c2, r2⟩
    fin_cases c1 <;> fin_cases c2 <;> simp
  let ψ' : Fin (2 * d) × A → ℂ := fun ⟨i, a⟩ =>
    let ⟨c, r⟩ := e.symm i
    if c = 1 then ψ (r, a) else 0
  have hrecv : vecNormSq (recvActionVec V H ψ') = vecNormSq (recvActionVec V M ψ) := by
    unfold vecNormSq
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [← e.sum_comp]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have h1_zero : ∑ r : Fin d, ∑ p : B × E, ‖recvActionVec V H ψ' (e (1, r), p)‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun ⟨b, ee⟩ _ => ?_
      have hv : recvActionVec V H ψ' (e (1, r), b, ee) = 0 := by
        unfold recvActionVec; dsimp only
        rw [← e.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
        simp only [H, ψ', Matrix.of_apply, Equiv.symm_apply_apply]
        simp
      simp [hv]
    rw [h1_zero, add_zero]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ⟨b, ee⟩ _ => ?_
    congr 2
    unfold recvActionVec; dsimp only
    rw [← e.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [H, ψ', Matrix.of_apply, Equiv.symm_apply_apply]
    simp
  have henv : vecNormSq (envActionVec V J H ψ') = vecNormSq (envActionVec V J M ψ) := by
    unfold vecNormSq
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [← e.sum_comp]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have h1_zero : ∑ r : Fin d, ∑ p : B × E, ‖envActionVec V J H ψ' (e (1, r), p)‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun ⟨b, ee⟩ _ => ?_
      have hv : envActionVec V J H ψ' (e (1, r), b, ee) = 0 := by
        unfold envActionVec; dsimp only
        rw [← e.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
        simp only [ψ', Equiv.symm_apply_apply]
        have hzero : ∀ r' : Fin d, ∀ e' : E, idTensorLift J H (e (1, r), ee) (e (1, r'), e') = 0 := by
          intro r' e'
          simp only [idTensorLift, H, Matrix.of_apply, Equiv.symm_apply_apply]
          have hM0 : (Matrix.of fun b1 b2 : B => (0 : ℂ)) = 0 := by ext; rfl
          simp [hM0, map_zero]
        simp [hzero]
      simp [hv]
    rw [h1_zero, add_zero]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ⟨b, ee⟩ _ => ?_
    congr 2
    unfold envActionVec; dsimp only
    rw [← e.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [ψ', Equiv.symm_apply_apply]
    have h0 : ∑ x : Fin d, ∑ e' : E,
        idTensorLift J H (e (0, r), ee) (e (0, x), e') * ∑ a : A, V (b, e') a * 0 = 0 := by
      simp
    simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte, Fin.reduceEq, mul_zero, Finset.sum_const_zero,
      zero_add]
    refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun e' _ => ?_
    congr 1
    simp only [idTensorLift, H, Matrix.of_apply, Equiv.symm_apply_apply]
    simp
  have h := hbd (2 * d) H ψ' hH
  rwa [hrecv, henv] at h

/-- Step 2: Finite-list contraction inequality on the subspace `W = span{(Y ⊗ I_E) V ψ}`:
`‖∑_k (I_B ⊗ J(Y_k)) V ψ_k‖_2^2 ≤ u^2 ‖∑_k (Y_k ⊗ I_E) V ψ_k‖_2^2`. -/
private lemma relaxedSecondMoment_list {B E A : Type*} [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    {V : Matrix (B × E) A ℂ} {J : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ} {u : ℝ}
    (hJ : IsHermitianPreserving J) (hbd : RelaxedSecondMomentBound V J u)
    {m : ℕ} (Y : Fin m → Matrix B B ℂ) (ψ : Fin m → A → ℂ) :
    vecNormSq (∑ k : Fin m, (((1 : Matrix B B ℂ) ⊗ₖ J (Y k)).mulVec (V.mulVec (ψ k)))) ≤
      u ^ 2 * vecNormSq (∑ k : Fin m, ((Y k ⊗ₖ (1 : Matrix E E ℂ)).mulVec (V.mulVec (ψ k)))) := by
  cases m with
  | zero => simp [vecNormSq]
  | succ m =>
    let M : Matrix (Fin (m + 1) × B) (Fin (m + 1) × B) ℂ :=
      Matrix.of fun ⟨r1, b1⟩ ⟨r2, b2⟩ => if r1 = 0 then Y r2 b1 b2 else 0
    let ψ' : Fin (m + 1) × A → ℂ := fun ⟨r, a⟩ => ψ r a
    have hrecv : vecNormSq (recvActionVec V M ψ') =
        vecNormSq (∑ k : Fin (m + 1), ((Y k ⊗ₖ (1 : Matrix E E ℂ)).mulVec (V.mulVec (ψ k)))) := by
      unfold vecNormSq
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (m + 1))]
      · refine Finset.sum_congr rfl fun ⟨b, e⟩ _ => ?_
        congr 2
        simp only [recvActionVec, M, ψ', Matrix.of_apply, ↓reduceIte, Finset.sum_apply,
          Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
          Matrix.one_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_eq_single e]
        · simp
        · intro e' _ he'; simp [Ne.symm he']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r _ hr
        refine Finset.sum_eq_zero fun ⟨b, e⟩ _ => ?_
        have : recvActionVec V M ψ' (r, b, e) = 0 := by simp [recvActionVec, M, hr]
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have henv : vecNormSq (envActionVec V J M ψ') =
        vecNormSq (∑ k : Fin (m + 1), (((1 : Matrix B B ℂ) ⊗ₖ J (Y k)).mulVec (V.mulVec (ψ k)))) := by
      unfold vecNormSq
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (m + 1))]
      · refine Finset.sum_congr rfl fun ⟨b, e⟩ _ => ?_
        congr 2
        simp only [envActionVec, idTensorLift, M, ψ', Matrix.of_apply, ↓reduceIte,
          Finset.sum_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          Matrix.kroneckerMap_apply, Matrix.one_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hYk : (Matrix.of fun b1 b2 : B => Y k b1 b2) = Y k := by ext; rfl
        rw [hYk]
        rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte, one_mul]
        · intro b' _ hb'; simp [Ne.symm hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r _ hr
        refine Finset.sum_eq_zero fun ⟨b, e⟩ _ => ?_
        have : envActionVec V J M ψ' (r, b, e) = 0 := by
          unfold envActionVec idTensorLift
          have hM0 : (Matrix.of fun b1 b2 : B => (0 : ℂ)) = 0 := by ext; rfl
          simp [M, hr, hM0, map_zero]
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h := relaxedSecondMoment_nonHermitian hJ hbd M ψ'
    rwa [hrecv, henv] at h

/-- **Lemma 3 (`⇒` direction)**: If a Hermiticity-preserving linear map `J : L(B) → L(E)` is
unbiased and satisfies the complete `u`-relaxed second-moment bound, then there exists a linear
operator `T : Matrix (B × E) (B × E) ℂ` with `OpNormLe T u` and `SatisfiesLiftConstraints V T J`. -/
theorem lem_shadow_lift_only_if {B E A : Type*} [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    {V : Matrix (B × E) A ℂ} {J : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ} {u : ℝ}
    (hJ : IsHermitianPreserving J) (hunb : IsUnbiasedLift V J)
    (hbd : RelaxedSecondMomentBound V J u) :
    ∃ T : Matrix (B × E) (B × E) ℂ, OpNormLe T u ∧ SatisfiesLiftConstraints V T J := by
  classical
  -- Consider the Euclidean space `H := EuclideanSpace ℂ (B × E)` and the linear map
  -- `Φ_B : (Matrix B B ℂ × (A → ℂ)) →ₗ ...`? Even simpler: use the basis of `Matrix B B ℂ` and `A → ℂ`!
  -- Define `Φ_B, Φ_E : (B × B × A → ℂ) →ₗ[ℂ] (B × E → ℂ)` where the basis element `(b1, b2, a)`
  -- maps to `(E_{b1,b2} ⊗ 1_E) V e_a` and `(1_B ⊗ J(E_{b1,b2})) V e_a`!
  let Ebasis : B × B → Matrix B B ℂ := fun ⟨b1, b2⟩ => Matrix.single b1 b2 1
  let eA : A → (A → ℂ) := fun a => fun a' => if a' = a then 1 else 0
  let ΦB : ((B × B) × A → ℂ) →ₗ[ℂ] (B × E → ℂ) :=
    { toFun := fun c =>
        ∑ p : (B × B) × A, c p • ((Ebasis p.1 ⊗ₖ (1 : Matrix E E ℂ)).mulVec (V.mulVec (eA p.2)))
      map_add' := fun c1 c2 => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun s c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  let ΦE : ((B × B) × A → ℂ) →ₗ[ℂ] (B × E → ℂ) :=
    { toFun := fun c =>
        ∑ p : (B × B) × A, c p • (((1 : Matrix B B ℂ) ⊗ₖ J (Ebasis p.1)).mulVec (V.mulVec (eA p.2)))
      map_add' := fun c1 c2 => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun s c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  -- Contraction bound `vecNormSq (ΦE c) ≤ u^2 * vecNormSq (ΦB c)` from `relaxedSecondMoment_list`!
  have hcontr : ∀ c : (B × B) × A → ℂ, vecNormSq (ΦE c) ≤ u ^ 2 * vecNormSq (ΦB c) := fun c => by
    let eqv : Fin (Fintype.card ((B × B) × A)) ≃ (B × B) × A := (Fintype.equivFin _).symm
    let Yk : Fin (Fintype.card ((B × B) × A)) → Matrix B B ℂ := fun k => c (eqv k) • Ebasis (eqv k).1
    let ψk : Fin (Fintype.card ((B × B) × A)) → A → ℂ := fun k => eA (eqv k).2
    have hE_eq : ΦE c = ∑ k, ((1 : Matrix B B ℂ) ⊗ₖ J (Yk k)).mulVec (V.mulVec (ψk k)) := by
      dsimp only [ΦE, LinearMap.coe_mk, AddHom.coe_mk]
      exact (Fintype.sum_equiv eqv
        (fun k => ((1 : Matrix B B ℂ) ⊗ₖ J (Yk k)).mulVec (V.mulVec (ψk k)))
        (fun p => c p • ((1 : Matrix B B ℂ) ⊗ₖ J (Ebasis p.1)).mulVec (V.mulVec (eA p.2)))
        fun k => by
          dsimp only [Yk, ψk]
          rw [map_smul, Matrix.kroneckerMap_smul_right, Matrix.smul_mulVec]
          intro _ _; exact mul_smul_comm _ _ _).symm
    have hB_eq : ΦB c = ∑ k, (Yk k ⊗ₖ (1 : Matrix E E ℂ)).mulVec (V.mulVec (ψk k)) := by
      dsimp only [ΦB, LinearMap.coe_mk, AddHom.coe_mk]
      exact (Fintype.sum_equiv eqv
        (fun k => (Yk k ⊗ₖ (1 : Matrix E E ℂ)).mulVec (V.mulVec (ψk k)))
        (fun p => c p • (Ebasis p.1 ⊗ₖ (1 : Matrix E E ℂ)).mulVec (V.mulVec (eA p.2)))
        fun k => by
          dsimp only [Yk, ψk]
          rw [Matrix.kroneckerMap_smul_left, Matrix.smul_mulVec]
          intro _ _; exact smul_mul_assoc _ _ _).symm
    rw [hE_eq, hB_eq]
    exact relaxedSecondMoment_list hJ hbd Yk ψk
  -- Every `(Y ⊗ 1_E) V ψ` is `ΦB c` and `(1_B ⊗ J Y) V ψ` is `ΦE c` for `c ((b1, b2), a) = Y b1 b2 * ψ a`!
  have hY_rep : ∀ (Y : Matrix B B ℂ) (ψ : A → ℂ),
      let c : (B × B) × A → ℂ := fun ⟨⟨b1, b2⟩, a⟩ => Y b1 b2 * ψ a
      ΦB c = (Y ⊗ₖ (1 : Matrix E E ℂ)).mulVec (V.mulVec ψ) ∧
      ΦE c = ((1 : Matrix B B ℂ) ⊗ₖ J Y).mulVec (V.mulVec ψ) := fun Y ψ => by
    dsimp only
    have hY_decomp : Y = ∑ p : B × B, Y p.1 p.2 • Ebasis p := by
      ext b1 b2
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Ebasis, Matrix.single_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b1]
      · rw [Finset.sum_eq_single b2]
        · simp
        · intro b' _ hb'; simp [hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b' _ hb'; refine Finset.sum_eq_zero fun _ _ => by simp [hb']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hψ_decomp : ψ = ∑ a : A, ψ a • eA a := by
      ext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eA]
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'; simp [Ne.symm ha']
      · intro h; exact absurd (Finset.mem_univ _) h
    constructor
    · ext ⟨b, e⟩
      dsimp only [ΦB, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Ebasis, eA,
        Matrix.single_apply]
      rw [Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun b2 _ => ?_
        rw [Finset.sum_eq_single e]
        · simp only [↓reduceIte, mul_one, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single b2]
          · rw [Finset.sum_eq_single e]
            · rw [Finset.sum_eq_single a]
              · simp; ring
              · intro a' _ ha'; simp [ha']
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro e' _ he'; simp [Ne.symm he']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b' _ hb'; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro e' _ he'; simp [Ne.symm he']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b1 _ hb1; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hb1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · ext ⟨b, e⟩
      dsimp only [ΦE, LinearMap.coe_mk, AddHom.coe_mk]
      have hJY : J Y = ∑ p : B × B, Y p.1 p.2 • J (Ebasis p) := by
        conv_lhs => rw [hY_decomp]
        simp only [map_sum, map_smul]
      rw [hJY]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.sum_apply,
        Matrix.smul_apply, eA]
      have hL_inner : ∀ b1 b2 a,
          (∑ b' : B, ∑ e' : E, (if b = b' then (1 : ℂ) else 0) * J (Ebasis (b1, b2)) e e' *
            ∑ a' : A, V (b', e') a' * (if a' = a then 1 else 0)) =
          ∑ e' : E, J (Ebasis (b1, b2)) e e' * V (b, e') a := fun b1 b2 a => by
        rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte, one_mul]
          refine Finset.sum_congr rfl fun e' _ => ?_
          congr 1
          rw [Finset.sum_eq_single a]
          · simp
          · intro a' _ ha'; simp [ha']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b' _ hb'; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR_collapse :
          (∑ b' : B, ∑ e' : E, (if b = b' then (1 : ℂ) else 0) *
            (∑ b1 : B, ∑ b2 : B, Y b1 b2 * J (Ebasis (b1, b2)) e e') *
            ∑ a : A, V (b', e') a * ψ a) =
          ∑ e' : E, (∑ b1 : B, ∑ b2 : B, Y b1 b2 * J (Ebasis (b1, b2)) e e') *
            ∑ a : A, V (b, e') a * ψ a := by
        rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte, one_mul]
        · intro b' _ hb'; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hL_inner]
      rw [hR_collapse]
      simp only [Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      conv_rhs => arg 2; ext a; rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      conv_rhs => arg 2; ext a; rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun e' _ => by ring
  -- Define `T_0 : LinearMap.range ΦB →ₗ[ℂ] (B × E → ℂ)` by choosing a preimage in `ΦB`.
  have hker : LinearMap.ker ΦB ≤ LinearMap.ker ΦE := fun c hc => by
    rw [LinearMap.mem_ker] at hc ⊢
    have h0 := hcontr c
    rw [hc] at h0
    have hzero : vecNormSq (0 : B × E → ℂ) = 0 := by simp [vecNormSq]
    rw [hzero, mul_zero] at h0
    have hle0 : vecNormSq (ΦE c) = 0 := le_antisymm h0 (vecNormSq_nonneg _)
    ext p
    have hp : ‖ΦE c p‖ ^ 2 = 0 := by
      have hge := Finset.single_le_sum (f := fun q => ‖ΦE c q‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
      unfold vecNormSq at hle0
      linarith [sq_nonneg ‖ΦE c p‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
  -- Factor `ΦE` through `W := LinearMap.range ΦB`:
  let W_fun : Submodule ℂ (B × E → ℂ) := LinearMap.range ΦB
  -- Transport `W_fun` to `EuclideanSpace ℂ (B × E)` via `WithLp.equiv 2 (B × E → ℂ)`.
  let toEuc : (B × E → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (B × E) := (WithLp.linearEquiv 2 ℂ (B × E → ℂ)).symm
  let W : Submodule ℂ (EuclideanSpace ℂ (B × E)) := W_fun.map toEuc.toLinearMap
  haveI : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  let P_W : (B × E → ℂ) →ₗ[ℂ] (B × E → ℂ) :=
    toEuc.symm.toLinearMap.comp (W.starProjection.toLinearMap.comp toEuc.toLinearMap)
  have hPW_mem : ∀ v : B × E → ℂ, P_W v ∈ W_fun := fun v => by
    have hmem : W.starProjection (toEuc v) ∈ W := Submodule.starProjection_apply_mem W (toEuc v)
    rcases Submodule.mem_map.mp hmem with ⟨w, hw, hw_eq⟩
    change toEuc.symm (W.starProjection (toEuc v)) ∈ W_fun
    rw [← hw_eq]
    simpa only [LinearEquiv.coe_coe, toEuc.symm_apply_apply] using hw
  have hPW_id : ∀ v ∈ W_fun, P_W v = v := fun v hv => by
    have hmem : toEuc v ∈ W := Submodule.mem_map_of_mem hv
    change toEuc.symm (W.starProjection (toEuc v)) = v
    rw [Submodule.starProjection_eq_self_iff.mpr hmem]
    exact toEuc.symm_apply_apply v
  have hPW_norm : ∀ v : B × E → ℂ, vecNormSq (P_W v) ≤ vecNormSq v := fun v => by
    have hnorm : ‖W.starProjection (toEuc v)‖ ≤ ‖toEuc v‖ :=
      Submodule.norm_starProjection_apply_le W (toEuc v)
    have hsq : ∀ w : B × E → ℂ, ‖toEuc w‖ ^ 2 = vecNormSq w := fun w => by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    have h1 : vecNormSq (P_W v) = ‖W.starProjection (toEuc v)‖ ^ 2 := by
      rw [← hsq (P_W v)]
      have heq : toEuc (P_W v) = W.starProjection (toEuc v) := toEuc.apply_symm_apply _
      rw [heq]
    rw [h1, ← hsq v]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  -- Define `T_lin : (B × E → ℂ) →ₗ[ℂ] (B × E → ℂ)` by `v ↦ ΦE (choose preimage of P_W v)`.
  let T_lin : (B × E → ℂ) →ₗ[ℂ] (B × E → ℂ) :=
    { toFun := fun v => ΦE (Classical.choose (hPW_mem v))
      map_add' := fun v1 v2 => by
        set c1 := Classical.choose (hPW_mem v1)
        set c2 := Classical.choose (hPW_mem v2)
        set c12 := Classical.choose (hPW_mem (v1 + v2))
        have h1 : ΦB c1 = P_W v1 := Classical.choose_spec (hPW_mem v1)
        have h2 : ΦB c2 = P_W v2 := Classical.choose_spec (hPW_mem v2)
        have h12 : ΦB c12 = P_W (v1 + v2) := Classical.choose_spec (hPW_mem (v1 + v2))
        have hdiff : c12 - (c1 + c2) ∈ LinearMap.ker ΦB := by
          rw [LinearMap.mem_ker, map_sub, map_add, h12, h1, h2, map_add, sub_self]
        have hE := hker hdiff
        rw [LinearMap.mem_ker, map_sub, map_add, sub_eq_zero] at hE
        exact hE
      map_smul' := fun s v => by
        set c := Classical.choose (hPW_mem v)
        set cs := Classical.choose (hPW_mem (s • v))
        have h1 : ΦB c = P_W v := Classical.choose_spec (hPW_mem v)
        have h2 : ΦB cs = P_W (s • v) := Classical.choose_spec (hPW_mem (s • v))
        have hdiff : cs - s • c ∈ LinearMap.ker ΦB := by
          rw [LinearMap.mem_ker, map_sub, map_smul, h2, h1, map_smul, sub_self]
        have hE := hker hdiff
        rw [LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at hE
        simpa using hE }
  let T : Matrix (B × E) (B × E) ℂ := LinearMap.toMatrix' T_lin
  have hT_mulVec : ∀ v, T.mulVec v = T_lin v := fun v => LinearMap.toMatrix'_mulVec T_lin v
  refine ⟨T, ?_, ⟨?_, ?_⟩⟩
  · -- `OpNormLe T u`
    intro v
    rw [hT_mulVec]
    set c := Classical.choose (hPW_mem v)
    have hc : ΦB c = P_W v := Classical.choose_spec (hPW_mem v)
    calc vecNormSq (ΦE c)
        ≤ u ^ 2 * vecNormSq (ΦB c) := hcontr c
      _ = u ^ 2 * vecNormSq (P_W v) := by rw [hc]
      _ ≤ u ^ 2 * vecNormSq v := mul_le_mul_of_nonneg_left (hPW_norm v) (sq_nonneg u)
  · -- `T * (Y ⊗ 1_E) * V = (1_B ⊗ J Y) * V`
    intro Y
    apply Matrix.ext_of_mulVec_single
    intro a
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hT_mulVec]
    have ⟨hBrep, hErep⟩ := hY_rep Y (Pi.single a 1)
    set c : (B × B) × A → ℂ := fun ⟨⟨b1, b2⟩, a'⟩ => Y b1 b2 * (Pi.single a (1 : ℂ) : A → ℂ) a'
    have hmem : (Y ⊗ₖ (1 : Matrix E E ℂ)).mulVec (V.mulVec (Pi.single a 1)) ∈ W_fun :=
      ⟨c, hBrep⟩
    have hPW_eq : P_W ((Y ⊗ₖ (1 : Matrix E E ℂ)).mulVec (V.mulVec (Pi.single a 1))) = ΦB c := by
      rw [hPW_id _ hmem, hBrep]
    set c' := Classical.choose (hPW_mem ((Y ⊗ₖ (1 : Matrix E E ℂ)).mulVec (V.mulVec (Pi.single a 1))))
    have hc' : ΦB c' = P_W ((Y ⊗ₖ (1 : Matrix E E ℂ)).mulVec (V.mulVec (Pi.single a 1))) :=
      Classical.choose_spec (hPW_mem ((Y ⊗ₖ (1 : Matrix E E ℂ)).mulVec (V.mulVec (Pi.single a 1))))
    have hdiff : c' - c ∈ LinearMap.ker ΦB := by
      rw [LinearMap.mem_ker, map_sub, hc', hPW_eq, sub_self]
    have hE := hker hdiff
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hE
    change ΦE c' = ((1 : Matrix B B ℂ) ⊗ₖ J Y).mulVec (V.mulVec (Pi.single a 1))
    rw [hE, hErep]
  · -- `Vᴴ * T * (Y ⊗ 1_E) * V = Vᴴ * (Y ⊗ 1_E) * V`
    intro Y
    -- Follows from the first constraint + `hunb Y`!
    have h1 : T * (Y ⊗ₖ (1 : Matrix E E ℂ)) * V = ((1 : Matrix B B ℂ) ⊗ₖ J Y) * V := by
      apply Matrix.ext_of_mulVec_single
      intro a
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hT_mulVec]
      have ⟨hBrep, hErep⟩ := hY_rep Y (Pi.single a 1)
      set c : (B × B) × A → ℂ := fun ⟨⟨b1, b2⟩, a'⟩ => Y b1 b2 * (Pi.single a (1 : ℂ) : A → ℂ) a'
      have hmem : (Y ⊗ₖ (1 : Matrix E E ℂ)).mulVec (V.mulVec (Pi.single a 1)) ∈ W_fun :=
        ⟨c, hBrep⟩
      have hPW_eq : P_W ((Y ⊗ₖ (1 : Matrix E E ℂ)).mulVec (V.mulVec (Pi.single a 1))) = ΦB c := by
        rw [hPW_id _ hmem, hBrep]
      set c' := Classical.choose (hPW_mem ((Y ⊗ₖ (1 : Matrix E E ℂ)).mulVec (V.mulVec (Pi.single a 1))))
      have hc' : ΦB c' = P_W ((Y ⊗ₖ (1 : Matrix E E ℂ)).mulVec (V.mulVec (Pi.single a 1))) :=
        Classical.choose_spec (hPW_mem ((Y ⊗ₖ (1 : Matrix E E ℂ)).mulVec (V.mulVec (Pi.single a 1))))
      have hdiff : c' - c ∈ LinearMap.ker ΦB := by
        rw [LinearMap.mem_ker, map_sub, hc', hPW_eq, sub_self]
      have hE := hker hdiff
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hE
      change ΦE c' = ((1 : Matrix B B ℂ) ⊗ₖ J Y).mulVec (V.mulVec (Pi.single a 1))
      rw [hE, hErep]
    calc Vᴴ * T * (Y ⊗ₖ (1 : Matrix E E ℂ)) * V
        = Vᴴ * (T * (Y ⊗ₖ (1 : Matrix E E ℂ)) * V) := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * (((1 : Matrix B B ℂ) ⊗ₖ J Y) * V) := by rw [h1]
      _ = Vᴴ * ((1 : Matrix B B ℂ) ⊗ₖ J Y) * V := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * (Y ⊗ₖ (1 : Matrix E E ℂ)) * V := hunb Y

/-- **Lemma 3 (Complete bidirectional characterization `lem:shadow-lift`)**:
For any Stinespring isometry `V : A → B ⊗ E`, Hermiticity-preserving linear map `J : L(B) → L(E)`,
and `u ≥ 0`, unbiasedness plus the complete `u`-relaxed second-moment bound holds if and only if
there exists `T : Matrix (B × E) (B × E) ℂ` with `OpNormLe T u` and `SatisfiesLiftConstraints V T J`. -/
theorem lem_shadow_lift_iff {B E A : Type*} [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    {V : Matrix (B × E) A ℂ} {J : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ} {u : ℝ}
    (hJ : IsHermitianPreserving J) :
    (IsUnbiasedLift V J ∧ RelaxedSecondMomentBound V J u) ↔
      ∃ T : Matrix (B × E) (B × E) ℂ, OpNormLe T u ∧ SatisfiesLiftConstraints V T J := by
  constructor
  · rintro ⟨hunb, hbd⟩
    exact lem_shadow_lift_only_if hJ hunb hbd
  · rintro ⟨T, hT, hL⟩
    refine ⟨?_, ?_⟩
    · intro Y
      have h1 := congrArg (fun M => Vᴴ * M) (hL.1 Y)
      simp only [Matrix.mul_assoc] at h1 ⊢
      rw [← h1]
      simpa only [Matrix.mul_assoc] using hL.2 Y
    · intro d H ψ _
      -- Express `H` as a finite sum of elementary blocks `E_{r1, r2} ⊗ H_{r1, r2}` and apply `lem_shadow_lift_of_opNorm`!
      have hmap : ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ T).mulVec (recvActionVec V H ψ) =
          envActionVec V J H ψ := by
        ext ⟨r, b, e⟩
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
          Matrix.one_apply, recvActionVec, envActionVec, idTensorLift, Matrix.of_apply]
        rw [Finset.sum_eq_single r]
        · simp only [↓reduceIte, one_mul]
          -- Pull `∑ r'` outside and use `T * (H_{r, r'} ⊗ 1_E) * V = (1_B ⊗ J(H_{r, r'})) * V`!
          have hswap :
              ∑ b1 : B, ∑ e1 : E, T (b, e) (b1, e1) *
                ∑ r' : Fin d, ∑ b' : B, H (r, b1) (r', b') * ∑ a : A, V (b', e1) a * ψ (r', a) =
              ∑ r' : Fin d, ∑ a : A,
                (T * ((Matrix.of fun b1 b2 => H (r, b1) (r', b2)) ⊗ₖ (1 : Matrix E E ℂ)) * V) (b, e) a *
                  ψ (r', a) := by
            simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
              Matrix.of_apply, Matrix.one_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]; conv_lhs => arg 2; ext b1; rw [Finset.sum_comm]
            rw [Finset.sum_comm]; conv_lhs => arg 2; ext r'; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r' _ => ?_
            -- Swap sums to bring `a` outside on RHS and match `(b1, e1, b', a)`
            have hR : ∀ a : A,
                ∑ b' : B, ∑ e' : E, ∑ b1 : B, ∑ e1 : E,
                  T (b, e) (b1, e1) * (H (r, b1) (r', b') * if e1 = e' then 1 else 0) * V (b', e') a * ψ (r', a) =
                ∑ b1 : B, ∑ e1 : E, ∑ b' : B, T (b, e) (b1, e1) * (H (r, b1) (r', b') * (V (b', e1) a * ψ (r', a))) := by
              intro a
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext e'; rw [Finset.sum_comm]
              conv_lhs => arg 2; ext e'; arg 2; ext b1; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b1 _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun e1 _ => ?_
              rw [Finset.sum_eq_single e1]
              · refine Finset.sum_congr rfl fun b' _ => by simp only [↓reduceIte, mul_one]; ring
              · intro e' _ he'; refine Finset.sum_eq_zero fun b' _ => by simp [Ne.symm he']
              · intro h; exact absurd (Finset.mem_univ _) h
            conv_rhs => arg 2; ext a; rw [hR a]
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b1 _ => ?_
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e1 _ => ?_
            conv_rhs => rw [Finset.sum_comm]
          rw [hswap]
          simp_rw [hL.1]
          simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r' _ => ?_
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single b]
          · simp only [↓reduceIte, one_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun a _ => by ring
          · intro b' _ hb'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r1 _ hr1; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr1]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hmap]
      unfold vecNormSq
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      have hslice : ∀ p : B × E, ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ T).mulVec (recvActionVec V H ψ) (r, p) =
          T.mulVec (fun q : B × E => recvActionVec V H ψ (r, q)) p := fun p => by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
          Matrix.one_apply]
      simp_rw [hslice]
      exact hT (fun q : B × E => recvActionVec V H ψ (r, q))

end

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
