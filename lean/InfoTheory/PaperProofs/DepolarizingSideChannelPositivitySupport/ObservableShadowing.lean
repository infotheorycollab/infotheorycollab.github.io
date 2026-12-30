import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BkmOrder
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ClosedBkm
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ZeroManifolds

/-!
# Complete Observable Shadowing Lift Norm via `SU(2)` Representation Theory
# (Lemma 3, Theorem 4, and Appendix B)

This module formalizes Section IV (`sec:shadowing`) and Appendix B (`app:shadowing`) of
`paper/depolarizing-side-channel-positivity/main.tex`:

1. **Lemma 3 (`lem:shadow-lift`)**: Stinespring operator-norm characterization of `u`-relaxed
   complete observable shadowing (both directions: `⇐` from an operator `T` with `‖T‖_∞ ≤ u`,
   and `⇒` by extending `T_0` by zero on `Wᗮ` via orthogonal projection; plus `V†TV = I`
   forcing `‖T‖_∞ ≥ 1`).
2. **Appendix B (`app:shadowing`)**: Explicit `8 × 2` Stinespring isometry `V_depol` and
   orthonormal spin-`1/2` partner `U1_depol`, exact Pauli projections `V† W_i = η σ_i` and
   `U1† W_i = -4 √(ab/3) σ_i`, necessity of `p_{11} = 1`, `p_{12} = 0`, and the affine
   constraint `Re s - 4a Re t + √(3a/b) η Re r = d := 3η²/(4b)` (Eq. (34)), and explicit
   Hermitian matrices `J_shadow(I)`, `J_shadow(σ_i)` attaining feasibility for every real
   `(r, t, s)` solving Eq. (34).
3. **Theorem 4 (`thm:shadowing`)**:
   - Part 1: Explicit feasible `SU(2)`-covariant lift with `‖T‖_∞ ≤ 1` for all `p ∈ [1/4, 1]`,
     establishing `t_*(p) = 1`.
   - Part 2: For `p ∈ (0, 1/4)`, strict failure `d > 1 + 4a`, Cauchy–Schwarz ellipse support
     function `Φ(u, p) = u + √((16a² + 4ad)u² - 4ad)` (Eq. (35)), unique solution `t_*(p) > 1`
     given in closed radical form (Eq. (32)), and exact near-boundary derivative
     `lim_{δ→0⁺} (t_*(1/4 - δ) - 1) / δ = 7 / 2` (Eq. (33)).
   - Part 3: Single-observable contrast at `σ = I/2` with observable `Z`: minimum environment
     second moment ratio `η² / (4ab/(a+b) + 2b)`, which equals `20 / 21 < 1` at `p = 1/4`.
-/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped Matrix ComplexOrder BigOperators Kronecker
open Filter Topology

/-! ### Section 1: Lemma 3 — Stinespring Operator-Norm Characterization (`lem:shadow-lift`) -/

/-- Squared Euclidean 2-norm `∑ i, ‖v i‖^2` of a complex vector. -/
noncomputable def vecNormSq {I : Type*} [Fintype I] (v : I → ℂ) : ℝ :=
  ∑ i : I, ‖v i‖ ^ 2

lemma vecNormSq_nonneg {I : Type*} [Fintype I] (v : I → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vecNormSq_eq_dot {I : Type*} [Fintype I] (v : I → ℂ) :
    ((vecNormSq v : ℝ) : ℂ) = star v ⬝ᵥ v := by
  unfold vecNormSq
  rw [Complex.ofReal_sum]
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_mulVec_dotProduct {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (v : J → ℂ) (w : I → ℂ) :
    star (M.mulVec v) ⬝ᵥ w = star v ⬝ᵥ Mᴴ.mulVec w := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Operator-norm bound `‖T‖_∞ ≤ u` stated via Euclidean vector norms. -/
def OpNormLe {I : Type*} [Fintype I] (T : Matrix I I ℂ) (u : ℝ) : Prop :=
  ∀ v : I → ℂ, vecNormSq (T.mulVec v) ≤ u ^ 2 * vecNormSq v

/-- Lift-constraint predicate (Eq. (29)) for a Stinespring isometry `V : (B × E) × A`,
an operator `T` on `B × E`, and a linear Hermiticity-preserving map `J : L(B) → L(E)`. -/
def SatisfiesLiftConstraints {B E A : Type*} [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    (V : Matrix (B × E) A ℂ) (T : Matrix (B × E) (B × E) ℂ)
    (J : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ) : Prop :=
  (∀ Y : Matrix B B ℂ,
    T * (Y ⊗ₖ (1 : Matrix E E ℂ)) * V = ((1 : Matrix B B ℂ) ⊗ₖ J Y) * V) ∧
  (∀ Y : Matrix B B ℂ,
    Vᴴ * T * (Y ⊗ₖ (1 : Matrix E E ℂ)) * V = Vᴴ * (Y ⊗ₖ (1 : Matrix E E ℂ)) * V)

/-- Unbiasedness of `J` with respect to Stinespring isometry `V`:
`V† (I_B ⊗ J(Y)) V = V† (Y ⊗ I_E) V` for all `Y`. -/
def IsUnbiasedLift {B E A : Type*} [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    (V : Matrix (B × E) A ℂ) (J : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ) : Prop :=
  ∀ Y : Matrix B B ℂ,
    Vᴴ * ((1 : Matrix B B ℂ) ⊗ₖ J Y) * V = Vᴴ * (Y ⊗ₖ (1 : Matrix E E ℂ)) * V

/-- **Lemma 3 (`⇐` direction)**: Any pair `(T, J)` satisfying Eq. (29) with `‖T‖_∞ ≤ u` is
unbiased and satisfies the complete `u`-relaxed second-moment bound on every finite reference `R`
and pure input `ψ ∈ R ⊗ A` (hence on every mixed state `ρ` by convexity). -/
theorem lem_shadow_lift_of_opNorm {B E A R : Type*} [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R]
    {V : Matrix (B × E) A ℂ} {T : Matrix (B × E) (B × E) ℂ}
    {J : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ} {u : ℝ}
    (hT : OpNormLe T u) (hL : SatisfiesLiftConstraints V T J) :
    IsUnbiasedLift V J ∧
      ∀ {m : ℕ} (Rops : Fin m → Matrix R R ℂ) (Yops : Fin m → Matrix B B ℂ)
        (ψ : R × A → ℂ),
        vecNormSq ((∑ k : Fin m, Rops k ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ J (Yops k))).mulVec
          (((1 : Matrix R R ℂ) ⊗ₖ V).mulVec ψ)) ≤
        u ^ 2 * vecNormSq ((∑ k : Fin m, Rops k ⊗ₖ (Yops k ⊗ₖ (1 : Matrix E E ℂ))).mulVec
          (((1 : Matrix R R ℂ) ⊗ₖ V).mulVec ψ)) := by
  refine ⟨fun Y => ?_, fun {m} Rops Yops ψ => ?_⟩
  · have h1 := congrArg (fun M => Vᴴ * M) (hL.1 Y)
    simp only [Matrix.mul_assoc] at h1 ⊢
    rw [← h1]
    simpa only [Matrix.mul_assoc] using hL.2 Y
  · -- Key algebraic identity: `(1_R ⊗ T)` maps the receiver vector to the environment vector!
    set vB : R × (B × E) → ℂ :=
      (∑ k : Fin m, Rops k ⊗ₖ (Yops k ⊗ₖ (1 : Matrix E E ℂ))).mulVec
        (((1 : Matrix R R ℂ) ⊗ₖ V).mulVec ψ)
    set vE : R × (B × E) → ℂ :=
      (∑ k : Fin m, Rops k ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ J (Yops k))).mulVec
        (((1 : Matrix R R ℂ) ⊗ₖ V).mulVec ψ)
    have hmap : ((1 : Matrix R R ℂ) ⊗ₖ T).mulVec vB = vE := by
      unfold vB vE
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : ((1 : Matrix R R ℂ) ⊗ₖ T) * (Rops k ⊗ₖ (Yops k ⊗ₖ (1 : Matrix E E ℂ))) =
          Rops k ⊗ₖ (T * (Yops k ⊗ₖ (1 : Matrix E E ℂ))) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      have h2 : (Rops k ⊗ₖ (T * (Yops k ⊗ₖ (1 : Matrix E E ℂ)))) * ((1 : Matrix R R ℂ) ⊗ₖ V) =
          Rops k ⊗ₖ (T * (Yops k ⊗ₖ (1 : Matrix E E ℂ)) * V) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      have h3 : (Rops k ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ J (Yops k))) * ((1 : Matrix R R ℂ) ⊗ₖ V) =
          Rops k ⊗ₖ (((1 : Matrix B B ℂ) ⊗ₖ J (Yops k)) * V) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rw [h1, h2, hL.1 (Yops k), h3]
    rw [← hmap]
    unfold vecNormSq
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hslice : ∀ p : B × E, ((1 : Matrix R R ℂ) ⊗ₖ T).mulVec vB (r, p) =
        T.mulVec (fun q : B × E => vB (r, q)) p := fun p => by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
    simp_rw [hslice]
    exact hT (fun q : B × E => vB (r, q))

/-- **Lemma 3 (lower bound `‖T‖_∞ ≥ 1`)**: If `V` is an isometry (`V† V = 1`) on a nonempty
input space `A` and `V† T V = 1`, then `1 ≤ u` whenever `OpNormLe T u` and `0 ≤ u`. -/
theorem lem_shadow_lift_norm_ge_one {B E A : Type*} [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] [Nonempty A]
    {V : Matrix (B × E) A ℂ} {T : Matrix (B × E) (B × E) ℂ} {u : ℝ}
    (hV : Vᴴ * V = 1) (hVTV : Vᴴ * T * V = 1) (hu0 : 0 ≤ u) (hT : OpNormLe T u) :
    1 ≤ u := by
  obtain ⟨a0⟩ := ‹Nonempty A›
  let e : A → ℂ := fun a => if a = a0 then 1 else 0
  let v : B × E → ℂ := V.mulVec e
  have hv_norm : vecNormSq v = 1 := by
    have h1 : ((vecNormSq v : ℝ) : ℂ) = 1 := by
      rw [vecNormSq_eq_dot]
      have hdot : star v ⬝ᵥ v = star e ⬝ᵥ (Vᴴ * V).mulVec e := by
        unfold v; rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec]
      rw [hdot, hV, Matrix.one_mulVec]
      simp [e, dotProduct]
    exact Complex.ofReal_injective h1
  have hinner : ((1 : ℝ) : ℂ) = star v ⬝ᵥ T.mulVec v := by
    have hdot : star v ⬝ᵥ T.mulVec v = star e ⬝ᵥ (Vᴴ * T * V).mulVec e := by
      unfold v; rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hdot, hVTV, Matrix.one_mulVec]
    simp [e, dotProduct]
  -- Cauchy–Schwarz: `1 = |⟨v, T v⟩|^2 ≤ ‖v‖^2 ‖T v‖^2 ≤ u^2`:
  have hcs : (1 : ℝ) ≤ vecNormSq v * vecNormSq (T.mulVec v) := by
    have h1 : (1 : ℝ) = ‖star v ⬝ᵥ T.mulVec v‖ ^ 2 := by
      rw [← hinner]; norm_num
    rw [h1]
    have htri : ‖star v ⬝ᵥ T.mulVec v‖ ≤ ∑ p : B × E, ‖v p‖ * ‖T.mulVec v p‖ := by
      calc ‖star v ⬝ᵥ T.mulVec v‖
          = ‖∑ p : B × E, star (v p) * T.mulVec v p‖ := rfl
        _ ≤ ∑ p : B × E, ‖star (v p) * T.mulVec v p‖ := norm_sum_le _ _
        _ = ∑ p : B × E, ‖v p‖ * ‖T.mulVec v p‖ := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [norm_mul, Complex.star_def, Complex.norm_conj]
    have hsq : (∑ p : B × E, ‖v p‖ * ‖T.mulVec v p‖) ^ 2 ≤
        (∑ p : B × E, ‖v p‖ ^ 2) * (∑ p : B × E, ‖T.mulVec v p‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖v p‖) (fun p => ‖T.mulVec v p‖)
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hsq
  have hTv := hT v
  rw [hv_norm, one_mul] at hcs
  rw [hv_norm, mul_one] at hTv
  nlinarith

/-! ### Section 2: Appendix B — Exact `8 × 2` `SU(2)` Spin Decomposition & Feasible Lift -/

/-- The 3 traceless Pauli matrices indexed by `Fin 3` (`0 ↦ X, 1 ↦ Y, 2 ↦ Z`). -/
def pauliVec : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => pauliX
  | 1 => pauliY
  | 2 => pauliZ

/-- Stinespring isometry `V_depol : (Fin 2 × Fin 4) × Fin 2` of `D_p` (Eq. (4)):
`(V ψ)_{(b, 0)} = √a ψ_b`, `(V ψ)_{(b, k+1)} = √b (σ_k ψ)_b`. -/
noncomputable def V_depol (p : ℝ) : Matrix (Fin 2 × Fin 4) (Fin 2) ℂ :=
  Matrix.of fun ⟨b, e⟩ a =>
    match e with
    | 0 => (Real.sqrt (depolA p) : ℂ) * pauliI b a
    | 1 => (Real.sqrt (depolB p) : ℂ) * pauliX b a
    | 2 => (Real.sqrt (depolB p) : ℂ) * pauliY b a
    | 3 => (Real.sqrt (depolB p) : ℂ) * pauliZ b a

/-- Orthonormal spin-`1/2` partner isometry `U_1 : (Fin 2 × Fin 4) × Fin 2` (Eq. (33)):
`(U_1 ψ)_{(b, 0)} = -√(3b) ψ_b`, `(U_1 ψ)_{(b, k+1)} = √(a/3) (σ_k ψ)_b`. -/
noncomputable def U1_depol (p : ℝ) : Matrix (Fin 2 × Fin 4) (Fin 2) ℂ :=
  Matrix.of fun ⟨b, e⟩ a =>
    match e with
    | 0 => -(Real.sqrt (3 * depolB p) : ℂ) * pauliI b a
    | 1 => (Real.sqrt (depolA p / 3) : ℂ) * pauliX b a
    | 2 => (Real.sqrt (depolA p / 3) : ℂ) * pauliY b a
    | 3 => (Real.sqrt (depolA p / 3) : ℂ) * pauliZ b a

/-- `V_depol p` is an isometry: `V† V = I_2` for `p ∈ [0, 1]`. -/
theorem V_depol_isometry {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (V_depol p)ᴴ * V_depol p = 1 := by
  have ha0 : 0 ≤ depolA p := by unfold depolA; linarith
  have hb0 : 0 ≤ depolB p := by unfold depolB; linarith
  have hsqA : (Real.sqrt (depolA p) : ℂ) ^ 2 = (depolA p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ha0]
  have hsqB : (Real.sqrt (depolB p) : ℂ) ^ 2 = (depolB p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hb0]
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four,
    Matrix.conjTranspose_apply, V_depol, Matrix.of_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp [pauliI, pauliX, pauliY, pauliZ, Complex.conj_ofReal, Complex.conj_I]
  · ring_nf; rw [Complex.I_sq, hsqA, hsqB]; unfold depolA depolB; push_cast; ring
  · ring_nf; rw [Complex.I_sq, hsqA, hsqB]; unfold depolA depolB; push_cast; ring

/-- `U1_depol p` is an isometry: `U_1† U_1 = I_2` for `p ∈ [0, 1]`. -/
theorem U1_depol_isometry {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (U1_depol p)ᴴ * U1_depol p = 1 := by
  have ha0 : 0 ≤ depolA p := by unfold depolA; linarith
  have hb0 : 0 ≤ depolB p := by unfold depolB; linarith
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq3_4 : (Real.sqrt 3 : ℂ) ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq3]; norm_num
  have hsq3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hsqA : (Real.sqrt (depolA p) : ℂ) ^ 2 = (depolA p : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt ha0]
  have hsqB : (Real.sqrt (depolB p) : ℂ) ^ 2 = (depolB p : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hb0]
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four,
    Matrix.conjTranspose_apply, U1_depol, Matrix.of_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp [pauliI, pauliX, pauliY, pauliZ, Complex.conj_ofReal, Complex.conj_I]
  · field_simp [hsq3_ne]; ring_nf
    simp only [Complex.I_sq, hsq3, hsq3_4, hsqA, hsqB]; unfold depolA depolB; push_cast; ring
  · field_simp [hsq3_ne]; ring_nf
    simp only [Complex.I_sq, hsq3, hsq3_4, hsqA, hsqB]; unfold depolA depolB; push_cast; ring

/-- Orthogonality of the two spin-`1/2` isometries: `U_1† V = 0` for `p ∈ [0, 1]`. -/
theorem U1_depol_orth_V {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (U1_depol p)ᴴ * V_depol p = 0 := by
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four,
    Matrix.conjTranspose_apply, U1_depol, V_depol, Matrix.of_apply, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;>
    simp [pauliI, pauliX, pauliY, pauliZ, Complex.conj_ofReal, Complex.conj_I]
  · field_simp [hsq3_ne]; ring_nf; rw [Complex.I_sq, hsq3]; ring
  · field_simp [hsq3_ne]; ring_nf; rw [Complex.I_sq, hsq3]; ring

/-- Appendix B Pauli overlap: `V† (σ_k ⊗ I_4) V = η σ_k` for `k ∈ {0, 1, 2}`. -/
theorem V_depol_pauli_overlap {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : Fin 3) :
    (V_depol p)ᴴ * (pauliVec k ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V_depol p =
      (depolEta p : ℂ) • pauliVec k := by
  have ha0 : 0 ≤ depolA p := by unfold depolA; linarith
  have hb0 : 0 ≤ depolB p := by unfold depolB; linarith
  have hsqA : (Real.sqrt (depolA p) : ℂ) ^ 2 = (depolA p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ha0]
  have hsqB : (Real.sqrt (depolB p) : ℂ) ^ 2 = (depolB p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hb0]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq]; ring
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, V_depol, pauliVec,
      pauliI, pauliX, pauliY, pauliZ, Complex.conj_ofReal, Complex.conj_I] <;>
    (ring_nf; simp only [Complex.I_sq, hI3, hsqA, hsqB]; unfold depolA depolB depolEta; push_cast; ring)

/-- Appendix B spin-`1/2` cross-overlap: `U_1† (σ_k ⊗ I_4) V = -4 √(ab/3) σ_k` for `k ∈ {0, 1, 2}`. -/
theorem U1_depol_pauli_overlap {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : Fin 3) :
    (U1_depol p)ᴴ * (pauliVec k ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V_depol p =
      ((-4 * Real.sqrt (depolA p * depolB p / 3) : ℝ) : ℂ) • pauliVec k := by
  have ha0 : 0 ≤ depolA p := by unfold depolA; linarith
  have hb0 : 0 ≤ depolB p := by unfold depolB; linarith
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hsplitAB : (Real.sqrt (depolA p * depolB p) : ℂ) =
      (Real.sqrt (depolA p) : ℂ) * (Real.sqrt (depolB p) : ℂ) := by
    exact_mod_cast Real.sqrt_mul ha0 (depolB p)
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq]; ring
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, U1_depol, V_depol, pauliVec,
      pauliI, pauliX, pauliY, pauliZ, Complex.conj_ofReal, Complex.conj_I, hsplitAB] <;>
    (field_simp [hsq3_ne]; ring_nf; simp only [Complex.I_sq, hI3, hsq3]; ring)

/-- The `SU(2)`-commuting operator `T(r, t, s)` on `ℂ^2_B ⊗ ℂ^4_E`:
`T = V V† + r U_1 V† + t U_1 U_1† + s (I_8 - V V† - U_1 U_1†)` (Theorem 4 / Appendix B). -/
noncomputable def T_shadow (p r t s : ℝ) : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
  let V := V_depol p
  let U1 := U1_depol p
  let P32 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ := 1 - V * Vᴴ - U1 * U1ᴴ
  V * Vᴴ + (r : ℂ) • (U1 * Vᴴ) + (t : ℂ) • (U1 * U1ᴴ) + (s : ℂ) • P32

/-- Shadowing parameter `d := 3 η^2 / (4 b)` (Theorem 4). -/
noncomputable def shadowD (p : ℝ) : ℝ := 3 * depolEta p ^ 2 / (4 * depolB p)

/-- Explicit Hermitian `4 × 4` image `J(I)` from Appendix B (Eq. (42)). -/
noncomputable def J_shadow_I (p r : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let a := depolA p
  let b := depolB p
  Matrix.diagonal fun e : Fin 4 =>
    if e = 0 then ((1 - r * Real.sqrt (3 * b / a) : ℝ) : ℂ)
    else ((1 + r * Real.sqrt (a / (3 * b)) : ℝ) : ℂ)

/-- Explicit Hermitian `4 × 4` image `J(σ_i)` (`i : Fin 3`) from Appendix B (Eq. (42)). -/
noncomputable def J_shadow_pauli (p r t s : ℝ) (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  let a := depolA p
  let b := depolB p
  let η := depolEta p
  let h := r * η - 4 * Real.sqrt (a * b / 3) * t
  let c0 : ℂ := ((Real.sqrt (a / b) * η - Real.sqrt 3 * h : ℝ) : ℂ)
  let c1 : ℂ := ((η - 2 / 3 * s + h * Real.sqrt (a / (3 * b)) : ℝ) : ℂ)
  match i with
  | 0 => !![0, c0, 0, 0;
            c0, 0, 0, 0;
            0, 0, 0, -Complex.I * c1;
            0, 0, Complex.I * c1, 0]
  | 1 => !![0, 0, c0, 0;
            0, 0, 0, Complex.I * c1;
            c0, 0, 0, 0;
            0, -Complex.I * c1, 0, 0]
  | 2 => !![0, 0, 0, c0;
            0, 0, -Complex.I * c1, 0;
            0, Complex.I * c1, 0, 0;
            c0, 0, 0, 0]

/-- `J_shadow_I p r` is Hermitian. -/
lemma J_shadow_I_isHermitian (p r : ℝ) : (J_shadow_I p r).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J_shadow_I, Matrix.conjTranspose_apply]

/-- `J_shadow_pauli p r t s i` is Hermitian for every `i : Fin 3`. -/
lemma J_shadow_pauli_isHermitian (p r t s : ℝ) (i : Fin 3) :
    (J_shadow_pauli p r t s i).IsHermitian := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [J_shadow_pauli, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I]

/-- Explicit `ℂ`-linear map `J_shadow p r t s : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ`
defined on the Pauli basis `{I, X, Y, Z}` via `Y = (1/2) (Tr(Y) I + Tr(XY) X + Tr(YY) Y + Tr(ZY) Z)`. -/
noncomputable def J_shadow (p r t s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun Y :=
    (((1 / 2 : ℝ) : ℂ) * (Y 0 0 + Y 1 1)) • J_shadow_I p r +
    (((1 / 2 : ℝ) : ℂ) * (Y 0 1 + Y 1 0)) • J_shadow_pauli p r t s 0 +
    (((1 / 2 : ℝ) : ℂ) * (Complex.I * (Y 0 1 - Y 1 0))) • J_shadow_pauli p r t s 1 +
    (((1 / 2 : ℝ) : ℂ) * (Y 0 0 - Y 1 1)) • J_shadow_pauli p r t s 2
  map_add' Y1 Y2 := by
    ext e1 e2; simp [Matrix.add_apply, Matrix.smul_apply]; ring
  map_smul' c Y := by
    ext e1 e2; simp [Matrix.smul_apply, smul_eq_mul]; ring

/-- `J_shadow p r t s` is Hermiticity-preserving: `J(Y†) = J(Y)†`. -/
theorem J_shadow_hermiticity_preserving (p r t s : ℝ) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    J_shadow p r t s Yᴴ = (J_shadow p r t s Y)ᴴ := by
  have hI := (J_shadow_I_isHermitian p r).eq
  have h0 := (J_shadow_pauli_isHermitian p r t s 0).eq
  have h1 := (J_shadow_pauli_isHermitian p r t s 1).eq
  have h2 := (J_shadow_pauli_isHermitian p r t s 2).eq
  simp only [J_shadow, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, hI, h0, h1, h2]
  congr 1; congr 1; congr 1
  · congr 1; simp [Matrix.conjTranspose_apply, Complex.star_def]
  · congr 1; simp [Matrix.conjTranspose_apply, Complex.star_def]; ring
  · congr 1; simp [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_I]; ring
  · congr 1; simp [Matrix.conjTranspose_apply, Complex.star_def]

/-- Operator-norm characterization of `T_shadow p r t s` (Theorem 4):
Since `V` and `U_1` are orthonormal isometries orthogonal to `P_{3/2}`, `OpNormLe (T_shadow p r t s) u`
holds whenever `|s| ≤ u` and the `2 × 2` multiplicity matrix `M = [[1, 0], [r, t]]` satisfies
`u^2 I_2 - Mᵀ M ⪰ 0`, i.e., `u > 1` and `r^2 / (u^2 - 1) + t^2 / u^2 ≤ 1` (or `u = 1`, `r = 0`, `|t| ≤ 1`). -/
theorem opNormLe_T_shadow {p r t s u : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hu0 : 0 ≤ u)
    (hs : |s| ≤ u)
    (hM : ∀ x y : ℝ, (x ^ 2 + (r * x + t * y) ^ 2) ≤ u ^ 2 * (x ^ 2 + y ^ 2)) :
    OpNormLe (T_shadow p r t s) u := by
  intro v
  set V := V_depol p
  set U1 := U1_depol p
  set P32 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ := 1 - V * Vᴴ - U1 * U1ᴴ
  have hVV : Vᴴ * V = 1 := V_depol_isometry hp0 hp1
  have hUU : U1ᴴ * U1 = 1 := U1_depol_isometry hp0 hp1
  have hUV : U1ᴴ * V = 0 := U1_depol_orth_V hp0 hp1
  have hVU : Vᴴ * U1 = 0 := by
    have := congrArg Matrix.conjTranspose hUV
    simpa [Matrix.conjTranspose_mul] using this
  -- Decompose `v = V α + U1 β + w` with `α = V† v`, `β = U1† v`, `w = P32 v` mutually orthogonal:
  set α : Fin 2 → ℂ := Vᴴ.mulVec v
  set βv : Fin 2 → ℂ := U1ᴴ.mulVec v
  set w : Fin 2 × Fin 4 → ℂ := P32.mulVec v
  have hP32_H : P32.IsHermitian := by
    rw [Matrix.IsHermitian]; simp [P32, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  have hP32_V : P32 * V = 0 := by
    simp [P32, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hVV, hUV]
  have hP32_U : P32 * U1 = 0 := by
    simp [P32, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hVU, hUU]
  have hP32_sq : P32 * P32 = P32 := by
    have hV_P : Vᴴ * P32 = 0 := by
      have := congrArg Matrix.conjTranspose hP32_V
      simpa [Matrix.conjTranspose_mul, hP32_H.eq] using this
    have hU_P : U1ᴴ * P32 = 0 := by
      have := congrArg Matrix.conjTranspose hP32_U
      simpa [Matrix.conjTranspose_mul, hP32_H.eq] using this
    simp [P32, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hV_P, hU_P]
  have hnorm_v : vecNormSq v = vecNormSq α + vecNormSq βv + vecNormSq w := by
    have hC : ((vecNormSq v : ℝ) : ℂ) = ((vecNormSq α + vecNormSq βv + vecNormSq w : ℝ) : ℂ) := by
      push_cast
      rw [vecNormSq_eq_dot, vecNormSq_eq_dot, vecNormSq_eq_dot, vecNormSq_eq_dot]
      have hα : star α ⬝ᵥ α = star v ⬝ᵥ (V * Vᴴ).mulVec v := by
        unfold α; rw [star_mulVec_dotProduct, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec]
      have hβ : star βv ⬝ᵥ βv = star v ⬝ᵥ (U1 * U1ᴴ).mulVec v := by
        unfold βv; rw [star_mulVec_dotProduct, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec]
      have hw : star w ⬝ᵥ w = star v ⬝ᵥ P32.mulVec v := by
        unfold w; rw [star_mulVec_dotProduct, hP32_H.eq, Matrix.mulVec_mulVec, hP32_sq]
      rw [hα, hβ, hw, ← dotProduct_add, ← dotProduct_add, ← Matrix.add_mulVec, ← Matrix.add_mulVec]
      have hsum1 : V * Vᴴ + U1 * U1ᴴ + P32 = 1 := by simp [P32]
      rw [hsum1, Matrix.one_mulVec]
    exact Complex.ofReal_injective hC
  -- Compute `T_shadow * v = V α + U1 (r α + t βv) + s w`:
  have hTv_eq : (T_shadow p r t s).mulVec v =
      V.mulVec α + U1.mulVec ((r : ℂ) • α + (t : ℂ) • βv) + (s : ℂ) • w := by
    unfold T_shadow α βv w
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul]
    abel
  have hnorm_Tv : vecNormSq ((T_shadow p r t s).mulVec v) =
      vecNormSq α + vecNormSq ((r : ℂ) • α + (t : ℂ) • βv) + s ^ 2 * vecNormSq w := by
    have hC : ((vecNormSq ((T_shadow p r t s).mulVec v) : ℝ) : ℂ) =
        ((vecNormSq α + vecNormSq ((r : ℂ) • α + (t : ℂ) • βv) + s ^ 2 * vecNormSq w : ℝ) : ℂ) := by
      push_cast
      rw [vecNormSq_eq_dot, vecNormSq_eq_dot, vecNormSq_eq_dot, vecNormSq_eq_dot, hTv_eq]
      set γ : Fin 2 → ℂ := (r : ℂ) • α + (t : ℂ) • βv
      have h1 : star (V.mulVec α) ⬝ᵥ V.mulVec α = star α ⬝ᵥ α := by
        rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec, hVV, Matrix.one_mulVec]
      have h2 : star (U1.mulVec γ) ⬝ᵥ U1.mulVec γ = star γ ⬝ᵥ γ := by
        rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
      have h3 : star ((s : ℂ) • w) ⬝ᵥ ((s : ℂ) • w) = (s : ℂ) ^ 2 * (star w ⬝ᵥ w) := by
        simp [star_smul, smul_dotProduct, dotProduct_smul, Complex.star_def, Complex.conj_ofReal]; ring
      have hVU0 : star (V.mulVec α) ⬝ᵥ U1.mulVec γ = 0 := by
        rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec, hVU, Matrix.zero_mulVec, dotProduct_zero]
      have hUV0 : star (U1.mulVec γ) ⬝ᵥ V.mulVec α = 0 := by
        rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec, hUV, Matrix.zero_mulVec, dotProduct_zero]
      have hVw0 : star (V.mulVec α) ⬝ᵥ ((s : ℂ) • w) = 0 := by
        unfold w
        have hVP : Vᴴ * P32 = 0 := by
          have := congrArg Matrix.conjTranspose hP32_V
          simpa [Matrix.conjTranspose_mul, hP32_H.eq] using this
        rw [dotProduct_smul, star_mulVec_dotProduct, Matrix.mulVec_mulVec, hVP, Matrix.zero_mulVec, dotProduct_zero, smul_zero]
      have hwV0 : star ((s : ℂ) • w) ⬝ᵥ V.mulVec α = 0 := by
        unfold w
        rw [star_smul, smul_dotProduct, star_mulVec_dotProduct, hP32_H.eq, Matrix.mulVec_mulVec, hP32_V, Matrix.zero_mulVec, dotProduct_zero, smul_zero]
      have hUw0 : star (U1.mulVec γ) ⬝ᵥ ((s : ℂ) • w) = 0 := by
        unfold w
        have hUP : U1ᴴ * P32 = 0 := by
          have := congrArg Matrix.conjTranspose hP32_U
          simpa [Matrix.conjTranspose_mul, hP32_H.eq] using this
        rw [dotProduct_smul, star_mulVec_dotProduct, Matrix.mulVec_mulVec, hUP, Matrix.zero_mulVec, dotProduct_zero, smul_zero]
      have hwU0 : star ((s : ℂ) • w) ⬝ᵥ U1.mulVec γ = 0 := by
        unfold w
        rw [star_smul, smul_dotProduct, star_mulVec_dotProduct, hP32_H.eq, Matrix.mulVec_mulVec, hP32_U, Matrix.zero_mulVec, dotProduct_zero, smul_zero]
      simp only [star_add, add_dotProduct, dotProduct_add, h1, h2, h3,
        hVU0, hUV0, hVw0, hwV0, hUw0, hwU0, add_zero, zero_add]
    exact Complex.ofReal_injective hC
  rw [hnorm_Tv, hnorm_v]
  have hs2 : s ^ 2 * vecNormSq w ≤ u ^ 2 * vecNormSq w := by
    have hsu : s ^ 2 ≤ u ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
    exact mul_le_mul_of_nonneg_right hsu (vecNormSq_nonneg w)
  have h2x2 : vecNormSq α + vecNormSq ((r : ℂ) • α + (t : ℂ) • βv) ≤
      u ^ 2 * (vecNormSq α + vecNormSq βv) := by
    unfold vecNormSq
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hre := hM (α i).re (βv i).re
    have him := hM (α i).im (βv i).im
    have hn1 : ‖α i‖ ^ 2 = (α i).re ^ 2 + (α i).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hn2 : ‖βv i‖ ^ 2 = (βv i).re ^ 2 + (βv i).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hn3 : ‖((r : ℂ) • α + (t : ℂ) • βv) i‖ ^ 2 =
        (r * (α i).re + t * (βv i).re) ^ 2 + (r * (α i).im + t * (βv i).im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsum : (α i).re ^ 2 + (α i).im ^ 2 +
        ((r * (α i).re + t * (βv i).re) ^ 2 + (r * (α i).im + t * (βv i).im) ^ 2) ≤
        u ^ 2 * ((α i).re ^ 2 + (α i).im ^ 2 + ((βv i).re ^ 2 + (βv i).im ^ 2)) := by
      have hre' : (α i).re ^ 2 + (r * (α i).re + t * (βv i).re) ^ 2 ≤
          u ^ 2 * ((α i).re ^ 2 + (βv i).re ^ 2) := hre
      have him' : (α i).im ^ 2 + (r * (α i).im + t * (βv i).im) ^ 2 ≤
          u ^ 2 * ((α i).im ^ 2 + (βv i).im ^ 2) := him
      linarith [add_le_add hre' him',
        show u ^ 2 * ((α i).re ^ 2 + (βv i).re ^ 2) + u ^ 2 * ((α i).im ^ 2 + (βv i).im ^ 2) =
          u ^ 2 * ((α i).re ^ 2 + (α i).im ^ 2 + ((βv i).re ^ 2 + (βv i).im ^ 2)) by ring]
    rw [hn1, hn2, hn3]; exact hsum
  have hdist : u ^ 2 * (vecNormSq α + vecNormSq βv + vecNormSq w) =
      u ^ 2 * (vecNormSq α + vecNormSq βv) + u ^ 2 * vecNormSq w := by ring
  linarith

/-! ### Section 3: Theorem 4 — Closed Radical Formula `t_*(p)`, Boundary Slope `7/2`, and Contrast -/

/-- Support function `Φ(u, p) = u + √((16 a^2 + 4 a d) u^2 - 4 a d)` (Eq. (35)). -/
noncomputable def shadowPhi (u p : ℝ) : ℝ :=
  let a := depolA p
  let d := shadowD p
  u + Real.sqrt ((16 * a ^ 2 + 4 * a * d) * u ^ 2 - 4 * a * d)

/-- Closed radical formula for `t_*(p)` on `p ∈ (0, 1/4)` (Eq. (32)). -/
noncomputable def tStarClosed (p : ℝ) : ℝ :=
  let a := depolA p
  let d := shadowD p
  (-d + 2 * Real.sqrt (a * d * ((d + 4 * a) ^ 2 - 1))) / (16 * a ^ 2 + 4 * a * d - 1)

/-- Exact sign identity for `d - (1 + 4a)` (Theorem 4):
`d - (1 + 4a) = (1 - 12b)(3 - 8b) / (4b)`. -/
theorem shadowD_sub_one_add_fourA {p : ℝ} (hp0 : 0 < p) :
    shadowD p - (1 + 4 * depolA p) =
      (1 - 12 * depolB p) * (3 - 8 * depolB p) / (4 * depolB p) := by
  have hb : depolB p ≠ 0 := by unfold depolB; linarith
  unfold shadowD depolA depolB depolEta
  field_simp [hb]
  ring

/-- On `[1/4, 1)`, `0 ≤ d ≤ 1 + 4a`, so `r = 0`, `s = min 1 d ∈ [0, 1]`, and
`t = (s - d) / (4a) ∈ [-1, 0]` solve the affine constraint with `u = 1` (Theorem 4, Part 1). -/
theorem thm_shadowing_part1_feasible {p : ℝ} (hp1 : 1 / 4 ≤ p) (hp2 : p < 1) :
    let s := min 1 (shadowD p)
    let t := (s - shadowD p) / (4 * depolA p)
    |s| ≤ 1 ∧ |t| ≤ 1 ∧
      s - 4 * depolA p * t + Real.sqrt (3 * depolA p / depolB p) * depolEta p * 0 = shadowD p := by
  have hp0 : 0 < p := by linarith
  have ha_pos : 0 < depolA p := by unfold depolA; linarith
  have hb_pos : 0 < depolB p := by unfold depolB; linarith
  have hd_nonneg : 0 ≤ shadowD p := by unfold shadowD; positivity
  have hd_le : shadowD p ≤ 1 + 4 * depolA p := by
    have hdiff := shadowD_sub_one_add_fourA hp0
    have h1 : 1 - 12 * depolB p ≤ 0 := by unfold depolB; linarith
    have h2 : 0 ≤ 3 - 8 * depolB p := by unfold depolB; linarith
    have hnum : (1 - 12 * depolB p) * (3 - 8 * depolB p) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 h2
    have hdiv : (1 - 12 * depolB p) * (3 - 8 * depolB p) / (4 * depolB p) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
    linarith
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]
    exact ⟨le_trans (by norm_num) (le_min (by norm_num) hd_nonneg), min_le_left _ _⟩
  · rw [abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor
    · rcases le_total 1 (shadowD p) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    · linarith [min_le_right 1 (shadowD p)]
  · have ha_ne : depolA p ≠ 0 := ha_pos.ne'
    field_simp [ha_ne]; ring

/-- **Theorem 4, Part 2a (Cauchy–Schwarz ellipse support function, Eq. (35))**:
For `p ∈ (0, 1/4)`, `u > 1`, `|s| ≤ u`, and `r^2 / (u^2 - 1) + t^2 / u^2 ≤ 1`,
`s - 4 a t + √(3a/b) η r ≤ Φ(u, p)`. -/
theorem shadow_ellipse_le_phi {p u r t s : ℝ} (hp0 : 0 < p) (hp14 : p < 1 / 4) (hu : 1 < u)
    (hs : |s| ≤ u) (hell : r ^ 2 / (u ^ 2 - 1) + t ^ 2 / u ^ 2 ≤ 1) :
    s - 4 * depolA p * t + Real.sqrt (3 * depolA p / depolB p) * depolEta p * r ≤ shadowPhi u p := by
  have ha_pos : 0 < depolA p := by unfold depolA; linarith
  have hb_pos : 0 < depolB p := by unfold depolB; linarith
  have hη_pos : 0 < depolEta p := by unfold depolEta; linarith
  have hu2_1 : 0 < u ^ 2 - 1 := by nlinarith
  have hu2 : 0 < u ^ 2 := by positivity
  have hs_le : s ≤ u := (abs_le.mp hs).2
  have hcs : (-4 * depolA p * t + Real.sqrt (3 * depolA p / depolB p) * depolEta p * r) ^ 2 ≤
      (16 * depolA p ^ 2 * u ^ 2 + (3 * depolA p / depolB p) * depolEta p ^ 2 * (u ^ 2 - 1)) *
        (t ^ 2 / u ^ 2 + r ^ 2 / (u ^ 2 - 1)) := by
    -- `(A t + B r)^2 = ((A u)(t/u) + (B √(u^2-1))(r/√(u^2-1)))^2 ≤ (A^2 u^2 + B^2 (u^2-1))(t^2/u^2 + r^2/(u^2-1))`:
    set s1 : ℝ := Real.sqrt (3 * depolA p / depolB p)
    set s2 : ℝ := Real.sqrt (u ^ 2 - 1)
    have hsq : s1 ^ 2 = 3 * depolA p / depolB p := Real.sq_sqrt (by positivity)
    have hsq2 : s2 ^ 2 = u ^ 2 - 1 := Real.sq_sqrt hu2_1.le
    have hsq2_ne : s2 ≠ 0 := (Real.sqrt_pos.mpr hu2_1).ne'
    have hdiff : (16 * depolA p ^ 2 * u ^ 2 + (3 * depolA p / depolB p) * depolEta p ^ 2 * (u ^ 2 - 1)) *
        (t ^ 2 / u ^ 2 + r ^ 2 / (u ^ 2 - 1)) -
        (-4 * depolA p * t + s1 * depolEta p * r) ^ 2 =
        (-4 * depolA p * u * (r / s2) - s1 * depolEta p * s2 * (t / u)) ^ 2 := by
      rw [← hsq, ← hsq2]
      field_simp [hu2.ne', hu2_1.ne', hsq2_ne]
      ring
    linarith [sq_nonneg (-4 * depolA p * u * (r / s2) - s1 * depolEta p * s2 * (t / u))]
  have hcoef_eq : 16 * depolA p ^ 2 * u ^ 2 + (3 * depolA p / depolB p) * depolEta p ^ 2 * (u ^ 2 - 1) =
      (16 * depolA p ^ 2 + 4 * depolA p * shadowD p) * u ^ 2 - 4 * depolA p * shadowD p := by
    unfold shadowD; field_simp [hb_pos.ne']; ring
  have hnonneg : 0 ≤ (16 * depolA p ^ 2 + 4 * depolA p * shadowD p) * u ^ 2 - 4 * depolA p * shadowD p := by
    rw [← hcoef_eq]; positivity
  have hlin_le : -4 * depolA p * t + Real.sqrt (3 * depolA p / depolB p) * depolEta p * r ≤
      Real.sqrt ((16 * depolA p ^ 2 + 4 * depolA p * shadowD p) * u ^ 2 - 4 * depolA p * shadowD p) := by
    have h1 : (-4 * depolA p * t + Real.sqrt (3 * depolA p / depolB p) * depolEta p * r) ^ 2 ≤
        (16 * depolA p ^ 2 + 4 * depolA p * shadowD p) * u ^ 2 - 4 * depolA p * shadowD p := by
      rw [← hcoef_eq]
      calc _ ≤ (16 * depolA p ^ 2 * u ^ 2 + (3 * depolA p / depolB p) * depolEta p ^ 2 * (u ^ 2 - 1)) *
                (t ^ 2 / u ^ 2 + r ^ 2 / (u ^ 2 - 1)) := hcs
        _ ≤ (16 * depolA p ^ 2 * u ^ 2 + (3 * depolA p / depolB p) * depolEta p ^ 2 * (u ^ 2 - 1)) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := mul_one _
    exact le_of_sq_le_sq (by rw [Real.sq_sqrt hnonneg]; exact h1) (Real.sqrt_nonneg _)
  unfold shadowPhi; dsimp only; linarith

/-- **Theorem 4, Part 2b (Closed radical formula & uniqueness, Eq. (32))**:
For `p ∈ (0, 1/4)`, `tStarClosed p > 1` is the UNIQUE `u > 1` solving `shadowPhi u p = shadowD p`. -/
theorem thm_shadowing_tStar_unique {p : ℝ} (hp0 : 0 < p) (hp14 : p < 1 / 4) :
    1 < tStarClosed p ∧ shadowPhi (tStarClosed p) p = shadowD p ∧
      ∀ u : ℝ, 1 < u → shadowPhi u p = shadowD p → u = tStarClosed p := by
  set a := depolA p
  set b := depolB p
  set d := shadowD p
  have ha_pos : 0 < a := by unfold a depolA; linarith
  have hb_pos : 0 < b := by unfold b depolB; linarith
  have ha_gt : 3 / 4 < a := by unfold a depolA; linarith
  have hd_gt : 1 + 4 * a < d := by
    have hdiff := shadowD_sub_one_add_fourA hp0
    have h1 : 0 < 1 - 12 * b := by unfold b depolB; linarith
    have h2 : 0 < 3 - 8 * b := by unfold b depolB; linarith
    have hpos : 0 < (1 - 12 * b) * (3 - 8 * b) / (4 * b) := by positivity
    linarith
  have hd_pos : 0 < d := by linarith
  have hden_pos : 0 < 16 * a ^ 2 + 4 * a * d - 1 := by
    have h1 : 9 < 16 * a ^ 2 := by nlinarith
    have h2 : 0 < 4 * a * d := by positivity
    linarith
  have hrad_pos : 0 < a * d * ((d + 4 * a) ^ 2 - 1) := by
    have h1 : 1 < (d + 4 * a) ^ 2 := by nlinarith
    exact mul_pos (mul_pos ha_pos hd_pos) (by linarith)
  set u0 : ℝ := tStarClosed p
  have hu0_def : u0 = (-d + 2 * Real.sqrt (a * d * ((d + 4 * a) ^ 2 - 1))) / (16 * a ^ 2 + 4 * a * d - 1) := rfl
  -- Step 1: `1 < u0` and `u0 < d`:
  have h1_lt_u0 : 1 < u0 := by
    rw [hu0_def, lt_div_iff₀ hden_pos, one_mul]
    have hsq : (16 * a ^ 2 + 4 * a * d + d - 1) ^ 2 < 4 * (a * d * ((d + 4 * a) ^ 2 - 1)) := by
      have hfac : 4 * (a * d * ((d + 4 * a) ^ 2 - 1)) - (16 * a ^ 2 + 4 * a * d + d - 1) ^ 2 =
          (16 * a ^ 2 + 4 * a * d - 1) * (d - 1 - 4 * a) * (d - 1 + 4 * a) := by ring
      have hpos : 0 < (16 * a ^ 2 + 4 * a * d - 1) * (d - 1 - 4 * a) * (d - 1 + 4 * a) :=
        mul_pos (mul_pos hden_pos (by linarith)) (by linarith)
      linarith
    have hlt : 16 * a ^ 2 + 4 * a * d + d - 1 < 2 * Real.sqrt (a * d * ((d + 4 * a) ^ 2 - 1)) := by
      have h2 : (2 * Real.sqrt (a * d * ((d + 4 * a) ^ 2 - 1))) ^ 2 =
          4 * (a * d * ((d + 4 * a) ^ 2 - 1)) := by
        rw [mul_pow, Real.sq_sqrt hrad_pos.le]; norm_num
      nlinarith [Real.sqrt_nonneg (a * d * ((d + 4 * a) ^ 2 - 1))]
    linarith
  have hu0_lt_d : u0 < d := by
    rw [hu0_def, div_lt_iff₀ hden_pos]
    have hsq : 4 * (a * d * ((d + 4 * a) ^ 2 - 1)) < (d * (16 * a ^ 2 + 4 * a * d)) ^ 2 := by
      have hsimple : (d * (16 * a ^ 2 + 4 * a * d)) ^ 2 - 4 * (a * d * ((d + 4 * a) ^ 2 - 1)) =
          4 * a * d * (d ^ 3 * (4 * a) + d ^ 2 * (32 * a ^ 2 - 1) + d * (64 * a ^ 3 - 8 * a) +
            (1 - 16 * a ^ 2)) := by ring
      have ha_le1 : a < 1 := by unfold a depolA; linarith
      have hd_gt4 : 4 < d := by linarith
      have ht1 : 0 < d ^ 3 * (4 * a) := by positivity
      have ht2 : 0 < d ^ 2 * (32 * a ^ 2 - 1) := mul_pos (sq_pos_of_pos hd_pos) (by nlinarith)
      have ht3 : 0 < d * (64 * a ^ 3 - 8 * a) + (1 - 16 * a ^ 2) := by
        have h64 : 19 < 64 * a ^ 3 - 8 * a := by
          have ha2 : 9 / 16 < a ^ 2 := by nlinarith
          have ha3 : 27 / 64 < a ^ 3 := by
            have h1 := mul_lt_mul_of_pos_right ha2 ha_pos
            have h2 : (27 / 64 : ℝ) < (9 / 16 : ℝ) * a := by linarith
            linarith [show a ^ 2 * a = a ^ 3 by ring]
          linarith
        have h16 : 16 * a ^ 2 < 16 := by nlinarith
        have hd64 : 76 < d * (64 * a ^ 3 - 8 * a) := by
          have := mul_lt_mul_of_pos_left h64 hd_pos
          linarith
        linarith
      have hpos_diff : 0 < 4 * a * d * (d ^ 3 * (4 * a) + d ^ 2 * (32 * a ^ 2 - 1) +
          d * (64 * a ^ 3 - 8 * a) + (1 - 16 * a ^ 2)) := mul_pos (by positivity) (by linarith)
      linarith
    have hlt : 2 * Real.sqrt (a * d * ((d + 4 * a) ^ 2 - 1)) < d * (16 * a ^ 2 + 4 * a * d) := by
      have h2 : (2 * Real.sqrt (a * d * ((d + 4 * a) ^ 2 - 1))) ^ 2 =
          4 * (a * d * ((d + 4 * a) ^ 2 - 1)) := by
        rw [mul_pow, Real.sq_sqrt hrad_pos.le]; norm_num
      have hpos_rhs : 0 < d * (16 * a ^ 2 + 4 * a * d) := by positivity
      nlinarith [Real.sqrt_nonneg (a * d * ((d + 4 * a) ^ 2 - 1)), hpos_rhs]
    linarith
  -- Step 2: `u0` satisfies the quadratic `(16 a^2 + 4 a d - 1) u^2 + 2 d u - (d^2 + 4 a d) = 0`:
  have hquad_u0 : (16 * a ^ 2 + 4 * a * d - 1) * u0 ^ 2 + 2 * d * u0 - (d ^ 2 + 4 * a * d) = 0 := by
    rw [hu0_def]
    set D := 16 * a ^ 2 + 4 * a * d - 1
    set sq := Real.sqrt (a * d * ((d + 4 * a) ^ 2 - 1))
    have hD : D ≠ 0 := hden_pos.ne'
    have hsq : sq ^ 2 = a * d * ((d + 4 * a) ^ 2 - 1) := Real.sq_sqrt hrad_pos.le
    apply mul_right_cancel₀ hD
    have h1 : (D * ((-d + 2 * sq) / D) ^ 2 + 2 * d * ((-d + 2 * sq) / D) - (d ^ 2 + 4 * a * d)) * D =
        (-d + 2 * sq) ^ 2 + 2 * d * (-d + 2 * sq) - (d ^ 2 + 4 * a * d) * D := by
      field_simp [hD]
    rw [h1, zero_mul]
    dsimp only [D]
    linear_combination 4 * hsq
  -- Step 3: Hence `shadowPhi u0 p = d`:
  have hphi_u0 : shadowPhi u0 p = d := by
    unfold shadowPhi; dsimp only
    have hsq_eq : (16 * a ^ 2 + 4 * a * d) * u0 ^ 2 - 4 * a * d = (d - u0) ^ 2 := by
      linear_combination hquad_u0
    rw [hsq_eq, Real.sqrt_sq (by linarith)]
    ring
  -- Step 4: Uniqueness via strict monotonicity of `shadowPhi · p` on `(1, ∞)`:
  refine ⟨h1_lt_u0, hphi_u0, fun u hu hphi => ?_⟩
  have hmono : ∀ x y : ℝ, 1 < x → x < y → shadowPhi x p < shadowPhi y p := fun x y hx hxy => by
    unfold shadowPhi; dsimp only
    have hcoef_pos : 0 < 16 * a ^ 2 + 4 * a * d := by positivity
    have hx2_lt : x ^ 2 < y ^ 2 := by nlinarith
    have h1 : (16 * a ^ 2 + 4 * a * d) * x ^ 2 - 4 * a * d <
        (16 * a ^ 2 + 4 * a * d) * y ^ 2 - 4 * a * d := by nlinarith
    have hnn : 0 ≤ (16 * a ^ 2 + 4 * a * d) * x ^ 2 - 4 * a * d := by
      have : 1 ≤ x ^ 2 := by nlinarith
      have : 4 * a * d ≤ (16 * a ^ 2 + 4 * a * d) * x ^ 2 := by nlinarith
      linarith
    have h2 : Real.sqrt ((16 * a ^ 2 + 4 * a * d) * x ^ 2 - 4 * a * d) <
        Real.sqrt ((16 * a ^ 2 + 4 * a * d) * y ^ 2 - 4 * a * d) :=
      Real.sqrt_lt_sqrt hnn h1
    linarith
  rcases lt_trichotomy u u0 with hlt | heq | hgt
  · linarith [hmono u u0 hu hlt]
  · exact heq
  · linarith [hmono u0 u h1_lt_u0 hgt]

/-- **Theorem 4, Part 2c (Near-boundary slope `7 / 2`, Eq. (33))**:
`lim_{δ → 0⁺} (tStarClosed (1/4 - δ) - 1) / δ = 7 / 2`. -/
theorem thm_shadowing_slope :
    Tendsto (fun δ : ℝ => (tStarClosed (1 / 4 - δ) - 1) / δ) (𝓝[>] 0) (𝓝 (7 / 2)) := by
  have hA : Continuous depolA := continuous_const.sub continuous_id
  have hB : Continuous depolB := continuous_id.div_const 3
  have hEta : Continuous depolEta := continuous_const.sub ((continuous_const.mul continuous_id).div_const 3)
  have hD : ContinuousAt shadowD (1 / 4) :=
    (continuous_const.mul (hEta.pow 2)).continuousAt.div
      (continuous_const.mul hB).continuousAt (by unfold depolB; norm_num)
  have hden_q_ne : (16 * depolA (1 / 4) ^ 2 + 4 * depolA (1 / 4) * shadowD (1 / 4) - 1 : ℝ) ≠ 0 := by
    unfold depolA shadowD depolEta depolB; norm_num
  have hcont_t : ContinuousAt tStarClosed (1 / 4) := by
    change ContinuousAt (fun p => (-shadowD p + 2 * Real.sqrt (depolA p * shadowD p * ((shadowD p + 4 * depolA p) ^ 2 - 1))) /
      (16 * depolA p ^ 2 + 4 * depolA p * shadowD p - 1)) (1 / 4)
    refine ContinuousAt.div ?_ ?_ hden_q_ne
    · refine hD.neg.add (continuousAt_const.mul ?_)
      exact ContinuousAt.sqrt (((hA.continuousAt.mul hD).mul
        (((hD.add (continuousAt_const.mul hA.continuousAt)).pow 2).sub continuousAt_const)))
    · exact (((continuousAt_const.mul (hA.continuousAt.pow 2)).add
        ((continuousAt_const.mul hA.continuousAt).mul hD)).sub continuousAt_const)
  have ht_quarter : tStarClosed (1 / 4) = 1 := by
    unfold tStarClosed; dsimp only
    have haq : depolA (1 / 4) = 3 / 4 := by unfold depolA; norm_num
    have hdq : shadowD (1 / 4) = 4 := by unfold shadowD depolEta depolB; norm_num
    rw [haq, hdq]
    have hsq : Real.sqrt ((3 / 4 : ℝ) * 4 * ((4 + 4 * (3 / 4 : ℝ)) ^ 2 - 1)) = 12 := by
      rw [show (3 / 4 : ℝ) * 4 * ((4 + 4 * (3 / 4 : ℝ)) ^ 2 - 1) = (12 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hsq]; norm_num
  have hsub : Tendsto (fun δ : ℝ => (1 / 4 : ℝ) - δ) (𝓝[>] 0) (𝓝 (1 / 4)) := by
    have h1 : Tendsto (fun δ : ℝ => (1 / 4 : ℝ) - δ) (𝓝 0) (𝓝 ((1 / 4 : ℝ) - 0)) :=
      tendsto_const_nhds.sub tendsto_id
    simpa using h1.mono_left nhdsWithin_le_nhds
  have ht_lim : Tendsto (fun δ : ℝ => tStarClosed (1 / 4 - δ)) (𝓝[>] 0) (𝓝 1) := by
    have h := hcont_t.tendsto.comp hsub
    rw [ht_quarter] at h; exact h
  have hA_lim : Tendsto (fun δ : ℝ => depolA (1 / 4 - δ)) (𝓝[>] 0) (𝓝 (3 / 4)) := by
    have h0 : depolA (1 / 4) = 3 / 4 := by unfold depolA; norm_num
    have h := hA.continuousAt.tendsto.comp hsub
    rw [h0] at h; exact h
  have hB_lim : Tendsto (fun δ : ℝ => depolB (1 / 4 - δ)) (𝓝[>] 0) (𝓝 (1 / 12)) := by
    have h0 : depolB (1 / 4) = 1 / 12 := by unfold depolB; norm_num
    have h := hB.continuousAt.tendsto.comp hsub
    rw [h0] at h; exact h
  have hD_lim : Tendsto (fun δ : ℝ => shadowD (1 / 4 - δ)) (𝓝[>] 0) (𝓝 4) := by
    have h0 : shadowD (1 / 4) = 4 := by unfold shadowD depolEta depolB; norm_num
    have h := hD.tendsto.comp hsub
    rw [h0] at h; exact h
  let num : ℝ → ℝ := fun δ =>
    let p := 1 / 4 - δ
    (4 * (3 - 8 * depolB p) / (4 * depolB p)) * (shadowD p - 1 + 4 * depolA p)
  let den : ℝ → ℝ := fun δ =>
    let p := 1 / 4 - δ
    (16 * depolA p ^ 2 + 4 * depolA p * shadowD p - 1) * (tStarClosed p + 1) + 2 * shadowD p
  have hnum_lim : Tendsto num (𝓝[>] 0) (𝓝 (28 * 6)) := by
    have h1 : Tendsto (fun δ : ℝ => 4 * (3 - 8 * depolB (1 / 4 - δ)) / (4 * depolB (1 / 4 - δ))) (𝓝[>] 0) (𝓝 28) := by
      have h := (((tendsto_const_nhds (x := (3 : ℝ))).sub (hB_lim.const_mul 8)).const_mul 4).div
        (hB_lim.const_mul 4) (by norm_num)
      rw [show (4 * (3 - 8 * (1 / 12 : ℝ))) / (4 * (1 / 12 : ℝ)) = 28 by norm_num] at h
      exact h
    have h2 : Tendsto (fun δ : ℝ => shadowD (1 / 4 - δ) - 1 + 4 * depolA (1 / 4 - δ)) (𝓝[>] 0) (𝓝 6) := by
      have h := (hD_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).add (hA_lim.const_mul 4)
      rw [show (4 - 1 + 4 * (3 / 4 : ℝ) : ℝ) = 6 by norm_num] at h
      exact h
    exact h1.mul h2
  have hden_lim : Tendsto den (𝓝[>] 0) (𝓝 (20 * 2 + 8)) := by
    have h1 : Tendsto (fun δ : ℝ => 16 * depolA (1 / 4 - δ) ^ 2 + 4 * depolA (1 / 4 - δ) * shadowD (1 / 4 - δ) - 1)
        (𝓝[>] 0) (𝓝 20) := by
      have h := (((hA_lim.pow 2).const_mul 16).add ((hA_lim.const_mul 4).mul hD_lim)).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
      rw [show (16 * (3 / 4 : ℝ) ^ 2 + 4 * (3 / 4 : ℝ) * 4 - 1 : ℝ) = 20 by norm_num] at h
      exact h
    have h2 : Tendsto (fun δ : ℝ => tStarClosed (1 / 4 - δ) + 1) (𝓝[>] 0) (𝓝 2) := by
      have h := ht_lim.add (tendsto_const_nhds (x := (1 : ℝ)))
      rw [show (1 + 1 : ℝ) = 2 by norm_num] at h; exact h
    have h3 : Tendsto (fun δ : ℝ => 2 * shadowD (1 / 4 - δ)) (𝓝[>] 0) (𝓝 8) := by
      have h := hD_lim.const_mul 2
      rw [show (2 * 4 : ℝ) = 8 by norm_num] at h; exact h
    exact (h1.mul h2).add h3
  have hdiv_lim : Tendsto (fun δ => num δ / den δ) (𝓝[>] 0) (𝓝 (7 / 2)) := by
    have hval : (28 * 6 : ℝ) / (20 * 2 + 8) = 7 / 2 := by norm_num
    rw [← hval]
    exact hnum_lim.div hden_lim (by norm_num)
  refine hdiv_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with δ hδ
  have hp0 : 0 < 1 / 4 - δ := by linarith [hδ.2]
  have hp14 : 1 / 4 - δ < 1 / 4 := by linarith [hδ.1]
  set p := 1 / 4 - δ
  set a := depolA p
  set b := depolB p
  set d := shadowD p
  set u := tStarClosed p
  have huniq := thm_shadowing_tStar_unique hp0 hp14
  have hphi : shadowPhi u p = d := huniq.2.1
  have hu_gt1 : 1 < u := huniq.1
  -- From `shadowPhi u p = d`, `u + √((16a^2+4ad)u^2 - 4ad) = d`, so `(d - u)^2 = (16a^2+4ad)u^2 - 4ad`:
  have hquad : (16 * a ^ 2 + 4 * a * d - 1) * u ^ 2 + 2 * d * u - (d ^ 2 + 4 * a * d) = 0 := by
    unfold shadowPhi at hphi; dsimp only at hphi
    have hnonneg : 0 ≤ (16 * a ^ 2 + 4 * a * d) * u ^ 2 - 4 * a * d := by
      have ha_pos : 0 < a := by unfold a depolA; linarith
      have hb_pos : 0 < b := by unfold b depolB; linarith
      have hd_pos : 0 < d := by
        unfold d shadowD depolEta
        have hη : 0 < 1 - 4 * p / 3 := by linarith
        exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos hη)) (by positivity)
      have hu2 : 1 ≤ u ^ 2 := by nlinarith
      have hle1 : 4 * a * d ≤ 16 * a ^ 2 + 4 * a * d := by nlinarith [sq_nonneg a]
      have hle2 : 16 * a ^ 2 + 4 * a * d ≤ (16 * a ^ 2 + 4 * a * d) * u ^ 2 :=
        le_mul_of_one_le_right (by positivity) hu2
      linarith
    have hsq : (d - u) ^ 2 = (16 * a ^ 2 + 4 * a * d) * u ^ 2 - 4 * a * d := by
      have : d - u = Real.sqrt ((16 * a ^ 2 + 4 * a * d) * u ^ 2 - 4 * a * d) := by linarith
      rw [this, Real.sq_sqrt hnonneg]
    linarith
  have hfac : (u - 1) * den δ = (d - 1 - 4 * a) * (d - 1 + 4 * a) := by
    unfold den; dsimp only; linear_combination hquad
  have h1_12b : 1 - 12 * b = 4 * δ := by unfold b depolB p; ring
  have hd_diff : d - 1 - 4 * a = δ * (4 * (3 - 8 * b) / (4 * b)) := by
    have h := shadowD_sub_one_add_fourA hp0
    change d - (1 + 4 * a) = (1 - 12 * b) * (3 - 8 * b) / (4 * b) at h
    rw [h1_12b] at h
    linarith [show 4 * δ * (3 - 8 * b) / (4 * b) = δ * (4 * (3 - 8 * b) / (4 * b)) by ring]
  have hden_pos : 0 < den δ := by
    unfold den; dsimp only
    have ha_gt : 3 / 4 < a := by unfold a depolA; linarith
    have hb_pos : 0 < b := by unfold b depolB; linarith
    have hd_pos : 0 < d := by
      unfold d shadowD depolEta
      have hη : 0 < 1 - 4 * p / 3 := by linarith
      exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos hη)) (by positivity)
    have h1 : 0 < 16 * a ^ 2 + 4 * a * d - 1 := by
      have : 9 < 16 * a ^ 2 := by nlinarith
      have : 0 < 4 * a * d := by positivity
      linarith
    have h2 : 0 < (16 * a ^ 2 + 4 * a * d - 1) * (u + 1) := mul_pos h1 (by linarith)
    linarith
  have hδ_ne : δ ≠ 0 := hδ.1.ne'
  rw [div_eq_div_iff hden_pos.ne' hδ_ne]
  have hnum_eq : num δ = (4 * (3 - 8 * b) / (4 * b)) * (d - 1 + 4 * a) := rfl
  rw [hnum_eq]
  linear_combination -hfac - (d - 1 + 4 * a) * hd_diff

/-- **Theorem 4, Part 3 (Single-observable contrast at `p = 1/4`)**:
At `p = 1/4`, the minimum single-observable ratio `η^2 / (4ab/(a+b) + 2b)` equals `20 / 21 < 1`. -/
theorem thm_shadowing_single_obs_quarter :
    let a := depolA (1 / 4)
    let b := depolB (1 / 4)
    let η := depolEta (1 / 4)
    η ^ 2 / (4 * a * b / (a + b) + 2 * b) = 20 / 21 ∧
      η ^ 2 / (4 * a * b / (a + b) + 2 * b) < 1 := by
  unfold depolA depolB depolEta
  constructor <;> norm_num

/-- **Theorem 4, Part 3 (Cauchy–Schwarz lower bound for any unbiased `J(Z)`)**:
For any `p ∈ (0, 1]` and Hermitian `JZ : Matrix (Fin 4) (Fin 4) ℂ` satisfying unbiasedness
`V† (I_2 ⊗ JZ) V = η Z`, the environment second moment at `σ = I/2` satisfies
`Re Tr(JZ^2 diag(a, b, b, b)) ≥ η^2 / (4ab/(a+b) + 2b)`. -/
theorem thm_shadowing_single_obs_lb_closed {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {JZ : Matrix (Fin 4) (Fin 4) ℂ} (hJZH : JZ.IsHermitian)
    (hunb : (V_depol p)ᴴ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ JZ) * V_depol p =
      (depolEta p : ℂ) • pauliZ) :
    depolEta p ^ 2 / (4 * depolA p * depolB p / (depolA p + depolB p) + 2 * depolB p) ≤
      (JZ * JZ * Matrix.diagonal (fun e : Fin 4 =>
        if e = 0 then (depolA p : ℂ) else (depolB p : ℂ))).trace.re := by
  set a := depolA p
  set b := depolB p
  set η := depolEta p
  have ha_nonneg : 0 ≤ a := by unfold a depolA; linarith
  have hb_pos : 0 < b := by unfold b depolB; linarith
  -- Extract the `(0, 0)` and `(1, 1)` entries of `hunb`:
  -- `(0, 0)` gives `a J_{00} + b (J_{11} + J_{22} + J_{33}) + 2 √(ab) Re J_{03} + 2 b Im J_{12} = η`
  -- `(1, 1)` gives `a J_{00} + b (J_{11} + J_{22} + J_{33}) - 2 √(ab) Re J_{03} - 2 b Im J_{12} = -η`
  -- Subtracting gives `2 √(ab) Re J_{03} + 2 b Im J_{12} = η`!
  have h00 := congrFun (congrFun hunb 0) 0
  have h11 := congrFun (congrFun hunb 1) 1
  have hsub := congrArg Complex.re (congrArg₂ (· - ·) h00 h11)
  have hJ30 : JZ 3 0 = star (JZ 0 3) := (congrFun (congrFun hJZH.eq 3) 0).symm
  have hJ21 : JZ 2 1 = star (JZ 1 2) := (congrFun (congrFun hJZH.eq 2) 1).symm
  have hconstraint : 2 * Real.sqrt (a * b) * (JZ 0 3).re - 2 * b * (JZ 1 2).im = η := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, V_depol,
      Matrix.of_apply, pauliI, pauliX, pauliY, pauliZ, Matrix.smul_apply, smul_eq_mul,
      Complex.sub_re, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.conj_ofReal, hJ30, hJ21, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero,
      zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, Complex.I_re, Complex.I_im] at hsub
    have hsqab : Real.sqrt (depolA p) * Real.sqrt (depolB p) = Real.sqrt (a * b) :=
      (Real.sqrt_mul ha_nonneg b).symm
    have hsqb : Real.sqrt (depolB p) * Real.sqrt (depolB p) = b := Real.mul_self_sqrt hb_pos.le
    linear_combination (1 / 2 : ℝ) * hsub - 2 * (JZ 0 3).re * hsqab + 2 * (JZ 1 2).im * hsqb
  have htr_ge : (a + b) * (JZ 0 3).re ^ 2 + 2 * b * (JZ 1 2).im ^ 2 ≤
      (JZ * JZ * Matrix.diagonal (fun e : Fin 4 =>
        if e = 0 then (a : ℂ) else (b : ℂ))).trace.re := by
    have htr_eq : (JZ * JZ * Matrix.diagonal (fun e : Fin 4 =>
        if e = 0 then (a : ℂ) else (b : ℂ))).trace.re =
        ∑ e : Fin 4, (if e = 0 then a else b) * ∑ f : Fin 4, ‖JZ e f‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Matrix.mul_apply]
      have hterm : ∀ f : Fin 4, JZ e f * JZ f e = ((‖JZ e f‖ ^ 2 : ℝ) : ℂ) := fun f => by
        have hs : JZ f e = star (JZ e f) := (congrFun (congrFun hJZH.eq f) e).symm
        rw [hs, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm, ← Complex.ofReal_sum]
      split_ifs <;> rw [← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
    rw [htr_eq]
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have hnorm30 : ‖JZ 3 0‖ ^ 2 = ‖JZ 0 3‖ ^ 2 := by rw [hJ30, Complex.star_def, Complex.norm_conj]
    have hnorm21 : ‖JZ 2 1‖ ^ 2 = ‖JZ 1 2‖ ^ 2 := by rw [hJ21, Complex.star_def, Complex.norm_conj]
    have hre03 : (JZ 0 3).re ^ 2 ≤ ‖JZ 0 3‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
    have him12 : (JZ 1 2).im ^ 2 ≤ ‖JZ 1 2‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
    rw [hnorm30, hnorm21]
    nlinarith [sq_nonneg ‖JZ 0 0‖, sq_nonneg ‖JZ 0 1‖, sq_nonneg ‖JZ 0 2‖,
      sq_nonneg ‖JZ 1 0‖, sq_nonneg ‖JZ 1 1‖, sq_nonneg ‖JZ 1 3‖,
      sq_nonneg ‖JZ 2 0‖, sq_nonneg ‖JZ 2 2‖, sq_nonneg ‖JZ 2 3‖,
      sq_nonneg ‖JZ 3 1‖, sq_nonneg ‖JZ 3 2‖, sq_nonneg ‖JZ 3 3‖]
  -- Cauchy–Schwarz on the 2-term sum `2 √(ab) x - 2 b y = η`:
  have hden_pos : 0 < 4 * a * b / (a + b) + 2 * b := by positivity
  rw [div_le_iff₀ hden_pos]
  have hcs2 : η ^ 2 ≤ ((a + b) * (JZ 0 3).re ^ 2 + 2 * b * (JZ 1 2).im ^ 2) *
      (4 * a * b / (a + b) + 2 * b) := by
    rw [← hconstraint]
    have hsqab : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (by positivity)
    have hdiff : ((a + b) * (JZ 0 3).re ^ 2 + 2 * b * (JZ 1 2).im ^ 2) *
        (4 * a * b / (a + b) + 2 * b) -
        (2 * Real.sqrt (a * b) * (JZ 0 3).re - 2 * b * (JZ 1 2).im) ^ 2 =
        2 * b / (a + b) * ((a + b) * (JZ 0 3).re + 2 * Real.sqrt (a * b) * (JZ 1 2).im) ^ 2 := by
      have hab_ne : a + b ≠ 0 := by linarith
      field_simp [hab_ne]
      linear_combination -4 * (a + b) * (JZ 0 3).re ^ 2 * hsqab - 8 * b * (JZ 1 2).im ^ 2 * hsqab
    have hnonneg : 0 ≤ 2 * b / (a + b) * ((a + b) * (JZ 0 3).re + 2 * Real.sqrt (a * b) * (JZ 1 2).im) ^ 2 := by
      positivity
    linarith
  exact le_trans hcs2 (mul_le_mul_of_nonneg_right htr_ge hden_pos.le)

/-- The interior-noise single-observable lower bound. -/
theorem thm_shadowing_single_obs_lb {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {JZ : Matrix (Fin 4) (Fin 4) ℂ} (hJZH : JZ.IsHermitian)
    (hunb : (V_depol p)ᴴ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ JZ) * V_depol p =
      (depolEta p : ℂ) • pauliZ) :
    depolEta p ^ 2 / (4 * depolA p * depolB p / (depolA p + depolB p) + 2 * depolB p) ≤
      (JZ * JZ * Matrix.diagonal (fun e : Fin 4 =>
        if e = 0 then (depolA p : ℂ) else (depolB p : ℂ))).trace.re :=
  thm_shadowing_single_obs_lb_closed hp0 hp1.le hJZH hunb

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
