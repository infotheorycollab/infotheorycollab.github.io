import InfoTheory.PaperProofs.StabilizerRoofSupport.EnsembleComparison

/-!
# Proposition 1: Monotonicity at Integer Orders

Formalizes:
- Pauli group multiplication and the Hilbert-Schmidt twirl Cauchy-Schwarz inequality
  `2^{-l} ∑_P |⟨u|P|v⟩|^{2α} ≤ √(h(u)^{2α} h(v)^{2α})` for integer `α ≥ 1`;
- the computational-basis measurement inequality `h(ψ) ≤ t h(u) + (1 - t) h(v)` for
  integer `α ≥ 2`, together with its strict form when `u, v` have nonproportional Pauli arrays;
- Clifford unitaries, stabilizer ancillas, and the inductive family `StabilizerInstrument`
  of stabilizer instruments (Clifford unitaries, stabilizer ancillas, Pauli measurements,
  classical control, randomness, coarse-graining, and discarding);
- **Proposition 1** (`prop:integer`): `G(ρ) ≤ ∑_i t_i G(ρ_i)` for integer `α ≥ 2`,
  and monotonicity of `B` and `C^∞` under deterministic stabilizer operations.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.StabilizerRoof

/-- Helper: splitting a sum over `Fin (1 + l) → β` into the first coordinate and the tail. -/
lemma sum_split_one {l : ℕ} {β γ : Type*} [Fintype β] [AddCommMonoid γ]
    (f : (Fin (1 + l) → β) → γ) :
    ∑ x : Fin (1 + l) → β, f x = ∑ b : β, ∑ y : Fin l → β, f (joinIdx (fun _ => b) y) := by
  let e : (Fin (1 + l) → β) ≃ β × (Fin l → β) :=
    (splitEquiv 1 l β).trans (Equiv.prodCongr (Equiv.funUnique (Fin 1) β) (Equiv.refl _))
  have he_symm : ∀ (b : β) (y : Fin l → β), e.symm (b, y) = joinIdx (fun _ => b) y := fun _ _ => rfl
  have h := Fintype.sum_equiv e f (fun p : β × (Fin l → β) => f (joinIdx (fun _ => p.1) p.2))
    (fun x => by
      have hx : joinIdx (fun _ : Fin 1 => (e x).1) (e x).2 = x := by
        rw [← he_symm]; exact e.symm_apply_apply x
      rw [hx])
  rw [h, Fintype.sum_prod_type]

/-! ### Pauli group multiplication and Hilbert-Schmidt twirl Cauchy-Schwarz -/

/-- Underlying Klein-four multiplication on single-qubit Pauli labels. -/
def pauli1Mul : Pauli1 → Pauli1 → Pauli1
  | .I, Q => Q
  | P, .I => P
  | .X, .X => .I
  | .Y, .Y => .I
  | .Z, .Z => .I
  | .X, .Y => .Z
  | .Y, .X => .Z
  | .Y, .Z => .X
  | .Z, .Y => .X
  | .Z, .X => .Y
  | .X, .Z => .Y

/-- Phase factor `ω(P, Q)` in `P * Q = ω(P, Q) • (P ⋆ Q)`. -/
def pauli1Phase : Pauli1 → Pauli1 → ℂ
  | .X, .Y => Complex.I
  | .Y, .Z => Complex.I
  | .Z, .X => Complex.I
  | .Y, .X => -Complex.I
  | .Z, .Y => -Complex.I
  | .X, .Z => -Complex.I
  | _, _ => 1

lemma pauli1Mat_mul_eq (P Q : Pauli1) :
    pauli1Mat P * pauli1Mat Q = pauli1Phase P Q • pauli1Mat (pauli1Mul P Q) := by
  ext a b
  cases P <;> cases Q <;> cases a <;> cases b <;>
    simp [pauli1Mat, pauli1Mul, pauli1Phase, Matrix.mul_apply, Complex.I_mul_I]

lemma pauli1Phase_normSq (P Q : Pauli1) : Complex.normSq (pauli1Phase P Q) = 1 := by
  cases P <;> cases Q <;> simp [pauli1Phase]

lemma pauli1Mul_comm (P Q : Pauli1) : pauli1Mul P Q = pauli1Mul Q P := by
  cases P <;> cases Q <;> rfl

lemma pauli1Mul_self (P : Pauli1) : pauli1Mul P P = .I := by
  cases P <;> rfl

lemma pauli1Mul_assoc (P Q R : Pauli1) :
    pauli1Mul (pauli1Mul P Q) R = pauli1Mul P (pauli1Mul Q R) := by
  cases P <;> cases Q <;> cases R <;> rfl

/-- Componentwise multiplication on `n`-qubit Pauli strings. -/
def pauliMul {n : ℕ} (P Q : PauliString n) : PauliString n :=
  fun i => pauli1Mul (P i) (Q i)

/-- Phase factor on `n`-qubit Pauli strings. -/
def pauliPhase {n : ℕ} (P Q : PauliString n) : ℂ :=
  ∏ i : Fin n, pauli1Phase (P i) (Q i)

lemma pauliMat_mul_eq {n : ℕ} (P Q : PauliString n) :
    pauliMat P * pauliMat Q = pauliPhase P Q • pauliMat (pauliMul P Q) := by
  ext x y
  rw [pauliMat_mul_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, pauliPhase, pauliMat, pauliMul, Matrix.of_apply,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := congrFun (congrFun (pauli1Mat_mul_eq (P i) (Q i)) (x i)) (y i)
  simpa using h

lemma pauliPhase_normSq {n : ℕ} (P Q : PauliString n) :
    Complex.normSq (pauliPhase P Q) = 1 := by
  simp [pauliPhase, map_prod, pauli1Phase_normSq]

lemma pauliMul_involution {n : ℕ} (P Q : PauliString n) :
    pauliMul P (pauliMul P Q) = Q := by
  funext i
  rw [pauliMul, pauliMul, ← pauli1Mul_assoc, pauli1Mul_self]
  cases Q i <;> rfl

/-- Equiv `Q ↦ P ⋆ Q` on `PauliString n`. -/
def pauliMulEquiv {n : ℕ} (P : PauliString n) : PauliString n ≃ PauliString n where
  toFun := pauliMul P
  invFun := pauliMul P
  left_inv := pauliMul_involution P
  right_inv := pauliMul_involution P

set_option maxHeartbeats 600000 in
/-- Hilbert-Schmidt Pauli twirl Cauchy-Schwarz inequality (Section III):
for any integer `α ≥ 1` and `u, v : QubitVec l`,
  `2^{-l} ∑_P |⟨u | P | v⟩|^{2α} ≤ √(h(u)^{2α} · h(v)^{2α})`. -/
lemma pauli_twirl_cauchy_schwarz {l : ℕ} (α : ℕ) (u v : QubitVec l) :
    (2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l, ‖pauliBilinear P u v‖ ^ (2 * α) ≤
      Real.sqrt ((2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l, ‖pauliBilinear P u u‖ ^ (2 * α)) *
      Real.sqrt ((2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l, ‖pauliBilinear P v v‖ ^ (2 * α)) := by
  let T : QubitVec l → (Fin α → QubitIdx l) → (Fin α → QubitIdx l) → ℂ :=
    fun ψ x y =>
      ((4 : ℂ)⁻¹ ^ l) * ∑ P : PauliString l,
        ∏ r : Fin α, ((pauliMat P).mulVec ψ (x r) * star ((pauliMat P).mulVec ψ (y r)))
  have hHS : ∀ ψ φ : QubitVec l,
      ∑ x : Fin α → QubitIdx l, ∑ y : Fin α → QubitIdx l, star (T ψ x y) * T φ x y =
        (((4 : ℝ)⁻¹ ^ l * ∑ Q : PauliString l, ‖pauliBilinear Q ψ φ‖ ^ (2 * α) : ℝ) : ℂ) := by
    intro ψ φ
    have hPQ : ∀ P Q : PauliString l,
        ∑ x : Fin α → QubitIdx l, ∑ y : Fin α → QubitIdx l,
          (∏ r : Fin α, star ((pauliMat P).mulVec ψ (x r) * star ((pauliMat P).mulVec ψ (y r)))) *
          (∏ r : Fin α, ((pauliMat Q).mulVec φ (x r) * star ((pauliMat Q).mulVec φ (y r)))) =
        ((‖pauliBilinear (pauliMul P Q) ψ φ‖ ^ (2 * α) : ℝ) : ℂ) := by
      intro P Q
      have hfac :
          ∑ x : Fin α → QubitIdx l, ∑ y : Fin α → QubitIdx l,
            (∏ r : Fin α, star ((pauliMat P).mulVec ψ (x r) * star ((pauliMat P).mulVec ψ (y r)))) *
            (∏ r : Fin α, ((pauliMat Q).mulVec φ (x r) * star ((pauliMat Q).mulVec φ (y r)))) =
          (∑ x₀ : QubitIdx l, star ((pauliMat P).mulVec ψ x₀) * (pauliMat Q).mulVec φ x₀) ^ α *
          (∑ y₀ : QubitIdx l, (pauliMat P).mulVec ψ y₀ * star ((pauliMat Q).mulVec φ y₀)) ^ α := by
        have h1 : ∀ x y : Fin α → QubitIdx l,
            (∏ r : Fin α, star ((pauliMat P).mulVec ψ (x r) * star ((pauliMat P).mulVec ψ (y r)))) *
            (∏ r : Fin α, ((pauliMat Q).mulVec φ (x r) * star ((pauliMat Q).mulVec φ (y r)))) =
            (∏ r : Fin α, (star ((pauliMat P).mulVec ψ (x r)) * (pauliMat Q).mulVec φ (x r))) *
            (∏ r : Fin α, ((pauliMat P).mulVec ψ (y r) * star ((pauliMat Q).mulVec φ (y r)))) := by
          intro x y
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [star_mul', star_star]; ring
        simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        · have hp := (Fintype.prod_sum (fun (_ : Fin α) (x₀ : QubitIdx l) =>
              star ((pauliMat P).mulVec ψ x₀) * (pauliMat Q).mulVec φ x₀)).symm
          rw [hp]; simp [Finset.prod_const, Finset.card_univ]
        · have hp := (Fintype.prod_sum (fun (_ : Fin α) (y₀ : QubitIdx l) =>
              (pauliMat P).mulVec ψ y₀ * star ((pauliMat Q).mulVec φ y₀))).symm
          rw [hp]; simp [Finset.prod_const, Finset.card_univ]
      rw [hfac]
      have hinner : ∑ x₀ : QubitIdx l, star ((pauliMat P).mulVec ψ x₀) * (pauliMat Q).mulVec φ x₀ =
          pauliPhase P Q * pauliBilinear (pauliMul P Q) ψ φ := by
        have hdot : ∑ x₀ : QubitIdx l, star ((pauliMat P).mulVec ψ x₀) * (pauliMat Q).mulVec φ x₀ =
            star ψ ⬝ᵥ (pauliMat P * pauliMat Q).mulVec φ := by
          calc
            ∑ x₀, star ((pauliMat P).mulVec ψ x₀) * (pauliMat Q).mulVec φ x₀
                = star ((pauliMat P).mulVec ψ) ⬝ᵥ (pauliMat Q).mulVec φ := rfl
            _ = (star ψ ᵥ* (pauliMat P)ᴴ) ⬝ᵥ (pauliMat Q).mulVec φ := by rw [Matrix.star_mulVec]
            _ = star ψ ⬝ᵥ ((pauliMat P)ᴴ * pauliMat Q).mulVec φ := by
                rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
            _ = star ψ ⬝ᵥ (pauliMat P * pauliMat Q).mulVec φ := by rw [(pauliMat_isHermitian P).eq]
        rw [hdot, pauliMat_mul_eq, Matrix.smul_mulVec]
        simp only [dotProduct, Pi.smul_apply, Pi.star_apply, smul_eq_mul, pauliBilinear,
          Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      have hinner2 : ∑ y₀ : QubitIdx l, (pauliMat P).mulVec ψ y₀ * star ((pauliMat Q).mulVec φ y₀) =
          star (pauliPhase P Q * pauliBilinear (pauliMul P Q) ψ φ) := by
        rw [← hinner, star_sum]
        refine Finset.sum_congr rfl fun y₀ _ => by rw [star_mul', star_star]
      rw [hinner, hinner2, ← mul_pow, complex_mul_star, Complex.normSq_mul, pauliPhase_normSq,
        one_mul, Complex.normSq_eq_norm_sq, pow_mul]
      norm_cast
    have h4star : star ((4 : ℂ)⁻¹ ^ l) = (4 : ℂ)⁻¹ ^ l := by
      rw [star_pow, star_inv₀, Complex.star_def, map_ofNat]
    have hexpand :
        ∑ x : Fin α → QubitIdx l, ∑ y : Fin α → QubitIdx l, star (T ψ x y) * T φ x y =
        ((4 : ℂ)⁻¹ ^ l) * ((4 : ℂ)⁻¹ ^ l) *
          ∑ P : PauliString l, ∑ Q : PauliString l,
            ∑ x : Fin α → QubitIdx l, ∑ y : Fin α → QubitIdx l,
              (∏ r : Fin α, star ((pauliMat P).mulVec ψ (x r) * star ((pauliMat P).mulVec ψ (y r)))) *
              (∏ r : Fin α, ((pauliMat Q).mulVec φ (x r) * star ((pauliMat Q).mulVec φ (y r)))) := by
      let fP : PauliString l → (Fin α → QubitIdx l) → (Fin α → QubitIdx l) → ℂ :=
        fun P x y => ∏ r : Fin α, star ((pauliMat P).mulVec ψ (x r) * star ((pauliMat P).mulVec ψ (y r)))
      let gQ : PauliString l → (Fin α → QubitIdx l) → (Fin α → QubitIdx l) → ℂ :=
        fun Q x y => ∏ r : Fin α, ((pauliMat Q).mulVec φ (x r) * star ((pauliMat Q).mulVec φ (y r)))
      have hterm : ∀ x y, star (T ψ x y) * T φ x y =
          ((4 : ℂ)⁻¹ ^ l) * ((4 : ℂ)⁻¹ ^ l) *
            ∑ P : PauliString l, ∑ Q : PauliString l, fP P x y * gQ Q x y := by
        intro x y
        simp only [T, fP, gQ, star_mul', h4star, star_sum, star_prod, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => by ring
      simp_rw [hterm]
      have hpull : ∀ x, ∑ y, ((4 : ℂ)⁻¹ ^ l * (4 : ℂ)⁻¹ ^ l) * ∑ P, ∑ Q, fP P x y * gQ Q x y =
          ((4 : ℂ)⁻¹ ^ l * (4 : ℂ)⁻¹ ^ l) * ∑ y, ∑ P, ∑ Q, fP P x y * gQ Q x y := fun _ =>
        (Finset.mul_sum _ _ _).symm
      simp_rw [hpull]
      rw [← Finset.mul_sum]
      congr 1
      calc
        ∑ x, ∑ y, ∑ P, ∑ Q, fP P x y * gQ Q x y
            = ∑ x, ∑ P, ∑ y, ∑ Q, fP P x y * gQ Q x y :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ P, ∑ x, ∑ y, ∑ Q, fP P x y * gQ Q x y := Finset.sum_comm
        _ = ∑ P, ∑ x, ∑ Q, ∑ y, fP P x y * gQ Q x y :=
              Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ P, ∑ Q, ∑ x, ∑ y, fP P x y * gQ Q x y :=
              Finset.sum_congr rfl fun P _ => Finset.sum_comm
    rw [hexpand]
    simp_rw [hPQ]
    have hreidx : ∀ P : PauliString l,
        ∑ Q : PauliString l, ((‖pauliBilinear (pauliMul P Q) ψ φ‖ ^ (2 * α) : ℝ) : ℂ) =
          ∑ Q : PauliString l, ((‖pauliBilinear Q ψ φ‖ ^ (2 * α) : ℝ) : ℂ) := fun P =>
      Fintype.sum_equiv (pauliMulEquiv P) _ _ (fun _ => rfl)
    simp_rw [hreidx]
    rw [Finset.sum_const, Finset.card_univ]
    have hcard : (Fintype.card (PauliString l) : ℂ) = (4 : ℂ) ^ l := by
      simp [Fintype.card_pi, card_pauli1]
    rw [nsmul_eq_mul, hcard]
    have h4cancel : (4 : ℂ)⁻¹ ^ l * ((4 : ℂ)⁻¹ ^ l * (4 : ℂ) ^ l) = (4 : ℂ)⁻¹ ^ l := by
      rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, mul_one]
    calc
      (4 : ℂ)⁻¹ ^ l * (4 : ℂ)⁻¹ ^ l * ((4 : ℂ) ^ l * ∑ Q, ((‖pauliBilinear Q ψ φ‖ ^ (2 * α) : ℝ) : ℂ))
          = ((4 : ℂ)⁻¹ ^ l * ((4 : ℂ)⁻¹ ^ l * (4 : ℂ) ^ l)) *
              ∑ Q, ((‖pauliBilinear Q ψ φ‖ ^ (2 * α) : ℝ) : ℂ) := by ring
      _ = (4 : ℂ)⁻¹ ^ l * ∑ Q, ((‖pauliBilinear Q ψ φ‖ ^ (2 * α) : ℝ) : ℂ) := by rw [h4cancel]
      _ = _ := by push_cast; rfl
  let ι := (Fin α → QubitIdx l) × (Fin α → QubitIdx l)
  have hnorm_le :
      (4 : ℝ)⁻¹ ^ l * ∑ Q : PauliString l, ‖pauliBilinear Q u v‖ ^ (2 * α) ≤
        Real.sqrt ((4 : ℝ)⁻¹ ^ l * ∑ Q : PauliString l, ‖pauliBilinear Q u u‖ ^ (2 * α)) *
        Real.sqrt ((4 : ℝ)⁻¹ ^ l * ∑ Q : PauliString l, ‖pauliBilinear Q v v‖ ^ (2 * α)) := by
    have hnn_uv : 0 ≤ (4 : ℝ)⁻¹ ^ l * ∑ Q : PauliString l, ‖pauliBilinear Q u v‖ ^ (2 * α) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun Q _ => pow_nonneg (norm_nonneg _) _)
    have hnorm_eq :
        (4 : ℝ)⁻¹ ^ l * ∑ Q : PauliString l, ‖pauliBilinear Q u v‖ ^ (2 * α) =
          ‖∑ p : ι, star (T u p.1 p.2) * T v p.1 p.2‖ := by
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [hHS u v, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn_uv]
    have hnorm_self : ∀ ψ : QubitVec l,
        (4 : ℝ)⁻¹ ^ l * ∑ Q : PauliString l, ‖pauliBilinear Q ψ ψ‖ ^ (2 * α) =
          ∑ p : ι, ‖T ψ p.1 p.2‖ ^ 2 := by
      intro ψ
      have h := hHS ψ ψ
      have hsum : ∑ p : ι, star (T ψ p.1 p.2) * T ψ p.1 p.2 =
          ∑ x, ∑ y, star (T ψ x y) * T ψ x y := Fintype.sum_prod_type _
      have h2 : ∑ p : ι, star (T ψ p.1 p.2) * T ψ p.1 p.2 =
          ((∑ p : ι, ‖T ψ p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [complex_star_mul, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have h3 : ((∑ p : ι, ‖T ψ p.1 p.2‖ ^ 2 : ℝ) : ℂ) =
          (((4 : ℝ)⁻¹ ^ l * ∑ Q : PauliString l, ‖pauliBilinear Q ψ ψ‖ ^ (2 * α) : ℝ) : ℂ) := by
        rw [← h2, hsum, h]
      exact (Complex.ofReal_inj.mp h3).symm
    rw [hnorm_eq, hnorm_self u, hnorm_self v]
    calc
      ‖∑ p : ι, star (T u p.1 p.2) * T v p.1 p.2‖
          ≤ ∑ p : ι, ‖star (T u p.1 p.2) * T v p.1 p.2‖ := norm_sum_le _ _
      _ = ∑ p : ι, ‖T u p.1 p.2‖ * ‖T v p.1 p.2‖ := by
          refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
      _ ≤ Real.sqrt (∑ p : ι, ‖T u p.1 p.2‖ ^ 2) * Real.sqrt (∑ p : ι, ‖T v p.1 p.2‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
  have h2l : (0 : ℝ) ≤ (2 : ℝ) ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left hnorm_le h2l
  have hscale : (2 : ℝ) ^ l * (4 : ℝ)⁻¹ ^ l = (2 : ℝ)⁻¹ ^ l := by
    rw [← mul_pow]; norm_num
  have hsqrt_scale : ∀ S : ℝ, 0 ≤ S →
      Real.sqrt ((2 : ℝ) ^ l) * Real.sqrt ((4 : ℝ)⁻¹ ^ l * S) =
        Real.sqrt ((2 : ℝ)⁻¹ ^ l * S) := fun S hS => by
    rw [← Real.sqrt_mul h2l, ← mul_assoc, hscale]
  calc
    (2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l, ‖pauliBilinear P u v‖ ^ (2 * α)
        = (2 : ℝ) ^ l * ((4 : ℝ)⁻¹ ^ l * ∑ P : PauliString l, ‖pauliBilinear P u v‖ ^ (2 * α)) := by
          rw [← mul_assoc, hscale]
    _ ≤ (2 : ℝ) ^ l *
          (Real.sqrt ((4 : ℝ)⁻¹ ^ l * ∑ P : PauliString l, ‖pauliBilinear P u u‖ ^ (2 * α)) *
           Real.sqrt ((4 : ℝ)⁻¹ ^ l * ∑ P : PauliString l, ‖pauliBilinear P v v‖ ^ (2 * α))) := hmul
    _ = (Real.sqrt ((2 : ℝ) ^ l) *
          Real.sqrt ((4 : ℝ)⁻¹ ^ l * ∑ P : PauliString l, ‖pauliBilinear P u u‖ ^ (2 * α))) *
        (Real.sqrt ((2 : ℝ) ^ l) *
          Real.sqrt ((4 : ℝ)⁻¹ ^ l * ∑ P : PauliString l, ‖pauliBilinear P v v‖ ^ (2 * α))) := by
          have hsq : Real.sqrt ((2 : ℝ) ^ l) * Real.sqrt ((2 : ℝ) ^ l) = (2 : ℝ) ^ l :=
            Real.mul_self_sqrt h2l
          linear_combination
            -(Real.sqrt ((4 : ℝ)⁻¹ ^ l * ∑ P : PauliString l, ‖pauliBilinear P u u‖ ^ (2 * α)) *
              Real.sqrt ((4 : ℝ)⁻¹ ^ l * ∑ P : PauliString l, ‖pauliBilinear P v v‖ ^ (2 * α))) * hsq
    _ = Real.sqrt ((2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l, ‖pauliBilinear P u u‖ ^ (2 * α)) *
        Real.sqrt ((2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l, ‖pauliBilinear P v v‖ ^ (2 * α)) := by
          rw [hsqrt_scale _ (Finset.sum_nonneg fun P _ => pow_nonneg (norm_nonneg _) _),
              hsqrt_scale _ (Finset.sum_nonneg fun P _ => pow_nonneg (norm_nonneg _) _)]

/-! ### Computational-basis measurement inequality at integer `α ≥ 2` -/

/-- Pure state `|0⟩` on 1 qubit. -/
def ket0 : QubitVec 1 := fun x => if x 0 = false then 1 else 0

/-- Pure state `|1⟩` on 1 qubit. -/
def ket1 : QubitVec 1 := fun x => if x 0 = true then 1 else 0

lemma ket0_normSq : qNormSq ket0 = 1 := by
  have h := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
    (fun x : QubitIdx 1 => Complex.normSq (ket0 x))
    (fun b : Bool => Complex.normSq (if b = false then (1 : ℂ) else 0))
    (fun _ => rfl)
  change ∑ x : QubitIdx 1, Complex.normSq (ket0 x) = 1
  rw [h, Fintype.sum_bool]; simp

lemma ket1_normSq : qNormSq ket1 = 1 := by
  have h := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
    (fun x : QubitIdx 1 => Complex.normSq (ket1 x))
    (fun b : Bool => Complex.normSq (if b = true then (1 : ℂ) else 0))
    (fun _ => rfl)
  change ∑ x : QubitIdx 1, Complex.normSq (ket1 x) = 1
  rw [h, Fintype.sum_bool]; simp

lemma pauliBilinear_ket01 (p : Pauli1) :
    pauliBilinear (fun _ : Fin 1 => p) ket0 ket0 = (match p with | .I => 1 | .Z => 1 | _ => 0) ∧
    pauliBilinear (fun _ : Fin 1 => p) ket1 ket1 = (match p with | .I => 1 | .Z => -1 | _ => 0) ∧
    pauliBilinear (fun _ : Fin 1 => p) ket0 ket1 = (match p with | .X => 1 | .Y => -Complex.I | _ => 0) ∧
    pauliBilinear (fun _ : Fin 1 => p) ket1 ket0 = (match p with | .X => 1 | .Y => Complex.I | _ => 0) := by
  have heval : ∀ (ψ φ : QubitVec 1),
      pauliBilinear (fun _ : Fin 1 => p) ψ φ =
        ∑ a : Bool, ∑ b : Bool,
          star (ψ (fun _ => a)) * pauli1Mat p a b * φ (fun _ => b) := by
    intro ψ φ
    unfold pauliBilinear
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun x => ?_
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun y => ?_
    have hx : x = fun _ => x 0 := funext fun i => by fin_cases i; rfl
    have hy : y = fun _ => y 0 := funext fun i => by fin_cases i; rfl
    conv_lhs => rw [hx, hy]
    simp [pauliMat, Equiv.funUnique]
  rw [heval, heval, heval, heval]
  cases p <;> simp [Fintype.sum_bool, ket0, ket1, pauli1Mat]

lemma even_binomial_avg (α : ℕ) (x y : ℝ) :
    ((x + y) ^ (2 * α) + (x - y) ^ (2 * α)) / 2 =
      ∑ k ∈ Finset.range (α + 1),
        ((Nat.choose (2 * α) (2 * k) : ℝ) * x ^ (2 * k) * y ^ (2 * α - 2 * k)) := by
  rw [add_pow, sub_eq_add_neg, add_pow, ← Finset.sum_add_distrib]
  have hterm : ∀ m ∈ Finset.range (2 * α + 1),
      x ^ m * y ^ (2 * α - m) * (Nat.choose (2 * α) m : ℝ) +
        x ^ m * (-y) ^ (2 * α - m) * (Nat.choose (2 * α) m : ℝ) =
      if Even m then 2 * ((Nat.choose (2 * α) m : ℝ) * x ^ m * y ^ (2 * α - m)) else 0 := by
    intro m hm
    have hmle : m ≤ 2 * α := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    by_cases he : Even m
    · rw [if_pos he]
      have he2 : Even (2 * α - m) := by rcases he with ⟨k, rfl⟩; exact ⟨α - k, by omega⟩
      rw [he2.neg_pow]; ring
    · rw [if_neg he]
      have ho2 : Odd (2 * α - m) := by
        rcases Nat.not_even_iff_odd.mp he with ⟨k, rfl⟩; exact ⟨α - k - 1, by omega⟩
      rw [ho2.neg_pow]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_div]
  have hdiv : ∀ m ∈ Finset.range (2 * α + 1),
      (if Even m then 2 * ((Nat.choose (2 * α) m : ℝ) * x ^ m * y ^ (2 * α - m)) else 0) / 2 =
      if Even m then (Nat.choose (2 * α) m : ℝ) * x ^ m * y ^ (2 * α - m) else 0 := by
    intro m _; split_ifs <;> ring
  rw [Finset.sum_congr rfl hdiv, ← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun k => 2 * k) (fun m => m / 2) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; exact ⟨by omega, ⟨k, by ring⟩⟩
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
  · intro k _; omega
  · intro m hm; simp only [Finset.mem_filter] at hm; rcases hm.2 with ⟨k, rfl⟩; omega
  · intro k _; rfl

lemma discrete_holder_even {ι : Type*} [Fintype ι] {α k : ℕ} (hk : k ≤ α) (hα : 1 ≤ α)
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i, a i ^ (2 * k) * b i ^ (2 * α - 2 * k) ≤
      ((∑ i, a i ^ (2 * α)) ^ ((2 * α : ℝ)⁻¹)) ^ (2 * k) *
      ((∑ i, b i ^ (2 * α)) ^ ((2 * α : ℝ)⁻¹)) ^ (2 * α - 2 * k) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hsum_nn : 0 ≤ ∑ i, b i ^ (2 * α) := Finset.sum_nonneg fun i _ => pow_nonneg (hb i) _
    simp only [Nat.mul_zero, pow_zero, one_mul, Nat.sub_zero]
    rw [← Real.rpow_natCast ((∑ i, b i ^ (2 * α)) ^ ((2 * α : ℝ)⁻¹)),
      ← Real.rpow_mul hsum_nn, Nat.cast_mul, Nat.cast_ofNat,
      inv_mul_cancel₀ (by positivity), Real.rpow_one]
  · by_cases hka : k = α
    · subst hka
      have hsum_nn : 0 ≤ ∑ i, a i ^ (2 * k) := Finset.sum_nonneg fun i _ => pow_nonneg (ha i) _
      simp only [Nat.sub_self, pow_zero, mul_one]
      rw [← Real.rpow_natCast ((∑ i, a i ^ (2 * k)) ^ ((2 * k : ℝ)⁻¹)),
        ← Real.rpow_mul hsum_nn, Nat.cast_mul, Nat.cast_ofNat,
        inv_mul_cancel₀ (by positivity), Real.rpow_one]
    · have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hak_pos : 0 < ((α - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hα_pos : 0 < (α : ℝ) := Nat.cast_pos.mpr (by omega)
      let p : ℝ := (α : ℝ) / (k : ℝ)
      let q : ℝ := (α : ℝ) / ((α - k : ℕ) : ℝ)
      have hpq : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨?_, ?_⟩
        · dsimp only [p]; rw [one_lt_div hk_pos]; exact_mod_cast (by omega : k < α)
        · dsimp only [p, q]
          have hsub : ((α - k : ℕ) : ℝ) = (α : ℝ) - (k : ℝ) := Nat.cast_sub hk
          rw [hsub]; field_simp [ne_of_gt hα_pos]; ring
      have hhol := Real.inner_le_Lp_mul_Lq Finset.univ
        (fun i => a i ^ (2 * k)) (fun i => b i ^ (2 * α - 2 * k)) hpq
      have h1 : ∀ i, |a i ^ (2 * k)| ^ p = a i ^ (2 * α) := by
        intro i
        rw [abs_of_nonneg (pow_nonneg (ha i) _), ← Real.rpow_natCast (a i),
          ← Real.rpow_mul (ha i), ← Real.rpow_natCast (a i)]
        congr 1; dsimp only [p]; push_cast; field_simp [ne_of_gt hk_pos]
      have h2 : ∀ i, |b i ^ (2 * α - 2 * k)| ^ q = b i ^ (2 * α) := by
        intro i
        rw [abs_of_nonneg (pow_nonneg (hb i) _), ← Real.rpow_natCast (b i),
          ← Real.rpow_mul (hb i), ← Real.rpow_natCast (b i)]
        congr 1; dsimp only [q]
        have hsub : (2 * α - 2 * k : ℕ) = 2 * (α - k) := by omega
        rw [hsub]; push_cast; field_simp [ne_of_gt hak_pos]
      simp_rw [h1, h2] at hhol
      have hsumA_nn : 0 ≤ ∑ i, a i ^ (2 * α) := Finset.sum_nonneg fun i _ => pow_nonneg (ha i) _
      have hsumB_nn : 0 ≤ ∑ i, b i ^ (2 * α) := Finset.sum_nonneg fun i _ => pow_nonneg (hb i) _
      have hrA : (∑ i, a i ^ (2 * α)) ^ (1 / p) =
          ((∑ i, a i ^ (2 * α)) ^ ((2 * α : ℝ)⁻¹)) ^ (2 * k) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hsumA_nn]
        congr 1; dsimp only [p]; push_cast; field_simp [ne_of_gt hα_pos, ne_of_gt hk_pos]
      have hrB : (∑ i, b i ^ (2 * α)) ^ (1 / q) =
          ((∑ i, b i ^ (2 * α)) ^ ((2 * α : ℝ)⁻¹)) ^ (2 * α - 2 * k) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hsumB_nn]
        congr 1; dsimp only [q]
        have hsub : (2 * α - 2 * k : ℕ) = 2 * (α - k) := by omega
        rw [hsub]; push_cast; field_simp [ne_of_gt hα_pos, ne_of_gt hak_pos]
      rwa [hrA, hrB] at hhol

lemma discrete_holder_even_strict {ι : Type*} [Fintype ι] {α : ℕ} (hα : 2 ≤ α)
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hb_pos : 0 < ∑ i, b i ^ (2 * α)) (i₀ : ι) (ha0 : 0 < a i₀) (hb0 : b i₀ = 0) :
    ∑ i, a i ^ 2 * b i ^ (2 * α - 2) <
      ((∑ i, a i ^ (2 * α)) ^ ((2 * α : ℝ)⁻¹)) ^ 2 *
      ((∑ i, b i ^ (2 * α)) ^ ((2 * α : ℝ)⁻¹)) ^ (2 * α - 2) := by
  have ha_pos : 0 < ∑ i, a i ^ (2 * α) :=
    lt_of_lt_of_le (pow_pos ha0 _)
      (Finset.single_le_sum (fun i _ => pow_nonneg (ha i) _) (Finset.mem_univ i₀))
  let A : ℝ := (∑ i, a i ^ (2 * α)) ^ ((2 * α : ℝ)⁻¹)
  let B : ℝ := (∑ i, b i ^ (2 * α)) ^ ((2 * α : ℝ)⁻¹)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos ha_pos _
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hb_pos _
  have hα_ge2 : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  let p : ℝ := (α : ℝ)
  let q : ℝ := (α : ℝ) / ((α : ℝ) - 1)
  have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    dsimp only [p, q]; field_simp [show (α : ℝ) ≠ 0 by linarith]; ring
  have hterm : ∀ i : ι,
      (a i / A) ^ 2 * (b i / B) ^ (2 * α - 2) ≤
        ((a i / A) ^ 2) ^ p / p + ((b i / B) ^ (2 * α - 2)) ^ q / q := fun i =>
    Real.young_inequality_of_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg (hb i) (le_of_lt hB_pos)) _) hpq
  have hstrict0 :
      (a i₀ / A) ^ 2 * (b i₀ / B) ^ (2 * α - 2) <
        ((a i₀ / A) ^ 2) ^ p / p + ((b i₀ / B) ^ (2 * α - 2)) ^ q / q := by
    have hsub : 2 * α - 2 ≠ 0 := by omega
    rw [hb0, zero_div, zero_pow hsub, mul_zero, Real.zero_rpow (ne_of_gt hq_pos),
      zero_div, add_zero]
    exact div_pos (Real.rpow_pos_of_pos (sq_pos_of_pos (div_pos ha0 hA_pos)) _) (by linarith)
  have hsum_lt :
      ∑ i, (a i / A) ^ 2 * (b i / B) ^ (2 * α - 2) <
        ∑ i, (((a i / A) ^ 2) ^ p / p + ((b i / B) ^ (2 * α - 2)) ^ q / q) :=
    Finset.sum_lt_sum (fun i _ => hterm i) ⟨i₀, Finset.mem_univ i₀, hstrict0⟩
  have hsum_rhs :
      ∑ i, (((a i / A) ^ 2) ^ p / p + ((b i / B) ^ (2 * α - 2)) ^ q / q) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    have hsumA : ∑ i, ((a i / A) ^ 2) ^ p = 1 := by
      have h1 : ∀ i, ((a i / A) ^ 2) ^ p = a i ^ (2 * α) / A ^ (2 * α) := by
        intro i
        rw [← Real.rpow_natCast (a i / A), ← Real.rpow_mul (div_nonneg (ha i) (le_of_lt hA_pos)),
          ← div_pow, ← Real.rpow_natCast (a i / A)]
        congr 1; dsimp only [p]; push_cast; ring
      simp_rw [h1, ← Finset.sum_div]
      have hAp : A ^ (2 * α) = ∑ i, a i ^ (2 * α) := by
        dsimp only [A]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha_pos), Nat.cast_mul, Nat.cast_ofNat,
          inv_mul_cancel₀ (by positivity), Real.rpow_one]
      rw [hAp, div_self (ne_of_gt ha_pos)]
    have hsumB : ∑ i, ((b i / B) ^ (2 * α - 2)) ^ q = 1 := by
      have h1 : ∀ i, ((b i / B) ^ (2 * α - 2)) ^ q = b i ^ (2 * α) / B ^ (2 * α) := by
        intro i
        rw [← Real.rpow_natCast (b i / B), ← Real.rpow_mul (div_nonneg (hb i) (le_of_lt hB_pos)),
          ← div_pow, ← Real.rpow_natCast (b i / B)]
        congr 1; dsimp only [q]
        have hsub : ((2 * α - 2 : ℕ) : ℝ) = 2 * ((α : ℝ) - 1) := by
          have : 2 * α - 2 = 2 * (α - 1) := by omega
          rw [this, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ α)]; push_cast; ring
        rw [hsub]; push_cast; field_simp [show (α : ℝ) - 1 ≠ 0 by linarith]
      simp_rw [h1, ← Finset.sum_div]
      have hBp : B ^ (2 * α) = ∑ i, b i ^ (2 * α) := by
        dsimp only [B]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hb_pos), Nat.cast_mul, Nat.cast_ofNat,
          inv_mul_cancel₀ (by positivity), Real.rpow_one]
      rw [hBp, div_self (ne_of_gt hb_pos)]
    rw [hsumA, hsumB, one_div, one_div]
    exact hpq.inv_add_inv_eq_one
  rw [hsum_rhs] at hsum_lt
  have hscale : ∑ i, (a i / A) ^ 2 * (b i / B) ^ (2 * α - 2) =
      (∑ i, a i ^ 2 * b i ^ (2 * α - 2)) / (A ^ 2 * B ^ (2 * α - 2)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by rw [div_pow, div_pow]; ring
  rw [hscale, div_lt_one (mul_pos (pow_pos hA_pos _) (pow_pos hB_pos _))] at hsum_lt
  exact hsum_lt

/-! ### Shared helpers for computational-basis measurement bounds -/

private lemma meas_bilin_eval {l : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (u v : QubitVec l) (p : Pauli1) (P : PauliString l) :
    let ψ : QubitVec (1 + l) :=
      fun x => (Real.sqrt t : ℂ) * vecTensor ket0 u x +
        (Real.sqrt (1 - t) : ℂ) * vecTensor ket1 v x
    pauliBilinear (joinIdx (fun _ : Fin 1 => p) P) ψ ψ =
      (t : ℂ) * pauliBilinear (fun _ : Fin 1 => p) ket0 ket0 * pauliBilinear P u u +
      ((1 - t : ℝ) : ℂ) * pauliBilinear (fun _ : Fin 1 => p) ket1 ket1 * pauliBilinear P v v +
      ((Real.sqrt t * Real.sqrt (1 - t) : ℝ) : ℂ) *
        (pauliBilinear (fun _ : Fin 1 => p) ket0 ket1 * pauliBilinear P u v +
         pauliBilinear (fun _ : Fin 1 => p) ket1 ket0 * pauliBilinear P v u) := by
  intro ψ
  let Q := joinIdx (fun _ : Fin 1 => p) P
  have hsplit : splitIdx Q = (fun _ : Fin 1 => p, P) :=
    (splitEquiv 1 l Pauli1).right_inv (fun _ => p, P)
  have h00 : pauliBilinear Q (vecTensor ket0 u) (vecTensor ket0 u) =
      pauliBilinear (fun _ : Fin 1 => p) ket0 ket0 * pauliBilinear P u u := by
    rw [pauliBilinear_vecTensor, hsplit]
  have h11 : pauliBilinear Q (vecTensor ket1 v) (vecTensor ket1 v) =
      pauliBilinear (fun _ : Fin 1 => p) ket1 ket1 * pauliBilinear P v v := by
    rw [pauliBilinear_vecTensor, hsplit]
  have h01 : pauliBilinear Q (vecTensor ket0 u) (vecTensor ket1 v) =
      pauliBilinear (fun _ : Fin 1 => p) ket0 ket1 * pauliBilinear P u v := by
    rw [pauliBilinear_vecTensor, hsplit]
  have h10 : pauliBilinear Q (vecTensor ket1 v) (vecTensor ket0 u) =
      pauliBilinear (fun _ : Fin 1 => p) ket1 ket0 * pauliBilinear P v u := by
    rw [pauliBilinear_vecTensor, hsplit]
  have hst : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (t : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ht0
  have hs1t : (Real.sqrt (1 - t) : ℂ) * (Real.sqrt (1 - t) : ℂ) = ((1 - t : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith)
  have hlin : ∀ (c₁ c₂ : ℂ) (a b : QubitVec (1 + l)),
      ∑ x, ∑ y, c₁ * star (a x) * pauliMat Q x y * (c₂ * b y) = c₁ * c₂ * pauliBilinear Q a b := by
    intro c₁ c₂ a b
    simp only [pauliBilinear, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hexp : pauliBilinear Q ψ ψ =
      ((Real.sqrt t : ℂ) * (Real.sqrt t : ℂ)) * pauliBilinear Q (vecTensor ket0 u) (vecTensor ket0 u) +
      ((Real.sqrt (1 - t) : ℂ) * (Real.sqrt (1 - t) : ℂ)) * pauliBilinear Q (vecTensor ket1 v) (vecTensor ket1 v) +
      ((Real.sqrt t : ℂ) * (Real.sqrt (1 - t) : ℂ)) *
        (pauliBilinear Q (vecTensor ket0 u) (vecTensor ket1 v) +
         pauliBilinear Q (vecTensor ket1 v) (vecTensor ket0 u)) := by
    change ∑ x, ∑ y, star ((Real.sqrt t : ℂ) * vecTensor ket0 u x +
        (Real.sqrt (1 - t) : ℂ) * vecTensor ket1 v x) * pauliMat Q x y *
        ((Real.sqrt t : ℂ) * vecTensor ket0 u y +
        (Real.sqrt (1 - t) : ℂ) * vecTensor ket1 v y) = _
    have hpt : ∀ x y,
        star ((Real.sqrt t : ℂ) * vecTensor ket0 u x + (Real.sqrt (1 - t) : ℂ) * vecTensor ket1 v x) *
          pauliMat Q x y *
          ((Real.sqrt t : ℂ) * vecTensor ket0 u y + (Real.sqrt (1 - t) : ℂ) * vecTensor ket1 v y) =
        ((Real.sqrt t : ℂ) * star (vecTensor ket0 u x) * pauliMat Q x y * ((Real.sqrt t : ℂ) * vecTensor ket0 u y) +
         (Real.sqrt (1 - t) : ℂ) * star (vecTensor ket1 v x) * pauliMat Q x y * ((Real.sqrt (1 - t) : ℂ) * vecTensor ket1 v y)) +
        ((Real.sqrt t : ℂ) * star (vecTensor ket0 u x) * pauliMat Q x y * ((Real.sqrt (1 - t) : ℂ) * vecTensor ket1 v y) +
         (Real.sqrt (1 - t) : ℂ) * star (vecTensor ket1 v x) * pauliMat Q x y * ((Real.sqrt t : ℂ) * vecTensor ket0 u y)) := by
      intro x y
      rw [star_add, star_mul', star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, hlin]
    ring
  rw [hexp, h00, h11, h01, h10, hst, hs1t]
  push_cast; ring

private lemma meas_powerSum_split {l : ℕ} (α : ℕ) (ψ : QubitVec (1 + l)) :
    pauliPowerSum (α : ℝ) ψ =
      (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l,
        (‖pauliBilinear (joinIdx (fun _ : Fin 1 => .I) P) ψ ψ‖ ^ (2 * α) +
         ‖pauliBilinear (joinIdx (fun _ : Fin 1 => .Z) P) ψ ψ‖ ^ (2 * α))) +
      (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l,
        (‖pauliBilinear (joinIdx (fun _ : Fin 1 => .X) P) ψ ψ‖ ^ (2 * α) +
         ‖pauliBilinear (joinIdx (fun _ : Fin 1 => .Y) P) ψ ψ‖ ^ (2 * α))) := by
  unfold pauliPowerSum
  have hnat : ∀ P : PauliString (1 + l),
      ‖pauliBilinear P ψ ψ‖ ^ (2 * (α : ℝ)) = ‖pauliBilinear P ψ ψ‖ ^ (2 * α) := fun P => by
    rw [← Real.rpow_natCast]; congr 1; push_cast; rfl
  simp_rw [hnat]
  rw [sum_split_one]
  have hu : (Finset.univ : Finset Pauli1) = {.I, .X, .Y, .Z} := rfl
  rw [hu]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, pow_add, pow_one, Finset.sum_add_distrib]
  ring

private lemma meas_XY_bound {l : ℕ} {α : ℕ} (hα : 1 ≤ α) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (u v : QubitVec l) :
    let ψ : QubitVec (1 + l) :=
      fun x => (Real.sqrt t : ℂ) * vecTensor ket0 u x +
        (Real.sqrt (1 - t) : ℂ) * vecTensor ket1 v x
    (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l,
      (‖pauliBilinear (joinIdx (fun _ : Fin 1 => .X) P) ψ ψ‖ ^ (2 * α) +
       ‖pauliBilinear (joinIdx (fun _ : Fin 1 => .Y) P) ψ ψ‖ ^ (2 * α))) ≤
      (2 * Real.sqrt ((t * pauliNorm (α : ℝ) u) * ((1 - t) * pauliNorm (α : ℝ) v))) ^ (2 * α) / 2 := by
  intro ψ
  have hα_pos : (0 : ℝ) < (α : ℝ) := by positivity
  set A : ℝ := t * pauliNorm (α : ℝ) u
  set D : ℝ := (1 - t) * pauliNorm (α : ℝ) v
  have hA_nn : 0 ≤ A := mul_nonneg ht0 (pauliNorm_nonneg _ _)
  have hD_nn : 0 ≤ D := mul_nonneg (by linarith) (pauliNorm_nonneg _ _)
  have hXY_pt : ∀ P : PauliString l,
      ‖pauliBilinear (joinIdx (fun _ : Fin 1 => .X) P) ψ ψ‖ ^ (2 * α) +
      ‖pauliBilinear (joinIdx (fun _ : Fin 1 => .Y) P) ψ ψ‖ ^ (2 * α) ≤
        (2 * Real.sqrt (t * (1 - t))) ^ (2 * α) * ‖pauliBilinear P u v‖ ^ (2 * α) := by
    intro P
    have hvu : pauliBilinear P v u = star (pauliBilinear P u v) := by
      simp only [pauliBilinear, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hH := congrFun (congrFun (pauliMat_isHermitian P) y) x
      simp only [Matrix.conjTranspose_apply] at hH
      rw [hH]; ring
    let z : ℂ := pauliBilinear P u v
    have hX : pauliBilinear (joinIdx (fun _ : Fin 1 => .X) P) ψ ψ =
        ((2 * Real.sqrt (t * (1 - t)) * z.re : ℝ) : ℂ) := by
      rw [meas_bilin_eval ht0 ht1 u v .X P]
      have hk := pauliBilinear_ket01 .X
      rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, hvu]
      have hre : z + star z = ((2 * z.re : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [Real.sqrt_mul ht0]
      calc
        (t : ℂ) * 0 * pauliBilinear P u u + ((1 - t : ℝ) : ℂ) * 0 * pauliBilinear P v v +
          ((Real.sqrt t * Real.sqrt (1 - t) : ℝ) : ℂ) * (1 * z + 1 * star z)
            = ((Real.sqrt t * Real.sqrt (1 - t) : ℝ) : ℂ) * (z + star z) := by ring
        _ = ((Real.sqrt t * Real.sqrt (1 - t) : ℝ) : ℂ) * ((2 * z.re : ℝ) : ℂ) := by rw [hre]
        _ = _ := by push_cast; ring
    have hY : pauliBilinear (joinIdx (fun _ : Fin 1 => .Y) P) ψ ψ =
        ((2 * Real.sqrt (t * (1 - t)) * z.im : ℝ) : ℂ) := by
      rw [meas_bilin_eval ht0 ht1 u v .Y P]
      have hk := pauliBilinear_ket01 .Y
      rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, hvu]
      have him : (-Complex.I) * z + Complex.I * star z = ((2 * z.im : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [Complex.star_def] <;> ring
      rw [Real.sqrt_mul ht0]
      calc
        (t : ℂ) * 0 * pauliBilinear P u u + ((1 - t : ℝ) : ℂ) * 0 * pauliBilinear P v v +
          ((Real.sqrt t * Real.sqrt (1 - t) : ℝ) : ℂ) * (-Complex.I * z + Complex.I * star z)
            = ((Real.sqrt t * Real.sqrt (1 - t) : ℝ) : ℂ) * ((2 * z.im : ℝ) : ℂ) := by
              rw [him]; ring
        _ = _ := by push_cast; ring
    rw [hX, hY, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul (2 * Real.sqrt (t * (1 - t))), abs_mul (2 * Real.sqrt (t * (1 - t))),
      abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt (t * (1 - t))),
      mul_pow (2 * Real.sqrt (t * (1 - t))), mul_pow (2 * Real.sqrt (t * (1 - t))), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hpow_le : (z.re ^ 2) ^ α + (z.im ^ 2) ^ α ≤ (z.re ^ 2 + z.im ^ 2) ^ α := by
      have := Real.add_rpow_le_rpow_add (sq_nonneg z.re) (sq_nonneg z.im)
        (by exact_mod_cast hα : (1 : ℝ) ≤ α)
      simpa using this
    calc
      |z.re| ^ (2 * α) + |z.im| ^ (2 * α)
          = (z.re ^ 2) ^ α + (z.im ^ 2) ^ α := by rw [pow_mul, pow_mul, sq_abs, sq_abs]
      _ ≤ (z.re ^ 2 + z.im ^ 2) ^ α := hpow_le
      _ = ‖z‖ ^ (2 * α) := by rw [hsq, ← pow_mul]
  have hcs := pauli_twirl_cauchy_schwarz α u v
  have hnorm_sum : ∀ φ : QubitVec l,
      (2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l, ‖pauliBilinear P φ φ‖ ^ (2 * α) =
        pauliNorm (α : ℝ) φ ^ (2 * α) := fun φ => by
    have h := pauliNorm_rpow_p hα_pos φ
    rw [← Real.rpow_natCast (pauliNorm (α : ℝ) φ),
      show ((2 * α : ℕ) : ℝ) = 2 * (α : ℝ) by push_cast; rfl, h]
    unfold pauliPowerSum; congr 1
    refine Finset.sum_congr rfl fun P _ => by rw [← Real.rpow_natCast]; congr 1; push_cast; rfl
  rw [hnorm_sum u, hnorm_sum v] at hcs
  have hcs' : (2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l, ‖pauliBilinear P u v‖ ^ (2 * α) ≤
      pauliNorm (α : ℝ) u ^ α * pauliNorm (α : ℝ) v ^ α := by
    calc
      (2 : ℝ)⁻¹ ^ l * ∑ P, ‖pauliBilinear P u v‖ ^ (2 * α)
          ≤ Real.sqrt ((pauliNorm (α : ℝ) u ^ α) ^ 2) *
            Real.sqrt ((pauliNorm (α : ℝ) v ^ α) ^ 2) := by
              simpa [pow_mul, mul_comm 2 α] using hcs
      _ = pauliNorm (α : ℝ) u ^ α * pauliNorm (α : ℝ) v ^ α := by
            rw [Real.sqrt_sq (pow_nonneg (pauliNorm_nonneg _ _) _),
                Real.sqrt_sq (pow_nonneg (pauliNorm_nonneg _ _) _)]
  calc
    (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l,
        (‖pauliBilinear (joinIdx (fun _ : Fin 1 => .X) P) ψ ψ‖ ^ (2 * α) +
         ‖pauliBilinear (joinIdx (fun _ : Fin 1 => .Y) P) ψ ψ‖ ^ (2 * α)))
        ≤ (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l,
            ((2 * Real.sqrt (t * (1 - t))) ^ (2 * α) * ‖pauliBilinear P u v‖ ^ (2 * α))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun P _ => hXY_pt P) (by positivity)) (by norm_num)
    _ = (2 : ℝ)⁻¹ * ((2 * Real.sqrt (t * (1 - t))) ^ (2 * α) *
          ((2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l, ‖pauliBilinear P u v‖ ^ (2 * α))) := by
          rw [← Finset.mul_sum]; ring
    _ ≤ (2 : ℝ)⁻¹ * ((2 * Real.sqrt (t * (1 - t))) ^ (2 * α) *
          (pauliNorm (α : ℝ) u ^ α * pauliNorm (α : ℝ) v ^ α)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs' (by positivity))
            (by norm_num)
    _ = (2 * Real.sqrt (A * D)) ^ (2 * α) / 2 := by
          have hAD : (2 * Real.sqrt (A * D)) ^ (2 * α) =
              (2 * Real.sqrt (t * (1 - t))) ^ (2 * α) *
                (pauliNorm (α : ℝ) u ^ α * pauliNorm (α : ℝ) v ^ α) := by
            have h1 : (2 * Real.sqrt (A * D)) ^ (2 * α) = (4 * (A * D)) ^ α := by
              rw [pow_mul, mul_pow, Real.sq_sqrt (mul_nonneg hA_nn hD_nn)]; norm_num
            have h2 : (2 * Real.sqrt (t * (1 - t))) ^ (2 * α) = (4 * (t * (1 - t))) ^ α := by
              rw [pow_mul, mul_pow, Real.sq_sqrt (mul_nonneg ht0 (by linarith))]; norm_num
            rw [h1, h2, ← mul_pow, ← mul_pow]
            congr 1; dsimp only [A, D]; ring
          rw [hAD]; ring

private lemma meas_comb_bound {α : ℕ} (hα : 1 ≤ α) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ((A + D) ^ (2 * α) + (A - D) ^ (2 * α)) / 2 + (2 * Real.sqrt (A * D)) ^ (2 * α) / 2 ≤
      (A + D) ^ (2 * α) := by
  have h1 : (A - D) ^ (2 * α) + (2 * Real.sqrt (A * D)) ^ (2 * α) ≤ (A + D) ^ (2 * α) := by
    have hsq : (A - D) ^ 2 + 4 * (A * D) = (A + D) ^ 2 := by ring
    have h4 : 0 ≤ 4 * (A * D) := mul_nonneg (by norm_num) (mul_nonneg hA hD)
    have hpow2 : ((A - D) ^ 2) ^ α + (4 * (A * D)) ^ α ≤ ((A - D) ^ 2 + 4 * (A * D)) ^ α := by
      have := Real.add_rpow_le_rpow_add (sq_nonneg (A - D)) h4
        (by exact_mod_cast hα : (1 : ℝ) ≤ α)
      simpa using this
    rw [hsq, ← pow_mul, ← pow_mul] at hpow2
    have h2AD : (2 * Real.sqrt (A * D)) ^ (2 * α) = (4 * (A * D)) ^ α := by
      rw [pow_mul, mul_pow, Real.sq_sqrt (mul_nonneg hA hD)]; norm_num
    rw [h2AD]; exact hpow2
  linarith

private lemma meas_IZ_expand {l : ℕ} (α : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (u v : QubitVec l) :
    let ψ : QubitVec (1 + l) :=
      fun x => (Real.sqrt t : ℂ) * vecTensor ket0 u x +
        (Real.sqrt (1 - t) : ℂ) * vecTensor ket1 v x
    (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l,
      (‖pauliBilinear (joinIdx (fun _ : Fin 1 => .I) P) ψ ψ‖ ^ (2 * α) +
       ‖pauliBilinear (joinIdx (fun _ : Fin 1 => .Z) P) ψ ψ‖ ^ (2 * α))) =
      ∑ k ∈ Finset.range (α + 1),
        (Nat.choose (2 * α) (2 * k) : ℝ) *
          ((2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l,
            |t * (pauliBilinear P u u).re| ^ (2 * k) *
              |(1 - t) * (pauliBilinear P v v).re| ^ (2 * α - 2 * k)) := by
  intro ψ
  let xP : PauliString l → ℝ := fun P => t * (pauliBilinear P u u).re
  let yP : PauliString l → ℝ := fun P => (1 - t) * (pauliBilinear P v v).re
  have him0 : ∀ (P : PauliString l) (φ : QubitVec l), (pauliBilinear P φ φ).im = 0 := by
    intro P φ
    have hs := pauliBilinear_self_real P φ
    have him := congrArg Complex.im hs
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hI_val : ∀ P : PauliString l,
      ‖pauliBilinear (joinIdx (fun _ : Fin 1 => .I) P) ψ ψ‖ ^ (2 * α) = (xP P + yP P) ^ (2 * α) := by
    intro P
    rw [meas_bilin_eval ht0 ht1 u v .I P]
    have hk := pauliBilinear_ket01 .I
    rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]
    have hu_re : pauliBilinear P u u = ((pauliBilinear P u u).re : ℂ) :=
      Complex.ext rfl (by simp [him0 P u])
    have hv_re : pauliBilinear P v v = ((pauliBilinear P v v).re : ℂ) :=
      Complex.ext rfl (by simp [him0 P v])
    have heq : (t : ℂ) * 1 * pauliBilinear P u u + ((1 - t : ℝ) : ℂ) * 1 * pauliBilinear P v v +
        ((Real.sqrt t * Real.sqrt (1 - t) : ℝ) : ℂ) * (0 * pauliBilinear P u v + 0 * pauliBilinear P v u) =
        ((xP P + yP P : ℝ) : ℂ) := by
      rw [hu_re, hv_re]; dsimp only [xP, yP]; push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
  have hZ_val : ∀ P : PauliString l,
      ‖pauliBilinear (joinIdx (fun _ : Fin 1 => .Z) P) ψ ψ‖ ^ (2 * α) = (xP P - yP P) ^ (2 * α) := by
    intro P
    rw [meas_bilin_eval ht0 ht1 u v .Z P]
    have hk := pauliBilinear_ket01 .Z
    rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]
    have hu_re : pauliBilinear P u u = ((pauliBilinear P u u).re : ℂ) :=
      Complex.ext rfl (by simp [him0 P u])
    have hv_re : pauliBilinear P v v = ((pauliBilinear P v v).re : ℂ) :=
      Complex.ext rfl (by simp [him0 P v])
    have heq : (t : ℂ) * 1 * pauliBilinear P u u + ((1 - t : ℝ) : ℂ) * (-1) * pauliBilinear P v v +
        ((Real.sqrt t * Real.sqrt (1 - t) : ℝ) : ℂ) * (0 * pauliBilinear P u v + 0 * pauliBilinear P v u) =
        ((xP P - yP P : ℝ) : ℂ) := by
      rw [hu_re, hv_re]; dsimp only [xP, yP]; push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
  simp_rw [hI_val, hZ_val]
  have h1 : ∀ P : PauliString l,
      ((xP P + yP P) ^ (2 * α) + (xP P - yP P) ^ (2 * α)) / 2 =
        ∑ k ∈ Finset.range (α + 1),
          (Nat.choose (2 * α) (2 * k) : ℝ) * |xP P| ^ (2 * k) * |yP P| ^ (2 * α - 2 * k) := by
    intro P
    rw [even_binomial_avg]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : 2 * α - 2 * k = 2 * (α - k) := by omega
    rw [hsub, pow_mul (xP P), ← sq_abs (xP P), ← pow_mul, pow_mul (yP P), ← sq_abs (yP P), ← pow_mul]
  calc
    (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l,
        ((xP P + yP P) ^ (2 * α) + (xP P - yP P) ^ (2 * α)))
        = (2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l,
            (((xP P + yP P) ^ (2 * α) + (xP P - yP P) ^ (2 * α)) / 2) := by
          rw [← Finset.sum_div]; ring
    _ = (2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l, ∑ k ∈ Finset.range (α + 1),
            (Nat.choose (2 * α) (2 * k) : ℝ) * |xP P| ^ (2 * k) * |yP P| ^ (2 * α - 2 * k) := by
          simp_rw [h1]
    _ = ∑ k ∈ Finset.range (α + 1),
          (Nat.choose (2 * α) (2 * k) : ℝ) *
            ((2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l, |xP P| ^ (2 * k) * |yP P| ^ (2 * α - 2 * k)) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => by ring

private lemma meas_norm_scale {l : ℕ} {α : ℕ} (hα : 1 ≤ α) {c : ℝ} (hc : 0 ≤ c) (φ : QubitVec l) :
    ((2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l, |c * (pauliBilinear P φ φ).re| ^ (2 * α)) ^ ((2 * (α : ℝ))⁻¹) =
      c * pauliNorm (α : ℝ) φ := by
  have him0 : ∀ P : PauliString l, (pauliBilinear P φ φ).im = 0 := by
    intro P; have hs := pauliBilinear_self_real P φ
    have him := congrArg Complex.im hs; simp only [Complex.star_def, Complex.conj_im] at him; linarith
  have hterm : ∀ P : PauliString l,
      |c * (pauliBilinear P φ φ).re| ^ (2 * α) = c ^ (2 * α) * ‖pauliBilinear P φ φ‖ ^ (2 * α) := by
    intro P
    have hnorm : ‖pauliBilinear P φ φ‖ = |(pauliBilinear P φ φ).re| := by
      have hre : pauliBilinear P φ φ = ((pauliBilinear P φ φ).re : ℂ) :=
        Complex.ext rfl (by simp [him0 P])
      conv_lhs => rw [hre]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_mul, abs_of_nonneg hc, mul_pow, hnorm]
  have hsum : (2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l, |c * (pauliBilinear P φ φ).re| ^ (2 * α) =
      c ^ (2 * α) * ((2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l, ‖pauliBilinear P φ φ‖ ^ (2 * α)) := by
    simp_rw [hterm, ← Finset.mul_sum]; ring
  rw [hsum, Real.mul_rpow (pow_nonneg hc _) (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun P _ => pow_nonneg (norm_nonneg _) _))]
  have hc_rpow : (c ^ (2 * α)) ^ ((2 * (α : ℝ))⁻¹) = c := by
    rw [← Real.rpow_natCast c, ← Real.rpow_mul hc, Nat.cast_mul, Nat.cast_ofNat,
      mul_inv_cancel₀ (by positivity), Real.rpow_one]
  rw [hc_rpow]; unfold pauliNorm pauliPowerSum; congr 2; congr 1
  refine Finset.sum_congr rfl fun P _ => by rw [← Real.rpow_natCast]; congr 1; push_cast; rfl

/-- Core computational-basis measurement inequality for integer `α ≥ 2`:
for `ψ = √t |0⟩ ⊗ u + √(1 - t) |1⟩ ⊗ v`, `h(ψ) ≤ t h(u) + (1 - t) h(v)`. -/
lemma measurement_pauliNorm_le {l : ℕ} {α : ℕ} (hα : 2 ≤ α) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (u v : QubitVec l) :
    let ψ : QubitVec (1 + l) :=
      fun x => (Real.sqrt t : ℂ) * vecTensor ket0 u x +
        (Real.sqrt (1 - t) : ℂ) * vecTensor ket1 v x
    pauliNorm (α : ℝ) ψ ≤ t * pauliNorm (α : ℝ) u + (1 - t) * pauliNorm (α : ℝ) v := by
  intro ψ
  set A : ℝ := t * pauliNorm (α : ℝ) u
  set D : ℝ := (1 - t) * pauliNorm (α : ℝ) v
  have hA_nn : 0 ≤ A := mul_nonneg ht0 (pauliNorm_nonneg _ _)
  have hD_nn : 0 ≤ D := mul_nonneg (by linarith) (pauliNorm_nonneg _ _)
  suffices hpow : pauliPowerSum (α : ℝ) ψ ≤ (A + D) ^ (2 * α) by
    unfold pauliNorm
    calc
      (pauliPowerSum (α : ℝ) ψ) ^ ((2 * (α : ℝ))⁻¹)
          ≤ ((A + D) ^ (2 * α)) ^ ((2 * (α : ℝ))⁻¹) :=
            Real.rpow_le_rpow (pauliPowerSum_nonneg _ _) hpow (by positivity)
      _ = A + D := by
            rw [← Real.rpow_natCast (A + D), ← Real.rpow_mul (add_nonneg hA_nn hD_nn),
              Nat.cast_mul, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity), Real.rpow_one]
  rw [meas_powerSum_split α ψ]
  have hIZ : (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l,
      (‖pauliBilinear (joinIdx (fun _ : Fin 1 => .I) P) ψ ψ‖ ^ (2 * α) +
       ‖pauliBilinear (joinIdx (fun _ : Fin 1 => .Z) P) ψ ψ‖ ^ (2 * α))) ≤
      ((A + D) ^ (2 * α) + (A - D) ^ (2 * α)) / 2 := by
    rw [meas_IZ_expand α ht0 ht1 u v, even_binomial_avg]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkle : k ≤ α := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hhol := discrete_holder_even hkle (by omega)
      (fun P => |t * (pauliBilinear P u u).re|) (fun P => |(1 - t) * (pauliBilinear P v v).re|)
      (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    have hA_eq := meas_norm_scale (by omega : 1 ≤ α) ht0 u
    have hD_eq := meas_norm_scale (by omega : 1 ≤ α) (by linarith : 0 ≤ 1 - t) v
    have h2l_split : (2 : ℝ)⁻¹ ^ l =
        (((2 : ℝ)⁻¹ ^ l) ^ ((2 * (α : ℝ))⁻¹)) ^ (2 * k) *
        (((2 : ℝ)⁻¹ ^ l) ^ ((2 * (α : ℝ))⁻¹)) ^ (2 * α - 2 * k) := by
      rw [← pow_add, show 2 * k + (2 * α - 2 * k) = 2 * α by omega,
        ← Real.rpow_natCast (((2 : ℝ)⁻¹ ^ l) ^ ((2 * (α : ℝ))⁻¹)),
        ← Real.rpow_mul (by positivity), Nat.cast_mul, Nat.cast_ofNat,
        inv_mul_cancel₀ (by positivity), Real.rpow_one]
    calc
      (2 : ℝ)⁻¹ ^ l * ∑ P, |t * (pauliBilinear P u u).re| ^ (2 * k) *
            |(1 - t) * (pauliBilinear P v v).re| ^ (2 * α - 2 * k)
          ≤ (2 : ℝ)⁻¹ ^ l *
              (((∑ P, |t * (pauliBilinear P u u).re| ^ (2 * α)) ^ ((2 * (α : ℝ))⁻¹)) ^ (2 * k) *
               ((∑ P, |(1 - t) * (pauliBilinear P v v).re| ^ (2 * α)) ^ ((2 * (α : ℝ))⁻¹)) ^ (2 * α - 2 * k)) :=
            mul_le_mul_of_nonneg_left hhol (by positivity)
      _ = A ^ (2 * k) * D ^ (2 * α - 2 * k) := by
            dsimp only [A, D]
            rw [← hA_eq, ← hD_eq,
              Real.mul_rpow (by positivity) (Finset.sum_nonneg fun P _ => pow_nonneg (abs_nonneg _) _),
              Real.mul_rpow (by positivity) (Finset.sum_nonneg fun P _ => pow_nonneg (abs_nonneg _) _),
              mul_pow, mul_pow]
            conv_lhs => rw [h2l_split]
            ring
  have hXY := meas_XY_bound (by omega : 1 ≤ α) ht0 ht1 u v
  have hcomb := meas_comb_bound (by omega : 1 ≤ α) hA_nn hD_nn
  linarith

/-- Strict computational-basis measurement inequality for integer `α ≥ 2`:
when `0 < t < 1` and there exists `Q` with `|⟨u|Q|u⟩| > 0` and `⟨v|Q|v⟩ = 0`,
we have `h(ψ) < t h(u) + (1 - t) h(v)`. -/
lemma measurement_pauliNorm_lt {l : ℕ} {α : ℕ} (hα : 2 ≤ α) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (u v : PureState l) (Q : PauliString l)
    (huQ : 0 < ‖pauliBilinear Q u.vec u.vec‖) (hvQ : ‖pauliBilinear Q v.vec v.vec‖ = 0) :
    let ψ : QubitVec (1 + l) :=
      fun x => (Real.sqrt t : ℂ) * vecTensor ket0 u.vec x +
        (Real.sqrt (1 - t) : ℂ) * vecTensor ket1 v.vec x
    pauliNorm (α : ℝ) ψ < t * pauliNorm (α : ℝ) u.vec + (1 - t) * pauliNorm (α : ℝ) v.vec := by
  intro ψ
  set A : ℝ := t * pauliNorm (α : ℝ) u.vec
  set D : ℝ := (1 - t) * pauliNorm (α : ℝ) v.vec
  have hA_pos : 0 < A := mul_pos ht0 (pauliNorm_pos u)
  have hD_pos : 0 < D := mul_pos (by linarith) (pauliNorm_pos v)
  suffices hpow : pauliPowerSum (α : ℝ) ψ < (A + D) ^ (2 * α) by
    unfold pauliNorm
    calc
      (pauliPowerSum (α : ℝ) ψ) ^ ((2 * (α : ℝ))⁻¹)
          < ((A + D) ^ (2 * α)) ^ ((2 * (α : ℝ))⁻¹) :=
            Real.rpow_lt_rpow (pauliPowerSum_nonneg _ _) hpow (by positivity)
      _ = A + D := by
            rw [← Real.rpow_natCast (A + D), ← Real.rpow_mul (by linarith),
              Nat.cast_mul, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity), Real.rpow_one]
  rw [meas_powerSum_split α ψ]
  have hIZ_lt : (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ l * ∑ P : PauliString l,
      (‖pauliBilinear (joinIdx (fun _ : Fin 1 => .I) P) ψ ψ‖ ^ (2 * α) +
       ‖pauliBilinear (joinIdx (fun _ : Fin 1 => .Z) P) ψ ψ‖ ^ (2 * α))) <
      ((A + D) ^ (2 * α) + (A - D) ^ (2 * α)) / 2 := by
    rw [meas_IZ_expand α (le_of_lt ht0) (le_of_lt ht1) u.vec v.vec, even_binomial_avg]
    have hA_eq := meas_norm_scale (by omega : 1 ≤ α) (le_of_lt ht0) u.vec
    have hD_eq := meas_norm_scale (by omega : 1 ≤ α) (by linarith : 0 ≤ 1 - t) v.vec
    have h2l_split : ∀ k ≤ α, (2 : ℝ)⁻¹ ^ l =
        (((2 : ℝ)⁻¹ ^ l) ^ ((2 * (α : ℝ))⁻¹)) ^ (2 * k) *
        (((2 : ℝ)⁻¹ ^ l) ^ ((2 * (α : ℝ))⁻¹)) ^ (2 * α - 2 * k) := fun k hk => by
      rw [← pow_add, show 2 * k + (2 * α - 2 * k) = 2 * α by omega,
        ← Real.rpow_natCast (((2 : ℝ)⁻¹ ^ l) ^ ((2 * (α : ℝ))⁻¹)),
        ← Real.rpow_mul (by positivity), Nat.cast_mul, Nat.cast_ofNat,
        inv_mul_cancel₀ (by positivity), Real.rpow_one]
    refine Finset.sum_lt_sum (fun k hk => ?_) ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    · have hkle : k ≤ α := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hhol := discrete_holder_even hkle (by omega)
        (fun P => |t * (pauliBilinear P u.vec u.vec).re|)
        (fun P => |(1 - t) * (pauliBilinear P v.vec v.vec).re|)
        (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
      calc
        (2 : ℝ)⁻¹ ^ l * ∑ P, |t * (pauliBilinear P u.vec u.vec).re| ^ (2 * k) *
              |(1 - t) * (pauliBilinear P v.vec v.vec).re| ^ (2 * α - 2 * k)
            ≤ (2 : ℝ)⁻¹ ^ l *
                (((∑ P, |t * (pauliBilinear P u.vec u.vec).re| ^ (2 * α)) ^ ((2 * (α : ℝ))⁻¹)) ^ (2 * k) *
                 ((∑ P, |(1 - t) * (pauliBilinear P v.vec v.vec).re| ^ (2 * α)) ^ ((2 * (α : ℝ))⁻¹)) ^ (2 * α - 2 * k)) :=
              mul_le_mul_of_nonneg_left hhol (by positivity)
        _ = A ^ (2 * k) * D ^ (2 * α - 2 * k) := by
              dsimp only [A, D]
              rw [← hA_eq, ← hD_eq,
                Real.mul_rpow (by positivity) (Finset.sum_nonneg fun P _ => pow_nonneg (abs_nonneg _) _),
                Real.mul_rpow (by positivity) (Finset.sum_nonneg fun P _ => pow_nonneg (abs_nonneg _) _),
                mul_pow, mul_pow]
              conv_lhs => rw [h2l_split k hkle]
              ring
    · rw [mul_assoc]
      have hch_pos : (0 : ℝ) < (Nat.choose (2 * α) 2 : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      refine mul_lt_mul_of_pos_left ?_ hch_pos
      have hnorm_eq : ∀ (P : PauliString l) (φ : QubitVec l),
          ‖pauliBilinear P φ φ‖ = |(pauliBilinear P φ φ).re| := by
        intro P φ
        have hs := pauliBilinear_self_real P φ
        have him := congrArg Complex.im hs
        simp only [Complex.star_def, Complex.conj_im] at him
        have hre : pauliBilinear P φ φ = ((pauliBilinear P φ φ).re : ℂ) :=
          Complex.ext rfl (by simp; linarith)
        conv_lhs => rw [hre]
        rw [Complex.norm_real, Real.norm_eq_abs]
      have hy_pos : 0 < ∑ P : PauliString l, |(1 - t) * (pauliBilinear P v.vec v.vec).re| ^ (2 * α) := by
        have hI : 0 < |(1 - t) * (pauliBilinear (pauliId l) v.vec v.vec).re| := by
          rw [pauliBilinear_id, qInner_self, v.normSq_eq_one, Complex.ofReal_one, Complex.one_re,
            mul_one, abs_of_pos (by linarith)]
          linarith
        exact lt_of_lt_of_le (pow_pos hI (2 * α))
          (Finset.single_le_sum (f := fun P => |(1 - t) * (pauliBilinear P v.vec v.vec).re| ^ (2 * α))
            (fun P _ => pow_nonneg (abs_nonneg _) _) (Finset.mem_univ (pauliId l)))
      have hxQ_pos : 0 < |t * (pauliBilinear Q u.vec u.vec).re| := by
        rw [abs_mul, abs_of_pos ht0, ← hnorm_eq Q u.vec]; exact mul_pos ht0 huQ
      have hyQ_zero : |(1 - t) * (pauliBilinear Q v.vec v.vec).re| = 0 := by
        rw [abs_mul, ← hnorm_eq Q v.vec, hvQ, mul_zero]
      have hhol_lt := discrete_holder_even_strict hα
        (fun P => |t * (pauliBilinear P u.vec u.vec).re|)
        (fun P => |(1 - t) * (pauliBilinear P v.vec v.vec).re|)
        (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) hy_pos Q hxQ_pos hyQ_zero
      calc
        (2 : ℝ)⁻¹ ^ l * ∑ P, |t * (pauliBilinear P u.vec u.vec).re| ^ 2 *
              |(1 - t) * (pauliBilinear P v.vec v.vec).re| ^ (2 * α - 2)
            < (2 : ℝ)⁻¹ ^ l *
                (((∑ P, |t * (pauliBilinear P u.vec u.vec).re| ^ (2 * α)) ^ ((2 * (α : ℝ))⁻¹)) ^ 2 *
                 ((∑ P, |(1 - t) * (pauliBilinear P v.vec v.vec).re| ^ (2 * α)) ^ ((2 * (α : ℝ))⁻¹)) ^ (2 * α - 2)) :=
              mul_lt_mul_of_pos_left hhol_lt (by positivity)
        _ = A ^ 2 * D ^ (2 * α - 2) := by
              dsimp only [A, D]
              rw [← hA_eq, ← hD_eq,
                Real.mul_rpow (by positivity) (Finset.sum_nonneg fun P _ => pow_nonneg (abs_nonneg _) _),
                Real.mul_rpow (by positivity) (Finset.sum_nonneg fun P _ => pow_nonneg (abs_nonneg _) _),
                mul_pow, mul_pow]
              conv_lhs => rw [h2l_split 1 (by omega)]
              ring
  have hXY := meas_XY_bound (by omega : 1 ≤ α) (le_of_lt ht0) (le_of_lt ht1) u.vec v.vec
  have hcomb := meas_comb_bound (by omega : 1 ≤ α) (le_of_lt hA_pos) (le_of_lt hD_pos)
  linarith

/-! ### Clifford unitaries, stabilizer ancillas, and stabilizer instruments -/

/-- A unitary matrix `U` on `n` qubits is Clifford if conjugation permutes Pauli strings
up to a sign `±1`. -/
def IsClifford {n : ℕ} (U : QubitMat n) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
  ∀ P : PauliString n, ∃ (Q : PauliString n) (s : ℝ),
    (s = 1 ∨ s = -1) ∧ Uᴴ * pauliMat P * U = (s : ℂ) • pauliMat Q

lemma IsClifford.apply_normSq {n : ℕ} {U : QubitMat n} (hU : IsClifford U) (ψ : QubitVec n) :
    qNormSq (U.mulVec ψ) = qNormSq ψ := by
  have hinner : qInner (U.mulVec ψ) (U.mulVec ψ) = qInner ψ ψ := by
    calc
      star (U.mulVec ψ) ⬝ᵥ U.mulVec ψ
          = (star ψ ᵥ* Uᴴ) ⬝ᵥ U.mulVec ψ := by rw [Matrix.star_mulVec]
      _ = star ψ ⬝ᵥ (Uᴴ * U).mulVec ψ := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
      _ = star ψ ⬝ᵥ ψ := by rw [hU.1, Matrix.one_mulVec]
  rw [qInner_self, qInner_self] at hinner
  exact Complex.ofReal_inj.mp hinner

/-- Apply a Clifford unitary to a density matrix: `ρ ↦ U ρ U†`. -/
def cliffordDM {n : ℕ} (U : QubitMat n) (hU : IsClifford U) (ρ : DensityMatrix n) :
    DensityMatrix n where
  mat := U * ρ.mat * Uᴴ
  posSemidef := by
    have h := ρ.posSemidef.mul_mul_conjTranspose_same U
    simpa [Matrix.mul_assoc] using h
  trace_eq_one := by
    rw [Matrix.trace_mul_cycle, hU.1, Matrix.one_mul, ρ.trace_eq_one]

lemma IsClifford.pauli_inj {n : ℕ} {U : QubitMat n} (hU : IsClifford U)
    (f : PauliString n → PauliString n) (s : PauliString n → ℝ)
    (hs : ∀ P, s P = 1 ∨ s P = -1)
    (hconj : ∀ P, Uᴴ * pauliMat P * U = (s P : ℂ) • pauliMat (f P)) :
    Function.Injective f := by
  intro P₁ P₂ hfeq
  have hmul : (Uᴴ * pauliMat P₁ * U) * (Uᴴ * pauliMat P₂ * U) =
      Uᴴ * (pauliMat P₁ * pauliMat P₂) * U := by
    calc
      (Uᴴ * pauliMat P₁ * U) * (Uᴴ * pauliMat P₂ * U)
          = Uᴴ * pauliMat P₁ * (U * Uᴴ) * pauliMat P₂ * U := by simp [Matrix.mul_assoc]
      _ = Uᴴ * (pauliMat P₁ * pauliMat P₂) * U := by rw [hU.2.1]; simp [Matrix.mul_assoc]
  have ht := congrArg Matrix.trace hmul
  have ht_rhs : (Uᴴ * (pauliMat P₁ * pauliMat P₂) * U).trace = (pauliMat P₁ * pauliMat P₂).trace := by
    rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hU.2.1, Matrix.one_mul]
  rw [ht_rhs, hconj P₁, hconj P₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hfeq, pauliMat_trace_mul,
    pauliMat_trace_mul, if_pos rfl] at ht
  by_contra hne
  rw [if_neg hne] at ht
  have hs1 : (s P₁ : ℂ) ≠ 0 := by rcases hs P₁ with h | h <;> simp [h]
  have hs2 : (s P₂ : ℂ) ≠ 0 := by rcases hs P₂ with h | h <;> simp [h]
  exact mul_ne_zero (mul_ne_zero hs1 hs2) (pow_ne_zero n (by norm_num)) ht

lemma IsClifford.pauliNorm_eq {n : ℕ} {U : QubitMat n} (hU : IsClifford U) (α : ℝ)
    (ψ : QubitVec n) : pauliNorm α (U.mulVec ψ) = pauliNorm α ψ := by
  suffices hsum : ∑ P : PauliString n, ‖pauliBilinear P (U.mulVec ψ) (U.mulVec ψ)‖ ^ (2 * α) =
      ∑ Q : PauliString n, ‖pauliBilinear Q ψ ψ‖ ^ (2 * α) by
    unfold pauliNorm pauliPowerSum; rw [hsum]
  choose f s hs hconj using hU.2.2
  have hf_inj := hU.pauli_inj f s hs hconj
  let ef : PauliString n ≃ PauliString n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine Fintype.sum_equiv ef
    (fun P => ‖pauliBilinear P (U.mulVec ψ) (U.mulVec ψ)‖ ^ (2 * α))
    (fun Q => ‖pauliBilinear Q ψ ψ‖ ^ (2 * α))
    (fun P => ?_)
  have hbil : pauliBilinear P (U.mulVec ψ) (U.mulVec ψ) = (s P : ℂ) * pauliBilinear (f P) ψ ψ := by
    have h1 : pauliBilinear P (U.mulVec ψ) (U.mulVec ψ) =
        star ψ ⬝ᵥ (Uᴴ * pauliMat P * U).mulVec ψ := by
      calc
        pauliBilinear P (U.mulVec ψ) (U.mulVec ψ)
            = star (U.mulVec ψ) ⬝ᵥ (pauliMat P).mulVec (U.mulVec ψ) := by
              simp only [pauliBilinear, dotProduct, Pi.star_apply, Matrix.mulVec, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        _ = (star ψ ᵥ* Uᴴ) ⬝ᵥ (pauliMat P * U).mulVec ψ := by
              rw [Matrix.star_mulVec, Matrix.mulVec_mulVec]
        _ = star ψ ⬝ᵥ (Uᴴ * pauliMat P * U).mulVec ψ := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
                Matrix.mul_assoc]
    rw [h1, hconj P, Matrix.smul_mulVec]
    simp only [dotProduct, Pi.smul_apply, Pi.star_apply, smul_eq_mul, pauliBilinear,
      Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hbil, norm_mul]
  have hs_norm : ‖(s P : ℂ)‖ = 1 := by rcases hs P with h | h <;> simp [h]
  rw [hs_norm, one_mul]; rfl

lemma roofG_clifford {α : ℝ} (hα : 1 < α) {n : ℕ} {U : QubitMat n} (hU : IsClifford U)
    (ρ : DensityMatrix n) : roofG α (cliffordDM U hU ρ) = roofG α ρ := by
  have hUinv : IsClifford Uᴴ := by
    refine ⟨by simpa using hU.2.1, by simpa using hU.1, fun P => ?_⟩
    choose f s hs hconj using hU.2.2
    have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp (hU.pauli_inj f s hs hconj)
    rcases hf_surj P with ⟨Q, hQ⟩
    refine ⟨Q, s Q, hs Q, ?_⟩
    have h := hconj Q
    rw [hQ] at h
    have hs2 : (s Q : ℂ) * (s Q : ℂ) = 1 := by rcases hs Q with h' | h' <;> simp [h']
    calc
      Uᴴᴴ * pauliMat P * Uᴴ = U * pauliMat P * Uᴴ := by rw [Matrix.conjTranspose_conjTranspose]
      _ = (s Q : ℂ) • (U * ((s Q : ℂ) • pauliMat P) * Uᴴ) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hs2, one_smul]
      _ = (s Q : ℂ) • (U * (Uᴴ * pauliMat Q * U) * Uᴴ) := by rw [h]
      _ = (s Q : ℂ) • ((U * Uᴴ) * pauliMat Q * (U * Uᴴ)) := by simp [Matrix.mul_assoc]
      _ = (s Q : ℂ) • pauliMat Q := by rw [hU.2.1, Matrix.one_mul, Matrix.mul_one]
  have hle : ∀ (V : QubitMat n) (hV : IsClifford V) (σ : DensityMatrix n),
      roofG α σ ≤ roofG α (cliffordDM V hV σ) := by
    intro V hV σ
    refine csSup_le (roofGSet_nonempty α σ) ?_
    rintro v ⟨E, rfl⟩
    let E' : PureEnsemble (cliffordDM V hV σ) :=
      { card := E.card
        prob := E.prob
        state := fun i => ⟨V.mulVec (E.state i).vec, by rw [hV.apply_normSq, (E.state i).normSq_eq_one]⟩
        prob_nonneg := E.prob_nonneg
        sum_prob := E.sum_prob
        decomp := by
          have hproj : ∀ ψ : QubitVec n, proj (V.mulVec ψ) = V * proj ψ * Vᴴ := by
            intro ψ; ext x y
            simp only [proj, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
              Matrix.conjTranspose_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          have h1 : ∀ i, (E.prob i : ℂ) • (V * proj (E.state i).vec * Vᴴ) =
              V * ((E.prob i : ℂ) • proj (E.state i).vec) * Vᴴ := fun i => by
            rw [Matrix.mul_smul, Matrix.smul_mul]
          simp_rw [hproj, h1, ← Finset.sum_mul, ← Finset.mul_sum, E.decomp]
          rfl }
    have hval : ∑ i, E.prob i * pauliNorm α (E.state i).vec =
        ∑ i, E'.prob i * pauliNorm α (E'.state i).vec :=
      Finset.sum_congr rfl fun i _ => by dsimp only [E']; rw [hV.pauliNorm_eq]
    rw [hval]
    exact le_roofG_of_ensemble hα E'
  apply le_antisymm
  · have hback : cliffordDM Uᴴ hUinv (cliffordDM U hU ρ) = ρ := by
      apply DensityMatrix.ext
      change Uᴴ * (U * ρ.mat * Uᴴ) * Uᴴᴴ = ρ.mat
      simp only [Matrix.conjTranspose_conjTranspose]
      calc
        Uᴴ * (U * ρ.mat * Uᴴ) * U = (Uᴴ * U) * ρ.mat * (Uᴴ * U) := by simp [Matrix.mul_assoc]
        _ = ρ.mat := by rw [hU.1, Matrix.one_mul, Matrix.mul_one]
    have h := hle Uᴴ hUinv (cliffordDM U hU ρ)
    rwa [hback] at h
  · exact hle U hU ρ

/-- Pure stabilizer state `|0⟩^{⊗ k}` on `k` qubits. -/
def pureZero (k : ℕ) : PureState k where
  vec := fun x => if x = fun _ => false then 1 else 0
  normSq_eq_one := by
    unfold qNormSq
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma pauliNorm_pureZero (α : ℝ) (hα : 0 < α) (k : ℕ) :
    pauliNorm α (pureZero k).vec = 1 := by
  have hbil : ∀ P : PauliString k,
      pauliBilinear P (pureZero k).vec (pureZero k).vec =
        if ∀ i, P i = .I ∨ P i = .Z then 1 else 0 := by
    intro P
    unfold pauliBilinear pureZero
    rw [Finset.sum_eq_single (fun _ => false)]
    · rw [Finset.sum_eq_single (fun _ => false)]
      · simp only [↓reduceIte, star_one, one_mul, mul_one, pauliMat, Matrix.of_apply]
        by_cases hall : ∀ i, P i = .I ∨ P i = .Z
        · rw [if_pos hall]
          refine Finset.prod_eq_one fun i _ => ?_
          rcases hall i with h | h <;> simp [h, pauli1Mat]
        · rw [if_neg hall]
          push Not at hall
          rcases hall with ⟨i, hiI, hiZ⟩
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          cases hP : P i <;> simp_all [pauli1Mat]
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum : pauliPowerSum α (pureZero k).vec = 1 := by
    unfold pauliPowerSum
    simp_rw [hbil]
    have hterm : ∀ P : PauliString k,
        ‖(if ∀ i, P i = .I ∨ P i = .Z then (1 : ℂ) else 0)‖ ^ (2 * α) =
          if ∀ i, P i = .I ∨ P i = .Z then (1 : ℝ) else 0 := by
      intro P; split_ifs <;> simp [Real.zero_rpow (by linarith : 2 * α ≠ 0)]
    simp_rw [hterm]
    have hcard : ∑ P : PauliString k, (if ∀ i, P i = .I ∨ P i = .Z then (1 : ℝ) else 0) = (2 : ℝ) ^ k := by
      have h1 : ∑ p : Pauli1, (if p = .I ∨ p = .Z then (1 : ℝ) else 0) = 2 := by
        have hu : (Finset.univ : Finset Pauli1) = {.I, .X, .Y, .Z} := rfl
        rw [hu]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
          or_self, not_false_eq_true, Finset.sum_singleton, true_or, or_true, ↓reduceIte]
        norm_num
      have hprod : (2 : ℝ) ^ k = ∏ _i : Fin k, ∑ p : Pauli1, (if p = .I ∨ p = .Z then (1 : ℝ) else 0) := by
        simp [h1]
      rw [hprod, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      by_cases hall : ∀ i, P i = .I ∨ P i = .Z
      · rw [if_pos hall]; exact (Finset.prod_eq_one fun i _ => if_pos (hall i)).symm
      · rw [if_neg hall]
        have hex : ∃ i, ¬(P i = .I ∨ P i = .Z) := by
          by_contra hno; apply hall; intro i; by_contra hi; exact hno ⟨i, hi⟩
        rcases hex with ⟨i, hi⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
    rw [hcard, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  unfold pauliNorm
  rw [hsum, Real.one_rpow]

lemma roofG_ancilla {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) (k : ℕ) :
    roofG α (dmTensor ρ (pureZero k).toDensityMatrix) = roofG α ρ := by
  apply le_antisymm
  · refine csSup_le (roofGSet_nonempty α _) ?_
    rintro v ⟨E, rfl⟩
    have hfac : ∀ i : Fin E.card, E.prob i > 0 →
        ∃ φ : PureState n, (E.state i).vec = vecTensor φ.vec (pureZero k).vec := by
      intro i hi
      have hzero : ∀ x : QubitIdx n, ∀ y : QubitIdx k, y ≠ (fun _ => false) →
          (E.state i).vec (joinIdx x y) = 0 := by
        intro x y hy
        have hdiag := congrFun (congrFun E.decomp (joinIdx x y)) (joinIdx x y)
        simp only [dmTensor, matTensor, PureState.toDensityMatrix, proj, pureZero, Matrix.of_apply,
          splitIdx, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hdiag
        have hy0 : (fun j : Fin k => joinIdx x y (Fin.natAdd n j)) = y := funext fun j => by
          simp [joinIdx]
        rw [hy0, if_neg hy] at hdiag
        simp only [zero_mul, mul_zero] at hdiag
        have hre := congrArg Complex.re hdiag
        simp only [Complex.re_sum, Complex.zero_re] at hre
        have hterm_re : ∀ m : Fin E.card,
            ((E.prob m : ℂ) * ((E.state m).vec (joinIdx x y) * star ((E.state m).vec (joinIdx x y)))).re =
              E.prob m * Complex.normSq ((E.state m).vec (joinIdx x y)) := fun m => by
          rw [complex_mul_star]; norm_cast
        simp_rw [hterm_re] at hre
        have hi0 : E.prob i * Complex.normSq ((E.state i).vec (joinIdx x y)) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun m _ =>
            mul_nonneg (E.prob_nonneg m) (Complex.normSq_nonneg _)).mp hre i (Finset.mem_univ i)
        rcases mul_eq_zero.mp hi0 with hp | hns
        · linarith
        · exact Complex.normSq_eq_zero.mp hns
      let φv : QubitVec n := fun x => (E.state i).vec (joinIdx x (fun _ => false))
      have hvec : (E.state i).vec = vecTensor φv (pureZero k).vec := by
        funext z
        have hz : z = joinIdx (splitIdx z).1 (splitIdx z).2 := ((splitEquiv n k Bool).left_inv z).symm
        conv_lhs => rw [hz]
        dsimp only [vecTensor, φv, pureZero]
        by_cases h2 : (splitIdx z).2 = fun _ => false
        · rw [h2, if_pos rfl, mul_one]
        · rw [if_neg h2, mul_zero, hzero _ _ h2]
      have hnorm : qNormSq φv = 1 := by
        have h := (E.state i).normSq_eq_one
        rw [hvec, qNormSq_vecTensor, (pureZero k).normSq_eq_one, mul_one] at h
        exact h
      exact ⟨⟨φv, hnorm⟩, hvec⟩
    let φs : Fin E.card → PureState n := fun i =>
      if hi : E.prob i > 0 then (hfac i hi).choose else pureZero n
    have hφs_eq : ∀ i, E.prob i > 0 → (E.state i).vec = vecTensor (φs i).vec (pureZero k).vec := by
      intro i hi; dsimp only [φs]; rw [dif_pos hi]; exact (hfac i hi).choose_spec
    let E' : PureEnsemble ρ :=
      { card := E.card
        prob := E.prob
        state := φs
        prob_nonneg := E.prob_nonneg
        sum_prob := E.sum_prob
        decomp := by
          ext x y
          have h := congrFun (congrFun E.decomp (joinIdx x (fun _ => false))) (joinIdx y (fun _ => false))
          simp only [dmTensor, matTensor, PureState.toDensityMatrix, proj, pureZero, Matrix.of_apply,
            splitIdx, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
          have hx0 : (fun i : Fin n => joinIdx x (fun _ : Fin k => false) (Fin.castAdd k i)) = x :=
            funext fun i => by simp [joinIdx]
          have hy0 : (fun i : Fin n => joinIdx y (fun _ : Fin k => false) (Fin.castAdd k i)) = y :=
            funext fun i => by simp [joinIdx]
          have h00 : (fun j : Fin k => joinIdx x (fun _ : Fin k => false) (Fin.natAdd n j)) = fun _ => false :=
            funext fun j => by simp [joinIdx]
          have h01 : (fun j : Fin k => joinIdx y (fun _ : Fin k => false) (Fin.natAdd n j)) = fun _ => false :=
            funext fun j => by simp [joinIdx]
          rw [hx0, hy0, h00, h01, if_pos rfl, star_one, mul_one, mul_one] at h
          rw [← h]
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, proj, Matrix.of_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : E.prob i > 0
          · rw [hφs_eq i hi]
            simp only [vecTensor, pureZero, splitIdx, hx0, hy0, h00, h01, ↓reduceIte, mul_one]
          · have hp0 : E.prob i = 0 := le_antisymm (not_lt.mp hi) (E.prob_nonneg i)
            simp [hp0] }
    have hval : ∑ i, E.prob i * pauliNorm α (E.state i).vec =
        ∑ i, E'.prob i * pauliNorm α (E'.state i).vec := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : E.prob i > 0
      · rw [hφs_eq i hi, pauliNorm_vecTensor, pauliNorm_pureZero α (by linarith) k, mul_one]
      · have hp0 : E.prob i = 0 := le_antisymm (not_lt.mp hi) (E.prob_nonneg i)
        simp [E', hp0]
    rw [hval]
    exact le_roofG_of_ensemble hα E'
  · have h := roofG_tensor_ge hα ρ (pureZero k).toDensityMatrix
    have h0 : 1 ≤ roofG α (pureZero k).toDensityMatrix := by
      have := le_roofG_of_ensemble hα (pureZero k).singletonEnsemble
      change ∑ _i : Fin 1, 1 * pauliNorm α (pureZero k).vec ≤ _ at this
      simpa [pauliNorm_pureZero α (by linarith) k] using this
    nlinarith [roofG_pos hα ρ]

/-- Concavity of `G(ρ)`: for any convex combination `ρ = ∑ w_i ρ_i`, `∑ w_i G(ρ_i) ≤ G(ρ)`. -/
lemma roofG_concave {α : ℝ} (hα : 1 < α) {n m : ℕ} (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (ρs : Fin m → DensityMatrix n)
    (ρ : DensityMatrix n) (hdecomp : ∑ i, (w i : ℂ) • (ρs i).mat = ρ.mat) :
    ∑ i, w i * roofG α (ρs i) ≤ roofG α ρ := by
  suffices hε : ∀ ε > 0, ∑ i, w i * roofG α (ρs i) - ε ≤ roofG α ρ by
    by_contra hlt; push Not at hlt
    have := hε ((∑ i, w i * roofG α (ρs i) - roofG α ρ) / 2) (by linarith)
    linarith
  intro ε hε
  have hex : ∀ i : Fin m, ∃ E : PureEnsemble (ρs i),
      roofG α (ρs i) - ε ≤ ∑ j, E.prob j * pauliNorm α (E.state j).vec := by
    intro i
    have hlt : roofG α (ρs i) - ε < roofG α (ρs i) := by linarith
    rcases exists_lt_of_lt_csSup (roofGSet_nonempty α (ρs i)) hlt with ⟨v, ⟨E, rfl⟩, hv⟩
    exact ⟨E, le_of_lt hv⟩
  choose Es hEs using hex
  let ι := Σ i : Fin m, Fin (Es i).card
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let E_all : PureEnsemble ρ :=
    { card := Fintype.card ι
      prob := fun k => w (e.symm k).1 * (Es (e.symm k).1).prob (e.symm k).2
      state := fun k => (Es (e.symm k).1).state (e.symm k).2
      prob_nonneg := fun k => mul_nonneg (hw _) ((Es _).prob_nonneg _)
      sum_prob := by
        have h := Fintype.sum_equiv e.symm
          (fun k => w (e.symm k).1 * (Es (e.symm k).1).prob (e.symm k).2)
          (fun p : ι => w p.1 * (Es p.1).prob p.2) (fun _ => rfl)
        rw [h, Fintype.sum_sigma]
        simp_rw [← Finset.mul_sum, (Es _).sum_prob, mul_one, hw1]
      decomp := by
        have h := Fintype.sum_equiv e.symm
          (fun k => ((w (e.symm k).1 * (Es (e.symm k).1).prob (e.symm k).2 : ℝ) : ℂ) •
            proj ((Es (e.symm k).1).state (e.symm k).2).vec)
          (fun p : ι => ((w p.1 * (Es p.1).prob p.2 : ℝ) : ℂ) •
            proj ((Es p.1).state p.2).vec) (fun _ => rfl)
        rw [h, Fintype.sum_sigma]
        simp_rw [Complex.ofReal_mul, mul_smul, ← Finset.smul_sum, (Es _).decomp, hdecomp] }
  have havg : ∑ k, E_all.prob k * pauliNorm α (E_all.state k).vec =
      ∑ i, w i * ∑ j, (Es i).prob j * pauliNorm α ((Es i).state j).vec := by
    have h := Fintype.sum_equiv e.symm
      (fun k => w (e.symm k).1 * (Es (e.symm k).1).prob (e.symm k).2 *
        pauliNorm α ((Es (e.symm k).1).state (e.symm k).2).vec)
      (fun p : ι => w p.1 * (Es p.1).prob p.2 * pauliNorm α ((Es p.1).state p.2).vec)
      (fun _ => rfl)
    trans ∑ p : ι, w p.1 * (Es p.1).prob p.2 * pauliNorm α ((Es p.1).state p.2).vec
    · exact h
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
  calc
    ∑ i, w i * roofG α (ρs i) - ε
        = ∑ i, w i * (roofG α (ρs i) - ε) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ i, w i * ∑ j, (Es i).prob j * pauliNorm α ((Es i).state j).vec :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hEs i) (hw i)
    _ = ∑ k, E_all.prob k * pauliNorm α (E_all.state k).vec := havg.symm
    _ ≤ roofG α ρ := le_roofG_of_ensemble hα E_all

/-- Computational-basis measurement of the first qubit on a density matrix `ρ : DensityMatrix (1 + l)`. -/
noncomputable def measFirstOutcome {l : ℕ} (ρ : DensityMatrix (1 + l)) (b : Bool) :
    ℝ × DensityMatrix l :=
  let block : QubitMat l := Matrix.of fun x y =>
    ρ.mat (joinIdx (fun _ => b) x) (joinIdx (fun _ => b) y)
  let t : ℝ := block.trace.re
  if ht : 0 < t then
    (t, {
      mat := ((t⁻¹ : ℝ) : ℂ) • block
      posSemidef := by
        have hsub : block.PosSemidef := by
          have h := ρ.posSemidef.submatrix (fun x : QubitIdx l => joinIdx (fun _ : Fin 1 => b) x)
          convert h using 1; ext x y; rfl
        exact hsub.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (le_of_lt ht)))
      trace_eq_one := by
        have hsub : block.PosSemidef := by
          have h := ρ.posSemidef.submatrix (fun x : QubitIdx l => joinIdx (fun _ : Fin 1 => b) x)
          convert h using 1; ext x y; rfl
        have htr_re : block.trace = (t : ℂ) := by
          have hH := hsub.isHermitian
          apply Complex.ext
          · rfl
          · simp only [Complex.ofReal_im, Matrix.trace, Matrix.diag, Complex.im_sum]
            refine Finset.sum_eq_zero fun x _ => ?_
            have hx := congrFun (congrFun hH x) x
            simp only [Matrix.conjTranspose_apply, Complex.star_def] at hx
            have him := congrArg Complex.im hx
            simp only [Complex.conj_im] at him
            linarith
        rw [Matrix.trace_smul, smul_eq_mul, htr_re, Complex.ofReal_inv,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht))]
    })
  else
    (0, (pureZero l).toDensityMatrix)

lemma measFirstOutcome_prob_nonneg {l : ℕ} (ρ : DensityMatrix (1 + l)) (b : Bool) :
    0 ≤ (measFirstOutcome ρ b).1 := by
  unfold measFirstOutcome; dsimp only
  split_ifs with ht
  · exact le_of_lt ht
  · exact le_refl 0

lemma measFirstOutcome_sum_prob {l : ℕ} (ρ : DensityMatrix (1 + l)) :
    (measFirstOutcome ρ false).1 + (measFirstOutcome ρ true).1 = 1 := by
  have hblock_nn : ∀ b : Bool,
      0 ≤ (Matrix.of fun x y : QubitIdx l =>
        ρ.mat (joinIdx (fun _ => b) x) (joinIdx (fun _ => b) y)).trace.re := by
    intro b
    have hsub : (Matrix.of fun x y : QubitIdx l =>
        ρ.mat (joinIdx (fun _ => b) x) (joinIdx (fun _ => b) y)).PosSemidef := by
      have h := ρ.posSemidef.submatrix (fun x : QubitIdx l => joinIdx (fun _ : Fin 1 => b) x)
      convert h using 1; ext x y; rfl
    exact (Complex.le_def.mp hsub.trace_nonneg).1
  have hsum_tr :
      (Matrix.of fun x y : QubitIdx l =>
        ρ.mat (joinIdx (fun _ => false) x) (joinIdx (fun _ => false) y)).trace +
      (Matrix.of fun x y : QubitIdx l =>
        ρ.mat (joinIdx (fun _ => true) x) (joinIdx (fun _ => true) y)).trace = 1 := by
    rw [← ρ.trace_eq_one]
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
    rw [sum_split_one (fun z => ρ.mat z z), Fintype.sum_bool]
    ring
  have hsum_re :
      (Matrix.of fun x y : QubitIdx l =>
        ρ.mat (joinIdx (fun _ => false) x) (joinIdx (fun _ => false) y)).trace.re +
      (Matrix.of fun x y : QubitIdx l =>
        ρ.mat (joinIdx (fun _ => true) x) (joinIdx (fun _ => true) y)).trace.re = 1 := by
    have := congrArg Complex.re hsum_tr
    simpa using this
  unfold measFirstOutcome; dsimp only
  have hnn0 := hblock_nn false
  have hnn1 := hblock_nn true
  split_ifs with h0 h1 h1 <;> linarith

lemma roofG_measFirst_le {l : ℕ} {α : ℕ} (hα : 2 ≤ α) (ρ : DensityMatrix (1 + l)) :
    roofG (α : ℝ) ρ ≤
      (measFirstOutcome ρ false).1 * roofG (α : ℝ) (measFirstOutcome ρ false).2 +
      (measFirstOutcome ρ true).1 * roofG (α : ℝ) (measFirstOutcome ρ true).2 := by
  have hα_gt : (1 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 1 < α)
  refine csSup_le (roofGSet_nonempty (α : ℝ) ρ) ?_
  rintro v ⟨E, rfl⟩
  let uRaw : Fin E.card → QubitVec l := fun i x => (E.state i).vec (joinIdx (fun _ => false) x)
  let vRaw : Fin E.card → QubitVec l := fun i x => (E.state i).vec (joinIdx (fun _ => true) x)
  let s : Fin E.card → ℝ := fun i => qNormSq (uRaw i)
  have hs_sum : ∀ i, qNormSq (uRaw i) + qNormSq (vRaw i) = 1 := by
    intro i
    rw [← (E.state i).normSq_eq_one]
    unfold qNormSq
    rw [sum_split_one (fun z => Complex.normSq ((E.state i).vec z)), Fintype.sum_bool]
    dsimp only [uRaw, vRaw]; ring
  let uNorm : Fin E.card → PureState l := fun i =>
    if h : 0 < s i then
      ⟨fun x => (((Real.sqrt (s i))⁻¹ : ℝ) : ℂ) * uRaw i x, by
        unfold qNormSq
        simp_rw [Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
        change (Real.sqrt (s i))⁻¹ * (Real.sqrt (s i))⁻¹ * s i = 1
        have hsq : Real.sqrt (s i) ^ 2 = s i := Real.sq_sqrt (le_of_lt h)
        have hne : Real.sqrt (s i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h)
        field_simp [hne]; exact hsq.symm⟩
    else pureZero l
  let vNorm : Fin E.card → PureState l := fun i =>
    if h : 0 < 1 - s i then
      ⟨fun x => (((Real.sqrt (1 - s i))⁻¹ : ℝ) : ℂ) * vRaw i x, by
        unfold qNormSq
        simp_rw [Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
        have hv : qNormSq (vRaw i) = 1 - s i := by linarith [hs_sum i]
        change (Real.sqrt (1 - s i))⁻¹ * (Real.sqrt (1 - s i))⁻¹ * qNormSq (vRaw i) = 1
        rw [hv]
        have hsq : Real.sqrt (1 - s i) ^ 2 = 1 - s i := Real.sq_sqrt (le_of_lt h)
        have hne : Real.sqrt (1 - s i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h)
        field_simp [hne]; exact hsq.symm⟩
    else pureZero l
  have hstate_eq : ∀ i : Fin E.card,
      (E.state i).vec = fun x =>
        (Real.sqrt (s i) : ℂ) * vecTensor ket0 (uNorm i).vec x +
        (Real.sqrt (1 - s i) : ℂ) * vecTensor ket1 (vNorm i).vec x := by
    intro i; funext z
    have hz : z = joinIdx (splitIdx z).1 (splitIdx z).2 := ((splitEquiv 1 l Bool).left_inv z).symm
    conv_lhs => rw [hz]
    dsimp only [vecTensor, ket0, ket1]
    cases hb : (splitIdx z).1 0
    · simp only [↓reduceIte, Bool.false_eq_true, mul_zero, zero_mul, add_zero, one_mul]
      have h1 : (splitIdx z).1 = fun _ => false := funext fun j => by fin_cases j; exact hb
      rw [h1]
      by_cases hs : 0 < s i
      · dsimp only [uNorm]; rw [dif_pos hs]
        have hne : (Real.sqrt (s i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hs))
        simp only [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]; rfl
      · have hs0 : s i = 0 := le_antisymm (not_lt.mp hs) (qNormSq_nonneg _)
        have hu0 : uRaw i = 0 := (qNormSq_eq_zero_iff _).mp hs0
        rw [hs0, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
        exact congrFun hu0 (splitIdx z).2
    · simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, mul_zero, zero_add, one_mul]
      have h1 : (splitIdx z).1 = fun _ => true := funext fun j => by fin_cases j; exact hb
      rw [h1]
      by_cases hs : 0 < 1 - s i
      · dsimp only [vNorm]; rw [dif_pos hs]
        have hne : (Real.sqrt (1 - s i) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hs))
        simp only [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]; rfl
      · have hv0 : qNormSq (vRaw i) = 0 := by linarith [hs_sum i, qNormSq_nonneg (vRaw i)]
        have hvz : vRaw i = 0 := (qNormSq_eq_zero_iff _).mp hv0
        have hs1 : 1 - s i = 0 := by linarith [hs_sum i, hv0]
        rw [hs1, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
        exact congrFun hvz (splitIdx z).2
  have hstep : ∀ i : Fin E.card,
      pauliNorm (α : ℝ) (E.state i).vec ≤
        s i * pauliNorm (α : ℝ) (uNorm i).vec + (1 - s i) * pauliNorm (α : ℝ) (vNorm i).vec := by
    intro i
    rw [hstate_eq i]
    exact measurement_pauliNorm_le hα (qNormSq_nonneg _) (by linarith [hs_sum i, qNormSq_nonneg (vRaw i)])
      (uNorm i).vec (vNorm i).vec
  have hsum0_prob : ∑ i, E.prob i * s i = (measFirstOutcome ρ false).1 := by
    have htr : (Matrix.of fun x y : QubitIdx l =>
        ρ.mat (joinIdx (fun _ => false) x) (joinIdx (fun _ => false) y)).trace =
        ((∑ i, E.prob i * s i : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, ← E.decomp, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, proj]
      rw [Finset.sum_comm]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      change ∑ x : QubitIdx l, uRaw i x * star (uRaw i x) = (qNormSq (uRaw i) : ℂ)
      simp only [qNormSq, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun x _ => complex_mul_star _
    have hre : (Matrix.of fun x y : QubitIdx l =>
        ρ.mat (joinIdx (fun _ => false) x) (joinIdx (fun _ => false) y)).trace.re =
        ∑ i, E.prob i * s i := by rw [htr]; simp
    unfold measFirstOutcome; dsimp only
    split_ifs with ht
    · exact hre.symm
    · rw [hre] at ht
      exact le_antisymm (not_lt.mp ht)
        (Finset.sum_nonneg fun i _ => mul_nonneg (E.prob_nonneg i) (qNormSq_nonneg _))
  have hsum1_prob : ∑ i, E.prob i * (1 - s i) = (measFirstOutcome ρ true).1 := by
    have h := measFirstOutcome_sum_prob ρ
    have h2 : ∑ i, E.prob i * s i + ∑ i, E.prob i * (1 - s i) = 1 := by
      rw [← Finset.sum_add_distrib]
      simp_rw [← mul_add, add_sub_cancel, mul_one, E.sum_prob]
    linarith
  have hbound0 : ∑ i, E.prob i * (s i * pauliNorm (α : ℝ) (uNorm i).vec) ≤
      (measFirstOutcome ρ false).1 * roofG (α : ℝ) (measFirstOutcome ρ false).2 := by
    by_cases ht0 : 0 < (measFirstOutcome ρ false).1
    · let E0 : PureEnsemble (measFirstOutcome ρ false).2 :=
        { card := E.card
          prob := fun i => E.prob i * s i / (measFirstOutcome ρ false).1
          state := uNorm
          prob_nonneg := fun i => div_nonneg (mul_nonneg (E.prob_nonneg i) (qNormSq_nonneg _)) (le_of_lt ht0)
          sum_prob := by rw [← Finset.sum_div, hsum0_prob, div_self (ne_of_gt ht0)]
          decomp := by
            unfold measFirstOutcome at ht0 ⊢; dsimp only at ht0 ⊢
            split_ifs at ht0 ⊢ with ht
            · ext x y
              simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, proj, Matrix.of_apply,
                ← E.decomp]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hs : 0 < s i
              · dsimp only [uNorm]; rw [dif_pos hs]
                have hsq : (Real.sqrt (s i) : ℂ) * (Real.sqrt (s i) : ℂ) = (s i : ℂ) := by
                  exact_mod_cast Real.mul_self_sqrt (le_of_lt hs)
                have hne : (Real.sqrt (s i) : ℂ) ≠ 0 :=
                  Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hs))
                have htnz : ((Matrix.of fun x y : QubitIdx l =>
                    (∑ i, (E.prob i : ℂ) • proj (E.state i).vec)
                      (joinIdx (fun _ => false) x) (joinIdx (fun _ => false) y)).trace.re : ℂ) ≠ 0 := by
                  rw [E.decomp]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
                simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv,
                  star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal, uRaw]
                field_simp [hne, htnz]
                rw [← hsq]; ring
              · have hs0 : s i = 0 := le_antisymm (not_lt.mp hs) (qNormSq_nonneg _)
                have hu0 : uRaw i = 0 := (qNormSq_eq_zero_iff _).mp hs0
                have hx0 : (E.state i).vec (joinIdx (fun _ => false) x) = 0 := congrFun hu0 x
                simp [hs0, hx0]
            · linarith }
      have hg0 := le_roofG_of_ensemble hα_gt E0
      have hmul := mul_le_mul_of_nonneg_left hg0 (le_of_lt ht0)
      calc
        ∑ i, E.prob i * (s i * pauliNorm (α : ℝ) (uNorm i).vec)
            = (measFirstOutcome ρ false).1 * ∑ i, E0.prob i * pauliNorm (α : ℝ) (E0.state i).vec := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by dsimp only [E0]; field_simp [ne_of_gt ht0]
        _ ≤ _ := hmul
    · have ht_eq : (measFirstOutcome ρ false).1 = 0 :=
        le_antisymm (not_lt.mp ht0) (measFirstOutcome_prob_nonneg ρ false)
      have hall0 : ∀ i, E.prob i * s i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          mul_nonneg (E.prob_nonneg j) (qNormSq_nonneg _)).mp (hsum0_prob.trans ht_eq) i (Finset.mem_univ i)
      rw [ht_eq, zero_mul]
      refine le_of_eq (Finset.sum_eq_zero fun i _ => by rw [← mul_assoc, hall0 i, zero_mul])
  have hbound1 : ∑ i, E.prob i * ((1 - s i) * pauliNorm (α : ℝ) (vNorm i).vec) ≤
      (measFirstOutcome ρ true).1 * roofG (α : ℝ) (measFirstOutcome ρ true).2 := by
    by_cases ht1 : 0 < (measFirstOutcome ρ true).1
    · let E1 : PureEnsemble (measFirstOutcome ρ true).2 :=
        { card := E.card
          prob := fun i => E.prob i * (1 - s i) / (measFirstOutcome ρ true).1
          state := vNorm
          prob_nonneg := fun i => div_nonneg (mul_nonneg (E.prob_nonneg i) (by linarith [hs_sum i, qNormSq_nonneg (vRaw i)])) (le_of_lt ht1)
          sum_prob := by rw [← Finset.sum_div, hsum1_prob, div_self (ne_of_gt ht1)]
          decomp := by
            unfold measFirstOutcome at ht1 ⊢; dsimp only at ht1 ⊢
            split_ifs at ht1 ⊢ with ht
            · ext x y
              simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, proj, Matrix.of_apply,
                ← E.decomp]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hs : 0 < 1 - s i
              · dsimp only [vNorm]; rw [dif_pos hs]
                have hsq : (Real.sqrt (1 - s i) : ℂ) * (Real.sqrt (1 - s i) : ℂ) = ((1 - s i : ℝ) : ℂ) := by
                  exact_mod_cast Real.mul_self_sqrt (le_of_lt hs)
                have hne : (Real.sqrt (1 - s i) : ℂ) ≠ 0 :=
                  Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hs))
                have htnz : ((Matrix.of fun x y : QubitIdx l =>
                    (∑ i, (E.prob i : ℂ) • proj (E.state i).vec)
                      (joinIdx (fun _ => true) x) (joinIdx (fun _ => true) y)).trace.re : ℂ) ≠ 0 := by
                  rw [E.decomp]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
                simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv,
                  star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal, vRaw]
                field_simp [hne, htnz]
                rw [← hsq]; ring
              · have hv0 : qNormSq (vRaw i) = 0 := by linarith [hs_sum i, qNormSq_nonneg (vRaw i)]
                have hvz : vRaw i = 0 := (qNormSq_eq_zero_iff _).mp hv0
                have hs1 : 1 - s i = 0 := by linarith [hs_sum i, hv0]
                have hx0 : (E.state i).vec (joinIdx (fun _ => true) x) = 0 := congrFun hvz x
                simp [hs1, hx0]
            · linarith }
      have hg1 := le_roofG_of_ensemble hα_gt E1
      have hmul := mul_le_mul_of_nonneg_left hg1 (le_of_lt ht1)
      calc
        ∑ i, E.prob i * ((1 - s i) * pauliNorm (α : ℝ) (vNorm i).vec)
            = (measFirstOutcome ρ true).1 * ∑ i, E1.prob i * pauliNorm (α : ℝ) (E1.state i).vec := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by dsimp only [E1]; field_simp [ne_of_gt ht1]
        _ ≤ _ := hmul
    · have ht_eq : (measFirstOutcome ρ true).1 = 0 :=
        le_antisymm (not_lt.mp ht1) (measFirstOutcome_prob_nonneg ρ true)
      have hall0 : ∀ i, E.prob i * (1 - s i) = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          mul_nonneg (E.prob_nonneg j) (by linarith [hs_sum j, qNormSq_nonneg (vRaw j)])).mp
          (hsum1_prob.trans ht_eq) i (Finset.mem_univ i)
      rw [ht_eq, zero_mul]
      refine le_of_eq (Finset.sum_eq_zero fun i _ => by rw [← mul_assoc, hall0 i, zero_mul])
  calc
    ∑ i, E.prob i * pauliNorm (α : ℝ) (E.state i).vec
        ≤ ∑ i, E.prob i * (s i * pauliNorm (α : ℝ) (uNorm i).vec +
            (1 - s i) * pauliNorm (α : ℝ) (vNorm i).vec) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hstep i) (E.prob_nonneg i)
    _ = ∑ i, E.prob i * (s i * pauliNorm (α : ℝ) (uNorm i).vec) +
        ∑ i, E.prob i * ((1 - s i) * pauliNorm (α : ℝ) (vNorm i).vec) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ _ := add_le_add hbound0 hbound1

/-! ### Stabilizer instruments and Proposition 1 -/

/-- Outcome distribution of a quantum instrument on `n_out` qubits. -/
structure InstrumentOutput (n_out : ℕ) where
  card : ℕ
  prob : Fin card → ℝ
  state : Fin card → DensityMatrix n_out
  prob_nonneg : ∀ i, 0 ≤ prob i
  sum_prob : ∑ i, prob i = 1

/-- Inductive family of stabilizer instruments (Section III):
Clifford unitaries, stabilizer ancillas, computational-basis measurements (hence arbitrary
Pauli measurements via Clifford conjugation), classical control / sequential composition,
classical randomness, and coarse-graining (which also implements discarding). -/
inductive StabilizerInstrument : ℕ → ℕ → Type
  | id (n : ℕ) : StabilizerInstrument n n
  | clifford {n : ℕ} (U : QubitMat n) (hU : IsClifford U) : StabilizerInstrument n n
  | ancilla (n k : ℕ) : StabilizerInstrument n (n + k)
  | measFirst (l : ℕ) : StabilizerInstrument (1 + l) l
  | comp {n₁ n₂ n₃ : ℕ} (I₁ : StabilizerInstrument n₁ n₂)
      (I₂ : ℕ → StabilizerInstrument n₂ n₃) : StabilizerInstrument n₁ n₃
  | mix {n₁ n₂ m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
      (Is : Fin m → StabilizerInstrument n₁ n₂) : StabilizerInstrument n₁ n₂
  | coarseGrain {n₁ n₂ : ℕ} (I : StabilizerInstrument n₁ n₂) : StabilizerInstrument n₁ n₂

/-- Coarse-grain a finite outcome distribution into a single deterministic density matrix. -/
noncomputable def coarseGrainDM {n : ℕ} (O : InstrumentOutput n) : DensityMatrix n where
  mat := ∑ i, (O.prob i : ℂ) • (O.state i).mat
  posSemidef := by
    have h : ∀ (s : Finset (Fin O.card)), (∑ i ∈ s, (O.prob i : ℂ) • (O.state i).mat).PosSemidef := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [Matrix.PosSemidef.zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact ((O.state a).posSemidef.smul (Complex.zero_le_real.mpr (O.prob_nonneg a))).add ih
    exact h Finset.univ
  trace_eq_one := by
    rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul, smul_eq_mul, (O.state _).trace_eq_one, mul_one,
      ← Complex.ofReal_sum, O.sum_prob, Complex.ofReal_one]

/-- Action of a `StabilizerInstrument` on a density matrix. -/
noncomputable def StabilizerInstrument.apply :
    {n₁ n₂ : ℕ} → StabilizerInstrument n₁ n₂ → DensityMatrix n₁ → InstrumentOutput n₂
  | _, _, .id _, ρ =>
      { card := 1, prob := fun _ => 1, state := fun _ => ρ,
        prob_nonneg := fun _ => by norm_num, sum_prob := by simp }
  | _, _, .clifford U hU, ρ =>
      { card := 1, prob := fun _ => 1, state := fun _ => cliffordDM U hU ρ,
        prob_nonneg := fun _ => by norm_num, sum_prob := by simp }
  | _, _, .ancilla _ k, ρ =>
      { card := 1, prob := fun _ => 1, state := fun _ => dmTensor ρ (pureZero k).toDensityMatrix,
        prob_nonneg := fun _ => by norm_num, sum_prob := by simp }
  | _, _, .measFirst _, ρ =>
      { card := 2
        prob := fun i => if i = 0 then (measFirstOutcome ρ false).1 else (measFirstOutcome ρ true).1
        state := fun i => if i = 0 then (measFirstOutcome ρ false).2 else (measFirstOutcome ρ true).2
        prob_nonneg := fun i => by split_ifs <;> exact measFirstOutcome_prob_nonneg ρ _
        sum_prob := by
          rw [Fin.sum_univ_two]
          simpa using measFirstOutcome_sum_prob ρ }
  | _, _, .comp I₁ I₂, ρ =>
      let O₁ := I₁.apply ρ
      let O₂ : Fin O₁.card → InstrumentOutput _ := fun i => (I₂ i.1).apply (O₁.state i)
      let ι := Σ i : Fin O₁.card, Fin (O₂ i).card
      let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
      { card := Fintype.card ι
        prob := fun k => O₁.prob (e.symm k).1 * (O₂ (e.symm k).1).prob (e.symm k).2
        state := fun k => (O₂ (e.symm k).1).state (e.symm k).2
        prob_nonneg := fun k => mul_nonneg (O₁.prob_nonneg _) ((O₂ _).prob_nonneg _)
        sum_prob := by
          have h := Fintype.sum_equiv e.symm
            (fun k => O₁.prob (e.symm k).1 * (O₂ (e.symm k).1).prob (e.symm k).2)
            (fun p : ι => O₁.prob p.1 * (O₂ p.1).prob p.2) (fun _ => rfl)
          rw [h, Fintype.sum_sigma]
          simp_rw [← Finset.mul_sum, (O₂ _).sum_prob, mul_one, O₁.sum_prob] }
  | _, _, .mix w hw hw1 Is, ρ =>
      let Os : Fin _ → InstrumentOutput _ := fun i => (Is i).apply ρ
      let ι := Σ i, Fin (Os i).card
      let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
      { card := Fintype.card ι
        prob := fun k => w (e.symm k).1 * (Os (e.symm k).1).prob (e.symm k).2
        state := fun k => (Os (e.symm k).1).state (e.symm k).2
        prob_nonneg := fun k => mul_nonneg (hw _) ((Os _).prob_nonneg _)
        sum_prob := by
          have h := Fintype.sum_equiv e.symm
            (fun k => w (e.symm k).1 * (Os (e.symm k).1).prob (e.symm k).2)
            (fun p : ι => w p.1 * (Os p.1).prob p.2) (fun _ => rfl)
          rw [h, Fintype.sum_sigma]
          simp_rw [← Finset.mul_sum, (Os _).sum_prob, mul_one, hw1] }
  | _, _, .coarseGrain I, ρ =>
      { card := 1, prob := fun _ => 1, state := fun _ => coarseGrainDM (I.apply ρ),
        prob_nonneg := fun _ => by norm_num, sum_prob := by simp }

/-- **Proposition 1 (Part 1, instrument inequality).**
For every integer `α ≥ 2` and every stabilizer instrument `I`,
  `G(ρ) ≤ ∑_i t_i G(ρ_i)`. -/
theorem proposition1_instrument {α : ℕ} (hα : 2 ≤ α) {n₁ n₂ : ℕ}
    (I : StabilizerInstrument n₁ n₂) (ρ : DensityMatrix n₁) :
    roofG (α : ℝ) ρ ≤ ∑ i, (I.apply ρ).prob i * roofG (α : ℝ) ((I.apply ρ).state i) := by
  have hα_gt : (1 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 1 < α)
  induction I with
  | id n =>
    change roofG (α : ℝ) ρ ≤ ∑ _i : Fin 1, 1 * roofG (α : ℝ) ρ
    simp
  | clifford U hU =>
    change roofG (α : ℝ) ρ ≤ ∑ _i : Fin 1, 1 * roofG (α : ℝ) (cliffordDM U hU ρ)
    simp [roofG_clifford hα_gt hU ρ]
  | ancilla n k =>
    change roofG (α : ℝ) ρ ≤ ∑ _i : Fin 1, 1 * roofG (α : ℝ) (dmTensor ρ (pureZero k).toDensityMatrix)
    simp [roofG_ancilla hα_gt ρ k]
  | measFirst l =>
    change roofG (α : ℝ) ρ ≤ ∑ i : Fin 2,
      (if i = 0 then (measFirstOutcome ρ false).1 else (measFirstOutcome ρ true).1) *
        roofG (α : ℝ) (if i = 0 then (measFirstOutcome ρ false).2 else (measFirstOutcome ρ true).2)
    rw [Fin.sum_univ_two]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
    exact roofG_measFirst_le hα ρ
  | comp I₁ I₂ ih₁ ih₂ =>
    dsimp only [StabilizerInstrument.apply]
    let O₁ := I₁.apply ρ
    let O₂ : Fin O₁.card → InstrumentOutput _ := fun i => (I₂ i.1).apply (O₁.state i)
    let ι := Σ i : Fin O₁.card, Fin (O₂ i).card
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    have hsum :
        ∑ k : Fin (Fintype.card ι),
          (O₁.prob (e.symm k).1 * (O₂ (e.symm k).1).prob (e.symm k).2) *
            roofG (α : ℝ) ((O₂ (e.symm k).1).state (e.symm k).2) =
        ∑ i : Fin O₁.card, O₁.prob i *
          ∑ j : Fin (O₂ i).card, (O₂ i).prob j * roofG (α : ℝ) ((O₂ i).state j) := by
      have h := Fintype.sum_equiv e.symm
        (fun k => (O₁.prob (e.symm k).1 * (O₂ (e.symm k).1).prob (e.symm k).2) *
          roofG (α : ℝ) ((O₂ (e.symm k).1).state (e.symm k).2))
        (fun p : ι => (O₁.prob p.1 * (O₂ p.1).prob p.2) * roofG (α : ℝ) ((O₂ p.1).state p.2))
        (fun _ => rfl)
      rw [h, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    change roofG (α : ℝ) ρ ≤ ∑ k : Fin (Fintype.card ι),
      (O₁.prob (e.symm k).1 * (O₂ (e.symm k).1).prob (e.symm k).2) *
        roofG (α : ℝ) ((O₂ (e.symm k).1).state (e.symm k).2)
    rw [hsum]
    exact le_trans (ih₁ ρ) (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (ih₂ i.1 (O₁.state i)) (O₁.prob_nonneg i))
  | mix w hw hw1 Is ih =>
    dsimp only [StabilizerInstrument.apply]
    let Os := fun i => (Is i).apply ρ
    let ι := Σ i, Fin (Os i).card
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    have hsum :
        ∑ k : Fin (Fintype.card ι),
          (w (e.symm k).1 * (Os (e.symm k).1).prob (e.symm k).2) *
            roofG (α : ℝ) ((Os (e.symm k).1).state (e.symm k).2) =
        ∑ i, w i * ∑ j, (Os i).prob j * roofG (α : ℝ) ((Os i).state j) := by
      have h := Fintype.sum_equiv e.symm
        (fun k => (w (e.symm k).1 * (Os (e.symm k).1).prob (e.symm k).2) *
          roofG (α : ℝ) ((Os (e.symm k).1).state (e.symm k).2))
        (fun p : ι => (w p.1 * (Os p.1).prob p.2) * roofG (α : ℝ) ((Os p.1).state p.2))
        (fun _ => rfl)
      rw [h, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    change roofG (α : ℝ) ρ ≤ ∑ k : Fin (Fintype.card ι),
      (w (e.symm k).1 * (Os (e.symm k).1).prob (e.symm k).2) *
        roofG (α : ℝ) ((Os (e.symm k).1).state (e.symm k).2)
    rw [hsum]
    calc
      roofG (α : ℝ) ρ = ∑ i, w i * roofG (α : ℝ) ρ := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ i, w i * ∑ j, (Os i).prob j * roofG (α : ℝ) ((Os i).state j) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i ρ) (hw i)
  | coarseGrain I ih =>
    change roofG (α : ℝ) ρ ≤ ∑ _i : Fin 1, 1 * roofG (α : ℝ) (coarseGrainDM (I.apply ρ))
    simp only [Fin.sum_univ_one, one_mul]
    exact le_trans (ih ρ) (roofG_concave hα_gt (I.apply ρ).prob (I.apply ρ).prob_nonneg
      (I.apply ρ).sum_prob (I.apply ρ).state (coarseGrainDM (I.apply ρ)) rfl)

/-- Deterministic stabilizer channel obtained by coarse-graining a stabilizer instrument. -/
noncomputable def detStabilizerApply {n₁ n₂ : ℕ} (I : StabilizerInstrument n₁ n₂)
    (ρ : DensityMatrix n₁) : DensityMatrix n₂ :=
  coarseGrainDM (I.apply ρ)

/-- **Proposition 1 (Part 2, deterministic monotonicity of `B`).**
For integer `α ≥ 2` and any deterministic stabilizer operation `Φ`, `B(Φ(ρ)) ≤ B(ρ)`. -/
theorem proposition1_monotone_B {α : ℕ} (hα : 2 ≤ α) {n₁ n₂ : ℕ}
    (I : StabilizerInstrument n₁ n₂) (ρ : DensityMatrix n₁) :
    roofB (α : ℝ) (detStabilizerApply I ρ) ≤ roofB (α : ℝ) ρ := by
  have hα_gt : (1 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 1 < α)
  have hG : roofG (α : ℝ) ρ ≤ roofG (α : ℝ) (detStabilizerApply I ρ) := by
    have h := proposition1_instrument hα (.coarseGrain I) ρ
    change roofG (α : ℝ) ρ ≤ ∑ _i : Fin 1, 1 * roofG (α : ℝ) (detStabilizerApply I ρ) at h
    simpa using h
  unfold roofB
  have hlog : Real.logb 2 (roofG (α : ℝ) ρ) ≤ Real.logb 2 (roofG (α : ℝ) (detStabilizerApply I ρ)) :=
    Real.logb_le_logb_of_le (by norm_num) (roofG_pos hα_gt ρ) hG
  have hK := stabK_pos hα_gt
  nlinarith

/-- **Proposition 1 (Part 3, deterministic monotonicity of `C^∞`).**
For integer `α ≥ 2` and any deterministic stabilizer operation `Φ` whose tensor powers
`Φ^{⊗ j}` are realized by stabilizer instruments `I_j`, we have `C^∞(Φ(ρ)) ≤ C^∞(ρ)`. -/
theorem proposition1_monotone_regC {α : ℕ} (hα : 2 ≤ α) {n₁ n₂ : ℕ}
    (Φ : DensityMatrix n₁ → DensityMatrix n₂)
    (hpow : ∀ j : ℕ, ∃ I_j : StabilizerInstrument (n₁ * j) (n₂ * j),
      ∀ ρ : DensityMatrix n₁, detStabilizerApply I_j (dmPow ρ j) = dmPow (Φ ρ) j)
    (ρ : DensityMatrix n₁) :
    regC (α : ℝ) (Φ ρ) ≤ regC (α : ℝ) ρ := by
  have hα_gt : (1 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 1 < α)
  rw [regC_eq_regB hα_gt (Φ ρ), regC_eq_regB hα_gt ρ]
  have ht1 := tendsto_regB hα_gt (Φ ρ)
  have ht2 := tendsto_regB hα_gt ρ
  refine le_of_tendsto_of_tendsto ht1 ht2 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  rcases hpow j with ⟨I_j, hI_j⟩
  have hB := proposition1_monotone_B hα I_j (dmPow ρ j)
  rw [hI_j ρ] at hB
  exact div_le_div_of_nonneg_right hB (Nat.cast_nonneg j)

end InfoTheory.PaperProofs.StabilizerRoof
