import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.K4CodeCases02
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Frobenius

/-!
# Case 3 of Theorem 4: Eliminating Singular Irreducible Cubics

When the pencil cubic `F = L₁ B₂ - L₂ B₁` is nonzero and irreducible over `AlgebraicClosure F`,
we prove it must be smooth over `AlgebraicClosure F`:

1. `Cubic3.exists_eval_ne_zero`: over any field with `2 ≠ 0`, a nonzero `Cubic3` has a nonzero
   evaluation point.
2. `Cubic3.singular_point_unique`: an irreducible `Cubic3` over `K` has at most one singular point
   up to scaling.
3. `Cubic3.frobenius_fixed_point_descent`: over `K = AlgebraicClosure F` (`F` finite), the unique
   singular point of `C.map (algebraMap F K)` descends to a rational singular point `q₀ ∈ F³ \ {0}`.
4. `elim_case3_singular`: moving `q₀` to `![0, 0, 1]` and splitting on whether `R₀ = Q₀`
   (Subcase 3b, twisted cubic at `d = 3`) or `R₀ ≠ Q₀` (Subcase 3a, lifted `R₄` at `d = 4`)
   eliminates every singular irreducible cubic.
5. `pencil_cubic_smooth`: combines Cases 0, 1, 2, 3 to conclude that `L₁, L₂` are linearly
   independent and the pencil cubic `F` is smooth over `AlgebraicClosure F`.
-/

namespace InfoTheory.PaperProofs.NonGrsMdsSchurClassification

open Polynomial Finset

universe u

/-! ### Section 1: Singular Point Uniqueness and Frobenius Descent -/

instance {R : Type*} [CommRing R] : Zero (Cubic3 R) := ⟨Cubic3.zero⟩

@[simp] lemma Cubic3.zero_eq_zero {R : Type*} [CommRing R] : (0 : Cubic3 R) = Cubic3.zero := rfl

section SingularUniqueness

variable {K : Type*} [Field K]

/-- Two-point expansion of a ternary cubic (valid in all characteristics). -/
lemma Cubic3.eval_linear_comb (C : Cubic3 K) (u v : Fin 3 → K) (s t : K) :
    C.eval (s • u + t • v) =
      s ^ 3 * C.eval u +
      s ^ 2 * t * (v 0 * C.d0 u + v 1 * C.d1 u + v 2 * C.d2 u) +
      s * t ^ 2 * (u 0 * C.d0 v + u 1 * C.d1 v + u 2 * C.d2 v) +
      t ^ 3 * C.eval v := by
  simp only [Cubic3.eval, Cubic3.d0, Cubic3.d1, Cubic3.d2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Over a field with `2 ≠ 0`, a nonzero `Cubic3` does not vanish identically. -/
lemma Cubic3.exists_eval_ne_zero (h2 : (2 : K) ≠ 0) {C : Cubic3 K} (hC : C ≠ 0) :
    ∃ u : Fin 3 → K, C.eval u ≠ 0 := by
  by_contra h
  push_neg at h
  have h100 := h ![1, 0, 0]; have h010 := h ![0, 1, 0]; have h001 := h ![0, 0, 1]
  have h110 := h ![1, 1, 0]; have h1m10 := h ![1, -1, 0]
  have h101 := h ![1, 0, 1]; have h10m1 := h ![1, 0, -1]
  have h011 := h ![0, 1, 1]; have h01m1 := h ![0, 1, -1]
  have h111 := h ![1, 1, 1]
  simp [Cubic3.eval] at h100 h010 h001 h110 h1m10 h101 h10m1 h011 h01m1 h111
  have hc300 : C.c300 = 0 := by linear_combination h100
  have hc030 : C.c030 = 0 := by linear_combination h010
  have hc003 : C.c003 = 0 := by linear_combination h001
  have hc210 : C.c210 = 0 := by
    have : 2 * C.c210 = 0 := by linear_combination h110 - h1m10 - 2 * hc030
    exact (mul_eq_zero.mp this).resolve_left h2
  have hc120 : C.c120 = 0 := by linear_combination h110 - hc300 - hc030 - hc210
  have hc201 : C.c201 = 0 := by
    have : 2 * C.c201 = 0 := by linear_combination h101 - h10m1 - 2 * hc003
    exact (mul_eq_zero.mp this).resolve_left h2
  have hc102 : C.c102 = 0 := by linear_combination h101 - hc300 - hc003 - hc201
  have hc021 : C.c021 = 0 := by
    have : 2 * C.c021 = 0 := by linear_combination h011 - h01m1 - 2 * hc003
    exact (mul_eq_zero.mp this).resolve_left h2
  have hc012 : C.c012 = 0 := by linear_combination h011 - hc030 - hc003 - hc021
  have hc111 : C.c111 = 0 := by
    linear_combination h111 - hc300 - hc030 - hc003 - hc210 - hc120 - hc201 - hc102 - hc021 - hc012
  apply hC
  cases C
  simp only [Cubic3.zero_eq_zero, Cubic3.zero, Cubic3.mk.injEq] at hc300 hc030 hc003 hc210 hc120 hc201 hc102 hc021 hc012 hc111 ⊢
  exact ⟨hc300, hc210, hc201, hc120, hc111, hc102, hc030, hc021, hc012, hc003⟩

/-- If `C` vanishes on the 2-plane spanned by linearly independent `Q₀, Q₁`, then `C` factors as a
nonzero linear form times a quadric. -/
lemma Cubic3.factors_of_vanish_plane {C : Cubic3 K} (h2 : (2 : K) ≠ 0) (hC : C ≠ 0)
    {Q₀ Q₁ : Fin 3 → K} (hli : LinearIndependent K ![Q₀, Q₁])
    (hvan : ∀ s t : K, C.eval (s • Q₀ + t • Q₁) = 0) :
    ∃ (M : Fin 3 → K) (CK : Quadric K 3),
      M ≠ 0 ∧ CK ≠ 0 ∧ ∀ u : Fin 3 → K, C.eval u = (∑ i, M i * u i) * evalQuadric CK u := by
  classical
  -- Cross product `M = Q₀ × Q₁` is nonzero and orthogonal to `Q₀, Q₁`
  let M : Fin 3 → K := ![Q₀ 1 * Q₁ 2 - Q₀ 2 * Q₁ 1, Q₀ 2 * Q₁ 0 - Q₀ 0 * Q₁ 2, Q₀ 0 * Q₁ 1 - Q₀ 1 * Q₁ 0]
  have hM_ne : M ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0; have h01 := congrFun h0 1; have h02 := congrFun h0 2
    simp [M] at h00 h01 h02
    have hQ0_ne : Q₀ ≠ 0 := by
      intro hz; have := Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [Fin.sum_univ_two, hz]) 0
      simp at this
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hQ0_ne
    have hdep : Q₁ = (Q₁ j / Q₀ j) • Q₀ := by
      funext i; fin_cases j <;> fin_cases i <;> simp at hj ⊢ <;> field_simp [hj]
      all_goals first | linear_combination h00 | linear_combination -h00 |
        linear_combination h01 | linear_combination -h01 |
        linear_combination h02 | linear_combination -h02 | ring
    have hsum_dep : ∑ k : Fin 2, (![Q₁ j / Q₀ j, (-1 : K)] k) • ![Q₀, Q₁] k = 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        neg_smul, one_smul]
      rw [← hdep, add_neg_cancel]
    have := Fintype.linearIndependent_iff.mp hli ![Q₁ j / Q₀ j, -1] hsum_dep 1
    simp at this
  -- Pick `Q₂` with `∑ i, M i * Q₂ i = 1`
  obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hM_ne
  change M k0 ≠ 0 at hk0
  let Q₂ : Fin 3 → K := (M k0)⁻¹ • Pi.single k0 1
  have hMQ0 : ∑ i : Fin 3, M i * Q₀ i = 0 := by simp [M, Fin.sum_univ_three]; ring
  have hMQ1 : ∑ i : Fin 3, M i * Q₁ i = 0 := by simp [M, Fin.sum_univ_three]; ring
  have hMQ2 : ∑ i : Fin 3, M i * Q₂ i = 1 := by
    simp only [Q₂, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ k0]; simp [hk0]
  -- `T : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K)` sending `e₀ ↦ Q₀, e₁ ↦ Q₁, e₂ ↦ Q₂`
  let Tlin : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
    { toFun := fun w => w 0 • Q₀ + w 1 • Q₁ + w 2 • Q₂
      map_add' := fun x y => by funext i; simp; ring
      map_smul' := fun c x => by funext i; simp; ring }
  have hTinj : Function.Injective Tlin := by
    rw [injective_iff_map_eq_zero]; intro w hw
    have hMhw : ∑ i : Fin 3, M i * (Tlin w) i = 0 := by rw [hw]; simp
    have hw2 : w 2 = 0 := by
      have : ∑ i : Fin 3, M i * (Tlin w) i =
          w 0 * (∑ i, M i * Q₀ i) + w 1 * (∑ i, M i * Q₁ i) + w 2 * (∑ i, M i * Q₂ i) := by
        simp only [Tlin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hMQ0, hMQ1, hMQ2] at hMhw; linear_combination hMhw
    have h01 : w 0 • Q₀ + w 1 • Q₁ = 0 := by
      have := hw; simp only [Tlin, LinearMap.coe_mk, AddHom.coe_mk, hw2, zero_smul, add_zero] at this
      exact this
    have hw0 := Fintype.linearIndependent_iff.mp hli ![w 0, w 1] (by simpa [Fin.sum_univ_two] using h01) 0
    have hw1 := Fintype.linearIndependent_iff.mp hli ![w 0, w 1] (by simpa [Fin.sum_univ_two] using h01) 1
    simp at hw0 hw1
    funext i; fin_cases i <;> assumption
  let T : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) :=
    LinearEquiv.ofBijective Tlin ⟨hTinj, LinearMap.surjective_of_injective hTinj⟩
  -- Explicit quadratic form `B'` such that `C.eval (T w) = w 2 * evalQuadric B' w`
  let q_d0 : Fin 3 → K := fun i => Q₂ 0 * C.d0 (if i = 0 then Q₀ else Q₁) +
    Q₂ 1 * C.d1 (if i = 0 then Q₀ else Q₁) + Q₂ 2 * C.d2 (if i = 0 then Q₀ else Q₁)
  -- Coefficients of `z` in `C.eval (w 0 • Q₀ + w 1 • Q₁ + w 2 • Q₂)`
  let b00 : K := Q₂ 0 * C.d0 Q₀ + Q₂ 1 * C.d1 Q₀ + Q₂ 2 * C.d2 Q₀
  let b11 : K := Q₂ 0 * C.d0 Q₁ + Q₂ 1 * C.d1 Q₁ + Q₂ 2 * C.d2 Q₁
  let b01 : K := (Q₂ 0 * C.d0 (Q₀ + Q₁) + Q₂ 1 * C.d1 (Q₀ + Q₁) + Q₂ 2 * C.d2 (Q₀ + Q₁)) - b00 - b11
  let b02 : K := Q₀ 0 * C.d0 Q₂ + Q₀ 1 * C.d1 Q₂ + Q₀ 2 * C.d2 Q₂
  let b12 : K := Q₁ 0 * C.d0 Q₂ + Q₁ 1 * C.d1 Q₂ + Q₁ 2 * C.d2 Q₂
  let b22 : K := C.eval Q₂
  let B' : Quadric K 3 := fun p =>
    match p.1 with
    | (0, 0) => b00
    | (0, 1) => b01
    | (0, 2) => b02
    | (1, 1) => b11
    | (1, 2) => b12
    | (2, 2) => b22
    | _ => 0
  have hB'_eq : ∀ w : Fin 3 → K, C.eval (T w) = w 2 * evalQuadric B' w := by
    intro w
    have hT_eq : T w = (1 : K) • (w 0 • Q₀ + w 1 • Q₁) + w 2 • Q₂ := by
      show Tlin w = (1 : K) • (w 0 • Q₀ + w 1 • Q₁) + w 2 • Q₂
      simp [Tlin]
    rw [hT_eq, Cubic3.eval_linear_comb, hvan (w 0) (w 1)]
    rw [Cubic3.evalQuadric_three_expand]
    have hquad : Q₂ 0 * C.d0 (w 0 • Q₀ + w 1 • Q₁) + Q₂ 1 * C.d1 (w 0 • Q₀ + w 1 • Q₁) +
        Q₂ 2 * C.d2 (w 0 • Q₀ + w 1 • Q₁) =
        b00 * w 0 ^ 2 + b01 * w 0 * w 1 + b11 * w 1 ^ 2 := by
      simp only [b00, b01, b11, Cubic3.d0, Cubic3.d1, Cubic3.d2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hlin : (w 0 • Q₀ + w 1 • Q₁) 0 * C.d0 Q₂ + (w 0 • Q₀ + w 1 • Q₁) 1 * C.d1 Q₂ +
        (w 0 • Q₀ + w 1 • Q₁) 2 * C.d2 Q₂ = b02 * w 0 + b12 * w 1 := by
      simp only [b02, b12, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hquad, hlin]
    simp only [B', b22]; ring
  have hMT : ∀ u : Fin 3 → K, T.symm u 2 = ∑ i : Fin 3, M i * u i := by
    intro u
    have hu := T.apply_symm_apply u
    have h1 : ∑ i : Fin 3, M i * (T (T.symm u)) i = T.symm u 2 := by
      have : ∑ i : Fin 3, M i * (T (T.symm u)) i =
          T.symm u 0 * (∑ i, M i * Q₀ i) + T.symm u 1 * (∑ i, M i * Q₁ i) +
            T.symm u 2 * (∑ i, M i * Q₂ i) := by
        change ∑ i : Fin 3, M i * (T.symm u 0 * Q₀ i + T.symm u 1 * Q₁ i + T.symm u 2 * Q₂ i) = _
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hMQ0, hMQ1, hMQ2]; ring
    rw [hu] at h1; exact h1.symm
  let CK := pullbackQuadric3 B' T.symm
  have hfac : ∀ u : Fin 3 → K, C.eval u = (∑ i, M i * u i) * evalQuadric CK u := by
    intro u
    have h1 := hB'_eq (T.symm u)
    rw [T.apply_symm_apply, hMT u, ← evalQuadric_pullbackQuadric3 h2 B' T.symm u] at h1
    exact h1
  have hCK_ne : CK ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := Cubic3.exists_eval_ne_zero h2 hC
    rw [hfac u, h0] at hu
    simp [evalQuadric] at hu
  exact ⟨M, CK, hM_ne, hCK_ne, hfac⟩

/-- An irreducible ternary cubic has at most one singular point up to scaling. -/
lemma Cubic3.singular_point_unique {C : Cubic3 K} (h2 : (2 : K) ≠ 0) (hC : C ≠ 0)
    (hirr : ∀ (M : Fin 3 → K) (CK : Quadric K 3), M ≠ 0 → CK ≠ 0 →
      ¬ (∀ u : Fin 3 → K, C.eval u = (∑ i, M i * u i) * evalQuadric CK u))
    {Q₀ Q₁ : Fin 3 → K} (h0 : C.IsSingularAt Q₀) (h1 : C.IsSingularAt Q₁) :
    ∃ c : K, Q₁ = c • Q₀ := by
  by_contra hnot
  have hli : LinearIndependent K ![Q₀, Q₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    by_contra hne
    push_neg at hne
    obtain ⟨i, hi⟩ := hne
    have hsum : c 0 • Q₀ + c 1 • Q₁ = 0 := by simpa [Fin.sum_univ_two] using hc
    by_cases hc1 : c 1 = 0
    · rw [hc1, zero_smul, add_zero] at hsum
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hsum).resolve_right h0.1
      fin_cases i <;> contradiction
    · apply hnot
      refine ⟨-(c 0 / c 1), ?_⟩
      funext j
      have hj := congrFun hsum j; simp at hj
      have hj' : c 1 * Q₁ j = -(c 0 * Q₀ j) := by linear_combination hj
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hc1]; linear_combination hj'
  have hvan : ∀ s t : K, C.eval (s • Q₀ + t • Q₁) = 0 := by
    intro s t
    rw [Cubic3.eval_linear_comb, h0.2.1, h1.2.1,
      h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2,
      h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2]
    ring
  obtain ⟨M, CK, hM_ne, hCK_ne, hfac⟩ := Cubic3.factors_of_vanish_plane h2 hC hli hvan
  exact hirr M CK hM_ne hCK_ne hfac

end SingularUniqueness

section FrobeniusDescent

variable {F : Type u} [Field F] [Fintype F]

/-- Over a finite field `F`, any singular point of an irreducible cubic `C` over
`K = AlgebraicClosure F` descends to a rational singular point `q₀ ∈ F³ \ {0}`. -/
lemma Cubic3.frobenius_fixed_point_descent (h2 : (2 : F) ≠ 0) {C : Cubic3 F} (hC : C ≠ 0)
    (hirr : ∀ (M : Fin 3 → AlgebraicClosure F) (CK : Quadric (AlgebraicClosure F) 3),
      M ≠ 0 → CK ≠ 0 →
      ¬ (∀ u : Fin 3 → AlgebraicClosure F,
        (C.map (algebraMap F (AlgebraicClosure F))).eval u = (∑ i, M i * u i) * evalQuadric CK u))
    {Q₀ : Fin 3 → AlgebraicClosure F}
    (hQ0 : (C.map (algebraMap F (AlgebraicClosure F))).IsSingularAt Q₀) :
    ∃ q₀ : Fin 3 → F, C.IsSingularAt q₀ ∧
      ∃ c : AlgebraicClosure F, c ≠ 0 ∧ Q₀ = c • (fun i => algebraMap F (AlgebraicClosure F) (q₀ i)) := by
  classical
  let K := AlgebraicClosure F
  let f : F →+* K := algebraMap F K
  have h2K : (2 : K) ≠ 0 := by
    intro h0; apply h2; exact f.injective (by simpa [map_ofNat] using h0)
  have hCK : C.map f ≠ 0 := by
    intro h0; apply hC; cases C
    simp only [Cubic3.map, Cubic3.zero_eq_zero, Cubic3.zero, Cubic3.mk.injEq] at h0 ⊢
    rcases h0 with ⟨h1, h2', h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨f.injective (h1.trans (map_zero f).symm), f.injective (h2'.trans (map_zero f).symm),
      f.injective (h3.trans (map_zero f).symm), f.injective (h4.trans (map_zero f).symm),
      f.injective (h5.trans (map_zero f).symm), f.injective (h6.trans (map_zero f).symm),
      f.injective (h7.trans (map_zero f).symm), f.injective (h8.trans (map_zero f).symm),
      f.injective (h9.trans (map_zero f).symm), f.injective (h10.trans (map_zero f).symm)⟩
  -- Construct `q`-th power Frobenius `σ : K →+* K`
  let p := ringChar F
  haveI : CharP F p := ringChar.charP F
  haveI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  haveI : CharP K p := charP_of_injective_ringHom f.injective p
  obtain ⟨m, _, hcard⟩ := FiniteField.card F p
  let σ : K →+* K := iterateFrobenius K p m
  have hσ_pow : ∀ x : K, σ x = x ^ (Fintype.card F) := by
    intro x; simp only [σ, iterateFrobenius_def, ← hcard]
  have hσ_fix : ∀ a : F, σ (f a) = f a := by
    intro a; rw [hσ_pow, ← map_pow, FiniteField.pow_card]
  have hσ_desc : ∀ x : K, σ x = x → ∃ a : F, f a = x := by
    intro x hx
    let q := Fintype.card F
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    let P : K[X] := X ^ q - X
    have hP_deg : P.natDegree = q := by
      have hlt : (X : K[X]).natDegree < (X ^ q : K[X]).natDegree := by
        rw [natDegree_X, natDegree_X_pow]; omega
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
    have hP_ne : P ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hP_deg; omega
    have hsub : Finset.univ.image f ⊆ P.roots.toFinset := by
      intro y hy
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, eval_sub, eval_pow, eval_X]
      dsimp only [q]; rw [← hσ_pow, hσ_fix, sub_self]
    have hcard_im : (Finset.univ.image f).card = q := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ]
    have hcard_roots : P.roots.toFinset.card ≤ q :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg.le)
    have heq_set : Finset.univ.image f = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hx_mem : x ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, eval_sub, eval_pow, eval_X]
      dsimp only [q]; rw [← hσ_pow, hx, sub_self]
    rw [← heq_set] at hx_mem
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx_mem
    exact ⟨a, ha⟩
  -- Normalize `Q₀` so some coordinate `j₀` equals `1`
  obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hQ0.1
  change Q₀ j0 ≠ 0 at hj0
  let Q₁ : Fin 3 → K := (Q₀ j0)⁻¹ • Q₀
  have hQ1_j0 : Q₁ j0 = 1 := inv_mul_cancel₀ hj0
  have hQ1_sing : (C.map f).IsSingularAt Q₁ := by
    refine ⟨fun h0 => by have := congrFun h0 j0; simp [hQ1_j0] at this, ?_, ?_, ?_, ?_⟩
    · rw [Cubic3.eval_smul, hQ0.2.1, mul_zero]
    · rw [Cubic3.d0_smul, hQ0.2.2.1, mul_zero]
    · rw [Cubic3.d1_smul, hQ0.2.2.2.1, mul_zero]
    · rw [Cubic3.d2_smul, hQ0.2.2.2.2, mul_zero]
  -- Apply `σ` coordinatewise to `Q₁`: it is also a singular point
  let Q₁σ : Fin 3 → K := fun i => σ (Q₁ i)
  have hQ1σ_j0 : Q₁σ j0 = 1 := by simp [Q₁σ, hQ1_j0]
  have hQ1σ_sing : (C.map f).IsSingularAt Q₁σ := by
    refine ⟨fun h0 => by have := congrFun h0 j0; simp [hQ1σ_j0] at this, ?_, ?_, ?_, ?_⟩
    · have h := congrArg σ hQ1_sing.2.1
      simp only [Cubic3.eval, Cubic3.map, map_add, map_mul, map_pow, map_zero, hσ_fix] at h ⊢
      exact h
    · have h := congrArg σ hQ1_sing.2.2.1
      simp only [Cubic3.d0, Cubic3.map, map_add, map_mul, map_pow, map_zero, map_ofNat, hσ_fix] at h ⊢
      exact h
    · have h := congrArg σ hQ1_sing.2.2.2.1
      simp only [Cubic3.d1, Cubic3.map, map_add, map_mul, map_pow, map_zero, map_ofNat, hσ_fix] at h ⊢
      exact h
    · have h := congrArg σ hQ1_sing.2.2.2.2
      simp only [Cubic3.d2, Cubic3.map, map_add, map_mul, map_pow, map_zero, map_ofNat, hσ_fix] at h ⊢
      exact h
  obtain ⟨c, hc⟩ := Cubic3.singular_point_unique h2K hCK hirr hQ1_sing hQ1σ_sing
  have hc1 : c = 1 := by
    have := congrFun hc j0; simp [hQ1σ_j0, hQ1_j0] at this; exact this.symm
  rw [hc1, one_smul] at hc
  have hfix_all : ∀ i : Fin 3, ∃ a : F, f a = Q₁ i := fun i => hσ_desc (Q₁ i) (congrFun hc i)
  choose q₀ hq0 using hfix_all
  have hq0_sing : C.IsSingularAt q₀ := by
    refine ⟨fun h0 => by have := hq0 j0; rw [h0] at this; simp [hQ1_j0] at this, ?_, ?_, ?_, ?_⟩
    · apply f.injective; rw [map_zero]
      have h := hQ1_sing.2.1
      simp only [Cubic3.eval, Cubic3.map, map_add, map_mul, map_pow] at h ⊢
      simpa only [hq0] using h
    · apply f.injective; rw [map_zero]
      have h := hQ1_sing.2.2.1
      simp only [Cubic3.d0, Cubic3.map, map_add, map_mul, map_pow, map_ofNat] at h ⊢
      simpa only [hq0] using h
    · apply f.injective; rw [map_zero]
      have h := hQ1_sing.2.2.2.1
      simp only [Cubic3.d1, Cubic3.map, map_add, map_mul, map_pow, map_ofNat] at h ⊢
      simpa only [hq0] using h
    · apply f.injective; rw [map_zero]
      have h := hQ1_sing.2.2.2.2
      simp only [Cubic3.d2, Cubic3.map, map_add, map_mul, map_pow, map_ofNat] at h ⊢
      simpa only [hq0] using h
  refine ⟨q₀, hq0_sing, Q₀ j0, hj0, ?_⟩
  funext i; change Q₀ i = Q₀ j0 * f (q₀ i); rw [hq0 i]
  simp only [Q₁, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hj0]

end FrobeniusDescent

/-! ### Section 2: Eliminating Singular Irreducible Pencil Cubics (Case 3) -/

section Case3

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

/-- Linear equivalence of `F³` mapping `![0, 0, 1]` to any nonzero vector `q₀`. -/
lemma exists_linearEquiv_map_e2 {q₀ : Fin 3 → F} (hq₀ : q₀ ≠ 0) :
    ∃ T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F), T ![0, 0, 1] = q₀ := by
  obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hq₀
  change q₀ k0 ≠ 0 at hk0
  fin_cases k0
  · let Tlin : (Fin 3 → F) →ₗ[F] (Fin 3 → F) :=
      { toFun := fun u => ![u 2 * q₀ 0, u 0 + u 2 * q₀ 1, u 1 + u 2 * q₀ 2]
        map_add' := fun x y => by funext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x => by funext i; fin_cases i <;> simp <;> ring }
    have hinj : Function.Injective Tlin := by
      rw [injective_iff_map_eq_zero]; intro u hu
      have h0 := congrFun hu 0; have h1 := congrFun hu 1; have h2 := congrFun hu 2
      simp [Tlin] at h0 h1 h2
      have hu2 : u 2 = 0 := h0.resolve_right hk0
      rw [hu2, zero_mul, add_zero] at h1 h2
      funext i; fin_cases i <;> assumption
    refine ⟨LinearEquiv.ofBijective Tlin ⟨hinj, LinearMap.surjective_of_injective hinj⟩, ?_⟩
    change Tlin ![0, 0, 1] = q₀; funext i; fin_cases i <;> simp [Tlin]
  · let Tlin : (Fin 3 → F) →ₗ[F] (Fin 3 → F) :=
      { toFun := fun u => ![u 0 + u 2 * q₀ 0, u 2 * q₀ 1, u 1 + u 2 * q₀ 2]
        map_add' := fun x y => by funext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x => by funext i; fin_cases i <;> simp <;> ring }
    have hinj : Function.Injective Tlin := by
      rw [injective_iff_map_eq_zero]; intro u hu
      have h0 := congrFun hu 0; have h1 := congrFun hu 1; have h2 := congrFun hu 2
      simp [Tlin] at h0 h1 h2
      have hu2 : u 2 = 0 := h1.resolve_right hk0
      rw [hu2, zero_mul, add_zero] at h0 h2
      funext i; fin_cases i <;> assumption
    refine ⟨LinearEquiv.ofBijective Tlin ⟨hinj, LinearMap.surjective_of_injective hinj⟩, ?_⟩
    change Tlin ![0, 0, 1] = q₀; funext i; fin_cases i <;> simp [Tlin]
  · let Tlin : (Fin 3 → F) →ₗ[F] (Fin 3 → F) :=
      { toFun := fun u => ![u 0 + u 2 * q₀ 0, u 1 + u 2 * q₀ 1, u 2 * q₀ 2]
        map_add' := fun x y => by funext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x => by funext i; fin_cases i <;> simp <;> ring }
    have hinj : Function.Injective Tlin := by
      rw [injective_iff_map_eq_zero]; intro u hu
      have h0 := congrFun hu 0; have h1 := congrFun hu 1; have h2 := congrFun hu 2
      simp [Tlin] at h0 h1 h2
      have hu2 : u 2 = 0 := h2.resolve_right hk0
      rw [hu2, zero_mul, add_zero] at h0 h1
      funext i; fin_cases i <;> assumption
    refine ⟨LinearEquiv.ofBijective Tlin ⟨hinj, LinearMap.surjective_of_injective hinj⟩, ?_⟩
    change Tlin ![0, 0, 1] = q₀; funext i; fin_cases i <;> simp [Tlin]

/-- A linear equivalence of `F³` fixing `![0, 0, 1]` and mapping `(1, 0, 0)` to `(a, b, 0)` for any
`(a, b) ≠ (0, 0)`. -/
lemma exists_linearEquiv_fix_e2_map_e0 {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F),
      T ![0, 0, 1] = ![0, 0, 1] ∧ T ![1, 0, 0] = ![a, b, 0] ∧ ∀ u, T u 2 = u 2 := by
  by_cases ha : a ≠ 0
  · let Tlin : (Fin 3 → F) →ₗ[F] (Fin 3 → F) :=
      { toFun := fun u => ![a * u 0, b * u 0 + u 1, u 2]
        map_add' := fun x y => by funext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x => by funext i; fin_cases i <;> simp <;> ring }
    have hinj : Function.Injective Tlin := by
      rw [injective_iff_map_eq_zero]; intro u hu
      have h0 := congrFun hu 0; have h1 := congrFun hu 1; have h2 := congrFun hu 2
      simp [Tlin] at h0 h1 h2
      have hu0 : u 0 = 0 := h0.resolve_left ha
      rw [hu0, mul_zero, zero_add] at h1
      funext i; fin_cases i <;> assumption
    refine ⟨LinearEquiv.ofBijective Tlin ⟨hinj, LinearMap.surjective_of_injective hinj⟩, ?_, ?_, fun _ => rfl⟩
    · change Tlin ![0, 0, 1] = ![0, 0, 1]; funext i; fin_cases i <;> simp [Tlin]
    · change Tlin ![1, 0, 0] = ![a, b, 0]; funext i; fin_cases i <;> simp [Tlin]
  · push_neg at ha
    have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
    let Tlin : (Fin 3 → F) →ₗ[F] (Fin 3 → F) :=
      { toFun := fun u => ![u 1, b * u 0, u 2]
        map_add' := fun x y => by funext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x => by funext i; fin_cases i <;> simp <;> ring }
    have hinj : Function.Injective Tlin := by
      rw [injective_iff_map_eq_zero]; intro u hu
      have h0 := congrFun hu 0; have h1 := congrFun hu 1; have h2 := congrFun hu 2
      simp [Tlin] at h0 h1 h2
      have hu0 : u 0 = 0 := h1.resolve_left hb
      funext i; fin_cases i <;> assumption
    refine ⟨LinearEquiv.ofBijective Tlin ⟨hinj, LinearMap.surjective_of_injective hinj⟩, ?_, ?_, fun _ => rfl⟩
    · change Tlin ![0, 0, 1] = ![0, 0, 1]; funext i; fin_cases i <;> simp [Tlin]
    · change Tlin ![1, 0, 0] = ![a, b, 0]; funext i; fin_cases i <;> simp [Tlin, ha]

/-- Changing `(x, y, z)` coordinates via `T` preserves irreducibility over `K = AlgebraicClosure F`,
nonvanishing, and singular points of the pencil cubic `F = L₁ B₂ - L₂ B₁`. -/
lemma pencilCubic_pullback_eval (h2 : (2 : F) ≠ 0) {L₁ L₂ : Fin 3 → F} {B₁ B₂ : Quadric F 3}
    (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    let L1s : Fin 3 → F := fun j => ∑ i, L₁ i * T (Pi.single j 1) i
    let L2s : Fin 3 → F := fun j => ∑ i, L₂ i * T (Pi.single j 1) i
    let B1s := pullbackQuadric3 B₁ T
    let B2s := pullbackQuadric3 B₂ T
    ∀ u : Fin 3 → F,
      (Cubic3.pencilCubic L1s L2s B1s B2s).eval u =
        (Cubic3.pencilCubic L₁ L₂ B₁ B₂).eval (T u) := by
  intro L1s L2s B1s B2s u
  rw [Cubic3.pencilCubic_eval, Cubic3.pencilCubic_eval,
      evalQuadric_pullbackQuadric3 h2, evalQuadric_pullbackQuadric3 h2]
  have hL : ∀ (L : Fin 3 → F), ∑ j : Fin 3, (∑ i : Fin 3, L i * T (Pi.single j 1) i) * u j =
      ∑ i : Fin 3, L i * T u i := fun L => by
    have hu : u = ∑ j : Fin 3, u j • Pi.single j (1 : F) := by funext k; simp [Pi.single_apply]
    conv_rhs => rw [hu, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hL L₁, hL L₂]

/-- Extending a linear equivalence `T : F³ ≃ₗ F³` to `K³ ≃ₗ K³` where `K = AlgebraicClosure F`. -/
noncomputable def extendEquiv3 (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    (Fin 3 → AlgebraicClosure F) ≃ₗ[AlgebraicClosure F] (Fin 3 → AlgebraicClosure F) := by
  let K := AlgebraicClosure F
  let f : F →+* K := algebraMap F K
  let M : Matrix (Fin 3) (Fin 3) K := fun i j => f (T (Pi.single j 1) i)
  let Minv : Matrix (Fin 3) (Fin 3) K := fun i j => f (T.symm (Pi.single j 1) i)
  have hMM : M * Minv = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [M, Minv, ← map_mul, ← map_sum]
    have hsum : ∑ j : Fin 3, T (Pi.single j 1) i * T.symm (Pi.single k 1) j =
        T (T.symm (Pi.single k 1)) i := by
      have hv : T.symm (Pi.single k 1) = ∑ j : Fin 3, T.symm (Pi.single k 1) j • Pi.single j (1 : F) := by
        funext r; simp [Pi.single_apply]
      conv_rhs => rw [hv, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hsum, T.apply_symm_apply, Pi.single_apply]
    by_cases hik : i = k <;> simp [hik]
  have hMinvM : Minv * M = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [M, Minv, ← map_mul, ← map_sum]
    have hsum : ∑ j : Fin 3, T.symm (Pi.single j 1) i * T (Pi.single k 1) j =
        T.symm (T (Pi.single k 1)) i := by
      have hv : T (Pi.single k 1) = ∑ j : Fin 3, T (Pi.single k 1) j • Pi.single j (1 : F) := by
        funext r; simp [Pi.single_apply]
      conv_rhs => rw [hv, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hsum, T.symm_apply_apply, Pi.single_apply]
    by_cases hik : i = k <;> simp [hik]
  exact LinearEquiv.ofLinearMap M.mulVecLin Minv.mulVecLin
    (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec, hMM])
    (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec, hMinvM])

lemma extendEquiv3_apply (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (u : Fin 3 → AlgebraicClosure F)
    (i : Fin 3) :
    extendEquiv3 T u i = ∑ j : Fin 3, algebraMap F (AlgebraicClosure F) (T (Pi.single j 1) i) * u j := rfl

lemma extendEquiv3_map (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (u : Fin 3 → F) :
    extendEquiv3 T (fun i => algebraMap F (AlgebraicClosure F) (u i)) =
      fun i => algebraMap F (AlgebraicClosure F) (T u i) := by
  funext i
  rw [extendEquiv3_apply]
  simp only [← map_mul, ← map_sum]
  congr 1
  have hu : u = ∑ j : Fin 3, u j • Pi.single j (1 : F) := by funext k; simp [Pi.single_apply]
  conv_rhs => rw [hu, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm (T (Pi.single j 1) i) (u j)

lemma pencilCubic_pullback_eval_alg (h2 : (2 : F) ≠ 0)
    {L₁ L₂ : Fin 3 → F} {B₁ B₂ : Quadric F 3}
    (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    let L1s : Fin 3 → F := fun j => ∑ i, L₁ i * T (Pi.single j 1) i
    let L2s : Fin 3 → F := fun j => ∑ i, L₂ i * T (Pi.single j 1) i
    let B1s := pullbackQuadric3 B₁ T
    let B2s := pullbackQuadric3 B₂ T
    ∀ u : Fin 3 → AlgebraicClosure F,
      ((Cubic3.pencilCubic L1s L2s B1s B2s).map (algebraMap F (AlgebraicClosure F))).eval u =
        ((Cubic3.pencilCubic L₁ L₂ B₁ B₂).map (algebraMap F (AlgebraicClosure F))).eval
          (extendEquiv3 T u) := by
  intro L1s L2s B1s B2s u
  classical
  -- Both sides are `Cubic3` evaluations in `u`; check via `pencilCubic_eval` on `L_i, B_i` mapped to `K`
  let K := AlgebraicClosure F
  let f : F →+* K := algebraMap F K
  have hmap_pc : ∀ (A₁ A₂ : Fin 3 → F) (D₁ D₂ : Quadric F 3) (v : Fin 3 → K),
      ((Cubic3.pencilCubic A₁ A₂ D₁ D₂).map f).eval v =
        (∑ i, f (A₁ i) * v i) * evalQuadric (fun p => f (D₂ p)) v -
        (∑ i, f (A₂ i) * v i) * evalQuadric (fun p => f (D₁ p)) v := by
    intro A₁ A₂ D₁ D₂ v
    have h := Cubic3.pencilCubic_eval (fun i => f (A₁ i)) (fun i => f (A₂ i))
      (fun p => f (D₁ p)) (fun p => f (D₂ p)) v
    convert h using 1
    simp only [Cubic3.pencilCubic, Cubic3.map, Cubic3.eval, map_sub, map_add, map_mul]
  rw [hmap_pc, hmap_pc]
  have hL : ∀ (L : Fin 3 → F),
      ∑ j : Fin 3, f (∑ i : Fin 3, L i * T (Pi.single j 1) i) * u j =
        ∑ i : Fin 3, f (L i) * extendEquiv3 T u i := fun L => by
    simp only [extendEquiv3_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hB : ∀ (B : Quadric F 3),
      evalQuadric (fun p => f (pullbackQuadric3 B T p)) u =
        evalQuadric (fun p => f (B p)) (extendEquiv3 T u) := fun B => by
    have h2K : (2 : K) ≠ 0 := fun h0 => h2 (f.injective (by simpa [map_ofNat] using h0))
    have hB_F : ∀ w : Fin 3 → F, evalQuadric (pullbackQuadric3 B T) w = evalQuadric B (T w) :=
      evalQuadric_pullbackQuadric3 h2 B T
    have hcoeff : ∀ p : QuadraticMonomial 3,
        f (pullbackQuadric3 B T p) =
          pullbackQuadric3 (fun q => f (B q)) (extendEquiv3 T) p := by
      have heq_on_F : ∀ w : Fin 3 → F,
          evalQuadric (fun p => f (pullbackQuadric3 B T p)) (fun i => f (w i)) =
            evalQuadric (pullbackQuadric3 (fun q => f (B q)) (extendEquiv3 T)) (fun i => f (w i)) := by
        intro w
        rw [evalQuadric_pullbackQuadric3 h2K, extendEquiv3_map]
        have := congrArg f (hB_F w)
        simpa only [evalQuadric, map_sum, map_mul] using this
      have h100 := heq_on_F ![1, 0, 0]; have h010 := heq_on_F ![0, 1, 0]; have h001 := heq_on_F ![0, 0, 1]
      have h110 := heq_on_F ![1, 1, 0]; have h101 := heq_on_F ![1, 0, 1]; have h011 := heq_on_F ![0, 1, 1]
      simp [Cubic3.evalQuadric_three_expand] at h100 h010 h001 h110 h101 h011
      intro ⟨⟨i, j⟩, hij⟩
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact h100
      · change f (pullbackQuadric3 B T ⟨(0, 1), by decide⟩) =
            pullbackQuadric3 (fun q => f (B q)) (extendEquiv3 T) ⟨(0, 1), by decide⟩
        linear_combination h110 - h100 - h010
      · change f (pullbackQuadric3 B T ⟨(0, 2), by decide⟩) =
            pullbackQuadric3 (fun q => f (B q)) (extendEquiv3 T) ⟨(0, 2), by decide⟩
        linear_combination h101 - h100 - h001
      · exact h010
      · change f (pullbackQuadric3 B T ⟨(1, 2), by decide⟩) =
            pullbackQuadric3 (fun q => f (B q)) (extendEquiv3 T) ⟨(1, 2), by decide⟩
        linear_combination h011 - h010 - h001
      · exact h001
    have hQeq : (fun p => f (pullbackQuadric3 B T p)) =
        pullbackQuadric3 (fun q => f (B q)) (extendEquiv3 T) := funext hcoeff
    rw [hQeq, evalQuadric_pullbackQuadric3 h2K]
  rw [hL L₁, hL L₂, hB B₁, hB B₂]

/-- If `C = z * q₂(x, y) + c₃(x, y)` is irreducible over `K`, then `q₂` and `c₃` have no common
nonzero root `(x, y) ∈ K²`. -/
private lemma no_common_root_of_irred_singular {K : Type*} [Field K]
    {q20 q21 q22 c30 c31 c32 c33 : K}
    {C : Cubic3 K}
    (hC_eq : ∀ u : Fin 3 → K,
      C.eval u = u 2 * (q20 * u 0 ^ 2 + q21 * u 0 * u 1 + q22 * u 1 ^ 2) +
        (c30 * u 0 ^ 3 + c31 * u 0 ^ 2 * u 1 + c32 * u 0 * u 1 ^ 2 + c33 * u 1 ^ 3))
    (h2 : (2 : K) ≠ 0) (hC_ne : C ≠ 0)
    (hirr : ∀ (M : Fin 3 → K) (CK : Quadric K 3), M ≠ 0 → CK ≠ 0 →
      ¬ (∀ u : Fin 3 → K, C.eval u = (∑ i, M i * u i) * evalQuadric CK u))
    {x y : K} (hxy : x ≠ 0 ∨ y ≠ 0)
    (hq : q20 * x ^ 2 + q21 * x * y + q22 * y ^ 2 = 0)
    (hc : c30 * x ^ 3 + c31 * x ^ 2 * y + c32 * x * y ^ 2 + c33 * y ^ 3 = 0) : False := by
  -- The line `y * u 0 - x * u 1 = 0` is the 2-plane spanned by `(x, y, 0)` and `(0, 0, 1)`
  have hli : LinearIndependent K ![![x, y, 0], ![0, 0, 1]] := by
    rw [Fintype.linearIndependent_iff]; intro c hsum i
    have h0 := congrFun hsum 0; have h1 := congrFun hsum 1; have h2' := congrFun hsum 2
    simp [Fin.sum_univ_two] at h0 h1 h2'
    have hc0 : c 0 = 0 := by
      rcases hxy with hx | hy
      · exact h0.resolve_right hx
      · exact h1.resolve_right hy
    fin_cases i <;> assumption
  have hvan : ∀ s t : K, C.eval (s • ![x, y, 0] + t • ![0, 0, 1]) = 0 := by
    intro s t
    rw [hC_eq]; simp
    linear_combination t * s ^ 2 * hq + s ^ 3 * hc
  obtain ⟨M, CK, hM_ne, hCK_ne, hfac⟩ := Cubic3.factors_of_vanish_plane h2 hC_ne hli hvan
  exact hirr M CK hM_ne hCK_ne hfac

set_option maxHeartbeats 2400000 in
private theorem elim_case3b_R0_eq_Q0
    (hodd : Odd (Fintype.card F)) (hq : 205 ≤ Fintype.card F) (hHR3 : HypothesisHR3.{u})
    (h2 : (2 : F) ≠ 0) {S1 : Finset (Fin 4 → F)} (harc1 : IsArc F S1)
    (hP1 : (![1, 0, 0, 0] : Fin 4 → F) ∈ S1)
    (hS : (Fintype.card F + 7) / 2 ≤ S1.card)
    (hrank1 : Module.finrank F (quadraticEvaluation (fun x : S1 => x.1)).range = 8)
    (L₁ L₂ : Fin 3 → F) (B₁ B₂ : Quadric F 3)
    (hS1_Q1 : ∀ v ∈ S1, v 0 * (∑ j, L₁ j * projFromE0 v j) + evalQuadric B₁ (projFromE0 v) = 0)
    (hS1_Q2 : ∀ v ∈ S1, v 0 * (∑ j, L₂ j * projFromE0 v j) + evalQuadric B₂ (projFromE0 v) = 0)
    (hF1_ne : Cubic3.pencilCubic L₁ L₂ B₁ B₂ ≠ 0)
    (hF1_irr : ∀ (M : Fin 3 → AlgebraicClosure F) (CK : Quadric (AlgebraicClosure F) 3),
      M ≠ 0 → CK ≠ 0 →
      ¬ (∀ u : Fin 3 → AlgebraicClosure F,
        ((Cubic3.pencilCubic L₁ L₂ B₁ B₂).map (algebraMap F (AlgebraicClosure F))).eval u =
          (∑ i, M i * u i) * evalQuadric CK u))
    (hc003 : (Cubic3.pencilCubic L₁ L₂ B₁ B₂).c003 = 0)
    (hc102 : (Cubic3.pencilCubic L₁ L₂ B₁ B₂).c102 = 0)
    (hc012 : (Cubic3.pencilCubic L₁ L₂ B₁ B₂).c012 = 0)
    (R₀ : Fin 3 → F) (hR0_def : R₀ = ![L₁ 1 * L₂ 2 - L₁ 2 * L₂ 1, L₁ 2 * L₂ 0 - L₁ 0 * L₂ 2, L₁ 0 * L₂ 1 - L₁ 1 * L₂ 0])
    (hR0_L1 : ∑ j : Fin 3, L₁ j * R₀ j = 0) (hR0_L2 : ∑ j : Fin 3, L₂ j * R₀ j = 0)
    (hR0_ne : R₀ ≠ 0) (hR0_eq_Q0 : R₀ 0 = 0 ∧ R₀ 1 = 0) : False := by
  classical
  let K := AlgebraicClosure F
  let f : F →+* K := algebraMap F K
  have h2K : (2 : K) ≠ 0 := fun h0 => h2 (f.injective (by simpa [map_ofNat] using h0))
  let F1 := Cubic3.pencilCubic L₁ L₂ B₁ B₂
  have hS1_card : S1.card = S1.card := rfl
  have hR0_2 : R₀ 2 ≠ 0 := by
    intro h2'; apply hR0_ne; funext i; fin_cases i <;> simp [hR0_eq_Q0.1, hR0_eq_Q0.2, h2']
  have hL1_2 : L₁ 2 = 0 := by
    simp [Fin.sum_univ_three, hR0_eq_Q0.1, hR0_eq_Q0.2] at hR0_L1
    exact hR0_L1.resolve_right hR0_2
  have hL2_2 : L₂ 2 = 0 := by
    simp [Fin.sum_univ_three, hR0_eq_Q0.1, hR0_eq_Q0.2] at hR0_L2
    exact hR0_L2.resolve_right hR0_2
  have hdet : L₁ 0 * L₂ 1 - L₁ 1 * L₂ 0 ≠ 0 := by rw [hR0_def] at hR0_2; simpa using hR0_2
  -- Change `(x, y)` coordinates via `T2` so `L₁' = ![1, 0, 0]`, `L₂' = ![0, 1, 0]`
  let T2lin : (Fin 3 → F) →ₗ[F] (Fin 3 → F) :=
    { toFun := fun u => ![(L₂ 1 * u 0 - L₁ 1 * u 1) / (L₁ 0 * L₂ 1 - L₁ 1 * L₂ 0),
        (-L₂ 0 * u 0 + L₁ 0 * u 1) / (L₁ 0 * L₂ 1 - L₁ 1 * L₂ 0), u 2]
      map_add' := fun x y => by funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by funext i; fin_cases i <;> simp <;> ring }
  have hT2inj : Function.Injective T2lin := by
    rw [injective_iff_map_eq_zero]; intro u hu
    have h0 := congrFun hu 0; have h1 := congrFun hu 1; have h2' := congrFun hu 2
    simp [T2lin] at h0 h1 h2'
    have ha : L₂ 1 * u 0 - L₁ 1 * u 1 = 0 := h0.resolve_right hdet
    have hb : -L₂ 0 * u 0 + L₁ 0 * u 1 = 0 := by have := h1.resolve_right hdet; linear_combination this
    have hu0 : u 0 = 0 := by
      have : (L₁ 0 * L₂ 1 - L₁ 1 * L₂ 0) * u 0 = 0 := by linear_combination L₁ 0 * ha + L₁ 1 * hb
      exact (mul_eq_zero.mp this).resolve_left hdet
    have hu1 : u 1 = 0 := by
      have : (L₁ 0 * L₂ 1 - L₁ 1 * L₂ 0) * u 1 = 0 := by linear_combination L₂ 0 * ha + L₂ 1 * hb
      exact (mul_eq_zero.mp this).resolve_left hdet
    funext i; fin_cases i <;> assumption
  let T2 : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) :=
    LinearEquiv.ofBijective T2lin ⟨hT2inj, LinearMap.surjective_of_injective hT2inj⟩
  let M4' := liftEquiv3to4 T2
  let S2 := S1.image M4'.symm
  have hP2 : (![1, 0, 0, 0] : Fin 4 → F) ∈ S2 := by
    refine Finset.mem_image.mpr ⟨![1, 0, 0, 0], hP1, ?_⟩
    apply M4'.injective; rw [M4'.apply_symm_apply]
    have h0 : projFromE0 (![1, 0, 0, 0] : Fin 4 → F) = 0 := by funext i; fin_cases i <;> rfl
    funext i; fin_cases i <;> simp [M4', liftEquiv3to4, h0]
  have harc2 : IsArc F S2 := harc1.map_linearEquiv M4'.symm
  have hS2_card : S2.card = S1.card := (Finset.card_image_of_injective S1 M4'.symm.injective).trans hS1_card
  have hrank2 : Module.finrank F (quadraticEvaluation (fun x : S2 => x.1)).range = 8 := by
    rw [quadraticEvaluation_finrank_map_linearEquiv M4'.symm]; exact hrank1
  let B1s := pullbackQuadric3 B₁ T2
  let B2s := pullbackQuadric3 B₂ T2
  have hL1_T2 : ∀ u : Fin 3 → F, ∑ j, L₁ j * T2 u j = u 0 := fun u => by
    change ∑ j, L₁ j * T2lin u j = u 0
    simp only [Fin.sum_univ_three, T2lin, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hL1_2]
    field_simp [hdet]; ring
  have hL2_T2 : ∀ u : Fin 3 → F, ∑ j, L₂ j * T2 u j = u 1 := fun u => by
    change ∑ j, L₂ j * T2lin u j = u 1
    rw [Fin.sum_univ_three]
    change L₂ 0 * ((L₂ 1 * u 0 - L₁ 1 * u 1) / (L₁ 0 * L₂ 1 - L₁ 1 * L₂ 0)) +
        L₂ 1 * ((-L₂ 0 * u 0 + L₁ 0 * u 1) / (L₁ 0 * L₂ 1 - L₁ 1 * L₂ 0)) + L₂ 2 * u 2 = u 1
    rw [hL2_2, zero_mul, add_zero, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]
    ring
  have hS2_Q1 : ∀ v ∈ S2, v 0 * v 1 + evalQuadric B1s (projFromE0 v) = 0 := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have hproj : T2 (projFromE0 (M4'.symm w)) = projFromE0 w := by
      have hmw := M4'.apply_symm_apply w
      funext i; fin_cases i
      · exact congrFun hmw 1
      · exact congrFun hmw 2
      · exact congrFun hmw 3
    have hv0 : M4'.symm w 0 = w 0 := by
      have := congrFun (M4'.apply_symm_apply w) 0; simpa [M4', liftEquiv3to4] using this.symm
    have h := hS1_Q1 w hw
    rw [← hproj, hL1_T2, ← evalQuadric_pullbackQuadric3 h2 B₁ T2] at h
    simpa [hv0, projFromE0, B1s] using h
  have hS2_Q2 : ∀ v ∈ S2, v 0 * v 2 + evalQuadric B2s (projFromE0 v) = 0 := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have hproj : T2 (projFromE0 (M4'.symm w)) = projFromE0 w := by
      have hmw := M4'.apply_symm_apply w
      funext i; fin_cases i
      · exact congrFun hmw 1
      · exact congrFun hmw 2
      · exact congrFun hmw 3
    have hv0 : M4'.symm w 0 = w 0 := by
      have := congrFun (M4'.apply_symm_apply w) 0; simpa [M4', liftEquiv3to4] using this.symm
    have h := hS1_Q2 w hw
    rw [← hproj, hL2_T2, ← evalQuadric_pullbackQuadric3 h2 B₂ T2] at h
    simpa [hv0, projFromE0, B2s] using h
  -- `F2 = x * B2s - y * B1s` is `F1 ∘ T2`, still singular at `![0, 0, 1]` and irreducible over `K`
  let F2 := Cubic3.pencilCubic ![1, 0, 0] ![0, 1, 0] B1s B2s
  have hF2_eval : ∀ u, F2.eval u = F1.eval (T2 u) := fun u => by
    rw [Cubic3.pencilCubic_eval, Cubic3.pencilCubic_eval, evalQuadric_pullbackQuadric3 h2,
        evalQuadric_pullbackQuadric3 h2, hL1_T2, hL2_T2]
    simp [Fin.sum_univ_three]
  have hF2_eval_K : ∀ u : Fin 3 → K, (F2.map f).eval u = (F1.map f).eval (extendEquiv3 T2 u) := by
    have hL1_eq : (fun j => ∑ i, L₁ i * T2 (Pi.single j 1) i) = ![1, 0, 0] := by
      funext j; fin_cases j
      · simpa using hL1_T2 (Pi.single 0 1)
      · simpa using hL1_T2 (Pi.single 1 1)
      · simpa using hL1_T2 (Pi.single 2 1)
    have hL2_eq : (fun j => ∑ i, L₂ i * T2 (Pi.single j 1) i) = ![0, 1, 0] := by
      funext j; fin_cases j
      · simpa using hL2_T2 (Pi.single 0 1)
      · simpa using hL2_T2 (Pi.single 1 1)
      · simpa using hL2_T2 (Pi.single 2 1)
    intro u
    have := pencilCubic_pullback_eval_alg h2 (L₁ := L₁) (L₂ := L₂) (B₁ := B₁) (B₂ := B₂) T2 u
    rw [hL1_eq, hL2_eq] at this; exact this
  -- Since `F1.c003 = F1.c102 = F1.c012 = 0` and `T2` fixes `z` (`T2 ![x, y, z] 2 = z`),
  -- `F2` has no `z^3, x z^2, y z^2` terms, forcing `B1s(0,0,1) = B2s(0,0,1) = 0`!
  have hB1s22 : B1s ⟨(2, 2), by decide⟩ = 0 := by
    have h1 := hF2_eval ![0, 1, 1]; have h2' := hF2_eval ![0, 1, -1]
    have hT2_2 : ∀ x y z : F, T2 ![x, y, z] 2 = z := fun _ _ _ => rfl
    have hF1_form : ∀ u : Fin 3 → F, F1.eval u =
        u 2 * (F1.c201 * u 0 ^ 2 + F1.c111 * u 0 * u 1 + F1.c021 * u 1 ^ 2) +
        (F1.c300 * u 0 ^ 3 + F1.c210 * u 0 ^ 2 * u 1 + F1.c120 * u 0 * u 1 ^ 2 + F1.c030 * u 1 ^ 3) := by
      intro u; dsimp only [F1]; simp only [Cubic3.eval, hc003, hc102, hc012]; ring
    have hF2_z2 : F2.eval ![0, 1, 1] + F2.eval ![0, 1, -1] = 2 * F2.eval ![0, 1, 0] := by
      rw [h1, h2', hF2_eval, hF1_form, hF1_form, hF1_form]
      have hx : T2 ![0, 1, 1] 0 = T2 ![0, 1, 0] 0 ∧ T2 ![0, 1, -1] 0 = T2 ![0, 1, 0] 0 := ⟨rfl, rfl⟩
      have hy : T2 ![0, 1, 1] 1 = T2 ![0, 1, 0] 1 ∧ T2 ![0, 1, -1] 1 = T2 ![0, 1, 0] 1 := ⟨rfl, rfl⟩
      rw [hx.1, hx.2, hy.1, hy.2, hT2_2, hT2_2, hT2_2]; ring
    simp only [F2, Cubic3.pencilCubic_eval, Cubic3.evalQuadric_three_expand] at hF2_z2
    simp [Fin.sum_univ_three] at hF2_z2
    have : 2 * B1s ⟨(2, 2), by decide⟩ = 0 := by linear_combination -hF2_z2
    exact (mul_eq_zero.mp this).resolve_left h2
  have hB2s22 : B2s ⟨(2, 2), by decide⟩ = 0 := by
    have h1 := hF2_eval ![1, 0, 1]; have h2' := hF2_eval ![1, 0, -1]
    have hT2_2 : ∀ x y z : F, T2 ![x, y, z] 2 = z := fun _ _ _ => rfl
    have hF1_form : ∀ u : Fin 3 → F, F1.eval u =
        u 2 * (F1.c201 * u 0 ^ 2 + F1.c111 * u 0 * u 1 + F1.c021 * u 1 ^ 2) +
        (F1.c300 * u 0 ^ 3 + F1.c210 * u 0 ^ 2 * u 1 + F1.c120 * u 0 * u 1 ^ 2 + F1.c030 * u 1 ^ 3) := by
      intro u; dsimp only [F1]; simp only [Cubic3.eval, hc003, hc102, hc012]; ring
    have hF2_z2 : F2.eval ![1, 0, 1] + F2.eval ![1, 0, -1] = 2 * F2.eval ![1, 0, 0] := by
      rw [h1, h2', hF2_eval, hF1_form, hF1_form, hF1_form]
      have hx : T2 ![1, 0, 1] 0 = T2 ![1, 0, 0] 0 ∧ T2 ![1, 0, -1] 0 = T2 ![1, 0, 0] 0 := ⟨rfl, rfl⟩
      have hy : T2 ![1, 0, 1] 1 = T2 ![1, 0, 0] 1 ∧ T2 ![1, 0, -1] 1 = T2 ![1, 0, 0] 1 := ⟨rfl, rfl⟩
      rw [hx.1, hx.2, hy.1, hy.2, hT2_2, hT2_2, hT2_2]; ring
    simp only [F2, Cubic3.pencilCubic_eval, Cubic3.evalQuadric_three_expand] at hF2_z2
    simp [Fin.sum_univ_three] at hF2_z2
    have : 2 * B2s ⟨(2, 2), by decide⟩ = 0 := by linear_combination hF2_z2
    exact (mul_eq_zero.mp this).resolve_left h2
  -- Explicit coefficients of `q₂(x, y)`, `c₃(x, y)`, `h₃(x, y)`
  let β10 := B1s ⟨(0, 2), by decide⟩; let β11 := B1s ⟨(1, 2), by decide⟩
  let β20 := B2s ⟨(0, 2), by decide⟩; let β21 := B2s ⟨(1, 2), by decide⟩
  let γ10 := B1s ⟨(0, 0), by decide⟩; let γ11 := B1s ⟨(0, 1), by decide⟩; let γ12 := B1s ⟨(1, 1), by decide⟩
  let γ20 := B2s ⟨(0, 0), by decide⟩; let γ21 := B2s ⟨(0, 1), by decide⟩; let γ22 := B2s ⟨(1, 1), by decide⟩
  let q20 := β20; let q21 := β21 - β10; let q22 := -β11
  let c30 := γ20; let c31 := γ21 - γ10; let c32 := γ22 - γ11; let c33 := -γ12
  let h30 := γ10 * β20 - β10 * γ20
  let h31 := γ10 * β21 + γ11 * β20 - β10 * γ21 - β11 * γ20
  let h32 := γ11 * β21 + γ12 * β20 - β10 * γ22 - β11 * γ21
  let h33 := γ12 * β21 - β11 * γ22
  have hF2_form : ∀ u : Fin 3 → F, F2.eval u =
      u 2 * (q20 * u 0 ^ 2 + q21 * u 0 * u 1 + q22 * u 1 ^ 2) +
      (c30 * u 0 ^ 3 + c31 * u 0 ^ 2 * u 1 + c32 * u 0 * u 1 ^ 2 + c33 * u 1 ^ 3) := by
    intro u; rw [Cubic3.pencilCubic_eval, Cubic3.evalQuadric_three_expand, Cubic3.evalQuadric_three_expand]
    simp [Fin.sum_univ_three, hB1s22, hB2s22]
    dsimp only [q20, q21, q22, c30, c31, c32, c33, β10, β11, β20, β21, γ10, γ11, γ12, γ20, γ21, γ22]
    ring
  have hF2_K_ne : F2.map f ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := Cubic3.exists_eval_ne_zero h2 hF1_ne
    have := hF2_eval (T2.symm u); rw [T2.apply_symm_apply] at this
    have hfu : (F2.map f).eval (fun i => f (T2.symm u i)) = f (F2.eval (T2.symm u)) := by
      simp only [Cubic3.eval, Cubic3.map, map_add, map_mul, map_pow]
    rw [h0] at hfu; simp only [Cubic3.eval, Cubic3.zero_eq_zero, Cubic3.zero, zero_mul, add_zero] at hfu
    exact hu (this ▸ f.injective (by rw [map_zero]; exact hfu.symm))
  have hF2_K_irr : ∀ (M : Fin 3 → K) (CK : Quadric K 3), M ≠ 0 → CK ≠ 0 →
      ¬ (∀ u : Fin 3 → K, (F2.map f).eval u = (∑ i, M i * u i) * evalQuadric CK u) := by
    intro M CK hM_ne hCK_ne hfac
    let TK := extendEquiv3 T2
    let M' : Fin 3 → K := fun j => ∑ i, M i * TK.symm (Pi.single j 1) i
    let CK' := pullbackQuadric3 CK TK.symm
    have hM'_eval : ∀ u : Fin 3 → K, ∑ j, M' j * u j = ∑ i, M i * TK.symm u i := fun u => by
      have hu : u = ∑ j : Fin 3, u j • Pi.single j (1 : K) := by funext k; simp [Pi.single_apply]
      conv_rhs => rw [hu, map_sum]
      simp only [M', Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hM'_ne : M' ≠ 0 := by
      intro h0; apply hM_ne; funext k
      have hspec := hM'_eval (TK (Pi.single k 1))
      rw [TK.symm_apply_apply] at hspec; simp [h0, Pi.single_apply] at hspec; exact hspec.symm
    have hCK'_ne : CK' ≠ 0 := by
      intro h0
      obtain ⟨u, hu⟩ := Cubic3.exists_eval_ne_zero h2K hF2_K_ne
      have h1 := hfac u
      have h2' := evalQuadric_pullbackQuadric3 h2K CK TK.symm (TK u)
      rw [show pullbackQuadric3 CK TK.symm = 0 from h0, TK.symm_apply_apply] at h2'; simp [evalQuadric] at h2'
      rw [h1, evalQuadric, ← h2', mul_zero] at hu; exact hu rfl
    refine hF1_irr M' CK' hM'_ne hCK'_ne fun u => ?_
    have h1 := hF2_eval_K (TK.symm u); rw [TK.apply_symm_apply] at h1
    rw [← h1, hfac (TK.symm u), hM'_eval u, evalQuadric_pullbackQuadric3 h2K]
  have hno_common : ∀ x y : F, (x ≠ 0 ∨ y ≠ 0) →
      ¬ (q20 * x ^ 2 + q21 * x * y + q22 * y ^ 2 = 0 ∧
         c30 * x ^ 3 + c31 * x ^ 2 * y + c32 * x * y ^ 2 + c33 * y ^ 3 = 0) := by
    intro x y hxy ⟨hq0, hc0⟩
    have hF2_K_form : ∀ u : Fin 3 → K, (F2.map f).eval u =
        u 2 * (f q20 * u 0 ^ 2 + f q21 * u 0 * u 1 + f q22 * u 1 ^ 2) +
        (f c30 * u 0 ^ 3 + f c31 * u 0 ^ 2 * u 1 + f c32 * u 0 * u 1 ^ 2 + f c33 * u 1 ^ 3) := by
      intro u
      have h1 := Cubic3.pencilCubic_eval (fun i => f (![1, 0, 0] i)) (fun i => f (![0, 1, 0] i))
        (fun p => f (B1s p)) (fun p => f (B2s p)) u
      have h2' : (F2.map f).eval u = (Cubic3.pencilCubic (fun i => f (![1, 0, 0] i))
          (fun i => f (![0, 1, 0] i)) (fun p => f (B1s p)) (fun p => f (B2s p))).eval u := by
        simp only [F2, Cubic3.pencilCubic, Cubic3.map, Cubic3.eval, map_sub, map_add, map_mul]
      rw [h2', h1, Cubic3.evalQuadric_three_expand, Cubic3.evalQuadric_three_expand]
      simp [Fin.sum_univ_three, hB1s22, hB2s22]
      dsimp only [q20, q21, q22, c30, c31, c32, c33, β10, β11, β20, β21, γ10, γ11, γ12, γ20, γ21, γ22]
      simp only [map_sub, map_neg]; ring
    exact no_common_root_of_irred_singular hF2_K_form h2K hF2_K_ne hF2_K_irr
      (hxy.imp (fun hx h => hx (f.injective (by simpa using h)))
               (fun hy h => hy (f.injective (by simpa using h))))
      (by have := congrArg f hq0; simpa only [map_add, map_mul, map_pow, map_zero] using this)
      (by have := congrArg f hc0; simpa only [map_add, map_mul, map_pow, map_zero] using this)
  -- `S2_good = {v ∈ S2.erase P | v 1 ≠ 0 ∨ v 2 ≠ 0}` has size `≥ n - 2 ≥ (q + 3)/2`
  let S2' := S2.erase ![1, 0, 0, 0]
  let S2_bad := S2'.filter (fun v => v 1 = 0 ∧ v 2 = 0)
  have hbad_card : S2_bad.card ≤ 1 := by
    -- Any `v ∈ S2_bad` lies on the line `span{![1,0,0,0], ![0,0,0,1]}` alongside `P`
    let L : Submodule F (Fin 4 → F) := Submodule.span F {![1, 0, 0, 0], ![0, 0, 0, 1]}
    have hL_dim : Module.finrank F L = 2 := by
      have hli : LinearIndependent F ![(![1, 0, 0, 0] : Fin 4 → F), ![0, 0, 0, 1]] := by
        rw [Fintype.linearIndependent_iff]; intro c hc i
        have h0 := congrFun hc 0; have h3 := congrFun hc 3
        simp [Fin.sum_univ_two] at h0 h3; fin_cases i <;> assumption
      have hsp : L = Submodule.span F (Set.range ![(![1, 0, 0, 0] : Fin 4 → F), ![0, 0, 0, 1]]) := by
        dsimp only [L]; congr 1; ext x; simp; exact or_comm
      rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
    have hle2 := line_card_le_two_of_arc harc2 L hL_dim
    have hsub : insert ![1, 0, 0, 0] S2_bad ⊆ S2.filter (fun v => v ∈ L) := by
      intro v hv
      rw [Finset.mem_insert] at hv; rw [Finset.mem_filter]
      rcases hv with rfl | hv
      · exact ⟨hP2, Submodule.subset_span (by simp)⟩
      · have hv' := (Finset.mem_filter.mp hv).1
        have hv12 := (Finset.mem_filter.mp hv).2
        refine ⟨(Finset.mem_erase.mp hv').2, ?_⟩
        have hv_eq : v = v 0 • ![1, 0, 0, 0] + v 3 • ![0, 0, 0, 1] := by
          funext i; fin_cases i <;> simp [hv12.1, hv12.2]
        rw [hv_eq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hnotmem : (![1, 0, 0, 0] : Fin 4 → F) ∉ S2_bad := fun h =>
      (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem] at this; omega
  let S2_good := S2'.filter (fun v => ¬ (v 1 = 0 ∧ v 2 = 0))
  have hgood_card : S1.card - 2 ≤ S2_good.card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := S2') (p := fun v => v 1 = 0 ∧ v 2 = 0)
    have hS2'_card : S2'.card = S1.card - 1 := by
      dsimp only [S2']; rw [Finset.card_erase_of_mem hP2, hS2_card]
    dsimp only [S2_bad, S2_good] at hbad_card ⊢; omega
  -- Linear map `Mlin : F⁴ →ₗ F⁴` representing `(-h₃, s q₂, t q₂, -c₃)` in the basis `(s³, s²t, st², t³)`
  let Mlin : (Fin 4 → F) →ₗ[F] (Fin 4 → F) :=
    { toFun := fun v =>
        ![-(h30 * v 0 + h31 * v 1 + h32 * v 2 + h33 * v 3),
          q20 * v 0 + q21 * v 1 + q22 * v 2,
          q20 * v 1 + q21 * v 2 + q22 * v 3,
          -(c30 * v 0 + c31 * v 1 + c32 * v 2 + c33 * v 3)]
      map_add' := fun x y => by funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by funext i; fin_cases i <;> simp <;> ring }
  -- Every `v ∈ S2_good` is a nonzero multiple of `Mlin (rncPoint 4 t_v)` for a unique `t_v : Option F`
  have hparam : ∀ v ∈ S2_good, ∃ (t : Option F) (c : F), c ≠ 0 ∧ v = c • Mlin (rncPoint F 4 t) := by
    intro v hv
    have hvS2' := (Finset.mem_filter.mp hv).1
    have hvS2 := (Finset.mem_erase.mp hvS2').2
    have hv12 : v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      have := (Finset.mem_filter.mp hv).2; tauto
    have hQ1v := hS2_Q1 v hvS2; have hQ2v := hS2_Q2 v hvS2
    have hFv : F2.eval (projFromE0 v) = 0 := by
      rw [Cubic3.pencilCubic_eval]; simp [Fin.sum_univ_three]
      change v 1 * evalQuadric B2s (projFromE0 v) - v 2 * evalQuadric B1s (projFromE0 v) = 0
      linear_combination v 1 * hQ2v - v 2 * hQ1v
    rw [hF2_form] at hFv
    simp [projFromE0] at hFv
    have hqv_ne : q20 * v 1 ^ 2 + q21 * v 1 * v 2 + q22 * v 2 ^ 2 ≠ 0 := by
      intro hq0
      have hc0 : c30 * v 1 ^ 3 + c31 * v 1 ^ 2 * v 2 + c32 * v 1 * v 2 ^ 2 + c33 * v 2 ^ 3 = 0 := by
        linear_combination hFv - v 3 * hq0
      exact hno_common (v 1) (v 2) hv12 ⟨hq0, hc0⟩
    -- Key identity: `v 0 * q₂(v1, v2) + h₃(v1, v2) = 0`
    have hv0_id : v 0 * (q20 * v 1 ^ 2 + q21 * v 1 * v 2 + q22 * v 2 ^ 2) +
        (h30 * v 1 ^ 3 + h31 * v 1 ^ 2 * v 2 + h32 * v 1 * v 2 ^ 2 + h33 * v 2 ^ 3) = 0 := by
      rw [Cubic3.evalQuadric_three_expand] at hQ1v hQ2v
      simp [projFromE0, hB1s22, hB2s22] at hQ1v hQ2v
      have hkey1 : v 1 * (v 0 * (q20 * v 1 ^ 2 + q21 * v 1 * v 2 + q22 * v 2 ^ 2) +
          (h30 * v 1 ^ 3 + h31 * v 1 ^ 2 * v 2 + h32 * v 1 * v 2 ^ 2 + h33 * v 2 ^ 3)) = 0 := by
        have : v 1 * (v 0 * (q20 * v 1 ^ 2 + q21 * v 1 * v 2 + q22 * v 2 ^ 2) +
            (h30 * v 1 ^ 3 + h31 * v 1 ^ 2 * v 2 + h32 * v 1 * v 2 ^ 2 + h33 * v 2 ^ 3)) =
            (q20 * v 1 ^ 2 + q21 * v 1 * v 2 + q22 * v 2 ^ 2) *
              (v 0 * v 1 + (γ10 * v 1 ^ 2 + γ11 * v 1 * v 2 + β10 * v 1 * v 3 +
                γ12 * v 2 ^ 2 + β11 * v 2 * v 3)) -
            (β10 * v 1 + β11 * v 2) *
              (v 3 * (q20 * v 1 ^ 2 + q21 * v 1 * v 2 + q22 * v 2 ^ 2) +
                (c30 * v 1 ^ 3 + c31 * v 1 ^ 2 * v 2 + c32 * v 1 * v 2 ^ 2 + c33 * v 2 ^ 3)) := by
          dsimp only [q20, q21, q22, c30, c31, c32, c33, h30, h31, h32, h33,
            β10, β11, β20, β21, γ10, γ11, γ12, γ20, γ21, γ22]; ring
        linear_combination (q20 * v 1 ^ 2 + q21 * v 1 * v 2 + q22 * v 2 ^ 2) * hQ1v -
          (β10 * v 1 + β11 * v 2) * hFv + this
      have hkey2 : v 2 * (v 0 * (q20 * v 1 ^ 2 + q21 * v 1 * v 2 + q22 * v 2 ^ 2) +
          (h30 * v 1 ^ 3 + h31 * v 1 ^ 2 * v 2 + h32 * v 1 * v 2 ^ 2 + h33 * v 2 ^ 3)) = 0 := by
        have : v 2 * (v 0 * (q20 * v 1 ^ 2 + q21 * v 1 * v 2 + q22 * v 2 ^ 2) +
            (h30 * v 1 ^ 3 + h31 * v 1 ^ 2 * v 2 + h32 * v 1 * v 2 ^ 2 + h33 * v 2 ^ 3)) =
            (q20 * v 1 ^ 2 + q21 * v 1 * v 2 + q22 * v 2 ^ 2) *
              (v 0 * v 2 + (γ20 * v 1 ^ 2 + γ21 * v 1 * v 2 + β20 * v 1 * v 3 +
                γ22 * v 2 ^ 2 + β21 * v 2 * v 3)) -
            (β20 * v 1 + β21 * v 2) *
              (v 3 * (q20 * v 1 ^ 2 + q21 * v 1 * v 2 + q22 * v 2 ^ 2) +
                (c30 * v 1 ^ 3 + c31 * v 1 ^ 2 * v 2 + c32 * v 1 * v 2 ^ 2 + c33 * v 2 ^ 3)) := by
          dsimp only [q20, q21, q22, c30, c31, c32, c33, h30, h31, h32, h33,
            β10, β11, β20, β21, γ10, γ11, γ12, γ20, γ21, γ22]; ring
        linear_combination (q20 * v 1 ^ 2 + q21 * v 1 * v 2 + q22 * v 2 ^ 2) * hQ2v -
          (β20 * v 1 + β21 * v 2) * hFv + this
      rcases hv12 with hv1 | hv2
      · exact (mul_eq_zero.mp hkey1).resolve_left hv1
      · exact (mul_eq_zero.mp hkey2).resolve_left hv2
    by_cases hv1 : v 1 = 0
    · have hv2 : v 2 ≠ 0 := hv12.resolve_left (not_not.mpr hv1)
      have hq22 : q22 ≠ 0 := by
        intro h0; apply hqv_ne; simp [hv1, h0]
      refine ⟨none, v 2 / q22, div_ne_zero hv2 hq22, ?_⟩
      funext i; fin_cases i
      · simp [Mlin, rncPoint]; rw [hv1] at hv0_id
        have : v 0 * q22 + h33 * v 2 = 0 := by
          have : v 2 ^ 2 * (v 0 * q22 + h33 * v 2) = 0 := by linear_combination hv0_id
          exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hv2)
        field_simp [hq22]; linear_combination this
      · simp [Mlin, rncPoint, hv1]
      · simp [Mlin, rncPoint]; field_simp [hq22]
      · simp [Mlin, rncPoint]; rw [hv1] at hFv
        have : v 3 * q22 + c33 * v 2 = 0 := by
          have : v 2 ^ 2 * (v 3 * q22 + c33 * v 2) = 0 := by linear_combination hFv
          exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hv2)
        field_simp [hq22]; linear_combination this
    · let x : F := v 2 / v 1
      have hqx_ne : q20 + q21 * x + q22 * x ^ 2 ≠ 0 := by
        intro h0; apply hqv_ne
        have : q20 * v 1 ^ 2 + q21 * v 1 * v 2 + q22 * v 2 ^ 2 =
            v 1 ^ 2 * (q20 + q21 * x + q22 * x ^ 2) := by dsimp only [x]; field_simp [hv1]
        rw [this, h0, mul_zero]
      refine ⟨some x, v 1 / (q20 + q21 * x + q22 * x ^ 2), div_ne_zero hv1 hqx_ne, ?_⟩
      have h0x : rncPoint F 4 (some x) 0 = 1 := by simp [rncPoint]
      have h1x : rncPoint F 4 (some x) 1 = x := by simp [rncPoint]
      have h2x : rncPoint F 4 (some x) 2 = x ^ 2 := by simp [rncPoint]
      have h3x : rncPoint F 4 (some x) 3 = x ^ 3 := by simp [rncPoint]
      funext i; fin_cases i
      · change v 0 = v 1 / (q20 + q21 * x + q22 * x ^ 2) *
          -(h30 * rncPoint F 4 (some x) 0 + h31 * rncPoint F 4 (some x) 1 +
            h32 * rncPoint F 4 (some x) 2 + h33 * rncPoint F 4 (some x) 3)
        rw [h0x, h1x, h2x, h3x, div_mul_eq_mul_div, eq_div_iff hqx_ne]
        have hx1 : v 2 = v 1 * x := by dsimp only [x]; field_simp [hv1]
        have hv0' : v 1 ^ 2 * (v 0 * (q20 + q21 * x + q22 * x ^ 2) +
            v 1 * (h30 * 1 + h31 * x + h32 * x ^ 2 + h33 * x ^ 3)) = 0 := by
          rw [hx1] at hv0_id; linear_combination hv0_id
        have h0 := (mul_eq_zero.mp hv0').resolve_left (pow_ne_zero 2 hv1)
        linear_combination h0
      · change v 1 = v 1 / (q20 + q21 * x + q22 * x ^ 2) *
          (q20 * rncPoint F 4 (some x) 0 + q21 * rncPoint F 4 (some x) 1 +
            q22 * rncPoint F 4 (some x) 2)
        rw [h0x, h1x, h2x, div_mul_eq_mul_div, eq_div_iff hqx_ne]; ring
      · change v 2 = v 1 / (q20 + q21 * x + q22 * x ^ 2) *
          (q20 * rncPoint F 4 (some x) 1 + q21 * rncPoint F 4 (some x) 2 +
            q22 * rncPoint F 4 (some x) 3)
        rw [h1x, h2x, h3x, div_mul_eq_mul_div, eq_div_iff hqx_ne]
        have hx1 : v 2 = v 1 * x := by dsimp only [x]; field_simp [hv1]
        rw [hx1]; ring
      · change v 3 = v 1 / (q20 + q21 * x + q22 * x ^ 2) *
          -(c30 * rncPoint F 4 (some x) 0 + c31 * rncPoint F 4 (some x) 1 +
            c32 * rncPoint F 4 (some x) 2 + c33 * rncPoint F 4 (some x) 3)
        rw [h0x, h1x, h2x, h3x, div_mul_eq_mul_div, eq_div_iff hqx_ne]
        have hx1 : v 2 = v 1 * x := by dsimp only [x]; field_simp [hv1]
        have hFv' : v 1 ^ 2 * (v 3 * (q20 + q21 * x + q22 * x ^ 2) +
            v 1 * (c30 * 1 + c31 * x + c32 * x ^ 2 + c33 * x ^ 3)) = 0 := by
          rw [hx1] at hFv; linear_combination hFv
        have h0 := (mul_eq_zero.mp hFv').resolve_left (pow_ne_zero 2 hv1)
        linear_combination h0
  -- Check injectivity of `Mlin`
  by_cases hMinj : Function.Injective Mlin
  · let Meq : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F) :=
      LinearEquiv.ofBijective Mlin ⟨hMinj, LinearMap.surjective_of_injective hMinj⟩
    -- Map `S2_good` to `Tset : Finset (Option F)`
    let tOf : (Fin 4 → F) → Option F := fun v => if v 1 = 0 then none else some (v 2 / v 1)
    have htOf_inj : Set.InjOn tOf (S2_good : Set (Fin 4 → F)) := by
      intro v hv w hw hvw
      obtain ⟨tv, cv, hcv, hveq⟩ := hparam v hv
      obtain ⟨tw, cw, hcw, hweq⟩ := hparam w hw
      have htv : tOf v = tv := by
        cases tv with
        | none =>
          have hv1 : v 1 = 0 := by have := congrFun hveq 1; simpa [Mlin, rncPoint] using this
          simp [tOf, hv1]
        | some x =>
          have hv1 : v 1 = cv * (q20 + q21 * x + q22 * x ^ 2) := by
            have := congrFun hveq 1; simpa [Mlin, rncPoint] using this
          have hv2 : v 2 = cv * (q20 * x + q21 * x ^ 2 + q22 * x ^ 3) := by
            have := congrFun hveq 2; simpa [Mlin, rncPoint] using this
          have hqx : q20 + q21 * x + q22 * x ^ 2 ≠ 0 := by
            intro h0
            have hv1' : v 1 = 0 := by rw [hv1, h0, mul_zero]
            have hv2' : v 2 = 0 := by rw [hv2]; linear_combination cv * x * h0
            exact (Finset.mem_filter.mp hv).2 ⟨hv1', hv2'⟩
          have hv1_ne : v 1 ≠ 0 := by rw [hv1]; exact mul_ne_zero hcv hqx
          simp only [tOf, hv1_ne, ↓reduceIte, Option.some.injEq]
          rw [hv1, hv2]
          have hfac : cv * (q20 * x + q21 * x ^ 2 + q22 * x ^ 3) = x * (cv * (q20 + q21 * x + q22 * x ^ 2)) := by ring
          rw [hfac, mul_div_cancel_right₀ _ (mul_ne_zero hcv hqx)]
      have htw : tOf w = tw := by
        cases tw with
        | none =>
          have hw1 : w 1 = 0 := by have := congrFun hweq 1; simpa [Mlin, rncPoint] using this
          simp [tOf, hw1]
        | some x =>
          have hw1 : w 1 = cw * (q20 + q21 * x + q22 * x ^ 2) := by
            have := congrFun hweq 1; simpa [Mlin, rncPoint] using this
          have hw2 : w 2 = cw * (q20 * x + q21 * x ^ 2 + q22 * x ^ 3) := by
            have := congrFun hweq 2; simpa [Mlin, rncPoint] using this
          have hqx : q20 + q21 * x + q22 * x ^ 2 ≠ 0 := by
            intro h0
            have hw1' : w 1 = 0 := by rw [hw1, h0, mul_zero]
            have hw2' : w 2 = 0 := by rw [hw2]; linear_combination cw * x * h0
            exact (Finset.mem_filter.mp hw).2 ⟨hw1', hw2'⟩
          have hw1_ne : w 1 ≠ 0 := by rw [hw1]; exact mul_ne_zero hcw hqx
          simp only [tOf, hw1_ne, ↓reduceIte, Option.some.injEq]
          rw [hw1, hw2]
          have hfac : cw * (q20 * x + q21 * x ^ 2 + q22 * x ^ 3) = x * (cw * (q20 + q21 * x + q22 * x ^ 2)) := by ring
          rw [hfac, mul_div_cancel_right₀ _ (mul_ne_zero hcw hqx)]
      rw [htv, htw] at hvw; subst hvw
      -- `v = cv • Mlin(rncPoint 4 tv)` and `w = cw • Mlin(rncPoint 4 tv)` in an arc `S2` → `v = w`
      by_contra hne
      have hvS2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).2
      have hwS2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2
      have hsub : ({v, w} : Finset (Fin 4 → F)) ⊆ S2 := by
        intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
      have hcard : ({v, w} : Finset (Fin 4 → F)).card ≤ 4 := by
        rw [Finset.card_pair hne]; omega
      have hli := harc2 {v, w} hsub hcard
      let xv : ({v, w} : Finset (Fin 4 → F)) := ⟨v, by simp⟩
      let xw : ({v, w} : Finset (Fin 4 → F)) := ⟨w, by simp⟩
      have hxne : xv ≠ xw := fun h => hne (congrArg Subtype.val h)
      have huniv : (Finset.univ : Finset ({v, w} : Finset (Fin 4 → F))) = {xv, xw} := by
        ext ⟨z, hz⟩; simp [xv, xw] at hz ⊢; exact ⟨fun h => h.imp id Eq.symm, fun h => h.imp id Eq.symm⟩
      have hprop : v = (cv / cw) • w := by
        rw [hveq, hweq, smul_smul]; congr 1; field_simp [hcw]
      have h0' := Fintype.linearIndependent_iff.mp hli (fun z => if z = xv then 1 else -(cv / cw)) (by
        rw [huniv, Finset.sum_pair hxne]
        simp only [ite_true, ite_false, hxne.symm, one_smul, neg_smul]
        change v + -((cv / cw) • w) = 0; rw [← sub_eq_add_neg, sub_eq_zero]; exact hprop) xv
      simp at h0'
    let Tset := S2_good.image tOf
    have hTset_card : (Fintype.card F + 3) / 2 ≤ Tset.card := by
      rw [Finset.card_image_of_injOn htOf_inj]; omega
    -- `Meq.symm ![1, 0, 0, 0] ∉ rationalNormalCone 3` because `q₂, c₃` have no common root!
    have hP_not_rnc : Meq.symm ![1, 0, 0, 0] ∉ rationalNormalCone 3 := by
      rintro (⟨c, x, hcx⟩ | hinf)
      · have hc_ne : c ≠ 0 := by
          intro hc0
          have h0 : Meq.symm ![1, 0, 0, 0] = 0 := by funext i; simp [hcx i, hc0]
          have := congrArg Meq h0; rw [Meq.apply_symm_apply, map_zero] at this
          have := congrFun this 0; simp at this
        have hMeq : Meq (c • rncPoint F 4 (some x)) = ![1, 0, 0, 0] := by
          have heq : c • rncPoint F 4 (some x) = Meq.symm ![1, 0, 0, 0] := by
            funext i; fin_cases i <;> simp [rncPoint, hcx]
          rw [heq, Meq.apply_symm_apply]
        have h1 := congrFun hMeq 1; have h3 := congrFun hMeq 3
        simp [Meq, Mlin, rncPoint] at h1 h3
        have hq0 : q20 + q21 * x + q22 * x ^ 2 = 0 := h1.resolve_left hc_ne
        have hc0 : c30 + c31 * x + c32 * x ^ 2 + c33 * x ^ 3 = 0 := by
          have := h3.resolve_left hc_ne; linear_combination -this
        exact hno_common 1 x (Or.inl one_ne_zero) ⟨by linear_combination hq0, by linear_combination hc0⟩
      · have hc3 : Meq.symm ![1, 0, 0, 0] 3 ≠ 0 := by
          intro h3
          have h0 : Meq.symm ![1, 0, 0, 0] = 0 := by
            funext i; fin_cases i
            · exact hinf 0 (by decide)
            · exact hinf 1 (by decide)
            · exact hinf 2 (by decide)
            · exact h3
          have := congrArg Meq h0; rw [Meq.apply_symm_apply, map_zero] at this
          have := congrFun this 0; simp at this
        have hMeq : Meq (Meq.symm ![1, 0, 0, 0] 3 • rncPoint F 4 none) = ![1, 0, 0, 0] := by
          have heq : Meq.symm ![1, 0, 0, 0] 3 • rncPoint F 4 none = Meq.symm ![1, 0, 0, 0] := by
            funext i; fin_cases i
            · simp [rncPoint, hinf 0 (by decide)]
            · simp [rncPoint, hinf 1 (by decide)]
            · simp [rncPoint, hinf 2 (by decide)]
            · simp [rncPoint]
          rw [heq, Meq.apply_symm_apply]
        have h2' := congrFun hMeq 2; have h3 := congrFun hMeq 3
        simp [Meq, Mlin, rncPoint] at h2' h3
        have hc3' : (LinearEquiv.ofBijective Mlin ⟨hMinj, LinearMap.surjective_of_injective hMinj⟩).symm ![1, 0, 0, 0] 3 ≠ 0 := hc3
        have hq0 : q22 = 0 := h2'.resolve_left (by simpa [Mlin] using hc3')
        have hc0 : c33 = 0 := h3.resolve_left (by simpa [Mlin] using hc3')
        exact hno_common 0 1 (Or.inr one_ne_zero) ⟨by simp [hq0], by simp [hc0]⟩
    -- Rescale `Tset.image (rncPoint 4) ∪ {Meq.symm P}` into `Meq.symm '' S2`, contradicting `fan_free_rnc_extension_bound`
    have hmem_T : ∀ t ∈ Tset, ∃ c : F, c ≠ 0 ∧ c • rncPoint F 4 t ∈ S2.image Meq.symm := by
      intro t ht
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨tv, cv, hcv, hveq⟩ := hparam v hv
      have htv : tOf v = tv := by
        cases tv with
        | none =>
          have hv1 : v 1 = 0 := by have := congrFun hveq 1; simpa [Mlin, rncPoint] using this
          simp [tOf, hv1]
        | some x =>
          have hv1 : v 1 = cv * (q20 + q21 * x + q22 * x ^ 2) := by
            have := congrFun hveq 1; simpa [Mlin, rncPoint] using this
          have hv2 : v 2 = cv * (q20 * x + q21 * x ^ 2 + q22 * x ^ 3) := by
            have := congrFun hveq 2; simpa [Mlin, rncPoint] using this
          have hqx : q20 + q21 * x + q22 * x ^ 2 ≠ 0 := by
            intro h0
            have hv1' : v 1 = 0 := by rw [hv1, h0, mul_zero]
            have hv2' : v 2 = 0 := by rw [hv2]; linear_combination cv * x * h0
            exact (Finset.mem_filter.mp hv).2 ⟨hv1', hv2'⟩
          have hv1_ne : v 1 ≠ 0 := by rw [hv1]; exact mul_ne_zero hcv hqx
          simp only [tOf, hv1_ne, ↓reduceIte, Option.some.injEq]
          rw [hv1, hv2]
          have hfac : cv * (q20 * x + q21 * x ^ 2 + q22 * x ^ 3) = x * (cv * (q20 + q21 * x + q22 * x ^ 2)) := by ring
          rw [hfac, mul_div_cancel_right₀ _ (mul_ne_zero hcv hqx)]
      rw [htv]
      refine ⟨cv, hcv, Finset.mem_image.mpr ⟨v, (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).2, ?_⟩⟩
      apply Meq.injective; rw [Meq.apply_symm_apply, map_smul]; exact hveq
    have harc_ext : IsArc F (Tset.image (rncPoint F 4) ∪ {Meq.symm ![1, 0, 0, 0]}) := by
      let Aext := Tset.image (rncPoint F 4) ∪ {Meq.symm ![1, 0, 0, 0]}
      have hsc : ∀ w ∈ Aext, ∃ c : F, c ≠ 0 ∧ c • w ∈ S2.image Meq.symm := by
        intro w hw
        rw [Finset.mem_union, Finset.mem_singleton] at hw
        rcases hw with hw | rfl
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw; exact hmem_T t ht
        · exact ⟨1, one_ne_zero, by rw [one_smul]; exact Finset.mem_image_of_mem _ hP2⟩
      choose cf hcf using hsc
      let gmap : (Fin 4 → F) → (Fin 4 → F) := fun w => if h : w ∈ Aext then cf w h • w else 0
      have hinj : Set.InjOn gmap (Aext : Set _) := by
        intro w₁ hw₁ w₂ hw₂ heq
        have hw₁' : w₁ ∈ Aext := hw₁
        have hw₂' : w₂ ∈ Aext := hw₂
        simp only [gmap, dif_pos hw₁', dif_pos hw₂'] at heq
        by_contra hne
        have h12 : w₁ = ((cf w₁ hw₁')⁻¹ * cf w₂ hw₂') • w₂ := by
          rw [mul_smul, ← heq, inv_smul_smul₀ (hcf w₁ hw₁').1]
        rw [Finset.mem_union, Finset.mem_singleton] at hw₁' hw₂'
        rcases hw₁' with hw₁' | rfl <;> rcases hw₂' with hw₂' | rfl
        · obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hw₁'
          obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp hw₂'
          have htne : t₁ ≠ t₂ := fun h => hne (congrArg _ h)
          have hcn : (cf _ hw₁)⁻¹ * cf _ hw₂ ≠ 0 := mul_ne_zero (inv_ne_zero (hcf _ hw₁).1) (hcf _ hw₂).1
          cases t₁ with
          | none =>
            cases t₂ with
            | none => exact htne rfl
            | some y =>
              have h0 := congrFun h12 0
              have h1 : (rncPoint F 4 none) 0 = 0 := by simp [rncPoint]
              have h2' : (rncPoint F 4 (some y)) 0 = 1 := by simp [rncPoint]
              rw [Pi.smul_apply, smul_eq_mul, h1, h2', mul_one] at h0
              exact hcn h0.symm
          | some x =>
            cases t₂ with
            | none => have := congrFun h12 0; simp [rncPoint] at this
            | some y =>
              have h0 := congrFun h12 0; have h1 := congrFun h12 1
              simp [rncPoint] at h0 h1
              rw [← h0, one_mul] at h1; exact htne (congrArg some h1)
        · apply hP_not_rnc
          obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hw₁'
          set c12 : F := (cf _ hw₁)⁻¹ * cf _ hw₂
          have hcn : c12 ≠ 0 := mul_ne_zero (inv_ne_zero (hcf _ hw₁).1) (hcf _ hw₂).1
          have hPeq : Meq.symm ![1, 0, 0, 0] = c12⁻¹ • rncPoint F 4 t₁ := by
            rw [h12, inv_smul_smul₀ hcn]
          rw [hPeq]; cases t₁ with
          | none => right; intro i hi; simp [rncPoint, show (i : ℕ) ≠ 3 by omega]
          | some x => left; exact ⟨c12⁻¹, x, fun i => by fin_cases i <;> simp [rncPoint]⟩
        · apply hP_not_rnc
          obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp hw₂'
          rw [h12]; cases t₂ with
          | none => right; intro i hi; simp [rncPoint, show (i : ℕ) ≠ 3 by omega]
          | some x => left; exact ⟨((cf _ hw₁)⁻¹ * cf _ hw₂), x, fun i => by fin_cases i <;> simp [rncPoint]⟩
        · exact hne rfl
      have harc_im : IsArc F (S2.image Meq.symm) := harc2.map_linearEquiv Meq.symm
      intro U hU hUcard
      have hUg_sub : U.image gmap ⊆ S2.image Meq.symm := by
        intro y hy
        obtain ⟨w, hwU, rfl⟩ := Finset.mem_image.mp hy
        dsimp only [gmap]; rw [dif_pos (hU hwU)]
        exact (hcf w (hU hwU)).2
      have hUg_card : (U.image gmap).card ≤ 4 := (Finset.card_image_le).trans hUcard
      have hli := harc_im (U.image gmap) hUg_sub hUg_card
      rw [Fintype.linearIndependent_iff]; intro a ha u
      let eU : U ≃ U.image gmap := Equiv.ofBijective
        (fun x => ⟨gmap x.1, Finset.mem_image_of_mem gmap x.2⟩)
        ⟨fun x y hxy => Subtype.ext (hinj (hU x.2) (hU y.2) (congrArg Subtype.val hxy)),
         fun ⟨y, hy⟩ => by obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy; exact ⟨⟨w, hw⟩, rfl⟩⟩
      have ha' : ∑ y : U.image gmap, (a (eU.symm y) / cf (eU.symm y).1 (hU (eU.symm y).2)) • y.1 = 0 := by
        rw [← eU.sum_comp]
        convert ha using 1
        refine Finset.sum_congr rfl fun x _ => ?_
        have hx_eq : (eU x).1 = cf x.1 (hU x.2) • x.1 := by
          change gmap x.1 = _; dsimp only [gmap]; rw [dif_pos (hU x.2)]
        rw [Equiv.symm_apply_apply, hx_eq, smul_smul, div_mul_cancel₀ _ (hcf x.1 (hU x.2)).1]
      have h0 := Fintype.linearIndependent_iff.mp hli
        (fun y => a (eU.symm y) / cf (eU.symm y).1 (hU (eU.symm y).2)) ha' (eU u)
      rw [Equiv.symm_apply_apply] at h0
      exact (div_eq_zero_iff.mp h0).resolve_right (hcf u.1 (hU u.2)).1
    have hbound := fan_free_rnc_extension_bound hodd hq hHR3 (d := 3) le_rfl Tset
      (Meq.symm ![1, 0, 0, 0]) hP_not_rnc harc_ext
    omega
  · -- `Mlin` not injective → `Mlin.range` is contained in a hyperplane `w · v = 0`, contradicting `plane_card_le_three_of_arc`
    have hns : ¬ Function.Surjective Mlin := fun hs =>
      hMinj ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hs)
    have hlt : Module.finrank F (LinearMap.range Mlin) < 4 := by
      have hle : Module.finrank F (LinearMap.range Mlin) ≤ 4 :=
        (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
      rcases hle.eq_or_lt with heq | hlt
      · exfalso; apply hns; rw [← LinearMap.range_eq_top]
        exact Submodule.eq_top_of_finrank_eq (by rw [heq, Module.finrank_fin_fun])
      · exact hlt
    -- Find nonzero `w : Fin 4 → F` orthogonal to `Mlin.range`
    let ψ : (Fin 4 → F) →ₗ[F] (Fin 4 → F) :=
      { toFun := fun w j => ∑ i : Fin 4, w i * Mlin (Pi.single j 1) i
        map_add' := fun x y => by funext j; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c x => by funext j; simp [Finset.mul_sum, mul_assoc] }
    have hker_ψ : 0 < Module.finrank F (LinearMap.ker ψ) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker ψ
      let A : Matrix (Fin 4) (Fin 4) F := fun i j => Mlin (Pi.single j 1) i
      have hM_eq : ∀ v, Mlin v = A.mulVec v := fun v => by
        have hv : v = ∑ j : Fin 4, v j • Pi.single j (1 : F) := by funext k; simp [Pi.single_apply]
        conv_lhs => rw [hv, map_sum]
        funext i; simp [A, Matrix.mulVec, dotProduct, map_smul, Finset.sum_apply, mul_comm]
      have hψ_eq : ∀ w, ψ w = A.transpose.mulVec w := fun w => by
        funext j
        change ∑ i : Fin 4, w i * Mlin (Pi.single j 1) i = ∑ i : Fin 4, A.transpose j i * w i
        exact Finset.sum_congr rfl fun i _ => mul_comm (w i) (Mlin (Pi.single j 1) i)
      have hrg : Module.finrank F (LinearMap.range ψ) = Module.finrank F (LinearMap.range Mlin) := by
        have h1' : LinearMap.range ψ = LinearMap.range A.transpose.mulVecLin := by
          ext y; simp only [LinearMap.mem_range]
          exact ⟨fun ⟨w, hw⟩ => ⟨w, hw ▸ (hψ_eq w).symm⟩, fun ⟨w, hw⟩ => ⟨w, hw ▸ hψ_eq w⟩⟩
        have h2' : LinearMap.range Mlin = LinearMap.range A.mulVecLin := by
          ext y; simp only [LinearMap.mem_range]
          exact ⟨fun ⟨v, hv⟩ => ⟨v, hv ▸ (hM_eq v).symm⟩, fun ⟨v, hv⟩ => ⟨v, hv ▸ hM_eq v⟩⟩
        rw [h1', h2']; exact Matrix.rank_transpose A
      rw [hrg, Module.finrank_fin_fun] at h1; omega
    have hne_ker : LinearMap.ker ψ ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hker_ψ; omega
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_ker
    have hw_orth : ∀ u : Fin 4 → F, ∑ i : Fin 4, w i * Mlin u i = 0 := fun u => by
      have hu : u = ∑ j : Fin 4, u j • Pi.single j (1 : F) := by funext k; simp [Pi.single_apply]
      conv_lhs => rw [hu, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ => ?_
      have hj := congrFun (LinearMap.mem_ker.mp hw_mem) j
      have : ∑ i : Fin 4, w i * (u j * Mlin (Pi.single j 1) i) =
          u j * (∑ i : Fin 4, w i * Mlin (Pi.single j 1) i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, show ∑ i : Fin 4, w i * Mlin (Pi.single j 1) i = 0 from hj, mul_zero]
    have hsub : S2_good ⊆ S2.filter (fun v => ∑ i : Fin 4, w i * v i = 0) := by
      intro v hv
      obtain ⟨t, c, -, hveq⟩ := hparam v hv
      rw [Finset.mem_filter]
      refine ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).2, ?_⟩
      rw [hveq]; simp only [Pi.smul_apply, smul_eq_mul]
      have : ∑ i : Fin 4, w i * (c * Mlin (rncPoint F 4 t) i) =
          c * (∑ i : Fin 4, w i * Mlin (rncPoint F 4 t) i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hw_orth, mul_zero]
    have := (Finset.card_le_card hsub).trans (plane_card_le_three_of_arc harc2 w hw_ne)
    omega

set_option maxHeartbeats 4800000 in
private theorem elim_case3a_R0_ne_Q0
    (hodd : Odd (Fintype.card F)) (hq : 205 ≤ Fintype.card F) (hHR3 : HypothesisHR3.{u})
    (h2 : (2 : F) ≠ 0) {S1 : Finset (Fin 4 → F)} (harc1 : IsArc F S1)
    (hP1 : (![1, 0, 0, 0] : Fin 4 → F) ∈ S1)
    (hS : (Fintype.card F + 7) / 2 ≤ S1.card)
    (L₁ L₂ : Fin 3 → F) (B₁ B₂ : Quadric F 3)
    (hL12_li : LinearIndependent F ![L₁, L₂])
    (hS1_Q1 : ∀ v ∈ S1, v 0 * (∑ j, L₁ j * projFromE0 v j) + evalQuadric B₁ (projFromE0 v) = 0)
    (hS1_Q2 : ∀ v ∈ S1, v 0 * (∑ j, L₂ j * projFromE0 v j) + evalQuadric B₂ (projFromE0 v) = 0)
    (hF1_ne : Cubic3.pencilCubic L₁ L₂ B₁ B₂ ≠ 0)
    (hF1_irr : ∀ (M : Fin 3 → AlgebraicClosure F) (CK : Quadric (AlgebraicClosure F) 3),
      M ≠ 0 → CK ≠ 0 →
      ¬ (∀ u : Fin 3 → AlgebraicClosure F,
        ((Cubic3.pencilCubic L₁ L₂ B₁ B₂).map (algebraMap F (AlgebraicClosure F))).eval u =
          (∑ i, M i * u i) * evalQuadric CK u))
    (hF1_e2_sing : (Cubic3.pencilCubic L₁ L₂ B₁ B₂).IsSingularAt ![0, 0, 1])
    (R₀ : Fin 3 → F)
    (hR0_L1 : ∑ j : Fin 3, L₁ j * R₀ j = 0) (hR0_L2 : ∑ j : Fin 3, L₂ j * R₀ j = 0)
    (hR0_eq_Q0 : ¬ (R₀ 0 = 0 ∧ R₀ 1 = 0)) : False := by
  classical
  let K := AlgebraicClosure F
  let f : F →+* K := algebraMap F K
  have h2K : (2 : K) ≠ 0 := fun h0 => h2 (f.injective (by simpa [map_ofNat] using h0))
  let F1 := Cubic3.pencilCubic L₁ L₂ B₁ B₂
  have hS1_card : S1.card = S1.card := rfl
  have hR0_01 : R₀ 0 ≠ 0 ∨ R₀ 1 ≠ 0 := by tauto
  obtain ⟨T2, hT2_e2, hT2_e0, hT2_z⟩ := exists_linearEquiv_fix_e2_map_e0 hR0_01
  let M4' := liftEquiv3to4 T2
  let S2 := S1.image M4'.symm
  have hP2 : (![1, 0, 0, 0] : Fin 4 → F) ∈ S2 := by
    refine Finset.mem_image.mpr ⟨![1, 0, 0, 0], hP1, ?_⟩
    apply M4'.injective; rw [M4'.apply_symm_apply]
    have h0 : projFromE0 (![1, 0, 0, 0] : Fin 4 → F) = 0 := by funext i; fin_cases i <;> rfl
    funext i; fin_cases i <;> simp [M4', liftEquiv3to4, h0]
  have harc2 : IsArc F S2 := harc1.map_linearEquiv M4'.symm
  have hS2_card : S2.card = S1.card := (Finset.card_image_of_injective S1 M4'.symm.injective).trans hS1_card
  let L1s : Fin 3 → F := fun j => ∑ i, L₁ i * T2 (Pi.single j 1) i
  let L2s : Fin 3 → F := fun j => ∑ i, L₂ i * T2 (Pi.single j 1) i
  let B1s := pullbackQuadric3 B₁ T2
  let B2s := pullbackQuadric3 B₂ T2
  have hL1s_eval : ∀ u, ∑ j, L1s j * u j = ∑ i, L₁ i * T2 u i := fun u => by
    have hu : u = ∑ j : Fin 3, u j • Pi.single j (1 : F) := by funext k; simp [Pi.single_apply]
    conv_rhs => rw [hu, map_sum]
    simp only [L1s, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hL2s_eval : ∀ u, ∑ j, L2s j * u j = ∑ i, L₂ i * T2 u i := fun u => by
    have hu : u = ∑ j : Fin 3, u j • Pi.single j (1 : F) := by funext k; simp [Pi.single_apply]
    conv_rhs => rw [hu, map_sum]
    simp only [L2s, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hLs_li : LinearIndependent F ![L1s, L2s] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hrel : c 0 • L₁ + c 1 • L₂ = 0 := by
      funext k
      have hall : ∀ u : Fin 3 → F, c 0 * (∑ j, L1s j * u j) + c 1 * (∑ j, L2s j * u j) = 0 := fun u => by
        have : c 0 * (∑ j, L1s j * u j) + c 1 * (∑ j, L2s j * u j) =
            ∑ j : Fin 3, (c 0 * L1s j + c 1 * L2s j) * u j := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [this]; refine Finset.sum_eq_zero fun j _ => ?_
        have hj := congrFun hc j; simp [Fin.sum_univ_two] at hj; rw [hj, zero_mul]
      have hspec := hall (T2.symm (Pi.single k 1))
      rw [hL1s_eval, hL2s_eval, T2.apply_symm_apply] at hspec
      simpa [Pi.single_apply] using hspec
    exact Fintype.linearIndependent_iff.mp hL12_li c (by simpa [Fin.sum_univ_two] using hrel) i
  have hS2_Q1 : ∀ v ∈ S2, v 0 * (∑ j, L1s j * projFromE0 v j) + evalQuadric B1s (projFromE0 v) = 0 := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have hproj : T2 (projFromE0 (M4'.symm w)) = projFromE0 w := by
      have hmw := M4'.apply_symm_apply w
      funext i; fin_cases i
      · exact congrFun hmw 1
      · exact congrFun hmw 2
      · exact congrFun hmw 3
    have hv0 : M4'.symm w 0 = w 0 := by
      have := congrFun (M4'.apply_symm_apply w) 0; simpa [M4', liftEquiv3to4] using this.symm
    rw [hv0, hL1s_eval, evalQuadric_pullbackQuadric3 h2, hproj]; exact hS1_Q1 w hw
  have hS2_Q2 : ∀ v ∈ S2, v 0 * (∑ j, L2s j * projFromE0 v j) + evalQuadric B2s (projFromE0 v) = 0 := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have hproj : T2 (projFromE0 (M4'.symm w)) = projFromE0 w := by
      have hmw := M4'.apply_symm_apply w
      funext i; fin_cases i
      · exact congrFun hmw 1
      · exact congrFun hmw 2
      · exact congrFun hmw 3
    have hv0 : M4'.symm w 0 = w 0 := by
      have := congrFun (M4'.apply_symm_apply w) 0; simpa [M4', liftEquiv3to4] using this.symm
    rw [hv0, hL2s_eval, evalQuadric_pullbackQuadric3 h2, hproj]; exact hS1_Q2 w hw
  let F2 := Cubic3.pencilCubic L1s L2s B1s B2s
  have hF2_eval : ∀ u, F2.eval u = F1.eval (T2 u) := pencilCubic_pullback_eval h2 T2
  have hF2_eval_K : ∀ u : Fin 3 → K, (F2.map f).eval u = (F1.map f).eval (extendEquiv3 T2 u) :=
    pencilCubic_pullback_eval_alg h2 T2
  have hF2_ne : F2 ≠ 0 := by
    intro h0; obtain ⟨u, hu⟩ := Cubic3.exists_eval_ne_zero h2 hF1_ne
    have := hF2_eval (T2.symm u); rw [T2.apply_symm_apply, h0] at this
    exact hu (by simpa [Cubic3.eval, Cubic3.zero_eq_zero, Cubic3.zero] using this.symm)
  have hF2_K_ne : F2.map f ≠ 0 := by
    intro h0; obtain ⟨u, hu⟩ := Cubic3.exists_eval_ne_zero h2 hF2_ne
    have hfu : (F2.map f).eval (fun i => f (u i)) = f (F2.eval u) := by
      simp only [Cubic3.eval, Cubic3.map, map_add, map_mul, map_pow]
    rw [h0] at hfu; simp only [Cubic3.eval, Cubic3.zero_eq_zero, Cubic3.zero, zero_mul, add_zero] at hfu
    exact hu (f.injective (by rw [map_zero]; exact hfu.symm))
  have hF2_K_irr : ∀ (M : Fin 3 → K) (CK : Quadric K 3), M ≠ 0 → CK ≠ 0 →
      ¬ (∀ u : Fin 3 → K, (F2.map f).eval u = (∑ i, M i * u i) * evalQuadric CK u) := by
    intro M CK hM_ne hCK_ne hfac
    let TK := extendEquiv3 T2
    let M' : Fin 3 → K := fun j => ∑ i, M i * TK.symm (Pi.single j 1) i
    let CK' := pullbackQuadric3 CK TK.symm
    have hM'_eval : ∀ u : Fin 3 → K, ∑ j, M' j * u j = ∑ i, M i * TK.symm u i := fun u => by
      have hu : u = ∑ j : Fin 3, u j • Pi.single j (1 : K) := by funext k; simp [Pi.single_apply]
      conv_rhs => rw [hu, map_sum]
      simp only [M', Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hM'_ne : M' ≠ 0 := by
      intro h0; apply hM_ne; funext k
      have hspec := hM'_eval (TK (Pi.single k 1))
      rw [TK.symm_apply_apply] at hspec; simp [h0, Pi.single_apply] at hspec; exact hspec.symm
    have hCK'_ne : CK' ≠ 0 := by
      intro h0; obtain ⟨u, hu⟩ := Cubic3.exists_eval_ne_zero h2K hF2_K_ne
      have h1 := hfac u
      have h2' := evalQuadric_pullbackQuadric3 h2K CK TK.symm (TK u)
      rw [show pullbackQuadric3 CK TK.symm = 0 from h0, TK.symm_apply_apply] at h2'; simp [evalQuadric] at h2'
      rw [h1, evalQuadric, ← h2', mul_zero] at hu; exact hu rfl
    refine hF1_irr M' CK' hM'_ne hCK'_ne fun u => ?_
    have h1 := hF2_eval_K (TK.symm u); rw [TK.apply_symm_apply] at h1
    rw [← h1, hfac (TK.symm u), hM'_eval u, evalQuadric_pullbackQuadric3 h2K]
  -- `F2` is singular at `![0, 0, 1]`, so `F2.c003 = F2.c102 = F2.c012 = 0`
  have hF2_e2_sing : F2.IsSingularAt ![0, 0, 1] := by
    have hF2_00 : F2.eval ![0, 0, 1] = 0 := by rw [hF2_eval, hT2_e2]; exact hF1_e2_sing.2.1
    have hlin : ∀ v : Fin 3 → F, v 0 * F2.d0 ![0, 0, 1] + v 1 * F2.d1 ![0, 0, 1] + v 2 * F2.d2 ![0, 0, 1] = 0 := by
      intro v
      have hA := hF2_eval ((1 : F) • ![0, 0, 1] + (1 : F) • v)
      have hB := hF2_eval ((1 : F) • ![0, 0, 1] + (-1 : F) • v)
      rw [map_add, map_smul, map_smul, hT2_e2] at hA hB
      rw [Cubic3.eval_linear_comb, Cubic3.eval_linear_comb] at hA hB
      rw [hF2_00, hF1_e2_sing.2.1, hF1_e2_sing.2.2.1, hF1_e2_sing.2.2.2.1, hF1_e2_sing.2.2.2.2] at hA hB
      have hTv := hF2_eval v
      have h1 : 2 * (v 0 * F2.d0 ![0, 0, 1] + v 1 * F2.d1 ![0, 0, 1] + v 2 * F2.d2 ![0, 0, 1]) = 0 := by
        linear_combination hA - hB - 2 * hTv
      exact (mul_eq_zero.mp h1).resolve_left h2
    refine ⟨by intro h; have := congrFun h 2; simp at this, hF2_00, ?_, ?_, ?_⟩
    · simpa using hlin ![1, 0, 0]
    · simpa using hlin ![0, 1, 0]
    · simpa using hlin ![0, 0, 1]
  have h2_c003 : F2.c003 = 0 := by simpa [Cubic3.eval] using hF2_e2_sing.2.1
  have h2_c102 : F2.c102 = 0 := by simpa [Cubic3.d0] using hF2_e2_sing.2.2.1
  have h2_c012 : F2.c012 = 0 := by simpa [Cubic3.d1] using hF2_e2_sing.2.2.2.1
  -- `R₀' = ![1, 0, R₀ 2]` satisfies `T2 R₀' = R₀`, hence `L1s · R₀' = L2s · R₀' = 0` and `F2(R₀') = 0`
  let R0' : Fin 3 → F := ![1, 0, R₀ 2]
  have hT2_R0' : T2 R0' = R₀ := by
    have hsplit : R0' = ![1, 0, 0] + R₀ 2 • ![0, 0, 1] := by funext i; fin_cases i <;> simp [R0']
    rw [hsplit, map_add, map_smul, hT2_e0, hT2_e2]
    funext i; fin_cases i <;> simp
  have hR0'_L1 : ∑ j : Fin 3, L1s j * R0' j = 0 := by rw [hL1s_eval, hT2_R0']; exact hR0_L1
  have hR0'_L2 : ∑ j : Fin 3, L2s j * R0' j = 0 := by rw [hL2s_eval, hT2_R0']; exact hR0_L2
  have hR0'_F2 : F2.eval R0' = 0 := by rw [Cubic3.pencilCubic_eval, hR0'_L1, hR0'_L2]; ring
  -- `L1s 2` and `L2s 2` are not both 0 (since `L1s, L2s` vanish on `R0' = ![1, 0, R₀ 2]` and NOT on `![0, 0, 1]`)
  have hLs_2_ne : L1s 2 ≠ 0 ∨ L2s 2 ≠ 0 := by
    by_contra h0; push_neg at h0
    have h1 : L1s 0 = 0 := by simpa [Fin.sum_univ_three, R0', h0.1] using hR0'_L1
    have h2' : L2s 0 = 0 := by simpa [Fin.sum_univ_three, R0', h0.2] using hR0'_L2
    -- Then `L1s` and `L2s` are both multiples of `![0, 1, 0]`, contradicting `hLs_li`!
    have hdep : L2s 1 • L1s + (-L1s 1) • L2s = 0 := by
      funext i; fin_cases i <;> simp [h0.1, h0.2, h1, h2']; ring
    have hc0 := Fintype.linearIndependent_iff.mp hLs_li ![L2s 1, -L1s 1] (by simpa [Fin.sum_univ_two] using hdep) 0
    have hc1 := Fintype.linearIndependent_iff.mp hLs_li ![L2s 1, -L1s 1] (by simpa [Fin.sum_univ_two] using hdep) 1
    simp at hc0 hc1
    have hL1z : L1s = 0 := by funext i; fin_cases i <;> simp [h0.1, h1, hc1]
    have := Fintype.linearIndependent_iff.mp hLs_li ![1, 0] (by simp [Fin.sum_univ_two, hL1z]) 0
    simp at this
  -- Define `q₂(X) = c201 + c111 X + c021 X²` and `c₃(X) = c300 + c210 X + c120 X² + c030 X³`
  let q₂ : F[X] := C F2.c021 * X ^ 2 + C F2.c111 * X + C F2.c201
  let c₃ : F[X] := C F2.c030 * X ^ 3 + C F2.c120 * X ^ 2 + C F2.c210 * X + C F2.c300
  have hno_common_K : ∀ x y : K, (x ≠ 0 ∨ y ≠ 0) →
      ¬ (f F2.c201 * x ^ 2 + f F2.c111 * x * y + f F2.c021 * y ^ 2 = 0 ∧
         f F2.c300 * x ^ 3 + f F2.c210 * x ^ 2 * y + f F2.c120 * x * y ^ 2 + f F2.c030 * y ^ 3 = 0) := by
    intro x y hxy ⟨hq0, hc0⟩
    have hform : ∀ u : Fin 3 → K, (F2.map f).eval u =
        u 2 * (f F2.c201 * u 0 ^ 2 + f F2.c111 * u 0 * u 1 + f F2.c021 * u 1 ^ 2) +
        (f F2.c300 * u 0 ^ 3 + f F2.c210 * u 0 ^ 2 * u 1 + f F2.c120 * u 0 * u 1 ^ 2 + f F2.c030 * u 1 ^ 3) := by
      intro u; simp only [Cubic3.eval, Cubic3.map, h2_c003, h2_c102, h2_c012, map_zero]; ring
    exact no_common_root_of_irred_singular hform h2K hF2_K_ne hF2_K_irr hxy hq0 hc0
  have hq20_ne : F2.c201 ≠ 0 := by
    intro h0
    have hc0 : F2.c300 = 0 := by
      have := hR0'_F2; simp only [Cubic3.eval, R0', h2_c003, h2_c102, h2_c012, h0,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons] at this
      linear_combination this
    exact hno_common_K 1 0 (Or.inl one_ne_zero) ⟨by simp [h0], by simp [hc0]⟩
  -- Define `u(X) = (q₂(X), X * q₂(X), -c₃(X))` and `ℓ̃ᵢ(X) = L_i(u(X))`, `b̃ᵢ(X) = B_i(u(X))`
  let ℓt₁ : F[X] := C (L1s 0) * q₂ + C (L1s 1) * (X * q₂) + C (L1s 2) * (-c₃)
  let ℓt₂ : F[X] := C (L2s 0) * q₂ + C (L2s 1) * (X * q₂) + C (L2s 2) * (-c₃)
  let bPoly : Quadric F 3 → F[X] := fun B =>
    C (B ⟨(0, 0), by decide⟩) * q₂ ^ 2 + C (B ⟨(0, 1), by decide⟩) * (X * q₂ ^ 2) +
    C (B ⟨(0, 2), by decide⟩) * (q₂ * (-c₃)) + C (B ⟨(1, 1), by decide⟩) * (X ^ 2 * q₂ ^ 2) +
    C (B ⟨(1, 2), by decide⟩) * (X * q₂ * (-c₃)) + C (B ⟨(2, 2), by decide⟩) * c₃ ^ 2
  let bt₁ := bPoly B1s
  let bt₂ := bPoly B2s
  have hℓt1_eval : ∀ x : F, ℓt₁.eval x = ∑ j, L1s j * ![q₂.eval x, x * q₂.eval x, -c₃.eval x] j := fun x => by
    simp [ℓt₁, Fin.sum_univ_three]
  have hℓt2_eval : ∀ x : F, ℓt₂.eval x = ∑ j, L2s j * ![q₂.eval x, x * q₂.eval x, -c₃.eval x] j := fun x => by
    simp [ℓt₂, Fin.sum_univ_three]
  have hbt1_eval : ∀ x : F, bt₁.eval x = evalQuadric B1s ![q₂.eval x, x * q₂.eval x, -c₃.eval x] := fun x => by
    rw [Cubic3.evalQuadric_three_expand]; simp [bt₁, bPoly]; ring
  have hbt2_eval : ∀ x : F, bt₂.eval x = evalQuadric B2s ![q₂.eval x, x * q₂.eval x, -c₃.eval x] := fun x => by
    rw [Cubic3.evalQuadric_three_expand]; simp [bt₂, bPoly]; ring
  have hℓt1_deg : ℓt₁.natDegree ≤ 3 := by dsimp only [ℓt₁, q₂, c₃]; compute_degree!
  have hℓt2_deg : ℓt₂.natDegree ≤ 3 := by dsimp only [ℓt₂, q₂, c₃]; compute_degree!
  have hbt1_deg : bt₁.natDegree ≤ 6 := by dsimp only [bt₁, bPoly, q₂, c₃]; compute_degree!
  have hbt2_deg : bt₂.natDegree ≤ 6 := by dsimp only [bt₂, bPoly, q₂, c₃]; compute_degree!
  -- Identity `ℓt₁ * bt₂ = ℓt₂ * bt₁`: holds at every `x ∈ F` (degree ≤ 9 < 205 ≤ q)
  have hpoly_eq : ℓt₁ * bt₂ = ℓt₂ * bt₁ := by
    by_contra hne
    have hdeg : (ℓt₁ * bt₂ - ℓt₂ * bt₁).natDegree ≤ 9 :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_mul_le).trans (by omega))
        ((natDegree_mul_le).trans (by omega)))
    have hroots : ∀ x : F, (ℓt₁ * bt₂ - ℓt₂ * bt₁).eval x = 0 := by
      intro x
      simp only [eval_sub, eval_mul, hℓt1_eval, hℓt2_eval, hbt1_eval, hbt2_eval]
      have hF := Cubic3.pencilCubic_eval L1s L2s B1s B2s ![q₂.eval x, x * q₂.eval x, -c₃.eval x]
      have hF0 : F2.eval ![q₂.eval x, x * q₂.eval x, -c₃.eval x] = 0 := by
        simp [Cubic3.eval, h2_c003, h2_c102, h2_c012, q₂, c₃]; ring
      linear_combination hF0 - hF
    have hcard := card_finset_roots_le_deg (sub_ne_zero.mpr hne) hdeg Finset.univ (fun x _ => hroots x)
    rw [Finset.card_univ] at hcard; omega
  -- `X` divides both `ℓt₁` and `ℓt₂` because `![q₂(0), 0, -c₃(0)] = F2.c201 • R0'`
  have hR0'_z : F2.c201 * R₀ 2 = -F2.c300 := by
    have := hR0'_F2; simp [Cubic3.eval, R0', h2_c003, h2_c102, h2_c012] at this
    linear_combination this
  have hu0_eq : ![q₂.eval 0, (0 : F) * q₂.eval 0, -c₃.eval 0] = F2.c201 • R0' := by
    funext i; fin_cases i <;> simp [q₂, c₃, R0', hR0'_z]
  have hℓt1_0 : ℓt₁.eval 0 = 0 := by
    rw [hℓt1_eval, hu0_eq]
    have : ∑ j, L1s j * (F2.c201 • R0') j = F2.c201 * (∑ j, L1s j * R0' j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp; ring
    rw [this, hR0'_L1, mul_zero]
  have hℓt2_0 : ℓt₂.eval 0 = 0 := by
    rw [hℓt2_eval, hu0_eq]
    have : ∑ j, L2s j * (F2.c201 • R0') j = F2.c201 * (∑ j, L2s j * R0' j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp; ring
    rw [this, hR0'_L2, mul_zero]
  obtain ⟨ℓh₁, hℓh1⟩ := Polynomial.dvd_iff_isRoot.mpr hℓt1_0
  obtain ⟨ℓh₂, hℓh2⟩ := Polynomial.dvd_iff_isRoot.mpr hℓt2_0
  simp only [map_zero, sub_zero] at hℓh1 hℓh2
  -- `ℓh₁` and `ℓh₂` are coprime (no common root in `K`!)
  have hcoprime : IsCoprime ℓh₁ ℓh₂ := by
    -- Since `F[X]` is a PID, `IsCoprime ℓh₁ ℓh₂ ↔ (EuclideanDomain.gcd ℓh₁ ℓh₂).natDegree = 0`
    let g := EuclideanDomain.gcd ℓh₁ ℓh₂
    by_cases hg0 : g.natDegree = 0
    · have hg_ne : g ≠ 0 := by
        intro h0
        have h10 : ℓh₁ = 0 := by
          have := EuclideanDomain.gcd_dvd_left ℓh₁ ℓh₂; rwa [show EuclideanDomain.gcd ℓh₁ ℓh₂ = 0 from h0, zero_dvd_iff] at this
        have h20 : ℓh₂ = 0 := by
          have := EuclideanDomain.gcd_dvd_right ℓh₁ ℓh₂; rwa [show EuclideanDomain.gcd ℓh₁ ℓh₂ = 0 from h0, zero_dvd_iff] at this
        -- Impossible: `ℓt₁ = ℓt₂ = 0` contradicts `hLs_li`!
        have h1z : ℓt₁ = 0 := by rw [hℓh1, h10, mul_zero]
        have h2z : ℓt₂ = 0 := by rw [hℓh2, h20, mul_zero]
        -- At `x = 0`, `u'(0) = (c111, c201, -c210)` has `L1s · u'(0) = L2s · u'(0) = 0`, linearly independent of `u(0)`
        have hcoeff1 : ℓt₁.coeff 1 = 0 := by rw [h1z]; simp
        have hcoeff2 : ℓt₂.coeff 1 = 0 := by rw [h2z]; simp
        have hL1_u1 : ∑ j : Fin 3, L1s j * ![F2.c111, F2.c201, -F2.c210] j = 0 := by
          have : ℓt₁.coeff 1 = L1s 0 * F2.c111 + L1s 1 * F2.c201 + L1s 2 * (-F2.c210) := by
            have hexp : ℓt₁ = C (L1s 1 * F2.c021 - L1s 2 * F2.c030) * X ^ 3 +
                C (L1s 0 * F2.c021 + L1s 1 * F2.c111 - L1s 2 * F2.c120) * X ^ 2 +
                C (L1s 0 * F2.c111 + L1s 1 * F2.c201 - L1s 2 * F2.c210) * X +
                C (L1s 0 * F2.c201 - L1s 2 * F2.c300) := by
              dsimp only [ℓt₁, q₂, c₃]; simp only [map_add, map_mul, map_sub]; ring
            rw [hexp]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num; ring
          simp [Fin.sum_univ_three]; linear_combination -this + hcoeff1
        have hL2_u1 : ∑ j : Fin 3, L2s j * ![F2.c111, F2.c201, -F2.c210] j = 0 := by
          have : ℓt₂.coeff 1 = L2s 0 * F2.c111 + L2s 1 * F2.c201 + L2s 2 * (-F2.c210) := by
            have hexp : ℓt₂ = C (L2s 1 * F2.c021 - L2s 2 * F2.c030) * X ^ 3 +
                C (L2s 0 * F2.c021 + L2s 1 * F2.c111 - L2s 2 * F2.c120) * X ^ 2 +
                C (L2s 0 * F2.c111 + L2s 1 * F2.c201 - L2s 2 * F2.c210) * X +
                C (L2s 0 * F2.c201 - L2s 2 * F2.c300) := by
              dsimp only [ℓt₂, q₂, c₃]; simp only [map_add, map_mul, map_sub]; ring
            rw [hexp]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num; ring
          simp [Fin.sum_univ_three]; linear_combination -this + hcoeff2
        -- `R0' = ![1, 0, R₀ 2]` and `u₁ = ![c111, c201, -c210]` are LI since `c201 ≠ 0`,
        -- yet `L1s, L2s` both vanish on both, contradicting `hLs_li`!
        have h12 : L1s 2 * (L2s 1 * F2.c201) - L2s 2 * (L1s 1 * F2.c201) = 0 := by
          have h1_0 : L1s 0 = -(L1s 2 * R₀ 2) := by
            simp [Fin.sum_univ_three, R0'] at hR0'_L1; linear_combination hR0'_L1
          have h2_0 : L2s 0 = -(L2s 2 * R₀ 2) := by
            simp [Fin.sum_univ_three, R0'] at hR0'_L2; linear_combination hR0'_L2
          simp [Fin.sum_univ_three, h1_0] at hL1_u1
          simp [Fin.sum_univ_three, h2_0] at hL2_u1
          linear_combination L1s 2 * hL2_u1 - L2s 2 * hL1_u1
        have hdep : L2s 2 • L1s + (-L1s 2) • L2s = 0 := by
          have h1_0 : L1s 0 = -(L1s 2 * R₀ 2) := by
            simp [Fin.sum_univ_three, R0'] at hR0'_L1; linear_combination hR0'_L1
          have h2_0 : L2s 0 = -(L2s 2 * R₀ 2) := by
            simp [Fin.sum_univ_three, R0'] at hR0'_L2; linear_combination hR0'_L2
          have hmid : L2s 2 * L1s 1 - L1s 2 * L2s 1 = 0 :=
            (mul_eq_zero.mp (by linear_combination -h12)).resolve_right hq20_ne
          funext i; fin_cases i
          · simp [h1_0, h2_0]; ring
          · simp; linear_combination hmid
          · simp; ring
        have hc0 := Fintype.linearIndependent_iff.mp hLs_li ![L2s 2, -L1s 2] (by simpa [Fin.sum_univ_two] using hdep) 0
        have hc1 := Fintype.linearIndependent_iff.mp hLs_li ![L2s 2, -L1s 2] (by simpa [Fin.sum_univ_two] using hdep) 1
        simp at hc0 hc1; rcases hLs_2_ne with h | h <;> contradiction
      have hg_unit : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg0
      have hg0_ne : g.coeff 0 ≠ 0 := fun h => hg_ne (by rw [hg_unit, h, map_zero])
      refine ⟨C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA ℓh₁ ℓh₂,
              C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB ℓh₁ ℓh₂, ?_⟩
      have hb := EuclideanDomain.gcd_eq_gcd_ab ℓh₁ ℓh₂
      change g = _ at hb
      calc (C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA ℓh₁ ℓh₂) * ℓh₁ +
            (C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB ℓh₁ ℓh₂) * ℓh₂
          = C (g.coeff 0)⁻¹ * (ℓh₁ * EuclideanDomain.gcdA ℓh₁ ℓh₂ + ℓh₂ * EuclideanDomain.gcdB ℓh₁ ℓh₂) := by ring
        _ = C (g.coeff 0)⁻¹ * g := by rw [← hb]
        _ = C (g.coeff 0)⁻¹ * C (g.coeff 0) := by conv_lhs => rhs; rw [hg_unit]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hg0_ne, map_one]
    · exfalso
      have hg_deg : 0 < g.natDegree := Nat.pos_of_ne_zero hg0
      have hgK_deg : 0 < (g.map f).natDegree := by
        rw [Polynomial.natDegree_map_eq_of_injective f.injective]; exact hg_deg
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (g.map f) (by rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at hgK_deg; omega)]; exact_mod_cast hgK_deg.ne')
      have h1α : (ℓh₁.map f).eval α = 0 := by
        obtain ⟨k, hk⟩ := EuclideanDomain.gcd_dvd_left ℓh₁ ℓh₂
        have := congrArg (fun p : F[X] => (p.map f).eval α) hk
        have hα0' : (g.map f).eval α = 0 := Polynomial.IsRoot.def.mp hα
        simp only [Polynomial.map_mul, eval_mul] at this
        change (ℓh₁.map f).eval α = (g.map f).eval α * (k.map f).eval α at this
        rw [this, hα0', zero_mul]
      have h2α : (ℓh₂.map f).eval α = 0 := by
        obtain ⟨k, hk⟩ := EuclideanDomain.gcd_dvd_right ℓh₁ ℓh₂
        have := congrArg (fun p : F[X] => (p.map f).eval α) hk
        have hα0' : (g.map f).eval α = 0 := Polynomial.IsRoot.def.mp hα
        simp only [Polynomial.map_mul, eval_mul] at this
        change (ℓh₂.map f).eval α = (g.map f).eval α * (k.map f).eval α at this
        rw [this, hα0', zero_mul]
      by_cases hα0 : α = 0
      · -- `α = 0` means `ℓh₁.coeff 0 = ℓh₂.coeff 0 = 0`, i.e., `ℓt₁.coeff 1 = ℓt₂.coeff 1 = 0`
        rw [hα0] at h1α h2α
        have h1c : ℓh₁.coeff 0 = 0 := by
          rw [Polynomial.coeff_zero_eq_eval_zero]
          exact f.injective (by simpa [Polynomial.eval_map_apply] using h1α)
        have h2c : ℓh₂.coeff 0 = 0 := by
          rw [Polynomial.coeff_zero_eq_eval_zero]
          exact f.injective (by simpa [Polynomial.eval_map_apply] using h2α)
        have hcoeff1 : ℓt₁.coeff 1 = 0 := by rw [hℓh1, Polynomial.coeff_X_mul]; exact h1c
        have hcoeff2 : ℓt₂.coeff 1 = 0 := by rw [hℓh2, Polynomial.coeff_X_mul]; exact h2c
        have hL1_u1 : L1s 0 * F2.c111 + L1s 1 * F2.c201 - L1s 2 * F2.c210 = 0 := by
          have hexp : ℓt₁ = C (L1s 1 * F2.c021 - L1s 2 * F2.c030) * X ^ 3 +
              C (L1s 0 * F2.c021 + L1s 1 * F2.c111 - L1s 2 * F2.c120) * X ^ 2 +
              C (L1s 0 * F2.c111 + L1s 1 * F2.c201 - L1s 2 * F2.c210) * X +
              C (L1s 0 * F2.c201 - L1s 2 * F2.c300) := by
            dsimp only [ℓt₁, q₂, c₃]; simp only [map_add, map_mul, map_sub]; ring
          rw [hexp] at hcoeff1
          simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hcoeff1
          norm_num at hcoeff1; linear_combination hcoeff1
        have hL2_u1 : L2s 0 * F2.c111 + L2s 1 * F2.c201 - L2s 2 * F2.c210 = 0 := by
          have hexp : ℓt₂ = C (L2s 1 * F2.c021 - L2s 2 * F2.c030) * X ^ 3 +
              C (L2s 0 * F2.c021 + L2s 1 * F2.c111 - L2s 2 * F2.c120) * X ^ 2 +
              C (L2s 0 * F2.c111 + L2s 1 * F2.c201 - L2s 2 * F2.c210) * X +
              C (L2s 0 * F2.c201 - L2s 2 * F2.c300) := by
            dsimp only [ℓt₂, q₂, c₃]; simp only [map_add, map_mul, map_sub]; ring
          rw [hexp] at hcoeff2
          simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hcoeff2
          norm_num at hcoeff2; linear_combination hcoeff2
        have h1_0 : L1s 0 = -(L1s 2 * R₀ 2) := by
          simp [Fin.sum_univ_three, R0'] at hR0'_L1; linear_combination hR0'_L1
        have h2_0 : L2s 0 = -(L2s 2 * R₀ 2) := by
          simp [Fin.sum_univ_three, R0'] at hR0'_L2; linear_combination hR0'_L2
        have hmid : L2s 2 * L1s 1 - L1s 2 * L2s 1 = 0 := by
          have : (L2s 2 * L1s 1 - L1s 2 * L2s 1) * F2.c201 = 0 := by
            rw [h1_0] at hL1_u1; rw [h2_0] at hL2_u1
            linear_combination L2s 2 * hL1_u1 - L1s 2 * hL2_u1
          exact (mul_eq_zero.mp this).resolve_right hq20_ne
        have hdep : L2s 2 • L1s + (-L1s 2) • L2s = 0 := by
          funext i; fin_cases i
          · simp [h1_0, h2_0]; ring
          · simp; linear_combination hmid
          · simp; ring
        have hc0 := Fintype.linearIndependent_iff.mp hLs_li ![L2s 2, -L1s 2] (by simpa [Fin.sum_univ_two] using hdep) 0
        have hc1 := Fintype.linearIndependent_iff.mp hLs_li ![L2s 2, -L1s 2] (by simpa [Fin.sum_univ_two] using hdep) 1
        simp at hc0 hc1; rcases hLs_2_ne with h | h <;> contradiction
      · -- `α ≠ 0` is a common root of `ℓt₁.map f` and `ℓt₂.map f`
        have h1t : (ℓt₁.map f).eval α = 0 := by rw [hℓh1, Polynomial.map_mul, eval_mul, h1α, mul_zero]
        have h2t : (ℓt₂.map f).eval α = 0 := by rw [hℓh2, Polynomial.map_mul, eval_mul, h2α, mul_zero]
        let qα := (q₂.map f).eval α
        let cα := (c₃.map f).eval α
        have hqα_eval : qα = f F2.c201 * 1 ^ 2 + f F2.c111 * 1 * α + f F2.c021 * α ^ 2 := by
          simp [qα, q₂]; ring
        have hcα_eval : cα = f F2.c300 * 1 ^ 3 + f F2.c210 * 1 ^ 2 * α + f F2.c120 * 1 * α ^ 2 + f F2.c030 * α ^ 3 := by
          simp [cα, c₃]; ring
        have h1u : f (L1s 0) * qα + f (L1s 1) * (α * qα) + f (L1s 2) * (-cα) = 0 := by
          simpa [ℓt₁, qα, cα] using h1t
        have h2u : f (L2s 0) * qα + f (L2s 1) * (α * qα) + f (L2s 2) * (-cα) = 0 := by
          simpa [ℓt₂, qα, cα] using h2t
        by_cases hqα : qα = 0
        · have hcα_ne : cα ≠ 0 := fun hc0 =>
            hno_common_K 1 α (Or.inl one_ne_zero) ⟨hqα_eval ▸ hqα, hcα_eval ▸ hc0⟩
          simp only [hqα, mul_zero, zero_add] at h1u h2u
          have hf1 : f (L1s 2) = 0 := (mul_eq_zero.mp h1u).resolve_right (neg_ne_zero.mpr hcα_ne)
          have hf2 : f (L2s 2) = 0 := (mul_eq_zero.mp h2u).resolve_right (neg_ne_zero.mpr hcα_ne)
          rcases hLs_2_ne with h | h
          · exact h (f.injective (by simpa using hf1))
          · exact h (f.injective (by simpa using hf2))
        · -- `u(α) = (qα, α qα, -cα)` is in `ker L1s ∩ ker L2s`, which is spanned by `R0' = (1, 0, R₀ 2)`, forcing `α qα = 0`!
          have h1_0 : f (L1s 0) = -(f (L1s 2) * f (R₀ 2)) := by
            have := congrArg f hR0'_L1; simp [Fin.sum_univ_three, R0'] at this; linear_combination this
          have h2_0 : f (L2s 0) = -(f (L2s 2) * f (R₀ 2)) := by
            have := congrArg f hR0'_L2; simp [Fin.sum_univ_three, R0'] at this; linear_combination this
          have hmid : (f (L2s 2) * f (L1s 1) - f (L1s 2) * f (L2s 1)) * (α * qα) = 0 := by
            rw [h1_0] at h1u; rw [h2_0] at h2u
            linear_combination f (L2s 2) * h1u - f (L1s 2) * h2u
          have hdet0 : L2s 2 * L1s 1 - L1s 2 * L2s 1 = 0 := by
            have := (mul_eq_zero.mp hmid).resolve_right (mul_ne_zero hα0 hqα)
            exact f.injective (by simpa using this)
          have h1_0' : L1s 0 = -(L1s 2 * R₀ 2) := by
            simp [Fin.sum_univ_three, R0'] at hR0'_L1; linear_combination hR0'_L1
          have h2_0' : L2s 0 = -(L2s 2 * R₀ 2) := by
            simp [Fin.sum_univ_three, R0'] at hR0'_L2; linear_combination hR0'_L2
          have hdep : L2s 2 • L1s + (-L1s 2) • L2s = 0 := by
            funext i; fin_cases i
            · simp [h1_0', h2_0']; ring
            · simp; linear_combination hdet0
            · simp; ring
          have hc0 := Fintype.linearIndependent_iff.mp hLs_li ![L2s 2, -L1s 2] (by simpa [Fin.sum_univ_two] using hdep) 0
          have hc1 := Fintype.linearIndependent_iff.mp hLs_li ![L2s 2, -L1s 2] (by simpa [Fin.sum_univ_two] using hdep) 1
          simp at hc0 hc1; rcases hLs_2_ne with h | h <;> contradiction
  -- Since `IsCoprime ℓh₁ ℓh₂` and `ℓh₁ * bt₂ = ℓh₂ * bt₁`, we get `h : F[X]` with `bt₁ = ℓh₁ * h`, `bt₂ = ℓh₂ * h`
  have hℓhb : ℓh₁ * bt₂ = ℓh₂ * bt₁ := by
    apply mul_left_cancel₀ (X_ne_zero (R := F))
    calc X * (ℓh₁ * bt₂) = ℓt₁ * bt₂ := by rw [hℓh1]; ring
      _ = ℓt₂ * bt₁ := hpoly_eq
      _ = X * (ℓh₂ * bt₁) := by rw [hℓh2]; ring
  obtain ⟨u1, u2, hbez⟩ := hcoprime
  let h : F[X] := u1 * bt₁ + u2 * bt₂
  have hbt1_h : bt₁ = ℓh₁ * h := by
    calc bt₁ = (u1 * ℓh₁ + u2 * ℓh₂) * bt₁ := by rw [hbez, one_mul]
      _ = u1 * ℓh₁ * bt₁ + u2 * (ℓh₂ * bt₁) := by ring
      _ = u1 * ℓh₁ * bt₁ + u2 * (ℓh₁ * bt₂) := by rw [← hℓhb]
      _ = ℓh₁ * (u1 * bt₁ + u2 * bt₂) := by ring
  have hbt2_h : bt₂ = ℓh₂ * h := by
    calc bt₂ = (u1 * ℓh₁ + u2 * ℓh₂) * bt₂ := by rw [hbez, one_mul]
      _ = u1 * (ℓh₁ * bt₂) + u2 * ℓh₂ * bt₂ := by ring
      _ = u1 * (ℓh₂ * bt₁) + u2 * ℓh₂ * bt₂ := by rw [hℓhb]
      _ = ℓh₂ * (u1 * bt₁ + u2 * bt₂) := by ring
  -- `max(deg ℓh₁, deg ℓh₂) = 2`, hence `deg h ≤ 4`
  have hmax_deg : ℓh₁.natDegree = 2 ∨ ℓh₂.natDegree = 2 := by
    by_contra hnot; push_neg at hnot
    -- Both `ℓt₁.coeff 3 = 0` and `ℓt₂.coeff 3 = 0`, meaning `u(0, 1) = (0, c021, -c030)` is in `ker L1s ∩ ker L2s`!
    have hc1_3 : ℓt₁.coeff 3 = 0 := by
      rw [hℓh1, Polynomial.coeff_X_mul]
      have hle : ℓh₁.natDegree ≤ 2 := by
        by_cases hz : ℓh₁ = 0
        · simp [hz]
        · have := natDegree_X_mul hz; rw [← hℓh1] at this; omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hc2_3 : ℓt₂.coeff 3 = 0 := by
      rw [hℓh2, Polynomial.coeff_X_mul]
      have hle : ℓh₂.natDegree ≤ 2 := by
        by_cases hz : ℓh₂ = 0
        · simp [hz]
        · have := natDegree_X_mul hz; rw [← hℓh2] at this; omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hL1_inf : L1s 1 * F2.c021 - L1s 2 * F2.c030 = 0 := by
      have hexp : ℓt₁ = C (L1s 1 * F2.c021 - L1s 2 * F2.c030) * X ^ 3 +
          C (L1s 0 * F2.c021 + L1s 1 * F2.c111 - L1s 2 * F2.c120) * X ^ 2 +
          C (L1s 0 * F2.c111 + L1s 1 * F2.c201 - L1s 2 * F2.c210) * X +
          C (L1s 0 * F2.c201 - L1s 2 * F2.c300) := by
        dsimp only [ℓt₁, q₂, c₃]; simp only [map_add, map_mul, map_sub]; ring
      rw [hexp] at hc1_3
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc1_3
      norm_num at hc1_3; linear_combination hc1_3
    have hL2_inf : L2s 1 * F2.c021 - L2s 2 * F2.c030 = 0 := by
      have hexp : ℓt₂ = C (L2s 1 * F2.c021 - L2s 2 * F2.c030) * X ^ 3 +
          C (L2s 0 * F2.c021 + L2s 1 * F2.c111 - L2s 2 * F2.c120) * X ^ 2 +
          C (L2s 0 * F2.c111 + L2s 1 * F2.c201 - L2s 2 * F2.c210) * X +
          C (L2s 0 * F2.c201 - L2s 2 * F2.c300) := by
        dsimp only [ℓt₂, q₂, c₃]; simp only [map_add, map_mul, map_sub]; ring
      rw [hexp] at hc2_3
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc2_3
      norm_num at hc2_3; linear_combination hc2_3
    by_cases hq22 : F2.c021 = 0
    · have hc030 : F2.c030 ≠ 0 := fun hc0 =>
        hno_common_K 0 1 (Or.inr one_ne_zero) ⟨by simp [hq22], by simp [hc0]⟩
      rw [hq22, mul_zero, zero_sub, neg_eq_zero] at hL1_inf hL2_inf
      rcases hLs_2_ne with h | h
      · exact h ((mul_eq_zero.mp hL1_inf).resolve_right hc030)
      · exact h ((mul_eq_zero.mp hL2_inf).resolve_right hc030)
    · have h1_0' : L1s 0 = -(L1s 2 * R₀ 2) := by
        simp [Fin.sum_univ_three, R0'] at hR0'_L1; linear_combination hR0'_L1
      have h2_0' : L2s 0 = -(L2s 2 * R₀ 2) := by
        simp [Fin.sum_univ_three, R0'] at hR0'_L2; linear_combination hR0'_L2
      have hmid : L2s 2 * L1s 1 - L1s 2 * L2s 1 = 0 := by
        have : (L2s 2 * L1s 1 - L1s 2 * L2s 1) * F2.c021 = 0 := by
          linear_combination L2s 2 * hL1_inf - L1s 2 * hL2_inf
        exact (mul_eq_zero.mp this).resolve_right hq22
      have hdep : L2s 2 • L1s + (-L1s 2) • L2s = 0 := by
        funext i; fin_cases i
        · simp [h1_0', h2_0']; ring
        · simp; linear_combination hmid
        · simp; ring
      have hc0 := Fintype.linearIndependent_iff.mp hLs_li ![L2s 2, -L1s 2] (by simpa [Fin.sum_univ_two] using hdep) 0
      have hc1 := Fintype.linearIndependent_iff.mp hLs_li ![L2s 2, -L1s 2] (by simpa [Fin.sum_univ_two] using hdep) 1
      simp at hc0 hc1; rcases hLs_2_ne with h | h <;> contradiction
  have hh_deg : h.natDegree ≤ 4 := by
    by_cases hh0 : h = 0
    · simp [hh0]
    · rcases hmax_deg with h1 | h2'
      · have hne1 : ℓh₁ ≠ 0 := by intro hz; rw [hz, natDegree_zero] at h1; omega
        have := natDegree_mul hne1 hh0; rw [← hbt1_h] at this; omega
      · have hne2 : ℓh₂ ≠ 0 := by intro hz; rw [hz, natDegree_zero] at h2'; omega
        have := natDegree_mul hne2 hh0; rw [← hbt2_h] at this; omega
  have hh_poly : h = C (h.coeff 4) * X ^ 4 + C (h.coeff 3) * X ^ 3 +
      C (h.coeff 2) * X ^ 2 + C (h.coeff 1) * X + C (h.coeff 0) := by
    ext n; rcases n with _ | _ | _ | _ | _ | n <;> simp [coeff_X_pow]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  -- `h(0) ≠ 0`, else `B1s(R0') = B2s(R0') = 0`, making `R0'` a second singular point of `F2`!
  have hh0_ne : h.eval 0 ≠ 0 := by
    intro hh0
    have hB1_R0 : evalQuadric B1s R0' = 0 := by
      have h1 : bt₁.eval 0 = 0 := by rw [hbt1_h, eval_mul, hh0, mul_zero]
      rw [hbt1_eval, hu0_eq, evalQuadric_smul] at h1
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hq20_ne)
    have hB2_R0 : evalQuadric B2s R0' = 0 := by
      have h2' : bt₂.eval 0 = 0 := by rw [hbt2_h, eval_mul, hh0, mul_zero]
      rw [hbt2_eval, hu0_eq, evalQuadric_smul] at h2'
      exact (mul_eq_zero.mp h2').resolve_left (pow_ne_zero 2 hq20_ne)
    have hR0'_sing : F2.IsSingularAt R0' :=
      Cubic3.pencilCubic_singular_of_common_zero L1s L2s B1s B2s
        (fun h0 => by have := congrFun h0 0; simp [R0'] at this)
        hR0'_L1 hR0'_L2 hB1_R0 hB2_R0
    have hR0'_K : (F2.map f).IsSingularAt (fun i => f (R0' i)) := by
      refine ⟨fun h0 => by have := congrFun h0 0; simp [R0'] at this, ?_, ?_, ?_, ?_⟩
      · have := congrArg f hR0'_sing.2.1; simpa [Cubic3.eval, Cubic3.map] using this
      · have := congrArg f hR0'_sing.2.2.1; simpa [Cubic3.d0, Cubic3.map, map_ofNat] using this
      · have := congrArg f hR0'_sing.2.2.2.1; simpa [Cubic3.d1, Cubic3.map, map_ofNat] using this
      · have := congrArg f hR0'_sing.2.2.2.2; simpa [Cubic3.d2, Cubic3.map, map_ofNat] using this
    have he2_K : (F2.map f).IsSingularAt ![0, 0, 1] := by
      refine ⟨fun h0 => by have := congrFun h0 2; simp at this, ?_, ?_, ?_, ?_⟩
      · have := congrArg f hF2_e2_sing.2.1; simpa [Cubic3.eval, Cubic3.map] using this
      · have := congrArg f hF2_e2_sing.2.2.1; simpa [Cubic3.d0, Cubic3.map, map_ofNat] using this
      · have := congrArg f hF2_e2_sing.2.2.2.1; simpa [Cubic3.d1, Cubic3.map, map_ofNat] using this
      · have := congrArg f hF2_e2_sing.2.2.2.2; simpa [Cubic3.d2, Cubic3.map, map_ofNat] using this
    obtain ⟨c, hc⟩ := Cubic3.singular_point_unique h2K hF2_K_ne hF2_K_irr he2_K hR0'_K
    have := congrFun hc 0; simp [R0'] at this
  -- Define `π : F⁵ →ₗ F⁴` from `(-h, X q₂, X² q₂, -X c₃)`
  let π : (Fin 5 → F) →ₗ[F] (Fin 4 → F) :=
    { toFun := fun v =>
        ![-(h.coeff 0 * v 0 + h.coeff 1 * v 1 + h.coeff 2 * v 2 + h.coeff 3 * v 3 + h.coeff 4 * v 4),
          F2.c201 * v 1 + F2.c111 * v 2 + F2.c021 * v 3,
          F2.c201 * v 2 + F2.c111 * v 3 + F2.c021 * v 4,
          -(F2.c300 * v 1 + F2.c210 * v 2 + F2.c120 * v 3 + F2.c030 * v 4)]
      map_add' := fun x y => by funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by funext i; fin_cases i <;> simp <;> ring }
  -- `π` is surjective, so `dim ker π = 1`
  have hπ_ker_dim : Module.finrank F (LinearMap.ker π) = 1 := by
    have hsurj : Function.Surjective π := by
      by_contra hns
      have hlt : Module.finrank F (LinearMap.range π) < 4 := by
        have hle : Module.finrank F (LinearMap.range π) ≤ 4 :=
          (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
        rcases hle.eq_or_lt with heq | hlt
        · exfalso; apply hns; rw [← LinearMap.range_eq_top]
          exact Submodule.eq_top_of_finrank_eq (by rw [heq, Module.finrank_fin_fun])
        · exact hlt
      let ψ : (Fin 4 → F) →ₗ[F] (Fin 5 → F) :=
        { toFun := fun w j => ∑ i : Fin 4, w i * π (Pi.single j 1) i
          map_add' := fun x y => by funext j; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c x => by funext j; simp [Finset.mul_sum, mul_assoc] }
      have hker_ψ : 0 < Module.finrank F (LinearMap.ker ψ) := by
        have h1 := LinearMap.finrank_range_add_finrank_ker ψ
        let A : Matrix (Fin 4) (Fin 5) F := fun i j => π (Pi.single j 1) i
        have hπ_eq : ∀ v, π v = A.mulVec v := fun v => by
          have hv : v = ∑ j : Fin 5, v j • Pi.single j (1 : F) := by funext k; simp [Pi.single_apply]
          conv_lhs => rw [hv, map_sum]
          funext i; simp [A, Matrix.mulVec, dotProduct, map_smul, Finset.sum_apply, mul_comm]
        have hψ_eq : ∀ w, ψ w = A.transpose.mulVec w := fun w => by
          funext j
          change ∑ i : Fin 4, w i * π (Pi.single j 1) i = ∑ i : Fin 4, A.transpose j i * w i
          exact Finset.sum_congr rfl fun i _ => mul_comm (w i) (π (Pi.single j 1) i)
        have hrg : Module.finrank F (LinearMap.range ψ) = Module.finrank F (LinearMap.range π) := by
          have h1' : LinearMap.range ψ = LinearMap.range A.transpose.mulVecLin := by
            ext y; simp only [LinearMap.mem_range]
            exact ⟨fun ⟨w, hw⟩ => ⟨w, hw ▸ (hψ_eq w).symm⟩, fun ⟨w, hw⟩ => ⟨w, hw ▸ hψ_eq w⟩⟩
          have h2' : LinearMap.range π = LinearMap.range A.mulVecLin := by
            ext y; simp only [LinearMap.mem_range]
            exact ⟨fun ⟨v, hv⟩ => ⟨v, hv ▸ (hπ_eq v).symm⟩, fun ⟨v, hv⟩ => ⟨v, hv ▸ hπ_eq v⟩⟩
          rw [h1', h2']; exact Matrix.rank_transpose A
        rw [hrg, Module.finrank_fin_fun] at h1; omega
      have hne_ker : LinearMap.ker ψ ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hker_ψ; omega
      obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_ker
      have hj : ∀ j : Fin 5, ∑ i : Fin 4, w i * π (Pi.single j 1) i = 0 := fun j =>
        congrFun (LinearMap.mem_ker.mp hw_mem) j
      have h0 := hj 0; have h1 := hj 1; have h2' := hj 2; have h3 := hj 3; have h4 := hj 4
      simp [π, Fin.sum_univ_four] at h0 h1 h2' h3 h4
      have hw0 : w 0 = 0 := h0.resolve_right (by rwa [Polynomial.coeff_zero_eq_eval_zero])
      rw [hw0] at h1 h2' h3 h4
      -- Now `(w 1 + w 2 X) * q₂ = w 3 * c₃`!
      have hrel : (C (w 2) * X + C (w 1)) * q₂ = C (w 3) * c₃ := by
        have hprod : (C (w 2) * X + C (w 1)) * q₂ =
            C (w 2 * F2.c021) * X ^ 3 + C (w 2 * F2.c111 + w 1 * F2.c021) * X ^ 2 +
            C (w 2 * F2.c201 + w 1 * F2.c111) * X + C (w 1 * F2.c201) := by
          dsimp only [q₂]; simp only [map_add, map_mul]; ring
        rw [hprod]
        ext n; rcases n with _ | _ | _ | _ | n
        · simp only [c₃, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num; linear_combination h1
        · simp only [c₃, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num; linear_combination h2'
        · simp only [c₃, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num; linear_combination h3
        · simp only [c₃, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num; linear_combination h4
        · have hdL : (C (w 2 * F2.c021) * X ^ 3 + C (w 2 * F2.c111 + w 1 * F2.c021) * X ^ 2 +
              C (w 2 * F2.c201 + w 1 * F2.c111) * X + C (w 1 * F2.c201)).natDegree ≤ 3 := by compute_degree!
          have hdR : (C (w 3) * c₃).natDegree ≤ 3 := by dsimp only [c₃]; compute_degree!
          rw [coeff_eq_zero_of_natDegree_lt (by omega : _ < n + 4),
              coeff_eq_zero_of_natDegree_lt (by omega : _ < n + 4)]
      by_cases hw3 : w 3 = 0
      · rw [hw3, map_zero, zero_mul] at hrel
        have hq2_ne : q₂ ≠ 0 := fun hz => hq20_ne (by have := congrArg (fun p : F[X] => p.coeff 0) hz; simpa [q₂] using this)
        have hlin0 := (mul_eq_zero.mp hrel).resolve_right hq2_ne
        apply hw_ne; funext i; fin_cases i
        · exact hw0
        · have := congrArg (fun p : F[X] => p.coeff 0) hlin0; simpa using this
        · have := congrArg (fun p : F[X] => p.coeff 1) hlin0; simpa using this
        · exact hw3
      · -- `w 3 ≠ 0` → `q₂ ∣ c₃`! If `deg q₂ ≥ 1` then `q₂` has a root in `K` (common root with `c₃`!),
        -- and if `deg q₂ = 0` then `c021 = c111 = 0`, so `q₂ = c201`, and `c₃` has deg ≤ 1 (`c030 = c120 = 0`),
        -- giving `(0, 1)` as a common root of `q₂` and `c₃`!
        by_cases hqdeg : 0 < q₂.natDegree
        · have hqK_deg : 0 < (q₂.map f).natDegree := by
            rw [Polynomial.natDegree_map_eq_of_injective f.injective]; exact hqdeg
          obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (q₂.map f)
            (by rw [Polynomial.degree_eq_natDegree (by intro hz; rw [hz, natDegree_zero] at hqK_deg; omega)]; exact_mod_cast hqK_deg.ne')
          have hqα : (q₂.map f).eval α = 0 := Polynomial.IsRoot.def.mp hα
          have hcα : (c₃.map f).eval α = 0 := by
            have := congrArg (fun p : F[X] => (p.map f).eval α) hrel
            simp only [Polynomial.map_mul, eval_mul, Polynomial.map_C, eval_C, hqα, mul_zero] at this
            exact (mul_eq_zero.mp this.symm).resolve_left (fun h => hw3 (f.injective (by simpa using h)))
          exact hno_common_K 1 α (Or.inl one_ne_zero)
            ⟨by simp [q₂] at hqα; linear_combination hqα, by simp [c₃] at hcα; linear_combination hcα⟩
        · have hq0 : q₂.natDegree = 0 := by omega
          have hc021 : F2.c021 = 0 := by
            have := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q₂.natDegree < 2)
            simpa [q₂] using this
          have hc030 : F2.c030 = 0 := by
            have := congrArg (fun p : F[X] => p.coeff 3) hrel
            have hprod : (C (w 2) * X + C (w 1)) * q₂ =
                C (w 2 * F2.c021) * X ^ 3 + C (w 2 * F2.c111 + w 1 * F2.c021) * X ^ 2 +
                C (w 2 * F2.c201 + w 1 * F2.c111) * X + C (w 1 * F2.c201) := by
              dsimp only [q₂]; simp only [map_add, map_mul]; ring
            rw [hprod] at this
            simp only [c₃, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, hc021, mul_zero,
              zero_mul, add_zero, zero_add] at this
            norm_num at this
            exact this.resolve_left hw3
          exact hno_common_K 0 1 (Or.inr one_ne_zero) ⟨by simp [hc021], by simp [hc030]⟩
    have h1 := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
    omega
  have hne_ker : LinearMap.ker π ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hπ_ker_dim; omega
  obtain ⟨Qstar, hQstar_mem, hQstar_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_ker
  have hker_eq : ∀ v, π v = 0 ↔ ∃ c : F, v = c • Qstar := by
    have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hπ_ker_dim hQstar_mem hQstar_ne
    intro v; rw [← LinearMap.mem_ker, hspan, Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  have hQstar_not_rnc : Qstar ∉ rationalNormalCone 4 := by
    rintro (⟨c, x, hcx⟩ | hinf)
    · have hc_ne : c ≠ 0 := fun hc0 => hQstar_ne (by funext i; simp [hcx i, hc0])
      have hπ0 : π (rncPoint F 5 (some x)) = 0 := by
        have h := LinearMap.mem_ker.mp hQstar_mem
        have heq : Qstar = c • rncPoint F 5 (some x) := by funext i; fin_cases i <;> simp [rncPoint, hcx]
        rw [heq, map_smul] at h; exact (smul_eq_zero.mp h).resolve_left hc_ne
      have h0 := congrFun hπ0 0; have h1 := congrFun hπ0 1; have h3 := congrFun hπ0 3
      simp [π, rncPoint] at h0 h1 h3
      have hx_ne : x ≠ 0 := by
        intro hx0; rw [hx0] at h0; simp at h0
        exact hh0_ne (by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact h0)
      have hq0 : F2.c201 + F2.c111 * x + F2.c021 * x ^ 2 = 0 := by
        have : x * (F2.c201 + F2.c111 * x + F2.c021 * x ^ 2) = 0 := by linear_combination h1
        exact (mul_eq_zero.mp this).resolve_left hx_ne
      have hc0 : F2.c300 + F2.c210 * x + F2.c120 * x ^ 2 + F2.c030 * x ^ 3 = 0 := by
        have : x * (F2.c300 + F2.c210 * x + F2.c120 * x ^ 2 + F2.c030 * x ^ 3) = 0 := by linear_combination -h3
        exact (mul_eq_zero.mp this).resolve_left hx_ne
      exact hno_common_K 1 (f x) (Or.inl one_ne_zero)
        ⟨by have := congrArg f hq0; simp only [map_add, map_mul, map_pow, map_zero] at this; linear_combination this,
         by have := congrArg f hc0; simp only [map_add, map_mul, map_pow, map_zero] at this; linear_combination this⟩
    · have hQ4 : Qstar 4 ≠ 0 := by
        intro h4; apply hQstar_ne; funext i; fin_cases i
        · exact hinf 0 (by decide)
        · exact hinf 1 (by decide)
        · exact hinf 2 (by decide)
        · exact hinf 3 (by decide)
        · exact h4
      have hπ0 := LinearMap.mem_ker.mp hQstar_mem
      have h2' := congrFun hπ0 2; have h3 := congrFun hπ0 3
      simp [π, hinf 0 (by decide), hinf 1 (by decide), hinf 2 (by decide), hinf 3 (by decide)] at h2' h3
      have hq0 : F2.c021 = 0 := h2'.resolve_right hQ4
      have hc0 : F2.c030 = 0 := h3.resolve_right hQ4
      exact hno_common_K 0 1 (Or.inr one_ne_zero) ⟨by simp [hq0], by simp [hc0]⟩
  -- Build `S2_good = {v ∈ S2.erase P | v 1 ≠ 0 ∨ v 2 ≠ 0}` of size `≥ n - 2`
  let S2' := S2.erase ![1, 0, 0, 0]
  let S2_bad := S2'.filter (fun v => v 1 = 0 ∧ v 2 = 0)
  have hbad_card : S2_bad.card ≤ 1 := by
    let L : Submodule F (Fin 4 → F) := Submodule.span F {![1, 0, 0, 0], ![0, 0, 0, 1]}
    have hL_dim : Module.finrank F L = 2 := by
      have hli : LinearIndependent F ![(![1, 0, 0, 0] : Fin 4 → F), ![0, 0, 0, 1]] := by
        rw [Fintype.linearIndependent_iff]; intro c hc i
        have h0 := congrFun hc 0; have h3 := congrFun hc 3
        simp [Fin.sum_univ_two] at h0 h3; fin_cases i <;> assumption
      have hsp : L = Submodule.span F (Set.range ![(![1, 0, 0, 0] : Fin 4 → F), ![0, 0, 0, 1]]) := by
        dsimp only [L]; congr 1; ext x; simp; exact or_comm
      rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
    have hle2 := line_card_le_two_of_arc harc2 L hL_dim
    have hsub : insert ![1, 0, 0, 0] S2_bad ⊆ S2.filter (fun v => v ∈ L) := by
      intro v hv; rw [Finset.mem_insert] at hv; rw [Finset.mem_filter]
      rcases hv with rfl | hv
      · exact ⟨hP2, Submodule.subset_span (by simp)⟩
      · have hv' := (Finset.mem_filter.mp hv).1
        have hv12 := (Finset.mem_filter.mp hv).2
        refine ⟨(Finset.mem_erase.mp hv').2, ?_⟩
        have hv_eq : v = v 0 • ![1, 0, 0, 0] + v 3 • ![0, 0, 0, 1] := by
          funext i; fin_cases i <;> simp [hv12.1, hv12.2]
        rw [hv_eq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hnotmem : (![1, 0, 0, 0] : Fin 4 → F) ∉ S2_bad := fun h =>
      (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem] at this; omega
  let S2_good := S2'.filter (fun v => ¬ (v 1 = 0 ∧ v 2 = 0))
  have hgood_card : S1.card - 2 ≤ S2_good.card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := S2') (p := fun v => v 1 = 0 ∧ v 2 = 0)
    have hS2'_card : S2'.card = S1.card - 1 := by
      dsimp only [S2']; rw [Finset.card_erase_of_mem hP2, hS2_card]
    dsimp only [S2_bad, S2_good] at hbad_card ⊢; omega
  -- Map `S2_good` to `Tset : Finset (Option F)` via `tOf v = if v 1 = 0 then none else some (v 2 / v 1)`
  let tOf : (Fin 4 → F) → Option F := fun v => if v 1 = 0 then none else some (v 2 / v 1)
  have h0_not_Tset : some (0 : F) ∉ S2_good.image tOf := by
    intro hmem
    obtain ⟨v, hv, htv⟩ := Finset.mem_image.mp hmem
    have hv12 : v 1 ≠ 0 ∨ v 2 ≠ 0 := not_and_or.mp (Finset.mem_filter.mp hv).2
    have hv1 : v 1 ≠ 0 := by intro h0; simp [tOf, h0] at htv
    have hv2 : v 2 = 0 := by
      simp [tOf, hv1] at htv; exact htv
    have hvS2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).2
    have hQ1v := hS2_Q1 v hvS2; have hQ2v := hS2_Q2 v hvS2
    have hFv : F2.eval (projFromE0 v) = 0 := by
      rw [Cubic3.pencilCubic_eval]
      linear_combination (∑ j, L1s j * projFromE0 v j) * hQ2v - (∑ j, L2s j * projFromE0 v j) * hQ1v
    -- `projFromE0 v = ![v 1, 0, v 3]` satisfies `F2(v 1, 0, v 3) = v 1^2 (c201 v 3 + c300 v 1) = 0` → `projFromE0 v = v 1 • R0'`!
    have hv3_eq : v 3 = v 1 * R₀ 2 := by
      simp only [Cubic3.eval, projFromE0, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hv2, h2_c003, h2_c102, h2_c012] at hFv
      have : v 1 ^ 2 * F2.c201 * (v 3 - v 1 * R₀ 2) = 0 := by
        linear_combination hFv - v 1 ^ 3 * hR0'_z
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero (pow_ne_zero 2 hv1) hq20_ne))
    have hproj_eq : projFromE0 v = v 1 • R0' := by
      funext i; fin_cases i <;> simp [projFromE0, R0', hv2, hv3_eq]
    rw [hproj_eq] at hQ1v hQ2v
    have hL1v : ∑ j, L1s j * (v 1 • R0') j = 0 := by
      have : ∑ j, L1s j * (v 1 • R0') j = v 1 * (∑ j, L1s j * R0' j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp; ring
      rw [this, hR0'_L1, mul_zero]
    have hL2v : ∑ j, L2s j * (v 1 • R0') j = 0 := by
      have : ∑ j, L2s j * (v 1 • R0') j = v 1 * (∑ j, L2s j * R0' j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp; ring
      rw [this, hR0'_L2, mul_zero]
    rw [hL1v, mul_zero, zero_add, evalQuadric_smul] at hQ1v
    rw [hL2v, mul_zero, zero_add, evalQuadric_smul] at hQ2v
    have hB1_0 : evalQuadric B1s R0' = 0 := (mul_eq_zero.mp hQ1v).resolve_left (pow_ne_zero 2 hv1)
    have hB2_0 : evalQuadric B2s R0' = 0 := (mul_eq_zero.mp hQ2v).resolve_left (pow_ne_zero 2 hv1)
    have hbt1_0 : bt₁.eval 0 = 0 := by rw [hbt1_eval, hu0_eq, evalQuadric_smul, hB1_0, mul_zero]
    have hbt2_0 : bt₂.eval 0 = 0 := by rw [hbt2_eval, hu0_eq, evalQuadric_smul, hB2_0, mul_zero]
    rw [hbt1_h, eval_mul] at hbt1_0; rw [hbt2_h, eval_mul] at hbt2_0
    have h10 := (mul_eq_zero.mp hbt1_0).resolve_right hh0_ne
    have h20 := (mul_eq_zero.mp hbt2_0).resolve_right hh0_ne
    have := congrArg (eval 0) hbez; simp [h10, h20] at this
  -- Every `v ∈ S2_good` is a nonzero scalar multiple of `π (rncPoint 5 (tOf v))`
  have hparam_v : ∀ v ∈ S2_good, ∃ c : F, c ≠ 0 ∧ v = c • π (rncPoint F 5 (tOf v)) := by
    intro v hv
    have hvS2' := (Finset.mem_filter.mp hv).1
    have hvS2 := (Finset.mem_erase.mp hvS2').2
    have hv12 : v 1 ≠ 0 ∨ v 2 ≠ 0 := not_and_or.mp (Finset.mem_filter.mp hv).2
    have hQ1v := hS2_Q1 v hvS2; have hQ2v := hS2_Q2 v hvS2
    have hFv : F2.eval (projFromE0 v) = 0 := by
      rw [Cubic3.pencilCubic_eval]
      linear_combination (∑ j, L1s j * projFromE0 v j) * hQ2v - (∑ j, L2s j * projFromE0 v j) * hQ1v
    by_cases hv1 : v 1 = 0
    · have hv2 : v 2 ≠ 0 := hv12.resolve_left (not_not.mpr hv1)
      have hq021 : F2.c021 ≠ 0 := by
        intro hq0
        have hc0 : F2.c030 = 0 := by
          simp [Cubic3.eval, projFromE0, hv1, h2_c003, h2_c102, h2_c012, hq0] at hFv
          exact hFv.resolve_right hv2
        exact hno_common_K 0 1 (Or.inr one_ne_zero) ⟨by simp [hq0], by simp [hc0]⟩
      have hv3_eq : v 3 * F2.c021 + F2.c030 * v 2 = 0 := by
        simp [Cubic3.eval, projFromE0, hv1, h2_c003, h2_c102, h2_c012] at hFv
        have : v 2 ^ 2 * (v 3 * F2.c021 + F2.c030 * v 2) = 0 := by linear_combination hFv
        exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hv2)
      have hproj_eq : projFromE0 v = (v 2 / F2.c021) • ![0, F2.c021, -F2.c030] := by
        funext i; fin_cases i
        · simp [projFromE0, hv1]
        · simp [projFromE0]; field_simp [hq021]
        · simp [projFromE0]; field_simp [hq021]; linear_combination hv3_eq
      -- Leading coefficients of `ℓt₁, ℓt₂` and `bt₁, bt₂` relate `v 0` to `h.coeff 4`
      have hℓh1_2 : ℓh₁.coeff 2 = L1s 1 * F2.c021 - L1s 2 * F2.c030 := by
        have hexp : ℓt₁ = C (L1s 1 * F2.c021 - L1s 2 * F2.c030) * X ^ 3 +
            C (L1s 0 * F2.c021 + L1s 1 * F2.c111 - L1s 2 * F2.c120) * X ^ 2 +
            C (L1s 0 * F2.c111 + L1s 1 * F2.c201 - L1s 2 * F2.c210) * X +
            C (L1s 0 * F2.c201 - L1s 2 * F2.c300) := by
          dsimp only [ℓt₁, q₂, c₃]; simp only [map_add, map_mul, map_sub]; ring
        have := congrArg (fun p : F[X] => p.coeff 3) hℓh1
        rw [Polynomial.coeff_X_mul, hexp] at this
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
        norm_num at this; linear_combination this.symm
      have hℓh2_2 : ℓh₂.coeff 2 = L2s 1 * F2.c021 - L2s 2 * F2.c030 := by
        have hexp : ℓt₂ = C (L2s 1 * F2.c021 - L2s 2 * F2.c030) * X ^ 3 +
            C (L2s 0 * F2.c021 + L2s 1 * F2.c111 - L2s 2 * F2.c120) * X ^ 2 +
            C (L2s 0 * F2.c111 + L2s 1 * F2.c201 - L2s 2 * F2.c210) * X +
            C (L2s 0 * F2.c201 - L2s 2 * F2.c300) := by
          dsimp only [ℓt₂, q₂, c₃]; simp only [map_add, map_mul, map_sub]; ring
        have := congrArg (fun p : F[X] => p.coeff 3) hℓh2
        rw [Polynomial.coeff_X_mul, hexp] at this
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
        norm_num at this; linear_combination this.symm
      have hbt_c6 : ∀ B : Quadric F 3, (bPoly B).coeff 6 = evalQuadric B ![0, F2.c021, -F2.c030] := fun B => by
        have h1 : (bPoly B).coeff 6 = B ⟨(1, 1), by decide⟩ * F2.c021 ^ 2 -
            B ⟨(1, 2), by decide⟩ * F2.c021 * F2.c030 + B ⟨(2, 2), by decide⟩ * F2.c030 ^ 2 := by
          -- Coefficient of `X^6` in `bPoly B`: only the `X^2 q₂^2`, `X q₂ (-c₃)`, `c₃^2` terms reach degree 6
          have hd1 : (C (B ⟨(0, 0), by decide⟩) * q₂ ^ 2 + C (B ⟨(0, 1), by decide⟩) * (X * q₂ ^ 2) +
              C (B ⟨(0, 2), by decide⟩) * (q₂ * (-c₃))).natDegree ≤ 5 := by dsimp only [q₂, c₃]; compute_degree!
          have hq_lead : (X ^ 2 * q₂ ^ 2).coeff 6 = F2.c021 ^ 2 := by
            have : q₂ ^ 2 = C (F2.c021 ^ 2) * X ^ 4 + C (2 * F2.c021 * F2.c111) * X ^ 3 +
                C (2 * F2.c021 * F2.c201 + F2.c111 ^ 2) * X ^ 2 + C (2 * F2.c111 * F2.c201) * X + C (F2.c201 ^ 2) := by
              dsimp only [q₂]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring
            rw [this, Polynomial.coeff_X_pow_mul]
            simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
          have hqc_lead : (X * q₂ * (-c₃)).coeff 6 = -(F2.c021 * F2.c030) := by
            have hdeg : (q₂ * c₃ - C (F2.c021 * F2.c030) * X ^ 5).natDegree ≤ 4 := by
              have : q₂ * c₃ - C (F2.c021 * F2.c030) * X ^ 5 =
                  C (F2.c021 * F2.c120 + F2.c111 * F2.c030) * X ^ 4 +
                  C (F2.c021 * F2.c210 + F2.c111 * F2.c120 + F2.c201 * F2.c030) * X ^ 3 +
                  C (F2.c021 * F2.c300 + F2.c111 * F2.c210 + F2.c201 * F2.c120) * X ^ 2 +
                  C (F2.c111 * F2.c300 + F2.c201 * F2.c210) * X + C (F2.c201 * F2.c300) := by
                dsimp only [q₂, c₃]; simp only [map_add, map_mul]; ring
              rw [this]; compute_degree!
            have hqcc : (q₂ * c₃).coeff 5 = F2.c021 * F2.c030 := by
              have := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by decide : 4 < 5))
              simp only [coeff_sub, coeff_C_mul, coeff_X_pow] at this; norm_num at this
              linear_combination this
            have : X * q₂ * (-c₃) = -(X * (q₂ * c₃)) := by ring
            rw [this, coeff_neg, coeff_X_mul, hqcc]
          have hc_lead : (c₃ ^ 2).coeff 6 = F2.c030 ^ 2 := by
            have hdeg : (c₃ ^ 2 - C (F2.c030 ^ 2) * X ^ 6).natDegree ≤ 5 := by
              have : c₃ ^ 2 - C (F2.c030 ^ 2) * X ^ 6 =
                  C (2 * F2.c030 * F2.c120) * X ^ 5 +
                  C (2 * F2.c030 * F2.c210 + F2.c120 ^ 2) * X ^ 4 +
                  C (2 * F2.c030 * F2.c300 + 2 * F2.c120 * F2.c210) * X ^ 3 +
                  C (2 * F2.c120 * F2.c300 + F2.c210 ^ 2) * X ^ 2 +
                  C (2 * F2.c210 * F2.c300) * X + C (F2.c300 ^ 2) := by
                dsimp only [c₃]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring
              rw [this]; compute_degree!
            have := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by decide : 5 < 6))
            simp only [coeff_sub, coeff_C_mul, coeff_X_pow] at this; norm_num at this
            linear_combination this
          have hsplit : bPoly B = (C (B ⟨(0, 0), by decide⟩) * q₂ ^ 2 + C (B ⟨(0, 1), by decide⟩) * (X * q₂ ^ 2) +
              C (B ⟨(0, 2), by decide⟩) * (q₂ * (-c₃))) +
              C (B ⟨(1, 1), by decide⟩) * (X ^ 2 * q₂ ^ 2) +
              C (B ⟨(1, 2), by decide⟩) * (X * q₂ * (-c₃)) +
              C (B ⟨(2, 2), by decide⟩) * c₃ ^ 2 := rfl
          rw [hsplit, coeff_add, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd1 (by decide : 5 < 6)),
              hq_lead, hqc_lead, hc_lead]
          ring
        rw [h1, Cubic3.evalQuadric_three_expand]; simp; ring
      have hv0_eq : v 0 * F2.c021 + v 2 * h.coeff 4 = 0 := by
        rcases hmax_deg with hdeg1 | hdeg2
        · have hℓ1_ne : ℓh₁.coeff 2 ≠ 0 := by
            intro h0
            have hne1 : ℓh₁ ≠ 0 := by intro hz; rw [hz, natDegree_zero] at hdeg1; omega
            have := Polynomial.leadingCoeff_ne_zero.mpr hne1
            rw [Polynomial.leadingCoeff, hdeg1] at this; exact this h0
          have h6 : (bPoly B1s).coeff 6 = ℓh₁.coeff 2 * h.coeff 4 := by
            change bt₁.coeff 6 = _
            rw [hbt1_h]
            have hℓp : ℓh₁ = C (ℓh₁.coeff 2) * X ^ 2 + C (ℓh₁.coeff 1) * X + C (ℓh₁.coeff 0) := by
              ext n; rcases n with _ | _ | _ | n <;> simp [coeff_X_pow]
              exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            have hdeg_diff : (ℓh₁ * h - C (ℓh₁.coeff 2 * h.coeff 4) * X ^ 6).natDegree ≤ 5 := by
              have : ℓh₁ * h - C (ℓh₁.coeff 2 * h.coeff 4) * X ^ 6 =
                  C (ℓh₁.coeff 2 * h.coeff 3 + ℓh₁.coeff 1 * h.coeff 4) * X ^ 5 +
                  C (ℓh₁.coeff 2 * h.coeff 2 + ℓh₁.coeff 1 * h.coeff 3 + ℓh₁.coeff 0 * h.coeff 4) * X ^ 4 +
                  C (ℓh₁.coeff 2 * h.coeff 1 + ℓh₁.coeff 1 * h.coeff 2 + ℓh₁.coeff 0 * h.coeff 3) * X ^ 3 +
                  C (ℓh₁.coeff 2 * h.coeff 0 + ℓh₁.coeff 1 * h.coeff 1 + ℓh₁.coeff 0 * h.coeff 2) * X ^ 2 +
                  C (ℓh₁.coeff 1 * h.coeff 0 + ℓh₁.coeff 0 * h.coeff 1) * X + C (ℓh₁.coeff 0 * h.coeff 0) := by
                conv_lhs => lhs; rw [hℓp, hh_poly]
                simp only [map_add, map_mul]; ring
              rw [this]; compute_degree!
            have := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_diff (by decide : 5 < 6))
            simp only [coeff_sub, coeff_C_mul, coeff_X_pow] at this; norm_num at this
            linear_combination this
          rw [hproj_eq, evalQuadric_smul] at hQ1v
          have hL1p : ∑ j, L1s j * ((v 2 / F2.c021) • ![0, F2.c021, -F2.c030]) j =
              (v 2 / F2.c021) * ℓh₁.coeff 2 := by
            rw [hℓh1_2]; simp [Fin.sum_univ_three]; ring
          rw [hL1p, ← hbt_c6 B1s, h6] at hQ1v
          have hfac : (v 2 / F2.c021) * ℓh₁.coeff 2 * (v 0 + (v 2 / F2.c021) * h.coeff 4) = 0 := by
            linear_combination hQ1v
          have h0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (div_ne_zero hv2 hq021) hℓ1_ne)
          have : F2.c021 * (v 0 + v 2 / F2.c021 * h.coeff 4) = 0 := by rw [h0, mul_zero]
          field_simp [hq021] at this; linear_combination this
        · have hℓ2_ne : ℓh₂.coeff 2 ≠ 0 := by
            intro h0
            have hne2 : ℓh₂ ≠ 0 := by intro hz; rw [hz, natDegree_zero] at hdeg2; omega
            have := Polynomial.leadingCoeff_ne_zero.mpr hne2
            rw [Polynomial.leadingCoeff, hdeg2] at this; exact this h0
          have h6 : (bPoly B2s).coeff 6 = ℓh₂.coeff 2 * h.coeff 4 := by
            change bt₂.coeff 6 = _
            rw [hbt2_h]
            have hℓp : ℓh₂ = C (ℓh₂.coeff 2) * X ^ 2 + C (ℓh₂.coeff 1) * X + C (ℓh₂.coeff 0) := by
              ext n; rcases n with _ | _ | _ | n <;> simp [coeff_X_pow]
              exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            have hdeg_diff : (ℓh₂ * h - C (ℓh₂.coeff 2 * h.coeff 4) * X ^ 6).natDegree ≤ 5 := by
              have : ℓh₂ * h - C (ℓh₂.coeff 2 * h.coeff 4) * X ^ 6 =
                  C (ℓh₂.coeff 2 * h.coeff 3 + ℓh₂.coeff 1 * h.coeff 4) * X ^ 5 +
                  C (ℓh₂.coeff 2 * h.coeff 2 + ℓh₂.coeff 1 * h.coeff 3 + ℓh₂.coeff 0 * h.coeff 4) * X ^ 4 +
                  C (ℓh₂.coeff 2 * h.coeff 1 + ℓh₂.coeff 1 * h.coeff 2 + ℓh₂.coeff 0 * h.coeff 3) * X ^ 3 +
                  C (ℓh₂.coeff 2 * h.coeff 0 + ℓh₂.coeff 1 * h.coeff 1 + ℓh₂.coeff 0 * h.coeff 2) * X ^ 2 +
                  C (ℓh₂.coeff 1 * h.coeff 0 + ℓh₂.coeff 0 * h.coeff 1) * X + C (ℓh₂.coeff 0 * h.coeff 0) := by
                conv_lhs => lhs; rw [hℓp, hh_poly]
                simp only [map_add, map_mul]; ring
              rw [this]; compute_degree!
            have := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_diff (by decide : 5 < 6))
            simp only [coeff_sub, coeff_C_mul, coeff_X_pow] at this; norm_num at this
            linear_combination this
          rw [hproj_eq, evalQuadric_smul] at hQ2v
          have hL2p : ∑ j, L2s j * ((v 2 / F2.c021) • ![0, F2.c021, -F2.c030]) j =
              (v 2 / F2.c021) * ℓh₂.coeff 2 := by
            rw [hℓh2_2]; simp [Fin.sum_univ_three]; ring
          rw [hL2p, ← hbt_c6 B2s, h6] at hQ2v
          have hfac : (v 2 / F2.c021) * ℓh₂.coeff 2 * (v 0 + (v 2 / F2.c021) * h.coeff 4) = 0 := by
            linear_combination hQ2v
          have h0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (div_ne_zero hv2 hq021) hℓ2_ne)
          have : F2.c021 * (v 0 + v 2 / F2.c021 * h.coeff 4) = 0 := by rw [h0, mul_zero]
          field_simp [hq021] at this; linear_combination this
      refine ⟨v 2 / F2.c021, div_ne_zero hv2 hq021, ?_⟩
      simp only [tOf, hv1, ↓reduceIte]
      funext i; fin_cases i
      · simp [π, rncPoint]; field_simp [hq021]; linear_combination hv0_eq
      · simp [π, rncPoint, hv1]
      · simp [π, rncPoint]; field_simp [hq021]
      · simp [π, rncPoint]; field_simp [hq021]; linear_combination hv3_eq
    · let x : F := v 2 / v 1
      have hx_ne : x ≠ 0 := by
        intro hx0; apply h0_not_Tset
        exact Finset.mem_image.mpr ⟨v, hv, by simp [tOf, hv1, x, hx0]⟩
      have hqx_ne : q₂.eval x ≠ 0 := by
        intro hq0
        have hqK : f F2.c201 * 1 ^ 2 + f F2.c111 * 1 * f x + f F2.c021 * (f x) ^ 2 = 0 := by
          have := congrArg f hq0; simp [q₂] at this; linear_combination this
        have hcx : c₃.eval x = 0 := by
          simp [Cubic3.eval, projFromE0, h2_c003, h2_c102, h2_c012] at hFv
          have hrel : v 1 ^ 2 * v 3 * q₂.eval x + v 1 ^ 3 * c₃.eval x = 0 := by
            simp only [q₂, c₃, eval_add, eval_mul, eval_pow, eval_C, eval_X, x]
            field_simp [hv1]; linear_combination hFv
          rw [hq0, mul_zero, zero_add] at hrel
          exact (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 3 hv1)
        have hcK : f F2.c300 * 1 ^ 3 + f F2.c210 * 1 ^ 2 * f x + f F2.c120 * 1 * (f x) ^ 2 + f F2.c030 * (f x) ^ 3 = 0 := by
          have := congrArg f hcx; simp [c₃] at this; linear_combination this
        exact hno_common_K 1 (f x) (Or.inl one_ne_zero) ⟨hqK, hcK⟩
      have hv3_eq : v 3 * q₂.eval x + v 1 * c₃.eval x = 0 := by
        simp [Cubic3.eval, projFromE0, h2_c003, h2_c102, h2_c012] at hFv
        have hrel : v 1 ^ 2 * (v 3 * q₂.eval x + v 1 * c₃.eval x) = 0 := by
          simp only [q₂, c₃, eval_add, eval_mul, eval_pow, eval_C, eval_X, x]
          field_simp [hv1]; linear_combination hFv
        exact (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 2 hv1)
      have hproj_eq : projFromE0 v = (v 1 / q₂.eval x) • ![q₂.eval x, x * q₂.eval x, -c₃.eval x] := by
        funext i; fin_cases i
        · simp [projFromE0]; field_simp [hqx_ne]
        · simp [projFromE0]; field_simp [hqx_ne]; dsimp only [x]; field_simp [hv1]
        · simp [projFromE0]; field_simp [hqx_ne]; linear_combination hv3_eq
      -- Since `IsCoprime ℓh₁ ℓh₂`, either `ℓh₁(x) ≠ 0` or `ℓh₂(x) ≠ 0`
      have hℓh_ne : ℓh₁.eval x ≠ 0 ∨ ℓh₂.eval x ≠ 0 := by
        by_contra h0; push_neg at h0
        have := congrArg (eval x) hbez; simp [h0.1, h0.2] at this
      have hv0_eq : v 0 * (x * q₂.eval x) + v 1 * h.eval x = 0 := by
        rcases hℓh_ne with h1x | h2x
        · rw [hproj_eq, evalQuadric_smul, ← hbt1_eval, hbt1_h, eval_mul] at hQ1v
          have hL1p : ∑ j, L1s j * ((v 1 / q₂.eval x) • ![q₂.eval x, x * q₂.eval x, -c₃.eval x]) j =
              (v 1 / q₂.eval x) * (x * ℓh₁.eval x) := by
            have : ∑ j, L1s j * ((v 1 / q₂.eval x) • ![q₂.eval x, x * q₂.eval x, -c₃.eval x]) j =
                (v 1 / q₂.eval x) * ℓt₁.eval x := by
              rw [hℓt1_eval, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp; ring
            rw [this, hℓh1, eval_mul, eval_X]
          rw [hL1p] at hQ1v
          have hfac : (v 1 / q₂.eval x) * ℓh₁.eval x * (v 0 * x + (v 1 / q₂.eval x) * h.eval x) = 0 := by
            linear_combination hQ1v
          have h0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (div_ne_zero hv1 hqx_ne) h1x)
          have : q₂.eval x * (v 0 * x + v 1 / q₂.eval x * h.eval x) = 0 := by rw [h0, mul_zero]
          field_simp [hqx_ne] at this; linear_combination this
        · rw [hproj_eq, evalQuadric_smul, ← hbt2_eval, hbt2_h, eval_mul] at hQ2v
          have hL2p : ∑ j, L2s j * ((v 1 / q₂.eval x) • ![q₂.eval x, x * q₂.eval x, -c₃.eval x]) j =
              (v 1 / q₂.eval x) * (x * ℓh₂.eval x) := by
            have : ∑ j, L2s j * ((v 1 / q₂.eval x) • ![q₂.eval x, x * q₂.eval x, -c₃.eval x]) j =
                (v 1 / q₂.eval x) * ℓt₂.eval x := by
              rw [hℓt2_eval, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp; ring
            rw [this, hℓh2, eval_mul, eval_X]
          rw [hL2p] at hQ2v
          have hfac : (v 1 / q₂.eval x) * ℓh₂.eval x * (v 0 * x + (v 1 / q₂.eval x) * h.eval x) = 0 := by
            linear_combination hQ2v
          have h0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (div_ne_zero hv1 hqx_ne) h2x)
          have : q₂.eval x * (v 0 * x + v 1 / q₂.eval x * h.eval x) = 0 := by rw [h0, mul_zero]
          field_simp [hqx_ne] at this; linear_combination this
      refine ⟨v 1 / (x * q₂.eval x), div_ne_zero hv1 (mul_ne_zero hx_ne hqx_ne), ?_⟩
      simp only [tOf, hv1, ↓reduceIte]
      change v = (v 1 / (x * q₂.eval x)) • π (rncPoint F 5 (some x))
      have hhx : h.coeff 0 + h.coeff 1 * x + h.coeff 2 * x ^ 2 + h.coeff 3 * x ^ 3 + h.coeff 4 * x ^ 4 = h.eval x := by
        rw [hh_poly]; simp; ring
      have hqx : F2.c201 * x + F2.c111 * x ^ 2 + F2.c021 * x ^ 3 = x * q₂.eval x := by
        simp [q₂]; ring
      have hcx : F2.c300 * x + F2.c210 * x ^ 2 + F2.c120 * x ^ 3 + F2.c030 * x ^ 4 = x * c₃.eval x := by
        simp [c₃]; ring
      have h0x : rncPoint F 5 (some x) 0 = 1 := by simp [rncPoint]
      have h1x : rncPoint F 5 (some x) 1 = x := by simp [rncPoint]
      have h2x : rncPoint F 5 (some x) 2 = x ^ 2 := by simp [rncPoint]
      have h3x : rncPoint F 5 (some x) 3 = x ^ 3 := by simp [rncPoint]
      have h4x : rncPoint F 5 (some x) 4 = x ^ 4 := by simp [rncPoint]
      have hden : x * q₂.eval x ≠ 0 := mul_ne_zero hx_ne hqx_ne
      funext i; fin_cases i
      · change v 0 = v 1 / (x * q₂.eval x) *
          -(h.coeff 0 * rncPoint F 5 (some x) 0 + h.coeff 1 * rncPoint F 5 (some x) 1 +
            h.coeff 2 * rncPoint F 5 (some x) 2 + h.coeff 3 * rncPoint F 5 (some x) 3 +
            h.coeff 4 * rncPoint F 5 (some x) 4)
        rw [h0x, h1x, h2x, h3x, h4x, div_mul_eq_mul_div, eq_div_iff hden]
        linear_combination hv0_eq + v 1 * hhx
      · change v 1 = v 1 / (x * q₂.eval x) *
          (F2.c201 * rncPoint F 5 (some x) 1 + F2.c111 * rncPoint F 5 (some x) 2 +
            F2.c021 * rncPoint F 5 (some x) 3)
        rw [h1x, h2x, h3x, div_mul_eq_mul_div, eq_div_iff hden]
        linear_combination -v 1 * hqx
      · change v 2 = v 1 / (x * q₂.eval x) *
          (F2.c201 * rncPoint F 5 (some x) 2 + F2.c111 * rncPoint F 5 (some x) 3 +
            F2.c021 * rncPoint F 5 (some x) 4)
        rw [h2x, h3x, h4x, div_mul_eq_mul_div, eq_div_iff hden]
        have hxdef : v 2 = v 1 * x := by dsimp only [x]; field_simp [hv1]
        rw [hxdef]; linear_combination -v 1 * x * hqx
      · change v 3 = v 1 / (x * q₂.eval x) *
          -(F2.c300 * rncPoint F 5 (some x) 1 + F2.c210 * rncPoint F 5 (some x) 2 +
            F2.c120 * rncPoint F 5 (some x) 3 + F2.c030 * rncPoint F 5 (some x) 4)
        rw [h1x, h2x, h3x, h4x, div_mul_eq_mul_div, eq_div_iff hden]
        linear_combination x * hv3_eq + v 1 * hcx
  -- `tOf` is injective on `S2_good` (two points with same `tOf` are proportional in the arc `S2`)
  have htOf_inj : Set.InjOn tOf (S2_good : Set (Fin 4 → F)) := by
    intro v hv w hw hvw
    obtain ⟨cv, hcv, hveq⟩ := hparam_v v hv
    obtain ⟨cw, hcw, hweq⟩ := hparam_v w hw
    rw [hvw] at hveq
    by_contra hne
    have hvS2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).2
    have hwS2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2
    have hsub : ({v, w} : Finset (Fin 4 → F)) ⊆ S2 := by
      intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
    have hli := harc2 {v, w} hsub (by rw [Finset.card_pair hne]; omega)
    let xv : ({v, w} : Finset (Fin 4 → F)) := ⟨v, by simp⟩
    let xw : ({v, w} : Finset (Fin 4 → F)) := ⟨w, by simp⟩
    have hxne : xv ≠ xw := fun h => hne (congrArg Subtype.val h)
    have huniv : (Finset.univ : Finset ({v, w} : Finset (Fin 4 → F))) = {xv, xw} := by
      ext ⟨z, hz⟩; simp [xv, xw] at hz ⊢; exact ⟨fun h => h.imp id Eq.symm, fun h => h.imp id Eq.symm⟩
    have hprop : v = (cv / cw) • w := by
      calc v = cv • π (rncPoint F 5 (tOf w)) := hveq
        _ = (cv / cw) • (cw • π (rncPoint F 5 (tOf w))) := by rw [smul_smul, div_mul_cancel₀ _ hcw]
        _ = (cv / cw) • w := by rw [← hweq]
    have h0' := Fintype.linearIndependent_iff.mp hli (fun z => if z = xv then 1 else -(cv / cw)) (by
      rw [huniv, Finset.sum_pair hxne]
      simp only [ite_true, ite_false, hxne.symm, one_smul, neg_smul]
      change v + -((cv / cw) • w) = 0; rw [← sub_eq_add_neg, sub_eq_zero]; exact hprop) xv
    simp at h0'
  let T_full := insert (some (0 : F)) (S2_good.image tOf)
  have hTfull_card : (Fintype.card F + 5) / 2 ≤ T_full.card := by
    dsimp only [T_full]
    rw [Finset.card_insert_of_notMem h0_not_Tset, Finset.card_image_of_injOn htOf_inj]
    omega
  -- Apply `elim_lifted_rnc4` (`d = 4`)!
  refine elim_lifted_rnc4 hodd hq hHR3 harc2 π Qstar hQstar_not_rnc hker_eq T_full hTfull_card ?_ ?_
  · intro t ht
    rw [Finset.mem_insert] at ht
    rcases ht with rfl | ht
    · refine ⟨(-h.coeff 0)⁻¹, inv_ne_zero (neg_ne_zero.mpr (by rwa [Polynomial.coeff_zero_eq_eval_zero])), ?_⟩
      have hPe : (-h.coeff 0)⁻¹ • π (rncPoint F 5 (some 0)) = ![1, 0, 0, 0] := by
        have hh0' : h.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
        funext i; fin_cases i
        · simp [π, rncPoint]; field_simp [hh0']
        · simp [π, rncPoint]
        · simp [π, rncPoint]
        · simp [π, rncPoint]
      rwa [hPe]
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨cv, hcv, hveq⟩ := hparam_v v hv
      exact ⟨cv, hcv, hveq ▸ (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).2⟩
  · intro t₁ ht₁ t₂ ht₂ a ha hprop
    rw [Finset.mem_insert] at ht₁ ht₂
    -- `π (rncPoint 5 (some 0))` has last 3 coords `0`, whereas for `t ∈ S2_good.image tOf` it has `1, 2` coords not both `0`!
    have hgood_ne : ∀ t ∈ S2_good.image tOf,
        π (rncPoint F 5 t) 1 ≠ 0 ∨ π (rncPoint F 5 t) 2 ≠ 0 := by
      intro t ht
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨cv, hcv, hveq⟩ := hparam_v v hv
      have hv12 : v 1 ≠ 0 ∨ v 2 ≠ 0 := not_and_or.mp (Finset.mem_filter.mp hv).2
      rcases hv12 with hv1 | hv2
      · left; intro h0; apply hv1; have := congrFun hveq 1; simp [h0] at this; exact this
      · right; intro h0; apply hv2; have := congrFun hveq 2; simp [h0] at this; exact this
    have h0_1 : π (rncPoint F 5 (some 0)) 1 = 0 := by simp [π, rncPoint]
    have h0_2 : π (rncPoint F 5 (some 0)) 2 = 0 := by simp [π, rncPoint]
    rcases ht₁ with rfl | ht₁ <;> rcases ht₂ with rfl | ht₂
    · rfl
    · exfalso
      have h1 := congrFun hprop 1; have h2' := congrFun hprop 2
      rw [Pi.smul_apply, smul_eq_mul, h0_1] at h1
      rw [Pi.smul_apply, smul_eq_mul, h0_2] at h2'
      rcases hgood_ne t₂ ht₂ with h | h
      · exact h ((mul_eq_zero.mp h1.symm).resolve_left ha)
      · exact h ((mul_eq_zero.mp h2'.symm).resolve_left ha)
    · exfalso
      have h1 := congrFun hprop 1; have h2' := congrFun hprop 2
      rw [Pi.smul_apply, smul_eq_mul, h0_1, mul_zero] at h1
      rw [Pi.smul_apply, smul_eq_mul, h0_2, mul_zero] at h2'
      rcases hgood_ne t₁ ht₁ with h | h <;> [exact h h1; exact h h2']
    · obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp ht₁
      obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp ht₂
      obtain ⟨c₁, hc₁, hv1eq⟩ := hparam_v v₁ hv₁
      obtain ⟨c₂, hc₂, hv2eq⟩ := hparam_v v₂ hv₂
      -- `v₁ = (c₁ * a / c₂) • v₂` in the arc `S2` → `v₁ = v₂`
      have hv12_eq : v₁ = v₂ := by
        by_contra hne
        have h1S2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hv₁).1).2
        have h2S2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hv₂).1).2
        have hsub : ({v₁, v₂} : Finset (Fin 4 → F)) ⊆ S2 := by
          intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
        have hli := harc2 {v₁, v₂} hsub (by rw [Finset.card_pair hne]; omega)
        let x1 : ({v₁, v₂} : Finset (Fin 4 → F)) := ⟨v₁, by simp⟩
        let x2 : ({v₁, v₂} : Finset (Fin 4 → F)) := ⟨v₂, by simp⟩
        have hxne : x1 ≠ x2 := fun h => hne (congrArg Subtype.val h)
        have huniv : (Finset.univ : Finset ({v₁, v₂} : Finset (Fin 4 → F))) = {x1, x2} := by
          ext ⟨z, hz⟩; simp [x1, x2] at hz ⊢; exact ⟨fun h => h.imp id Eq.symm, fun h => h.imp id Eq.symm⟩
        have hrel : v₁ = (c₁ * a / c₂) • v₂ := by
          rw [hv1eq, hv2eq, hprop, smul_smul, smul_smul]; congr 1; field_simp [hc₂]
        have h0' := Fintype.linearIndependent_iff.mp hli (fun z => if z = x1 then 1 else -(c₁ * a / c₂)) (by
          rw [huniv, Finset.sum_pair hxne]
          simp only [ite_true, ite_false, hxne.symm, one_smul, neg_smul]
          change v₁ + -((c₁ * a / c₂) • v₂) = 0; rw [← sub_eq_add_neg, sub_eq_zero]; exact hrel) x1
        simp at h0'
      rw [hv12_eq]


set_option maxHeartbeats 800000 in
/-- **Case 3 (Irreducible singular pencil cubic):** Impossible for an arc `S ⊂ F⁴` with
`P = ![1, 0, 0, 0] ∈ S`, `(q + 7)/2 ≤ |S|`, `h(S) = 8`, and two quadrics `Q₁, Q₂ ∈ I₂(S)` with
linearly independent `L₁, L₂` whose pencil cubic `F` is nonzero, irreducible over `AlgebraicClosure F`,
and has a singular point over `AlgebraicClosure F`. -/
theorem elim_case3_singular
    (hodd : Odd (Fintype.card F)) (hq : 205 ≤ Fintype.card F) (hHR3 : HypothesisHR3.{u})
    {S : Finset (Fin 4 → F)} (harc : IsArc F S) (hP : (![1, 0, 0, 0] : Fin 4 → F) ∈ S)
    (hS : (Fintype.card F + 7) / 2 ≤ S.card)
    (hrank : Module.finrank F (quadraticEvaluation (fun x : S => x.1)).range = 8)
    (Q₁ Q₂ : Quadric F 4)
    (hQ1 : ∀ v ∈ S, evalQuadric Q₁ v = 0) (hQ2 : ∀ v ∈ S, evalQuadric Q₂ v = 0)
    (hL_li : LinearIndependent F ![quadric4L Q₁, quadric4L Q₂])
    (hF_ne : Cubic3.pencilCubic (quadric4L Q₁) (quadric4L Q₂) (quadric4B Q₁) (quadric4B Q₂) ≠ 0)
    (hF_irr : ∀ (M : Fin 3 → AlgebraicClosure F) (CK : Quadric (AlgebraicClosure F) 3),
      M ≠ 0 → CK ≠ 0 →
      ¬ (∀ u : Fin 3 → AlgebraicClosure F,
        ((Cubic3.pencilCubic (quadric4L Q₁) (quadric4L Q₂) (quadric4B Q₁) (quadric4B Q₂)).map
          (algebraMap F (AlgebraicClosure F))).eval u =
          (∑ i, M i * u i) * evalQuadric CK u))
    (Q₀ : Fin 3 → AlgebraicClosure F)
    (hQ0 : ((Cubic3.pencilCubic (quadric4L Q₁) (quadric4L Q₂) (quadric4B Q₁) (quadric4B Q₂)).map
      (algebraMap F (AlgebraicClosure F))).IsSingularAt Q₀) : False := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hodd
  let K := AlgebraicClosure F
  let f : F →+* K := algebraMap F K
  have h2K : (2 : K) ≠ 0 := fun h0 => h2 (f.injective (by simpa [map_ofNat] using h0))
  -- Step 1: Frobenius descent to a rational singular point `q₀ ∈ F³ \ {0}`
  obtain ⟨q₀, hq0_sing, -, -, -⟩ := Cubic3.frobenius_fixed_point_descent h2 hF_ne hF_irr hQ0
  -- Step 2: Move `q₀` to `![0, 0, 1]` via `T : F³ ≃ₗ F³`
  obtain ⟨T, hT_e2⟩ := exists_linearEquiv_map_e2 hq0_sing.1
  let M4 := liftEquiv3to4 T
  let S1 := S.image M4.symm
  have hP1 : (![1, 0, 0, 0] : Fin 4 → F) ∈ S1 := by
    refine Finset.mem_image.mpr ⟨![1, 0, 0, 0], hP, ?_⟩
    apply M4.injective; rw [M4.apply_symm_apply]
    have h0 : projFromE0 (![1, 0, 0, 0] : Fin 4 → F) = 0 := by funext i; fin_cases i <;> rfl
    funext i; fin_cases i <;> simp [M4, liftEquiv3to4, h0]
  have harc1 : IsArc F S1 := harc.map_linearEquiv M4.symm
  have hS1_card : S1.card = S.card := Finset.card_image_of_injective S M4.symm.injective
  have hrank1 : Module.finrank F (quadraticEvaluation (fun x : S1 => x.1)).range = 8 := by
    rw [quadraticEvaluation_finrank_map_linearEquiv M4.symm]; exact hrank
  let L₁ : Fin 3 → F := fun j => ∑ i, quadric4L Q₁ i * T (Pi.single j 1) i
  let L₂ : Fin 3 → F := fun j => ∑ i, quadric4L Q₂ i * T (Pi.single j 1) i
  let B₁ : Quadric F 3 := pullbackQuadric3 (quadric4B Q₁) T
  let B₂ : Quadric F 3 := pullbackQuadric3 (quadric4B Q₂) T
  have hL1_eval : ∀ u, ∑ j, L₁ j * u j = ∑ i, quadric4L Q₁ i * T u i := fun u => by
    have hu : u = ∑ j : Fin 3, u j • Pi.single j (1 : F) := by funext k; simp [Pi.single_apply]
    conv_rhs => rw [hu, map_sum]
    simp only [L₁, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hL2_eval : ∀ u, ∑ j, L₂ j * u j = ∑ i, quadric4L Q₂ i * T u i := fun u => by
    have hu : u = ∑ j : Fin 3, u j • Pi.single j (1 : F) := by funext k; simp [Pi.single_apply]
    conv_rhs => rw [hu, map_sum]
    simp only [L₂, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hL12_li : LinearIndependent F ![L₁, L₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hrel : c 0 • quadric4L Q₁ + c 1 • quadric4L Q₂ = 0 := by
      funext k
      have hall : ∀ u : Fin 3 → F, c 0 * (∑ j, L₁ j * u j) + c 1 * (∑ j, L₂ j * u j) = 0 := fun u => by
        have : c 0 * (∑ j, L₁ j * u j) + c 1 * (∑ j, L₂ j * u j) =
            ∑ j : Fin 3, (c 0 * L₁ j + c 1 * L₂ j) * u j := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [this]; refine Finset.sum_eq_zero fun j _ => ?_
        have hj := congrFun hc j; simp [Fin.sum_univ_two] at hj; rw [hj, zero_mul]
      have hspec := hall (T.symm (Pi.single k 1))
      rw [hL1_eval, hL2_eval, T.apply_symm_apply] at hspec
      simpa [Pi.single_apply] using hspec
    exact Fintype.linearIndependent_iff.mp hL_li c (by simpa [Fin.sum_univ_two] using hrel) i
  have hS1_Q1 : ∀ v ∈ S1, v 0 * (∑ j, L₁ j * projFromE0 v j) + evalQuadric B₁ (projFromE0 v) = 0 := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have hproj : T (projFromE0 (M4.symm w)) = projFromE0 w := by
      have hmw := M4.apply_symm_apply w
      funext i; fin_cases i
      · exact congrFun hmw 1
      · exact congrFun hmw 2
      · exact congrFun hmw 3
    have hv0 : M4.symm w 0 = w 0 := by
      have := congrFun (M4.apply_symm_apply w) 0; exact this
    rw [hv0, hL1_eval, evalQuadric_pullbackQuadric3 h2, hproj, ← evalQuadric4_of_vanish_e0 Q₁ (hQ1 ![1, 0, 0, 0] hP) w]
    exact hQ1 w hw
  have hS1_Q2 : ∀ v ∈ S1, v 0 * (∑ j, L₂ j * projFromE0 v j) + evalQuadric B₂ (projFromE0 v) = 0 := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have hproj : T (projFromE0 (M4.symm w)) = projFromE0 w := by
      have hmw := M4.apply_symm_apply w
      funext i; fin_cases i
      · exact congrFun hmw 1
      · exact congrFun hmw 2
      · exact congrFun hmw 3
    have hv0 : M4.symm w 0 = w 0 := by
      have := congrFun (M4.apply_symm_apply w) 0; exact this
    rw [hv0, hL2_eval, evalQuadric_pullbackQuadric3 h2, hproj, ← evalQuadric4_of_vanish_e0 Q₂ (hQ2 ![1, 0, 0, 0] hP) w]
    exact hQ2 w hw
  let F1 := Cubic3.pencilCubic L₁ L₂ B₁ B₂
  have hF1_eval : ∀ u, F1.eval u =
      (Cubic3.pencilCubic (quadric4L Q₁) (quadric4L Q₂) (quadric4B Q₁) (quadric4B Q₂)).eval (T u) :=
    pencilCubic_pullback_eval h2 T
  have hF1_eval_K : ∀ u : Fin 3 → K, (F1.map f).eval u =
      ((Cubic3.pencilCubic (quadric4L Q₁) (quadric4L Q₂) (quadric4B Q₁) (quadric4B Q₂)).map f).eval
        (extendEquiv3 T u) :=
    pencilCubic_pullback_eval_alg h2 T
  have hF1_ne : F1 ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := Cubic3.exists_eval_ne_zero h2 hF_ne
    have := hF1_eval (T.symm u); rw [T.apply_symm_apply, h0] at this
    exact hu (by simpa [Cubic3.eval, Cubic3.zero_eq_zero, Cubic3.zero] using this.symm)
  have hF1_irr : ∀ (M : Fin 3 → K) (CK : Quadric K 3), M ≠ 0 → CK ≠ 0 →
      ¬ (∀ u : Fin 3 → K, (F1.map f).eval u = (∑ i, M i * u i) * evalQuadric CK u) := by
    intro M CK hM_ne hCK_ne hfac
    let TK := extendEquiv3 T
    let M' : Fin 3 → K := fun j => ∑ i, M i * TK.symm (Pi.single j 1) i
    let CK' := pullbackQuadric3 CK TK.symm
    have hM'_eval : ∀ u : Fin 3 → K, ∑ j, M' j * u j = ∑ i, M i * TK.symm u i := fun u => by
      have hu : u = ∑ j : Fin 3, u j • Pi.single j (1 : K) := by funext k; simp [Pi.single_apply]
      conv_rhs => rw [hu, map_sum]
      simp only [M', Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hM'_ne : M' ≠ 0 := by
      intro h0; apply hM_ne; funext k
      have hspec := hM'_eval (TK (Pi.single k 1))
      rw [TK.symm_apply_apply] at hspec; simp [h0, Pi.single_apply] at hspec; exact hspec.symm
    have hCK'_ne : CK' ≠ 0 := by
      intro h0
      have hvan : ∀ u : Fin 3 → K, (F1.map f).eval u = 0 := fun u => by
        have h1 := hfac u
        have h2' := evalQuadric_pullbackQuadric3 h2K CK TK.symm (TK u)
        rw [show pullbackQuadric3 CK TK.symm = 0 from h0, TK.symm_apply_apply] at h2'
        simp [evalQuadric] at h2'
        rw [h1, evalQuadric, ← h2', mul_zero]
      obtain ⟨u, hu⟩ := Cubic3.exists_eval_ne_zero h2 hF1_ne
      have := hvan (fun i => f (u i))
      have hfu : (F1.map f).eval (fun i => f (u i)) = f (F1.eval u) := by
        simp only [Cubic3.eval, Cubic3.map, map_add, map_mul, map_pow]
      rw [hfu] at this; exact hu (f.injective (by simpa using this))
    refine hF_irr M' CK' hM'_ne hCK'_ne fun u => ?_
    have h1 := hF1_eval_K (TK.symm u)
    rw [TK.apply_symm_apply] at h1
    rw [← h1, hfac (TK.symm u), hM'_eval u, evalQuadric_pullbackQuadric3 h2K]
  -- `F1` is singular at `![0, 0, 1]`, so `F1.c003 = F1.c102 = F1.c012 = 0`
  have hF1_e2_sing : F1.IsSingularAt ![0, 0, 1] := by
    have hval : ∀ s t : F, ∀ v : Fin 3 → F, F1.eval (s • ![0, 0, 1] + t • v) =
        (Cubic3.pencilCubic (quadric4L Q₁) (quadric4L Q₂) (quadric4B Q₁) (quadric4B Q₂)).eval
          (s • q₀ + t • T v) := fun s t v => by
      rw [hF1_eval, map_add, map_smul, map_smul, hT_e2]
    have h00 : F1.eval ![0, 0, 1] = 0 := by rw [hF1_eval, hT_e2]; exact hq0_sing.2.1
    have hlin : ∀ v : Fin 3 → F, v 0 * F1.d0 ![0, 0, 1] + v 1 * F1.d1 ![0, 0, 1] + v 2 * F1.d2 ![0, 0, 1] = 0 := by
      intro v
      have hA := hval 1 1 v; have hB := hval 1 (-1) v
      rw [Cubic3.eval_linear_comb, Cubic3.eval_linear_comb] at hA hB
      rw [h00, hq0_sing.2.1, hq0_sing.2.2.1, hq0_sing.2.2.2.1, hq0_sing.2.2.2.2] at hA hB
      have hTv : F1.eval v = (Cubic3.pencilCubic (quadric4L Q₁) (quadric4L Q₂) (quadric4B Q₁) (quadric4B Q₂)).eval (T v) :=
        hF1_eval v
      -- Also `hval 2 1` vs `hval 1 1` isn't needed: use `hA + hB` vs `hA - hB`? Wait: `s^2 t` is odd in `t`, `t^3` is odd in `t`!
      -- Use `hval 1 2` and `hval 1 1` and `hval 1 (-1)`:
      have hC := hval 2 1 v; have hD := hval 2 (-1) v
      rw [Cubic3.eval_linear_comb, Cubic3.eval_linear_comb] at hC hD
      rw [h00, hq0_sing.2.1, hq0_sing.2.2.1, hq0_sing.2.2.2.1, hq0_sing.2.2.2.2] at hC hD
      have h1 : 2 * (v 0 * F1.d0 ![0, 0, 1] + v 1 * F1.d1 ![0, 0, 1] + v 2 * F1.d2 ![0, 0, 1]) +
          2 * F1.eval v = 2 * (Cubic3.pencilCubic (quadric4L Q₁) (quadric4L Q₂) (quadric4B Q₁) (quadric4B Q₂)).eval (T v) := by
        linear_combination hA - hB
      have h2' : 2 * (v 0 * F1.d0 ![0, 0, 1] + v 1 * F1.d1 ![0, 0, 1] + v 2 * F1.d2 ![0, 0, 1]) = 0 := by
        linear_combination h1 - 2 * hTv
      exact (mul_eq_zero.mp h2').resolve_left h2
    refine ⟨by intro h; have := congrFun h 2; simp at this, h00, ?_, ?_, ?_⟩
    · simpa using hlin ![1, 0, 0]
    · simpa using hlin ![0, 1, 0]
    · simpa using hlin ![0, 0, 1]
  -- Extract `c003 = c102 = c012 = 0` from `hF1_e2_sing`
  have hc003 : F1.c003 = 0 := by simpa [Cubic3.eval] using hF1_e2_sing.2.1
  have hc102 : F1.c102 = 0 := by simpa [Cubic3.d0] using hF1_e2_sing.2.2.1
  have hc012 : F1.c012 = 0 := by simpa [Cubic3.d1] using hF1_e2_sing.2.2.2.1
  -- Find `R₀ = L₁ × L₂ ≠ 0` in `ker L₁ ∩ ker L₂`
  let R₀ : Fin 3 → F := ![L₁ 1 * L₂ 2 - L₁ 2 * L₂ 1, L₁ 2 * L₂ 0 - L₁ 0 * L₂ 2, L₁ 0 * L₂ 1 - L₁ 1 * L₂ 0]
  have hR0_L1 : ∑ j : Fin 3, L₁ j * R₀ j = 0 := by simp [R₀, Fin.sum_univ_three]; ring
  have hR0_L2 : ∑ j : Fin 3, L₂ j * R₀ j = 0 := by simp [R₀, Fin.sum_univ_three]; ring
  have hR0_ne : R₀ ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0; have h01 := congrFun h0 1; have h02 := congrFun h0 2
    simp [R₀] at h00 h01 h02
    have hL1_ne : L₁ ≠ 0 := by
      intro hz; have := Fintype.linearIndependent_iff.mp hL12_li ![1, 0] (by simp [Fin.sum_univ_two, hz]) 0
      simp at this
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hL1_ne
    have hdep : L₂ = (L₂ j / L₁ j) • L₁ := by
      funext i; fin_cases j <;> fin_cases i <;> simp at hj ⊢ <;> field_simp [hj]
      all_goals first | linear_combination h00 | linear_combination -h00 |
        linear_combination h01 | linear_combination -h01 |
        linear_combination h02 | linear_combination -h02 | ring
    have hsum_dep : ∑ k : Fin 2, (![L₂ j / L₁ j, (-1 : F)] k) • ![L₁, L₂] k = 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        neg_smul, one_smul]
      rw [← hdep, add_neg_cancel]
    have := Fintype.linearIndependent_iff.mp hL12_li ![L₂ j / L₁ j, -1] hsum_dep 1
    simp at this
  -- Split into Subcase 3b (`R₀ 0 = 0 ∧ R₀ 1 = 0`, i.e., `R₀ ∝ Q₀`) and Subcase 3a (`R₀ ≠ Q₀`)
  by_cases hR0_eq_Q0 : R₀ 0 = 0 ∧ R₀ 1 = 0
  · exact elim_case3b_R0_eq_Q0 hodd hq hHR3 h2 harc1 hP1 (hS1_card ▸ hS) hrank1 L₁ L₂ B₁ B₂
      hS1_Q1 hS1_Q2 hF1_ne hF1_irr hc003 hc102 hc012 R₀ rfl hR0_L1 hR0_L2 hR0_ne hR0_eq_Q0
  · exact elim_case3a_R0_ne_Q0 hodd hq hHR3 h2 harc1 hP1 (hS1_card ▸ hS) L₁ L₂ B₁ B₂
      hL12_li hS1_Q1 hS1_Q2 hF1_ne hF1_irr hF1_e2_sing R₀ hR0_L1 hR0_L2 hR0_eq_Q0

/-! ### Section 3: Combining Cases 0–3 — The Pencil Cubic Must Be Smooth -/

/-- **Combined Cases 0–3:** For any arc `S ⊂ F⁴` with `P = ![1, 0, 0, 0] ∈ S`, `(q + 7)/2 ≤ |S|`,
`h(S) = 8`, and two linearly independent quadrics `Q₁, Q₂ ∈ I₂(S)`, their linear parts `L₁, L₂`
are linearly independent and their pencil cubic `F = L₁ B₂ - L₂ B₁` is smooth over
`AlgebraicClosure F` (and nonzero and irreducible). -/
theorem pencil_cubic_smooth
    (hodd : Odd (Fintype.card F)) (hq : 205 ≤ Fintype.card F) (hHR3 : HypothesisHR3.{u})
    {S : Finset (Fin 4 → F)} (harc : IsArc F S) (hP : (![1, 0, 0, 0] : Fin 4 → F) ∈ S)
    (hS : (Fintype.card F + 7) / 2 ≤ S.card)
    (hrank : Module.finrank F (quadraticEvaluation (fun x : S => x.1)).range = 8)
    (Q₁ Q₂ : Quadric F 4) (hQ_li : LinearIndependent F ![Q₁, Q₂])
    (hQ1 : ∀ v ∈ S, evalQuadric Q₁ v = 0) (hQ2 : ∀ v ∈ S, evalQuadric Q₂ v = 0) :
    LinearIndependent F ![quadric4L Q₁, quadric4L Q₂] ∧
      Cubic3.pencilCubic (quadric4L Q₁) (quadric4L Q₂) (quadric4B Q₁) (quadric4B Q₂) ≠ 0 ∧
      (∀ (M : Fin 3 → AlgebraicClosure F) (CK : Quadric (AlgebraicClosure F) 3),
        M ≠ 0 → CK ≠ 0 →
        ¬ (∀ u : Fin 3 → AlgebraicClosure F,
          ((Cubic3.pencilCubic (quadric4L Q₁) (quadric4L Q₂) (quadric4B Q₁) (quadric4B Q₂)).map
            (algebraMap F (AlgebraicClosure F))).eval u =
            (∑ i, M i * u i) * evalQuadric CK u)) ∧
      (∀ u : Fin 3 → AlgebraicClosure F,
        ¬ ((Cubic3.pencilCubic (quadric4L Q₁) (quadric4L Q₂) (quadric4B Q₁) (quadric4B Q₂)).map
            (algebraMap F (AlgebraicClosure F))).IsSingularAt u) := by
  have hL_li : LinearIndependent F ![quadric4L Q₁, quadric4L Q₂] := by
    by_contra hdep
    exact elim_case0_L_dep hodd hq hHR3 harc hP hS hrank Q₁ Q₂ hQ_li hQ1 hQ2 hdep
  have hF_ne : Cubic3.pencilCubic (quadric4L Q₁) (quadric4L Q₂) (quadric4B Q₁) (quadric4B Q₂) ≠ 0 := by
    intro h0
    rw [Cubic3.zero_eq_zero] at h0
    exact elim_case1_cubic_zero hodd harc hP (by omega) Q₁ Q₂ hQ1 hQ2 hL_li h0
  have hF_irr : ∀ (M : Fin 3 → AlgebraicClosure F) (CK : Quadric (AlgebraicClosure F) 3),
      M ≠ 0 → CK ≠ 0 →
      ¬ (∀ u : Fin 3 → AlgebraicClosure F,
        ((Cubic3.pencilCubic (quadric4L Q₁) (quadric4L Q₂) (quadric4B Q₁) (quadric4B Q₂)).map
          (algebraMap F (AlgebraicClosure F))).eval u =
          (∑ i, M i * u i) * evalQuadric CK u) := by
    intro M CK hM_ne hCK_ne hfac
    exact elim_case2_cubic_reducible hodd hq hHR3 harc hP hS hrank Q₁ Q₂ hQ1 hQ2 hL_li
      ⟨M, CK, hM_ne, hCK_ne, hfac⟩
  have hF_smooth : ∀ u : Fin 3 → AlgebraicClosure F,
      ¬ ((Cubic3.pencilCubic (quadric4L Q₁) (quadric4L Q₂) (quadric4B Q₁) (quadric4B Q₂)).map
          (algebraMap F (AlgebraicClosure F))).IsSingularAt u := by
    intro u hu
    exact elim_case3_singular hodd hq hHR3 harc hP hS hrank Q₁ Q₂ hQ1 hQ2 hL_li hF_ne hF_irr u hu
  exact ⟨hL_li, hF_ne, hF_irr, hF_smooth⟩

end Case3

end InfoTheory.PaperProofs.NonGrsMdsSchurClassification
