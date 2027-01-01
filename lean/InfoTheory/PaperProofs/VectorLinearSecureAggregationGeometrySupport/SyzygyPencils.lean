import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.Basic
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryMSZPoly

/-!
# Determinantal Multiplicity and Closed-Form Conic / Cubic Pencils (Theorem 4(a), 4(c))

Formalizes:
- Projective linear pencils `linearPencil A` and **Theorem 4(a)** (`thm_syzygy_a`):
  `P = det(x_0 I_L + ∑_j x_j A_j)` is homogeneous of degree `L`, satisfies `P(p_0) = 1`,
  and satisfies `L - rank(M(p)) ≤ mult_p(P)` at every point `p`.
- Linear-change-of-coordinates invariance of `mvPolyMult`.
- **Theorem 4(c)(i)** (`thm_syzygy_c_conic_odd`, `thm_syzygy_c_conic_split`):
  Closed-form `L = 2` conic matrix pencils over every finite field of odd order (and
  `Q = x^2 - yz` over every finite field).
- **Theorem 4(c)(ii)** (`thm_syzygy_c_cubic`):
  Closed-form `L = 3` double-point cubic matrix pencils over every finite field (arbitrary
  characteristic, including characteristic `2`).
-/

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry

open scoped BigOperators
open MvPolynomial Matrix

section LinearPencil

variable {Fq : Type*} [Field Fq]

/-- The distinguished base point `p_0 = (1, 0, ..., 0) ∈ Fq^{d+1}`. -/
def basePoint (d : ℕ) : Fin (d + 1) → Fq :=
  fun i => if i = 0 then 1 else 0

/-- The linear matrix pencil `M(x_0, ..., x_d) = x_0 I_L + ∑_{j=1}^d x_j A_j`. -/
noncomputable def linearPencil {d L : ℕ} (A : Fin d → Matrix (Fin L) (Fin L) Fq) :
    Matrix (Fin L) (Fin L) (MvPolynomial (Fin (d + 1)) Fq) :=
  (MvPolynomial.X 0 : MvPolynomial (Fin (d + 1)) Fq) •
      (1 : Matrix (Fin L) (Fin L) (MvPolynomial (Fin (d + 1)) Fq)) +
    ∑ j : Fin d, (MvPolynomial.X j.succ : MvPolynomial (Fin (d + 1)) Fq) • (A j).map MvPolynomial.C

lemma linearPencil_entry {d L : ℕ} (A : Fin d → Matrix (Fin L) (Fin L) Fq) (r c : Fin L) :
    linearPencil A r c =
      (if r = c then MvPolynomial.X 0 else 0) +
        ∑ j : Fin d, MvPolynomial.X j.succ * MvPolynomial.C (A j r c) := by
  simp only [linearPencil, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.sum_apply, Matrix.map_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

lemma linearPencil_entry_isHomogeneous {d L : ℕ} (A : Fin d → Matrix (Fin L) (Fin L) Fq)
    (r c : Fin L) : (linearPencil A r c).IsHomogeneous 1 := by
  rw [linearPencil_entry]
  refine MvPolynomial.IsHomogeneous.add ?_ ?_
  · split_ifs
    · exact MvPolynomial.isHomogeneous_X Fq (0 : Fin (d + 1))
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
    simpa only [add_zero] using
      (MvPolynomial.isHomogeneous_X Fq j.succ).mul (MvPolynomial.isHomogeneous_C _ (A j r c))

lemma linearPencil_eval {d L : ℕ} (A : Fin d → Matrix (Fin L) (Fin L) Fq)
    (p : Fin (d + 1) → Fq) :
    (linearPencil A).map (MvPolynomial.eval p) =
      p 0 • (1 : Matrix (Fin L) (Fin L) Fq) + ∑ j : Fin d, p j.succ • A j := by
  ext r c
  simp only [Matrix.map_apply, linearPencil_entry, map_add, map_sum, map_mul,
    MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  split_ifs <;> simp

lemma linearPencil_eval_basePoint {d L : ℕ} (A : Fin d → Matrix (Fin L) (Fin L) Fq) :
    (linearPencil A).map (MvPolynomial.eval (basePoint d)) = 1 := by
  rw [linearPencil_eval]
  have h0 : basePoint (Fq := Fq) d 0 = 1 := by simp [basePoint]
  have hs : ∀ j : Fin d, basePoint (Fq := Fq) d j.succ = 0 := fun j => by
    simp [basePoint, Fin.succ_ne_zero]
  simp [h0, hs]

/-- **Theorem 4(a) (Determinantal multiplicity):**
For any `A_1, ..., A_d ∈ Fq^{L × L}`, `P(x_0, ..., x_d) = det(x_0 I_L + ∑_j x_j A_j)` is
homogeneous of degree `L`, satisfies `P(p_0) = 1`, and at every point `p ∈ Fq^{d+1}` obeys
`L - rank(M(p)) ≤ mult_p(P)`. -/
theorem thm_syzygy_a {d L : ℕ} (A : Fin d → Matrix (Fin L) (Fin L) Fq) :
    let P := (linearPencil A).det
    P.IsHomogeneous L ∧
    MvPolynomial.eval (basePoint d) P = 1 ∧
    ∀ p : Fin (d + 1) → Fq,
      L - ((linearPencil A).map (MvPolynomial.eval p)).rank ≤ mvPolyMult P p := by
  intro P
  have hhom : P.IsHomogeneous L := by
    dsimp only [P]
    rw [Matrix.det_apply]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
    have hprod : (∏ i : Fin L, linearPencil A (σ i) i).IsHomogeneous (∑ _i : Fin L, 1) :=
      MvPolynomial.IsHomogeneous.prod Finset.univ (fun i => linearPencil A (σ i) i)
        (fun _ => 1) (fun i _ => linearPencil_entry_isHomogeneous A (σ i) i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hprod
    have hsign : (Equiv.Perm.sign σ) • (∏ i : Fin L, linearPencil A (σ i) i) =
        MvPolynomial.C (((Equiv.Perm.sign σ : ℤ) : Fq)) * (∏ i : Fin L, linearPencil A (σ i) i) := by
      rw [Units.smul_def, zsmul_eq_mul, MvPolynomial.C_eq_algebraMap, map_intCast]
    rw [hsign]
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin (d + 1)) _).mul hprod
  have heval : MvPolynomial.eval (basePoint d) P = 1 := by
    dsimp only [P]
    have hmap : MvPolynomial.eval (basePoint d) (linearPencil A).det =
        ((linearPencil A).map (MvPolynomial.eval (basePoint d))).det := by
      simpa using (RingHom.map_det (MvPolynomial.eval (basePoint d)) (linearPencil A))
    rw [hmap, linearPencil_eval_basePoint, Matrix.det_one]
  have hP_ne0 : P ≠ 0 := by
    intro h0; rw [h0, map_zero] at heval; exact zero_ne_one heval
  exact ⟨hhom, heval, fun p => det_matrix_mult_ge_nullity (linearPencil A) p hP_ne0⟩

end LinearPencil

/-! ### Linear Change-of-Coordinates Invariance of `mvPolyMult` -/

section MultInvariance

variable {K : Type*} [Field K]

/-- Linear substitution of a multivariate polynomial by a matrix `T : Matrix (Fin n) (Fin n) K`:
`(linSubst T g)(x) = g(T *ᵥ x)`. -/
noncomputable def linSubst {n : ℕ} (T : Matrix (Fin n) (Fin n) K)
    (g : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  MvPolynomial.aeval (fun i => ∑ j : Fin n, MvPolynomial.C (T i j) * MvPolynomial.X j) g

lemma eval_linSubst {n : ℕ} (T : Matrix (Fin n) (Fin n) K)
    (g : MvPolynomial (Fin n) K) (p : Fin n → K) :
    MvPolynomial.eval p (linSubst T g) = MvPolynomial.eval (T.mulVec p) g := by
  unfold linSubst
  rw [eval_comp_aeval]
  refine congrArg (fun h => MvPolynomial.eval h g) (funext fun i => ?_)
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

lemma linSubst_mul {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) K)
    (g : MvPolynomial (Fin n) K) :
    linSubst T₂ (linSubst T₁ g) = linSubst (T₁ * T₂) g := by
  unfold linSubst
  rw [aeval_comp_aeval]
  refine congrArg (fun h => MvPolynomial.aeval h g) (funext fun i => ?_)
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    MvPolynomial.algebraMap_eq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
    rw [← mul_assoc, ← MvPolynomial.C_mul]

lemma linSubst_one {n : ℕ} (g : MvPolynomial (Fin n) K) :
    linSubst (1 : Matrix (Fin n) (Fin n) K) g = g := by
  unfold linSubst
  have h : (fun i : Fin n => ∑ j : Fin n, MvPolynomial.C ((1 : Matrix (Fin n) (Fin n) K) i j) * MvPolynomial.X j) =
      fun i => MvPolynomial.X i := by
    funext i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Matrix.one_apply, Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [h]; exact MvPolynomial.aeval_X_left_apply g

lemma shiftPoly_linSubst {n : ℕ} (T : Matrix (Fin n) (Fin n) K)
    (g : MvPolynomial (Fin n) K) (p : Fin n → K) :
    shiftPoly (linSubst T g) p = linSubst T (shiftPoly g (T.mulVec p)) := by
  unfold shiftPoly linSubst
  rw [aeval_comp_aeval, aeval_comp_aeval]
  refine congrArg (fun h => MvPolynomial.aeval h g) (funext fun i => ?_)
  simp only [map_sum, map_mul, map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    MvPolynomial.algebraMap_eq, mul_add, Finset.sum_add_distrib, Matrix.mulVec, dotProduct]

lemma mvPolyMult_le_linSubst {n : ℕ} (T : Matrix (Fin n) (Fin n) K)
    (g : MvPolynomial (Fin n) K) (p : Fin n → K) (hlin : linSubst T g ≠ 0) :
    mvPolyMult g (T.mulVec p) ≤ mvPolyMult (linSubst T g) p := by
  classical
  have hg : g ≠ 0 := fun h0 => hlin (by rw [h0]; exact map_zero _)
  rw [le_mvPolyMult_iff hlin, shiftPoly_linSubst]
  set f := shiftPoly g (T.mulVec p)
  set d := mvPolyMult g (T.mulVec p)
  intro m hm
  have hf_sum : linSubst T f = ∑ s ∈ f.support, linSubst T (MvPolynomial.monomial s (f.coeff s)) := by
    conv_lhs => rw [f.as_sum]
    exact map_sum _ _ _
  rw [hf_sum, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
  obtain ⟨s, hs, hcoeff⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hsd : d ≤ monomDeg s := mvPolyMult_le_of_mem_support hs
  -- `linSubst T (monomial s c)` is homogeneous of degree `monomDeg s`!
  have hhom : (linSubst T (MvPolynomial.monomial s (f.coeff s))).IsHomogeneous (monomDeg s) := by
    rw [MvPolynomial.monomial_eq]
    unfold linSubst
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    have hprod : (MvPolynomial.aeval (fun i => ∑ j : Fin n, MvPolynomial.C (T i j) * (MvPolynomial.X j : MvPolynomial (Fin n) K))
        (s.prod fun i e => (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ e)).IsHomogeneous (monomDeg s) := by
      have h1 : (s.prod fun i e => (∑ j : Fin n, MvPolynomial.C (T i j) * (MvPolynomial.X j : MvPolynomial (Fin n) K)) ^ e).IsHomogeneous
          (∑ i ∈ s.support, s i) := by
        refine MvPolynomial.IsHomogeneous.prod s.support _ _ fun i _ => ?_
        have hlin1 : (∑ j : Fin n, MvPolynomial.C (T i j) * (MvPolynomial.X j : MvPolynomial (Fin n) K)).IsHomogeneous 1 :=
          MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
            simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin n) (T i j)).mul
              (MvPolynomial.isHomogeneous_X K j)
        simpa only [one_mul] using hlin1.pow (s i)
      have hprod_eq : MvPolynomial.aeval (fun i => ∑ j : Fin n, MvPolynomial.C (T i j) * (MvPolynomial.X j : MvPolynomial (Fin n) K))
          (s.prod fun i e => (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ e) =
          s.prod fun i e => (∑ j : Fin n, MvPolynomial.C (T i j) * (MvPolynomial.X j : MvPolynomial (Fin n) K)) ^ e := by
        rw [map_finsuppProd]; exact Finset.prod_congr rfl fun i _ => by simp
      rw [hprod_eq]; exact h1
    have hC0 : (MvPolynomial.C (f.coeff s) : MvPolynomial (Fin n) K).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C (Fin n) (f.coeff s)
    simpa only [zero_add] using hC0.mul hprod
  have hdeg_eq : monomDeg m = monomDeg s := by
    rw [monomDeg, Finsupp.degree_eq_weight_one]
    exact hhom hcoeff
  omega

lemma mvPolyMult_linSubst_eq {n : ℕ} {T Tinv : Matrix (Fin n) (Fin n) K}
    (hTT : T * Tinv = 1) (hTT' : Tinv * T = 1)
    (g : MvPolynomial (Fin n) K) (p : Fin n → K) (hg : g ≠ 0) :
    mvPolyMult (linSubst T g) p = mvPolyMult g (T.mulVec p) := by
  have hlin_ne : linSubst T g ≠ 0 := by
    intro h0
    have := congrArg (linSubst Tinv) h0
    rw [linSubst_mul, hTT, linSubst_one] at this
    have h0' : linSubst Tinv (0 : MvPolynomial (Fin n) K) = 0 := map_zero _
    rw [h0'] at this
    exact hg this
  have hle1 := mvPolyMult_le_linSubst T g p hlin_ne
  have hle2 := mvPolyMult_le_linSubst Tinv (linSubst T g) (T.mulVec p) (by
    rw [linSubst_mul, hTT, linSubst_one]; exact hg)
  rw [linSubst_mul, hTT, linSubst_one, Matrix.mulVec_mulVec, hTT', Matrix.one_mulVec] at hle2
  omega

end MultInvariance

/-! ### Theorem 4(c)(i): Closed-Form `L = 2` Conic Pencils -/

section ConicPencil

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]

/-- **Theorem 4(c)(i) (Split conic `x^2 - yz`, arbitrary characteristic):**
Over ANY finite field `Fq`, `A_1 = E_{01}` and `A_2 = E_{10}` give
`det(x I_2 + y A_1 + z A_2) = x^2 - yz`, with `rank(M(p)) = 1` at every nonzero `p` on the conic. -/
theorem thm_syzygy_c_conic_split :
    let Q : MvPolynomial (Fin 3) Fq :=
      MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 * MvPolynomial.X 2
    ∃ A : Fin 2 → Matrix (Fin 2) (Fin 2) Fq,
      (linearPencil A).det = Q ∧
      ∀ p : Fin 3 → Fq, p ≠ 0 → MvPolynomial.eval p Q = 0 →
        ((linearPencil A).map (MvPolynomial.eval p)).rank = 1 := by
  intro Q
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) Fq :=
    ![!![0, 1; 0, 0], !![0, 0; 1, 0]]
  have hdet : (linearPencil A).det = Q := by
    rw [Matrix.det_fin_two]
    simp only [linearPencil_entry, Fin.sum_univ_two, Fin.succ_zero_eq_one,
      show (1 : Fin 2).succ = (2 : Fin 3) from rfl,
      A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      map_zero, map_one, mul_zero, mul_one, add_zero, zero_add, Q]
    ring
  refine ⟨A, hdet, fun p hp hQp => ?_⟩
  set Mp := (linearPencil A).map (MvPolynomial.eval p)
  have hMp_det : Mp.det = 0 := by
    have h1 : Mp.det = MvPolynomial.eval p (linearPencil A).det := by
      simpa [Mp] using (RingHom.map_det (MvPolynomial.eval p) (linearPencil A)).symm
    rw [h1, hdet, hQp]
  have hrk_le : Mp.rank ≤ 1 := by
    by_contra hgt
    have hle2 : Mp.rank ≤ 2 := by
      simpa [Matrix.rank] using Submodule.finrank_le (LinearMap.range Mp.mulVecLin)
    have hrk2 : Mp.rank = 2 := by omega
    have hsurj : LinearMap.range Mp.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank] using hrk2)
    have hker0 : LinearMap.ker Mp.mulVecLin = ⊥ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Mp.mulVecLin
      rw [hsurj, finrank_top, Module.finrank_fin_fun] at hrn
      exact Submodule.finrank_eq_zero.mp (by omega)
    obtain ⟨v, hv_ne, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMp_det
    have : v ∈ LinearMap.ker Mp.mulVecLin := LinearMap.mem_ker.mpr hmv
    rw [hker0, Submodule.mem_bot] at this
    exact hv_ne this
  have hrk_ne0 : Mp.rank ≠ 0 := by
    intro h0
    have hMp0 : Mp = 0 := by
      have hbot : LinearMap.range Mp.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
      ext i j
      have hmem : Mp.mulVec (Pi.single j 1) ∈ LinearMap.range Mp.mulVecLin := ⟨Pi.single j 1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have := congrFun hmem i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    have hMp_entries : Mp = !![p 0, p 1; p 2, p 0] := by
      ext i j
      simp only [Mp, linearPencil_eval, Fin.sum_univ_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        A, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp
    rw [hMp_entries] at hMp0
    apply hp; ext i; fin_cases i
    · simpa using congrFun (congrFun hMp0 0) 0
    · simpa using congrFun (congrFun hMp0 0) 1
    · simpa using congrFun (congrFun hMp0 1) 0
  omega

/-- Smoothness of a polynomial `Q` at every nonzero `Fq`-point: `mvPolyMult Q p ≤ 1` whenever
`p ≠ 0` and `Q(p) = 0`. -/
def IsSmoothAtFqPoints (Q : MvPolynomial (Fin 3) Fq) : Prop :=
  ∀ p : Fin 3 → Fq, p ≠ 0 → MvPolynomial.eval p Q = 0 → mvPolyMult Q p ≤ 1

/-- Coordinate expansion of a plane quadratic in every characteristic. -/
lemma plane_quadratic_expansion
    (Q : MvPolynomial (Fin 3) Fq) (hQ_hom : Q.IsHomogeneous 2) :
    ∃ c200 c110 c101 c020 c011 c002 : Fq, Q =
      MvPolynomial.C c200 * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C c110 * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C c101 * MvPolynomial.X 0 * MvPolynomial.X 2 +
      MvPolynomial.C c020 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C c011 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.C c002 * MvPolynomial.X 2 ^ 2 := by
  classical
  -- Extract the 6 coefficients of a homogeneous degree-2 polynomial in 3 variables!
  let m200 : Fin 3 →₀ ℕ := Finsupp.single 0 2
  let m110 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let m101 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  let m020 : Fin 3 →₀ ℕ := Finsupp.single 1 2
  let m011 : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1
  let m002 : Fin 3 →₀ ℕ := Finsupp.single 2 2
  let c200 := Q.coeff m200
  let c110 := Q.coeff m110
  let c101 := Q.coeff m101
  let c020 := Q.coeff m020
  let c011 := Q.coeff m011
  let c002 := Q.coeff m002
  have hQ_expand : Q =
      MvPolynomial.C c200 * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C c110 * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C c101 * MvPolynomial.X 0 * MvPolynomial.X 2 +
      MvPolynomial.C c020 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C c011 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.C c002 * MvPolynomial.X 2 ^ 2 := by
    let S6 : Finset (Fin 3 →₀ ℕ) := {m200, m110, m101, m020, m011, m002}
    have hsub : Q.support ⊆ S6 := by
      intro m hm
      have hdeg : m 0 + m 1 + m 2 = 2 := by
        have hw := hQ_hom (MvPolynomial.mem_support_iff.mp hm)
        rw [show (1 : Fin 3 → ℕ) = fun _ => 1 from rfl, ← Finsupp.degree_eq_weight_one] at hw
        have hsum : m.degree = ∑ i : Fin 3, m i := by
          change m.sum (fun _ e => e) = ∑ i : Fin 3, m i
          exact Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)
        rw [Fin.sum_univ_three] at hsum; omega
      have hm0 : m 0 ≤ 2 := by omega
      have hm1 : m 1 ≤ 2 := by omega
      have hm2 : m 2 ≤ 2 := by omega
      simp only [S6, Finset.mem_insert, Finset.mem_singleton]
      interval_cases h0 : m 0 <;> interval_cases h1 : m 1 <;> interval_cases h2 : m 2
      all_goals (try omega)
      · right; right; right; right; right; ext i; fin_cases i <;> simp [m002, h0, h1, h2]
      · right; right; right; right; left; ext i; fin_cases i <;> simp [m011, h0, h1, h2]
      · right; right; right; left; ext i; fin_cases i <;> simp [m020, h0, h1, h2]
      · right; right; left; ext i; fin_cases i <;> simp [m101, h0, h1, h2]
      · right; left; ext i; fin_cases i <;> simp [m110, h0, h1, h2]
      · left; ext i; fin_cases i <;> simp [m200, h0, h1, h2]
    have hQsum : Q = ∑ m ∈ S6, MvPolynomial.monomial m (Q.coeff m) := by
      conv_lhs => rw [Q.as_sum]
      exact Finset.sum_subset hsub fun m _ hm => by
        rw [MvPolynomial.mem_support_iff, not_not] at hm; simp [hm]
    rw [hQsum]
    have hne : m200 ≠ m110 ∧ m200 ≠ m101 ∧ m200 ≠ m020 ∧ m200 ≠ m011 ∧ m200 ≠ m002 ∧
        m110 ≠ m101 ∧ m110 ≠ m020 ∧ m110 ≠ m011 ∧ m110 ≠ m002 ∧
        m101 ≠ m020 ∧ m101 ≠ m011 ∧ m101 ≠ m002 ∧
        m020 ≠ m011 ∧ m020 ≠ m002 ∧ m011 ≠ m002 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals intro h; have := congrArg (fun f : Fin 3 →₀ ℕ => (f 0, f 1, f 2)) h; simp [m200, m110, m101, m020, m011, m002] at this
    simp only [S6, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1,
      hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.1,
      hne.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      or_self, not_false_eq_true]
    have hm1 : MvPolynomial.monomial m200 c200 = MvPolynomial.C c200 * MvPolynomial.X 0 ^ 2 := by
      rw [MvPolynomial.C_mul_X_pow_eq_monomial]
    have hm2 : MvPolynomial.monomial m110 c110 = MvPolynomial.C c110 * MvPolynomial.X 0 * MvPolynomial.X 1 := by
      dsimp only [m110]; rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
    have hm3 : MvPolynomial.monomial m101 c101 = MvPolynomial.C c101 * MvPolynomial.X 0 * MvPolynomial.X 2 := by
      dsimp only [m101]; rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
    have hm4 : MvPolynomial.monomial m020 c020 = MvPolynomial.C c020 * MvPolynomial.X 1 ^ 2 := by
      rw [MvPolynomial.C_mul_X_pow_eq_monomial]
    have hm5 : MvPolynomial.monomial m011 c011 = MvPolynomial.C c011 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
      dsimp only [m011]; rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
    have hm6 : MvPolynomial.monomial m002 c002 = MvPolynomial.C c002 * MvPolynomial.X 2 ^ 2 := by
      rw [MvPolynomial.C_mul_X_pow_eq_monomial]
    change MvPolynomial.monomial m200 c200 + (MvPolynomial.monomial m110 c110 +
      (MvPolynomial.monomial m101 c101 + (MvPolynomial.monomial m020 c020 +
      (MvPolynomial.monomial m011 c011 + MvPolynomial.monomial m002 c002)))) = _
    rw [hm1, hm2, hm3, hm4, hm5, hm6]; ring
  exact ⟨c200,c110,c101,c020,c011,c002,hQ_expand⟩

/-- **Theorem 4(c)(i) (General smooth conic over odd `Fq`):**
If `|Fq|` is odd and `Q ∈ Fq[x,y,z]` is a homogeneous degree-`2` conic with `Q(1,0,0) = 1`
that is smooth at all nonzero `Fq`-points and not a degenerate square `(x + s_1 y + s_2 z)^2 - γ z^2`,
there exist `A_1, A_2 ∈ Fq^{2×2}` with `det(x I_2 + y A_1 + z A_2) = Q` and `rank(M(p)) = 1`
for all nonzero `p` with `Q(p) = 0`. -/
theorem thm_syzygy_c_conic_odd (hodd : Odd (Fintype.card Fq))
    (Q : MvPolynomial (Fin 3) Fq) (hQ_hom : Q.IsHomogeneous 2)
    (hQ_p0 : MvPolynomial.eval (basePoint 2) Q = 1)
    (hQ_smooth : IsSmoothAtFqPoints Q) :
    ∃ A : Fin 2 → Matrix (Fin 2) (Fin 2) Fq,
      (linearPencil A).det = Q ∧
      ∀ p : Fin 3 → Fq, p ≠ 0 → MvPolynomial.eval p Q = 0 →
        ((linearPencil A).map (MvPolynomial.eval p)).rank = 1 := by
  have h2ne : (2 : Fq) ≠ 0 := by
    intro h20
    -- If `2 = 0` in `Fq`, then `x ↦ x + 1` is a fixed-point-free involution, so `|Fq|` is even!
    have hinv : ∀ x : Fq, (x + 1) + 1 = x := fun x => by
      have : (1 : Fq) + 1 = 0 := by rw [one_add_one_eq_two]; exact h20
      rw [add_assoc, this, add_zero]
    have hne : ∀ x : Fq, x + 1 ≠ x := fun x h => one_ne_zero (by linear_combination h)
    let pairs : Finset (Finset Fq) := Finset.univ.image fun x : Fq => ({x, x + 1} : Finset Fq)
    have hcard_eq : Fintype.card Fq = ∑ s ∈ pairs, s.card := by
      rw [← Finset.card_biUnion]
      · have hunion : pairs.biUnion (fun s => s) = Finset.univ := by
          ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, pairs, Finset.mem_image]
          exact ⟨{x, x + 1}, ⟨x, trivial, rfl⟩, Finset.mem_insert_self x _⟩
        rw [hunion, Finset.card_univ]
      · intro s1 hs1 s2 hs2 hne12
        rcases Finset.mem_image.mp hs1 with ⟨x, _, rfl⟩
        rcases Finset.mem_image.mp hs2 with ⟨y, _, rfl⟩
        change Disjoint ({x, x + 1} : Finset Fq) ({y, y + 1} : Finset Fq)
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        apply hne12
        rcases Finset.mem_insert.mp hz1 with rfl | hz1'
        · rcases Finset.mem_insert.mp hz2 with rfl | hz2'
          · rfl
          · have hxy : z = y + 1 := Finset.mem_singleton.mp hz2'
            rw [hxy, hinv y]; exact Finset.pair_comm _ _
        · have hzx : z = x + 1 := Finset.mem_singleton.mp hz1'
          rcases Finset.mem_insert.mp hz2 with rfl | hz2'
          · rw [hzx, hinv x]; exact Finset.pair_comm _ _
          · have hzy : z = y + 1 := Finset.mem_singleton.mp hz2'
            have : x = y := by linear_combination hzy - hzx
            rw [this]
    have h2 : ∑ s ∈ pairs, s.card = 2 * pairs.card := by
      have : ∀ s ∈ pairs, s.card = 2 := fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
        exact Finset.card_pair (hne x).symm
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h2] at hcard_eq
    rcases hodd with ⟨k, hk⟩; omega
  obtain ⟨c200,c110,c101,c020,c011,c002,hQ_expand⟩ := plane_quadratic_expansion Q hQ_hom
  have hc200 : c200 = 1 := by
    have h := hQ_p0
    rw [hQ_expand] at h
    simp [basePoint] at h
    exact h
  -- Complete the square: `Q = (x + s1 y + s2 z)^2 - (α y^2 + β y z + γ z^2)`
  let s1 : Fq := c110 / 2
  let s2 : Fq := c101 / 2
  let α : Fq := s1 ^ 2 - c020
  let β : Fq := 2 * s1 * s2 - c011
  let γ : Fq := s2 ^ 2 - c002
  have hQ_sq : Q = (MvPolynomial.X 0 + MvPolynomial.C s1 * MvPolynomial.X 1 + MvPolynomial.C s2 * MvPolynomial.X 2) ^ 2 -
      (MvPolynomial.C α * MvPolynomial.X 1 ^ 2 + MvPolynomial.C β * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.C γ * MvPolynomial.X 2 ^ 2) := by
    rw [hQ_expand, hc200, map_one, one_mul]
    have hs1 : 2 * s1 = c110 := mul_div_cancel₀ c110 h2ne
    have hs2 : 2 * s2 = c101 := mul_div_cancel₀ c101 h2ne
    have hC2 : (2 : MvPolynomial (Fin 3) Fq) = MvPolynomial.C 2 := (map_ofNat MvPolynomial.C 2).symm
    simp only [α, β, γ, map_sub, map_mul, map_pow, ← hC2]
    rw [← hs1, ← hs2, map_mul, map_mul, ← hC2]
    ring
  -- Smoothness prevents `α = 0 ∧ β = 0` (otherwise `p = (-s1, 1, 0)` has `mvPolyMult Q p ≥ 2`!).
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hab
    push_neg at hab
    rcases hab with ⟨hα0, hβ0⟩
    let p_sing : Fin 3 → Fq := ![-s1, 1, 0]
    have hp_ne : p_sing ≠ 0 := fun h0 => (one_ne_zero : (1 : Fq) ≠ 0) (by simpa [p_sing] using congrFun h0 1)
    have hQp0 : MvPolynomial.eval p_sing Q = 0 := by
      rw [hQ_sq, hα0, hβ0]; simp [p_sing]
    have hmult2 : 2 ≤ mvPolyMult Q p_sing := by
      have hQ_ne0 : Q ≠ 0 := fun h0 => by rw [h0, map_zero] at hQ_p0; exact zero_ne_one hQ_p0
      rw [le_mvPolyMult_iff hQ_ne0]
      have hsh : shiftPoly Q p_sing =
          (MvPolynomial.X 0 + MvPolynomial.C s1 * MvPolynomial.X 1 + MvPolynomial.C s2 * MvPolynomial.X 2) ^ 2 -
          MvPolynomial.C γ * MvPolynomial.X 2 ^ 2 := by
        rw [hQ_sq, hα0, hβ0]
        simp only [map_zero, map_one, zero_mul, zero_add, sub_zero, shiftPoly, map_sub, map_pow, map_add,
          map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          p_sing, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          Matrix.cons_val_two]
        have hCneg : (MvPolynomial.C (-s1) : MvPolynomial (Fin 3) Fq) + MvPolynomial.C s1 * 1 = 0 := by
          rw [mul_one, ← map_add, neg_add_cancel, map_zero]
        linear_combination (2 * (MvPolynomial.X (0 : Fin 3) + MvPolynomial.C s1 * MvPolynomial.X 1 +
          MvPolynomial.C s2 * MvPolynomial.X 2) + (MvPolynomial.C (-s1) + MvPolynomial.C s1 * 1)) * hCneg
      rw [hsh]
      intro m hm
      have hhom2 : ((MvPolynomial.X (0 : Fin 3) + MvPolynomial.C s1 * MvPolynomial.X 1 + MvPolynomial.C s2 * MvPolynomial.X 2) ^ 2 -
          MvPolynomial.C γ * MvPolynomial.X 2 ^ 2).IsHomogeneous 2 := by
        have h1 : (MvPolynomial.X (0 : Fin 3) + MvPolynomial.C s1 * MvPolynomial.X 1 + MvPolynomial.C s2 * MvPolynomial.X 2).IsHomogeneous 1 :=
          ((MvPolynomial.isHomogeneous_X Fq (0 : Fin 3)).add
            (by simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) s1).mul (MvPolynomial.isHomogeneous_X Fq (1 : Fin 3)))).add
            (by simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) s2).mul (MvPolynomial.isHomogeneous_X Fq (2 : Fin 3)))
        have h2 : (MvPolynomial.C γ * MvPolynomial.X (2 : Fin 3) ^ 2).IsHomogeneous 2 := by
          simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) γ).mul
            (by simpa only [mul_one] using (MvPolynomial.isHomogeneous_X Fq (2 : Fin 3)).pow 2)
        have h1sq : ((MvPolynomial.X (0 : Fin 3) + MvPolynomial.C s1 * MvPolynomial.X 1 + MvPolynomial.C s2 * MvPolynomial.X 2) ^ 2).IsHomogeneous 2 := by
          simpa only [mul_one] using h1.pow 2
        exact h1sq.sub h2
      have hw := hhom2 (MvPolynomial.mem_support_iff.mp hm)
      rw [show (1 : Fin 3 → ℕ) = fun _ => 1 from rfl, ← Finsupp.degree_eq_weight_one] at hw
      change 2 ≤ m.degree; rw [hw]
    have hsm := hQ_smooth p_sing hp_ne hQp0
    omega
  -- Solve `u2^2 = α v2^2 - β v2 + γ` over `Fq`!
  have hex_uv : ∃ u2 v2 : Fq, u2 ^ 2 = α * v2 ^ 2 - β * v2 + γ := by
    by_cases hα0 : α = 0
    · have hβne : β ≠ 0 := hαβ.resolve_left (not_not.mpr hα0)
      exact ⟨0, γ * β⁻¹, by rw [hα0]; field_simp [hβne]; ring⟩
    · -- Pigeonhole: `|{u^2}| = (q + 1)/2` and `|{α v^2 - β v + γ}| = (q + 1)/2`, sum = `q + 1 > q`!
      let S1 : Finset Fq := Finset.univ.image (fun u : Fq => u ^ 2)
      let S2 : Finset Fq := Finset.univ.image (fun v : Fq => α * v ^ 2 - β * v + γ)
      have hcard_sq : ∀ (a b c : Fq), a ≠ 0 →
          2 * (Finset.univ.image (fun x : Fq => a * x ^ 2 + b * x + c)).card = Fintype.card Fq + 1 := by
        intro a b c ha
        -- Map `x ↦ (x + b/(2a))^2` has the same image size as `y ↦ y^2`!
        let f : Fq → Fq := fun x => a * x ^ 2 + b * x + c
        let x0 : Fq := -b / (2 * a)
        have hfib0 : (Finset.univ.filter fun x : Fq => f x = f x0).card = 1 := by
          have heq : (Finset.univ.filter fun x : Fq => f x = f x0) = {x0} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hfx
              have hdiff : a * (x - x0) ^ 2 = 0 := by
                have h2a : 2 * a ≠ 0 := mul_ne_zero h2ne ha
                have h1 : f x - f x0 = a * (x - x0) ^ 2 := by
                  dsimp only [f, x0]; field_simp [h2a]; ring
                rw [← h1, hfx, sub_self]
              have hsq0 : (x - x0) ^ 2 = 0 := (mul_eq_zero.mp hdiff).resolve_left ha
              exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
            · rintro rfl; rfl
          rw [heq, Finset.card_singleton]
        have hfib2 : ∀ y ∈ (Finset.univ.image f).erase (f x0),
            (Finset.univ.filter fun x : Fq => f x = y).card = 2 := by
          intro y hy
          have hne : y ≠ f x0 := (Finset.mem_erase.mp hy).1
          obtain ⟨x1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hy).2
          have hx1_ne : x1 ≠ x0 := fun h => hne (h ▸ rfl)
          let x2 : Fq := 2 * x0 - x1
          have hx2_ne : x2 ≠ x1 := by
            intro h
            have : 2 * (x0 - x1) = 0 := by linear_combination h
            exact hx1_ne ((mul_eq_zero.mp this).resolve_left h2ne |> sub_eq_zero.mp).symm
          have heq : (Finset.univ.filter fun x : Fq => f x = f x1) = {x1, x2} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            have h2a : 2 * a ≠ 0 := mul_ne_zero h2ne ha
            have hfac : f x - f x1 = a * (x - x1) * (x - x2) := by
              dsimp only [f, x2, x0]; field_simp [h2a]; ring
            constructor
            · intro hfx
              have h0 : a * (x - x1) * (x - x2) = 0 := by rw [← hfac, hfx, sub_self]
              rcases mul_eq_zero.mp h0 with h1 | h2
              · left; exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left ha)
              · right; exact sub_eq_zero.mp h2
            · rintro (rfl | rfl)
              · rfl
              · have : f x2 - f x1 = 0 := by rw [hfac]; ring
                exact sub_eq_zero.mp this
          rw [heq, Finset.card_pair hx2_ne.symm]
        have hpart : Fintype.card Fq = ∑ y ∈ Finset.univ.image f, (Finset.univ.filter fun x : Fq => f x = y).card := by
          rw [← Finset.card_biUnion (fun y1 _ y2 _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
          have hunion : (Finset.univ.image f).biUnion (fun y => Finset.univ.filter fun x : Fq => f x = y) = Finset.univ := by
            ext x; simp
          rw [hunion, Finset.card_univ]
        have hmem0 : f x0 ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ x0)
        rw [← Finset.add_sum_erase _ _ hmem0, hfib0, Finset.sum_congr rfl hfib2, Finset.sum_const,
          Finset.card_erase_of_mem hmem0, smul_eq_mul] at hpart
        have hpos : 1 ≤ (Finset.univ.image f).card := Finset.card_pos.mpr ⟨f x0, hmem0⟩
        change 2 * (Finset.univ.image f).card = Fintype.card Fq + 1
        omega
      have hS1 : 2 * S1.card = Fintype.card Fq + 1 := by
        have h := hcard_sq 1 0 0 one_ne_zero
        have heq : Finset.univ.image (fun x : Fq => 1 * x ^ 2 + 0 * x + 0) = S1 := by
          ext y; simp [S1]
        rw [heq] at h; exact h
      have hS2 : 2 * S2.card = Fintype.card Fq + 1 := by
        have h := hcard_sq α (-β) γ hα0
        have heq : Finset.univ.image (fun x : Fq => α * x ^ 2 + (-β) * x + γ) = S2 := by
          ext y; simp [S2, sub_eq_add_neg]
        rw [heq] at h; exact h
      have hnot_disj : ¬ Disjoint S1 S2 := by
        intro hdisj
        have hle : (S1 ∪ S2).card ≤ Fintype.card Fq := Finset.card_le_univ _
        rw [Finset.card_union_of_disjoint hdisj] at hle
        omega
      rw [Finset.not_disjoint_iff] at hnot_disj
      rcases hnot_disj with ⟨y, hy1, hy2⟩
      rcases Finset.mem_image.mp hy1 with ⟨u2, _, rfl⟩
      rcases Finset.mem_image.mp hy2 with ⟨v2, _, hv2⟩
      exact ⟨u2, v2, hv2.symm⟩
  obtain ⟨u2, v2, huv⟩ := hex_uv
  let w2 : Fq := β - α * v2
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) Fq :=
    ![!![s1, 1; α, s1], !![s2 + u2, v2; w2, s2 - u2]]
  have hdet : (linearPencil A).det = Q := by
    rw [Matrix.det_fin_two, hQ_sq]
    simp only [linearPencil_entry, Fin.sum_univ_two, Fin.succ_zero_eq_one,
      show (1 : Fin 2).succ = (2 : Fin 3) from rfl,
      A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      map_zero, map_one, mul_zero, mul_one, add_zero, zero_add]
    have hCuv : (MvPolynomial.C (u2 ^ 2) : MvPolynomial (Fin 3) Fq) =
        MvPolynomial.C (α * v2 ^ 2 - β * v2 + γ) := congrArg (MvPolynomial.C (σ := Fin 3)) huv
    simp only [map_add, map_sub, map_mul, map_pow, w2] at hCuv ⊢
    linear_combination -MvPolynomial.X 2 ^ 2 * hCuv
  refine ⟨A, hdet, fun p hp hQp => ?_⟩
  set Mp := (linearPencil A).map (MvPolynomial.eval p)
  have hMp_det : Mp.det = 0 := by
    have h1 : Mp.det = MvPolynomial.eval p (linearPencil A).det := by
      simpa [Mp] using (RingHom.map_det (MvPolynomial.eval p) (linearPencil A)).symm
    rw [h1, hdet, hQp]
  have hrk_le : Mp.rank ≤ 1 := by
    by_contra hgt
    have hle2 : Mp.rank ≤ 2 := by
      simpa [Matrix.rank] using Submodule.finrank_le (LinearMap.range Mp.mulVecLin)
    have hrk2 : Mp.rank = 2 := by omega
    have hsurj : LinearMap.range Mp.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank] using hrk2)
    have hker0 : LinearMap.ker Mp.mulVecLin = ⊥ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Mp.mulVecLin
      rw [hsurj, finrank_top, Module.finrank_fin_fun] at hrn
      exact Submodule.finrank_eq_zero.mp (by omega)
    obtain ⟨v, hv_ne, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMp_det
    have : v ∈ LinearMap.ker Mp.mulVecLin := LinearMap.mem_ker.mpr hmv
    rw [hker0, Submodule.mem_bot] at this
    exact hv_ne this
  have hrk_ne0 : Mp.rank ≠ 0 := by
    intro h0
    have hmul := (thm_syzygy_a A).2.2 p
    rw [hdet, h0] at hmul
    have hsm := hQ_smooth p hp hQp
    omega
  omega

end ConicPencil

/-! ### Theorem 4(c)(ii): Closed-Form `L = 3` Double-Point Cubic Pencils (All Characteristics) -/

section CubicPencil

variable {Fq : Type*} [Field Fq]

/-- **Theorem 4(c)(ii) (Closed-form double-point cubic pencil, arbitrary characteristic):**
Over ANY field `Fq` (including `char Fq = 2`), if a homogeneous cubic `C ∈ Fq[x, y, z]` has
`C(1, 0, 0) = 1`, a double point at `p_* ∈ Fq^3 \ {0}` not proportional to `p_0`, and the line
`ℓ(p_0, p_*)` is not tangent to `C` at `p_*` (explicitly, after a `GL_3(Fq)` change of
coordinates fixing `p_0` and sending `(0,0,1) ↦ p_*`, `C̃(x', y', z') = z'(c x'^2 + b_1 x'y' + b_2 y'^2) + x'^3 + d_1 x'^2 y' + d_2 x' y'^2 + d_3 y'^3`
with `c ≠ 0`), then there exist explicit `A_1, A_2 ∈ Fq^{3×3}` with `det(x I_3 + y A_1 + z A_2) = C`,
`rank(M(p_*)) = 1`, and `rank(M(p)) ≤ 2` for all `p` with `C(p) = 0`. -/
theorem thm_syzygy_c_cubic
    (C : MvPolynomial (Fin 3) Fq) (p_star : Fin 3 → Fq)
    (T Tinv : Matrix (Fin 3) (Fin 3) Fq)
    (hTT : T * Tinv = 1) (hTT' : Tinv * T = 1)
    (hTp0 : T.mulVec (basePoint 2) = basePoint 2)
    (hTpstar : T.mulVec ![0, 0, 1] = p_star)
    (c b1 b2 d1 d2 d3 : Fq) (hc : c ≠ 0)
    (hC_form : linSubst T C =
      MvPolynomial.X 2 * (MvPolynomial.C c * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C b1 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C b2 * MvPolynomial.X 1 ^ 2) +
      MvPolynomial.X 0 ^ 3 +
      MvPolynomial.C d1 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
      MvPolynomial.C d2 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C d3 * MvPolynomial.X 1 ^ 3) :
    ∃ A : Fin 2 → Matrix (Fin 3) (Fin 3) Fq,
      (linearPencil A).det = C ∧
      ((linearPencil A).map (MvPolynomial.eval p_star)).rank = 1 ∧
      ∀ p : Fin 3 → Fq, MvPolynomial.eval p C = 0 →
        ((linearPencil A).map (MvPolynomial.eval p)).rank ≤ 2 := by
  let β1 : Fq := b1 / c
  let β2 : Fq := b2 / c
  let u : Fq := d1 - β1
  let v : Fq := u * β1 + β2 - d2
  let w : Fq := d3 - u * β2 + v * β1
  let My : Matrix (Fin 3) (Fin 3) Fq := !![u, 1, 0; v, 0, 1; w, -β2, β1]
  let Mz : Matrix (Fin 3) (Fin 3) Fq := !![c, 0, 0; 0, 0, 0; 0, 0, 0]
  let Atilde : Fin 2 → Matrix (Fin 3) (Fin 3) Fq := ![My, Mz]
  -- Check `det(x' I_3 + y' My + z' Mz) = linSubst T C`!
  have hdet_tilde : (linearPencil Atilde).det = linSubst T C := by
    rw [Matrix.det_fin_three, hC_form]
    simp only [linearPencil_entry, Fin.sum_univ_two, Fin.succ_zero_eq_one,
      show (1 : Fin 2).succ = (2 : Fin 3) from rfl,
      Atilde, My, Mz, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_fin_one, ↓reduceIte,
      show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide,
      map_zero, map_one, mul_zero, mul_one, add_zero, zero_add]
    have hβ1 : c * β1 = b1 := mul_div_cancel₀ b1 hc
    have hβ2 : c * β2 = b2 := mul_div_cancel₀ b2 hc
    have hC1 : (MvPolynomial.C c : MvPolynomial (Fin 3) Fq) * MvPolynomial.C β1 = MvPolynomial.C b1 := by rw [← map_mul, hβ1]
    have hC2 : (MvPolynomial.C c : MvPolynomial (Fin 3) Fq) * MvPolynomial.C β2 = MvPolynomial.C b2 := by rw [← map_mul, hβ2]
    have hu : (MvPolynomial.C u : MvPolynomial (Fin 3) Fq) = MvPolynomial.C d1 - MvPolynomial.C β1 := map_sub _ _ _
    have hv : (MvPolynomial.C v : MvPolynomial (Fin 3) Fq) = MvPolynomial.C u * MvPolynomial.C β1 + MvPolynomial.C β2 - MvPolynomial.C d2 := by
      dsimp only [v]; simp
    have hw : (MvPolynomial.C w : MvPolynomial (Fin 3) Fq) = MvPolynomial.C d3 - MvPolynomial.C u * MvPolynomial.C β2 + MvPolynomial.C v * MvPolynomial.C β1 := by
      dsimp only [w]; simp
    simp only [map_neg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, map_zero, map_one, mul_zero, mul_one, add_zero, zero_add]
    linear_combination
      (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) * hC1 +
      (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2) * hC2 +
      (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) * hu +
      (-MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) * hv +
      (MvPolynomial.X 1 ^ 3) * hw
  -- Pull back along `Tinv`: `x' = Tinv 0 0 x + Tinv 0 1 y + Tinv 0 2 z`, with `Tinv 0 0 = 1, Tinv 1 0 = 0, Tinv 2 0 = 0`!
  have hTinv_col0 : Tinv.mulVec (basePoint 2) = basePoint 2 := by
    calc Tinv.mulVec (basePoint 2) = Tinv.mulVec (T.mulVec (basePoint 2)) := by rw [hTp0]
      _ = (Tinv * T).mulVec (basePoint 2) := Matrix.mulVec_mulVec _ _ _
      _ = basePoint 2 := by rw [hTT', Matrix.one_mulVec]
  have hTinv00 : Tinv 0 0 = 1 := by
    have := congrFun hTinv_col0 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, basePoint] using this
  have hTinv10 : Tinv 1 0 = 0 := by
    have := congrFun hTinv_col0 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, basePoint] using this
  have hTinv20 : Tinv 2 0 = 0 := by
    have := congrFun hTinv_col0 2
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, basePoint] using this
  let A : Fin 2 → Matrix (Fin 3) (Fin 3) Fq :=
    ![Tinv 0 1 • (1 : Matrix (Fin 3) (Fin 3) Fq) + Tinv 1 1 • My + Tinv 2 1 • Mz,
      Tinv 0 2 • (1 : Matrix (Fin 3) (Fin 3) Fq) + Tinv 1 2 • My + Tinv 2 2 • Mz]
  have hpencil_eq : linearPencil A = (linearPencil Atilde).map (linSubst Tinv) := by
    apply Matrix.ext; intro r c
    rw [Matrix.map_apply, linearPencil_entry, linearPencil_entry]
    unfold linSubst
    rw [map_add, map_sum, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.succ_zero_eq_one, show (1 : Fin 2).succ = (2 : Fin 3) from rfl,
      A, Atilde, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    by_cases hrc : r = c
    · simp only [hrc, ↓reduceIte]
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      rw [hTinv00, hTinv10, hTinv20]
      simp only [map_one, map_zero, one_mul, zero_mul, mul_one, zero_add]
      ring
    · simp only [hrc, ↓reduceIte]
      rw [map_zero, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      rw [hTinv10, hTinv20]
      simp only [map_zero, zero_mul, mul_zero, zero_add]
      ring
  have hdet : (linearPencil A).det = C := by
    rw [hpencil_eq]
    let φ : MvPolynomial (Fin 3) Fq →+* MvPolynomial (Fin 3) Fq :=
      (MvPolynomial.aeval (fun i => ∑ j : Fin 3, MvPolynomial.C (Tinv i j) * MvPolynomial.X j)).toRingHom
    have hmap : ((linearPencil Atilde).map (linSubst Tinv)).det = linSubst Tinv (linearPencil Atilde).det :=
      (RingHom.map_det φ (linearPencil Atilde)).symm
    rw [hmap, hdet_tilde, linSubst_mul, hTT, linSubst_one]
  refine ⟨A, hdet, ?_, ?_⟩
  · -- `rank(M(p_*)) = rank(Mz) = 1`!
    have hMp : (linearPencil A).map (MvPolynomial.eval p_star) = Mz := by
      have h1 : (linearPencil A).map (MvPolynomial.eval p_star) =
          (linearPencil Atilde).map (MvPolynomial.eval (Tinv.mulVec p_star)) := by
        rw [hpencil_eq, Matrix.map_map]
        ext i j; simp only [Matrix.map_apply, Function.comp_apply, eval_linSubst]
      rw [h1, ← hTpstar, Matrix.mulVec_mulVec, hTT', Matrix.one_mulVec, linearPencil_eval]
      simp [Atilde, Fin.sum_univ_two, show (1 : Fin 2).succ = (2 : Fin 3) from rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hMp]
    -- `Mz = !![c, 0, 0; 0, 0, 0; 0, 0, 0]` with `c ≠ 0` has rank 1!
    have hrange : LinearMap.range Mz.mulVecLin = Submodule.span Fq {Pi.single (0 : Fin 3) (1 : Fq)} := by
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        have hv : Mz.mulVec v = (c * v 0) • Pi.single (0 : Fin 3) (1 : Fq) := by
          ext i; fin_cases i <;> simp [Mz, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        change Mz.mulVec v ∈ _
        rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨Pi.single 0 c⁻¹, ?_⟩
        ext i; fin_cases i <;> simp [Mz, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply, hc]
    unfold Matrix.rank
    rw [hrange, finrank_span_singleton (fun h0 => (one_ne_zero : (1 : Fq) ≠ 0) (by simpa using congrFun h0 0))]
  · -- For every `p` with `C(p) = 0`, `det(M(p)) = 0`, so `rank(M(p)) ≤ 2`!
    intro p hCp
    set Mp := (linearPencil A).map (MvPolynomial.eval p)
    have hMp_det : Mp.det = 0 := by
      have h1 : Mp.det = MvPolynomial.eval p (linearPencil A).det := by
        simpa [Mp] using (RingHom.map_det (MvPolynomial.eval p) (linearPencil A)).symm
      rw [h1, hdet, hCp]
    by_contra hgt
    have hle3 : Mp.rank ≤ 3 := by
      simpa [Matrix.rank] using Submodule.finrank_le (LinearMap.range Mp.mulVecLin)
    have hrk3 : Mp.rank = 3 := by omega
    have hsurj : LinearMap.range Mp.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank] using hrk3)
    have hker0 : LinearMap.ker Mp.mulVecLin = ⊥ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Mp.mulVecLin
      rw [hsurj, finrank_top, Module.finrank_fin_fun] at hrn
      exact Submodule.finrank_eq_zero.mp (by omega)
    obtain ⟨v, hv_ne, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMp_det
    have : v ∈ LinearMap.ker Mp.mulVecLin := LinearMap.mem_ker.mpr hmv
    rw [hker0, Submodule.mem_bot] at this
    exact hv_ne this

end CubicPencil

end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
