/-
Theorem 5 (Characteristic-Free Univariate Polynomial Obstruction for (p₁, 2, 2))
and Corollary 2 (Non-Degenerate Univariate Polynomial Codes).
-/
import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Basis

open scoped BigOperators
open Polynomial

namespace InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold

section PolyObstruction

variable {F : Type*} [Field F]

/-- The `k`-th product coefficient matrix `C_k` of a univariate polynomial pair
`A(t) = ∑_{i=0}^{dA} A_i t^i` and `B(t) = ∑_{j=0}^{dB} B_j t^j`. -/
def polyProductCoeff {p1 p2 p3 dA dB : ℕ}
    (A : Fin (dA + 1) → Matrix (Fin p1) (Fin p2) F)
    (B : Fin (dB + 1) → Matrix (Fin p2) (Fin p3) F) :
    Fin (dA + dB + 1) → Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) F :=
  fun k => ∑ i : Fin (dA + 1), ∑ j : Fin (dB + 1),
    if i.1 + j.1 = k.1 then workerTensor (A i) (B j) else 0

/-- Linear combination of `polyProductCoeff A B` rewritten by grouping `A i`. -/
lemma sum_smul_polyProductCoeff {p1 p2 p3 dA dB : ℕ}
    (A : Fin (dA + 1) → Matrix (Fin p1) (Fin p2) F)
    (B : Fin (dB + 1) → Matrix (Fin p2) (Fin p3) F)
    (c : Fin (dA + dB + 1) → F) :
    ∑ k : Fin (dA + dB + 1), c k • polyProductCoeff A B k =
      ∑ i : Fin (dA + 1),
        workerTensor (A i) (∑ j : Fin (dB + 1), c ⟨i.1 + j.1, by omega⟩ • B j) := by
  ext ⟨u, v⟩ ⟨v', w⟩
  simp only [polyProductCoeff, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : ∀ k : Fin (dA + dB + 1),
      c k * ∑ i : Fin (dA + 1), ∑ j : Fin (dB + 1),
          (if i.1 + j.1 = k.1 then workerTensor (A i) (B j) else 0) (u, v) (v', w) =
        ∑ i : Fin (dA + 1), ∑ j : Fin (dB + 1),
          if i.1 + j.1 = k.1 then c k * (A i u v * B j v' w) else 0 := by
    intro k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i.1 + j.1 = k.1
    · simp [hij, workerTensor]
    · simp [hij]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [workerTensor, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hk : ∑ k : Fin (dA + dB + 1),
      (if i.1 + j.1 = k.1 then c k * (A i u v * B j v' w) else 0) =
      c ⟨i.1 + j.1, by omega⟩ * (A i u v * B j v' w) := by
    rw [Finset.sum_eq_single ⟨i.1 + j.1, by omega⟩]
    · simp
    · intro k _ hk_ne
      have : i.1 + j.1 ≠ k.1 := fun h => hk_ne (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hk]; ring

private lemma matrix_eq_sum_single {m n : ℕ} (M : Matrix (Fin m) (Fin n) F) :
    M = ∑ u : Fin m, ∑ v : Fin n, M u v • Matrix.single u v (1 : F) := by
  ext u' v'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single u']
  · rw [Finset.sum_eq_single v']
    · simp [Matrix.single_apply]
    · intro v _ hv; simp [Matrix.single_apply, hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [Matrix.single_apply, hu]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- If `targetSubspace ≤ span (range (polyProductCoeff A B))` with `p3 ≥ 1`, then
`A` spans `Matrix (Fin p1) (Fin p2) F`. -/
lemma span_A_eq_top_of_poly {p1 p2 p3 dA dB : ℕ} (hp3 : 0 < p3)
    (A : Fin (dA + 1) → Matrix (Fin p1) (Fin p2) F)
    (B : Fin (dB + 1) → Matrix (Fin p2) (Fin p3) F)
    (hW : targetSubspace F p1 p2 p3 ≤ Submodule.span F (Set.range (polyProductCoeff A B))) :
    Submodule.span F (Set.range A) = ⊤ := by
  by_contra hne
  have hlt : Submodule.span F (Set.range A) < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  let Λ : Matrix (Fin p1) (Fin p2) F := Matrix.of fun u v => φ (Matrix.single u v 1)
  have hφ_eq : ∀ M : Matrix (Fin p1) (Fin p2) F, φ M = ∑ u, ∑ v, Λ u v * M u v := by
    intro M
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [map_sum, map_smul, smul_eq_mul, Λ, Matrix.of_apply]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => mul_comm _ _
  have hΛ_ne : ∃ u0 v0, Λ u0 v0 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hφ_ne
    ext M
    rw [hφ_eq M]
    simp [hall]
  obtain ⟨u0, v0, hΛ0⟩ := hΛ_ne
  let w0 : Fin p3 := ⟨0, hp3⟩
  have hT : targetTensor (F := F) u0 w0 ∈ Submodule.span F (Set.range (polyProductCoeff A B)) :=
    hW (Submodule.subset_span ⟨(u0, w0), rfl⟩)
  rw [Submodule.mem_span_range_iff_exists_fun] at hT
  obtain ⟨c, hc⟩ := hT
  rw [sum_smul_polyProductCoeff] at hc
  have hLHS : ∑ u : Fin p1, ∑ v : Fin p2, Λ u v *
      (∑ i : Fin (dA + 1), workerTensor (A i)
        (∑ j : Fin (dB + 1), c ⟨i.1 + j.1, by omega⟩ • B j)) (u, v) (v0, w0) = 0 := by
    have hswap : ∑ u : Fin p1, ∑ v : Fin p2, Λ u v *
        (∑ i : Fin (dA + 1), workerTensor (A i)
          (∑ j : Fin (dB + 1), c ⟨i.1 + j.1, by omega⟩ • B j)) (u, v) (v0, w0) =
        ∑ i : Fin (dA + 1),
          (∑ u : Fin p1, ∑ v : Fin p2, Λ u v * A i u v) *
          (∑ j : Fin (dB + 1), c ⟨i.1 + j.1, by omega⟩ * B j v0 w0) := by
      simp only [Matrix.sum_apply, workerTensor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      have hpull : ∀ (u : Fin p1) (v : Fin p2),
          Λ u v * ∑ i : Fin (dA + 1),
              A i u v * ∑ j : Fin (dB + 1), c ⟨i.1 + j.1, by omega⟩ * B j v0 w0 =
            ∑ i : Fin (dA + 1),
              Λ u v * (A i u v * ∑ j : Fin (dB + 1), c ⟨i.1 + j.1, by omega⟩ * B j v0 w0) :=
        fun u v => Finset.mul_sum _ _ _
      simp_rw [hpull]
      rw [Finset.sum_comm]
      trans (∑ v : Fin p2, ∑ i : Fin (dA + 1), ∑ u : Fin p1,
        Λ u v * (A i u v * ∑ j : Fin (dB + 1), c ⟨i.1 + j.1, by omega⟩ * B j v0 w0))
      · refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hswap]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : φ (A i) = 0 := hφ_ker (Submodule.subset_span ⟨i, rfl⟩)
    rw [← hφ_eq (A i), hi, zero_mul]
  have hRHS : ∑ u : Fin p1, ∑ v : Fin p2, Λ u v *
      targetTensor (F := F) u0 w0 (u, v) (v0, w0) = Λ u0 v0 := by
    rw [Finset.sum_eq_single u0]
    · rw [Finset.sum_eq_single v0]
      · simp [targetTensor]
      · intro v _ hv; simp [targetTensor, hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [targetTensor, hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hc, hRHS] at hLHS
  exact hΛ0 hLHS

/-- Symmetrically, if `targetSubspace ≤ span (range (polyProductCoeff A B))` with `p1 ≥ 1`,
then `B` spans `Matrix (Fin p2) (Fin p3) F`. -/
lemma span_B_eq_top_of_poly {p1 p2 p3 dA dB : ℕ} (hp1 : 0 < p1)
    (A : Fin (dA + 1) → Matrix (Fin p1) (Fin p2) F)
    (B : Fin (dB + 1) → Matrix (Fin p2) (Fin p3) F)
    (hW : targetSubspace F p1 p2 p3 ≤ Submodule.span F (Set.range (polyProductCoeff A B))) :
    Submodule.span F (Set.range B) = ⊤ := by
  by_contra hne
  have hlt : Submodule.span F (Set.range B) < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  let Γ : Matrix (Fin p2) (Fin p3) F := Matrix.of fun v w => φ (Matrix.single v w 1)
  have hφ_eq : ∀ M : Matrix (Fin p2) (Fin p3) F, φ M = ∑ v, ∑ w, Γ v w * M v w := by
    intro M
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [map_sum, map_smul, smul_eq_mul, Γ, Matrix.of_apply]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => mul_comm _ _
  have hΓ_ne : ∃ v0 w0, Γ v0 w0 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hφ_ne
    ext M
    rw [hφ_eq M]
    simp [hall]
  obtain ⟨v0, w0, hΓ0⟩ := hΓ_ne
  let u0 : Fin p1 := ⟨0, hp1⟩
  have hT : targetTensor (F := F) u0 w0 ∈ Submodule.span F (Set.range (polyProductCoeff A B)) :=
    hW (Submodule.subset_span ⟨(u0, w0), rfl⟩)
  rw [Submodule.mem_span_range_iff_exists_fun] at hT
  obtain ⟨c, hc⟩ := hT
  have hLHS : ∑ v : Fin p2, ∑ w : Fin p3, Γ v w *
      (∑ k : Fin (dA + dB + 1), c k • polyProductCoeff A B k) (u0, v0) (v, w) = 0 := by
    have hterm : ∀ (i : Fin (dA + 1)) (j : Fin (dB + 1)),
        ∑ v : Fin p2, ∑ w : Fin p3, Γ v w * (A i u0 v0 * B j v w) = 0 := by
      intro i j
      have : ∑ v : Fin p2, ∑ w : Fin p3, Γ v w * (A i u0 v0 * B j v w) =
          A i u0 v0 * ∑ v : Fin p2, ∑ w : Fin p3, Γ v w * B j v w := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring
      rw [this, ← hφ_eq (B j), hφ_ker (Submodule.subset_span ⟨j, rfl⟩), mul_zero]
    have hcoeff : ∀ k : Fin (dA + dB + 1),
        ∑ v : Fin p2, ∑ w : Fin p3, Γ v w * (polyProductCoeff A B k (u0, v0) (v, w)) = 0 := by
      intro k
      simp only [polyProductCoeff, Matrix.sum_apply]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      trans (∑ w : Fin p3, ∑ i : Fin (dA + 1), ∑ v : Fin p2,
        ∑ j : Fin (dB + 1), Γ v w * (if i.1 + j.1 = k.1 then workerTensor (A i) (B j) else 0) (u0, v0) (v, w))
      · refine Finset.sum_congr rfl fun w _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      trans (∑ v : Fin p2, ∑ w : Fin p3, ∑ j : Fin (dB + 1),
        Γ v w * (if i.1 + j.1 = k.1 then workerTensor (A i) (B j) else 0) (u0, v0) (v, w))
      · exact Finset.sum_comm
      trans (∑ j : Fin (dB + 1), ∑ v : Fin p2, ∑ w : Fin p3,
        if i.1 + j.1 = k.1 then Γ v w * (A i u0 v0 * B j v w) else 0)
      · rw [Finset.sum_comm]
        trans (∑ w : Fin p3, ∑ j : Fin (dB + 1), ∑ v : Fin p2,
          Γ v w * (if i.1 + j.1 = k.1 then workerTensor (A i) (B j) else 0) (u0, v0) (v, w))
        · refine Finset.sum_congr rfl fun w _ => Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
        by_cases hij : i.1 + j.1 = k.1
        · simp [hij, workerTensor]
        · simp [hij]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : i.1 + j.1 = k.1
      · simp only [hij, ↓reduceIte]; exact hterm i j
      · simp [hij]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    trans (∑ w : Fin p3, ∑ k : Fin (dA + dB + 1), ∑ v : Fin p2,
      Γ v w * (c k * polyProductCoeff A B k (u0, v0) (v, w)))
    · refine Finset.sum_congr rfl fun w _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : ∑ w : Fin p3, ∑ v : Fin p2,
        Γ v w * (c k * polyProductCoeff A B k (u0, v0) (v, w)) =
        c k * ∑ v : Fin p2, ∑ w : Fin p3,
          Γ v w * polyProductCoeff A B k (u0, v0) (v, w) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [this, hcoeff k, mul_zero]
  have hRHS : ∑ v : Fin p2, ∑ w : Fin p3, Γ v w *
      targetTensor (F := F) u0 w0 (u0, v0) (v, w) = Γ v0 w0 := by
    rw [Finset.sum_eq_single v0]
    · rw [Finset.sum_eq_single w0]
      · simp [targetTensor]
      · intro w _ hw; simp [targetTensor, hw]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro v _ hv
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [targetTensor, hv.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hc, hRHS] at hLHS
  exact hΓ0 hLHS

/-- Subspace of univariate polynomials of `natDegree ≤ D`. -/
def polyDegLe (F : Type*) [Field F] (D : ℕ) : Submodule F F[X] where
  carrier := {f | f.natDegree ≤ D}
  add_mem' := fun {a b} ha hb => le_trans (Polynomial.natDegree_add_le a b) (max_le ha hb)
  zero_mem' := by simp
  smul_mem' := fun c {a} ha => by
    change (c • a).natDegree ≤ D
    exact le_trans (Polynomial.natDegree_smul_le c a) ha

@[simp] lemma mem_polyDegLe {D : ℕ} {f : F[X]} : f ∈ polyDegLe F D ↔ f.natDegree ≤ D := Iff.rfl

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → F[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff F k) f s

private lemma poly_div_mul_cancel {a b : F[X]} (h : b ∣ a) : (a / b) * b = a := by
  have h1 := EuclideanDomain.div_add_mod a b
  rw [EuclideanDomain.mod_eq_zero.mpr h, add_zero] at h1
  rw [mul_comm]; exact h1

noncomputable def polyDegLeBasis (F : Type*) [Field F] (D : ℕ) :
    Module.Basis (Fin (D + 1)) F (polyDegLe F D) :=
  Module.Basis.mk
    (v := fun i : Fin (D + 1) => ⟨X ^ i.1, by
      rw [mem_polyDegLe, Polynomial.natDegree_X_pow]; exact Nat.lt_succ_iff.mp i.2⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hval := congrArg Subtype.val hc
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero] at hval
      have hcoeff := congrArg (fun p : F[X] => p.coeff i.1) hval
      rw [poly_coeff_sum, Polynomial.coeff_zero] at hcoeff
      rw [Finset.sum_eq_single i] at hcoeff
      · simpa [Polynomial.coeff_X_pow] using hcoeff
      · intro j _ hji
        have : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm)
        simp [Polynomial.coeff_X_pow, this]
      · intro h; exact absurd (Finset.mem_univ _) h)
    (by
      intro ⟨f, hf⟩ _
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun i => f.coeff i.1, Subtype.ext ?_⟩
      rw [Submodule.coe_sum]
      ext k
      rw [poly_coeff_sum]
      by_cases hk : k < D + 1
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp [Polynomial.coeff_X_pow]
        · intro j _ hjk
          have : k ≠ j.1 := fun h => hjk (Fin.ext h.symm)
          simp [Polynomial.coeff_X_pow, this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · symm
          have hf' : f.natDegree ≤ D := hf
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf' (by omega))
        · intro j _
          have : k ≠ j.1 := by omega
          simp [Polynomial.coeff_X_pow, this])

lemma finrank_polyDegLe (F : Type*) [Field F] (D : ℕ) :
    Module.finrank F (polyDegLe F D) = D + 1 := by
  rw [Module.finrank_eq_card_basis (polyDegLeBasis F D), Fintype.card_fin]

/-- Surjectivity of the univariate Sylvester map `(a, b) ↦ a * q1 + b * q2` for coprime
nonzero polynomials `q1, q2` with `M := max q1.natDegree q2.natDegree ≤ dA + 1`. -/
lemma sylvester_surjective {dA : ℕ} {q1 q2 : F[X]}
    (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0) (hcop : IsCoprime q1 q2)
    (hM : max q1.natDegree q2.natDegree ≤ dA + 1) :
    ∀ f : F[X], f.natDegree ≤ dA + max q1.natDegree q2.natDegree →
      ∃ a b : F[X], a.natDegree ≤ dA ∧ b.natDegree ≤ dA ∧ a * q1 + b * q2 = f := by
  classical
  set M := max q1.natDegree q2.natDegree
  set D := dA + M
  have : Module.Finite F (polyDegLe F dA) := Module.Finite.of_basis (polyDegLeBasis F dA)
  have : Module.Finite F (polyDegLe F D) := Module.Finite.of_basis (polyDegLeBasis F D)
  have : Module.Finite F (polyDegLe F (dA - M)) := Module.Finite.of_basis (polyDegLeBasis F (dA - M))
  let Φ : (polyDegLe F dA × polyDegLe F dA) →ₗ[F] polyDegLe F D :=
    { toFun := fun p =>
        ⟨p.1.1 * q1 + p.2.1 * q2, by
          rw [mem_polyDegLe]
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add p.1.2 (le_max_left _ _))
          · exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add p.2.2 (le_max_right _ _))⟩
      map_add' := fun p1 p2 => Subtype.ext (by simp [add_mul]; ring)
      map_smul' := fun r p => Subtype.ext (by simp [smul_add, smul_mul_assoc]) }
  have hfin_dom : Module.finrank F (polyDegLe F dA × polyDegLe F dA) = 2 * dA + 2 := by
    rw [Module.finrank_prod, finrank_polyDegLe]; omega
  have hfin_cod : Module.finrank F (polyDegLe F D) = D + 1 := finrank_polyDegLe F D
  have hker_dvd : ∀ p ∈ LinearMap.ker Φ, q2 ∣ p.1.1 := by
    intro ⟨⟨a, _⟩, ⟨b, _⟩⟩ hker
    have hab : a * q1 + b * q2 = 0 := congrArg Subtype.val hker
    have h1 : a * q1 = q2 * (-b) := by
      have := eq_neg_of_add_eq_zero_left hab; rw [this]; ring
    exact hcop.symm.dvd_of_dvd_mul_right ⟨-b, h1⟩
  have hker_deg : ∀ p ∈ LinearMap.ker Φ, p.1.1 ≠ 0 → (p.1.1 / q2).natDegree + M ≤ dA := by
    intro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hker ha0
    have hab : a * q1 + b * q2 = 0 := congrArg Subtype.val hker
    have hdvd : q2 ∣ a := hker_dvd ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hker
    have hc_eq : (a / q2) * q2 = a := poly_div_mul_cancel hdvd
    have hc0 : a / q2 ≠ 0 := by
      intro h0
      apply ha0
      change a = 0
      rw [← hc_eq, h0, zero_mul]
    have hcb : (a / q2) * q1 = -b := by
      have h2 : ((a / q2) * q1 + b) * q2 = 0 := by
        calc ((a / q2) * q1 + b) * q2
            = ((a / q2) * q2) * q1 + b * q2 := by ring
          _ = a * q1 + b * q2 := by rw [hc_eq]
          _ = 0 := hab
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact eq_neg_of_add_eq_zero_left h3
      · exact absurd h3 hq2
    have hdeg2 : (a / q2).natDegree + q2.natDegree ≤ dA := by
      rw [← Polynomial.natDegree_mul hc0 hq2, hc_eq]; exact ha
    have hdeg1 : (a / q2).natDegree + q1.natDegree ≤ dA := by
      rw [← Polynomial.natDegree_mul hc0 hq1, hcb, Polynomial.natDegree_neg]; exact hb
    dsimp only [M]
    rcases max_choice q1.natDegree q2.natDegree with h | h <;> rw [h]
    · exact hdeg1
    · exact hdeg2
  have hker_le : Module.finrank F (LinearMap.ker Φ) ≤ dA + 1 - M := by
    by_cases hle : M ≤ dA
    · let ψ : LinearMap.ker Φ →ₗ[F] polyDegLe F (dA - M) :=
        { toFun := fun x =>
            ⟨x.1.1.1 / q2, by
              rw [mem_polyDegLe]
              by_cases ha0 : x.1.1.1 = 0
              · simp [ha0]
              · have := hker_deg x.1 x.2 ha0; omega⟩
          map_add' := fun x1 x2 => by
            apply Subtype.ext
            change (x1.1.1.1 + x2.1.1.1) / q2 = x1.1.1.1 / q2 + x2.1.1.1 / q2
            have hd1 := hker_dvd x1.1 x1.2
            have hd2 := hker_dvd x2.1 x2.2
            apply mul_right_cancel₀ hq2
            rw [poly_div_mul_cancel (dvd_add hd1 hd2), add_mul,
              poly_div_mul_cancel hd1, poly_div_mul_cancel hd2]
          map_smul' := fun r x => by
            apply Subtype.ext
            change (r • x.1.1.1) / q2 = r • (x.1.1.1 / q2)
            have hd := hker_dvd x.1 x.2
            have hdr : q2 ∣ r • x.1.1.1 := by
              rw [Polynomial.smul_eq_C_mul]; exact dvd_mul_of_dvd_right hd _
            apply mul_right_cancel₀ hq2
            rw [poly_div_mul_cancel hdr, smul_mul_assoc, poly_div_mul_cancel hd] }
      have hψ_inj : Function.Injective ψ := by
        intro ⟨⟨⟨a1, _⟩, ⟨b1, _⟩⟩, h1⟩ ⟨⟨⟨a2, _⟩, ⟨b2, _⟩⟩, h2⟩ heq
        have hdiv : a1 / q2 = a2 / q2 := congrArg Subtype.val heq
        have hab1 : a1 * q1 + b1 * q2 = 0 := congrArg Subtype.val h1
        have hab2 : a2 * q1 + b2 * q2 = 0 := congrArg Subtype.val h2
        have hd1 : q2 ∣ a1 := hker_dvd _ h1
        have hd2 : q2 ∣ a2 := hker_dvd _ h2
        have ha : a1 = a2 := by
          rw [← poly_div_mul_cancel hd1, ← poly_div_mul_cancel hd2, hdiv]
        have hb : b1 = b2 := by
          apply mul_right_cancel₀ hq2
          rw [ha] at hab1
          have h1 : b1 * q2 = -(a2 * q1) := eq_neg_of_add_eq_zero_right hab1
          have h2 : b2 * q2 = -(a2 * q1) := eq_neg_of_add_eq_zero_right hab2
          rw [h1, h2]
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> assumption
      have hfin : Module.finrank F (LinearMap.ker Φ) ≤ Module.finrank F (polyDegLe F (dA - M)) :=
        LinearMap.finrank_le_finrank_of_injective hψ_inj
      rw [finrank_polyDegLe] at hfin
      omega
    · have hker_bot : LinearMap.ker Φ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hker
        have hab : a * q1 + b * q2 = 0 := congrArg Subtype.val hker
        have ha0 : a = 0 := by
          by_contra ha_ne
          have := hker_deg ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hker ha_ne
          omega
        have hb0 : b = 0 := by
          rw [ha0, zero_mul, zero_add] at hab
          exact (mul_eq_zero.mp hab).resolve_right hq2
        apply Prod.ext <;> apply Subtype.ext <;> assumption
      rw [hker_bot, finrank_bot]
      omega
  have hrange : LinearMap.range Φ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hnull := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hfin_dom] at hnull
    have hle_cod : Module.finrank F (LinearMap.range Φ) ≤ D + 1 := by
      rw [← hfin_cod]; exact Submodule.finrank_le _
    omega
  intro f hf
  have hmem : (⟨f, hf⟩ : polyDegLe F D) ∈ LinearMap.range Φ := by rw [hrange]; trivial
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hfab⟩ := hmem
  exact ⟨a, b, ha, hb, congrArg Subtype.val hfab⟩

/-- **Theorem 5 (Characteristic-Free Univariate Polynomial Obstruction for `(p₁, 2, 2)`):**
Over any field `F` and any `p1 ≥ 1`, no univariate polynomial pair `A(t)` of degree
`dA = 2 * p1 - 1` and `B(t)` of degree `dB ≤ 2 * p1` satisfies
`targetSubspace F p1 2 2 ≤ span (range (polyProductCoeff A B))`. -/
theorem theorem_5_poly_obstruction {p1 dA dB : ℕ}
    (hp1 : 1 ≤ p1) (hdA : dA = 2 * p1 - 1) (hdB : dB ≤ 2 * p1)
    (A : Fin (dA + 1) → Matrix (Fin p1) (Fin 2) F)
    (B : Fin (dB + 1) → Matrix (Fin 2) (Fin 2) F) :
    ¬ (targetSubspace F p1 2 2 ≤ Submodule.span F (Set.range (polyProductCoeff A B))) := by
  classical
  intro hW
  have hspanA : Submodule.span F (Set.range A) = ⊤ := span_A_eq_top_of_poly (by omega) A B hW
  have hspanB : Submodule.span F (Set.range B) = ⊤ := span_B_eq_top_of_poly (by omega) A B hW
  -- `A` is a basis of `Matrix (Fin p1) (Fin 2) F` because `dA + 1 = 2 * p1 = finrank`.
  have hfin_mat : Module.finrank F (Matrix (Fin p1) (Fin 2) F) = dA + 1 := by
    rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self]; omega
  have hliA : LinearIndependent F A := by
    let φ : (Fin (dA + 1) → F) →ₗ[F] Matrix (Fin p1) (Fin 2) F := Fintype.linearCombination F A
    have hrange : LinearMap.range φ = ⊤ := by
      rw [Fintype.range_linearCombination, hspanA]
    have hker_zero : Module.finrank F (LinearMap.ker φ) = 0 := by
      have hnull := LinearMap.finrank_range_add_finrank_ker φ
      rw [hrange, finrank_top, hfin_mat, Module.finrank_pi_fintype,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hnull
      simp only [smul_eq_mul, Module.finrank_self, mul_one] at hnull
      omega
    have hker_bot : LinearMap.ker φ = ⊥ :=
      Submodule.finrank_eq_zero.mp hker_zero
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem : c ∈ LinearMap.ker φ := by
      simpa [φ, Fintype.linearCombination_apply] using hc
    rw [hker_bot, Submodule.mem_bot] at hmem
    intro i; exact congrFun hmem i
  let bA : Module.Basis (Fin (dA + 1)) F (Matrix (Fin p1) (Fin 2) F) :=
    Module.Basis.mk hliA (by rw [hspanA])
  -- Dual matrices `W_i ∈ Matrix (Fin 2) (Fin p1) F` defined by `W_i v u = bA.repr (single u v 1) i`.
  let W : Fin (dA + 1) → Matrix (Fin 2) (Fin p1) F :=
    fun i => Matrix.of fun v u => bA.repr (Matrix.single u v 1) i
  have hliW : LinearIndependent F W := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsingle : ∀ (u : Fin p1) (v : Fin 2), ∑ k : Fin (dA + 1), c k * bA.repr (Matrix.single u v 1) k = 0 := by
      intro u v
      have h := congrFun (congrFun hc v) u
      simpa [W, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h
    have hall : ∀ M : Matrix (Fin p1) (Fin 2) F, ∑ k : Fin (dA + 1), c k * bA.repr M k = 0 := by
      intro M
      conv_lhs => rw [matrix_eq_sum_single M]
      have hrepr : ∀ k : Fin (dA + 1),
          bA.repr (∑ u : Fin p1, ∑ v : Fin 2, M u v • Matrix.single u v (1 : F)) k =
            ∑ u : Fin p1, ∑ v : Fin 2, M u v * bA.repr (Matrix.single u v (1 : F)) k := by
        intro k
        change bA.coord k (∑ u : Fin p1, ∑ v : Fin 2, M u v • Matrix.single u v (1 : F)) = _
        simp only [map_sum, map_smul, smul_eq_mul]
        rfl
      simp_rw [hrepr, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun v _ => ?_
      have : ∑ k : Fin (dA + 1), c k * (M u v * bA.repr (Matrix.single u v 1) k) =
          M u v * ∑ k : Fin (dA + 1), c k * bA.repr (Matrix.single u v 1) k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, hsingle u v, mul_zero]
    have hi := hall (A i)
    have hAi : bA.repr (A i) = Finsupp.single i 1 := by
      have : A i = bA i := by simp [bA]
      rw [this, bA.repr_self]
    rw [hAi] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro k _ hki; simp [hki]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- For each `u : Fin p1`, extract `lam u : Fin (dA + dB + 1) → F` realizing `targetTensor u 0`.
  have hex_lam : ∀ u : Fin p1, ∃ lam : Fin (dA + dB + 1) → F,
      (∀ (i : Fin (dA + 1)) (v : Fin 2),
        ∑ j : Fin (dB + 1), lam ⟨i.1 + j.1, by omega⟩ * B j v 1 = 0) ∧
      (∀ (i : Fin (dA + 1)) (v : Fin 2),
        ∑ j : Fin (dB + 1), lam ⟨i.1 + j.1, by omega⟩ * B j v 0 = W i v u) := by
    intro u
    have hT : targetTensor (F := F) u (0 : Fin 2) ∈ Submodule.span F (Set.range (polyProductCoeff A B)) :=
      hW (Submodule.subset_span ⟨(u, 0), rfl⟩)
    rw [Submodule.mem_span_range_iff_exists_fun] at hT
    obtain ⟨lam, hlam⟩ := hT
    rw [sum_smul_polyProductCoeff] at hlam
    refine ⟨lam, ?_, ?_⟩
    · intro i v
      have hslice : ∑ k : Fin (dA + 1),
          (∑ j : Fin (dB + 1), lam ⟨k.1 + j.1, by omega⟩ * B j v 1) • A k = 0 := by
        ext u' v'
        have h := congrFun (congrFun hlam (u', v')) (v, 1)
        simp only [targetTensor, Matrix.of_apply, Matrix.sum_apply, workerTensor,
          Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h ⊢
        have h01 : ¬ ((1 : Fin 2) = 0) := by decide
        simp only [h01, and_false, false_and, ↓reduceIte] at h
        rw [← h]
        refine Finset.sum_congr rfl fun k _ => by ring
      exact Fintype.linearIndependent_iff.mp hliA _ hslice i
    · intro i v
      have hslice : ∑ k : Fin (dA + 1),
          (∑ j : Fin (dB + 1), lam ⟨k.1 + j.1, by omega⟩ * B j v 0 - W k v u) • A k = 0 := by
        ext u' v'
        have h := congrFun (congrFun hlam (u', v')) (v, 0)
        simp only [targetTensor, Matrix.of_apply, Matrix.sum_apply, workerTensor,
          Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h ⊢
        have hsingle : Matrix.single u v (1 : F) = ∑ k : Fin (dA + 1), W k v u • A k := by
          have hb := (bA.sum_repr (Matrix.single u v (1 : F))).symm
          simpa [W, bA] using hb
        have hsingle_uv : (Matrix.single u v (1 : F)) u' v' =
            ∑ k : Fin (dA + 1), W k v u * A k u' v' := by
          have := congrFun (congrFun hsingle u') v'
          simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using this
        have hRHS : (if u' = u ∧ (0 : Fin 2) = 0 ∧ v' = v then (1 : F) else 0) =
            (Matrix.single u v (1 : F)) u' v' := by
          by_cases hu' : u = u' <;> by_cases hv' : v = v'
          · subst hu'; subst hv'; simp [Matrix.single_apply]
          · subst hu'; simp [Matrix.single_apply, hv', Ne.symm hv']
          · subst hv'; simp [Matrix.single_apply, hu', Ne.symm hu']
          · simp [Matrix.single_apply, hu', hv', Ne.symm hu']
        simp only [true_and] at h
        have hRHS' : (if u' = u ∧ v' = v then (1 : F) else 0) =
            (Matrix.single u v (1 : F)) u' v' := by
          simpa using hRHS
        rw [hRHS', hsingle_uv] at h
        have hsub : ∑ k : Fin (dA + 1),
            (A k u' v' * ∑ j : Fin (dB + 1), lam ⟨k.1 + j.1, by omega⟩ * B j v 0 -
              W k v u * A k u' v') = 0 := by
          rw [Finset.sum_sub_distrib, h, sub_self]
        rw [← hsub]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hdiff := Fintype.linearIndependent_iff.mp hliA _ hslice i
      exact sub_eq_zero.mp hdiff
  choose lam hlam_q hlam_p using hex_lam
  -- Form the two polynomials `q1, q2` of the second column of `B(t)`.
  let q1 : F[X] := ∑ j : Fin (dB + 1), C (B j 0 1) * X ^ j.1
  let q2 : F[X] := ∑ j : Fin (dB + 1), C (B j 1 1) * X ^ j.1
  have hq1_coeff : ∀ j : Fin (dB + 1), q1.coeff j.1 = B j 0 1 := by
    intro j
    rw [poly_coeff_sum]
    rw [Finset.sum_eq_single j]
    · simp [Polynomial.coeff_X_pow]
    · intro k _ hkj; have : j.1 ≠ k.1 := fun h => hkj (Fin.ext h.symm); simp [Polynomial.coeff_X_pow, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hq2_coeff : ∀ j : Fin (dB + 1), q2.coeff j.1 = B j 1 1 := by
    intro j
    rw [poly_coeff_sum]
    rw [Finset.sum_eq_single j]
    · simp [Polynomial.coeff_X_pow]
    · intro k _ hkj; have : j.1 ≠ k.1 := fun h => hkj (Fin.ext h.symm); simp [Polynomial.coeff_X_pow, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hq1_deg : q1.natDegree ≤ dB := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j _ => ?_⟩
    dsimp only [Function.comp_apply]
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    simp; omega
  have hq2_deg : q2.natDegree ≤ dB := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j _ => ?_⟩
    dsimp only [Function.comp_apply]
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    simp; omega
  -- `q1` and `q2` are linearly independent over `F` because `B` spans `Matrix (Fin 2) (Fin 2) F`.
  have hq_li : ∀ α β : F, C α * q1 + C β * q2 = 0 → α = 0 ∧ β = 0 := by
    intro α β hcomb
    have hkill : ∀ j : Fin (dB + 1), α * B j 0 1 + β * B j 1 1 = 0 := by
      intro j
      have hc := congrArg (fun p : F[X] => p.coeff j.1) hcomb
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_zero,
        hq1_coeff j, hq2_coeff j] at hc
      exact hc
    let φ : Matrix (Fin 2) (Fin 2) F →ₗ[F] F :=
      { toFun := fun M => α * M 0 1 + β * M 1 1
        map_add' := fun M1 M2 => by simp; ring
        map_smul' := fun r M => by simp; ring }
    have hφ_top : ∀ M : Matrix (Fin 2) (Fin 2) F, φ M = 0 := by
      intro M
      have hM : M ∈ Submodule.span F (Set.range B) := by rw [hspanB]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hM
      obtain ⟨c, rfl⟩ := hM
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_eq_zero fun j _ => ?_
      change c j * (α * B j 0 1 + β * B j 1 1) = 0
      rw [hkill j, mul_zero]
    have hα := hφ_top (Matrix.single 0 1 1)
    have hβ := hφ_top (Matrix.single 1 1 1)
    simp [φ] at hα hβ
    exact ⟨hα, hβ⟩
  have hq1_ne : q1 ≠ 0 := by
    intro h0
    exact one_ne_zero (hq_li 1 0 (by simp [h0])).1
  have hq2_ne : q2 ≠ 0 := by
    intro h0
    exact one_ne_zero (hq_li 0 1 (by simp [h0])).2
  -- Factor out `g := gcd q1 q2`.
  let g : F[X] := EuclideanDomain.gcd q1 q2
  have hg_dvd1 : g ∣ q1 := EuclideanDomain.gcd_dvd_left q1 q2
  have hg_dvd2 : g ∣ q2 := EuclideanDomain.gcd_dvd_right q1 q2
  have hg_ne : g ≠ 0 := fun h0 => hq1_ne (by rw [h0] at hg_dvd1; exact zero_dvd_iff.mp hg_dvd1)
  let q1b : F[X] := q1 / g
  let q2b : F[X] := q2 / g
  have hq1_fac : g * q1b = q1 := by rw [mul_comm]; exact poly_div_mul_cancel hg_dvd1
  have hq2_fac : g * q2b = q2 := by rw [mul_comm]; exact poly_div_mul_cancel hg_dvd2
  have hq1b_ne : q1b ≠ 0 := fun h0 => hq1_ne (by rw [← hq1_fac, h0, mul_zero])
  have hq2b_ne : q2b ≠ 0 := fun h0 => hq2_ne (by rw [← hq2_fac, h0, mul_zero])
  have hcop : IsCoprime q1b q2b := by
    refine ⟨EuclideanDomain.gcdA q1 q2, EuclideanDomain.gcdB q1 q2, ?_⟩
    have hbez : g = q1 * EuclideanDomain.gcdA q1 q2 + q2 * EuclideanDomain.gcdB q1 q2 :=
      EuclideanDomain.gcd_eq_gcd_ab q1 q2
    apply mul_left_cancel₀ hg_ne
    calc g * (EuclideanDomain.gcdA q1 q2 * q1b + EuclideanDomain.gcdB q1 q2 * q2b)
        = (g * q1b) * EuclideanDomain.gcdA q1 q2 + (g * q2b) * EuclideanDomain.gcdB q1 q2 := by ring
      _ = q1 * EuclideanDomain.gcdA q1 q2 + q2 * EuclideanDomain.gcdB q1 q2 := by rw [hq1_fac, hq2_fac]
      _ = g := hbez.symm
      _ = g * 1 := (mul_one g).symm
  -- At least one of `q1b, q2b` has `natDegree ≥ 1`.
  have hM_pos : 1 ≤ max q1b.natDegree q2b.natDegree := by
    by_contra hlt
    have h01 : q1b.natDegree = 0 := by omega
    have h02 : q2b.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h01] at hq1_fac
    rw [Polynomial.eq_C_of_natDegree_eq_zero h02] at hq2_fac
    have hcomb : C (q2b.coeff 0) * q1 + C (-q1b.coeff 0) * q2 = 0 := by
      rw [← hq1_fac, ← hq2_fac]; simp [map_neg]; ring
    have ⟨hc2, _⟩ := hq_li (q2b.coeff 0) (-q1b.coeff 0) hcomb
    have hq2b_zero : q2b = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h02, hc2, map_zero]
    exact hq2b_ne hq2b_zero
  -- Degree bounds: `g.natDegree + M ≤ dB`, so `g.natDegree ≤ dA`, `M ≤ dA + 1`, `dB ≤ dA + M`.
  have hdeg1 : g.natDegree + q1b.natDegree ≤ dB := by
    rw [← Polynomial.natDegree_mul hg_ne hq1b_ne, hq1_fac]; exact hq1_deg
  have hdeg2 : g.natDegree + q2b.natDegree ≤ dB := by
    rw [← Polynomial.natDegree_mul hg_ne hq2b_ne, hq2_fac]; exact hq2_deg
  set M := max q1b.natDegree q2b.natDegree
  have hgM_le : g.natDegree + M ≤ dB := by
    dsimp only [M]; rcases max_choice q1b.natDegree q2b.natDegree with h | h <;> rw [h]
    · exact hdeg1
    · exact hdeg2
  have hg_le_dA : g.natDegree ≤ dA := by omega
  have hM_le : M ≤ dA + 1 := by omega
  have hdB_le_D : dB ≤ dA + M := by omega
  -- For each `u : Fin p1`, define the linear functional `Λ u : F[X] →ₗ[F] F`.
  let Λ : Fin p1 → F[X] →ₗ[F] F := fun u =>
    { toFun := fun f => ∑ k : Fin (dA + dB + 1), lam u k * f.coeff k.1
      map_add' := fun f1 f2 => by
        simp only [Polynomial.coeff_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }
  have hpoly_expand : ∀ (f : F[X]), f.natDegree ≤ dA →
      f = ∑ i : Fin (dA + 1), C (f.coeff i.1) * X ^ i.1 := by
    intro f hf
    ext k
    rw [poly_coeff_sum]
    by_cases hk : k < dA + 1
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp [Polynomial.coeff_X_pow]
      · intro i _ hik; have : k ≠ i.1 := fun h => hik (Fin.ext h.symm); simp [Polynomial.coeff_X_pow, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · intro i _
        have hki : k ≠ i.1 := by omega
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hki]
  have hΛ_monom : ∀ (u : Fin p1) (c : F) (m : ℕ) (hm : m < dA + dB + 1),
      Λ u (C c * X ^ m) = lam u ⟨m, hm⟩ * c := by
    intro u c m hm
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro k _ hk; have : k.1 ≠ m := fun h => hk (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- `Λ u` vanishes on `a * q1` and `b * q2` for all `a, b` of degree `≤ dA`.
  have hΛ_aq1 : ∀ (u : Fin p1) (a : F[X]), a.natDegree ≤ dA → Λ u (a * q1) = 0 := by
    intro u a ha
    have hmul : a * q1 = ∑ i : Fin (dA + 1), ∑ j : Fin (dB + 1),
        C (a.coeff i.1 * B j 0 1) * X ^ (i.1 + j.1) := by
      conv_lhs => rw [hpoly_expand a ha]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [q1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, pow_add]; ring
    rw [hmul, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    have hinner : ∑ j : Fin (dB + 1), Λ u (C (a.coeff i.1 * B j 0 1) * X ^ (i.1 + j.1)) =
        a.coeff i.1 * ∑ j : Fin (dB + 1), lam u ⟨i.1 + j.1, by omega⟩ * B j 0 1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hΛ_monom u _ _ (by omega)]; ring
    rw [hinner, hlam_q u i 0, mul_zero]
  have hΛ_bq2 : ∀ (u : Fin p1) (b : F[X]), b.natDegree ≤ dA → Λ u (b * q2) = 0 := by
    intro u b hb
    have hmul : b * q2 = ∑ i : Fin (dA + 1), ∑ j : Fin (dB + 1),
        C (b.coeff i.1 * B j 1 1) * X ^ (i.1 + j.1) := by
      conv_lhs => rw [hpoly_expand b hb]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [q2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, pow_add]; ring
    rw [hmul, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    have hinner : ∑ j : Fin (dB + 1), Λ u (C (b.coeff i.1 * B j 1 1) * X ^ (i.1 + j.1)) =
        b.coeff i.1 * ∑ j : Fin (dB + 1), lam u ⟨i.1 + j.1, by omega⟩ * B j 1 1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hΛ_monom u _ _ (by omega)]; ring
    rw [hinner, hlam_q u i 1, mul_zero]
  -- By `sylvester_surjective`, `Λ u (X^j * g) = 0` for every `j : Fin (dB + 1)`.
  have hΛ_Xg : ∀ (u : Fin p1) (j : Fin (dB + 1)),
      ∑ r : Fin (dA + 1), g.coeff r.1 * lam u ⟨r.1 + j.1, by omega⟩ = 0 := by
    intro u j
    have hj_deg : (X ^ j.1 : F[X]).natDegree ≤ dA + M := by
      simp; omega
    obtain ⟨a, b, ha, hb, hab⟩ := sylvester_surjective hq1b_ne hq2b_ne hcop hM_le (X ^ j.1) hj_deg
    have hXg : X ^ j.1 * g = a * q1 + b * q2 := by
      calc X ^ j.1 * g = (a * q1b + b * q2b) * g := by rw [hab]
        _ = a * (g * q1b) + b * (g * q2b) := by ring
        _ = a * q1 + b * q2 := by rw [hq1_fac, hq2_fac]
    have hzero : Λ u (X ^ j.1 * g) = 0 := by
      rw [hXg, map_add, hΛ_aq1 u a ha, hΛ_bq2 u b hb, add_zero]
    have hXg_sum : X ^ j.1 * g = ∑ r : Fin (dA + 1), C (g.coeff r.1) * X ^ (r.1 + j.1) := by
      conv_lhs => rw [hpoly_expand g hg_le_dA]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_add]; ring
    rw [hXg_sum, map_sum] at hzero
    rw [← hzero]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hΛ_monom u _ _ (by omega)]; ring
  -- Therefore `∑ r, g.coeff r • W r = 0`, contradicting linear independence of `W`.
  have hrelW : ∑ r : Fin (dA + 1), g.coeff r.1 • W r = 0 := by
    ext v u
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    calc ∑ r : Fin (dA + 1), g.coeff r.1 * W r v u
        = ∑ r : Fin (dA + 1), g.coeff r.1 *
            (∑ j : Fin (dB + 1), lam u ⟨r.1 + j.1, by omega⟩ * B j v 0) := by
          refine Finset.sum_congr rfl fun r _ => by rw [hlam_p u r v]
      _ = ∑ j : Fin (dB + 1),
            (∑ r : Fin (dA + 1), g.coeff r.1 * lam u ⟨r.1 + j.1, by omega⟩) * B j v 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = 0 := by
          refine Finset.sum_eq_zero fun j _ => by rw [hΛ_Xg u j, zero_mul]
  have hg_coeff_zero : ∀ r : Fin (dA + 1), g.coeff r.1 = 0 :=
    Fintype.linearIndependent_iff.mp hliW _ hrelW
  apply hg_ne
  ext k
  by_cases hk : k < dA + 1
  · exact hg_coeff_zero ⟨k, hk⟩
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Transpose symmetry for univariate polynomial schemes: swapping `(A, B)` to `(Bᵀ, Aᵀ)`
preserves `targetSubspace ≤ span (range (polyProductCoeff A B))`. -/
lemma poly_transpose {p1 p2 p3 dA dB : ℕ}
    (A : Fin (dA + 1) → Matrix (Fin p1) (Fin p2) F)
    (B : Fin (dB + 1) → Matrix (Fin p2) (Fin p3) F)
    (hW : targetSubspace F p1 p2 p3 ≤ Submodule.span F (Set.range (polyProductCoeff A B))) :
    targetSubspace F p3 p2 p1 ≤
      Submodule.span F (Set.range (polyProductCoeff (fun j => (B j).transpose) (fun i => (A i).transpose))) := by
  intro T hT
  let τ : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) F →ₗ[F]
      Matrix (Fin p3 × Fin p2) (Fin p2 × Fin p1) F :=
    { toFun := fun M => Matrix.of fun ⟨w, v'⟩ ⟨v, u⟩ => M (u, v) (v', w)
      map_add' := fun _ _ => by ext ⟨w, v'⟩ ⟨v, u⟩; rfl
      map_smul' := fun _ _ => by ext ⟨w, v'⟩ ⟨v, u⟩; rfl }
  have hτ_coeff : ∀ k : Fin (dB + dA + 1),
      τ (polyProductCoeff A B ⟨k.1, by omega⟩) =
        polyProductCoeff (fun j => (B j).transpose) (fun i => (A i).transpose) k := by
    intro k
    ext ⟨w, v'⟩ ⟨v, u⟩
    simp only [τ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      polyProductCoeff, Matrix.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hcomm : (i.1 + j.1 = k.1) ↔ (j.1 + i.1 = k.1) := by omega
    by_cases hij : i.1 + j.1 = k.1
    · have hji : j.1 + i.1 = k.1 := hcomm.mp hij
      simp [hij, hji, workerTensor, Matrix.transpose_apply, mul_comm]
    · have hji : ¬ (j.1 + i.1 = k.1) := fun h => hij (hcomm.mpr h)
      simp [hij, hji]
  refine Submodule.span_induction ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _)
    (fun _ _ _ => Submodule.smul_mem _ _) hT
  rintro _ ⟨⟨w, u⟩, rfl⟩
  have hTuw : targetTensor (F := F) u w ∈ Submodule.span F (Set.range (polyProductCoeff A B)) :=
    hW (Submodule.subset_span ⟨(u, w), rfl⟩)
  rw [Submodule.mem_span_range_iff_exists_fun] at hTuw ⊢
  obtain ⟨c, hc⟩ := hTuw
  refine ⟨fun k => c ⟨k.1, by omega⟩, ?_⟩
  have hτT : τ (targetTensor (F := F) u w) = targetTensor (F := F) w u := by
    ext ⟨w', v'⟩ ⟨v, u'⟩
    simp only [τ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, targetTensor]
    by_cases h1 : w' = w <;> by_cases h2 : v' = v <;> by_cases h3 : u' = u <;>
      simp [h1, h2, h3, eq_comm]
  dsimp only
  rw [← hτT, ← hc, map_sum]
  let e : Fin (dA + dB + 1) ≃ Fin (dB + dA + 1) := finCongr (by omega)
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, ← hτ_coeff k]
  rfl

/-- **Corollary 2(a) (Boundary degree splits `(2p₁-1, 2p₁)` and `(2,2,3)` at `(6,5)`):** -/
theorem cor_2a_poly_boundary {p1 : ℕ} (hp1 : 2 ≤ p1)
    (A : Fin ((2 * p1 - 1) + 1) → Matrix (Fin p1) (Fin 2) F)
    (B : Fin (2 * p1 + 1) → Matrix (Fin 2) (Fin 2) F) :
    ¬ (targetSubspace F p1 2 2 ≤ Submodule.span F (Set.range (polyProductCoeff A B))) :=
  theorem_5_poly_obstruction (F := F) (p1 := p1) (dA := 2 * p1 - 1) (dB := 2 * p1)
    (by omega) rfl (le_refl _) A B

theorem cor_2a_poly_223_6_5
    (A : Fin 7 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin 6 → Matrix (Fin 2) (Fin 3) F) :
    ¬ (targetSubspace F 2 2 3 ≤ Submodule.span F (Set.range (polyProductCoeff A B))) := by
  intro hW
  have htr := poly_transpose A B hW
  exact theorem_5_poly_obstruction (F := F) (p1 := 3) (dA := 5) (dB := 6)
    (by omega) rfl (by omega) (fun j => (B j).transpose) (fun i => (A i).transpose) htr

/-- **Corollary 2(b) (Non-degenerate univariate polynomial codes for `(2,2,2)`):**
Over any field `F`, any univariate polynomial pair `(A, B)` of degrees `(dA, dB)` whose
product coefficients span `targetSubspace F 2 2 2` satisfies `dA + dB + 1 ≥ 9`. -/
theorem cor_2b_poly_222_nondegenerate {dA dB : ℕ}
    (A : Fin (dA + 1) → Matrix (Fin 2) (Fin 2) F)
    (B : Fin (dB + 1) → Matrix (Fin 2) (Fin 2) F)
    (hW : targetSubspace F 2 2 2 ≤ Submodule.span F (Set.range (polyProductCoeff A B))) :
    9 ≤ dA + dB + 1 := by
  classical
  have hspanA := span_A_eq_top_of_poly (by omega) A B hW
  have hspanB := span_B_eq_top_of_poly (by omega) A B hW
  have h4_le_dA : 4 ≤ dA + 1 := by
    have h1 : Module.finrank F (Matrix (Fin 2) (Fin 2) F) = 4 := by
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
    have h2 : Module.finrank F (Submodule.span F (Set.range A)) ≤ dA + 1 := by
      refine (finrank_span_le_card (Set.range A)).trans ?_
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    rw [hspanA, finrank_top, h1] at h2
    exact h2
  have h4_le_dB : 4 ≤ dB + 1 := by
    have h1 : Module.finrank F (Matrix (Fin 2) (Fin 2) F) = 4 := by
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
    have h2 : Module.finrank F (Submodule.span F (Set.range B)) ≤ dB + 1 := by
      refine (finrank_span_le_card (Set.range B)).trans ?_
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    rw [hspanB, finrank_top, h1] at h2
    exact h2
  by_contra hlt
  have hle8 : dA + dB + 1 ≤ 8 := by omega
  have hcases : (dA = 3 ∧ dB ≤ 4) ∨ (dB = 3 ∧ dA ≤ 4) := by omega
  rcases hcases with ⟨rfl, hdB⟩ | ⟨rfl, hdA⟩
  · exact theorem_5_poly_obstruction (F := F) (p1 := 2) (dA := 3) (dB := dB)
      (by omega) rfl hdB A B hW
  · have htr := poly_transpose A B hW
    exact theorem_5_poly_obstruction (F := F) (p1 := 2) (dA := 3) (dB := dA)
      (by omega) rfl hdA (fun j => (B j).transpose) (fun i => (A i).transpose) htr

end PolyObstruction

end InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold
