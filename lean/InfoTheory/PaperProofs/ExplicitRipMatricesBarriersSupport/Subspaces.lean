import InfoTheory.PaperProofs.ExplicitRipMatricesBarriersSupport.LieKleinPolarity
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Universal 3-Space and Totally Isotropic 2-Space Bounds on `V'_T` (Lemma 1)

This module formalizes:
- Anisotropic homogeneous cubic forms `N : F_p^3 → F_p` (realized by the field norm
  `N_{F_{p^3}/F_p}`) and the Kümmerle–Mixon subset `V'_T = {(c, N(c) + t) : c ∈ F_p^3, t ∈ T}`.
- Elementary Bézout-type intersection bound (`≤ 6` points) between a bivariate cubic without
  `F_p`-linear factors and any nonzero bivariate quadratic/linear polynomial over `F_p`
  (all odd primes `p ≡ 3 (mod 4)`, including `p = 3`).
- Kümmerle–Mixon Lemma 7: every affine line in `F_p^4` meets `V'_T` in `≤ 3L` points and
  every affine plane conic meets `V'_T` in `≤ 6L` points.
- Lemma 1(a) (`subspace_three_bound`): for every subspace `W ⊆ F_p^6` with `dim W ≥ 3`,
  `|{u ∈ V'_T : q_u ∈ W^⊥}| ≤ 6L`.
- Lemma 1(b) (`totally_isotropic_two_bound`): for every totally isotropic 2-space
  `V ⊆ (F_p^6, L)`, every isotropic `q ∈ V^⊥` lies in `V`, and
  `|{u ∈ V'_T : q_u ∈ V^⊥}| ≤ 3L`.
-/

namespace InfoTheory.PaperProofs.ExplicitRipMatricesBarriers

open scoped BigOperators
open Polynomial
open Classical in
attribute [local instance] Classical.propDecidable

private lemma natDegree_C_mul_X_le {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    (C c * X).natDegree ≤ 1 := by
  simpa using natDegree_C_mul_X_pow_le c 1

section CubicNormAndVT

variable {p : ℕ}

/-- A homogeneous cubic form `N : F_p^3 → F_p` with no nonzero `F_p`-root (anisotropic),
such as the field norm `N_{F_{p^3}/F_p}` in an `F_p`-basis `{1, θ, θ^2}`. -/
structure AnisotropicCubic (p : ℕ) where
  c300 : ZMod p
  c030 : ZMod p
  c003 : ZMod p
  c210 : ZMod p
  c201 : ZMod p
  c120 : ZMod p
  c021 : ZMod p
  c102 : ZMod p
  c012 : ZMod p
  c111 : ZMod p
  anisotropic : ∀ x y z : ZMod p,
    c300 * x ^ 3 + c030 * y ^ 3 + c003 * z ^ 3 +
    c210 * x ^ 2 * y + c201 * x ^ 2 * z + c120 * x * y ^ 2 +
    c021 * y ^ 2 * z + c102 * x * z ^ 2 + c012 * y * z ^ 2 +
    c111 * x * y * z = 0 → x = 0 ∧ y = 0 ∧ z = 0

namespace AnisotropicCubic

/-- Evaluation of an anisotropic homogeneous cubic form on `(x, y, z) ∈ F_p^3`. -/
def eval (N : AnisotropicCubic p) (x y z : ZMod p) : ZMod p :=
  N.c300 * x ^ 3 + N.c030 * y ^ 3 + N.c003 * z ^ 3 +
  N.c210 * x ^ 2 * y + N.c201 * x ^ 2 * z + N.c120 * x * y ^ 2 +
  N.c021 * y ^ 2 * z + N.c102 * x * z ^ 2 + N.c012 * y * z ^ 2 +
  N.c111 * x * y * z

lemma eval_smul (N : AnisotropicCubic p) (t x y z : ZMod p) :
    N.eval (t * x) (t * y) (t * z) = t ^ 3 * N.eval x y z := by
  simp only [eval]; ring

lemma eval_eq_zero_iff (N : AnisotropicCubic p) (x y z : ZMod p) :
    N.eval x y z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  constructor
  · exact N.anisotropic x y z
  · rintro ⟨rfl, rfl, rfl⟩; simp [eval]

end AnisotropicCubic

/-- Existence of an anisotropic homogeneous cubic form over `F_p` (via the field norm
`N_{F_{p^3}/F_p}` on `GaloisField p 3`). -/
theorem exists_fieldNormCubic [Fact p.Prime] : Nonempty (AnisotropicCubic p) := by
  let K := GaloisField p 3
  letI : Fintype K := Fintype.ofFinite K
  have hfin : Module.finrank (ZMod p) K = 3 := by
    have hcard : Fintype.card K = p ^ 3 := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card p 3 (by norm_num)
    have hcard2 := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
    rw [ZMod.card, hcard] at hcard2
    exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hcard2.symm
  let b : Module.Basis (Fin 3) (ZMod p) K := Module.finBasisOfFinrankEq (ZMod p) K hfin
  let M : Fin 3 → Matrix (Fin 3) (Fin 3) (ZMod p) := fun k => Algebra.leftMulMatrix b (b k)
  let m0 := M 0; let m1 := M 1; let m2 := M 2
  let d3 (A B C : Matrix (Fin 3) (Fin 3) (ZMod p)) : ZMod p :=
    A 0 0 * B 1 1 * C 2 2 - A 0 0 * B 1 2 * C 2 1 -
    A 0 1 * B 1 0 * C 2 2 + A 0 1 * B 1 2 * C 2 0 +
    A 0 2 * B 1 0 * C 2 1 - A 0 2 * B 1 1 * C 2 0
  have hdet_eq : ∀ x y z : ZMod p,
      Matrix.det (x • m0 + y • m1 + z • m2) =
        d3 m0 m0 m0 * x ^ 3 + d3 m1 m1 m1 * y ^ 3 + d3 m2 m2 m2 * z ^ 3 +
        (d3 m0 m0 m1 + d3 m0 m1 m0 + d3 m1 m0 m0) * x ^ 2 * y +
        (d3 m0 m0 m2 + d3 m0 m2 m0 + d3 m2 m0 m0) * x ^ 2 * z +
        (d3 m0 m1 m1 + d3 m1 m0 m1 + d3 m1 m1 m0) * x * y ^ 2 +
        (d3 m1 m1 m2 + d3 m1 m2 m1 + d3 m2 m1 m1) * y ^ 2 * z +
        (d3 m0 m2 m2 + d3 m2 m0 m2 + d3 m2 m2 m0) * x * z ^ 2 +
        (d3 m1 m2 m2 + d3 m2 m1 m2 + d3 m2 m2 m1) * y * z ^ 2 +
        (d3 m0 m1 m2 + d3 m0 m2 m1 + d3 m1 m0 m2 + d3 m1 m2 m0 + d3 m2 m0 m1 + d3 m2 m1 m0) *
          x * y * z := by
    intro x y z
    rw [Matrix.det_fin_three]
    simp only [d3, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨⟨d3 m0 m0 m0, d3 m1 m1 m1, d3 m2 m2 m2,
    d3 m0 m0 m1 + d3 m0 m1 m0 + d3 m1 m0 m0,
    d3 m0 m0 m2 + d3 m0 m2 m0 + d3 m2 m0 m0,
    d3 m0 m1 m1 + d3 m1 m0 m1 + d3 m1 m1 m0,
    d3 m1 m1 m2 + d3 m1 m2 m1 + d3 m2 m1 m1,
    d3 m0 m2 m2 + d3 m2 m0 m2 + d3 m2 m2 m0,
    d3 m1 m2 m2 + d3 m2 m1 m2 + d3 m2 m2 m1,
    d3 m0 m1 m2 + d3 m0 m2 m1 + d3 m1 m0 m2 + d3 m1 m2 m0 + d3 m2 m0 m1 + d3 m2 m1 m0, ?_⟩⟩
  intro x y z hzero
  rw [← hdet_eq x y z] at hzero
  let α : K := x • b 0 + y • b 1 + z • b 2
  have hmat : Algebra.leftMulMatrix b α = x • m0 + y • m1 + z • m2 := by
    simp only [α, m0, m1, m2, M, map_add, map_smul]
  have hnorm : Algebra.norm (ZMod p) α = 0 := by
    rw [Algebra.norm_eq_matrix_det b α, hmat]
    exact hzero
  have hα0 : α = 0 := (Algebra.norm_eq_zero_iff (R := ZMod p) (S := K)).mp hnorm
  have hcomb : (∑ i : Fin 3, (![x, y, z] i) • b i) = 0 := by
    simpa [α, Fin.sum_univ_three] using hα0
  have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent ![x, y, z] hcomb
  exact ⟨hlin 0, hlin 1, hlin 2⟩

/-- The Kümmerle–Mixon field-norm vertex set `V'_T = {(x, y, z, N(x,y,z) + t) : t ∈ T}`
(eq. (7)). -/
def VPrimeT [NeZero p] (N : AnisotropicCubic p) (T : Finset (ZMod p)) : Finset (F4 p) :=
  Finset.univ.filter (fun u : F4 p => u 3 - N.eval (u 0) (u 1) (u 2) ∈ T)

/-- Exact cardinality `|V'_T| = |T| * p^3` (eq. (7)). -/
theorem card_VPrimeT [Fact p.Prime] (N : AnisotropicCubic p) (T : Finset (ZMod p)) :
    (VPrimeT N T).card = T.card * p ^ 3 := by
  let I := (Fin 3 → ZMod p) × T
  have hbij : (VPrimeT N T).card = Fintype.card I := by
    symm
    refine Finset.card_bij
      (fun x _ => ![x.1 0, x.1 1, x.1 2, N.eval (x.1 0) (x.1 1) (x.1 2) + x.2.1]) ?_ ?_ ?_
    · rintro ⟨c, ⟨t, ht⟩⟩ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [add_sub_cancel_left] using ht
    · rintro ⟨c₁, ⟨t₁, ht₁⟩⟩ _ ⟨c₂, ⟨t₂, ht₂⟩⟩ _ h
      have hc0 : c₁ 0 = c₂ 0 := by simpa using congrFun h 0
      have hc1 : c₁ 1 = c₂ 1 := by simpa using congrFun h 1
      have hc2 : c₁ 2 = c₂ 2 := by simpa using congrFun h 2
      have hc : c₁ = c₂ := by ext i; fin_cases i <;> assumption
      subst hc
      have h3 : N.eval (c₁ 0) (c₁ 1) (c₁ 2) + t₁ = N.eval (c₁ 0) (c₁ 1) (c₁ 2) + t₂ := by
        simpa using congrFun h 3
      have ht : t₁ = t₂ := add_left_cancel h3
      subst ht; rfl
    · intro u hu
      have ht : u 3 - N.eval (u 0) (u 1) (u 2) ∈ T := (Finset.mem_filter.mp hu).2
      refine ⟨(![u 0, u 1, u 2], ⟨u 3 - N.eval (u 0) (u 1) (u 2), ht⟩), Finset.mem_univ _, ?_⟩
      ext i; fin_cases i <;> simp
  rw [hbij]
  simp only [I, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_coe]
  ring

/-- Number of roots of a nonzero polynomial of degree `≤ d` over `ZMod p` is at most `d`. -/
lemma card_roots_le_natDegree [Fact p.Prime] {f : Polynomial (ZMod p)} (hf : f ≠ 0) :
    (Finset.univ.filter (fun x : ZMod p => f.eval x = 0)).card ≤ f.natDegree := by
  have hsub : (Finset.univ.filter (fun x : ZMod p => f.eval x = 0)).val ⊆ f.roots := by
    intro x hx
    have hx' : f.eval x = 0 := (Finset.mem_filter.mp hx).2
    exact (Polynomial.mem_roots hf).mpr hx'
  calc (Finset.univ.filter (fun x : ZMod p => f.eval x = 0)).card
      = (Finset.univ.filter (fun x : ZMod p => f.eval x = 0)).val.card := rfl
    _ ≤ f.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
    _ ≤ f.natDegree := Polynomial.card_roots' f

/-- Helper: if `f(x) = c₃ x^3 + c₂ x^2 + c₁ x + c₀` has a nonzero coefficient, it has `≤ 3` roots. -/
lemma card_cubic_roots_le_three [Fact p.Prime] (c3 c2 c1 c0 : ZMod p)
    (hne : c3 ≠ 0 ∨ c2 ≠ 0 ∨ c1 ≠ 0 ∨ c0 ≠ 0) :
    (Finset.univ.filter (fun x : ZMod p => c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 = 0)).card ≤ 3 := by
  let f : Polynomial (ZMod p) := C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0
  have hf_ne : f ≠ 0 := by
    intro h
    have h0 : f.coeff 0 = 0 := by rw [h]; simp
    have h1 : f.coeff 1 = 0 := by rw [h]; simp
    have h2 : f.coeff 2 = 0 := by rw [h]; simp
    have h3 : f.coeff 3 = 0 := by rw [h]; simp
    simp only [f, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    rcases hne with h' | h' | h' | h' <;> exact h' (by assumption)
  have hdeg : f.natDegree ≤ 3 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_X_le _).trans (by norm_num)))
    exact (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ 3)
      ((natDegree_C_mul_X_pow_le _ 2).trans (by norm_num)))
  have heval : ∀ x : ZMod p, f.eval x = c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 := by
    intro x; simp [f]
  simpa [heval] using (card_roots_le_natDegree hf_ne).trans hdeg

/-- Kümmerle–Mixon Lemma 7 (line part): every affine line in `F_p^4` meets `V'_T` in at most
`3 |T|` points. -/
theorem card_affine_line_inter_VPrimeT_le [Fact p.Prime] (N : AnisotropicCubic p)
    (T : Finset (ZMod p)) (u₀ d : F4 p) (hd : d ≠ 0) :
    (Finset.univ.filter (fun s : ZMod p => u₀ + s • d ∈ VPrimeT N T)).card ≤ 3 * T.card := by
  have hsub : Finset.univ.filter (fun s : ZMod p => u₀ + s • d ∈ VPrimeT N T) ⊆
      T.biUnion (fun t => Finset.univ.filter (fun s : ZMod p =>
        (u₀ + s • d) 3 - N.eval ((u₀ + s • d) 0) ((u₀ + s • d) 1) ((u₀ + s • d) 2) = t)) := by
    intro s hs
    have hs' : (u₀ + s • d) 3 - N.eval ((u₀ + s • d) 0) ((u₀ + s • d) 1) ((u₀ + s • d) 2) ∈ T :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2).2
    exact Finset.mem_biUnion.mpr ⟨_, hs', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  calc (Finset.univ.filter (fun s : ZMod p => u₀ + s • d ∈ VPrimeT N T)).card
      ≤ (T.biUnion _).card := Finset.card_le_card hsub
    _ ≤ ∑ t ∈ T, (Finset.univ.filter (fun s : ZMod p =>
          (u₀ + s • d) 3 - N.eval ((u₀ + s • d) 0) ((u₀ + s • d) 1) ((u₀ + s • d) 2) = t)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ T, 3 := by
        refine Finset.sum_le_sum fun t _ => ?_
        -- Expand as a cubic in `s`: leading coefficient is `-N.eval (d 0) (d 1) (d 2)`.
        by_cases hc : d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0
        · rcases hc with ⟨hd0, hd1, hd2⟩
          have hd3 : d 3 ≠ 0 := by
            intro h3; apply hd; ext i; fin_cases i <;> assumption
          have hle1 : (Finset.univ.filter (fun s : ZMod p =>
              (u₀ + s • d) 3 - N.eval ((u₀ + s • d) 0) ((u₀ + s • d) 1) ((u₀ + s • d) 2) = t)).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro s₁ hs₁ s₂ hs₂
            have h1 := (Finset.mem_filter.mp hs₁).2
            have h2 := (Finset.mem_filter.mp hs₂).2
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd0, hd1, hd2, mul_zero,
              add_zero] at h1 h2
            exact mul_right_cancel₀ hd3 (by linear_combination h1 - h2)
          omega
        · have hlead : N.eval (d 0) (d 1) (d 2) ≠ 0 := by
            intro h0; exact hc (N.anisotropic (d 0) (d 1) (d 2) h0)
          -- Expand `N(u₀ + s d) + t - (u₀ 3 + s d 3) = c3 s^3 + c2 s^2 + c1 s + c0` with `c3 = N(d) ≠ 0`.
          let x0 := u₀ 0; let y0 := u₀ 1; let z0 := u₀ 2
          let dx := d 0; let dy := d 1; let dz := d 2
          let c3 := N.eval dx dy dz
          let c2 := 3 * N.c300 * x0 * dx ^ 2 + 3 * N.c030 * y0 * dy ^ 2 + 3 * N.c003 * z0 * dz ^ 2 +
            N.c210 * (dx ^ 2 * y0 + 2 * x0 * dx * dy) +
            N.c201 * (dx ^ 2 * z0 + 2 * x0 * dx * dz) +
            N.c120 * (x0 * dy ^ 2 + 2 * dx * y0 * dy) +
            N.c021 * (dy ^ 2 * z0 + 2 * y0 * dy * dz) +
            N.c102 * (x0 * dz ^ 2 + 2 * dx * z0 * dz) +
            N.c012 * (y0 * dz ^ 2 + 2 * dy * z0 * dz) +
            N.c111 * (x0 * dy * dz + dx * y0 * dz + dx * dy * z0)
          let c1 := 3 * N.c300 * x0 ^ 2 * dx + 3 * N.c030 * y0 ^ 2 * dy + 3 * N.c003 * z0 ^ 2 * dz +
            N.c210 * (2 * x0 * dx * y0 + x0 ^ 2 * dy) +
            N.c201 * (2 * x0 * dx * z0 + x0 ^ 2 * dz) +
            N.c120 * (dx * y0 ^ 2 + 2 * x0 * y0 * dy) +
            N.c021 * (2 * y0 * dy * z0 + y0 ^ 2 * dz) +
            N.c102 * (dx * z0 ^ 2 + 2 * x0 * z0 * dz) +
            N.c012 * (dy * z0 ^ 2 + 2 * y0 * z0 * dz) +
            N.c111 * (dx * y0 * z0 + x0 * dy * z0 + x0 * y0 * dz) - d 3
          let c0 := N.eval x0 y0 z0 + t - u₀ 3
          have heq : ∀ s : ZMod p,
              ((u₀ + s • d) 3 - N.eval ((u₀ + s • d) 0) ((u₀ + s • d) 1) ((u₀ + s • d) 2) = t) ↔
              (c3 * s ^ 3 + c2 * s ^ 2 + c1 * s + c0 = 0) := by
            intro s
            have hpoly : c3 * s ^ 3 + c2 * s ^ 2 + c1 * s + c0 =
                N.eval (x0 + s * dx) (y0 + s * dy) (z0 + s * dz) + t - (u₀ 3 + s * d 3) := by
              simp only [c3, c2, c1, c0, AnisotropicCubic.eval]; ring
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpoly]
            constructor <;> intro h <;> linear_combination -h
          simp_rw [heq]
          exact card_cubic_roots_le_three c3 c2 c1 c0 (Or.inl hlead)
    _ = 3 * T.card := by simp [mul_comm]

end CubicNormAndVT

section WittIndexTwo

variable {p : ℕ}

/-- Lemma 1(b), Witt-index-2 inclusion: for every totally isotropic 2-dimensional subspace
`V ⊆ (F_p^6, L)`, every isotropic vector `q ∈ V^⊥` lies in `V`. -/
theorem witt_index_two_mem [Fact p.Prime] (hp4 : p % 4 = 3)
    (V : Submodule (ZMod p) (F6 p))
    (hdim : Module.finrank (ZMod p) V = 2)
    (hiso : ∀ u ∈ V, ∀ v ∈ V, L_form u v = 0)
    {q : F6 p} (hq_iso : L_form q q = 0) (hq_orth : ∀ v ∈ V, L_form q v = 0) :
    q ∈ V := by
  have h2 := two_ne_zero_zmod hp4
  by_contra hqV
  -- Form the 3-dimensional totally isotropic subspace `U = V ⊔ span {q}`.
  let U : Submodule (ZMod p) (F6 p) := V ⊔ Submodule.span (ZMod p) {q}
  have hU_iso : ∀ x ∈ U, ∀ y ∈ U, L_form x y = 0 := by
    intro x hx y hy
    rcases Submodule.mem_sup.mp hx with ⟨v₁, hv₁, q₁, hq₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨v₂, hv₂, q₂, hq₂, rfl⟩
    rcases Submodule.mem_span_singleton.mp hq₁ with ⟨c₁, rfl⟩
    rcases Submodule.mem_span_singleton.mp hq₂ with ⟨c₂, rfl⟩
    rw [L_form_add_left, L_form_add_right, L_form_add_right, hiso v₁ hv₁ v₂ hv₂,
      L_form_smul_right, L_form_symm v₁ q, hq_orth v₁ hv₁,
      L_form_smul_left, hq_orth v₂ hv₂,
      L_form_smul_left, L_form_smul_right, hq_iso]
    ring
  have hdisj : Disjoint V (Submodule.span (ZMod p) {q}) := by
    rw [Submodule.disjoint_def]
    intro x hxV hxQ
    rcases Submodule.mem_span_singleton.mp hxQ with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso; apply hqV
      have := V.smul_mem c⁻¹ hxV
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have hq0 : q ≠ 0 := fun h => hqV (h ▸ V.zero_mem)
  have hU_dim : Module.finrank (ZMod p) U = 3 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span (ZMod p) {q})
    rw [hdisj.eq_bot, finrank_bot, add_zero, hdim, finrank_span_singleton hq0] at hadd
    exact hadd
  -- Project `U` onto coordinates `(0, 4)` via `π : U →ₗ[ZMod p] (ZMod p × ZMod p)`.
  let π : U →ₗ[ZMod p] (ZMod p × ZMod p) :=
    { toFun := fun x => (x.1 0, x.1 4)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [hU_dim] at hrn
  have hrange_le : Module.finrank (ZMod p) (LinearMap.range π) ≤ 2 := by
    calc Module.finrank (ZMod p) (LinearMap.range π)
        ≤ Module.finrank (ZMod p) (ZMod p × ZMod p) := Submodule.finrank_le _
      _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  let mid (x : F6 p) : F4 p := ![x 1, x 2, x 3, x 5]
  have hL_mid : ∀ x y : F6 p, L_form x y = 2 * B (mid x) (mid y) - x 0 * y 4 - x 4 * y 0 := by
    intro x y; simp only [L_form, B, mid, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    try ring
  by_cases hker2 : 2 ≤ Module.finrank (ZMod p) (LinearMap.ker π)
  · set K := LinearMap.ker π
    have hK_ne : K ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hker2; omega
    obtain ⟨x₁, hx₁K, hx₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne
    have hspan_le : Submodule.span (ZMod p) ({x₁} : Set U) ≤ K :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₁K)
    have hspan_ne : Submodule.span (ZMod p) ({x₁} : Set U) ≠ K := by
      intro heq
      have h1 : Module.finrank (ZMod p) (Submodule.span (ZMod p) ({x₁} : Set U)) ≤ 1 :=
        (finrank_span_le_card ({x₁} : Set U)).trans (by simp)
      rw [heq] at h1; omega
    have hnot_le : ¬ K ≤ Submodule.span (ZMod p) ({x₁} : Set U) :=
      fun hle => hspan_ne (le_antisymm hspan_le hle)
    rw [SetLike.not_le_iff_exists] at hnot_le
    obtain ⟨x₂, hx₂K, hx₂_nmem⟩ := hnot_le
    let w₁ : F6 p := x₁.1
    let w₂ : F6 p := x₂.1
    have hw₁_ker : w₁ 0 = 0 ∧ w₁ 4 = 0 := Prod.mk.inj hx₁K
    have hw₂_ker : w₂ 0 = 0 ∧ w₂ 4 = 0 := Prod.mk.inj hx₂K
    have hQ1 : Q (mid w₁) = 0 := by
      have hL := hU_iso w₁ x₁.2 w₁ x₁.2
      rw [hL_mid, hw₁_ker.1, hw₁_ker.2, B_self] at hL
      exact (mul_eq_zero.mp (by linear_combination hL)).resolve_left h2
    have hQ2 : Q (mid w₂) = 0 := by
      have hL := hU_iso w₂ x₂.2 w₂ x₂.2
      rw [hL_mid, hw₂_ker.1, hw₂_ker.2, B_self] at hL
      exact (mul_eq_zero.mp (by linear_combination hL)).resolve_left h2
    have hB12 : B (mid w₁) (mid w₂) = 0 := by
      have hL := hU_iso w₁ x₁.2 w₂ x₂.2
      rw [hL_mid, hw₁_ker.1, hw₁_ker.2] at hL
      exact (mul_eq_zero.mp (by linear_combination hL)).resolve_left h2
    have hm1_ne : mid w₁ ≠ 0 := by
      intro h0
      have hw10 : w₁ = 0 := by
        ext j; fin_cases j
        · exact hw₁_ker.1
        · exact congrFun h0 0
        · exact congrFun h0 1
        · exact congrFun h0 2
        · exact hw₁_ker.2
        · exact congrFun h0 3
      exact hx₁_ne (Subtype.ext hw10)
    obtain ⟨c, hc⟩ := witt_index_one hp4 hQ1 hQ2 hB12 hm1_ne
    have hw2_eq : w₂ = c • w₁ := by
      ext j; fin_cases j
      · simp [hw₁_ker.1, hw₂_ker.1]
      · simpa [mid] using congrFun hc 0
      · simpa [mid] using congrFun hc 1
      · simpa [mid] using congrFun hc 2
      · simp [hw₁_ker.2, hw₂_ker.2]
      · simpa [mid] using congrFun hc 3
    have hx2_eq : x₂ = c • x₁ := Subtype.ext hw2_eq
    exact hx₂_nmem (hx2_eq ▸ Submodule.smul_mem _ c (Submodule.subset_span rfl))
  · -- `finrank (ker π) = 1` and `finrank (range π) = 2`, so `π` is surjective!
    have hker1 : Module.finrank (ZMod p) (LinearMap.ker π) = 1 := by omega
    have hrange2 : Module.finrank (ZMod p) (LinearMap.range π) = 2 := by omega
    have hrange_top : LinearMap.range π = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hrange2, Module.finrank_prod, Module.finrank_self])
    -- Pick `w ∈ ker π` nonzero, `u ∈ U` with `π u = (1, 0)`, `v ∈ U` with `π v = (0, 1)`.
    have hker_ne : LinearMap.ker π ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hker1; omega
    obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hu_mem : ((1 : ZMod p), (0 : ZMod p)) ∈ LinearMap.range π := by rw [hrange_top]; trivial
    have hv_mem : ((0 : ZMod p), (1 : ZMod p)) ∈ LinearMap.range π := by rw [hrange_top]; trivial
    rcases hu_mem with ⟨u, hu⟩
    rcases hv_mem with ⟨v, hv⟩
    have hw04 : w.1 0 = 0 ∧ w.1 4 = 0 := Prod.mk.inj hw_ker
    have hu04 : u.1 0 = 1 ∧ u.1 4 = 0 := Prod.mk.inj hu
    have hv04 : v.1 0 = 0 ∧ v.1 4 = 1 := Prod.mk.inj hv
    have hQw : Q (mid w.1) = 0 := by
      have hL := hU_iso w.1 w.2 w.1 w.2
      rw [hL_mid, hw04.1, hw04.2, B_self] at hL
      exact (mul_eq_zero.mp (by linear_combination hL)).resolve_left h2
    have hQu : Q (mid u.1) = 0 := by
      have hL := hU_iso u.1 u.2 u.1 u.2
      rw [hL_mid, hu04.1, hu04.2, B_self] at hL
      exact (mul_eq_zero.mp (by linear_combination hL)).resolve_left h2
    have hQv : Q (mid v.1) = 0 := by
      have hL := hU_iso v.1 v.2 v.1 v.2
      rw [hL_mid, hv04.1, hv04.2, B_self] at hL
      exact (mul_eq_zero.mp (by linear_combination hL)).resolve_left h2
    have hBwu : B (mid w.1) (mid u.1) = 0 := by
      have hL := hU_iso w.1 w.2 u.1 u.2
      rw [hL_mid, hw04.1, hw04.2] at hL
      exact (mul_eq_zero.mp (by linear_combination hL)).resolve_left h2
    have hBwv : B (mid w.1) (mid v.1) = 0 := by
      have hL := hU_iso w.1 w.2 v.1 v.2
      rw [hL_mid, hw04.1, hw04.2] at hL
      exact (mul_eq_zero.mp (by linear_combination hL)).resolve_left h2
    have hmw_ne : mid w.1 ≠ 0 := by
      intro h0
      apply hw_ne
      apply Subtype.ext
      ext j; fin_cases j
      · exact hw04.1
      · exact congrFun h0 0
      · exact congrFun h0 1
      · exact congrFun h0 2
      · exact hw04.2
      · exact congrFun h0 3
    obtain ⟨c₁, hc₁⟩ := witt_index_one hp4 hQw hQu hBwu hmw_ne
    obtain ⟨c₂, hc₂⟩ := witt_index_one hp4 hQw hQv hBwv hmw_ne
    have hBuv : B (mid u.1) (mid v.1) = 0 := by
      rw [hc₁, hc₂, B_smul_left, B_smul_right, B_self, hQw, mul_zero, mul_zero]
    have hLuv := hU_iso u.1 u.2 v.1 v.2
    rw [hL_mid, hBuv, hu04.1, hu04.2, hv04.1, hv04.2] at hLuv
    norm_num at hLuv

/-- Lemma 1(b) (`totally_isotropic_two_bound`): for every totally isotropic 2-dimensional
subspace `V ⊆ (F_p^6, L)`, every isotropic `q ∈ V^⊥` lies in `V`, and
`|{u ∈ V'_T : q_u ∈ V^⊥}| ≤ 3 L`. -/
theorem totally_isotropic_two_bound [Fact p.Prime] (hp4 : p % 4 = 3)
    (N : AnisotropicCubic p) (T : Finset (ZMod p)) (hT : T.Nonempty)
    (V : Submodule (ZMod p) (F6 p))
    (hdim : Module.finrank (ZMod p) V = 2)
    (hiso : ∀ u ∈ V, ∀ v ∈ V, L_form u v = 0)
    [DecidablePred (fun u : F4 p => ∀ v ∈ V, L_form (qEmbed u) v = 0)] :
    (∀ q : F6 p, L_form q q = 0 → (∀ v ∈ V, L_form q v = 0) → q ∈ V) ∧
    ((VPrimeT N T).filter (fun u => ∀ v ∈ V, L_form (qEmbed u) v = 0)).card ≤ 3 * T.card := by
  refine ⟨fun q hq ho => witt_index_two_mem hp4 V hdim hiso hq ho, ?_⟩
  set S := (VPrimeT N T).filter (fun u => ∀ v ∈ V, L_form (qEmbed u) v = 0)
  by_cases hle1 : S.card ≤ 1
  · have hT1 : 1 ≤ T.card := hT.card_pos
    omega
  · -- Pick two distinct points `u₁, u₂ ∈ S`. Their embeddings span `V`, so `S` lies on the line `u₁ + F_p (u₂ - u₁)`.
    push Not at hle1
    obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp hle1
    have hq₁ : qEmbed u₁ ∈ V :=
      witt_index_two_mem hp4 V hdim hiso (L_form_qEmbed_self u₁) (Finset.mem_filter.mp hu₁).2
    have hq₂ : qEmbed u₂ ∈ V :=
      witt_index_two_mem hp4 V hdim hiso (L_form_qEmbed_self u₂) (Finset.mem_filter.mp hu₂).2
    have hli : LinearIndependent (ZMod p) ![qEmbed u₁, qEmbed u₂] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g 0 + g 1 = 0 := by
        have := congrFun hg 0
        simpa [Fin.sum_univ_two, qEmbed] using this
      have h1 : g 0 * (-u₁ 0) + g 1 * (-u₂ 0) = 0 := by
        have := congrFun hg 1; simpa [Fin.sum_univ_two, qEmbed] using this
      have h2 : g 0 * (-u₁ 1) + g 1 * (-u₂ 1) = 0 := by
        have := congrFun hg 2; simpa [Fin.sum_univ_two, qEmbed] using this
      have h3 : g 0 * (-u₁ 2) + g 1 * (-u₂ 2) = 0 := by
        have := congrFun hg 3; simpa [Fin.sum_univ_two, qEmbed] using this
      have h5 : g 0 * u₁ 3 + g 1 * u₂ 3 = 0 := by
        have := congrFun hg 5; simpa [Fin.sum_univ_two, qEmbed] using this
      have hg1 : g 1 = -g 0 := eq_neg_of_add_eq_zero_right h0
      have hg0 : g 0 = 0 := by
        by_contra h0ne
        apply hne; ext j; fin_cases j
        · change u₁ 0 = u₂ 0
          exact sub_eq_zero.mp ((mul_eq_zero.mp (by rw [hg1] at h1; linear_combination -h1 : g 0 * (u₁ 0 - u₂ 0) = 0)).resolve_left h0ne)
        · change u₁ 1 = u₂ 1
          exact sub_eq_zero.mp ((mul_eq_zero.mp (by rw [hg1] at h2; linear_combination -h2 : g 0 * (u₁ 1 - u₂ 1) = 0)).resolve_left h0ne)
        · change u₁ 2 = u₂ 2
          exact sub_eq_zero.mp ((mul_eq_zero.mp (by rw [hg1] at h3; linear_combination -h3 : g 0 * (u₁ 2 - u₂ 2) = 0)).resolve_left h0ne)
        · change u₁ 3 = u₂ 3
          exact sub_eq_zero.mp ((mul_eq_zero.mp (by rw [hg1] at h5; linear_combination h5 : g 0 * (u₁ 3 - u₂ 3) = 0)).resolve_left h0ne)
      intro i; fin_cases i
      · exact hg0
      · change g 1 = 0; rw [hg1, hg0, neg_zero]
    -- Since `span {qEmbed u₁, qEmbed u₂} ≤ V` and both have `finrank = 2`, they are equal!
    have hspan_eq : Submodule.span (ZMod p) (Set.range ![qEmbed u₁, qEmbed u₂]) = V := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i <;> assumption
      · rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
    -- Every `u ∈ S` has `qEmbed u ∈ V`, hence lies on the affine line `u₁ + s • (u₂ - u₁)`.
    have hcard_le : S.card ≤
        (Finset.univ.filter (fun s : ZMod p => u₁ + s • (u₂ - u₁) ∈ VPrimeT N T)).card := by
      have hsub_img : S ⊆ (Finset.univ.filter (fun s : ZMod p =>
          u₁ + s • (u₂ - u₁) ∈ VPrimeT N T)).image (fun s => u₁ + s • (u₂ - u₁)) := by
        intro u hu
        have huV : u ∈ VPrimeT N T := (Finset.mem_filter.mp hu).1
        have hqu : qEmbed u ∈ V :=
          witt_index_two_mem hp4 V hdim hiso (L_form_qEmbed_self u) (Finset.mem_filter.mp hu).2
        rw [← hspan_eq, Submodule.mem_span_range_iff_exists_fun] at hqu
        rcases hqu with ⟨c, hc⟩
        have hc01 : c 0 + c 1 = 1 := by
          have := congrFun hc 0
          simpa [Fin.sum_univ_two, qEmbed] using this
        have hc0 : c 0 = 1 - c 1 := by linear_combination hc01
        have hu_eq : u₁ + c 1 • (u₂ - u₁) = u := by
          ext j; fin_cases j
          · change u₁ 0 + c 1 * (u₂ 0 - u₁ 0) = u 0
            have h := congrFun hc 1
            simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              qEmbed, Matrix.cons_val_one, Matrix.cons_val_zero, hc0] at h
            linear_combination -h
          · change u₁ 1 + c 1 * (u₂ 1 - u₁ 1) = u 1
            have h := congrFun hc 2
            simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              qEmbed, Matrix.cons_val, hc0] at h
            linear_combination -h
          · change u₁ 2 + c 1 * (u₂ 2 - u₁ 2) = u 2
            have h := congrFun hc 3
            simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              qEmbed, Matrix.cons_val, hc0] at h
            linear_combination -h
          · change u₁ 3 + c 1 * (u₂ 3 - u₁ 3) = u 3
            have h := congrFun hc 5
            simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              qEmbed, Matrix.cons_val, hc0] at h
            linear_combination h
        exact Finset.mem_image.mpr ⟨c 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hu_eq]⟩,
          hu_eq⟩
      exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
    exact hcard_le.trans (card_affine_line_inter_VPrimeT_le N T u₁ (u₂ - u₁)
      (sub_ne_zero.mpr hne.symm))

end WittIndexTwo

section BivariateCubicQuadratic

variable {p : ℕ}

/-- A bivariate polynomial `F(x, y)` of total degree `≤ 3` over `ZMod p`. -/
structure BivCubic (p : ℕ) where
  f30 : ZMod p
  f21 : ZMod p
  f12 : ZMod p
  f03 : ZMod p
  f20 : ZMod p
  f11 : ZMod p
  f02 : ZMod p
  f10 : ZMod p
  f01 : ZMod p
  f00 : ZMod p

namespace BivCubic

def eval (F : BivCubic p) (x y : ZMod p) : ZMod p :=
  F.f30 * x ^ 3 + F.f21 * x ^ 2 * y + F.f12 * x * y ^ 2 + F.f03 * y ^ 3 +
  F.f20 * x ^ 2 + F.f11 * x * y + F.f02 * y ^ 2 +
  F.f10 * x + F.f01 * y + F.f00

/-- Represent `F(x, y)` as a polynomial in `x` with coefficients in `(ZMod p)[Y]`. -/
noncomputable def toPoly (F : BivCubic p) : Polynomial (Polynomial (ZMod p)) :=
  C (C F.f30) * X ^ 3 +
  C (C F.f21 * X + C F.f20) * X ^ 2 +
  C (C F.f12 * X ^ 2 + C F.f11 * X + C F.f10) * X +
  C (C F.f03 * X ^ 3 + C F.f02 * X ^ 2 + C F.f01 * X + C F.f00)

lemma eval_eq_toPoly (F : BivCubic p) (x y : ZMod p) :
    F.eval x y = (F.toPoly.map (Polynomial.evalRingHom y)).eval x := by
  simp only [eval, toPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.coe_evalRingHom]
  ring

/-- `F` has genuine total degree 3. -/
def HasDeg3 (F : BivCubic p) : Prop :=
  F.f30 ≠ 0 ∨ F.f21 ≠ 0 ∨ F.f12 ≠ 0 ∨ F.f03 ≠ 0

/-- `F` has no linear factor over `F_p`. -/
def NoLinearFactor (F : BivCubic p) : Prop :=
  ∀ (a b c : ZMod p), (a ≠ 0 ∨ b ≠ 0) →
    ∀ (g20 g11 g02 g10 g01 g00 : ZMod p),
      F.toPoly ≠
        (C (C a) * X + C (C b * X + C c)) *
        (C (C g20) * X ^ 2 + C (C g11 * X + C g10) * X +
          C (C g02 * X ^ 2 + C g01 * X + C g00))

/-- Compose `F` with an affine map `(x, y) ↦ (a x + b y + e, c x + d y + f)`. -/
def compAffine (F : BivCubic p) (a b c d e f : ZMod p) : BivCubic p where
  f30 := F.f30 * a ^ 3 + F.f21 * a ^ 2 * c + F.f12 * a * c ^ 2 + F.f03 * c ^ 3
  f21 := 3 * F.f30 * a ^ 2 * b + F.f21 * (2 * a * b * c + a ^ 2 * d) +
         F.f12 * (b * c ^ 2 + 2 * a * c * d) + 3 * F.f03 * c ^ 2 * d
  f12 := 3 * F.f30 * a * b ^ 2 + F.f21 * (b ^ 2 * c + 2 * a * b * d) +
         F.f12 * (2 * b * c * d + a * d ^ 2) + 3 * F.f03 * c * d ^ 2
  f03 := F.f30 * b ^ 3 + F.f21 * b ^ 2 * d + F.f12 * b * d ^ 2 + F.f03 * d ^ 3
  f20 := 3 * F.f30 * a ^ 2 * e + F.f21 * (2 * a * e * c + a ^ 2 * f) +
         F.f12 * (e * c ^ 2 + 2 * a * c * f) + 3 * F.f03 * c ^ 2 * f +
         F.f20 * a ^ 2 + F.f11 * a * c + F.f02 * c ^ 2
  f11 := 6 * F.f30 * a * b * e + F.f21 * (2 * b * e * c + 2 * a * e * d + 2 * a * b * f) +
         F.f12 * (2 * b * c * f + 2 * a * d * f + 2 * e * c * d) + 6 * F.f03 * c * d * f +
         2 * F.f20 * a * b + F.f11 * (a * d + b * c) + 2 * F.f02 * c * d
  f02 := 3 * F.f30 * b ^ 2 * e + F.f21 * (2 * b * e * d + b ^ 2 * f) +
         F.f12 * (e * d ^ 2 + 2 * b * d * f) + 3 * F.f03 * d ^ 2 * f +
         F.f20 * b ^ 2 + F.f11 * b * d + F.f02 * d ^ 2
  f10 := 3 * F.f30 * a * e ^ 2 + F.f21 * (e ^ 2 * c + 2 * a * e * f) +
         F.f12 * (2 * e * c * f + a * f ^ 2) + 3 * F.f03 * c * f ^ 2 +
         2 * F.f20 * a * e + F.f11 * (a * f + e * c) + 2 * F.f02 * c * f +
         F.f10 * a + F.f01 * c
  f01 := 3 * F.f30 * b * e ^ 2 + F.f21 * (e ^ 2 * d + 2 * b * e * f) +
         F.f12 * (2 * e * d * f + b * f ^ 2) + 3 * F.f03 * d * f ^ 2 +
         2 * F.f20 * b * e + F.f11 * (b * f + e * d) + 2 * F.f02 * d * f +
         F.f10 * b + F.f01 * d
  f00 := F.eval e f

lemma compAffine_eval (F : BivCubic p) (a b c d e f x y : ZMod p) :
    (F.compAffine a b c d e f).eval x y = F.eval (a * x + b * y + e) (c * x + d * y + f) := by
  simp only [compAffine, eval]; ring

/-- Algebraic substitution homomorphism `(ZMod p)[Y][X] → (ZMod p)[Y][X]` sending
`X ↦ a X + b Y + e` and `Y ↦ c X + d Y + f`. -/
noncomputable def substPoly (a b c d e f : ZMod p) :
    Polynomial (Polynomial (ZMod p)) →+* Polynomial (Polynomial (ZMod p)) :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C)
      (C (C c) * X + C (C d * X + C f)))
    (C (C a) * X + C (C b * X + C e))

lemma substPoly_toPoly (F : BivCubic p) (a b c d e f : ZMod p) :
    substPoly a b c d e f F.toPoly = (F.compAffine a b c d e f).toPoly := by
  simp only [substPoly, toPoly, compAffine, eval, map_add, map_mul, map_pow,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply,
    map_ofNat, C_add, C_mul, C_pow, C_ofNat]
  ring

private lemma coeff_cubic_poly {R : Type*} [CommRing R] (a b c d : R) :
    (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).coeff 3 = a ∧
    (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).coeff 2 = b ∧
    (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).coeff 1 = c ∧
    (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).coeff 0 = d := by
  simp [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]

lemma toPoly_coeff_3 (F : BivCubic p) : F.toPoly.coeff 3 = C F.f30 :=
  (coeff_cubic_poly _ _ _ _).1

lemma toPoly_coeff_2 (F : BivCubic p) : F.toPoly.coeff 2 = C F.f21 * X + C F.f20 :=
  (coeff_cubic_poly _ _ _ _).2.1

lemma toPoly_coeff_1 (F : BivCubic p) :
    F.toPoly.coeff 1 = C F.f12 * X ^ 2 + C F.f11 * X + C F.f10 :=
  (coeff_cubic_poly _ _ _ _).2.2.1

lemma toPoly_coeff_0 (F : BivCubic p) :
    F.toPoly.coeff 0 = C F.f03 * X ^ 3 + C F.f02 * X ^ 2 + C F.f01 * X + C F.f00 :=
  (coeff_cubic_poly _ _ _ _).2.2.2

lemma toPoly_coeff_30 (F : BivCubic p) : (F.toPoly.coeff 3).coeff 0 = F.f30 := by
  rw [toPoly_coeff_3, coeff_C_zero]

lemma toPoly_coeff_21 (F : BivCubic p) : (F.toPoly.coeff 2).coeff 1 = F.f21 := by
  rw [toPoly_coeff_2]; simp [coeff_add, coeff_C_mul, coeff_X, coeff_C]

lemma toPoly_coeff_12 (F : BivCubic p) : (F.toPoly.coeff 1).coeff 2 = F.f12 := by
  rw [toPoly_coeff_1]; simp [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]

lemma toPoly_coeff_03 (F : BivCubic p) : (F.toPoly.coeff 0).coeff 3 = F.f03 := by
  rw [toPoly_coeff_0]; exact (coeff_cubic_poly _ _ _ _).1

lemma substPoly_comp_inv [Fact p.Prime] {a b c d e f : ZMod p} (hdet : a * d - b * c ≠ 0)
    (P : Polynomial (Polynomial (ZMod p))) :
    let Δ := (a * d - b * c)⁻¹
    let a' := d * Δ; let b' := -b * Δ; let c' := -c * Δ; let d' := a * Δ
    let e' := -(a' * e + b' * f); let f' := -(c' * e + d' * f)
    substPoly a' b' c' d' e' f' (substPoly a b c d e f P) = P := by
  intro Δ a' b' c' d' e' f'
  have hΔ : (a * d - b * c) * Δ = 1 := mul_inv_cancel₀ hdet
  have hhom : (substPoly a' b' c' d' e' f').comp (substPoly a b c d e f) = RingHom.id _ := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · ext r; simp [substPoly, Polynomial.coe_eval₂RingHom]
      · simp only [RingHom.comp_apply, RingHom.id_apply, substPoly, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, Polynomial.eval₂_X, map_add, map_mul]
        have h1 : c * a' + d * c' = 0 := by simp only [a', c']; ring
        have h2 : c * b' + d * d' = 1 := by simp only [b', d']; linear_combination hΔ
        have h3 : c * e' + d * f' + f = 0 := by simp only [e', f', a', b', c', d']; linear_combination -f * hΔ
        calc C (C c) * (C (C a') * X + (C (C b') * C X + C (C e'))) +
              (C (C d) * (C (C c') * X + (C (C d') * C X + C (C f'))) + C (C f))
            = C (C (c * a' + d * c')) * X + C (C (c * b' + d * d') * X + C (c * e' + d * f' + f)) := by
              simp only [C_add, C_mul]; ring
          _ = C X := by rw [h1, h2, h3]; simp
    · simp only [RingHom.comp_apply, RingHom.id_apply, substPoly, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, Polynomial.eval₂_X, map_add, map_mul]
      have h1 : a * a' + b * c' = 1 := by simp only [a', c']; linear_combination hΔ
      have h2 : a * b' + b * d' = 0 := by simp only [b', d']; ring
      have h3 : a * e' + b * f' + e = 0 := by simp only [e', f', a', b', c', d']; linear_combination -e * hΔ
      calc C (C a) * (C (C a') * X + (C (C b') * C X + C (C e'))) +
            (C (C b) * (C (C c') * X + (C (C d') * C X + C (C f'))) + C (C e))
          = C (C (a * a' + b * c')) * X + C (C (a * b' + b * d') * X + C (a * e' + b * f' + e)) := by
            simp only [C_add, C_mul]; ring
        _ = X := by rw [h1, h2, h3]; simp
  exact RingHom.congr_fun hhom P

/-- Invertible affine change of variables preserves `HasDeg3`. -/
lemma compAffine_hasDeg3 [Fact p.Prime] {F : BivCubic p} (h3 : F.HasDeg3)
    {a b c d e f : ZMod p} (hdet : a * d - b * c ≠ 0) :
    (F.compAffine a b c d e f).HasDeg3 := by
  by_contra hnot
  unfold HasDeg3 at hnot
  push Not at hnot
  rcases hnot with ⟨h30, h21, h12, h03⟩
  let Δ := (a * d - b * c)⁻¹
  let a' := d * Δ; let b' := -b * Δ; let c' := -c * Δ; let d' := a * Δ
  let e' := -(a' * e + b' * f); let f' := -(c' * e + d' * f)
  let G := F.compAffine a b c d e f
  have hback : (G.compAffine a' b' c' d' e' f').toPoly = F.toPoly := by
    rw [← substPoly_toPoly, ← substPoly_toPoly]
    exact substPoly_comp_inv hdet F.toPoly
  have hdeg0 : (G.compAffine a' b' c' d' e' f').f30 = 0 ∧
      (G.compAffine a' b' c' d' e' f').f21 = 0 ∧
      (G.compAffine a' b' c' d' e' f').f12 = 0 ∧
      (G.compAffine a' b' c' d' e' f').f03 = 0 := by
    have h30' : G.f30 = 0 := h30
    have h21' : G.f21 = 0 := h21
    have h12' : G.f12 = 0 := h12
    have h03' : G.f03 = 0 := h03
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [compAffine, h30', h21', h12', h03'] <;> ring
  have hf30 : F.f30 = 0 := by
    rw [← F.toPoly_coeff_30, ← hback, (G.compAffine _ _ _ _ _ _).toPoly_coeff_30]; exact hdeg0.1
  have hf21 : F.f21 = 0 := by
    rw [← F.toPoly_coeff_21, ← hback, (G.compAffine _ _ _ _ _ _).toPoly_coeff_21]; exact hdeg0.2.1
  have hf12 : F.f12 = 0 := by
    rw [← F.toPoly_coeff_12, ← hback, (G.compAffine _ _ _ _ _ _).toPoly_coeff_12]; exact hdeg0.2.2.1
  have hf03 : F.f03 = 0 := by
    rw [← F.toPoly_coeff_03, ← hback, (G.compAffine _ _ _ _ _ _).toPoly_coeff_03]; exact hdeg0.2.2.2
  rcases h3 with h | h | h | h <;> exact h (by assumption)

/-- Invertible affine change of variables preserves `NoLinearFactor`. -/
lemma compAffine_noLinearFactor [Fact p.Prime] {F : BivCubic p} (hF : F.NoLinearFactor)
    {a b c d e f : ZMod p} (hdet : a * d - b * c ≠ 0) :
    (F.compAffine a b c d e f).NoLinearFactor := by
  intro u v w huv g20 g11 g02 g10 g01 g00 hfac
  let Δ := (a * d - b * c)⁻¹
  let a' := d * Δ; let b' := -b * Δ; let c' := -c * Δ; let d' := a * Δ
  let e' := -(a' * e + b' * f); let f' := -(c' * e + d' * f)
  -- Apply `substPoly a' b' c' d' e' f'` to both sides of `hfac`!
  have h1 := congrArg (substPoly a' b' c' d' e' f') hfac
  rw [← substPoly_toPoly, substPoly_comp_inv hdet, map_mul] at h1
  -- Compute image of linear factor `(u X + v Y + w)` under `substPoly a' b' c' d' e' f'`.
  let u' := u * a' + v * c'
  let v' := u * b' + v * d'
  let w' := u * e' + v * f' + w
  have huv' : u' ≠ 0 ∨ v' ≠ 0 := by
    by_contra h0; push Not at h0
    have hdet' : a' * d' - b' * c' ≠ 0 := by
      have hΔ : (a * d - b * c) * Δ = 1 := mul_inv_cancel₀ hdet
      have : a' * d' - b' * c' = Δ := by simp only [a', b', c', d']; linear_combination Δ * hΔ
      rw [this]; exact inv_ne_zero hdet
    have hu : u = 0 := by
      have : u * (a' * d' - b' * c') = 0 := by linear_combination d' * h0.1 - c' * h0.2
      exact (mul_eq_zero.mp this).resolve_right hdet'
    have hv : v = 0 := by
      have : v * (a' * d' - b' * c') = 0 := by linear_combination -b' * h0.1 + a' * h0.2
      exact (mul_eq_zero.mp this).resolve_right hdet'
    exact huv.elim (fun h => h hu) (fun h => h hv)
  have hlin_img : substPoly a' b' c' d' e' f' (C (C u) * X + C (C v * X + C w)) =
      C (C u') * X + C (C v' * X + C w') := by
    simp only [substPoly, u', v', w', map_add, map_mul, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply, C_add, C_mul]
    ring
  let g20' := g20 * a' ^ 2 + g11 * a' * c' + g02 * c' ^ 2
  let g11' := 2 * g20 * a' * b' + g11 * (a' * d' + b' * c') + 2 * g02 * c' * d'
  let g02' := g20 * b' ^ 2 + g11 * b' * d' + g02 * d' ^ 2
  let g10' := 2 * g20 * a' * e' + g11 * (a' * f' + e' * c') + 2 * g02 * c' * f' + g10 * a' + g01 * c'
  let g01' := 2 * g20 * b' * e' + g11 * (b' * f' + e' * d') + 2 * g02 * d' * f' + g10 * b' + g01 * d'
  let g00' := g20 * e' ^ 2 + g11 * e' * f' + g02 * f' ^ 2 + g10 * e' + g01 * f' + g00
  have hquad_img : substPoly a' b' c' d' e' f'
      (C (C g20) * X ^ 2 + C (C g11 * X + C g10) * X + C (C g02 * X ^ 2 + C g01 * X + C g00)) =
      C (C g20') * X ^ 2 + C (C g11' * X + C g10') * X + C (C g02' * X ^ 2 + C g01' * X + C g00') := by
    simp only [substPoly, g20', g11', g02', g10', g01', g00', map_add, map_mul, map_pow,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply,
      map_ofNat, C_add, C_mul, C_pow, C_ofNat]
    ring
  rw [hlin_img, hquad_img] at h1
  exact hF u' v' w' huv' g20' g11' g02' g10' g01' g00' h1

end BivCubic

/-- Helper: in `(ZMod p)[Y]` for odd prime `p`, if `a ≠ 0` and
`(2a R₀ - b Y R₁)^2 = ((b^2 - 4ac) Y^2 - 4a Y) R₁^2`, then `R₁ = 0`. -/
private lemma poly_disc_not_sq [Fact p.Prime] (hp4 : p % 4 = 3)
    {a b c : ZMod p} (ha : a ≠ 0) (R0 R1 : Polynomial (ZMod p))
    (heq : (C (2 * a) * R0 - C b * X * R1) ^ 2 =
      (C (b ^ 2 - 4 * a * c) * X ^ 2 - C (4 * a) * X) * R1 ^ 2) :
    R1 = 0 := by
  have h2 := two_ne_zero_zmod hp4
  have h4a : 4 * a ≠ 0 := mul_ne_zero (by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2) ha
  by_contra hR1
  set L := C (2 * a) * R0 - C b * X * R1
  set D := C (b ^ 2 - 4 * a * c) * X ^ 2 - C (4 * a) * X
  have hD_ne : D ≠ 0 := by
    intro h0
    have h1 : D.coeff 1 = 0 := by rw [h0]; simp
    simp only [D, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X] at h1
    norm_num at h1
    exact h4a (by rcases h1 with h4 | ha0 <;> [simp [h4]; simp [ha0]])
  have hD_td : D.natTrailingDegree = 1 := by
    apply le_antisymm
    · refine natTrailingDegree_le_of_ne_zero ?_
      simp only [D, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, show (1 : ℕ) ≠ 2 by decide,
        ↓reduceIte, mul_zero, mul_one, zero_sub, neg_ne_zero]
      exact h4a
    · by_contra hlt
      have h0 : D.natTrailingDegree = 0 := by omega
      have hc0 : D.coeff 0 ≠ 0 := by
        rw [← h0]; exact trailingCoeff_ne_zero.mpr hD_ne
      simp [D, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X] at hc0
  have hRHS_ne : D * R1 ^ 2 ≠ 0 := mul_ne_zero hD_ne (pow_ne_zero 2 hR1)
  have hL_ne : L ≠ 0 := by
    intro hL0; rw [hL0, zero_pow (by norm_num)] at heq; exact hRHS_ne heq.symm
  have htd_L : (L ^ 2).natTrailingDegree = 2 * L.natTrailingDegree := by
    rw [sq, natTrailingDegree_mul hL_ne hL_ne]; omega
  have htd_R : (D * R1 ^ 2).natTrailingDegree = 1 + 2 * R1.natTrailingDegree := by
    rw [natTrailingDegree_mul hD_ne (pow_ne_zero 2 hR1), hD_td, sq, natTrailingDegree_mul hR1 hR1]
    omega
  have htd_eq : (L ^ 2).natTrailingDegree = (D * R1 ^ 2).natTrailingDegree :=
    congrArg natTrailingDegree heq
  rw [htd_L, htd_R] at htd_eq
  omega

/-- Helper: if `P ∈ (ZMod p)[Y]` satisfies `D(t)^d * P(-t^2 / D(t)) = 0` in `(ZMod p)[t]`
where `D(t) = a + b t + c t^2` with `a ≠ 0`, then `P = 0`. -/
private lemma poly_eval_neg_t2_div_D_eq_zero [Fact p.Prime]
    {a b c : ZMod p} (ha : a ≠ 0) :
    ∀ (d : ℕ) (P : Polynomial (ZMod p)), P.natDegree ≤ d →
      (∑ k ∈ Finset.range (d + 1),
        C (P.coeff k) * (-X ^ 2) ^ k * (C a + C b * X + C c * X ^ 2) ^ (d - k)) = 0 →
      P = 0 := by
  intro d
  induction d with
  | zero =>
    intro P hdeg hsum
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
      Nat.sub_zero] at hsum
    have hc0 : P.coeff 0 = 0 := C_eq_zero.mp hsum
    ext n
    by_cases hn : n = 0
    · subst hn; simpa using hc0
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  | succ d ih =>
    intro P hdeg hsum
    have hc0 : P.coeff 0 = 0 := by
      have hev := congrArg (Polynomial.evalRingHom 0) hsum
      simp only [map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, eval_C, eval_neg,
        eval_pow, eval_mul, eval_X, eval_add, map_zero] at hev
      rw [Finset.sum_eq_single 0] at hev
      · simp only [pow_zero, mul_one, mul_zero, add_zero, Nat.sub_zero] at hev
        have h02 : (0 : ZMod p) ^ 2 = 0 := by ring
        rw [h02, mul_zero, add_zero] at hev
        exact (mul_eq_zero.mp hev).resolve_right (pow_ne_zero _ ha)
      · intro k _ hk0
        have : (0 : ZMod p) ^ 2 = 0 := by ring
        rw [this, neg_zero, zero_pow hk0, mul_zero, zero_mul]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
    let Q := P.divX
    have hPQ : P = X * Q := by
      have h := Polynomial.X_mul_divX_add P
      rw [hc0, map_zero, add_zero] at h
      exact h.symm
    have hQdeg : Q.natDegree ≤ d := by
      by_cases hQ0 : Q = 0
      · simp [hQ0, Nat.zero_le]
      · have : P.natDegree = Q.natDegree + 1 := by rw [hPQ, natDegree_X_mul hQ0]
        omega
    have hsumQ : (∑ k ∈ Finset.range (d + 1),
        C (Q.coeff k) * (-X ^ 2) ^ k * (C a + C b * X + C c * X ^ 2) ^ (d - k)) = 0 := by
      have hfactor : (-X ^ 2 : Polynomial (ZMod p)) *
          (∑ k ∈ Finset.range (d + 1),
            C (Q.coeff k) * (-X ^ 2) ^ k * (C a + C b * X + C c * X ^ 2) ^ (d - k)) = 0 := by
        rw [Finset.mul_sum, ← hsum]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [hc0]; simp only [map_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hcoeff : P.coeff (k + 1) = Q.coeff k := by rw [hPQ, coeff_X_mul]
        rw [hcoeff, pow_succ, Nat.succ_sub_succ]; ring
      have hne : (-X ^ 2 : Polynomial (ZMod p)) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 X_ne_zero)
      exact (mul_eq_zero.mp hfactor).resolve_left hne
    have hQ0 := ih Q hQdeg hsumQ
    rw [hPQ, hQ0, mul_zero]

/-- Helper: any affine line `a x + b y + c = 0` (`a ≠ 0 ∨ b ≠ 0`) meets a bivariate cubic `F`
with no linear factor in at most 3 points. -/
private lemma card_cubic_inter_line_le_three [Fact p.Prime]
    (F : BivCubic p) (hF : F.NoLinearFactor) (a b c : ZMod p) (hab : a ≠ 0 ∨ b ≠ 0) :
    (Finset.univ.filter (fun z : ZMod p × ZMod p =>
      F.eval z.1 z.2 = 0 ∧ a * z.1 + b * z.2 + c = 0)).card ≤ 3 := by
  -- Use an invertible affine map sending `a x + b y + c = 0` to `x = 0`!
  -- Specifically: if `a ≠ 0`, send `(x, y) ↦ (a⁻¹ (x - b y - c), y)`;
  -- if `a = 0` and `b ≠ 0`, send `(x, y) ↦ (y, b⁻¹ (x - c))`!
  have hline_x0 : ∀ G : BivCubic p, G.NoLinearFactor →
      (Finset.univ.filter (fun z : ZMod p × ZMod p => G.eval z.1 z.2 = 0 ∧ z.1 = 0)).card ≤ 3 := by
    intro G hG
    have hne : G.f03 ≠ 0 ∨ G.f02 ≠ 0 ∨ G.f01 ≠ 0 ∨ G.f00 ≠ 0 := by
      by_contra h0; push Not at h0
      rcases h0 with ⟨h3, h2, h1, h0'⟩
      apply hG 1 0 0 (Or.inl one_ne_zero) G.f30 G.f21 G.f12 G.f20 G.f11 G.f10
      simp only [BivCubic.toPoly, h3, h2, h1, h0', map_zero, zero_mul, add_zero, mul_zero,
        map_one, one_mul]
      ring
    have hbij : (Finset.univ.filter (fun z : ZMod p × ZMod p => G.eval z.1 z.2 = 0 ∧ z.1 = 0)).card =
        (Finset.univ.filter (fun y : ZMod p =>
          G.f03 * y ^ 3 + G.f02 * y ^ 2 + G.f01 * y + G.f00 = 0)).card := by
      refine Finset.card_bij (fun z _ => z.2) ?_ ?_ ?_
      · intro ⟨x, y⟩ hz
        have hz' := (Finset.mem_filter.mp hz).2
        dsimp at hz'
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [BivCubic.eval, hz'.2] using hz'.1
      · intro ⟨x₁, y₁⟩ hz₁ ⟨x₂, y₂⟩ hz₂ hy
        have h1 := (Finset.mem_filter.mp hz₁).2.2
        have h2 := (Finset.mem_filter.mp hz₂).2.2
        exact Prod.ext (h1.trans h2.symm) hy
      · intro y hy
        have hy' := (Finset.mem_filter.mp hy).2
        exact ⟨(0, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [BivCubic.eval] using hy', rfl⟩, rfl⟩
    rw [hbij]
    exact card_cubic_roots_le_three G.f03 G.f02 G.f01 G.f00 hne
  by_cases ha : a ≠ 0
  · let G := F.compAffine a⁻¹ (-b * a⁻¹) 0 1 (-c * a⁻¹) 0
    have hdet : a⁻¹ * 1 - (-b * a⁻¹) * 0 ≠ 0 := by simpa using inv_ne_zero ha
    have hG := F.compAffine_noLinearFactor hF (e := -c * a⁻¹) (f := 0) hdet
    have hbij : (Finset.univ.filter (fun z : ZMod p × ZMod p =>
        F.eval z.1 z.2 = 0 ∧ a * z.1 + b * z.2 + c = 0)).card =
        (Finset.univ.filter (fun w : ZMod p × ZMod p => G.eval w.1 w.2 = 0 ∧ w.1 = 0)).card := by
      refine Finset.card_bij (fun z _ => (a * z.1 + b * z.2 + c, z.2)) ?_ ?_ ?_
      · intro ⟨x, y⟩ hz
        have hz' := (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hz'.2⟩
        rw [BivCubic.compAffine_eval]
        have hx : a⁻¹ * (a * x + b * y + c) + -b * a⁻¹ * y + -c * a⁻¹ = x := by
          field_simp [ha]; ring
        have hy : 0 * (a * x + b * y + c) + 1 * y + 0 = y := by ring
        rw [hx, hy]; exact hz'.1
      · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨h1, rfl⟩
        exact Prod.ext (mul_left_cancel₀ ha (by linear_combination h1)) rfl
      · intro ⟨u, y⟩ hw
        have hw' := (Finset.mem_filter.mp hw).2
        refine ⟨(a⁻¹ * (u - b * y - c), y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · have h1 := hw'.1
          rw [BivCubic.compAffine_eval] at h1
          have hx : a⁻¹ * u + -b * a⁻¹ * y + -c * a⁻¹ = a⁻¹ * (u - b * y - c) := by ring
          have hy : 0 * u + 1 * y + 0 = y := by ring
          rwa [hx, hy] at h1
        · field_simp [ha]; linear_combination hw'.2
        · ext
          · field_simp [ha]; ring
          · rfl
    rw [hbij]; exact hline_x0 G hG
  · push Not at ha
    have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
    let G := F.compAffine 0 1 b⁻¹ 0 0 (-c * b⁻¹)
    have hdet : (0 : ZMod p) * 0 - 1 * b⁻¹ ≠ 0 := by simpa using inv_ne_zero hb
    have hG := F.compAffine_noLinearFactor hF (e := 0) (f := -c * b⁻¹) hdet
    have hbij : (Finset.univ.filter (fun z : ZMod p × ZMod p =>
        F.eval z.1 z.2 = 0 ∧ a * z.1 + b * z.2 + c = 0)).card =
        (Finset.univ.filter (fun w : ZMod p × ZMod p => G.eval w.1 w.2 = 0 ∧ w.1 = 0)).card := by
      refine Finset.card_bij (fun z _ => (b * z.2 + c, z.1)) ?_ ?_ ?_
      · intro ⟨x, y⟩ hz
        have hz' := (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by rw [ha, zero_mul, zero_add] at hz'; exact hz'.2⟩
        rw [BivCubic.compAffine_eval]
        have hx : 0 * (b * y + c) + 1 * x + 0 = x := by ring
        have hy : b⁻¹ * (b * y + c) + 0 * x + -c * b⁻¹ = y := by field_simp [hb]; ring
        rw [hx, hy]; exact hz'.1
      · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨h1, rfl⟩
        exact Prod.ext rfl (mul_left_cancel₀ hb (by linear_combination h1))
      · intro ⟨u, x⟩ hw
        have hw' := (Finset.mem_filter.mp hw).2
        refine ⟨(x, b⁻¹ * (u - c)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · have h1 := hw'.1
          rw [BivCubic.compAffine_eval] at h1
          have hx : 0 * u + 1 * x + 0 = x := by ring
          have hy : b⁻¹ * u + 0 * x + -c * b⁻¹ = b⁻¹ * (u - c) := by ring
          rwa [hx, hy] at h1
        · rw [ha, zero_mul, zero_add]; field_simp [hb]; linear_combination hw'.2
        · ext
          · field_simp [hb]; ring
          · rfl
    rw [hbij]; exact hline_x0 G hG

/-- Core normalized case of Bézout (`≤ 6`): `F(0, 0) = 0`, `F` has degree 3 and no linear factor,
and `g(x, y) = a x^2 + b x y + c y^2 + y` with `a ≠ 0`. -/
private lemma card_cubic_inter_norm_conic_le_six [Fact p.Prime] (hp4 : p % 4 = 3)
    (F : BivCubic p) (hF3 : F.HasDeg3) (hF : F.NoLinearFactor) (hF0 : F.f00 = 0)
    (a b c : ZMod p) (ha : a ≠ 0) :
    (Finset.univ.filter (fun z : ZMod p × ZMod p =>
      F.eval z.1 z.2 = 0 ∧ a * z.1 ^ 2 + b * z.1 * z.2 + c * z.2 ^ 2 + z.2 = 0)).card ≤ 6 := by
  let D : Polynomial (ZMod p) := C a + C b * X + C c * X ^ 2
  -- Rational parameterization: `x = -t / D(t)`, `y = -t^2 / D(t)`.
  -- Cleared polynomial `H(t) = D(t)^3 * F(-t/D(t), -t^2/D(t))` of degree `≤ 6`.
  let H : Polynomial (ZMod p) :=
    C F.f30 * (-X) ^ 3 +
    C F.f21 * (-X) ^ 2 * (-X ^ 2) +
    C F.f12 * (-X) * (-X ^ 2) ^ 2 +
    C F.f03 * (-X ^ 2) ^ 3 +
    (C F.f20 * (-X) ^ 2 + C F.f11 * (-X) * (-X ^ 2) + C F.f02 * (-X ^ 2) ^ 2) * D +
    (C F.f10 * (-X) + C F.f01 * (-X ^ 2)) * D ^ 2 +
    C F.f00 * D ^ 3
  -- Step 1: `H ≠ 0` (otherwise dividing `F` by `g` in `X` and using `poly_disc_not_sq` yields `g ∣ F`).
  have hH_ne : H ≠ 0 := by
    intro hH0
    -- Explicit division of `F.toPoly` by `G = a X^2 + b Y X + (c Y^2 + Y)` in `X`:
    let u := a⁻¹ * F.f30
    let v := a⁻¹ * (F.f21 - b * u)
    let w := a⁻¹ * F.f20
    let G : Polynomial (Polynomial (ZMod p)) :=
      C (C a) * X ^ 2 + C (C b * X) * X + C (C c * X ^ 2 + X)
    let L : Polynomial (Polynomial (ZMod p)) := C (C u) * X + C (C v * X + C w)
    let R1 : Polynomial (ZMod p) :=
      C (F.f12 - b * v - c * u) * X ^ 2 + C (F.f11 - b * w - u) * X + C F.f10
    let R0 : Polynomial (ZMod p) :=
      C (F.f03 - c * v) * X ^ 3 + C (F.f02 - c * w - v) * X ^ 2 + C (F.f01 - w) * X + C F.f00
    have hdiv : F.toPoly = G * L + C R1 * X + C R0 := by
      simp only [BivCubic.toPoly, G, L, R1, R0, C_add, C_mul, C_sub, C_pow]
      have hu : a * u = F.f30 := by simp only [u]; field_simp [ha]
      have hv : a * v + b * u = F.f21 := by simp only [v]; field_simp [ha]; ring
      have hw : a * w = F.f20 := by simp only [w]; field_simp [ha]
      have h1 : C (C a) * C (C u) = C (C F.f30) := by rw [← C_mul, ← C_mul, hu]
      have h2 : C (C a) * C (C v) + C (C b) * C (C u) = C (C F.f21) := by
        simp only [← C_mul, ← C_add, hv]
      have h3 : C (C a) * C (C w) = C (C F.f20) := by rw [← C_mul, ← C_mul, hw]
      linear_combination -h1 * X ^ 3 - h2 * C X * X ^ 2 - h3 * X ^ 2
    -- Substitute `X = -t / D(t)`, `Y = -t^2 / D(t)` (cleared by `D^3`): `G` vanishes identically,
    -- leaving `(-t) * (D^2 R1(-t^2/D)) + D^3 R0(-t^2/D) = H(t) = 0`.
    let R1_ev : Polynomial (ZMod p) :=
      C (R1.coeff 2) * (-X ^ 2) ^ 2 + C (R1.coeff 1) * (-X ^ 2) * D + C (R1.coeff 0) * D ^ 2
    let R0_ev : Polynomial (ZMod p) :=
      C (R0.coeff 3) * (-X ^ 2) ^ 3 + C (R0.coeff 2) * (-X ^ 2) ^ 2 * D +
      C (R0.coeff 1) * (-X ^ 2) * D ^ 2 + C (R0.coeff 0) * D ^ 3
    have hrem_zero : (-X) * R1_ev + R0_ev = 0 := by
      have hR1_c : R1.coeff 2 = F.f12 - b * v - c * u ∧ R1.coeff 1 = F.f11 - b * w - u ∧
          R1.coeff 0 = F.f10 := by
        have h := BivCubic.coeff_cubic_poly (0 : ZMod p) (F.f12 - b * v - c * u) (F.f11 - b * w - u) F.f10
        simp only [map_zero, zero_mul, zero_add] at h
        exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
      have hR0_c : R0.coeff 3 = F.f03 - c * v ∧ R0.coeff 2 = F.f02 - c * w - v ∧
          R0.coeff 1 = F.f01 - w ∧ R0.coeff 0 = F.f00 :=
        BivCubic.coeff_cubic_poly _ _ _ _
      have hu : a * u = F.f30 := by simp only [u]; field_simp [ha]
      have hv : a * v + b * u = F.f21 := by simp only [v]; field_simp [ha]; ring
      have hw : a * w = F.f20 := by simp only [w]; field_simp [ha]
      have heq : (-X) * R1_ev + R0_ev = H := by
        simp only [R1_ev, R0_ev, H, hR1_c.1, hR1_c.2.1, hR1_c.2.2,
          hR0_c.1, hR0_c.2.1, hR0_c.2.2.1, hR0_c.2.2.2, D, map_sub, map_mul]
        have hcu : C a * C u = C F.f30 := by rw [← map_mul, hu]
        have hcv : C a * C v + C b * C u = C F.f21 := by rw [← map_mul, ← map_mul, ← map_add, hv]
        have hcw : C a * C w = C F.f20 := by rw [← map_mul, hw]
        linear_combination (-X) ^ 3 * hcu + (-X) ^ 2 * (-X ^ 2) * hcv +
          (-X) ^ 2 * (C a + C b * X + C c * X ^ 2) * hcw
      rw [heq, hH0]
    -- Eliminate `-X` using `(-X)^2 * D = (-X^2) * D` and `a (-X)^2 + b (-X)(-X^2) + (c (-X^2)^2 + (-X^2) D) = 0`:
    -- From `R0_ev = X * R1_ev`, we get `a R0_ev^2 - b (-X^2) R0_ev R1_ev + (c (-X^2)^2 + (-X^2) D) R1_ev^2 = 0`!
    let P_Y : Polynomial (ZMod p) :=
      C a * R0 ^ 2 - C b * X * R0 * R1 + (C c * X ^ 2 + X) * R1 ^ 2
    have hP_deg : P_Y.natDegree ≤ 6 := by
      simp only [P_Y, R0, R1]
      compute_degree!
    -- Show `∑_{k ≤ 6} P_Y.coeff k * (-X^2)^k * D^(6 - k) = 0`!
    have hP_eval0 : (∑ k ∈ Finset.range 7, C (P_Y.coeff k) * (-X ^ 2) ^ k * D ^ (6 - k)) = 0 := by
      let cl (d : ℕ) (Q : Polynomial (ZMod p)) : Polynomial (ZMod p) :=
        ∑ k ∈ Finset.range (d + 1), C (Q.coeff k) * (-X ^ 2) ^ k * D ^ (d - k)
      have hcl_add : ∀ d Q₁ Q₂, cl d (Q₁ + Q₂) = cl d Q₁ + cl d Q₂ := by
        intro d Q₁ Q₂; simp only [cl, coeff_add, map_add, add_mul, Finset.sum_add_distrib]
      have hcl_sub : ∀ d Q₁ Q₂, cl d (Q₁ - Q₂) = cl d Q₁ - cl d Q₂ := by
        intro d Q₁ Q₂; simp only [cl, coeff_sub, map_sub, sub_mul, Finset.sum_sub_distrib]
      have hcl_C_mul : ∀ d r Q, cl d (C r * Q) = C r * cl d Q := by
        intro d r Q; simp only [cl, coeff_C_mul, map_mul, Finset.mul_sum, mul_assoc]
      have hcl_X_mul : ∀ d Q, cl (d + 1) (X * Q) = (-X ^ 2) * cl d Q := by
        intro d Q
        dsimp only [cl]
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [coeff_X_mul_zero, map_zero, zero_mul, add_zero, coeff_X_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ, Nat.succ_sub_succ]; ring
      have hcl_C : ∀ d r, cl d (C r) = C r * D ^ d := by
        intro d r
        simp only [cl]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk0; simp [coeff_C, hk0]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos d))
      have hcl_shift : ∀ d Q, Q.natDegree ≤ d → cl (d + 1) Q = D * cl d Q := by
        intro d Q hdeg
        dsimp only [cl]
        rw [Finset.sum_range_succ, Finset.mul_sum]
        have htop : Q.coeff (d + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        rw [htop, map_zero, zero_mul, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : d + 1 - k = (d - k) + 1 := by omega
        rw [hsub, pow_succ]; ring
      have hcl_mul : ∀ d₁ d₂ Q₁ Q₂, Q₁.natDegree ≤ d₁ → Q₂.natDegree ≤ d₂ →
          cl (d₁ + d₂) (Q₁ * Q₂) = cl d₁ Q₁ * cl d₂ Q₂ := by
        intro d₁
        induction d₁ with
        | zero =>
          intro d₂ Q₁ Q₂ h1 _
          have hQ1 : Q₁ = C (Q₁.coeff 0) := by
            ext n; rcases n with _ | n
            · simp
            · simp [coeff_eq_zero_of_natDegree_lt (by omega : Q₁.natDegree < n + 1)]
          rw [hQ1, zero_add, hcl_C_mul, hcl_C, pow_zero, mul_one]
        | succ d₁ ih =>
          intro d₂ Q₁ Q₂ h1 h2
          let Q₁' := Q₁.divX
          have hQ1 : Q₁ = X * Q₁' + C (Q₁.coeff 0) := (Polynomial.X_mul_divX_add Q₁).symm
          have hQ1'deg : Q₁'.natDegree ≤ d₁ := by
            by_cases h0 : Q₁' = 0
            · simp [h0]
            · have hdegX : (X * Q₁').natDegree = Q₁'.natDegree + 1 := natDegree_X_mul h0
              have hle : (X * Q₁').natDegree ≤ Q₁.natDegree := by
                have := congrArg natDegree (Polynomial.X_mul_divX_add Q₁)
                by_contra hlt; push Not at hlt
                have hgt : (C (Q₁.coeff 0)).natDegree < (X * Q₁').natDegree := by
                  simp only [natDegree_C]; omega
                rw [natDegree_add_eq_left_of_natDegree_lt hgt] at this
                omega
              omega
          have hshift : cl (d₁ + 1 + d₂) (C (Q₁.coeff 0) * Q₂) =
              C (Q₁.coeff 0) * D ^ (d₁ + 1) * cl d₂ Q₂ := by
            rw [hcl_C_mul]
            have hpow : ∀ m, cl (m + d₂) Q₂ = D ^ m * cl d₂ Q₂ := by
              intro m
              induction m with
              | zero => simp
              | succ m ihm =>
                have : m + 1 + d₂ = (m + d₂) + 1 := by omega
                rw [this, hcl_shift (m + d₂) Q₂ (by omega), ihm, pow_succ]; ring
            rw [hpow (d₁ + 1)]; ring
          calc cl (d₁ + 1 + d₂) (Q₁ * Q₂)
              = cl (d₁ + 1 + d₂) (X * (Q₁' * Q₂) + C (Q₁.coeff 0) * Q₂) := by
                  congr 1; (conv_lhs => rw [hQ1]); ring
            _ = cl ((d₁ + d₂) + 1) (X * (Q₁' * Q₂)) + cl (d₁ + 1 + d₂) (C (Q₁.coeff 0) * Q₂) := by
                  rw [hcl_add, show d₁ + 1 + d₂ = (d₁ + d₂) + 1 by omega]
            _ = (-X ^ 2) * cl (d₁ + d₂) (Q₁' * Q₂) + C (Q₁.coeff 0) * D ^ (d₁ + 1) * cl d₂ Q₂ := by
                  rw [hcl_X_mul, hshift]
            _ = (-X ^ 2) * (cl d₁ Q₁' * cl d₂ Q₂) + C (Q₁.coeff 0) * D ^ (d₁ + 1) * cl d₂ Q₂ := by
                  rw [ih d₂ Q₁' Q₂ hQ1'deg h2]
            _ = ((-X ^ 2) * cl d₁ Q₁' + C (Q₁.coeff 0) * D ^ (d₁ + 1)) * cl d₂ Q₂ := by ring
            _ = (cl (d₁ + 1) (X * Q₁') + cl (d₁ + 1) (C (Q₁.coeff 0))) * cl d₂ Q₂ := by
                  rw [hcl_X_mul, hcl_C]
            _ = cl (d₁ + 1) Q₁ * cl d₂ Q₂ := by rw [← hcl_add, ← hQ1]
      have hR1_deg : R1.natDegree ≤ 2 := by
        refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
        exact (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ 2)
          ((natDegree_C_mul_X_le _).trans (by norm_num)))
      have hR0_deg : R0.natDegree ≤ 3 := by
        refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
        refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_X_le _).trans (by norm_num)))
        exact (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ 3)
          ((natDegree_C_mul_X_pow_le _ 2).trans (by norm_num)))
      have hcl_R0 : cl 3 R0 = R0_ev := by
        simp only [cl, R0_ev, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add, pow_zero, pow_one, mul_one]
        ring
      have hcl_R1 : cl 2 R1 = R1_ev := by
        simp only [cl, R1_ev, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add, pow_zero, pow_one, mul_one]
        ring
      have hcl_P : cl 6 P_Y =
          C a * R0_ev ^ 2 - C b * (-X ^ 2) * R0_ev * R1_ev +
          (C c * (-X ^ 2) ^ 2 + (-X ^ 2) * D) * R1_ev ^ 2 := by
        have h1 : cl 6 (C a * R0 ^ 2) = C a * R0_ev ^ 2 := by
          rw [hcl_C_mul, sq, show (6 : ℕ) = 3 + 3 by rfl, hcl_mul 3 3 R0 R0 hR0_deg hR0_deg,
            hcl_R0, ← sq]
        have h2 : cl 6 (C b * X * R0 * R1) = C b * (-X ^ 2) * R0_ev * R1_ev := by
          have hassoc : C b * X * R0 * R1 = C b * (X * (R0 * R1)) := by ring
          rw [hassoc, hcl_C_mul, show (6 : ℕ) = 5 + 1 by rfl, hcl_X_mul,
            show (5 : ℕ) = 3 + 2 by rfl, hcl_mul 3 2 R0 R1 hR0_deg hR1_deg, hcl_R0, hcl_R1]
          ring
        have h3 : cl 6 ((C c * X ^ 2 + X) * R1 ^ 2) =
            (C c * (-X ^ 2) ^ 2 + (-X ^ 2) * D) * R1_ev ^ 2 := by
          have hdeg_lin : (C c * X ^ 2 + X).natDegree ≤ 2 :=
            (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ 2) (by simp))
          have hdeg_R1sq : (R1 ^ 2).natDegree ≤ 4 :=
            (natDegree_pow_le).trans (by omega)
          rw [show (6 : ℕ) = 2 + 4 by rfl, hcl_mul 2 4 _ _ hdeg_lin hdeg_R1sq]
          have hcl_R1sq : cl 4 (R1 ^ 2) = R1_ev ^ 2 := by
            rw [sq, show (4 : ℕ) = 2 + 2 by rfl, hcl_mul 2 2 R1 R1 hR1_deg hR1_deg, hcl_R1, ← sq]
          have hcl_quad : cl 2 (C c * X ^ 2 + X) = C c * (-X ^ 2) ^ 2 + (-X ^ 2) * D := by
            have hX2 : cl 2 (X ^ 2) = (-X ^ 2) ^ 2 := by
              simp [cl, Finset.sum_range_succ, coeff_X_pow]
            have hX1 : cl 2 X = (-X ^ 2) * D := by
              simp [cl, Finset.sum_range_succ, coeff_X]
            rw [hcl_add, hcl_C_mul, hX2, hX1]
          rw [hcl_R1sq, hcl_quad]
        simp only [P_Y]
        rw [hcl_add, hcl_sub, h1, h2, h3]
      change cl 6 P_Y = 0
      rw [hcl_P]
      have hR0_eq : R0_ev = X * R1_ev := by linear_combination hrem_zero
      rw [hR0_eq]
      simp only [D]; ring
    have hPY0 : P_Y = 0 := poly_eval_neg_t2_div_D_eq_zero ha 6 P_Y hP_deg hP_eval0
    have hsq : (C (2 * a) * R0 - C b * X * R1) ^ 2 =
        (C (b ^ 2 - 4 * a * c) * X ^ 2 - C (4 * a) * X) * R1 ^ 2 := by
      have h4aP : C (4 * a) * P_Y = 0 := by rw [hPY0, mul_zero]
      simp only [P_Y, map_mul, map_sub, map_ofNat, map_pow] at h4aP ⊢
      linear_combination h4aP
    have hR10 : R1 = 0 := poly_disc_not_sq hp4 ha R0 R1 hsq
    have hR00 : R0 = 0 := by
      simp only [P_Y, hR10, mul_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hPY0
      have hsq0 : R0 ^ 2 = 0 := (mul_eq_zero.mp hPY0).resolve_left (C_ne_zero.mpr ha)
      exact eq_zero_of_pow_eq_zero hsq0
    rw [hR10, hR00, map_zero, zero_mul, add_zero, add_zero] at hdiv
    have huv : u ≠ 0 ∨ v ≠ 0 := by
      by_contra h0; push Not at h0
      have hGL : G * L = C (0 : Polynomial (ZMod p)) * X ^ 3 + C (C (a * w)) * X ^ 2 +
          C (C (b * w) * X) * X + C (C (c * w) * X ^ 2 + C w * X) := by
        simp only [G, L, h0.1, h0.2, map_zero, zero_mul, zero_add, C_add, C_mul]; ring
      have hdiv' : F.toPoly = C (0 : Polynomial (ZMod p)) * X ^ 3 + C (C (a * w)) * X ^ 2 +
          C (C (b * w) * X) * X + C (C (c * w) * X ^ 2 + C w * X) := hdiv.trans hGL
      have hcc := BivCubic.coeff_cubic_poly (0 : Polynomial (ZMod p)) (C (a * w))
        (C (b * w) * X) (C (c * w) * X ^ 2 + C w * X)
      have h30 : F.f30 = 0 := by
        rw [← F.toPoly_coeff_30, hdiv', hcc.1]; simp
      have h21 : F.f21 = 0 := by
        rw [← F.toPoly_coeff_21, hdiv', hcc.2.1]; simp [coeff_C]
      have h12 : F.f12 = 0 := by
        rw [← F.toPoly_coeff_12, hdiv', hcc.2.2.1]; simp [coeff_C_mul, coeff_X]
      have h03 : F.f03 = 0 := by
        rw [← F.toPoly_coeff_03, hdiv', hcc.2.2.2]
        have hq := (BivCubic.coeff_cubic_poly (0 : ZMod p) (c * w) w 0).1
        simpa only [map_zero, zero_mul, zero_add, add_zero] using hq
      rcases hF3 with h | h | h | h <;> exact h (by assumption)
    apply hF u v w huv a b c 0 1 0
    rw [hdiv, mul_comm]
    simp only [G, L, map_zero, zero_mul, zero_add, add_zero, map_one, one_mul]
  -- Step 2: `H.eval 0 = 0`, so `H = X * H₁` with `H₁ ≠ 0` and `natDegree H₁ ≤ 5` (and `≤ 4` if `(0, -c⁻¹)` is a root).
  have hH_eval0 : H.eval 0 = 0 := by
    simp [H, hF0]
  let H1 := H.divX
  have hH_eq : H = X * H1 := by
    have h := Polynomial.X_mul_divX_add H
    have hc0 : H.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hH_eval0
    rw [hc0, map_zero, add_zero] at h
    exact h.symm
  have hH1_ne : H1 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hH_eq; exact hH_ne hH_eq
  have hD_deg : D.natDegree ≤ 2 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_X_pow_le _ 2))
    exact (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_X_le _).trans (by norm_num)))
  have hH_deg : H.natDegree ≤ 6 := by
    simp only [H, D, hF0, map_zero, zero_mul, add_zero]
    compute_degree!
  have hH1_deg5 : H1.natDegree ≤ 5 := by
    have : H.natDegree = H1.natDegree + 1 := by rw [hH_eq, natDegree_X_mul hH1_ne]
    omega
  -- Compute `H.coeff 6 = -F.f03 + F.f02 * c - F.f01 * c^2`.
  have hH_coeff6 : H.coeff 6 = -F.f03 + F.f02 * c - F.f01 * c ^ 2 := by
    let low : Polynomial (ZMod p) :=
      C F.f30 * (-X) ^ 3 + C F.f21 * (-X) ^ 2 * (-X ^ 2) + C F.f12 * (-X) * (-X ^ 2) ^ 2 +
      (C F.f20 * (-X) ^ 2 + C F.f11 * (-X) * (-X ^ 2)) * D +
      C F.f02 * (-X ^ 2) ^ 2 * (C a + C b * X) +
      C F.f10 * (-X) * D ^ 2 +
      C F.f01 * (-X ^ 2) * ((C a + C b * X) ^ 2 + 2 * (C a + C b * X) * (C c * X ^ 2))
    have hH_exp : H = C (-F.f03 + F.f02 * c - F.f01 * c ^ 2) * X ^ 6 + low := by
      simp only [H, low, D, hF0, map_zero, zero_mul, add_zero, map_add, map_sub, map_neg, map_mul,
        map_pow]
      ring
    have hlow_deg : low.natDegree ≤ 5 := by
      simp only [low, D]
      compute_degree!
    rw [hH_exp, coeff_add, coeff_eq_zero_of_natDegree_lt (p := low) (by omega), add_zero,
      coeff_C_mul, coeff_X_pow_self, mul_one]
  -- Step 3: Partition solutions into `(0, 0)`, `{x = 0, y ≠ 0}`, and `{x ≠ 0}`.
  let Sol := Finset.univ.filter (fun z : ZMod p × ZMod p =>
    F.eval z.1 z.2 = 0 ∧ a * z.1 ^ 2 + b * z.1 * z.2 + c * z.2 ^ 2 + z.2 = 0)
  let S_zero := Sol.filter (fun z => z.1 = 0 ∧ z.2 = 0)
  let S_y := Sol.filter (fun z => z.1 = 0 ∧ z.2 ≠ 0)
  let S_nz := Sol.filter (fun z => z.1 ≠ 0)
  have hSol_le : Sol.card ≤ S_zero.card + S_y.card + S_nz.card := by
    have hsub : Sol ⊆ S_zero ∪ S_y ∪ S_nz := by
      intro z hz
      simp only [S_zero, S_y, S_nz, Finset.mem_union, Finset.mem_filter]
      by_cases hx : z.1 = 0
      · by_cases hy : z.2 = 0
        · exact Or.inl (Or.inl ⟨hz, hx, hy⟩)
        · exact Or.inl (Or.inr ⟨hz, hx, hy⟩)
      · exact Or.inr ⟨hz, hx⟩
    calc Sol.card ≤ (S_zero ∪ S_y ∪ S_nz).card := Finset.card_le_card hsub
      _ ≤ (S_zero ∪ S_y).card + S_nz.card := Finset.card_union_le _ _
      _ ≤ S_zero.card + S_y.card + S_nz.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hS0 : S_zero.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro z₁ h₁ z₂ h₂
    have hz₁ := (Finset.mem_filter.mp h₁).2
    have hz₂ := (Finset.mem_filter.mp h₂).2
    exact Prod.ext (hz₁.1.trans hz₂.1.symm) (hz₁.2.trans hz₂.2.symm)
  -- Map `S_nz` injectively into roots of `H1`: `(x, y) ↦ y * x⁻¹`.
  have hSnz : S_nz.card ≤ H1.natDegree := by
    have hinj : S_nz.card ≤ (Finset.univ.filter (fun t : ZMod p => H1.eval t = 0)).card := by
      refine Finset.card_le_card_of_injOn (fun z => z.2 * z.1⁻¹) ?_ ?_
      · intro ⟨x, y⟩ hz
        have hx0 : x ≠ 0 := (Finset.mem_filter.mp hz).2
        have hsol := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
        set t := y * x⁻¹
        have hy : y = t * x := by simp only [t]; field_simp [hx0]
        have hDt : D.eval t * x = -t := by
          have hg := hsol.2
          rw [hy] at hg
          have hmul : x * (a * x + b * t * x + c * t ^ 2 * x + t) = 0 := by linear_combination hg
          have h0 := (mul_eq_zero.mp hmul).resolve_left hx0
          simp only [D, eval_add, eval_mul, eval_pow, eval_C, eval_X]
          linear_combination h0
        have ht0 : t ≠ 0 := by
          intro ht; rw [ht, zero_mul] at hy
          have hg := hsol.2; rw [hy] at hg
          have : a * x ^ 2 = 0 := by linear_combination hg
          exact (mul_eq_zero.mp this).elim ha (pow_ne_zero 2 hx0)
        have hDne : D.eval t ≠ 0 := by
          intro hD0; rw [hD0, zero_mul] at hDt; exact ht0 (neg_eq_zero.mp hDt.symm)
        have hx_eq : x = -t * (D.eval t)⁻¹ := by
          have h1 : D.eval t * (D.eval t)⁻¹ = 1 := mul_inv_cancel₀ hDne
          linear_combination -x * h1 + (D.eval t)⁻¹ * hDt
        have hy_eq : y = -t ^ 2 * (D.eval t)⁻¹ := by
          rw [hy, hx_eq]; ring
        have hHev : H.eval t = (D.eval t) ^ 3 * F.eval x y := by
          rw [hx_eq, hy_eq]
          simp only [H, BivCubic.eval, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_neg]
          field_simp [hDne]; ring
        have hHt0 : H.eval t = 0 := by rw [hHev, hsol.1, mul_zero]
        have hH1t : t * H1.eval t = 0 := by
          have := congrArg (Polynomial.eval t) hH_eq
          simp only [eval_mul, eval_X] at this
          rw [← this, hHt0]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mul_eq_zero.mp hH1t).resolve_left ht0⟩
      · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ ht
        have hx₁ : x₁ ≠ 0 := (Finset.mem_filter.mp h₁).2
        have hx₂ : x₂ ≠ 0 := (Finset.mem_filter.mp h₂).2
        have hg₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2.2
        have hg₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2.2
        set t := y₁ * x₁⁻¹
        have ht' : y₂ * x₂⁻¹ = t := ht.symm
        have hy₁ : y₁ = t * x₁ := by simp only [t]; field_simp [hx₁]
        have hy₂ : y₂ = t * x₂ := by rw [← ht']; field_simp [hx₂]
        have hD₁ : D.eval t * x₁ = -t := by
          rw [hy₁] at hg₁
          have h0 := (mul_eq_zero.mp (by linear_combination hg₁ : x₁ * (a * x₁ + b * t * x₁ + c * t ^ 2 * x₁ + t) = 0)).resolve_left hx₁
          simp only [D, eval_add, eval_mul, eval_pow, eval_C, eval_X]; linear_combination h0
        have hD₂ : D.eval t * x₂ = -t := by
          rw [hy₂] at hg₂
          have h0 := (mul_eq_zero.mp (by linear_combination hg₂ : x₂ * (a * x₂ + b * t * x₂ + c * t ^ 2 * x₂ + t) = 0)).resolve_left hx₂
          simp only [D, eval_add, eval_mul, eval_pow, eval_C, eval_X]; linear_combination h0
        have ht0 : t ≠ 0 := by
          intro h; rw [h, zero_mul] at hy₁; rw [hy₁] at hg₁
          exact (mul_eq_zero.mp (by linear_combination hg₁ : a * x₁ ^ 2 = 0)).elim ha (pow_ne_zero 2 hx₁)
        have hDne : D.eval t ≠ 0 := by
          intro hD0; rw [hD0, zero_mul] at hD₁; exact ht0 (neg_eq_zero.mp hD₁.symm)
        have hx_eq : x₁ = x₂ := mul_left_cancel₀ hDne (hD₁.trans hD₂.symm)
        exact Prod.ext hx_eq (by rw [hy₁, hy₂, hx_eq])
    exact hinj.trans (card_roots_le_natDegree hH1_ne)
  by_cases hSy_empty : S_y = ∅
  · rw [hSy_empty, Finset.card_empty] at hSol_le
    change Sol.card ≤ 6; omega
  · -- `S_y` is nonempty: then `c ≠ 0`, `S_y` has size `≤ 1`, and `H.coeff 6 = 0` so `H1.natDegree ≤ 4`!
    obtain ⟨⟨x₀, y₀⟩, hSy0⟩ := Finset.nonempty_iff_ne_empty.mpr hSy_empty
    have hx₀ : x₀ = 0 := (Finset.mem_filter.mp hSy0).2.1
    have hy₀ : y₀ ≠ 0 := (Finset.mem_filter.mp hSy0).2.2
    have hsol₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hSy0).1).2
    have hcy : c * y₀ + 1 = 0 := by
      have hg := hsol₀.2; rw [hx₀] at hg
      have : y₀ * (c * y₀ + 1) = 0 := by linear_combination hg
      exact (mul_eq_zero.mp this).resolve_left hy₀
    have hc_ne : c ≠ 0 := by
      intro hc0; rw [hc0, zero_mul, zero_add] at hcy; exact one_ne_zero hcy
    have hSy1 : S_y.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro z₁ h₁ z₂ h₂
      have hz₁ := (Finset.mem_filter.mp h₁).2
      have hz₂ := (Finset.mem_filter.mp h₂).2
      have hg₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2.2
      have hg₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2.2
      rw [hz₁.1] at hg₁; rw [hz₂.1] at hg₂
      have hc1 : c * z₁.2 + 1 = 0 :=
        (mul_eq_zero.mp (by linear_combination hg₁ : z₁.2 * (c * z₁.2 + 1) = 0)).resolve_left hz₁.2
      have hc2 : c * z₂.2 + 1 = 0 :=
        (mul_eq_zero.mp (by linear_combination hg₂ : z₂.2 * (c * z₂.2 + 1) = 0)).resolve_left hz₂.2
      exact Prod.ext (hz₁.1.trans hz₂.1.symm) (mul_left_cancel₀ hc_ne (by linear_combination hc1 - hc2))
    have hcoeff6_0 : H.coeff 6 = 0 := by
      rw [hH_coeff6]
      have hF0y : F.f03 * y₀ ^ 3 + F.f02 * y₀ ^ 2 + F.f01 * y₀ = 0 := by
        have hF := hsol₀.1; simp only [BivCubic.eval, hx₀, hF0] at hF; linear_combination hF
      have hcy_eq : c = -y₀⁻¹ := by field_simp [hy₀]; linear_combination hcy
      rw [hcy_eq]
      have hmul : y₀ ^ 3 * (-F.f03 + F.f02 * (-y₀⁻¹) - F.f01 * (-y₀⁻¹) ^ 2) = 0 := by
        field_simp [hy₀]; linear_combination -hF0y
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hy₀)
    have hH_deg5 : H.natDegree ≤ 5 := by
      by_contra hlt; push Not at hlt
      have h6 : H.natDegree = 6 := by omega
      have hlead : H.coeff 6 ≠ 0 := by rw [← h6]; exact leadingCoeff_ne_zero.mpr hH_ne
      exact hlead hcoeff6_0
    have hH1_deg4 : H1.natDegree ≤ 4 := by
      have : H.natDegree = H1.natDegree + 1 := by rw [hH_eq, natDegree_X_mul hH1_ne]
      omega
    change Sol.card ≤ 6; omega

/-- Elementary Bézout bound (`≤ 6` points) for a bivariate cubic `F` of genuine degree 3 with no
`F_p`-linear factor and any nonzero bivariate quadratic/linear polynomial `g` over `ZMod p`
(`p ≡ 3 (mod 4)`). -/
theorem card_cubic_inter_quad_le_six [Fact p.Prime] (hp4 : p % 4 = 3)
    (F : BivCubic p) (hF3 : F.HasDeg3) (hF : F.NoLinearFactor)
    (g20 g11 g02 g10 g01 g00 : ZMod p)
    (hg_ne : g20 ≠ 0 ∨ g11 ≠ 0 ∨ g02 ≠ 0 ∨ g10 ≠ 0 ∨ g01 ≠ 0 ∨ g00 ≠ 0) :
    (Finset.univ.filter (fun z : ZMod p × ZMod p =>
      F.eval z.1 z.2 = 0 ∧
      g20 * z.1 ^ 2 + g11 * z.1 * z.2 + g02 * z.2 ^ 2 + g10 * z.1 + g01 * z.2 + g00 = 0)).card ≤ 6 := by
  set Sol := Finset.univ.filter (fun z : ZMod p × ZMod p =>
    F.eval z.1 z.2 = 0 ∧
    g20 * z.1 ^ 2 + g11 * z.1 * z.2 + g02 * z.2 ^ 2 + g10 * z.1 + g01 * z.2 + g00 = 0)
  by_cases hEmpty : Sol = ∅
  · rw [hEmpty]; simp
  · obtain ⟨⟨x₀, y₀⟩, hSol0⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have h0 := (Finset.mem_filter.mp hSol0).2
    -- Translate `(x, y) ↦ (x + x₀, y + y₀)` so `(0, 0)` is a common root!
    let F1 := F.compAffine 1 0 0 1 x₀ y₀
    have hdet1 : (1 : ZMod p) * 1 - 0 * 0 ≠ 0 := by norm_num
    have hF1_3 : F1.HasDeg3 := F.compAffine_hasDeg3 hF3 hdet1
    have hF1_nlf : F1.NoLinearFactor := F.compAffine_noLinearFactor hF hdet1
    have hF1_0 : F1.f00 = 0 := h0.1
    let g10' := 2 * g20 * x₀ + g11 * y₀ + g10
    let g01' := g11 * x₀ + 2 * g02 * y₀ + g01
    have hshift_card : Sol.card = (Finset.univ.filter (fun w : ZMod p × ZMod p =>
        F1.eval w.1 w.2 = 0 ∧
        g20 * w.1 ^ 2 + g11 * w.1 * w.2 + g02 * w.2 ^ 2 + g10' * w.1 + g01' * w.2 = 0)).card := by
      refine Finset.card_bij (fun z _ => (z.1 - x₀, z.2 - y₀)) ?_ ?_ ?_
      · intro ⟨x, y⟩ hz
        have hz' := (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [BivCubic.compAffine_eval]; simpa using hz'.1
        · simp only [g10', g01']; linear_combination hz'.2 - h0.2
      · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (sub_left_injective h.1) (sub_left_injective h.2)
      · intro ⟨u, v⟩ hw
        have hw' := (Finset.mem_filter.mp hw).2
        refine ⟨(u + x₀, v + y₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
        · have := hw'.1; rw [BivCubic.compAffine_eval] at this; simpa using this
        · simp only [g10', g01'] at hw'; linear_combination hw'.2 + h0.2
    rw [hshift_card]
    -- Case split on whether the shifted linear part `(g10', g01')` vanishes.
    by_cases hlin0 : g10' = 0 ∧ g01' = 0
    · rcases hlin0 with ⟨hg10', hg01'⟩
      -- Purely homogeneous quadratic `g20 u^2 + g11 u v + g02 v^2 = 0`, and `(g20, g11, g02) ≠ 0`!
      have hq_ne : g20 ≠ 0 ∨ g11 ≠ 0 ∨ g02 ≠ 0 := by
        by_contra hq0; push Not at hq0
        rcases hq0 with ⟨h20, h11, h02⟩
        have hg10 : g10 = 0 := by simp only [g10', h20, h11] at hg10'; linear_combination hg10'
        have hg01 : g01 = 0 := by simp only [g01', h11, h02] at hg01'; linear_combination hg01'
        have hg00 : g00 = 0 := by
          have := h0.2; simp only [h20, h11, h02, hg10, hg01] at this; linear_combination this
        rcases hg_ne with h | h | h | h | h | h <;> exact h (by assumption)
      simp only [hg10', hg01', zero_mul, add_zero]
      by_cases hg02 : g02 = 0
      · -- `u * (g20 u + g11 v) = 0`: union of two lines!
        have h2011 : g20 ≠ 0 ∨ g11 ≠ 0 := hq_ne.elim Or.inl (fun h => h.elim Or.inr (fun h2 => absurd hg02 h2))
        let L1 := Finset.univ.filter (fun w : ZMod p × ZMod p => F1.eval w.1 w.2 = 0 ∧ 1 * w.1 + 0 * w.2 + 0 = 0)
        let L2 := Finset.univ.filter (fun w : ZMod p × ZMod p => F1.eval w.1 w.2 = 0 ∧ g20 * w.1 + g11 * w.2 + 0 = 0)
        have hsub : Finset.univ.filter (fun w : ZMod p × ZMod p =>
            F1.eval w.1 w.2 = 0 ∧ g20 * w.1 ^ 2 + g11 * w.1 * w.2 + g02 * w.2 ^ 2 = 0) ⊆ L1 ∪ L2 := by
          intro ⟨u, v⟩ hw
          have hw' := (Finset.mem_filter.mp hw).2
          rw [hg02, zero_mul, add_zero] at hw'
          have hfac : u * (g20 * u + g11 * v) = 0 := by linear_combination hw'.2
          rcases mul_eq_zero.mp hfac with hu | hlin
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.1, by simp [hu]⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.1, by simpa using hlin⟩)
        calc _ ≤ (L1 ∪ L2).card := Finset.card_le_card hsub
          _ ≤ L1.card + L2.card := Finset.card_union_le _ _
          _ ≤ 3 + 3 := Nat.add_le_add (card_cubic_inter_line_le_three F1 hF1_nlf 1 0 0 (Or.inl one_ne_zero))
              (card_cubic_inter_line_le_three F1 hF1_nlf g20 g11 0 h2011)
      · -- `g02 ≠ 0`: every solution with `u ≠ 0` has `t = v/u` a root of `g02 t^2 + g11 t + g20 = 0` (`≤ 2` roots!).
        let R := Finset.univ.filter (fun t : ZMod p => g02 * t ^ 2 + g11 * t + g20 = 0)
        have hR_le : R.card ≤ 2 := by
          let q : Polynomial (ZMod p) := C g02 * X ^ 2 + C g11 * X + C g20
          have hq_ne' : q ≠ 0 := by
            intro h; have h2 : q.coeff 2 = 0 := by rw [h]; simp
            simp [q, coeff_X_pow, coeff_X, coeff_C] at h2; exact hg02 h2
          have hq_deg : q.natDegree ≤ 2 :=
            (natDegree_add_le _ _).trans (max_le
              ((natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ 2)
                ((natDegree_C_mul_X_le _).trans (by norm_num)))) (by simp))
          have hev : ∀ t : ZMod p, q.eval t = g02 * t ^ 2 + g11 * t + g20 := fun t => by simp [q]
          simpa [R, hev] using (card_roots_le_natDegree hq_ne').trans hq_deg
        by_cases hR0 : R = ∅
        · -- Only solution is `(0, 0)`!
          have hle1 : (Finset.univ.filter (fun w : ZMod p × ZMod p =>
              F1.eval w.1 w.2 = 0 ∧ g20 * w.1 ^ 2 + g11 * w.1 * w.2 + g02 * w.2 ^ 2 = 0)).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂
            have hzero : ∀ u v : ZMod p, g20 * u ^ 2 + g11 * u * v + g02 * v ^ 2 = 0 → u = 0 ∧ v = 0 := by
              intro u v hq
              by_cases hu : u = 0
              · subst hu; simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, zero_add] at hq
                exact ⟨rfl, sq_eq_zero_iff.mp ((mul_eq_zero.mp hq).resolve_left hg02)⟩
              · exfalso
                have hmem : v * u⁻¹ ∈ R := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  have hmul : u ^ 2 * (g02 * (v * u⁻¹) ^ 2 + g11 * (v * u⁻¹) + g20) = 0 := by
                    field_simp [hu]; linear_combination hq
                  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hu)
                rw [hR0] at hmem; simp at hmem
            have ⟨hu1, hv1⟩ := hzero u₁ v₁ (Finset.mem_filter.mp h₁).2.2
            have ⟨hu2, hv2⟩ := hzero u₂ v₂ (Finset.mem_filter.mp h₂).2.2
            exact Prod.ext (hu1.trans hu2.symm) (hv1.trans hv2.symm)
          omega
        · -- Every solution lies on `v - t u = 0` for some `t ∈ R`!
          have hsub : Finset.univ.filter (fun w : ZMod p × ZMod p =>
              F1.eval w.1 w.2 = 0 ∧ g20 * w.1 ^ 2 + g11 * w.1 * w.2 + g02 * w.2 ^ 2 = 0) ⊆
              R.biUnion (fun t => Finset.univ.filter (fun w : ZMod p × ZMod p =>
                F1.eval w.1 w.2 = 0 ∧ (-t) * w.1 + 1 * w.2 + 0 = 0)) := by
            intro ⟨u, v⟩ hw
            have hw' := (Finset.mem_filter.mp hw).2
            by_cases hu : u = 0
            · subst hu
              have hv : v = 0 := by
                simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, zero_add] at hw'
                exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hw'.2).resolve_left hg02)
              subst hv
              obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.mpr hR0
              exact Finset.mem_biUnion.mpr ⟨t₀, ht₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.1, by simp⟩⟩
            · refine Finset.mem_biUnion.mpr ⟨v * u⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.1, ?_⟩⟩
              · have hmul : u ^ 2 * (g02 * (v * u⁻¹) ^ 2 + g11 * (v * u⁻¹) + g20) = 0 := by
                  field_simp [hu]; linear_combination hw'.2
                exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hu)
              · field_simp [hu]; ring
          calc _ ≤ (R.biUnion _).card := Finset.card_le_card hsub
            _ ≤ ∑ t ∈ R, (Finset.univ.filter (fun w : ZMod p × ZMod p =>
                  F1.eval w.1 w.2 = 0 ∧ (-t) * w.1 + 1 * w.2 + 0 = 0)).card := Finset.card_biUnion_le
            _ ≤ ∑ _t ∈ R, 3 := Finset.sum_le_sum fun t _ =>
                  card_cubic_inter_line_le_three F1 hF1_nlf (-t) 1 0 (Or.inr one_ne_zero)
            _ = R.card * 3 := by simp
            _ ≤ 6 := by omega
    · -- Linear part `(g10', g01') ≠ (0, 0)`: change coordinates so the linear part becomes `y`!
      have hlin_ne : g10' ≠ 0 ∨ g01' ≠ 0 := by tauto
      -- Define invertible linear change `(u, v) = (a1 x + b1 y, c1 x + d1 y)` so `g10' u + g01' v = y`!
      have hreduce : ∀ (a1 b1 c1 d1 : ZMod p), a1 * d1 - b1 * c1 ≠ 0 →
          g10' * a1 + g01' * c1 = 0 → g10' * b1 + g01' * d1 = 1 →
          (Finset.univ.filter (fun w : ZMod p × ZMod p =>
            F1.eval w.1 w.2 = 0 ∧
            g20 * w.1 ^ 2 + g11 * w.1 * w.2 + g02 * w.2 ^ 2 + g10' * w.1 + g01' * w.2 = 0)).card ≤ 6 := by
        intro a1 b1 c1 d1 hdet hlin_x hlin_y
        let F2 := F1.compAffine a1 b1 c1 d1 0 0
        have hF2_3 : F2.HasDeg3 := F1.compAffine_hasDeg3 hF1_3 hdet
        have hF2_nlf : F2.NoLinearFactor := F1.compAffine_noLinearFactor hF1_nlf hdet
        have hF2_0 : F2.f00 = 0 := by simp [F2, BivCubic.compAffine, BivCubic.eval, hF1_0]
        let a := g20 * a1 ^ 2 + g11 * a1 * c1 + g02 * c1 ^ 2
        let b := 2 * g20 * a1 * b1 + g11 * (a1 * d1 + b1 * c1) + 2 * g02 * c1 * d1
        let c := g20 * b1 ^ 2 + g11 * b1 * d1 + g02 * d1 ^ 2
        have hbij : (Finset.univ.filter (fun w : ZMod p × ZMod p =>
            F1.eval w.1 w.2 = 0 ∧
            g20 * w.1 ^ 2 + g11 * w.1 * w.2 + g02 * w.2 ^ 2 + g10' * w.1 + g01' * w.2 = 0)).card =
            (Finset.univ.filter (fun z : ZMod p × ZMod p =>
              F2.eval z.1 z.2 = 0 ∧ a * z.1 ^ 2 + b * z.1 * z.2 + c * z.2 ^ 2 + z.2 = 0)).card := by
          symm
          refine Finset.card_bij (fun z _ => (a1 * z.1 + b1 * z.2, c1 * z.1 + d1 * z.2)) ?_ ?_ ?_
          · intro ⟨x, y⟩ hz
            have hz' := (Finset.mem_filter.mp hz).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · have := hz'.1; rw [BivCubic.compAffine_eval] at this; simpa using this
            · have hq : g20 * (a1 * x + b1 * y) ^ 2 + g11 * (a1 * x + b1 * y) * (c1 * x + d1 * y) +
                  g02 * (c1 * x + d1 * y) ^ 2 + g10' * (a1 * x + b1 * y) + g01' * (c1 * x + d1 * y) =
                  a * x ^ 2 + b * x * y + c * y ^ 2 + (g10' * a1 + g01' * c1) * x + (g10' * b1 + g01' * d1) * y := by
                simp only [a, b, c]; ring
              rw [hq, hlin_x, hlin_y, zero_mul, add_zero, one_mul]; exact hz'.2
          · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
            simp only [Prod.mk.injEq] at h
            have hx : x₁ = x₂ := by
              have : (a1 * d1 - b1 * c1) * (x₁ - x₂) = 0 := by linear_combination d1 * h.1 - b1 * h.2
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hdet)
            have hy : y₁ = y₂ := by
              have : (a1 * d1 - b1 * c1) * (y₁ - y₂) = 0 := by linear_combination -c1 * h.1 + a1 * h.2
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hdet)
            exact Prod.ext hx hy
          · intro ⟨u, v⟩ hw
            have hw' := (Finset.mem_filter.mp hw).2
            let Δ := (a1 * d1 - b1 * c1)⁻¹
            have hΔ : (a1 * d1 - b1 * c1) * Δ = 1 := mul_inv_cancel₀ hdet
            let x := (d1 * u - b1 * v) * Δ
            let y := (-c1 * u + a1 * v) * Δ
            have hrec1 : a1 * x + b1 * y = u := by simp only [x, y]; linear_combination u * hΔ
            have hrec2 : c1 * x + d1 * y = v := by simp only [x, y]; linear_combination v * hΔ
            refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Prod.ext hrec1 hrec2⟩
            · rw [BivCubic.compAffine_eval]; simpa [hrec1, hrec2] using hw'.1
            · have hq : g20 * (a1 * x + b1 * y) ^ 2 + g11 * (a1 * x + b1 * y) * (c1 * x + d1 * y) +
                  g02 * (c1 * x + d1 * y) ^ 2 + g10' * (a1 * x + b1 * y) + g01' * (c1 * x + d1 * y) =
                  a * x ^ 2 + b * x * y + c * y ^ 2 + (g10' * a1 + g01' * c1) * x + (g10' * b1 + g01' * d1) * y := by
                simp only [a, b, c]; ring
              rw [hrec1, hrec2, hlin_x, hlin_y, zero_mul, add_zero, one_mul] at hq
              rw [← hq]; exact hw'.2
        rw [hbij]
        by_cases ha : a = 0
        · -- `y * (b x + c y + 1) = 0`: union of at most 2 lines!
          simp only [ha, zero_mul, zero_add]
          let L1 := Finset.univ.filter (fun z : ZMod p × ZMod p => F2.eval z.1 z.2 = 0 ∧ 0 * z.1 + 1 * z.2 + 0 = 0)
          by_cases hbc : b = 0 ∧ c = 0
          · rcases hbc with ⟨hb0, hc0⟩
            have hsub : Finset.univ.filter (fun z : ZMod p × ZMod p =>
                F2.eval z.1 z.2 = 0 ∧ b * z.1 * z.2 + c * z.2 ^ 2 + z.2 = 0) ⊆ L1 := by
              intro z hz; have hz' := (Finset.mem_filter.mp hz).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'.1, by simpa [hb0, hc0] using hz'.2⟩
            exact ((Finset.card_le_card hsub).trans
              (card_cubic_inter_line_le_three F2 hF2_nlf 0 1 0 (Or.inr one_ne_zero))).trans (by norm_num)
          · have hbc_ne : b ≠ 0 ∨ c ≠ 0 := by tauto
            let L2 := Finset.univ.filter (fun z : ZMod p × ZMod p => F2.eval z.1 z.2 = 0 ∧ b * z.1 + c * z.2 + 1 = 0)
            have hsub : Finset.univ.filter (fun z : ZMod p × ZMod p =>
                F2.eval z.1 z.2 = 0 ∧ b * z.1 * z.2 + c * z.2 ^ 2 + z.2 = 0) ⊆ L1 ∪ L2 := by
              intro z hz; have hz' := (Finset.mem_filter.mp hz).2
              have hfac : z.2 * (b * z.1 + c * z.2 + 1) = 0 := by linear_combination hz'.2
              rcases mul_eq_zero.mp hfac with hy | hlin
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'.1, by simp [hy]⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'.1, hlin⟩)
            calc _ ≤ (L1 ∪ L2).card := Finset.card_le_card hsub
              _ ≤ L1.card + L2.card := Finset.card_union_le _ _
              _ ≤ 3 + 3 := Nat.add_le_add (card_cubic_inter_line_le_three F2 hF2_nlf 0 1 0 (Or.inr one_ne_zero))
                  (card_cubic_inter_line_le_three F2 hF2_nlf b c 1 hbc_ne)
        · exact card_cubic_inter_norm_conic_le_six hp4 F2 hF2_3 hF2_nlf hF2_0 a b c ha
      by_cases hg01 : g01' ≠ 0
      · exact hreduce 1 0 (-g10' * g01'⁻¹) g01'⁻¹
          (by simpa using inv_ne_zero hg01)
          (by field_simp [hg01]; ring)
          (by field_simp [hg01]; ring)
      · push Not at hg01
        have hg10 : g10' ≠ 0 := hlin_ne.resolve_right (not_not.mpr hg01)
        exact hreduce 0 g10'⁻¹ 1 0
          (by simp [inv_ne_zero hg10])
          (by simp [hg01])
          (by field_simp [hg10]; ring)

end BivariateCubicQuadratic

section Lemma1a

variable {p : ℕ}

/-- Restricting `N(x, y, z) + t - r` to an affine 2-plane `u(α, β) = u₀ + α • d₁ + β • d₂`
gives a `BivCubic p` with genuine degree 3 and no `F_p`-linear factor whenever `d₁, d₂` are
linearly independent in `F_p^4`. -/
lemma cubic_on_plane_hasDeg3_noLinearFactor [Fact p.Prime]
    (N : AnisotropicCubic p) (t : ZMod p) (u₀ d₁ d₂ : F4 p)
    (hli : ∀ a b : ZMod p, a • d₁ + b • d₂ = 0 → a = 0 ∧ b = 0) :
    ∃ F : BivCubic p, F.HasDeg3 ∧ F.NoLinearFactor ∧
      ∀ α β : ZMod p,
        F.eval α β =
          N.eval ((u₀ + α • d₁ + β • d₂) 0) ((u₀ + α • d₁ + β • d₂) 1) ((u₀ + α • d₁ + β • d₂) 2) +
          t - (u₀ + α • d₁ + β • d₂) 3 := by
  -- Extract explicit coefficients of `N(u₀ + α d₁ + β d₂) + t - (u₀ 3 + α d₁ 3 + β d₂ 3)`.
  let x0 := u₀ 0; let y0 := u₀ 1; let z0 := u₀ 2
  let x1 := d₁ 0; let y1 := d₁ 1; let z1 := d₁ 2
  let x2 := d₂ 0; let y2 := d₂ 1; let z2 := d₂ 2
  -- Helper: write the 10 coefficients directly without dividing by 3 (works for `p = 3` too!).
  let f30 := N.eval x1 y1 z1
  let f03 := N.eval x2 y2 z2
  let f21 := 3 * N.c300 * x1 ^ 2 * x2 + 3 * N.c030 * y1 ^ 2 * y2 + 3 * N.c003 * z1 ^ 2 * z2 +
    N.c210 * (x1 ^ 2 * y2 + 2 * x1 * x2 * y1) + N.c201 * (x1 ^ 2 * z2 + 2 * x1 * x2 * z1) +
    N.c120 * (x2 * y1 ^ 2 + 2 * x1 * y1 * y2) + N.c021 * (y1 ^ 2 * z2 + 2 * y1 * y2 * z1) +
    N.c102 * (x2 * z1 ^ 2 + 2 * x1 * z1 * z2) + N.c012 * (y2 * z1 ^ 2 + 2 * y1 * z1 * z2) +
    N.c111 * (x1 * y1 * z2 + x1 * y2 * z1 + x2 * y1 * z1)
  let f12 := 3 * N.c300 * x1 * x2 ^ 2 + 3 * N.c030 * y1 * y2 ^ 2 + 3 * N.c003 * z1 * z2 ^ 2 +
    N.c210 * (x2 ^ 2 * y1 + 2 * x1 * x2 * y2) + N.c201 * (x2 ^ 2 * z1 + 2 * x1 * x2 * z2) +
    N.c120 * (x1 * y2 ^ 2 + 2 * x2 * y1 * y2) + N.c021 * (y2 ^ 2 * z1 + 2 * y1 * y2 * z2) +
    N.c102 * (x1 * z2 ^ 2 + 2 * x2 * z1 * z2) + N.c012 * (y1 * z2 ^ 2 + 2 * y2 * z1 * z2) +
    N.c111 * (x2 * y2 * z1 + x2 * y1 * z2 + x1 * y2 * z2)
  let f20 := 3 * N.c300 * x1 ^ 2 * x0 + 3 * N.c030 * y1 ^ 2 * y0 + 3 * N.c003 * z1 ^ 2 * z0 +
    N.c210 * (x1 ^ 2 * y0 + 2 * x1 * x0 * y1) + N.c201 * (x1 ^ 2 * z0 + 2 * x1 * x0 * z1) +
    N.c120 * (x0 * y1 ^ 2 + 2 * x1 * y1 * y0) + N.c021 * (y1 ^ 2 * z0 + 2 * y1 * y0 * z1) +
    N.c102 * (x0 * z1 ^ 2 + 2 * x1 * z1 * z0) + N.c012 * (y0 * z1 ^ 2 + 2 * y1 * z1 * z0) +
    N.c111 * (x1 * y1 * z0 + x1 * y0 * z1 + x0 * y1 * z1)
  let f02 := 3 * N.c300 * x2 ^ 2 * x0 + 3 * N.c030 * y2 ^ 2 * y0 + 3 * N.c003 * z2 ^ 2 * z0 +
    N.c210 * (x2 ^ 2 * y0 + 2 * x2 * x0 * y2) + N.c201 * (x2 ^ 2 * z0 + 2 * x2 * x0 * z2) +
    N.c120 * (x0 * y2 ^ 2 + 2 * x2 * y2 * y0) + N.c021 * (y2 ^ 2 * z0 + 2 * y2 * y0 * z2) +
    N.c102 * (x0 * z2 ^ 2 + 2 * x2 * z2 * z0) + N.c012 * (y0 * z2 ^ 2 + 2 * y2 * z2 * z0) +
    N.c111 * (x2 * y2 * z0 + x2 * y0 * z2 + x0 * y2 * z2)
  let f11 := 6 * N.c300 * x0 * x1 * x2 + 6 * N.c030 * y0 * y1 * y2 + 6 * N.c003 * z0 * z1 * z2 +
    N.c210 * (2 * x0 * x1 * y2 + 2 * x0 * x2 * y1 + 2 * x1 * x2 * y0) +
    N.c201 * (2 * x0 * x1 * z2 + 2 * x0 * x2 * z1 + 2 * x1 * x2 * z0) +
    N.c120 * (2 * x0 * y1 * y2 + 2 * x1 * y0 * y2 + 2 * x2 * y0 * y1) +
    N.c021 * (2 * y0 * y1 * z2 + 2 * y0 * y2 * z1 + 2 * y1 * y2 * z0) +
    N.c102 * (2 * x0 * z1 * z2 + 2 * x1 * z0 * z2 + 2 * x2 * z0 * z1) +
    N.c012 * (2 * y0 * z1 * z2 + 2 * y1 * z0 * z2 + 2 * y2 * z0 * z1) +
    N.c111 * (x0 * y1 * z2 + x0 * y2 * z1 + x1 * y0 * z2 + x1 * y2 * z0 + x2 * y0 * z1 + x2 * y1 * z0)
  let f10 := 3 * N.c300 * x0 ^ 2 * x1 + 3 * N.c030 * y0 ^ 2 * y1 + 3 * N.c003 * z0 ^ 2 * z1 +
    N.c210 * (x0 ^ 2 * y1 + 2 * x0 * x1 * y0) + N.c201 * (x0 ^ 2 * z1 + 2 * x0 * x1 * z0) +
    N.c120 * (x1 * y0 ^ 2 + 2 * x0 * y0 * y1) + N.c021 * (y0 ^ 2 * z1 + 2 * y0 * y1 * z0) +
    N.c102 * (x1 * z0 ^ 2 + 2 * x0 * z0 * z1) + N.c012 * (y1 * z0 ^ 2 + 2 * y0 * z0 * z1) +
    N.c111 * (x0 * y0 * z1 + x0 * y1 * z0 + x1 * y0 * z0) - d₁ 3
  let f01 := 3 * N.c300 * x0 ^ 2 * x2 + 3 * N.c030 * y0 ^ 2 * y2 + 3 * N.c003 * z0 ^ 2 * z2 +
    N.c210 * (x0 ^ 2 * y2 + 2 * x0 * x2 * y0) + N.c201 * (x0 ^ 2 * z2 + 2 * x0 * x2 * z0) +
    N.c120 * (x2 * y0 ^ 2 + 2 * x0 * y0 * y2) + N.c021 * (y0 ^ 2 * z2 + 2 * y0 * y2 * z0) +
    N.c102 * (x2 * z0 ^ 2 + 2 * x0 * z0 * z2) + N.c012 * (y2 * z0 ^ 2 + 2 * y0 * z0 * z2) +
    N.c111 * (x0 * y0 * z2 + x0 * y2 * z0 + x2 * y0 * z0) - d₂ 3
  let f00 := N.eval x0 y0 z0 + t - u₀ 3
  let F : BivCubic p := ⟨f30, f21, f12, f03, f20, f11, f02, f10, f01, f00⟩
  have heval : ∀ α β : ZMod p,
      F.eval α β =
        N.eval ((u₀ + α • d₁ + β • d₂) 0) ((u₀ + α • d₁ + β • d₂) 1) ((u₀ + α • d₁ + β • d₂) 2) +
        t - (u₀ + α • d₁ + β • d₂) 3 := by
    intro α β
    simp only [F, BivCubic.eval, f30, f21, f12, f03, f20, f11, f02, f10, f01, f00,
      AnisotropicCubic.eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, x0, y0, z0, x1, y1, z1,
      x2, y2, z2]
    ring
  -- Check the homogeneous cubic part `H3(α, β) = N(α π d₁ + β π d₂)`:
  have hH3 : ∀ α β : ZMod p,
      f30 * α ^ 3 + f21 * α ^ 2 * β + f12 * α * β ^ 2 + f03 * β ^ 3 =
        N.eval (α * x1 + β * x2) (α * y1 + β * y2) (α * z1 + β * z2) := by
    intro α β
    simp only [f30, f21, f12, f03, AnisotropicCubic.eval]; ring
  -- Split on whether `π d₁, π d₂` are linearly independent in `F_p^3` or dependent!
  by_cases hdep : ∃ a b : ZMod p, (a ≠ 0 ∨ b ≠ 0) ∧
      a * x1 + b * x2 = 0 ∧ a * y1 + b * y2 = 0 ∧ a * z1 + b * z2 = 0
  · -- Vertical plane (`dim π_c(Π) = 1`): change basis so the vertical direction is `β`!
    rcases hdep with ⟨a, b, hab, hx, hy, hz⟩
    -- Pick `(c, d)` with `c * b - d * a = 1` (invertible linear change!).
    have hvert : ∀ c d : ZMod p, c * b - d * a ≠ 0 → F.HasDeg3 ∧ F.NoLinearFactor := by
      intro c d hdet
      -- Compose `F` with `(α, β) ↦ (c α + a β, d α + b β)`!
      let G := F.compAffine c a d b 0 0
      -- Since `a π d₁ + b π d₂ = 0`, `G(α, β) = P(α) - r₂ β` where `r₂ = a d₁ 3 + b d₂ 3 ≠ 0`
      -- and `P` has `α^3` coefficient `N(c π d₁ + d π d₂) ≠ 0`!
      have hr2 : a * d₁ 3 + b * d₂ 3 ≠ 0 := by
        intro hr
        have hcomb : a • d₁ + b • d₂ = 0 := by
          ext i; fin_cases i
          · exact hx
          · exact hy
          · exact hz
          · exact hr
        have ⟨ha0, hb0⟩ := hli a b hcomb
        exact hab.elim (fun h => h ha0) (fun h => h hb0)
      have hcd_ne : ¬ (c * x1 + d * x2 = 0 ∧ c * y1 + d * y2 = 0 ∧ c * z1 + d * z2 = 0) := by
        rintro ⟨hcx, hcy, hcz⟩
        -- Both `(a, b)` and `(c, d)` kill `(π d₁, π d₂)` with `c b - d a ≠ 0`, so `π d₁ = π d₂ = 0`!
        have hx1 : x1 = 0 := (mul_eq_zero.mp (by linear_combination b * hcx - d * hx : (c * b - d * a) * x1 = 0)).resolve_left hdet
        have hx2 : x2 = 0 := (mul_eq_zero.mp (by linear_combination c * hx - a * hcx : (c * b - d * a) * x2 = 0)).resolve_left hdet
        have hy1 : y1 = 0 := (mul_eq_zero.mp (by linear_combination b * hcy - d * hy : (c * b - d * a) * y1 = 0)).resolve_left hdet
        have hy2 : y2 = 0 := (mul_eq_zero.mp (by linear_combination c * hy - a * hcy : (c * b - d * a) * y2 = 0)).resolve_left hdet
        have hz1 : z1 = 0 := (mul_eq_zero.mp (by linear_combination b * hcz - d * hz : (c * b - d * a) * z1 = 0)).resolve_left hdet
        have hz2 : z2 = 0 := (mul_eq_zero.mp (by linear_combination c * hz - a * hcz : (c * b - d * a) * z2 = 0)).resolve_left hdet
        -- Then `d₁ = (0,0,0,d₁ 3)` and `d₂ = (0,0,0,d₂ 3)` are linearly dependent!
        have hcomb : (d₂ 3) • d₁ + (-d₁ 3) • d₂ = 0 := by
          ext i; fin_cases i
          · simp [x1, x2] at hx1 hx2; simp [hx1, hx2]
          · simp [y1, y2] at hy1 hy2; simp [hy1, hy2]
          · simp [z1, z2] at hz1 hz2; simp [hz1, hz2]
          · simp; ring
        have ⟨h20, h10⟩ := hli (d₂ 3) (-d₁ 3) hcomb
        have hd13 : d₁ 3 = 0 := neg_eq_zero.mp h10
        exact hr2 (by rw [hd13, h20]; ring)
      have hG_f30 : G.f30 ≠ 0 := by
        have hval : G.f30 = N.eval (c * x1 + d * x2) (c * y1 + d * y2) (c * z1 + d * z2) := by
          simp only [G, BivCubic.compAffine, F]; exact hH3 c d
        rw [hval]
        intro h0; exact hcd_ne (N.anisotropic _ _ _ h0)
      have hG_y : G.f21 = 0 ∧ G.f12 = 0 ∧ G.f03 = 0 ∧ G.f11 = 0 ∧ G.f02 = 0 ∧
          G.f01 = -(a * d₁ 3 + b * d₂ 3) := by
        -- Prove directly by algebraic expansion using `hx, hy, hz` (works even for `p = 3`!).
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [G, BivCubic.compAffine, F, f30, f21, f12, f03, AnisotropicCubic.eval]
          have hax : a * x1 = -(b * x2) := eq_neg_of_add_eq_zero_left hx
          have hay : a * y1 = -(b * y2) := eq_neg_of_add_eq_zero_left hy
          have haz : a * z1 = -(b * z2) := eq_neg_of_add_eq_zero_left hz
          linear_combination
            (3 * N.c300 * (c * x1 + d * x2) ^ 2 +
             N.c210 * 2 * (c * x1 + d * x2) * (c * y1 + d * y2) +
             N.c201 * 2 * (c * x1 + d * x2) * (c * z1 + d * z2) +
             N.c120 * (c * y1 + d * y2) ^ 2 +
             N.c102 * (c * z1 + d * z2) ^ 2 +
             N.c111 * (c * y1 + d * y2) * (c * z1 + d * z2)) * hx +
            (3 * N.c030 * (c * y1 + d * y2) ^ 2 +
             N.c210 * (c * x1 + d * x2) ^ 2 +
             N.c120 * 2 * (c * x1 + d * x2) * (c * y1 + d * y2) +
             N.c021 * 2 * (c * y1 + d * y2) * (c * z1 + d * z2) +
             N.c012 * (c * z1 + d * z2) ^ 2 +
             N.c111 * (c * x1 + d * x2) * (c * z1 + d * z2)) * hy +
            (3 * N.c003 * (c * z1 + d * z2) ^ 2 +
             N.c201 * (c * x1 + d * x2) ^ 2 +
             N.c021 * (c * y1 + d * y2) ^ 2 +
             N.c102 * 2 * (c * x1 + d * x2) * (c * z1 + d * z2) +
             N.c012 * 2 * (c * y1 + d * y2) * (c * z1 + d * z2) +
             N.c111 * (c * x1 + d * x2) * (c * y1 + d * y2)) * hz
        · simp only [G, BivCubic.compAffine, F, f30, f21, f12, f03, AnisotropicCubic.eval]
          linear_combination
            (3 * N.c300 * (c * x1 + d * x2) * (a * x1 + b * x2) +
             N.c210 * ((c * x1 + d * x2) * (a * y1 + b * y2) + (a * x1 + b * x2) * (c * y1 + d * y2)) +
             N.c201 * ((c * x1 + d * x2) * (a * z1 + b * z2) + (a * x1 + b * x2) * (c * z1 + d * z2)) +
             N.c120 * (c * y1 + d * y2) * (a * y1 + b * y2) +
             N.c102 * (c * z1 + d * z2) * (a * z1 + b * z2) +
             N.c111 * (c * y1 + d * y2) * (a * z1 + b * z2)) * hx +
            (3 * N.c030 * (c * y1 + d * y2) * (a * y1 + b * y2) +
             N.c210 * (c * x1 + d * x2) * (a * x1 + b * x2) +
             N.c120 * ((c * x1 + d * x2) * (a * y1 + b * y2) + (a * x1 + b * x2) * (c * y1 + d * y2)) +
             N.c021 * ((c * y1 + d * y2) * (a * z1 + b * z2) + (a * y1 + b * y2) * (c * z1 + d * z2)) +
             N.c012 * (c * z1 + d * z2) * (a * z1 + b * z2) +
             N.c111 * (c * z1 + d * z2) * (a * x1 + b * x2)) * hy +
            (3 * N.c003 * (c * z1 + d * z2) * (a * z1 + b * z2) +
             N.c201 * (c * x1 + d * x2) * (a * x1 + b * x2) +
             N.c021 * (c * y1 + d * y2) * (a * y1 + b * y2) +
             N.c102 * ((c * x1 + d * x2) * (a * z1 + b * z2) + (a * x1 + b * x2) * (c * z1 + d * z2)) +
             N.c012 * ((c * y1 + d * y2) * (a * z1 + b * z2) + (a * y1 + b * y2) * (c * z1 + d * z2)) +
             N.c111 * (c * x1 + d * x2) * (a * y1 + b * y2)) * hz
        · simp only [G, BivCubic.compAffine, F, f30, f21, f12, f03]
          rw [hH3 a b, hx, hy, hz]; simp [AnisotropicCubic.eval]
        · simp only [G, BivCubic.compAffine, F, f20, f11, f02]
          linear_combination
            (6 * N.c300 * x0 * (c * x1 + d * x2) +
             N.c210 * (2 * x0 * (c * y1 + d * y2) + 2 * y0 * (c * x1 + d * x2)) +
             N.c201 * (2 * x0 * (c * z1 + d * z2) + 2 * z0 * (c * x1 + d * x2)) +
             N.c120 * 2 * y0 * (c * y1 + d * y2) +
             N.c102 * 2 * z0 * (c * z1 + d * z2) +
             N.c111 * (y0 * (c * z1 + d * z2) + z0 * (c * y1 + d * y2))) * hx +
            (6 * N.c030 * y0 * (c * y1 + d * y2) +
             N.c210 * 2 * x0 * (c * x1 + d * x2) +
             N.c120 * (2 * x0 * (c * y1 + d * y2) + 2 * y0 * (c * x1 + d * x2)) +
             N.c021 * (2 * y0 * (c * z1 + d * z2) + 2 * z0 * (c * y1 + d * y2)) +
             N.c012 * 2 * z0 * (c * z1 + d * z2) +
             N.c111 * (x0 * (c * z1 + d * z2) + z0 * (c * x1 + d * x2))) * hy +
            (6 * N.c003 * z0 * (c * z1 + d * z2) +
             N.c201 * 2 * x0 * (c * x1 + d * x2) +
             N.c021 * 2 * y0 * (c * y1 + d * y2) +
             N.c102 * (2 * x0 * (c * z1 + d * z2) + 2 * z0 * (c * x1 + d * x2)) +
             N.c012 * (2 * y0 * (c * z1 + d * z2) + 2 * z0 * (c * y1 + d * y2)) +
             N.c111 * (x0 * (c * y1 + d * y2) + y0 * (c * x1 + d * x2))) * hz
        · simp only [G, BivCubic.compAffine, F, f20, f11, f02]
          linear_combination
            (3 * N.c300 * x0 * (a * x1 + b * x2) +
             N.c210 * (x0 * (a * y1 + b * y2) + y0 * (a * x1 + b * x2)) +
             N.c201 * (x0 * (a * z1 + b * z2) + z0 * (a * x1 + b * x2)) +
             N.c120 * y0 * (a * y1 + b * y2) +
             N.c102 * z0 * (a * z1 + b * z2) +
             N.c111 * y0 * (a * z1 + b * z2)) * hx +
            (3 * N.c030 * y0 * (a * y1 + b * y2) +
             N.c210 * x0 * (a * x1 + b * x2) +
             N.c120 * (x0 * (a * y1 + b * y2) + y0 * (a * x1 + b * x2)) +
             N.c021 * (y0 * (a * z1 + b * z2) + z0 * (a * y1 + b * y2)) +
             N.c012 * z0 * (a * z1 + b * z2) +
             N.c111 * z0 * (a * x1 + b * x2)) * hy +
            (3 * N.c003 * z0 * (a * z1 + b * z2) +
             N.c201 * x0 * (a * x1 + b * x2) +
             N.c021 * y0 * (a * y1 + b * y2) +
             N.c102 * (x0 * (a * z1 + b * z2) + z0 * (a * x1 + b * x2)) +
             N.c012 * (y0 * (a * z1 + b * z2) + z0 * (a * y1 + b * y2)) +
             N.c111 * x0 * (a * y1 + b * y2)) * hz
        · simp only [G, BivCubic.compAffine, F, f10, f01]
          linear_combination
            (3 * N.c300 * x0 ^ 2 + 2 * N.c210 * x0 * y0 + 2 * N.c201 * x0 * z0 +
             N.c120 * y0 ^ 2 + N.c102 * z0 ^ 2 + N.c111 * y0 * z0) * hx +
            (3 * N.c030 * y0 ^ 2 + N.c210 * x0 ^ 2 + 2 * N.c120 * x0 * y0 +
             2 * N.c021 * y0 * z0 + N.c012 * z0 ^ 2 + N.c111 * x0 * z0) * hy +
            (3 * N.c003 * z0 ^ 2 + N.c201 * x0 ^ 2 + N.c021 * y0 ^ 2 +
             2 * N.c102 * x0 * z0 + 2 * N.c012 * y0 * z0 + N.c111 * x0 * y0) * hz
      -- `G.toPoly = P(X) - r2 * C X` has `HasDeg3` and `NoLinearFactor`!
      have hG_nlf : G.NoLinearFactor := by
        intro u v w huv g20 g11 g02 g10 g01 g00 hfac
        have hexp : (C (C u) * X + C (C v * X + C w)) *
            (C (C g20) * X ^ 2 + C (C g11 * X + C g10) * X +
              C (C g02 * X ^ 2 + C g01 * X + C g00)) =
            C (C (u * g20)) * X ^ 3 +
            C (C (u * g11 + v * g20) * X + C (u * g10 + w * g20)) * X ^ 2 +
            C (C (u * g02 + v * g11) * X ^ 2 + C (u * g01 + v * g10 + w * g11) * X +
              C (u * g00 + w * g10)) * X +
            C (C (v * g02) * X ^ 3 + C (v * g01 + w * g02) * X ^ 2 +
              C (v * g00 + w * g01) * X + C (w * g00)) := by
          simp only [map_add, map_mul, map_pow]; ring
        rw [hexp] at hfac
        have hcc := BivCubic.coeff_cubic_poly
          (C (u * g20))
          (C (u * g11 + v * g20) * X + C (u * g10 + w * g20))
          (C (u * g02 + v * g11) * X ^ 2 + C (u * g01 + v * g10 + w * g11) * X + C (u * g00 + w * g10))
          (C (v * g02) * X ^ 3 + C (v * g01 + w * g02) * X ^ 2 + C (v * g00 + w * g01) * X + C (w * g00))
        have h3 : G.toPoly.coeff 3 = C (u * g20) := by rw [hfac, hcc.1]
        have h2 : G.toPoly.coeff 2 = C (u * g11 + v * g20) * X + C (u * g10 + w * g20) := by
          rw [hfac, hcc.2.1]
        have h1 : G.toPoly.coeff 1 = C (u * g02 + v * g11) * X ^ 2 +
            C (u * g01 + v * g10 + w * g11) * X + C (u * g00 + w * g10) := by
          rw [hfac, hcc.2.2.1]
        have h0 : G.toPoly.coeff 0 = C (v * g02) * X ^ 3 + C (v * g01 + w * g02) * X ^ 2 +
            C (v * g00 + w * g01) * X + C (w * g00) := by
          rw [hfac, hcc.2.2.2]
        have h30 : G.f30 = u * g20 := by
          have := congrArg (fun P => P.coeff 0) h3
          rw [G.toPoly_coeff_30] at this; simpa using this
        have hu : u ≠ 0 := fun h => hG_f30 (by rw [h30, h, zero_mul])
        have hg20 : g20 ≠ 0 := fun h => hG_f30 (by rw [h30, h, mul_zero])
        have h21 : u * g11 + v * g20 = 0 := by
          have := congrArg (fun P => P.coeff 1) h2
          rw [G.toPoly_coeff_21, hG_y.1] at this
          simpa [coeff_add, coeff_C_mul, coeff_X, coeff_C] using this.symm
        have h12 : u * g02 + v * g11 = 0 := by
          have := congrArg (fun P => P.coeff 2) h1
          rw [G.toPoly_coeff_12, hG_y.2.1] at this
          have hq := (BivCubic.coeff_cubic_poly (0 : ZMod p) (u * g02 + v * g11)
            (u * g01 + v * g10 + w * g11) (u * g00 + w * g10)).2.1
          simp only [map_zero, zero_mul, zero_add] at hq
          rw [hq] at this; exact this.symm
        have h03 : v * g02 = 0 := by
          have := congrArg (fun P => P.coeff 3) h0
          rw [G.toPoly_coeff_03, hG_y.2.2.1, (BivCubic.coeff_cubic_poly _ _ _ _).1] at this
          exact this.symm
        have h11 : u * g01 + v * g10 + w * g11 = 0 := by
          have := congrArg (fun P => P.coeff 1) h1
          rw [G.toPoly_coeff_1, hG_y.2.2.2.1] at this
          have hq1 := (BivCubic.coeff_cubic_poly (0 : ZMod p) G.f12 0 G.f10).2.2.1
          have hq2 := (BivCubic.coeff_cubic_poly (0 : ZMod p) (u * g02 + v * g11)
            (u * g01 + v * g10 + w * g11) (u * g00 + w * g10)).2.2.1
          simp only [map_zero, zero_mul, zero_add] at hq1 hq2 this
          rw [hq1, hq2] at this; exact this.symm
        have h02 : v * g01 + w * g02 = 0 := by
          have := congrArg (fun P => P.coeff 2) h0
          rw [G.toPoly_coeff_0, hG_y.2.2.2.2.1, (BivCubic.coeff_cubic_poly _ _ _ _).2.1,
            (BivCubic.coeff_cubic_poly _ _ _ _).2.1] at this
          exact this.symm
        have h01 : v * g00 + w * g01 = -(a * d₁ 3 + b * d₂ 3) := by
          have := congrArg (fun P => P.coeff 1) h0
          rw [G.toPoly_coeff_0, hG_y.2.2.2.2.2, (BivCubic.coeff_cubic_poly _ _ _ _).2.2.1,
            (BivCubic.coeff_cubic_poly _ _ _ _).2.2.1] at this
          exact this.symm
        have hv0 : v = 0 := by
          by_contra hv
          have hg02 : g02 = 0 := (mul_eq_zero.mp h03).resolve_left hv
          rw [hg02, mul_zero, zero_add] at h12
          have hg11 : g11 = 0 := (mul_eq_zero.mp h12).resolve_left hv
          rw [hg11, mul_zero, zero_add] at h21
          exact (mul_eq_zero.mp h21).elim hv hg20
        rw [hv0, zero_mul, add_zero] at h21 h12
        rw [hv0, zero_mul, zero_add] at h02 h01
        have h11' : u * g01 + w * g11 = 0 := by rw [hv0, zero_mul, add_zero] at h11; exact h11
        have hg11 : g11 = 0 := (mul_eq_zero.mp h21).resolve_left hu
        have hg02 : g02 = 0 := (mul_eq_zero.mp h12).resolve_left hu
        rw [hg11, mul_zero, add_zero] at h11'
        have hg01 : g01 = 0 := (mul_eq_zero.mp h11').resolve_left hu
        rw [hg01, mul_zero] at h01
        exact hr2 (by linear_combination h01)
      -- Pull `HasDeg3` and `NoLinearFactor` back from `G` to `F` via the inverse affine map!
      let Δ := (c * b - d * a)⁻¹
      have hdet_inv : (b * Δ) * (c * Δ) - (-a * Δ) * (-d * Δ) ≠ 0 := by
        have hΔ : (c * b - d * a) * Δ = 1 := mul_inv_cancel₀ hdet
        have : (b * Δ) * (c * Δ) - (-a * Δ) * (-d * Δ) = Δ := by linear_combination Δ * hΔ
        rw [this]; exact inv_ne_zero hdet
      have hback : (G.compAffine (b * Δ) (-a * Δ) (-d * Δ) (c * Δ) 0 0).toPoly = F.toPoly := by
        rw [← BivCubic.substPoly_toPoly, ← BivCubic.substPoly_toPoly]
        have hdet' : c * b - a * d ≠ 0 := by convert hdet using 1; ring
        have hinv := BivCubic.substPoly_comp_inv (a := c) (b := a) (c := d) (d := b) (e := 0) (f := 0) hdet' F.toPoly
        have hΔ_eq : (c * b - a * d)⁻¹ = Δ := by simp only [Δ]; congr 1; ring
        have he0 : -(b * (c * b - a * d)⁻¹ * 0 + -a * (c * b - a * d)⁻¹ * 0) = 0 := by ring
        have hf0 : -(-d * (c * b - a * d)⁻¹ * 0 + c * (c * b - a * d)⁻¹ * 0) = 0 := by ring
        dsimp only at hinv
        rw [he0, hf0, hΔ_eq] at hinv
        exact hinv
      have hG3 : G.HasDeg3 := Or.inl hG_f30
      have hF3_back : F.HasDeg3 := by
        have h3 := G.compAffine_hasDeg3 hG3 (e := 0) (f := 0) hdet_inv
        have h30 : (G.compAffine (b * Δ) (-a * Δ) (-d * Δ) (c * Δ) 0 0).f30 = F.f30 := by
          rw [← BivCubic.toPoly_coeff_30, hback, F.toPoly_coeff_30]
        have h21 : (G.compAffine (b * Δ) (-a * Δ) (-d * Δ) (c * Δ) 0 0).f21 = F.f21 := by
          rw [← BivCubic.toPoly_coeff_21, hback, F.toPoly_coeff_21]
        have h12 : (G.compAffine (b * Δ) (-a * Δ) (-d * Δ) (c * Δ) 0 0).f12 = F.f12 := by
          rw [← BivCubic.toPoly_coeff_12, hback, F.toPoly_coeff_12]
        have h03 : (G.compAffine (b * Δ) (-a * Δ) (-d * Δ) (c * Δ) 0 0).f03 = F.f03 := by
          rw [← BivCubic.toPoly_coeff_03, hback, F.toPoly_coeff_03]
        unfold BivCubic.HasDeg3 at h3 ⊢; rw [← h30, ← h21, ← h12, ← h03]; exact h3
      have hF_nlf_back : F.NoLinearFactor := by
        have hnlf := G.compAffine_noLinearFactor hG_nlf (e := 0) (f := 0) hdet_inv
        intro u v w huv g20 g11 g02 g10 g01 g00 hfac
        exact hnlf u v w huv g20 g11 g02 g10 g01 g00 (hback.trans hfac)
      exact ⟨hF3_back, hF_nlf_back⟩
    by_cases hb : b ≠ 0
    · obtain ⟨h3, hnlf⟩ := hvert 1 0 (by simpa using hb)
      exact ⟨F, h3, hnlf, heval⟩
    · push Not at hb
      have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
      obtain ⟨h3, hnlf⟩ := hvert 0 1 (by simp [ha])
      exact ⟨F, h3, hnlf, heval⟩
  · -- Non-vertical plane (`dim π_c(Π) = 2`): `H3(α, β) = N(α π d₁ + β π d₂)` has no nonzero root!
    push Not at hdep
    have hF3 : F.HasDeg3 := by
      left
      intro h0
      have ⟨hx, hy, hz⟩ := N.anisotropic x1 y1 z1 h0
      exact hdep 1 0 (Or.inl one_ne_zero) (by simpa using hx) (by simpa using hy) (by simpa using hz)
    have hF_nlf : F.NoLinearFactor := by
      intro u v w huv g20 g11 g02 g10 g01 g00 hfac
      have hexp : (C (C u) * X + C (C v * X + C w)) *
          (C (C g20) * X ^ 2 + C (C g11 * X + C g10) * X +
            C (C g02 * X ^ 2 + C g01 * X + C g00)) =
          C (C (u * g20)) * X ^ 3 +
          C (C (u * g11 + v * g20) * X + C (u * g10 + w * g20)) * X ^ 2 +
          C (C (u * g02 + v * g11) * X ^ 2 + C (u * g01 + v * g10 + w * g11) * X +
            C (u * g00 + w * g10)) * X +
          C (C (v * g02) * X ^ 3 + C (v * g01 + w * g02) * X ^ 2 +
            C (v * g00 + w * g01) * X + C (w * g00)) := by
        simp only [map_add, map_mul, map_pow]; ring
      rw [hexp] at hfac
      have hcc := BivCubic.coeff_cubic_poly
        (C (u * g20))
        (C (u * g11 + v * g20) * X + C (u * g10 + w * g20))
        (C (u * g02 + v * g11) * X ^ 2 + C (u * g01 + v * g10 + w * g11) * X + C (u * g00 + w * g10))
        (C (v * g02) * X ^ 3 + C (v * g01 + w * g02) * X ^ 2 + C (v * g00 + w * g01) * X + C (w * g00))
      have h30 : f30 = u * g20 := by
        have := congrArg (fun P => (P.coeff 3).coeff 0) hfac
        rw [F.toPoly_coeff_30, hcc.1, coeff_C_zero] at this; exact this
      have h21 : f21 = u * g11 + v * g20 := by
        have := congrArg (fun P => (P.coeff 2).coeff 1) hfac
        rw [F.toPoly_coeff_21, hcc.2.1] at this
        simpa [coeff_add, coeff_C_mul, coeff_X, coeff_C] using this
      have h12 : f12 = u * g02 + v * g11 := by
        have := congrArg (fun P => (P.coeff 1).coeff 2) hfac
        rw [F.toPoly_coeff_12, hcc.2.2.1] at this
        have hq := (BivCubic.coeff_cubic_poly (0 : ZMod p) (u * g02 + v * g11)
          (u * g01 + v * g10 + w * g11) (u * g00 + w * g10)).2.1
        simp only [map_zero, zero_mul, zero_add] at hq
        rw [hq] at this; exact this
      have h03 : f03 = v * g02 := by
        have := congrArg (fun P => (P.coeff 0).coeff 3) hfac
        rw [F.toPoly_coeff_03, hcc.2.2.2, (BivCubic.coeff_cubic_poly _ _ _ _).1] at this
        exact this
      -- Evaluate `H3` at `(α, β) = (-v, u) ≠ (0, 0)`: it vanishes!
      have hvan : N.eval ((-v) * x1 + u * x2) ((-v) * y1 + u * y2) ((-v) * z1 + u * z2) = 0 := by
        rw [← hH3 (-v) u, h30, h21, h12, h03]; ring
      have ⟨hx, hy, hz⟩ := N.anisotropic _ _ _ hvan
      have hne : -v ≠ 0 ∨ u ≠ 0 := by
        rcases huv with hu | hv
        · exact Or.inr hu
        · exact Or.inl (neg_ne_zero.mpr hv)
      exact hdep (-v) u hne hx hy hz
    exact ⟨F, hF3, hF_nlf, heval⟩

set_option maxHeartbeats 400000 in
/-- Lemma 1(a) (`subspace_three_bound`): for every prime `p ≡ 3 (mod 4)`, nonempty `T ⊆ F_p`,
and subspace `W ⊆ F_p^6` with `dim W ≥ 3`, `|{u ∈ V'_T : q_u ∈ W^⊥}| ≤ 6 |T|`. -/
theorem subspace_three_bound [Fact p.Prime] (hp4 : p % 4 = 3)
    (N : AnisotropicCubic p) (T : Finset (ZMod p)) (hT : T.Nonempty)
    (W : Submodule (ZMod p) (F6 p)) (hdim : 3 ≤ Module.finrank (ZMod p) W)
    [DecidablePred (fun u : F4 p => ∀ w ∈ W, L_form (qEmbed u) w = 0)] :
    ((VPrimeT N T).filter (fun u => ∀ w ∈ W, L_form (qEmbed u) w = 0)).card ≤ 6 * T.card := by
  have h2 := two_ne_zero_zmod hp4
  set Sol := (VPrimeT N T).filter (fun u => ∀ w ∈ W, L_form (qEmbed u) w = 0)
  -- Pick 3 linearly independent vectors `w₀, w₁, w₂ ∈ W`.
  let bW := Module.finBasis (ZMod p) W
  let i0 : Fin (Module.finrank (ZMod p) W) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank (ZMod p) W) := ⟨1, by omega⟩
  let i2 : Fin (Module.finrank (ZMod p) W) := ⟨2, by omega⟩
  let w : Fin 3 → F6 p := ![ (bW i0).1, (bW i1).1, (bW i2).1 ]
  have hw_mem : ∀ j : Fin 3, w j ∈ W := by
    intro j; fin_cases j <;> exact (bW _).2
  have hw_li : ∀ c : Fin 3 → ZMod p, c 0 • w 0 + c 1 • w 1 + c 2 • w 2 = 0 →
      c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
    intro c hc
    have hcomb : (Finsupp.linearCombination (ZMod p) bW)
        (Finsupp.single i0 (c 0) + Finsupp.single i1 (c 1) + Finsupp.single i2 (c 2)) = 0 := by
      apply Subtype.ext
      simp only [map_add, Finsupp.linearCombination_single, Submodule.coe_add, Submodule.coe_smul_of_tower,
        ZeroMemClass.coe_zero]
      exact hc
    have hzero := linearIndependent_iff.mp bW.linearIndependent
      (Finsupp.single i0 (c 0) + Finsupp.single i1 (c 1) + Finsupp.single i2 (c 2)) hcomb
    have h01 : i0 ≠ i1 := fun h => absurd (congrArg Fin.val h) (by norm_num)
    have h02 : i0 ≠ i2 := fun h => absurd (congrArg Fin.val h) (by norm_num)
    have h12 : i1 ≠ i2 := fun h => absurd (congrArg Fin.val h) (by norm_num)
    have hc0 := congrArg (fun f => f i0) hzero
    have hc1 := congrArg (fun f => f i1) hzero
    have hc2 := congrArg (fun f => f i2) hzero
    simp [Finsupp.single_apply, h01, h02, h12, h01.symm, h02.symm, h12.symm] at hc0 hc1 hc2
    exact ⟨hc0, hc1, hc2⟩
  -- Helper: linear part of `L_form (qEmbed u) v = 0` when `v 0 = 0`:
  -- `L_form (qEmbed u) v = -2(v 1 u 0 + v 2 u 1 + v 3 u 2 + v 5 u 3) - v 4`.
  have hL_a0 : ∀ (v : F6 p) (u : F4 p), v 0 = 0 →
      L_form (qEmbed u) v = -(2 * (v 1 * u 0 + v 2 * u 1 + v 3 * u 2 + v 5 * u 3) + v 4) := by
    intro v u hv0
    simp only [L_form, qEmbed, hv0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  -- Case split: does `v 0` vanish for all 3 vectors `w 0, w 1, w 2`?
  by_cases hall0 : w 0 0 = 0 ∧ w 1 0 = 0 ∧ w 2 0 = 0
  · -- Case 1: `e` does not appear in any of the 3 equations!
    let ψ : F4 p →ₗ[ZMod p] (Fin 3 → ZMod p) :=
      { toFun := fun u j => 2 * (w j 1 * u 0 + w j 2 * u 1 + w j 3 * u 2 + w j 5 * u 3)
        map_add' := fun u₁ u₂ => by ext j; simp; ring
        map_smul' := fun c u => by ext j; simp; ring }
    by_cases hEmpty : Sol = ∅
    · rw [hEmpty]; simp
    · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have hu₀_orth : ∀ j : Fin 3, L_form (qEmbed u₀) (w j) = 0 :=
        fun j => (Finset.mem_filter.mp hu₀).2 (w j) (hw_mem j)
      -- Since `Sol` is nonempty, `rank ψ = 3` (else a linear combination gives `w_comb = (0,0,0,0,e₀,0)` with `e₀ ≠ 0`, contradiction!).
      have hker1 : Module.finrank (ZMod p) (LinearMap.ker ψ) ≤ 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker ψ
        have hdim4 : Module.finrank (ZMod p) (F4 p) = 4 := by
          simp [F4, Module.finrank_pi]
        rw [hdim4] at hrn
        -- Show `LinearMap.range ψ = ⊤`, i.e., `finrank (range ψ) = 3`.
        have hsurj : Module.finrank (ZMod p) (LinearMap.range ψ) = 3 := by
          by_contra hne3
          have hlt : Module.finrank (ZMod p) (LinearMap.range ψ) < 3 := by
            have hle : Module.finrank (ZMod p) (LinearMap.range ψ) ≤ 3 := by
              calc Module.finrank (ZMod p) (LinearMap.range ψ)
                  ≤ Module.finrank (ZMod p) (Fin 3 → ZMod p) := Submodule.finrank_le _
                _ = 3 := by simp [Module.finrank_pi]
            omega
          -- Then the 3 rows `r_j = (w j 1, w j 2, w j 3, w j 5)` are linearly dependent!
          -- Wait: `ψ u j = 2 * dot (r_j, u)`, so `finrank (range ψ) < 3` implies `∃ c ≠ 0` with `∑ c_j (ψ u j) = 0` for all `u`!
          -- Use `Submodule.finrank_lt_finrank_of_lt` or dual functional on `Fin 3 → ZMod p`:
          have hne_top : LinearMap.range ψ ≠ ⊤ := by
            intro htop; rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hlt; omega
          obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range ψ) (lt_top_iff_ne_top.mpr hne_top)
          -- Represent `φ : (Fin 3 → ZMod p) →ₗ[ZMod p] ZMod p` by `c j := φ (Pi.single j 1)`.
          let c : Fin 3 → ZMod p := fun j => φ (Pi.single j 1)
          have hc_ne : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
            by_contra h0; push Not at h0
            apply hφ_ne; apply LinearMap.ext; intro x
            have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 := by
              ext j; fin_cases j <;> simp
            rw [hx]; simp [c, h0.1, h0.2.1, h0.2.2]
          have hφ_apply : ∀ y : Fin 3 → ZMod p, φ y = c 0 * y 0 + c 1 * y 1 + c 2 * y 2 := by
            intro y
            have hy : y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 + y 2 • Pi.single 2 1 := by
              ext j; fin_cases j <;> simp
            conv_lhs => rw [hy]
            simp only [map_add, map_smul, smul_eq_mul, c]; ring
          -- For every `u : F4 p`, `φ (ψ u) = 0`, so `v := c 0 • w 0 + c 1 • w 1 + c 2 • w 2` has `v 1 = v 2 = v 3 = v 5 = 0`!
          let v : F6 p := c 0 • w 0 + c 1 • w 1 + c 2 • w 2
          have hv0 : v 0 = 0 := by simp [v, hall0.1, hall0.2.1, hall0.2.2]
          have hv_mid : v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 5 = 0 := by
            have hall_u : ∀ u : F4 p, 2 * (v 1 * u 0 + v 2 * u 1 + v 3 * u 2 + v 5 * u 3) = 0 := by
              intro u
              have h0 : φ (ψ u) = 0 := hφ_ker (LinearMap.mem_range_self ψ u)
              rw [hφ_apply] at h0
              simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, v, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul] at h0 ⊢
              linear_combination h0
            refine ⟨?_, ?_, ?_, ?_⟩
            · exact (mul_eq_zero.mp (by simpa using hall_u ![1, 0, 0, 0])).resolve_left h2
            · exact (mul_eq_zero.mp (by simpa using hall_u ![0, 1, 0, 0])).resolve_left h2
            · exact (mul_eq_zero.mp (by simpa using hall_u ![0, 0, 1, 0])).resolve_left h2
            · exact (mul_eq_zero.mp (by simpa using hall_u ![0, 0, 0, 1])).resolve_left h2
          -- Also `L_form (qEmbed u₀) v = 0`, which gives `-v 4 = 0`, so `v = 0`, contradicting `hw_li`!
          have hv4 : v 4 = 0 := by
            have hLv : L_form (qEmbed u₀) v = 0 := by
              simp only [v, L_form_add_right, L_form_smul_right, hu₀_orth 0, hu₀_orth 1, hu₀_orth 2]
              ring
            rw [hL_a0 v u₀ hv0, hv_mid.1, hv_mid.2.1, hv_mid.2.2.1, hv_mid.2.2.2] at hLv
            linear_combination -hLv
          have hv_zero : v = 0 := by
            ext k; fin_cases k
            · exact hv0
            · exact hv_mid.1
            · exact hv_mid.2.1
            · exact hv_mid.2.2.1
            · exact hv4
            · exact hv_mid.2.2.2
          have ⟨hc0, hc1, hc2⟩ := hw_li c hv_zero
          rcases hc_ne with h | h | h <;> exact h (by assumption)
        omega
      -- Every `u ∈ Sol` satisfies `u - u₀ ∈ ker ψ`!
      have hmem_ker : ∀ u ∈ Sol, u - u₀ ∈ LinearMap.ker ψ := by
        intro u hu
        rw [LinearMap.mem_ker]
        ext j
        have h1 : L_form (qEmbed u) (w j) = 0 := (Finset.mem_filter.mp hu).2 (w j) (hw_mem j)
        have h2' := hu₀_orth j
        have hj0 : w j 0 = 0 := by fin_cases j <;> simp [hall0]
        rw [hL_a0 (w j) u hj0] at h1
        rw [hL_a0 (w j) u₀ hj0] at h2'
        simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.zero_apply]
        linear_combination h2' - h1
      by_cases hker0 : Module.finrank (ZMod p) (LinearMap.ker ψ) = 0
      · have hle1 : Sol.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro u₁ h₁ u₂ h₂
          have hbot : LinearMap.ker ψ = ⊥ := Submodule.finrank_eq_zero.mp hker0
          have hu1 : u₁ - u₀ = 0 := by rw [← Submodule.mem_bot (R := ZMod p), ← hbot]; exact hmem_ker u₁ h₁
          have hu2 : u₂ - u₀ = 0 := by rw [← Submodule.mem_bot (R := ZMod p), ← hbot]; exact hmem_ker u₂ h₂
          exact (sub_eq_zero.mp hu1).trans (sub_eq_zero.mp hu2).symm
        have hT1 : 1 ≤ T.card := hT.card_pos
        omega
      · have hker_eq1 : Module.finrank (ZMod p) (LinearMap.ker ψ) = 1 := by omega
        let bK := Module.finBasisOfFinrankEq (ZMod p) (LinearMap.ker ψ) hker_eq1
        let d : F4 p := (bK 0).1
        have hd_ne : d ≠ 0 := fun h => bK.ne_zero 0 (Subtype.ext h)
        have hsub_img : Sol ⊆ (Finset.univ.filter (fun s : ZMod p => u₀ + s • d ∈ VPrimeT N T)).image
            (fun s => u₀ + s • d) := by
          intro u hu
          have hker := hmem_ker u hu
          have hrep := bK.sum_repr ⟨u - u₀, hker⟩
          simp only [Fin.sum_univ_one] at hrep
          set s := bK.repr ⟨u - u₀, hker⟩ 0
          have hu_eq : u₀ + s • d = u := by
            have := congrArg Subtype.val hrep
            simp only [Submodule.coe_smul_of_tower] at this
            linear_combination this
          exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rw [hu_eq]; exact (Finset.mem_filter.mp hu).1⟩, hu_eq⟩
        calc Sol.card ≤ ((Finset.univ.filter (fun s : ZMod p => u₀ + s • d ∈ VPrimeT N T)).image
              (fun s => u₀ + s • d)).card := Finset.card_le_card hsub_img
          _ ≤ (Finset.univ.filter (fun s : ZMod p => u₀ + s • d ∈ VPrimeT N T)).card := Finset.card_image_le
          _ ≤ 3 * T.card := card_affine_line_inter_VPrimeT_le N T u₀ d hd_ne
          _ ≤ 6 * T.card := by omega
  · -- Case 2: at least one `w j 0 ≠ 0`. Gaussian elimination gives `v₀, v₁, v₂ ∈ W` with
    -- `v₀ 0 = 1`, `v₁ 0 = v₂ 0 = 0`, linearly independent!
    have hex0 : ∃ j₀ : Fin 3, w j₀ 0 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hall0 ⟨h0 0, h0 1, h0 2⟩
    rcases hex0 with ⟨j₀, hj₀⟩
    -- Build `v₀, v₁, v₂ ∈ W` with `v₀ 0 = 1`, `v₁ 0 = v₂ 0 = 0`, linearly independent.
    have hex_elim : ∃ v0 v1 v2 : F6 p, v0 ∈ W ∧ v1 ∈ W ∧ v2 ∈ W ∧
        v0 0 = 1 ∧ v1 0 = 0 ∧ v2 0 = 0 ∧
        (∀ c0 c1 c2 : ZMod p, c0 • v0 + c1 • v1 + c2 • v2 = 0 → c0 = 0 ∧ c1 = 0 ∧ c2 = 0) := by
      -- Permute `j₀` to position 0, scale by `(w j₀ 0)⁻¹`, and eliminate coordinate 0 from the other two!
      let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 j₀
      let u0 := (w (e 0) 0)⁻¹ • w (e 0)
      let u1 := w (e 1) - (w (e 1) 0) • u0
      let u2 := w (e 2) - (w (e 2) 0) • u0
      have he0 : w (e 0) 0 ≠ 0 := by simpa [e] using hj₀
      refine ⟨u0, u1, u2,
        W.smul_mem _ (hw_mem (e 0)),
        W.sub_mem (hw_mem (e 1)) (W.smul_mem _ (W.smul_mem _ (hw_mem (e 0)))),
        W.sub_mem (hw_mem (e 2)) (W.smul_mem _ (W.smul_mem _ (hw_mem (e 0)))),
        by simp [u0, inv_mul_cancel₀ he0],
        by simp [u1, u0, inv_mul_cancel₀ he0],
        by simp [u2, u0, inv_mul_cancel₀ he0], ?_⟩
      intro c0 c1 c2 hc
      have hc0 : c0 = 0 := by
        have h0 := congrFun hc 0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u0, u1, u2,
          Pi.sub_apply, inv_mul_cancel₀ he0, mul_one, sub_self, mul_zero, add_zero] at h0
        exact h0
      rw [hc0, zero_smul, zero_add] at hc
      -- Now `c1 • w (e 1) + c2 • w (e 2) + (-(c1 * w (e 1) 0 + c2 * w (e 2) 0) * (w (e 0) 0)⁻¹) • w (e 0) = 0`!
      let d : Fin 3 → ZMod p := fun k =>
        if k = e 1 then c1 else if k = e 2 then c2 else
          -(c1 * w (e 1) 0 + c2 * w (e 2) 0) * (w (e 0) 0)⁻¹
      have hd_comb : d 0 • w 0 + d 1 • w 1 + d 2 • w 2 = 0 := by
        have hsum : (∑ k : Fin 3, d k • w k) = ∑ k : Fin 3, d (e k) • w (e k) :=
          (Equiv.sum_comp e (fun k => d k • w k)).symm
        have hsum1 : d 0 • w 0 + d 1 • w 1 + d 2 • w 2 = ∑ k : Fin 3, d k • w k := by
          simp [Fin.sum_univ_three]
        rw [hsum1, hsum, Fin.sum_univ_three]
        have h01 : e 0 ≠ e 1 := fun h => absurd (e.injective h) (by decide)
        have h02 : e 0 ≠ e 2 := fun h => absurd (e.injective h) (by decide)
        have h12 : e 1 ≠ e 2 := fun h => absurd (e.injective h) (by decide)
        simp only [d, h01, h02, h12.symm, ite_true, ite_false]
        ext idx
        have hci := congrFun hc idx
        simp only [u0, u1, u2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hci ⊢
        linear_combination hci
      have ⟨hd0, hd1, hd2⟩ := hw_li d hd_comb
      have hd_all : ∀ k : Fin 3, d k = 0 := fun k => by fin_cases k <;> assumption
      have hc1 : c1 = 0 := by simpa [d] using hd_all (e 1)
      have hc2 : c2 = 0 := by
        have h21 : e 2 ≠ e 1 := fun h => absurd (e.injective h) (by decide)
        simpa [d, h21] using hd_all (e 2)
      exact ⟨hc0, hc1, hc2⟩
    rcases hex_elim with ⟨v0, v1, v2, hv0W, hv1W, hv2W, hv0_0, hv1_0, hv2_0, hv_li⟩
    by_cases hEmpty : Sol = ∅
    · rw [hEmpty]; simp
    · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have hu₀_v0 : L_form (qEmbed u₀) v0 = 0 := (Finset.mem_filter.mp hu₀).2 v0 hv0W
      have hu₀_v1 : L_form (qEmbed u₀) v1 = 0 := (Finset.mem_filter.mp hu₀).2 v1 hv1W
      have hu₀_v2 : L_form (qEmbed u₀) v2 = 0 := (Finset.mem_filter.mp hu₀).2 v2 hv2W
      -- Define `ψ₂ : F4 p →ₗ[ZMod p] (Fin 2 → ZMod p)` from `v1, v2`.
      let ψ₂ : F4 p →ₗ[ZMod p] (Fin 2 → ZMod p) :=
        { toFun := fun u =>
            ![2 * (v1 1 * u 0 + v1 2 * u 1 + v1 3 * u 2 + v1 5 * u 3),
              2 * (v2 1 * u 0 + v2 2 * u 1 + v2 3 * u 2 + v2 5 * u 3)]
          map_add' := fun u₁ u₂ => by ext j; fin_cases j <;> simp <;> ring
          map_smul' := fun c u => by ext j; fin_cases j <;> simp <;> ring }
      -- Show `finrank (ker ψ₂) = 2` (since `Sol` is nonempty, `rank ψ₂ = 2`).
      have hker2 : Module.finrank (ZMod p) (LinearMap.ker ψ₂) = 2 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker ψ₂
        have hdim4 : Module.finrank (ZMod p) (F4 p) = 4 := by simp [F4, Module.finrank_pi]
        rw [hdim4] at hrn
        have hsurj : Module.finrank (ZMod p) (LinearMap.range ψ₂) = 2 := by
          by_contra hne2
          have hle : Module.finrank (ZMod p) (LinearMap.range ψ₂) ≤ 2 := by
            calc Module.finrank (ZMod p) (LinearMap.range ψ₂)
                ≤ Module.finrank (ZMod p) (Fin 2 → ZMod p) := Submodule.finrank_le _
              _ = 2 := by simp [Module.finrank_pi]
          have hne_top : LinearMap.range ψ₂ ≠ ⊤ := by
            intro htop; rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hne2; exact hne2 rfl
          obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range ψ₂) (lt_top_iff_ne_top.mpr hne_top)
          let c1 := φ (Pi.single 0 1)
          let c2 := φ (Pi.single 1 1)
          have hc_ne : c1 ≠ 0 ∨ c2 ≠ 0 := by
            by_contra h0; push Not at h0
            apply hφ_ne; apply LinearMap.ext; intro x
            have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by ext j; fin_cases j <;> simp
            rw [hx]; simp [c1, c2, h0.1, h0.2]
          let v : F6 p := c1 • v1 + c2 • v2
          have hv_0 : v 0 = 0 := by simp [v, hv1_0, hv2_0]
          have hv_mid : v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 5 = 0 := by
            have hall_u : ∀ u : F4 p, 2 * (v 1 * u 0 + v 2 * u 1 + v 3 * u 2 + v 5 * u 3) = 0 := by
              intro u
              have h0 : φ (ψ₂ u) = 0 := hφ_ker (LinearMap.mem_range_self ψ₂ u)
              have hy : ψ₂ u = (ψ₂ u 0) • Pi.single 0 1 + (ψ₂ u 1) • Pi.single 1 1 := by
                ext j; fin_cases j <;> simp
              rw [hy, map_add, map_smul, map_smul] at h0
              simp only [smul_eq_mul, ψ₂, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
                Matrix.cons_val_one, v, Pi.add_apply, Pi.smul_apply] at h0 ⊢
              linear_combination h0
            refine ⟨?_, ?_, ?_, ?_⟩
            · exact (mul_eq_zero.mp (by simpa using hall_u ![1, 0, 0, 0])).resolve_left h2
            · exact (mul_eq_zero.mp (by simpa using hall_u ![0, 1, 0, 0])).resolve_left h2
            · exact (mul_eq_zero.mp (by simpa using hall_u ![0, 0, 1, 0])).resolve_left h2
            · exact (mul_eq_zero.mp (by simpa using hall_u ![0, 0, 0, 1])).resolve_left h2
          have hv4 : v 4 = 0 := by
            have hLv : L_form (qEmbed u₀) v = 0 := by
              simp only [v, L_form_add_right, L_form_smul_right, hu₀_v1, hu₀_v2]; ring
            rw [hL_a0 v u₀ hv_0, hv_mid.1, hv_mid.2.1, hv_mid.2.2.1, hv_mid.2.2.2] at hLv
            linear_combination -hLv
          have hv_zero : (0 : ZMod p) • v0 + c1 • v1 + c2 • v2 = 0 := by
            rw [zero_smul, zero_add]
            ext k; fin_cases k
            · exact hv_0
            · exact hv_mid.1
            · exact hv_mid.2.1
            · exact hv_mid.2.2.1
            · exact hv4
            · exact hv_mid.2.2.2
          have ⟨_, hc1, hc2⟩ := hv_li 0 c1 c2 hv_zero
          exact hc_ne.elim (fun h => h hc1) (fun h => h hc2)
        omega
      -- Pick a basis `{d₁, d₂}` of `ker ψ₂`; every `u ∈ Sol` has `u = u₀ + α • d₁ + β • d₂`.
      let bK := Module.finBasisOfFinrankEq (ZMod p) (LinearMap.ker ψ₂) hker2
      let d₁ : F4 p := (bK 0).1
      let d₂ : F4 p := (bK 1).1
      have hd_li : ∀ a b : ZMod p, a • d₁ + b • d₂ = 0 → a = 0 ∧ b = 0 := by
        intro a b hab
        have hcomb : (∑ i : Fin 2, (![a, b] i) • bK i) = 0 := by
          apply Subtype.ext; simpa [Fin.sum_univ_two, d₁, d₂] using hab
        have hlin := Fintype.linearIndependent_iff.mp bK.linearIndependent ![a, b] hcomb
        exact ⟨hlin 0, hlin 1⟩
      -- Expand `L_form (qEmbed (u₀ + α d₁ + β d₂)) v0` as a bivariate quadratic in `(α, β)`.
      -- Its degree-2 part is `-(Q d₁ * α^2 + 2 B d₁ d₂ * α β + Q d₂ * β^2) ≠ 0` by `witt_index_one`!
      let g20 := -Q d₁
      let g11 := -(2 * B d₁ d₂)
      let g02 := -Q d₂
      let g10 := -(2 * B u₀ d₁) - 2 * (v0 1 * d₁ 0 + v0 2 * d₁ 1 + v0 3 * d₁ 2 + v0 5 * d₁ 3)
      let g01 := -(2 * B u₀ d₂) - 2 * (v0 1 * d₂ 0 + v0 2 * d₂ 1 + v0 3 * d₂ 2 + v0 5 * d₂ 3)
      let g00 := L_form (qEmbed u₀) v0
      have hg_eval : ∀ α β : ZMod p,
          L_form (qEmbed (u₀ + α • d₁ + β • d₂)) v0 =
            g20 * α ^ 2 + g11 * α * β + g02 * β ^ 2 + g10 * α + g01 * β + g00 := by
        intro α β
        simp only [L_form, qEmbed, Q, B, hv0_0, g20, g11, g02, g10, g01, g00,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hg_ne : g20 ≠ 0 ∨ g11 ≠ 0 ∨ g02 ≠ 0 ∨ g10 ≠ 0 ∨ g01 ≠ 0 ∨ g00 ≠ 0 := by
        by_contra h0; push Not at h0
        have hQ1 : Q d₁ = 0 := neg_eq_zero.mp h0.1
        have hB12 : B d₁ d₂ = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h0.2.1)).resolve_left h2
        have hQ2 : Q d₂ = 0 := neg_eq_zero.mp h0.2.2.1
        have hd1_ne : d₁ ≠ 0 := fun h => by
          have ⟨h1, _⟩ := hd_li 1 0 (by simp [h]); exact one_ne_zero h1
        obtain ⟨c, hc⟩ := witt_index_one hp4 hQ1 hQ2 hB12 hd1_ne
        have ⟨_, h1⟩ := hd_li (-c) 1 (by rw [hc]; simp [neg_smul])
        exact one_ne_zero h1
      -- Every `u ∈ Sol` uniquely corresponds to `(α, β)` with `u = u₀ + α d₁ + β d₂`,
      -- `g(α, β) = 0`, and `F_t(α, β) = 0` for some `t ∈ T`!
      let St (t : ZMod p) := Finset.univ.filter (fun z : ZMod p × ZMod p =>
        N.eval ((u₀ + z.1 • d₁ + z.2 • d₂) 0) ((u₀ + z.1 • d₁ + z.2 • d₂) 1)
          ((u₀ + z.1 • d₁ + z.2 • d₂) 2) + t - (u₀ + z.1 • d₁ + z.2 • d₂) 3 = 0 ∧
        g20 * z.1 ^ 2 + g11 * z.1 * z.2 + g02 * z.2 ^ 2 + g10 * z.1 + g01 * z.2 + g00 = 0)
      have hsub_bi : Sol ⊆ T.biUnion (fun t => (St t).image (fun z => u₀ + z.1 • d₁ + z.2 • d₂)) := by
        intro u hu
        have huVT : u ∈ VPrimeT N T := (Finset.mem_filter.mp hu).1
        have hu_orth := (Finset.mem_filter.mp hu).2
        have hu_ker : u - u₀ ∈ LinearMap.ker ψ₂ := by
          rw [LinearMap.mem_ker]
          have h1 := hu_orth v1 hv1W; have h2' := hu_orth v2 hv2W
          rw [hL_a0 v1 u hv1_0] at h1; rw [hL_a0 v1 u₀ hv1_0] at hu₀_v1
          rw [hL_a0 v2 u hv2_0] at h2'; rw [hL_a0 v2 u₀ hv2_0] at hu₀_v2
          ext j; fin_cases j
          · change 2 * (v1 1 * (u 0 - u₀ 0) + v1 2 * (u 1 - u₀ 1) + v1 3 * (u 2 - u₀ 2) + v1 5 * (u 3 - u₀ 3)) = 0
            linear_combination hu₀_v1 - h1
          · change 2 * (v2 1 * (u 0 - u₀ 0) + v2 2 * (u 1 - u₀ 1) + v2 3 * (u 2 - u₀ 2) + v2 5 * (u 3 - u₀ 3)) = 0
            linear_combination hu₀_v2 - h2'
        have hrep := bK.sum_repr ⟨u - u₀, hu_ker⟩
        simp only [Fin.sum_univ_two] at hrep
        let α := bK.repr ⟨u - u₀, hu_ker⟩ 0
        let β := bK.repr ⟨u - u₀, hu_ker⟩ 1
        have hu_eq : u₀ + α • d₁ + β • d₂ = u := by
          ext j
          have hsub : α * d₁ j + β * d₂ j = u j - u₀ j := by
            have h := congrFun (congrArg Subtype.val hrep) j
            simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
              Pi.sub_apply, smul_eq_mul] at h
            exact h
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [add_assoc, hsub, add_sub_cancel]
        let t := u 3 - N.eval (u 0) (u 1) (u 2)
        have htT : t ∈ T := (Finset.mem_filter.mp huVT).2
        refine Finset.mem_biUnion.mpr ⟨t, htT, Finset.mem_image.mpr ⟨(α, β),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hu_eq⟩⟩
        · rw [hu_eq]; simp only [t]; ring
        · rw [← hg_eval α β, hu_eq]; exact hu_orth v0 hv0W
      calc Sol.card ≤ (T.biUnion (fun t => (St t).image (fun z => u₀ + z.1 • d₁ + z.2 • d₂))).card :=
            Finset.card_le_card hsub_bi
        _ ≤ ∑ t ∈ T, ((St t).image (fun z => u₀ + z.1 • d₁ + z.2 • d₂)).card := Finset.card_biUnion_le
        _ ≤ ∑ t ∈ T, (St t).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ _t ∈ T, 6 := by
            refine Finset.sum_le_sum fun t _ => ?_
            obtain ⟨F, hF3, hF_nlf, hFeval⟩ := cubic_on_plane_hasDeg3_noLinearFactor N t u₀ d₁ d₂ hd_li
            have hSt : St t = Finset.univ.filter (fun z : ZMod p × ZMod p =>
                F.eval z.1 z.2 = 0 ∧
                g20 * z.1 ^ 2 + g11 * z.1 * z.2 + g02 * z.2 ^ 2 + g10 * z.1 + g01 * z.2 + g00 = 0) :=
              Finset.filter_congr fun z _ => by rw [hFeval]
            rw [hSt]
            exact card_cubic_inter_quad_le_six hp4 F hF3 hF_nlf g20 g11 g02 g10 g01 g00 hg_ne
        _ = 6 * T.card := by simp [mul_comm]

end Lemma1a

end InfoTheory.PaperProofs.ExplicitRipMatricesBarriers
