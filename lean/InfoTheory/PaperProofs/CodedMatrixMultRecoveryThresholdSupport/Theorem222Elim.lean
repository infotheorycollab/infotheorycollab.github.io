import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.Theorem222Norm
import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.Theorem222Achiev
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Theorem 1 Converse — Part 2: Polynomial Elimination, Integrality, and Exact Resolution (Steps 5–6)

This module completes the proof of Theorem 1:
- Eliminates any 17-worker normalized `(2, 2, 2)` scheme with recovery threshold `8`,
- Proves `theorem_1_no_scheme_222_le8`: over every field `F`, no `(2, 2, 2)` scheme with
  `N ≥ 127` workers has recovery threshold `K ≤ 8`,
- Proves `theorem_1_kstar_222`: over every infinite field `F`, `K*_F(2, 2, 2) = 9`.
-/

namespace InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold

open Matrix Submodule Finset BigOperators Polynomial

section PolyHelpers

variable {K : Type*} [Field K]

/-- A polynomial of `natDegree ≤ d` vanishing on `M > d` pairwise distinct points is `0`. -/
lemma poly_eq_zero_of_eval_zero_inj {M d : ℕ} (hd : d < M)
    {t : Fin M → K} (ht : Function.Injective t)
    {p : Polynomial K} (hdeg : p.natDegree ≤ d) (heval : ∀ k : Fin M, p.eval (t k) = 0) :
    p = 0 := by
  by_contra hp
  classical
  have hsub : (Finset.univ.image t).val ⊆ p.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    rcases hx with ⟨k, _, rfl⟩
    exact (Polynomial.mem_roots hp).mpr (heval k)
  have hcard1 : (Finset.univ.image t).card ≤ p.roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
  have hcard2 : (Finset.univ.image t).card = M := by
    rw [Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]
  have hcard3 : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  omega

/-- The subspace of `Fin M → K` consisting of evaluations of polynomials of `natDegree ≤ d`
at `t : Fin M → K` has `finrank ≤ d + 1`. -/
def polyEvalSubspace {M : ℕ} (d : ℕ) (t : Fin M → K) : Submodule K (Fin M → K) :=
  Submodule.span K (Set.range fun r : Fin (d + 1) => fun k : Fin M => (t k) ^ (r : ℕ))

lemma eval_mem_polyEvalSubspace {M d : ℕ} (t : Fin M → K)
    {p : Polynomial K} (hdeg : p.natDegree ≤ d) :
    (fun k => p.eval (t k)) ∈ polyEvalSubspace d t := by
  have hexp : (fun k => p.eval (t k)) =
      ∑ r : Fin (d + 1), p.coeff r.val • (fun k : Fin M => (t k) ^ (r : ℕ)) := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
      ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i * (t k) ^ i)]
  rw [hexp]
  exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

lemma finrank_polyEvalSubspace_le {M d : ℕ} (t : Fin M → K) :
    Module.finrank K (polyEvalSubspace d t) ≤ d + 1 := by
  let g : (Fin (d + 1) → K) →ₗ[K] (Fin M → K) :=
    { toFun := fun c k => ∑ r : Fin (d + 1), c r * (t k) ^ (r : ℕ)
      map_add' := fun c1 c2 => by ext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _; ring }
  have hrange : LinearMap.range g = polyEvalSubspace d t := by
    ext v
    rw [LinearMap.mem_range, polyEvalSubspace, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩; refine ⟨c, ?_⟩; ext k; simp [g]
    · rintro ⟨c, rfl⟩; refine ⟨c, ?_⟩; ext k; simp [g]
  rw [← hrange]
  calc Module.finrank K (LinearMap.range g)
      ≤ Module.finrank K (Fin (d + 1) → K) := LinearMap.finrank_range_le g
    _ = d + 1 := by simp

lemma finrank_polyEvalSubspace_eq {M d : ℕ} (hd : d < M)
    {t : Fin M → K} (ht : Function.Injective t) :
    Module.finrank K (polyEvalSubspace d t) = d + 1 := by
  have hind : LinearIndependent K (fun r : Fin (d + 1) => fun k : Fin M => (t k) ^ (r : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    let p : Polynomial K := ∑ i : Fin (d + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    have hdeg : p.natDegree ≤ d := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le d, fun i _ => ?_⟩
      exact (Polynomial.natDegree_mul_le).trans (by simp; omega)
    have heval : ∀ k : Fin M, p.eval (t k) = 0 := by
      intro k
      have hk := congr_fun hc k
      have hev : p.eval (t k) = ∑ i : Fin (d + 1), c i * (t k) ^ (i : ℕ) := by
        dsimp only [p]
        change (Polynomial.evalRingHom (t k)) (∑ i : Fin (d + 1), _) = _
        rw [map_sum]
        apply Finset.sum_congr rfl; intro i _
        simp
      rw [hev]
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk
    have hp0 : p = 0 := poly_eq_zero_of_eval_zero_inj hd ht hdeg heval
    have hcoeff : p.coeff r.val = c r := by
      dsimp only [p]
      rw [← Polynomial.lcoeff_apply, map_sum]
      rw [Finset.sum_eq_single r]
      · simp [Polynomial.coeff_C_mul_X_pow]
      · intro i _ hi
        simp [Polynomial.coeff_C_mul_X_pow, Fin.val_ne_of_ne hi.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [← hcoeff, hp0, Polynomial.coeff_zero]
  unfold polyEvalSubspace
  rw [finrank_span_eq_card hind]
  simp

/-- Polynomial integrality (Step 5): over a field `K`, if `D ≠ 0` and
`A^2 + F_u * A * D - G * D^2 = 0` in `K[X]`, then `D ∣ A` and `X = A / D` satisfies
`X^2 + F_u * X - G = 0`. -/
lemma poly_integrality {D A F_u G : Polynomial K} (hD : D ≠ 0)
    (hR : A ^ 2 + F_u * A * D - G * D ^ 2 = 0) :
    ∃ X : Polynomial K, A = D * X ∧ X ^ 2 + F_u * X - G = 0 := by
  suffices h : ∀ n : ℕ, ∀ D A : Polynomial K, D.natDegree ≤ n → D ≠ 0 →
      A ^ 2 + F_u * A * D - G * D ^ 2 = 0 →
      ∃ X : Polynomial K, A = D * X ∧ X ^ 2 + F_u * X - G = 0 from
    h D.natDegree D A le_rfl hD hR
  intro n
  induction n with
  | zero =>
    intro D A hdeg hD hR
    have hD0 : D = Polynomial.C (D.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)
    have hc0 : D.coeff 0 ≠ 0 := by
      intro h; apply hD; rw [hD0, h, map_zero]
    let X := Polynomial.C (D.coeff 0)⁻¹ * A
    have hA : A = D * X := by
      dsimp only [X]
      symm
      nth_rw 1 [hD0]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
    refine ⟨X, hA, ?_⟩
    have hmul : D ^ 2 * (X ^ 2 + F_u * X - G) = 0 := by
      calc D ^ 2 * (X ^ 2 + F_u * X - G)
          = (D * X) ^ 2 + F_u * (D * X) * D - G * D ^ 2 := by ring
        _ = A ^ 2 + F_u * A * D - G * D ^ 2 := by rw [← hA]
        _ = 0 := hR
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hD)
  | succ n ih =>
    intro D A hdeg hD hR
    by_cases hunit : IsUnit D
    · have hdeg0 : D.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
      have hD0 : D = Polynomial.C (D.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : D.coeff 0 ≠ 0 := by intro h; apply hD; rw [hD0, h, map_zero]
      let X := Polynomial.C (D.coeff 0)⁻¹ * A
      have hA : A = D * X := by
        dsimp only [X]
        symm
        nth_rw 1 [hD0]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
      refine ⟨X, hA, ?_⟩
      have hmul : D ^ 2 * (X ^ 2 + F_u * X - G) = 0 := by
        calc D ^ 2 * (X ^ 2 + F_u * X - G)
            = (D * X) ^ 2 + F_u * (D * X) * D - G * D ^ 2 := by ring
          _ = A ^ 2 + F_u * A * D - G * D ^ 2 := by rw [← hA]
          _ = 0 := hR
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hD)
    · obtain ⟨p, hp_irr, hp_dvd_D⟩ := WfDvdMonoid.exists_irreducible_factor hunit hD
      have hp_ne : p ≠ 0 := hp_irr.ne_zero
      have hp_deg : 1 ≤ p.natDegree := by
        by_contra hlt
        have h0 : p.natDegree = 0 := by omega
        have hpC := Polynomial.eq_C_of_natDegree_eq_zero h0
        have hc0 : p.coeff 0 ≠ 0 := by intro h; apply hp_ne; rw [hpC, h, map_zero]
        exact hp_irr.not_isUnit (by rw [hpC]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
      rcases hp_dvd_D with ⟨D', hD_eq⟩
      have hD'_ne : D' ≠ 0 := fun h => hD (by rw [hD_eq, h, mul_zero])
      have hp_dvd_A2 : p ∣ A ^ 2 := by
        refine ⟨-(F_u * A * D' - G * p * D' ^ 2), ?_⟩
        have : A ^ 2 = -(F_u * A * D - G * D ^ 2) := eq_neg_of_add_eq_zero_left (by linear_combination hR)
        rw [this, hD_eq]; ring
      have hp_dvd_A : p ∣ A := by
        rw [sq] at hp_dvd_A2
        rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr).dvd_or_dvd hp_dvd_A2 with h | h <;> exact h
      rcases hp_dvd_A with ⟨A', hA_eq⟩
      have hR' : A' ^ 2 + F_u * A' * D' - G * D' ^ 2 = 0 := by
        have hmul : p ^ 2 * (A' ^ 2 + F_u * A' * D' - G * D' ^ 2) = 0 := by
          calc p ^ 2 * (A' ^ 2 + F_u * A' * D' - G * D' ^ 2)
              = (p * A') ^ 2 + F_u * (p * A') * (p * D') - G * (p * D') ^ 2 := by ring
            _ = A ^ 2 + F_u * A * D - G * D ^ 2 := by rw [← hA_eq, ← hD_eq]
            _ = 0 := hR
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hp_ne)
      have hdeg_D' : D'.natDegree ≤ n := by
        have hsum : D.natDegree = p.natDegree + D'.natDegree := by
          rw [hD_eq, Polynomial.natDegree_mul hp_ne hD'_ne]
        omega
      obtain ⟨X, hA', hX⟩ := ih D' A' hdeg_D' hD'_ne hR'
      refine ⟨X, ?_, hX⟩
      rw [hA_eq, hA', hD_eq, mul_assoc]

/-- Degree bound for `X` satisfying `X^2 + F_u * X - G = 0` with `deg F_u ≤ 4`, `deg G ≤ 6`. -/
lemma poly_integrality_deg_le_four {X F_u G : Polynomial K}
    (hX : X ^ 2 + F_u * X - G = 0)
    (hFu : F_u.natDegree ≤ 4) (hG : G.natDegree ≤ 6) :
    X.natDegree ≤ 4 := by
  by_contra hgt
  push Not at hgt
  have hXne : X ≠ 0 := by intro h; rw [h] at hgt; simp at hgt
  have hsq : (X ^ 2).natDegree = 2 * X.natDegree := by
    rw [sq, Polynomial.natDegree_mul hXne hXne]; omega
  have heq : X ^ 2 = -(F_u * X) + G := by
    rw [← sub_eq_zero]
    convert hX using 1
    ring
  have hrhs : (-(F_u * X) + G).natDegree ≤ max (4 + X.natDegree) 6 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le_max ?_ hG)
    rw [Polynomial.natDegree_neg]
    have hmul : (F_u * X).natDegree ≤ F_u.natDegree + X.natDegree := Polynomial.natDegree_mul_le
    omega
  rw [← heq, hsq] at hrhs
  omega

end PolyHelpers

section Step5And6

variable {K : Type*} [Field K]

/-- Normal-form `(2, 2, 2)` scheme on `M` workers:
`X k = !![1, a k; t k, b k]`, `Y k = !![c k, d k; 1, t k]`. -/
def normScheme {M : ℕ} (t a b c d : Fin M → K) : LinearCodedScheme K 2 2 2 M where
  X k := !![1, a k; t k, b k]
  Y k := !![c k, d k; 1, t k]

/-- On any normalized scheme of size `M ≥ 8` with pairwise distinct `t` and threshold `8`:
`tu ∉ H`, `finrank H = 4`, and `finrank (rowSpace S) = 8`. -/
lemma normScheme_dims {M : ℕ} (hM : 8 ≤ M)
    (t a b c d : Fin M → K) (ht : Function.Injective t)
    (hS : (normScheme t a b c d).HasRecoveryThreshold 8) :
    let S := normScheme t a b c d
    ∃ (L : rowSpace S →ₗ[K] Matrix (Fin 2) (Fin 2) K),
      (∀ u v w z : Fin 2,
        L ⟨prodVec S u v w z, prodVec_mem_rowSpace S u v w z⟩ =
          if v = w then Matrix.single u z 1 else 0) ∧
      (let H : Submodule K (Fin M → K) := (LinearMap.ker L).map (rowSpace S).subtype
       (fun k => t k * (c k - a k)) ∉ H ∧
       Module.finrank K H = 4 ∧
       Module.finrank K (rowSpace S) = 8) := by
  intro S
  obtain ⟨L, hL_eval, hker_le⟩ := exists_decoder_map S hS
  let H : Submodule K (Fin M → K) := (LinearMap.ker L).map (rowSpace S).subtype
  have hH_le4 : Module.finrank K H ≤ 4 := by
    rw [Submodule.finrank_map_subtype_eq]; exact hker_le
  -- Identify key prodVecs of `S`.
  have hp_1 : prodVec S 0 0 1 0 = fun _ => (1 : K) := by ext k; simp [S, normScheme, prodVec]
  have hp_t : prodVec S 0 0 1 1 = t := by ext k; simp [S, normScheme, prodVec]
  have hp_t2 : prodVec S 1 0 1 1 = fun k => (t k)^2 := by ext k; simp [S, normScheme, prodVec, sq]
  have hp_a : prodVec S 0 1 1 0 = a := by ext k; simp [S, normScheme, prodVec]
  have hp_ta : prodVec S 0 1 1 1 = fun k => a k * t k := by ext k; simp [S, normScheme, prodVec]
  have hp_b : prodVec S 1 1 1 0 = b := by ext k; simp [S, normScheme, prodVec]
  have hp_tb : prodVec S 1 1 1 1 = fun k => b k * t k := by ext k; simp [S, normScheme, prodVec]
  have hp_c : prodVec S 0 0 0 0 = c := by ext k; simp [S, normScheme, prodVec]
  have hp_d : prodVec S 0 0 0 1 = d := by ext k; simp [S, normScheme, prodVec]
  have hp_tc : prodVec S 1 0 0 0 = fun k => t k * c k := by ext k; simp [S, normScheme, prodVec]
  have hp_td : prodVec S 1 0 0 1 = fun k => t k * d k := by ext k; simp [S, normScheme, prodVec]
  -- Helper: membership in `H` from `L` vanishing.
  have h1_H : (fun _ : Fin M => (1 : K)) ∈ H :=
    ⟨⟨prodVec S 0 0 1 0, prodVec_mem_rowSpace S 0 0 1 0⟩,
      by change L _ = 0; rw [hL_eval]; simp, hp_1⟩
  have ht_H : t ∈ H :=
    ⟨⟨prodVec S 0 0 1 1, prodVec_mem_rowSpace S 0 0 1 1⟩,
      by change L _ = 0; rw [hL_eval]; simp, hp_t⟩
  have ht2_H : (fun k => (t k)^2) ∈ H :=
    ⟨⟨prodVec S 1 0 1 1, prodVec_mem_rowSpace S 1 0 1 1⟩,
      by change L _ = 0; rw [hL_eval]; simp, hp_t2⟩
  have hu_H : (fun k => c k - a k) ∈ H :=
    ⟨⟨prodVec S 0 0 0 0, prodVec_mem_rowSpace S 0 0 0 0⟩ -
      ⟨prodVec S 0 1 1 0, prodVec_mem_rowSpace S 0 1 1 0⟩,
      by change L _ = 0; rw [map_sub, hL_eval, hL_eval]; simp,
      by ext k; simp [hp_c, hp_a]⟩
  have hv_H : (fun k => d k - t k * a k) ∈ H :=
    ⟨⟨prodVec S 0 0 0 1, prodVec_mem_rowSpace S 0 0 0 1⟩ -
      ⟨prodVec S 0 1 1 1, prodVec_mem_rowSpace S 0 1 1 1⟩,
      by change L _ = 0; rw [map_sub, hL_eval, hL_eval]; simp,
      by ext k; simp [hp_d, hp_ta, mul_comm]⟩
  have hw_H : (fun k => t k * c k - b k) ∈ H :=
    ⟨⟨prodVec S 1 0 0 0, prodVec_mem_rowSpace S 1 0 0 0⟩ -
      ⟨prodVec S 1 1 1 0, prodVec_mem_rowSpace S 1 1 1 0⟩,
      by change L _ = 0; rw [map_sub, hL_eval, hL_eval]; simp,
      by ext k; simp [hp_tc, hp_b]⟩
  have hz_H : (fun k => t k * (d k - b k)) ∈ H :=
    ⟨⟨prodVec S 1 0 0 1, prodVec_mem_rowSpace S 1 0 0 1⟩ -
      ⟨prodVec S 1 1 1 1, prodVec_mem_rowSpace S 1 1 1 1⟩,
      by change L _ = 0; rw [map_sub, hL_eval, hL_eval]; simp,
      by ext k; simp [hp_td, hp_tb]; ring⟩
  -- `tu ∉ H` because `tu = b - ta + w` and `L(b - ta + w) = E_{10} - E_{01} ≠ 0`.
  have htu_not_H : (fun k => t k * (c k - a k)) ∉ H := by
    rintro ⟨⟨v_tu, hv_tu⟩, hL0, hveq⟩
    have hv_eq : (⟨v_tu, hv_tu⟩ : rowSpace S) =
        ⟨prodVec S 1 1 1 0, prodVec_mem_rowSpace S 1 1 1 0⟩ -
        ⟨prodVec S 0 1 1 1, prodVec_mem_rowSpace S 0 1 1 1⟩ +
        (⟨prodVec S 1 0 0 0, prodVec_mem_rowSpace S 1 0 0 0⟩ -
         ⟨prodVec S 1 1 1 0, prodVec_mem_rowSpace S 1 1 1 0⟩) := by
      apply Subtype.ext
      change v_tu = _
      have hv_eq' : v_tu = fun k => t k * (c k - a k) := hveq
      rw [hv_eq']
      ext k
      change t k * (c k - a k) =
        prodVec S 1 1 1 0 k - prodVec S 0 1 1 1 k + (prodVec S 1 0 0 0 k - prodVec S 1 1 1 0 k)
      rw [hp_b, hp_ta, hp_tc]
      ring
    have hL_val : L ⟨v_tu, hv_tu⟩ = Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : K) - Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : K) := by
      rw [hv_eq, map_add, map_sub, map_sub, hL_eval, hL_eval, hL_eval]
      simp only [↓reduceIte]
      abel
    have hL0' : L ⟨v_tu, hv_tu⟩ = 0 := hL0
    have h0 : (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : K) - Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : K)) 1 0 = 0 := by
      rw [← hL_val, hL0']; rfl
    simp [Matrix.single] at h0
  -- `polyEvalSubspace 2 t ≤ H`
  have hpoly2_le_H : polyEvalSubspace 2 t ≤ H := by
    rw [polyEvalSubspace, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    fin_cases r
    · simpa using h1_H
    · simpa using ht_H
    · simpa using ht2_H
  have hdim_poly2 : Module.finrank K (polyEvalSubspace 2 t) = 3 :=
    finrank_polyEvalSubspace_eq (by omega) ht
  -- Prove `finrank K H = 4` (if `≤ 3`, then `H = polyEvalSubspace 2 t`, forcing `tu ∈ H`).
  have hdim_H : Module.finrank K H = 4 := by
    have hge3 : 3 ≤ Module.finrank K H := hdim_poly2 ▸ Submodule.finrank_mono hpoly2_le_H
    by_contra hne4
    have heq3 : Module.finrank K H = 3 := by omega
    have hH_eq : polyEvalSubspace 2 t = H :=
      Submodule.eq_of_le_of_finrank_eq hpoly2_le_H (by omega)
    -- Write `u, v+w, z` as evaluations of polynomials of degree `≤ 2`.
    have hex_poly : ∀ f ∈ polyEvalSubspace 2 t, ∃ p : Polynomial K, p.natDegree ≤ 2 ∧
        ∀ k : Fin M, p.eval (t k) = f k := by
      intro f hf
      rw [polyEvalSubspace, Submodule.mem_span_range_iff_exists_fun] at hf
      obtain ⟨q, hq⟩ := hf
      refine ⟨Polynomial.C (q 0) + Polynomial.C (q 1) * Polynomial.X +
        Polynomial.C (q 2) * Polynomial.X ^ 2, ?_, ?_⟩
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
          exact (Polynomial.natDegree_mul_le).trans (by simp)
        · exact (Polynomial.natDegree_mul_le).trans (by simp)
      · intro k
        have hk := congr_fun hq k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
        rw [Fin.sum_univ_three] at hk
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one] at hk
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, ← hk]
        ring
    obtain ⟨pu, hpu_deg, hpu_eq⟩ := hex_poly _ (hH_eq ▸ hu_H)
    obtain ⟨pvw, hpvw_deg, hpvw_eq⟩ := hex_poly _ (hH_eq ▸ H.add_mem hv_H hw_H)
    obtain ⟨pz, hpz_deg, hpz_eq⟩ := hex_poly _ (hH_eq ▸ hz_H)
    let P_rel : Polynomial K := Polynomial.X ^ 2 * pu - Polynomial.X * pvw + pz
    have hP_deg : P_rel.natDegree ≤ 4 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans (by simp; omega)
      · exact (Polynomial.natDegree_mul_le).trans (by simp; omega)
    have hP_eval : ∀ k : Fin M, P_rel.eval (t k) = 0 := by
      intro k
      simp only [P_rel, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, hpu_eq k, hpvw_eq k, hpz_eq k, Pi.add_apply]
      ring
    have hP0 : P_rel = 0 := poly_eq_zero_of_eval_zero_inj (by omega) ht hP_deg hP_eval
    have hcoeff4 : pu.coeff 2 = 0 := by
      have h0 := congr_arg (fun p => p.coeff 4) hP0
      have hdeg_xpvw : (Polynomial.X * pvw).natDegree ≤ 3 :=
        (Polynomial.natDegree_mul_le).trans (by simp; omega)
      have h1 : (Polynomial.X * pvw).coeff 4 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h2 : pz.coeff 4 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h3 : (Polynomial.X ^ 2 * pu).coeff 4 = pu.coeff 2 := by
        simpa using Polynomial.coeff_X_pow_mul pu 2 2
      simp only [P_rel, Polynomial.coeff_add, Polynomial.coeff_sub, h1, h2, h3,
        sub_zero, add_zero, Polynomial.coeff_zero] at h0
      exact h0
    have hpu_deg1 : pu.natDegree ≤ 1 := by
      by_contra hgt
      have h2 : pu.natDegree = 2 := by omega
      have hne : pu ≠ 0 := by intro h; rw [h] at h2; simp at h2
      have hlc : pu.coeff 2 ≠ 0 := by rw [← h2]; exact Polynomial.leadingCoeff_ne_zero.mpr hne
      exact hlc hcoeff4
    have htu_in : (fun k => t k * (c k - a k)) ∈ polyEvalSubspace 2 t := by
      have hEq : (fun k => t k * (c k - a k)) = fun k => (Polynomial.X * pu).eval (t k) := by
        ext k; simp [hpu_eq k]
      rw [hEq]
      exact eval_mem_polyEvalSubspace t ((Polynomial.natDegree_mul_le).trans (by simp; omega))
    exact htu_not_H (hH_eq ▸ htu_in)
  -- `finrank (rowSpace S) = 8` from rank-nullity (`finrank (ker L) = 4`, `finrank (range L) = 4`).
  have hdim_W : Module.finrank K (rowSpace S) = 8 := by
    have hker4 : Module.finrank K (LinearMap.ker L) = 4 := by
      rw [← Submodule.finrank_map_subtype_eq (rowSpace S) (LinearMap.ker L)]
      exact hdim_H
    have hW_le : Module.finrank K (rowSpace S) ≤ 8 := finrank_rowSpace_le S hS
    have hrank_null := LinearMap.finrank_range_add_finrank_ker L
    have hrange_ge : 4 ≤ Module.finrank K (LinearMap.range L) := by
      have hsurj : LinearMap.range L = ⊤ := by
        rw [eq_top_iff]; rintro B _
        have hB : B = ∑ i : Fin 2, ∑ j : Fin 2, B i j • Matrix.single i j (1 : K) := by
          ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp [Matrix.single]
            · intro j' _ hj'; simp [Matrix.single, hj']
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro i' _ hi'; apply Finset.sum_eq_zero; intro j' _; simp [Matrix.single, hi']
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hB]
        exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ ⟨⟨prodVec S i 0 0 j, prodVec_mem_rowSpace S i 0 0 j⟩, by simpa using hL_eval i 0 0 j⟩
      rw [hsurj, finrank_top]
      simp [Module.finrank_matrix]
    omega
  exact ⟨L, hL_eval, htu_not_H, hdim_H, hdim_W⟩

/-- Steps 5 & 6 of Theorem 1: No 17-worker normalized `(2, 2, 2)` scheme with pairwise
distinct `t` has recovery threshold `8`. -/
theorem no_normalized_17 (t a b c d : Fin 17 → K) (ht : Function.Injective t)
    (hS17 : (normScheme t a b c d).HasRecoveryThreshold 8) : False := by
  classical
  let S17 := normScheme t a b c d
  obtain ⟨L17, hL17_eval, htu17_not_H, hdim_H17, hdim_W17⟩ :=
    normScheme_dims (by omega) t a b c d ht hS17
  let H17 : Submodule K (Fin 17 → K) := (LinearMap.ker L17).map (rowSpace S17).subtype
  -- ProdVec identifications on `S17`
  have hp_1 : prodVec S17 0 0 1 0 = fun _ => (1 : K) := by ext k; simp [S17, normScheme, prodVec]
  have hp_t : prodVec S17 0 0 1 1 = t := by ext k; simp [S17, normScheme, prodVec]
  have hp_t2 : prodVec S17 1 0 1 1 = fun k => (t k)^2 := by ext k; simp [S17, normScheme, prodVec, sq]
  have hp_a : prodVec S17 0 1 1 0 = a := by ext k; simp [S17, normScheme, prodVec]
  have hp_ta : prodVec S17 0 1 1 1 = fun k => a k * t k := by ext k; simp [S17, normScheme, prodVec]
  have hp_b : prodVec S17 1 1 1 0 = b := by ext k; simp [S17, normScheme, prodVec]
  have hp_tb : prodVec S17 1 1 1 1 = fun k => b k * t k := by ext k; simp [S17, normScheme, prodVec]
  have hp_c : prodVec S17 0 0 0 0 = c := by ext k; simp [S17, normScheme, prodVec]
  have hp_d : prodVec S17 0 0 0 1 = d := by ext k; simp [S17, normScheme, prodVec]
  have hp_tc : prodVec S17 1 0 0 0 = fun k => t k * c k := by ext k; simp [S17, normScheme, prodVec]
  have hp_td : prodVec S17 1 0 0 1 = fun k => t k * d k := by ext k; simp [S17, normScheme, prodVec]
  have hp_ac : prodVec S17 0 1 0 0 = fun k => a k * c k := by ext k; simp [S17, normScheme, prodVec]
  have hp_ad : prodVec S17 0 1 0 1 = fun k => a k * d k := by ext k; simp [S17, normScheme, prodVec]
  -- Elements of `H17`
  have h1_H : (fun _ : Fin 17 => (1 : K)) ∈ H17 :=
    ⟨⟨prodVec S17 0 0 1 0, prodVec_mem_rowSpace S17 0 0 1 0⟩,
      by change L17 _ = 0; rw [hL17_eval]; simp, hp_1⟩
  have ht_H : t ∈ H17 :=
    ⟨⟨prodVec S17 0 0 1 1, prodVec_mem_rowSpace S17 0 0 1 1⟩,
      by change L17 _ = 0; rw [hL17_eval]; simp, hp_t⟩
  have ht2_H : (fun k => (t k)^2) ∈ H17 :=
    ⟨⟨prodVec S17 1 0 1 1, prodVec_mem_rowSpace S17 1 0 1 1⟩,
      by change L17 _ = 0; rw [hL17_eval]; simp, hp_t2⟩
  have hac_H : (fun k => a k * c k) ∈ H17 :=
    ⟨⟨prodVec S17 0 1 0 0, prodVec_mem_rowSpace S17 0 1 0 0⟩,
      by change L17 _ = 0; rw [hL17_eval]; simp, hp_ac⟩
  have had_H : (fun k => a k * d k) ∈ H17 :=
    ⟨⟨prodVec S17 0 1 0 1, prodVec_mem_rowSpace S17 0 1 0 1⟩,
      by change L17 _ = 0; rw [hL17_eval]; simp, hp_ad⟩
  let u : Fin 17 → K := fun k => c k - a k
  let v : Fin 17 → K := fun k => d k - t k * a k
  let w : Fin 17 → K := fun k => t k * c k - b k
  let z : Fin 17 → K := fun k => t k * (d k - b k)
  have hu_H : u ∈ H17 :=
    ⟨⟨prodVec S17 0 0 0 0, prodVec_mem_rowSpace S17 0 0 0 0⟩ -
      ⟨prodVec S17 0 1 1 0, prodVec_mem_rowSpace S17 0 1 1 0⟩,
      by change L17 _ = 0; rw [map_sub, hL17_eval, hL17_eval]; simp,
      by ext k; simp [u, hp_c, hp_a]⟩
  have hv_H : v ∈ H17 :=
    ⟨⟨prodVec S17 0 0 0 1, prodVec_mem_rowSpace S17 0 0 0 1⟩ -
      ⟨prodVec S17 0 1 1 1, prodVec_mem_rowSpace S17 0 1 1 1⟩,
      by change L17 _ = 0; rw [map_sub, hL17_eval, hL17_eval]; simp,
      by ext k; simp [v, hp_d, hp_ta, mul_comm]⟩
  have hw_H : w ∈ H17 :=
    ⟨⟨prodVec S17 1 0 0 0, prodVec_mem_rowSpace S17 1 0 0 0⟩ -
      ⟨prodVec S17 1 1 1 0, prodVec_mem_rowSpace S17 1 1 1 0⟩,
      by change L17 _ = 0; rw [map_sub, hL17_eval, hL17_eval]; simp,
      by ext k; simp [w, hp_tc, hp_b]⟩
  have hz_H : z ∈ H17 :=
    ⟨⟨prodVec S17 1 0 0 1, prodVec_mem_rowSpace S17 1 0 0 1⟩ -
      ⟨prodVec S17 1 1 1 1, prodVec_mem_rowSpace S17 1 1 1 1⟩,
      by change L17 _ = 0; rw [map_sub, hL17_eval, hL17_eval]; simp,
      by ext k; simp [z, hp_td, hp_tb]; ring⟩
  -- Pick `h ∈ H17 \ polyEvalSubspace 2 t` so `H17 = polyEvalSubspace 2 t ⊔ span {h}`.
  have hpoly2_le : polyEvalSubspace 2 t ≤ H17 := by
    rw [polyEvalSubspace, Submodule.span_le]
    rintro _ ⟨r, rfl⟩; fin_cases r
    · simpa using h1_H
    · simpa using ht_H
    · simpa using ht2_H
  have hpoly2_dim : Module.finrank K (polyEvalSubspace 2 t) = 3 :=
    finrank_polyEvalSubspace_eq (by omega) ht
  have hdim_H17' : Module.finrank K H17 = 4 := hdim_H17
  have hex_h : ∃ h ∈ H17, h ∉ polyEvalSubspace 2 t := by
    by_contra hall; push Not at hall
    have heq : polyEvalSubspace 2 t = H17 := le_antisymm hpoly2_le hall
    rw [← heq, hpoly2_dim] at hdim_H17'; omega
  obtain ⟨h, hh_H, hh_not⟩ := hex_h
  have hH17_eq : polyEvalSubspace 2 t ⊔ Submodule.span K {h} = H17 := by
    have hle_H : polyEvalSubspace 2 t ⊔ Submodule.span K {h} ≤ H17 :=
      sup_le hpoly2_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hh_H))
    apply Submodule.eq_of_le_of_finrank_eq hle_H
    have hlt : polyEvalSubspace 2 t < polyEvalSubspace 2 t ⊔ Submodule.span K {h} := by
      rw [lt_iff_le_and_ne]
      refine ⟨le_sup_left, fun heq => hh_not ?_⟩
      have hmem : h ∈ polyEvalSubspace 2 t ⊔ Submodule.span K {h} :=
        Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton h))
      exact heq ▸ hmem
    have hgt3 : 3 < Module.finrank K ↥(polyEvalSubspace 2 t ⊔ Submodule.span K {h}) := by
      rw [← hpoly2_dim]
      exact Submodule.finrank_lt_finrank_of_lt hlt
    have hle4 : Module.finrank K ↥(polyEvalSubspace 2 t ⊔ Submodule.span K {h}) ≤ 4 := by
      rw [← hdim_H17']
      exact Submodule.finrank_mono hle_H
    omega
  -- Every `y ∈ H17` decomposes as `y = λ • h + eval r(t)` with `deg r ≤ 2`.
  have hdecomp : ∀ y ∈ H17, ∃ (lam : K) (r : Polynomial K),
      r.natDegree ≤ 2 ∧ ∀ k : Fin 17, y k = lam * h k + r.eval (t k) := by
    intro y hy
    rw [← hH17_eq, Submodule.mem_sup] at hy
    rcases hy with ⟨y1, hy1, y2, hy2, rfl⟩
    rw [Submodule.mem_span_singleton] at hy2
    rcases hy2 with ⟨lam, rfl⟩
    rw [polyEvalSubspace, Submodule.mem_span_range_iff_exists_fun] at hy1
    obtain ⟨q, hq⟩ := hy1
    refine ⟨lam, Polynomial.C (q 0) + Polynomial.C (q 1) * Polynomial.X +
      Polynomial.C (q 2) * Polynomial.X ^ 2, ?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_mul_le).trans (by simp)
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
    · intro k
      have hk := congr_fun hq k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
      rw [Fin.sum_univ_three] at hk
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one] at hk
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, ← hk]
      ring
  -- Expand `u, v+w, z` and substitute into `t^2 u - t(v+w) + z = 0` to get `Q(t) h = P(t)`.
  obtain ⟨lu, ru, hru_deg, hru_eq⟩ := hdecomp u hu_H
  obtain ⟨lvw, rvw, hrvw_deg, hrvw_eq⟩ := hdecomp (v + w) (H17.add_mem hv_H hw_H)
  obtain ⟨lz, rz, hrz_deg, hrz_eq⟩ := hdecomp z hz_H
  let Q : Polynomial K := Polynomial.C lu * Polynomial.X ^ 2 - Polynomial.C lvw * Polynomial.X + Polynomial.C lz
  let P : Polynomial K := -(Polynomial.X ^ 2 * ru - Polynomial.X * rvw + rz)
  have hQ_deg : Q.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_mul_le).trans (by simp)
    · exact (Polynomial.natDegree_mul_le).trans (by simp)
  have hP_deg : P.natDegree ≤ 4 := by
    rw [Polynomial.natDegree_neg]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_mul_le).trans (by simp; omega)
    · exact (Polynomial.natDegree_mul_le).trans (by simp; omega)
  have hQh : ∀ k : Fin 17, Q.eval (t k) * h k = P.eval (t k) := by
    intro k
    have hid : (t k)^2 * u k - t k * (v k + w k) + z k = 0 := by
      dsimp only [u, v, w, z]; ring
    have h1 := hru_eq k
    have h2 := hrvw_eq k
    have h3 := hrz_eq k
    simp only [Pi.add_apply] at h2
    simp only [Q, P, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    linear_combination hid - (t k)^2 * h1 + t k * h2 - h3
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hP_eval : ∀ k : Fin 17, P.eval (t k) = 0 := fun k => by
      rw [← hQh k, hQ0, Polynomial.eval_zero, zero_mul]
    have hP0 : P = 0 := poly_eq_zero_of_eval_zero_inj (by omega) ht hP_deg hP_eval
    have hlu0 : lu = 0 := by
      have := congr_arg (fun p => p.coeff 2) hQ0
      simpa [Q, Polynomial.coeff_X_pow] using this
    have hcoeff4 : ru.coeff 2 = 0 := by
      have h0 := congr_arg (fun p => p.coeff 4) hP0
      have hdeg_xrvw : (Polynomial.X * rvw).natDegree ≤ 3 :=
        (Polynomial.natDegree_mul_le).trans (by simp; omega)
      have h1 : (Polynomial.X * rvw).coeff 4 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h2 : rz.coeff 4 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h3 : (Polynomial.X ^ 2 * ru).coeff 4 = ru.coeff 2 := by
        simpa using Polynomial.coeff_X_pow_mul ru 2 2
      simp only [P, Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_sub,
        h1, h2, h3, sub_zero, add_zero, neg_eq_zero, Polynomial.coeff_zero] at h0
      exact h0
    have hru_deg1 : ru.natDegree ≤ 1 := by
      by_contra hgt
      have h2 : ru.natDegree = 2 := by omega
      have hne : ru ≠ 0 := by intro h; rw [h] at h2; simp at h2
      have hlc : ru.coeff 2 ≠ 0 := by rw [← h2]; exact Polynomial.leadingCoeff_ne_zero.mpr hne
      exact hlc hcoeff4
    have htu_in : (fun k => t k * u k) ∈ H17 := by
      have hEq : (fun k => t k * u k) = fun k => (Polynomial.X * ru).eval (t k) := by
        ext k; simp [hru_eq k, hlu0]
      rw [hEq]
      exact hpoly2_le (eval_mem_polyEvalSubspace t ((Polynomial.natDegree_mul_le).trans (by simp; omega)))
    exact htu17_not_H htu_in
  -- For every `y ∈ H17`, produce `F_y` of degree `≤ 4` with `F_y(t_k) = Q(t_k) y_k`.
  have hclear : ∀ y ∈ H17, ∃ F : Polynomial K, F.natDegree ≤ 4 ∧
      ∀ k : Fin 17, F.eval (t k) = Q.eval (t k) * y k := by
    intro y hy
    obtain ⟨ly, ry, hry_deg, hry_eq⟩ := hdecomp y hy
    refine ⟨Polynomial.C ly * P + Q * ry, ?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans (by simp; omega)
      · exact (Polynomial.natDegree_mul_le).trans (by omega)
    · intro k
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        ← hQh k, hry_eq k]
      ring
  obtain ⟨Fu, hFu_deg, hFu_eq⟩ := hclear u hu_H
  obtain ⟨Fv, hFv_deg, hFv_eq⟩ := hclear v hv_H
  obtain ⟨Fw, hFw_deg, hFw_eq⟩ := hclear w hw_H
  obtain ⟨Fac, hFac_deg, hFac_eq⟩ := hclear (fun k => a k * c k) hac_H
  obtain ⟨Fad, hFad_deg, hFad_eq⟩ := hclear (fun k => a k * d k) had_H
  -- Define `D = F_v - X F_u` and `E = F_{ad} - X F_{ac}` (deg `≤ 5`).
  let D : Polynomial K := Fv - Polynomial.X * Fu
  let E : Polynomial K := Fad - Polynomial.X * Fac
  have hD_deg : D.natDegree ≤ 5 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega)
      ((Polynomial.natDegree_mul_le).trans (by simp; omega)))
  have hE_deg : E.natDegree ≤ 5 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega)
      ((Polynomial.natDegree_mul_le).trans (by simp; omega)))
  have hD_eval : ∀ k : Fin 17, D.eval (t k) = Q.eval (t k) * (d k - t k * c k) := by
    intro k
    simp only [D, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      hFv_eq k, hFu_eq k, u, v]
    ring
  have hE_eval : ∀ k : Fin 17, E.eval (t k) = a k * D.eval (t k) := by
    intro k
    simp only [E, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      hFad_eq k, hFac_eq k, hD_eval k]
    ring
  -- Show `D ≠ 0` by restricting to the `≥ 15` points where `Q(t_k) ≠ 0`.
  have hD_ne : D ≠ 0 := by
    intro hD0
    let S_nz : Finset (Fin 17) := Finset.univ.filter fun k => Q.eval (t k) ≠ 0
    have hbad_le : (Finset.univ.filter fun k : Fin 17 => Q.eval (t k) = 0).card ≤ 2 := by
      have hsub : ((Finset.univ.filter fun k : Fin 17 => Q.eval (t k) = 0).image t).val ⊆ Q.roots := by
        intro x hx; rw [Finset.mem_val, Finset.mem_image] at hx
        rcases hx with ⟨k, hk, rfl⟩
        exact (Polynomial.mem_roots hQ_ne).mpr (Finset.mem_filter.mp hk).2
      have h1 : (Finset.univ.filter fun k : Fin 17 => Q.eval (t k) = 0).card =
          ((Finset.univ.filter fun k : Fin 17 => Q.eval (t k) = 0).image t).card :=
        (Finset.card_image_of_injective _ ht).symm
      rw [h1]
      have hcard_sub : ((Finset.univ.filter fun k : Fin 17 => Q.eval (t k) = 0).image t).card ≤ Q.roots.card :=
        Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
      exact hcard_sub.trans ((Polynomial.card_roots' Q).trans hQ_deg)
    have hSnz_ge : 8 ≤ S_nz.card := by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 17)))
        (p := fun k => Q.eval (t k) = 0)
      simp only [Finset.card_univ, Fintype.card_fin] at hadd
      change (Finset.univ.filter fun k : Fin 17 => Q.eval (t k) = 0).card + S_nz.card = 17 at hadd
      omega
    let e_nz : Fin S_nz.card ≃ S_nz := (Fintype.equivFinOfCardEq (Fintype.card_coe S_nz)).symm
    let ι : Fin S_nz.card ↪ Fin 17 :=
      ⟨fun r => (e_nz r).1, fun r1 r2 h => e_nz.injective (Subtype.ext h)⟩
    have hS_nz : (normScheme (t ∘ ι) (a ∘ ι) (b ∘ ι) (c ∘ ι) (d ∘ ι)).HasRecoveryThreshold 8 :=
      hS17.restrict ι hSnz_ge
    obtain ⟨L_nz, hL_nz_eval, htu_nz_not, _, _⟩ :=
      normScheme_dims hSnz_ge (t ∘ ι) (a ∘ ι) (b ∘ ι) (c ∘ ι) (d ∘ ι) (ht.comp ι.injective) hS_nz
    -- On `S_nz`, `v = t * u`, so `t * u ∈ H_nz`, contradiction!
    have hv_eq_tu : (fun r : Fin S_nz.card => (t ∘ ι) r * ((c ∘ ι) r - (a ∘ ι) r)) =
        fun r => (d ∘ ι) r - (t ∘ ι) r * (a ∘ ι) r := by
      ext r
      have hQnz : Q.eval (t (ι r)) ≠ 0 := (Finset.mem_filter.mp (e_nz r).2).2
      have hD_k : Q.eval (t (ι r)) * (d (ι r) - t (ι r) * c (ι r)) = 0 := by
        rw [← hD_eval (ι r), hD0, Polynomial.eval_zero]
      have hdc : d (ι r) - t (ι r) * c (ι r) = 0 := (mul_eq_zero.mp hD_k).resolve_left hQnz
      simp only [Function.comp_apply]
      linear_combination -hdc
    have hv_mem : (fun r : Fin S_nz.card => (d ∘ ι) r - (t ∘ ι) r * (a ∘ ι) r) ∈
        (LinearMap.ker L_nz).map (rowSpace (normScheme (t ∘ ι) (a ∘ ι) (b ∘ ι) (c ∘ ι) (d ∘ ι))).subtype :=
      ⟨⟨prodVec _ 0 0 0 1, prodVec_mem_rowSpace _ 0 0 0 1⟩ -
        ⟨prodVec _ 0 1 1 1, prodVec_mem_rowSpace _ 0 1 1 1⟩,
        by change L_nz _ = 0; rw [map_sub, hL_nz_eval, hL_nz_eval]; simp,
        by ext r; change 1 * d (ι r) - a (ι r) * t (ι r) = d (ι r) - t (ι r) * a (ι r); ring⟩
    exact htu_nz_not (hv_eq_tu ▸ hv_mem)
  -- Polynomial `R` of degree `≤ 16` vanishes on 17 distinct points, so `R = 0`.
  let R : Polynomial K := (Q * E) ^ 2 + Fu * (Q * E) * D - Q * Fac * D ^ 2
  have hR_deg : R.natDegree ≤ 16 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [sq]
        have hQE : (Q * E).natDegree ≤ 7 := (Polynomial.natDegree_mul_le).trans (by omega)
        exact (Polynomial.natDegree_mul_le).trans (by omega)
      · have h1 : (Fu * (Q * E)).natDegree ≤ 11 :=
          (Polynomial.natDegree_mul_le).trans (by
            have hQE : (Q * E).natDegree ≤ 7 := (Polynomial.natDegree_mul_le).trans (by omega)
            omega)
        exact (Polynomial.natDegree_mul_le).trans (by omega)
    · have h1 : (Q * Fac).natDegree ≤ 6 := (Polynomial.natDegree_mul_le).trans (by omega)
      have h2 : (D ^ 2).natDegree ≤ 10 := by
        rw [sq]; exact (Polynomial.natDegree_mul_le).trans (by omega)
      exact (Polynomial.natDegree_mul_le).trans (by omega)
  have hR_eval : ∀ k : Fin 17, R.eval (t k) = 0 := by
    intro k
    simp only [R, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, hE_eval k, hFu_eq k, hFac_eq k, u]
    ring
  have hR0 : R = 0 := poly_eq_zero_of_eval_zero_inj (by omega) ht hR_deg hR_eval
  -- Apply polynomial integrality to obtain `X` with `Q * E = D * X` and `deg X ≤ 4`.
  obtain ⟨X, hQE_eq, hX_quad⟩ := poly_integrality hD_ne hR0
  have hQFac_deg : (Q * Fac).natDegree ≤ 6 := (Polynomial.natDegree_mul_le).trans (by omega)
  have hX_deg : X.natDegree ≤ 4 := poly_integrality_deg_le_four hX_quad hFu_deg hQFac_deg
  -- Step 6: Discard the `≤ 7` roots of `Q * D`, leaving `S'` of size `≥ 10 ≥ 8`.
  have hQD_ne : Q * D ≠ 0 := mul_ne_zero hQ_ne hD_ne
  have hQD_deg : (Q * D).natDegree ≤ 7 := (Polynomial.natDegree_mul_le).trans (by omega)
  let S' : Finset (Fin 17) := Finset.univ.filter fun k => (Q * D).eval (t k) ≠ 0
  have hS'_ge : 8 ≤ S'.card := by
    have hbad_le : (Finset.univ.filter fun k : Fin 17 => (Q * D).eval (t k) = 0).card ≤ 7 := by
      have hsub : ((Finset.univ.filter fun k : Fin 17 => (Q * D).eval (t k) = 0).image t).val ⊆ (Q * D).roots := by
        intro x hx; rw [Finset.mem_val, Finset.mem_image] at hx
        rcases hx with ⟨k, hk, rfl⟩
        exact (Polynomial.mem_roots hQD_ne).mpr (Finset.mem_filter.mp hk).2
      have h1 : (Finset.univ.filter fun k : Fin 17 => (Q * D).eval (t k) = 0).card =
          ((Finset.univ.filter fun k : Fin 17 => (Q * D).eval (t k) = 0).image t).card :=
        (Finset.card_image_of_injective _ ht).symm
      rw [h1]
      have hcard_sub : ((Finset.univ.filter fun k : Fin 17 => (Q * D).eval (t k) = 0).image t).card ≤ (Q * D).roots.card :=
        Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
      exact hcard_sub.trans ((Polynomial.card_roots' (Q * D)).trans hQD_deg)
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 17)))
      (p := fun k => (Q * D).eval (t k) = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at hadd
    change (Finset.univ.filter fun k : Fin 17 => (Q * D).eval (t k) = 0).card + S'.card = 17 at hadd
    omega
  let e' : Fin S'.card ≃ S' := (Fintype.equivFinOfCardEq (Fintype.card_coe S')).symm
  let ι : Fin S'.card ↪ Fin 17 :=
    ⟨fun r => (e' r).1, fun r1 r2 h => e'.injective (Subtype.ext h)⟩
  let S_res := normScheme (t ∘ ι) (a ∘ ι) (b ∘ ι) (c ∘ ι) (d ∘ ι)
  have hS_res : S_res.HasRecoveryThreshold 8 := hS17.restrict ι hS'_ge
  obtain ⟨_, _, _, _, hdim_Wres⟩ :=
    normScheme_dims hS'_ge (t ∘ ι) (a ∘ ι) (b ∘ ι) (c ∘ ι) (d ∘ ι) (ht.comp ι.injective) hS_res
  -- On `S'`, `Q.eval (t (ι r)) ≠ 0` and `D.eval (t (ι r)) ≠ 0`, so `Q(t) * a = X(t)`.
  have hQ_nz : ∀ r : Fin S'.card, Q.eval (t (ι r)) ≠ 0 := by
    intro r
    have h := (Finset.mem_filter.mp (e' r).2).2
    rw [Polynomial.eval_mul] at h
    exact left_ne_zero_of_mul h
  have hD_nz : ∀ r : Fin S'.card, D.eval (t (ι r)) ≠ 0 := by
    intro r
    have h := (Finset.mem_filter.mp (e' r).2).2
    rw [Polynomial.eval_mul] at h
    exact right_ne_zero_of_mul h
  have hQa : ∀ r : Fin S'.card, Q.eval (t (ι r)) * a (ι r) = X.eval (t (ι r)) := by
    intro r
    have h1 := congr_arg (Polynomial.eval (t (ι r))) hQE_eq
    simp only [Polynomial.eval_mul, hE_eval (ι r)] at h1
    have h2 : (Q.eval (t (ι r)) * a (ι r) - X.eval (t (ι r))) * D.eval (t (ι r)) = 0 := by
      linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (hD_nz r))
  -- Define injective linear map `mulQ : (Fin S'.card → K) →ₗ[K] (Fin S'.card → K)`.
  let mulQ : (Fin S'.card → K) →ₗ[K] (Fin S'.card → K) :=
    { toFun := fun f r => Q.eval (t (ι r)) * f r
      map_add' := fun f1 f2 => by ext r; simp [mul_add]
      map_smul' := fun s f => by
        ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hmulQ_inj : Function.Injective mulQ := by
    intro f1 f2 h
    ext r
    have hr := congr_fun h r
    exact mul_left_cancel₀ (hQ_nz r) hr
  -- Show `(rowSpace S_res).map mulQ ≤ polyEvalSubspace 6 (t ∘ ι)`.
  -- First show every `f ∈ rowSpace S17` satisfies `mulQ (f ∘ ι) ∈ polyEvalSubspace 6 (t ∘ ι)`.
  have hW17_span : ∀ f ∈ rowSpace S17,
      mulQ (fun r => f (ι r)) ∈ polyEvalSubspace 6 (t ∘ ι) := by
    intro f hf
    -- Subtract the `L17`-image using `a, ta, b, tb` to land in `H17`.
    let B := L17 ⟨f, hf⟩
    let f0 : rowSpace S17 :=
      ⟨f, hf⟩ -
      (B 0 0 • ⟨prodVec S17 0 1 1 0, prodVec_mem_rowSpace S17 0 1 1 0⟩ +
       B 0 1 • ⟨prodVec S17 0 1 1 1, prodVec_mem_rowSpace S17 0 1 1 1⟩ +
       B 1 0 • ⟨prodVec S17 1 1 1 0, prodVec_mem_rowSpace S17 1 1 1 0⟩ +
       B 1 1 • ⟨prodVec S17 1 1 1 1, prodVec_mem_rowSpace S17 1 1 1 1⟩)
    have hf0_ker : f0 ∈ LinearMap.ker L17 := by
      change L17 f0 = 0
      dsimp only [f0]
      rw [map_sub, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        hL17_eval, hL17_eval, hL17_eval, hL17_eval]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B, Matrix.single]
    have hf0_H : (f0 : Fin 17 → K) ∈ H17 := ⟨f0, hf0_ker, rfl⟩
    obtain ⟨Ff0, hFf0_deg, hFf0_eq⟩ := hclear (f0 : Fin 17 → K) hf0_H
    -- Write `f` as `f0 + B 0 0 • a + B 0 1 • (t*a) + B 1 0 • b + B 1 1 • (t*b)`.
    let P_f : Polynomial K :=
      Ff0 +
      Polynomial.C (B 0 0) * X +
      Polynomial.C (B 0 1) * (Polynomial.X * X) +
      Polynomial.C (B 1 0) * (Polynomial.X * (X + Fu) - Fw) +
      Polynomial.C (B 1 1) * (Polynomial.X ^ 2 * (X + Fu) - Polynomial.X * Fw)
    have hPf_deg : P_f.natDegree ≤ 6 := by
      have hXFu : (X + Fu).natDegree ≤ 4 := (Polynomial.natDegree_add_le _ _).trans (max_le hX_deg hFu_deg)
      have h1 : (Polynomial.C (B 0 0) * X).natDegree ≤ 6 :=
        (Polynomial.natDegree_mul_le).trans (by simp; omega)
      have h2 : (Polynomial.C (B 0 1) * (Polynomial.X * X)).natDegree ≤ 6 :=
        (Polynomial.natDegree_mul_le).trans (by
          have : (Polynomial.X * X).natDegree ≤ 5 := (Polynomial.natDegree_mul_le).trans (by simp; omega)
          simp; omega)
      have h3 : (Polynomial.C (B 1 0) * (Polynomial.X * (X + Fu) - Fw)).natDegree ≤ 6 :=
        (Polynomial.natDegree_mul_le).trans (by
          have : (Polynomial.X * (X + Fu) - Fw).natDegree ≤ 5 :=
            (Polynomial.natDegree_sub_le _ _).trans
              (max_le ((Polynomial.natDegree_mul_le).trans (by simp; omega)) (by omega))
          simp; omega)
      have h4 : (Polynomial.C (B 1 1) * (Polynomial.X ^ 2 * (X + Fu) - Polynomial.X * Fw)).natDegree ≤ 6 :=
        (Polynomial.natDegree_mul_le).trans (by
          have : (Polynomial.X ^ 2 * (X + Fu) - Polynomial.X * Fw).natDegree ≤ 6 :=
            (Polynomial.natDegree_sub_le _ _).trans
              (max_le ((Polynomial.natDegree_mul_le).trans (by simp; omega))
                      ((Polynomial.natDegree_mul_le).trans (by simp; omega)))
          simp; omega)
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ h4)
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ h3)
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ h2)
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) h1)
    have hEq : mulQ (fun r => f (ι r)) = fun r => P_f.eval ((t ∘ ι) r) := by
      ext r
      have hf_split : f (ι r) = (f0 : Fin 17 → K) (ι r) +
          B 0 0 * a (ι r) + B 0 1 * (a (ι r) * t (ι r)) +
          B 1 0 * b (ι r) + B 1 1 * (b (ι r) * t (ι r)) := by
        simp only [f0, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul_of_tower,
          Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp_a, hp_ta, hp_b, hp_tb]
        ring
      have hQb : Q.eval (t (ι r)) * b (ι r) =
          t (ι r) * (X.eval (t (ι r)) + Fu.eval (t (ι r))) - Fw.eval (t (ι r)) := by
        have h1 := hFu_eq (ι r)
        have h2 := hFw_eq (ι r)
        have h3 := hQa r
        dsimp only [u, w] at h1 h2
        linear_combination h2 - t (ι r) * h1 + t (ι r) * h3
      change Q.eval (t (ι r)) * f (ι r) = P_f.eval (t (ι r))
      rw [hf_split]
      simp only [P_f, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, hFf0_eq (ι r)]
      linear_combination B 0 0 * hQa r + B 0 1 * t (ι r) * hQa r +
        B 1 0 * hQb + B 1 1 * t (ι r) * hQb
    rw [hEq]
    exact eval_mem_polyEvalSubspace (t ∘ ι) hPf_deg
  -- Therefore `(rowSpace S_res).map mulQ ≤ polyEvalSubspace 6 (t ∘ ι)`.
  have hmap_le : (rowSpace S_res).map mulQ ≤ polyEvalSubspace 6 (t ∘ ι) := by
    rw [Submodule.map_le_iff_le_comap, rowSpace, Submodule.span_le]
    rintro _ ⟨⟨⟨u0, v0⟩, ⟨w0, z0⟩⟩, rfl⟩
    exact hW17_span (prodVec S17 u0 v0 w0 z0) (prodVec_mem_rowSpace S17 u0 v0 w0 z0)
  have h8_le_7 : 8 ≤ 7 := by
    calc 8 = Module.finrank K (rowSpace S_res) := hdim_Wres.symm
      _ = Module.finrank K ((rowSpace S_res).map mulQ) :=
        (Submodule.equivMapOfInjective mulQ hmulQ_inj (rowSpace S_res)).finrank_eq
      _ ≤ Module.finrank K (polyEvalSubspace 6 (t ∘ ι)) := Submodule.finrank_mono hmap_le
      _ ≤ 7 := finrank_polyEvalSubspace_le (t ∘ ι)
  omega

end Step5And6

section Theorem1

/-- **Theorem 1 (Converse, all fields)**: Over an arbitrary field `F`, no linear coded
computation scheme for `(2, 2, 2)` with `N ≥ 127` workers has recovery threshold `K ≤ 8`. -/
theorem theorem_1_no_scheme_222_le8 {F : Type*} [Field F] {N K : ℕ}
    (hN : 127 ≤ N) (hK : K ≤ 8) (S : LinearCodedScheme F 2 2 2 N) :
    ¬ S.HasRecoveryThreshold K := by
  intro hS
  have hS8 : S.HasRecoveryThreshold 8 := hS.mono_K hK (by omega)
  let S_bar := S.mapRingHom (algebraMap F (AlgebraicClosure F))
  have hS_bar : S_bar.HasRecoveryThreshold 8 := hS8.mapRingHom _
  obtain ⟨t, a, b, c, d, ht, hS17⟩ := exists_normalized_17 hN S_bar hS_bar
  exact no_normalized_17 t a b c d ht hS17

/-- **Theorem 1 (Fixed-`N` lower bound)**: Over any field `F`, for all `N ≥ 127`,
`K*_F(2, 2, 2; N) ≥ 9`. -/
theorem theorem_1_optThresholdFinite_ge_nine {F : Type*} [Field F] {N : ℕ} (hN : 127 ≤ N) :
    (9 : ℕ∞) ≤ optThresholdFinite F 2 2 2 N := by
  apply le_optThresholdFinite_of_no_scheme (B := 9)
  intro K hK S
  exact theorem_1_no_scheme_222_le8 hN (by omega) S

/-- **Theorem 1 (Exact Resolution)**: Over every infinite field `F` of arbitrary characteristic,
`K*_F(2, 2, 2) = 9`, proving strict optimality of Entangled Polynomial codes for `(2, 2, 2)`. -/
theorem theorem_1_kstar_222 {F : Type*} [Field F] [Infinite F] :
    optThreshold F 2 2 2 = 9 := by
  apply le_antisymm optThreshold_222_le_nine
  apply le_optThreshold_of_no_scheme (N0 := 127) (B := 9) (by omega)
  intro K hK S
  exact theorem_1_no_scheme_222_le8 le_rfl (by omega) S

end Theorem1

end InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold
