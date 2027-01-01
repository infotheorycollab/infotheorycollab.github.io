import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.SyzygyPencils

/-!
# Rational-Curve Root Counting and Universal Syzygy Matrix Pencils (Theorem 4(b), 4(d))

Formalizes:
- Bivariate homogeneous linear-factor divisibility (`bivar_linear_factor_dvd_of_mult`) and the
  projective root-order sum bound (`sum_mvPolyMult_bivar_le_deg`).
- Pullback multiplicity inequality (`mvPolyMult_pullback_ge`).
- **Theorem 4(b)** (`thm_syzygy_b`): Rational-curve root counting
  `∑_{p ∈ S} mult_p(C) * mult_p(R) ≤ L * D` (Eq. (7)).
- **Theorem 4(d)** (`thm_syzygy_d_dim`, `thm_syzygy_d_pencil`): Universal Syzygy Matrix-Pencil
  Theorem (`dim Syz_{L-1}(f_0, f_1, f_2) = L`, `det M = λ C`, `det A_0 ≠ 0 ↔ p_0 ∉ C`, and
  exact `nullity(M(p)) = mult_p(C)` at every `p ∈ ℙ²(Fq)`).
-/

set_option maxHeartbeats 800000

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry

open scoped BigOperators
open MvPolynomial Matrix

section BivarRoots

variable {K : Type*} [Field K]

private lemma coeff_mul_X_pow_ite {σ : Type*} [DecidableEq σ] (p : MvPolynomial σ K)
    (i : σ) (n : ℕ) (m : σ →₀ ℕ) :
    (p * MvPolynomial.X i ^ n).coeff m =
      if n ≤ m i then p.coeff (m - Finsupp.single i n) else 0 := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, MvPolynomial.coeff_mul_X']
    split_ifs with h1 h2 h2
    · rw [ih, if_pos (by simp only [Finsupp.tsub_apply, Finsupp.single_apply, ↓reduceIte]; omega)]
      congr 1; ext j; by_cases hj : j = i
      · subst hj; simp only [Finsupp.tsub_apply, Finsupp.single_apply, ↓reduceIte]; omega
      · simp [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hj]
    · have hmi : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h1)
      rw [ih, if_neg (by simp only [Finsupp.tsub_apply, Finsupp.single_apply, ↓reduceIte]; omega)]
    · exfalso; apply h1; exact Finsupp.mem_support_iff.mpr (by omega)
    · rfl

/-- Multiplicity of a homogeneous bivariate polynomial at `(1, 0)` equals the minimum exponent of
`X 1` among all monomials in its support. -/
lemma bivar_hom_X1_le_of_mult {D : ℕ} {g : MvPolynomial (Fin 2) K}
    (hg_hom : g.IsHomogeneous D) (hg0 : g ≠ 0) :
    ∀ m ∈ g.support, mvPolyMult g ![1, 0] ≤ m 1 := by
  classical
  -- In `shiftPoly g ![1, 0] = g(X_0 + 1, X_1)`, the coefficient of `Finsupp.single 1 b` is
  -- `g.coeff (Finsupp.single 0 (D - b) + Finsupp.single 1 b)` (no cancellation between distinct `b`!).
  intro m hm
  have hdeg : m 0 + m 1 = D := by
    have hw := hg_hom (MvPolynomial.mem_support_iff.mp hm)
    rw [show (1 : Fin 2 → ℕ) = fun _ => 1 from rfl, ← Finsupp.degree_eq_weight_one] at hw
    have hsum : m.degree = ∑ i : Fin 2, m i := by
      change m.sum (fun _ e => e) = ∑ i : Fin 2, m i
      exact Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)
    rw [Fin.sum_univ_two] at hsum; omega
  -- Show `(shiftPoly g ![1, 0]).coeff (Finsupp.single 1 (m 1)) = g.coeff m ≠ 0`!
  have hcoeff : (shiftPoly g ![1, 0]).coeff (Finsupp.single 1 (m 1)) = g.coeff m := by
    have hsum : shiftPoly g ![1, 0] = ∑ s ∈ g.support, shiftPoly (MvPolynomial.monomial s (g.coeff s)) ![1, 0] := by
      conv_lhs => rw [g.as_sum]
      exact map_sum _ _ _
    rw [hsum, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single m]
    · -- `shiftPoly (monomial m c) ![1, 0] = C c * (X 0 + 1)^(m 0) * X 1^(m 1)` has `coeff (single 1 (m 1)) = c`!
      have hmon : shiftPoly (MvPolynomial.monomial m (g.coeff m)) ![1, 0] =
          MvPolynomial.C (g.coeff m) * (MvPolynomial.X 0 + 1) ^ (m 0) * MvPolynomial.X 1 ^ (m 1) := by
        rw [MvPolynomial.monomial_eq]
        unfold shiftPoly
        rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_finsuppProd]
        have hfp : (m.prod fun (i : Fin 2) (e : ℕ) => MvPolynomial.aeval (fun j : Fin 2 => MvPolynomial.X j + MvPolynomial.C ((![1, 0] : Fin 2 → K) j)) ((MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ e)) =
            (MvPolynomial.X 0 + 1) ^ (m 0) * MvPolynomial.X 1 ^ (m 1) := by
          rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
          simp [map_pow, MvPolynomial.aeval_X]
        rw [hfp, mul_assoc]
      rw [hmon, coeff_mul_X_pow_ite, if_pos (by simp)]
      have hsub : Finsupp.single (1 : Fin 2) (m 1) - Finsupp.single 1 (m 1) = 0 := tsub_self _
      rw [hsub, MvPolynomial.coeff_C_mul, ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
      simp
    · intro s hs hsm
      have hsdeg : s 0 + s 1 = D := by
        have hw := hg_hom (MvPolynomial.mem_support_iff.mp hs)
        rw [show (1 : Fin 2 → ℕ) = fun _ => 1 from rfl, ← Finsupp.degree_eq_weight_one] at hw
        have hsum2 : s.degree = ∑ i : Fin 2, s i := by
          change s.sum (fun _ e => e) = ∑ i : Fin 2, s i
          exact Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)
        rw [Fin.sum_univ_two] at hsum2; omega
      have hs1_ne : s 1 ≠ m 1 := by
        intro heq; apply hsm; ext i; fin_cases i
        · change s 0 = m 0; omega
        · exact heq
      have hmon : shiftPoly (MvPolynomial.monomial s (g.coeff s)) ![1, 0] =
          MvPolynomial.C (g.coeff s) * (MvPolynomial.X 0 + 1) ^ (s 0) * MvPolynomial.X 1 ^ (s 1) := by
        rw [MvPolynomial.monomial_eq]
        unfold shiftPoly
        rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_finsuppProd]
        have hfp : (s.prod fun (i : Fin 2) (e : ℕ) => MvPolynomial.aeval (fun j : Fin 2 => MvPolynomial.X j + MvPolynomial.C ((![1, 0] : Fin 2 → K) j)) ((MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ e)) =
            (MvPolynomial.X 0 + 1) ^ (s 0) * MvPolynomial.X 1 ^ (s 1) := by
          rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
          simp [map_pow, MvPolynomial.aeval_X]
        rw [hfp, mul_assoc]
      rw [hmon, coeff_mul_X_pow_ite]
      by_cases hle : s 1 ≤ m 1
      · rw [if_pos (by simpa using hle)]
        have hpos1 : (Finsupp.single (1 : Fin 2) (m 1) - Finsupp.single (1 : Fin 2) (s 1)) 1 ≠ 0 := by
          simp; omega
        rw [MvPolynomial.coeff_C_mul]
        have hnoX1 : ∀ (k : ℕ) (d : Fin 2 →₀ ℕ), d 1 ≠ 0 →
            ((MvPolynomial.X (0 : Fin 2) + 1 : MvPolynomial (Fin 2) K) ^ k).coeff d = 0 := by
          intro k; induction k with
          | zero =>
            intro d hd; rw [pow_zero, MvPolynomial.coeff_one, if_neg (fun h => hd (by rw [← h]; rfl))]
          | succ k ih =>
            intro d hd
            rw [pow_succ, mul_add, mul_one, MvPolynomial.coeff_add, ih d hd, add_zero]
            rw [MvPolynomial.coeff_mul_X']
            split_ifs with h
            · exact ih (d - Finsupp.single 0 1) (by simpa using hd)
            · rfl
        rw [hnoX1 (s 0) _ hpos1, mul_zero]
      · rw [if_neg (by simpa using hle)]
    · intro hnot; exact absurd hm hnot
  have hmem : Finsupp.single (1 : Fin 2) (m 1) ∈ (shiftPoly g ![1, 0]).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact MvPolynomial.mem_support_iff.mp hm
  have hle := mvPolyMult_le_of_mem_support hmem
  rwa [monomDeg_single] at hle

/-- Every homogeneous bivariate polynomial `g` of degree `D` is divisible by `(q_1 X_0 - q_0 X_1)^e`
where `e = mvPolyMult g q`. -/
lemma bivar_linear_factor_dvd_of_mult {D : ℕ} {g : MvPolynomial (Fin 2) K}
    (hg_hom : g.IsHomogeneous D) (hg0 : g ≠ 0) {q : Fin 2 → K} (hq : q ≠ 0) :
    let ℓ : MvPolynomial (Fin 2) K :=
      MvPolynomial.C (q 1) * MvPolynomial.X 0 - MvPolynomial.C (q 0) * MvPolynomial.X 1
    ∃ g' : MvPolynomial (Fin 2) K,
      g = ℓ ^ (mvPolyMult g q) * g' ∧
      g'.IsHomogeneous (D - mvPolyMult g q) ∧
      g' ≠ 0 ∧
      mvPolyMult g q ≤ D := by
  classical
  intro ℓ
  -- Construct `T, Tinv ∈ GL_2(K)` with `T *ᵥ ![1, 0] = q` and `linSubst Tinv (X 1) = c • ℓ`!
  have hT : ∃ (T Tinv : Matrix (Fin 2) (Fin 2) K) (c : K),
      T * Tinv = 1 ∧ Tinv * T = 1 ∧ T.mulVec ![1, 0] = q ∧ c ≠ 0 ∧
      linSubst Tinv (MvPolynomial.X 1) = MvPolynomial.C c * ℓ := by
    by_cases hq0 : q 0 = 0
    · have hq1 : q 1 ≠ 0 := fun h1 => hq (by ext i; fin_cases i <;> assumption)
      refine ⟨!![0, 1; q 1, 0], !![0, (q 1)⁻¹; 1, 0], (q 1)⁻¹, ?_, ?_, ?_, inv_ne_zero hq1, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hq1]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hq1]
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hq0]
      · unfold linSubst
        simp only [MvPolynomial.aeval_X, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, map_one, map_zero, one_mul,
          zero_mul, add_zero, ℓ, hq0, sub_zero]
        rw [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hq1, map_one, one_mul]
    · refine ⟨!![q 0, 0; q 1, 1], !![(q 0)⁻¹, 0; -(q 1) * (q 0)⁻¹, 1], -(q 0)⁻¹, ?_, ?_, ?_,
        neg_ne_zero.mpr (inv_ne_zero hq0), ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hq0]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hq0]
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · unfold linSubst
        simp only [MvPolynomial.aeval_X, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, map_one, map_neg, map_mul,
          one_mul, ℓ]
        have h1 : (MvPolynomial.C (q 0)⁻¹ : MvPolynomial (Fin 2) K) * MvPolynomial.C (q 0) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hq0, map_one]
        linear_combination -MvPolynomial.X 1 * h1
  obtain ⟨T, Tinv, c, hTT, hTT', hTq, hc0, hlinX1⟩ := hT
  set e := mvPolyMult g q
  set gtilde := linSubst T g
  have hgtilde_ne : gtilde ≠ 0 := by
    intro h0; have := congrArg (linSubst Tinv) h0
    rw [linSubst_mul, hTT, linSubst_one] at this
    exact hg0 (by simpa [linSubst] using this)
  have hgtilde_hom : gtilde.IsHomogeneous D := by
    -- `linSubst T` preserves homogeneity of degree `D`!
    have hsum : gtilde = ∑ s ∈ g.support, linSubst T (MvPolynomial.monomial s (g.coeff s)) := by
      dsimp only [gtilde]; conv_lhs => rw [g.as_sum]
      exact map_sum _ _ _
    rw [hsum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
    have hsdeg : monomDeg s = D := by
      have hw := hg_hom (MvPolynomial.mem_support_iff.mp hs)
      rw [show (1 : Fin 2 → ℕ) = fun _ => 1 from rfl, ← Finsupp.degree_eq_weight_one] at hw
      exact hw
    rw [MvPolynomial.monomial_eq]; unfold linSubst
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    have hC0 : (MvPolynomial.C (g.coeff s) : MvPolynomial (Fin 2) K).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff s)
    have hprod : (MvPolynomial.aeval (fun i => ∑ j : Fin 2, MvPolynomial.C (T i j) * (MvPolynomial.X j : MvPolynomial (Fin 2) K))
        (s.prod fun i k => (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ k)).IsHomogeneous D := by
      have h1 : (s.prod fun i k => (∑ j : Fin 2, MvPolynomial.C (T i j) * (MvPolynomial.X j : MvPolynomial (Fin 2) K)) ^ k).IsHomogeneous
          (∑ i ∈ s.support, s i) := by
        refine MvPolynomial.IsHomogeneous.prod s.support _ _ fun i _ => ?_
        have hlin1 : (∑ j : Fin 2, MvPolynomial.C (T i j) * (MvPolynomial.X j : MvPolynomial (Fin 2) K)).IsHomogeneous 1 :=
          MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
            simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 2) (T i j)).mul
              (MvPolynomial.isHomogeneous_X K j)
        simpa only [one_mul] using hlin1.pow (s i)
      have hpeq : MvPolynomial.aeval (fun i => ∑ j : Fin 2, MvPolynomial.C (T i j) * (MvPolynomial.X j : MvPolynomial (Fin 2) K))
          (s.prod fun i k => (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ k) =
          s.prod fun i k => (∑ j : Fin 2, MvPolynomial.C (T i j) * (MvPolynomial.X j : MvPolynomial (Fin 2) K)) ^ k := by
        rw [map_finsuppProd]; exact Finset.prod_congr rfl fun i _ => by simp
      rw [hpeq, ← hsdeg]; exact h1
    simpa only [zero_add] using hC0.mul hprod
  have he_eq : mvPolyMult gtilde ![1, 0] = e := by
    dsimp only [gtilde, e]; rw [mvPolyMult_linSubst_eq hTT hTT' g ![1, 0] hg0, hTq]
  have hX1_ge : ∀ m ∈ gtilde.support, e ≤ m 1 := fun m hm => by
    rw [← he_eq]; exact bivar_hom_X1_le_of_mult hgtilde_hom hgtilde_ne m hm
  have he_le_D : e ≤ D := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hgtilde_ne
    have h1 := hX1_ge m hm
    have hw := hgtilde_hom (MvPolynomial.mem_support_iff.mp hm)
    rw [show (1 : Fin 2 → ℕ) = fun _ => 1 from rfl, ← Finsupp.degree_eq_weight_one] at hw
    have hsum : m.degree = ∑ i : Fin 2, m i := by
      change m.sum (fun _ k => k) = ∑ i : Fin 2, m i
      exact Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)
    rw [Fin.sum_univ_two] at hsum; omega
  -- Factor `gtilde = X_1^e * htilde` directly!
  let htilde : MvPolynomial (Fin 2) K :=
    ∑ m ∈ gtilde.support, MvPolynomial.monomial (m - Finsupp.single 1 e) (gtilde.coeff m)
  have hgtilde_fac : gtilde = MvPolynomial.X 1 ^ e * htilde := by
    dsimp only [htilde]
    rw [Finset.mul_sum]
    conv_lhs => rw [gtilde.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
    refine congrArg (fun d => MvPolynomial.monomial d (gtilde.coeff m)) ?_
    ext i; fin_cases i
    · simp
    · have := hX1_ge m hm; simp; omega
  have hhtilde_hom : htilde.IsHomogeneous (D - e) := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
    have hdeg : monomDeg (m - Finsupp.single 1 e) = D - e := by
      have hw := hgtilde_hom (MvPolynomial.mem_support_iff.mp hm)
      rw [show (1 : Fin 2 → ℕ) = fun _ => 1 from rfl, ← Finsupp.degree_eq_weight_one] at hw
      have hsum1 : m.degree = ∑ i : Fin 2, m i := by
        change m.sum (fun _ k => k) = ∑ i : Fin 2, m i
        exact Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)
      have hsum2 : (m - Finsupp.single (1 : Fin 2) e).degree = ∑ i : Fin 2, (m - Finsupp.single (1 : Fin 2) e) i := by
        change (m - Finsupp.single (1 : Fin 2) e).sum (fun _ k => k) = ∑ i : Fin 2, (m - Finsupp.single (1 : Fin 2) e) i
        exact Finsupp.sum_fintype (m - Finsupp.single (1 : Fin 2) e) (fun _ k => k) (fun _ => rfl)
      have h1 := hX1_ge m hm
      rw [Fin.sum_univ_two] at hsum1 hsum2
      change (m - Finsupp.single (1 : Fin 2) e).degree = D - e
      simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.zero_ne_one, show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte, tsub_zero] at hsum2
      omega
    intro u hu
    rw [MvPolynomial.coeff_monomial] at hu
    split_ifs at hu with h
    · rw [← h, show (1 : Fin 2 → ℕ) = fun _ => 1 from rfl, ← Finsupp.degree_eq_weight_one]; exact hdeg
    · exact absurd rfl hu
  -- Pull back by `Tinv`: `g = linSubst Tinv gtilde = (C c * ℓ)^e * linSubst Tinv htilde`!
  let g' : MvPolynomial (Fin 2) K := MvPolynomial.C (c ^ e) * linSubst Tinv htilde
  have hg_eq : g = ℓ ^ e * g' := by
    have h1 := congrArg (linSubst Tinv) hgtilde_fac
    rw [linSubst_mul, hTT, linSubst_one] at h1
    rw [h1]
    have h2 : linSubst Tinv (MvPolynomial.X 1 ^ e * htilde) =
        (linSubst Tinv (MvPolynomial.X 1)) ^ e * linSubst Tinv htilde := by
      unfold linSubst; rw [map_mul, map_pow]
    rw [h2, hlinX1, mul_pow]
    dsimp only [g']; rw [map_pow]; ring
  have hg'_ne : g' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hg_eq; exact hg0 hg_eq
  have hg'_hom : g'.IsHomogeneous (D - e) := by
    have hlin_hom : (linSubst Tinv htilde).IsHomogeneous (D - e) := by
      have hsum : linSubst Tinv htilde = ∑ s ∈ htilde.support, linSubst Tinv (MvPolynomial.monomial s (htilde.coeff s)) := by
        conv_lhs => rw [htilde.as_sum]
        exact map_sum _ _ _
      rw [hsum]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
      have hsdeg : monomDeg s = D - e := by
        have hw := hhtilde_hom (MvPolynomial.mem_support_iff.mp hs)
        rw [show (1 : Fin 2 → ℕ) = fun _ => 1 from rfl, ← Finsupp.degree_eq_weight_one] at hw
        exact hw
      rw [MvPolynomial.monomial_eq]; unfold linSubst
      rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      have hC0 : (MvPolynomial.C (htilde.coeff s) : MvPolynomial (Fin 2) K).IsHomogeneous 0 :=
        MvPolynomial.isHomogeneous_C (Fin 2) (htilde.coeff s)
      have hprod : (MvPolynomial.aeval (fun i => ∑ j : Fin 2, MvPolynomial.C (Tinv i j) * (MvPolynomial.X j : MvPolynomial (Fin 2) K))
          (s.prod fun i k => (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ k)).IsHomogeneous (D - e) := by
        have h1 : (s.prod fun i k => (∑ j : Fin 2, MvPolynomial.C (Tinv i j) * (MvPolynomial.X j : MvPolynomial (Fin 2) K)) ^ k).IsHomogeneous
            (∑ i ∈ s.support, s i) := by
          refine MvPolynomial.IsHomogeneous.prod s.support _ _ fun i _ => ?_
          have hlin1 : (∑ j : Fin 2, MvPolynomial.C (Tinv i j) * (MvPolynomial.X j : MvPolynomial (Fin 2) K)).IsHomogeneous 1 :=
            MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
              simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 2) (Tinv i j)).mul
                (MvPolynomial.isHomogeneous_X K j)
          simpa only [one_mul] using hlin1.pow (s i)
        have hpeq : MvPolynomial.aeval (fun i => ∑ j : Fin 2, MvPolynomial.C (Tinv i j) * (MvPolynomial.X j : MvPolynomial (Fin 2) K))
            (s.prod fun i k => (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ k) =
            s.prod fun i k => (∑ j : Fin 2, MvPolynomial.C (Tinv i j) * (MvPolynomial.X j : MvPolynomial (Fin 2) K)) ^ k := by
          rw [map_finsuppProd]; exact Finset.prod_congr rfl fun i _ => by simp
        rw [hpeq, ← hsdeg]; exact h1
      simpa only [zero_add] using hC0.mul hprod
    have hC0 : (MvPolynomial.C (c ^ e) : MvPolynomial (Fin 2) K).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C (Fin 2) (c ^ e)
    simpa only [zero_add] using hC0.mul hlin_hom
  exact ⟨g', hg_eq, hg'_hom, hg'_ne, he_le_D⟩

/-- **Bivariate Root-Order Sum Bound:**
For any field `K`, any nonzero homogeneous `g : MvPolynomial (Fin 2) K` of degree `D`, and any
finite set `Q` of pairwise non-proportional nonzero points in `K^2 \ {0}`,
`∑ q ∈ Q, mvPolyMult g q ≤ D`. -/
theorem sum_mvPolyMult_bivar_le_deg {D : ℕ} {g : MvPolynomial (Fin 2) K}
    (hg_hom : g.IsHomogeneous D) (hg0 : g ≠ 0)
    (Q : Finset (Fin 2 → K))
    (hQ_ne0 : ∀ q ∈ Q, q ≠ 0)
    (hQ_distinct : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → q₁ 0 * q₂ 1 - q₁ 1 * q₂ 0 ≠ 0) :
    ∑ q ∈ Q, mvPolyMult g q ≤ D := by
  classical
  induction Q using Finset.induction_on generalizing D g with
  | empty => simp
  | @insert q s hqs ih =>
    have hq_ne0 : q ≠ 0 := hQ_ne0 q (Finset.mem_insert_self q s)
    obtain ⟨g', hg_eq, hg'_hom, hg'_ne, he_le_D⟩ := bivar_linear_factor_dvd_of_mult hg_hom hg0 hq_ne0
    let ℓ : MvPolynomial (Fin 2) K :=
      MvPolynomial.C (q 1) * MvPolynomial.X 0 - MvPolynomial.C (q 0) * MvPolynomial.X 1
    have hℓ_ne0 : ℓ ≠ 0 := by
      intro h0
      have h1 := congrArg (MvPolynomial.eval ![1, 0]) h0
      have h2 := congrArg (MvPolynomial.eval ![0, 1]) h0
      simp [ℓ] at h1 h2
      exact hq_ne0 (by ext i; fin_cases i <;> assumption)
    -- For every `q' ∈ s`, `ℓ(q') ≠ 0`, so `mvPolyMult g' q' = mvPolyMult g q'`!
    have hmult_eq : ∀ q' ∈ s, mvPolyMult g q' = mvPolyMult g' q' := fun q' hq' => by
      have hne_qq' : q ≠ q' := fun h => hqs (h ▸ hq')
      have hdet := hQ_distinct q (Finset.mem_insert_self q s) q' (Finset.mem_insert_of_mem hq') hne_qq'
      have hℓ_eval : MvPolynomial.eval q' ℓ ≠ 0 := by
        simp only [ℓ, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        intro h0; exact hdet (by linear_combination -h0)
      have hℓ_mult0 : mvPolyMult ℓ q' = 0 := by
        by_contra hpos
        have h1 : 1 ≤ mvPolyMult ℓ q' := by omega
        exact hℓ_eval ((mvPolyMult_pos_iff hℓ_ne0).mp h1)
      have hpow_mult0 : mvPolyMult (ℓ ^ mvPolyMult g q) q' = 0 := by
        have hpow : ∀ n : ℕ, mvPolyMult (ℓ ^ n) q' = n * mvPolyMult ℓ q' := fun n => by
          induction n with
          | zero =>
            rw [pow_zero, zero_mul]
            by_contra hpos
            have h1 : 1 ≤ mvPolyMult (1 : MvPolynomial (Fin 2) K) q' := by omega
            have := (mvPolyMult_pos_iff (one_ne_zero : (1 : MvPolynomial (Fin 2) K) ≠ 0)).mp h1
            simp at this
          | succ n ihn =>
            rw [pow_succ, mvPolyMult_mul (pow_ne_zero n hℓ_ne0) hℓ_ne0, ihn]; ring
        rw [hpow, hℓ_mult0, mul_zero]
      rw [hg_eq, mvPolyMult_mul (pow_ne_zero _ hℓ_ne0) hg'_ne, hpow_mult0, zero_add]
    rw [Finset.sum_insert hqs, Finset.sum_congr rfl hmult_eq]
    have hih := ih hg'_hom hg'_ne
      (fun q' hq' => hQ_ne0 q' (Finset.mem_insert_of_mem hq'))
      (fun q₁ hq₁ q₂ hq₂ hne => hQ_distinct q₁ (Finset.mem_insert_of_mem hq₁) q₂ (Finset.mem_insert_of_mem hq₂) hne)
    have hle : mvPolyMult g q ≤ D := he_le_D
    change mvPolyMult g q + ∑ q' ∈ s, mvPolyMult g' q' ≤ D
    omega

end BivarRoots

/-! ### Pullback Multiplicity & Theorem 4(b) (Rational-Curve Root Counting) -/

section RationalBezout

variable {K : Type*} [Field K]

/-- Multiplicity of a sum is at least the minimum multiplicity of its summands. -/
lemma le_mvPolyMult_sum {σ : Type*} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ K)
    (p : σ → K) (k : ℕ) (hsum : ∑ i ∈ s, f i ≠ 0)
    (hf : ∀ i ∈ s, f i ≠ 0 → k ≤ mvPolyMult (f i) p) :
    k ≤ mvPolyMult (∑ i ∈ s, f i) p := by
  classical
  rw [le_mvPolyMult_iff hsum]
  intro m hm
  have hsh : shiftPoly (∑ i ∈ s, f i) p = ∑ i ∈ s, shiftPoly (f i) p := map_sum _ _ _
  rw [hsh, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
  obtain ⟨i, hi, hcoeff⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hfi_ne : f i ≠ 0 := by
    intro h0; rw [h0, show shiftPoly (0 : MvPolynomial σ K) p = 0 from map_zero _, MvPolynomial.coeff_zero] at hcoeff
    exact hcoeff rfl
  exact (hf i hi hfi_ne).trans (mvPolyMult_le_of_mem_support (MvPolynomial.mem_support_iff.mpr hcoeff))

lemma pullback_expansion {D : ℕ}
    (R : MvPolynomial (Fin 3) K) (hR_hom : R.IsHomogeneous D)
    (f : Fin 3 → MvPolynomial (Fin 2) K)
    (hRtilde : MvPolynomial.aeval f R ≠ 0)
    (p : Fin 3 → K)
    (T Tinv : Matrix (Fin 3) (Fin 3) K)
    (hTT : T * Tinv = 1) (hTT' : Tinv * T = 1)
    (hTp : T.mulVec ![0, 0, 1] = p) :
    let ftilde : Fin 3 → MvPolynomial (Fin 2) K := fun i => ∑ j : Fin 3, MvPolynomial.C (Tinv i j) * f j
    let R' := linSubst T R
    (∀ m ∈ R'.support, mvPolyMult R p ≤ m 0 + m 1) ∧
      MvPolynomial.aeval f R =
        ∑ m ∈ R'.support, MvPolynomial.C (R'.coeff m) * ftilde 0 ^ (m 0) * ftilde 1 ^ (m 1) * ftilde 2 ^ (m 2) := by
  classical
  intro ftilde
  set R' := linSubst T R
  have hR_ne : R ≠ 0 := fun h0 => hRtilde (by rw [h0, map_zero])
  have hR'_ne : R' ≠ 0 := by
    intro h0; have := congrArg (linSubst Tinv) h0
    rw [linSubst_mul, hTT, linSubst_one] at this
    exact hR_ne (by simpa [linSubst] using this)
  have hmultR' : mvPolyMult R' ![0, 0, 1] = mvPolyMult R p := by
    dsimp only [R']; rw [mvPolyMult_linSubst_eq hTT hTT' R ![0, 0, 1] hR_ne, hTp]
  -- `aeval f R = aeval ftilde R'`!
  have haeval_eq : MvPolynomial.aeval f R = MvPolynomial.aeval ftilde R' := by
    dsimp only [R', linSubst]
    rw [aeval_comp_aeval]
    refine congrArg (fun h => MvPolynomial.aeval h R) (funext fun i => ?_)
    simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      MvPolynomial.algebraMap_eq, ftilde, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum : ∀ k : Fin 3, ∑ j : Fin 3, MvPolynomial.C (T i j) * (MvPolynomial.C (Tinv j k) * f k) =
        MvPolynomial.C ((T * Tinv) i k) * f k := fun k => by
      simp only [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← MvPolynomial.C_mul]
    simp_rw [hsum, hTT]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Matrix.one_apply, Ne.symm hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  -- Every monomial `m ∈ R'.support` has `m 0 + m 1 ≥ mvPolyMult R' ![0, 0, 1]`!
  have hR'_hom : R'.IsHomogeneous D := by
    have hsum : R' = ∑ s ∈ R.support, linSubst T (MvPolynomial.monomial s (R.coeff s)) := by
      dsimp only [R']; conv_lhs => rw [R.as_sum]
      exact map_sum _ _ _
    rw [hsum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
    have hsdeg : monomDeg s = D := by
      have hw := hR_hom (MvPolynomial.mem_support_iff.mp hs)
      rw [show (1 : Fin 3 → ℕ) = fun _ => 1 from rfl, ← Finsupp.degree_eq_weight_one] at hw
      exact hw
    rw [MvPolynomial.monomial_eq]; unfold linSubst
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    have hC0 : (MvPolynomial.C (R.coeff s) : MvPolynomial (Fin 3) K).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C (Fin 3) (R.coeff s)
    have hprod : (MvPolynomial.aeval (fun i => ∑ j : Fin 3, MvPolynomial.C (T i j) * (MvPolynomial.X j : MvPolynomial (Fin 3) K))
        (s.prod fun i k => (MvPolynomial.X i : MvPolynomial (Fin 3) K) ^ k)).IsHomogeneous D := by
      have h1 : (s.prod fun i k => (∑ j : Fin 3, MvPolynomial.C (T i j) * (MvPolynomial.X j : MvPolynomial (Fin 3) K)) ^ k).IsHomogeneous
          (∑ i ∈ s.support, s i) := by
        refine MvPolynomial.IsHomogeneous.prod s.support _ _ fun i _ => ?_
        have hlin1 : (∑ j : Fin 3, MvPolynomial.C (T i j) * (MvPolynomial.X j : MvPolynomial (Fin 3) K)).IsHomogeneous 1 :=
          MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
            simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) (T i j)).mul
              (MvPolynomial.isHomogeneous_X K j)
        simpa only [one_mul] using hlin1.pow (s i)
      have hpeq : MvPolynomial.aeval (fun i => ∑ j : Fin 3, MvPolynomial.C (T i j) * (MvPolynomial.X j : MvPolynomial (Fin 3) K))
          (s.prod fun i k => (MvPolynomial.X i : MvPolynomial (Fin 3) K) ^ k) =
          s.prod fun i k => (∑ j : Fin 3, MvPolynomial.C (T i j) * (MvPolynomial.X j : MvPolynomial (Fin 3) K)) ^ k := by
        rw [map_finsuppProd]; exact Finset.prod_congr rfl fun i _ => by simp
      rw [hpeq, ← hsdeg]; exact h1
    simpa only [zero_add] using hC0.mul hprod
  have hxy_ge : ∀ m ∈ R'.support, mvPolyMult R p ≤ m 0 + m 1 := fun m hm => by
    rw [← hmultR']
    -- In `shiftPoly R' ![0, 0, 1]`, the coefficient of `single 0 (m 0) + single 1 (m 1)` is `R'.coeff m ≠ 0`!
    let target : Fin 3 →₀ ℕ := Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)
    have hcoeff : (shiftPoly R' ![0, 0, 1]).coeff target = R'.coeff m := by
      have hsum : shiftPoly R' ![0, 0, 1] = ∑ s ∈ R'.support, shiftPoly (MvPolynomial.monomial s (R'.coeff s)) ![0, 0, 1] := by
        conv_lhs => rw [R'.as_sum]
        exact map_sum _ _ _
      rw [hsum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single m]
      · have hmon : shiftPoly (MvPolynomial.monomial m (R'.coeff m)) ![0, 0, 1] =
            (MvPolynomial.C (R'.coeff m) * (MvPolynomial.X 2 + 1) ^ (m 2)) * MvPolynomial.X 0 ^ (m 0) * MvPolynomial.X 1 ^ (m 1) := by
          rw [MvPolynomial.monomial_eq]; unfold shiftPoly
          rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_finsuppProd]
          have hfp : (m.prod fun (i : Fin 3) (e : ℕ) => MvPolynomial.aeval (fun j : Fin 3 => MvPolynomial.X j + MvPolynomial.C ((![0, 0, 1] : Fin 3 → K) j)) ((MvPolynomial.X i : MvPolynomial (Fin 3) K) ^ e)) =
              MvPolynomial.X 0 ^ (m 0) * MvPolynomial.X 1 ^ (m 1) * (MvPolynomial.X 2 + 1) ^ (m 2) := by
            rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_three]
            simp [map_pow, MvPolynomial.aeval_X, mul_assoc]
          rw [hfp]; ring
        rw [hmon, coeff_mul_X_pow_ite, if_pos (by simp [target])]
        rw [coeff_mul_X_pow_ite, if_pos (by simp [target])]
        have hsub0 : target - Finsupp.single (1 : Fin 3) (m 1) - Finsupp.single (0 : Fin 3) (m 0) = 0 := by
          ext i; fin_cases i <;> simp [target]
        rw [hsub0, MvPolynomial.coeff_C_mul, ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
        simp
      · intro s hs hsm
        have hdeg_eq : s 0 + s 1 + s 2 = m 0 + m 1 + m 2 := by
          have hw1 := hR'_hom (MvPolynomial.mem_support_iff.mp hs)
          have hw2 := hR'_hom (MvPolynomial.mem_support_iff.mp hm)
          rw [show (1 : Fin 3 → ℕ) = fun _ => 1 from rfl, ← Finsupp.degree_eq_weight_one] at hw1 hw2
          have hs1 : s.degree = ∑ i : Fin 3, s i := by
            change s.sum (fun _ k => k) = _; exact Finsupp.sum_fintype s _ (fun _ => rfl)
          have hm1 : m.degree = ∑ i : Fin 3, m i := by
            change m.sum (fun _ k => k) = _; exact Finsupp.sum_fintype m _ (fun _ => rfl)
          rw [Fin.sum_univ_three] at hs1 hm1; omega
        have hne01 : s 0 ≠ m 0 ∨ s 1 ≠ m 1 := by
          by_contra hboth; push_neg at hboth
          apply hsm; ext i; fin_cases i
          · exact hboth.1
          · exact hboth.2
          · change s 2 = m 2; omega
        have hmon : shiftPoly (MvPolynomial.monomial s (R'.coeff s)) ![0, 0, 1] =
            (MvPolynomial.C (R'.coeff s) * (MvPolynomial.X 2 + 1) ^ (s 2)) * MvPolynomial.X 0 ^ (s 0) * MvPolynomial.X 1 ^ (s 1) := by
          rw [MvPolynomial.monomial_eq]; unfold shiftPoly
          rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_finsuppProd]
          have hfp : (s.prod fun (i : Fin 3) (e : ℕ) => MvPolynomial.aeval (fun j : Fin 3 => MvPolynomial.X j + MvPolynomial.C ((![0, 0, 1] : Fin 3 → K) j)) ((MvPolynomial.X i : MvPolynomial (Fin 3) K) ^ e)) =
              MvPolynomial.X 0 ^ (s 0) * MvPolynomial.X 1 ^ (s 1) * (MvPolynomial.X 2 + 1) ^ (s 2) := by
            rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_three]
            simp [map_pow, MvPolynomial.aeval_X, mul_assoc]
          rw [hfp]; ring
        rw [hmon, coeff_mul_X_pow_ite]
        split_ifs with h1
        · rw [coeff_mul_X_pow_ite]
          split_ifs with h0
          · rw [MvPolynomial.coeff_C_mul]
            have hno01 : ∀ (k : ℕ) (d : Fin 3 →₀ ℕ), d 0 ≠ 0 ∨ d 1 ≠ 0 →
                ((MvPolynomial.X (2 : Fin 3) + 1 : MvPolynomial (Fin 3) K) ^ k).coeff d = 0 := by
              intro k; induction k with
              | zero =>
                intro d hd; rw [pow_zero, MvPolynomial.coeff_one, if_neg]
                rintro rfl; rcases hd with h | h <;> exact h rfl
              | succ k ih =>
                intro d hd
                rw [pow_succ, mul_add, mul_one, MvPolynomial.coeff_add, ih d hd, add_zero, MvPolynomial.coeff_mul_X']
                split_ifs with h2
                · exact ih (d - Finsupp.single 2 1) (by rcases hd with h | h <;> [left; right] <;> simpa using h)
                · rfl
            have hne_rem : (target - Finsupp.single (1 : Fin 3) (s 1) - Finsupp.single (0 : Fin 3) (s 0)) 0 ≠ 0 ∨
                (target - Finsupp.single (1 : Fin 3) (s 1) - Finsupp.single (0 : Fin 3) (s 0)) 1 ≠ 0 := by
              simp only [Finsupp.tsub_apply, target, Finsupp.add_apply, Finsupp.single_apply,
                Fin.zero_ne_one, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, add_zero, zero_add, tsub_zero] at h1 h0 ⊢
              rcases hne01 with h | h <;> [left; right] <;> omega
            rw [hno01 (s 2) _ hne_rem, mul_zero]
          · rfl
        · rfl
      · intro hnot; exact absurd hm hnot
    have hmem : target ∈ (shiftPoly R' ![0, 0, 1]).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]; exact MvPolynomial.mem_support_iff.mp hm
    have hle := mvPolyMult_le_of_mem_support hmem
    have hdeg_t : monomDeg target = m 0 + m 1 := by
      dsimp only [target]; rw [monomDeg_add, monomDeg_single, monomDeg_single]
    rwa [hdeg_t] at hle
  -- Now expand `aeval ftilde R' = ∑ m ∈ R'.support, C (R'.coeff m) * ftilde 0 ^ (m 0) * ftilde 1 ^ (m 1) * ftilde 2 ^ (m 2)`!
  have hexpand : MvPolynomial.aeval ftilde R' =
      ∑ m ∈ R'.support, MvPolynomial.C (R'.coeff m) * ftilde 0 ^ (m 0) * ftilde 1 ^ (m 1) * ftilde 2 ^ (m 2) := by
    conv_lhs => rw [R'.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      map_finsuppProd, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_three]
    simp [map_pow, MvPolynomial.aeval_X, mul_assoc]
  exact ⟨hxy_ge,haeval_eq.trans hexpand⟩

/-- Pullback multiplicity inequality: for `R : MvPolynomial (Fin 3) K` homogeneous of degree `D`,
`f : Fin 3 → MvPolynomial (Fin 2) K` with `R̃ = aeval f R ≠ 0`, `T ∈ GL_3(K)` sending `(0,0,1) ↦ p`,
and `f̃ = T⁻¹ * f`, at any `q : Fin 2 → K`:
`mvPolyMult R p * min (mvPolyMult (f̃ 0) q) (mvPolyMult (f̃ 1) q) ≤ mvPolyMult R̃ q`. -/
theorem mvPolyMult_pullback_ge {D : ℕ}
    (R : MvPolynomial (Fin 3) K) (hR_hom : R.IsHomogeneous D)
    (f : Fin 3 → MvPolynomial (Fin 2) K)
    (hRtilde : MvPolynomial.aeval f R ≠ 0)
    (p : Fin 3 → K) (q : Fin 2 → K)
    (T Tinv : Matrix (Fin 3) (Fin 3) K)
    (hTT : T * Tinv = 1) (hTT' : Tinv * T = 1)
    (hTp : T.mulVec ![0, 0, 1] = p) :
    let ftilde : Fin 3 → MvPolynomial (Fin 2) K := fun i => ∑ j : Fin 3, MvPolynomial.C (Tinv i j) * f j
    mvPolyMult R p * min (mvPolyMult (ftilde 0) q) (mvPolyMult (ftilde 1) q) ≤
      mvPolyMult (MvPolynomial.aeval f R) q := by
  classical
  intro ftilde
  let R' := linSubst T R
  obtain ⟨hxy_ge,hexpand⟩ := pullback_expansion R hR_hom f hRtilde p T Tinv hTT hTT' hTp
  change MvPolynomial.aeval f R =
      ∑ m ∈ R'.support, MvPolynomial.C (R'.coeff m) * ftilde 0 ^ (m 0) * ftilde 1 ^ (m 1) * ftilde 2 ^ (m 2) at hexpand
  rw [hexpand]
  refine le_mvPolyMult_sum R'.support _ q _ (by rw [← hexpand]; exact hRtilde) ?_
  intro m hm hterm_ne
  set e := min (mvPolyMult (ftilde 0) q) (mvPolyMult (ftilde 1) q)
  have hpow_mult : ∀ (h : MvPolynomial (Fin 2) K) (n : ℕ), h ^ n ≠ 0 →
      n * mvPolyMult h q ≤ mvPolyMult (h ^ n) q := fun h n hn => by
    induction n with
    | zero => simp
    | succ n ihn =>
      have hh : h ≠ 0 := fun h0 => hn (by rw [h0, zero_pow (Nat.succ_ne_zero n)])
      have hhn : h ^ n ≠ 0 := pow_ne_zero n hh
      rw [pow_succ, mvPolyMult_mul hhn hh, Nat.succ_mul]
      have := ihn hhn; omega
  have hneC : MvPolynomial.C (R'.coeff m) ≠ (0 : MvPolynomial (Fin 2) K) := fun h0 => hterm_ne (by simp [h0])
  have hne0 : ftilde 0 ^ (m 0) ≠ 0 := fun h0 => hterm_ne (by simp [h0])
  have hne1 : ftilde 1 ^ (m 1) ≠ 0 := fun h0 => hterm_ne (by simp [h0])
  have hne2 : ftilde 2 ^ (m 2) ≠ 0 := fun h0 => hterm_ne (by simp [h0])
  rw [mvPolyMult_mul (mul_ne_zero (mul_ne_zero hneC hne0) hne1) hne2,
      mvPolyMult_mul (mul_ne_zero hneC hne0) hne1,
      mvPolyMult_mul hneC hne0]
  have h0 := hpow_mult (ftilde 0) (m 0) hne0
  have h1 := hpow_mult (ftilde 1) (m 1) hne1
  have hxy := hxy_ge m hm
  have he0 : e ≤ mvPolyMult (ftilde 0) q := min_le_left _ _
  have he1 : e ≤ mvPolyMult (ftilde 1) q := min_le_right _ _
  calc mvPolyMult R p * e ≤ (m 0 + m 1) * e := Nat.mul_le_mul_right e hxy
    _ = m 0 * e + m 1 * e := Nat.add_mul _ _ _
    _ ≤ m 0 * mvPolyMult (ftilde 0) q + m 1 * mvPolyMult (ftilde 1) q :=
        Nat.add_le_add (Nat.mul_le_mul_left _ he0) (Nat.mul_le_mul_left _ he1)
    _ ≤ mvPolyMult (ftilde 0 ^ m 0) q + mvPolyMult (ftilde 1 ^ m 1) q := Nat.add_le_add h0 h1
    _ ≤ _ := by omega

/-- **Theorem 4(b) (Rational-Curve Root Counting, Eq. (7)):**
Let `f = (f_0, f_1, f_2)` be a homogeneous degree-`L` parametrization of a curve `C` of degree `L`,
`R` a nonzero homogeneous polynomial of degree `D` with `R̃ = R(f_0, f_1, f_2) ≠ 0`, and `S` a
finite set of pairwise non-proportional nonzero points `p ∈ K^3 \ {0}` where each `p ∈ S` has a
finite fiber `Q_p` of pairwise non-proportional nonzero preimages `q ∈ K^2 \ {0}` (pairwise
disjoint across distinct `p ∈ S`) with total vanishing order
`∑_{q ∈ Q_p} min(ord_q(f̃_0), ord_q(f̃_1)) ≥ mult_p(C)`. Then
`∑_{p ∈ S} mult_p(C) * mult_p(R) ≤ L * D`. -/
theorem thm_syzygy_b {L D : ℕ}
    (C R : MvPolynomial (Fin 3) K) (hR_hom : R.IsHomogeneous D)
    (f : Fin 3 → MvPolynomial (Fin 2) K)
    (hf_hom : ∀ i : Fin 3, (f i).IsHomogeneous L)
    (hRtilde : MvPolynomial.aeval f R ≠ 0)
    (S : Finset (Fin 3 → K))
    (Q : (Fin 3 → K) → Finset (Fin 2 → K))
    (hQ_ne0 : ∀ p ∈ S, ∀ q ∈ Q p, q ≠ 0)
    (hQ_distinct : ∀ p₁ ∈ S, ∀ q₁ ∈ Q p₁, ∀ p₂ ∈ S, ∀ q₂ ∈ Q p₂,
      (p₁ ≠ p₂ ∨ q₁ ≠ q₂) → q₁ 0 * q₂ 1 - q₁ 1 * q₂ 0 ≠ 0)
    (hbirat : ∀ p ∈ S, ∃ (T Tinv : Matrix (Fin 3) (Fin 3) K),
      T * Tinv = 1 ∧ Tinv * T = 1 ∧ T.mulVec ![0, 0, 1] = p ∧
      mvPolyMult C p ≤ ∑ q ∈ Q p,
        min (mvPolyMult (∑ j : Fin 3, MvPolynomial.C (Tinv 0 j) * f j) q)
            (mvPolyMult (∑ j : Fin 3, MvPolynomial.C (Tinv 1 j) * f j) q)) :
    ∑ p ∈ S, mvPolyMult C p * mvPolyMult R p ≤ L * D := by
  classical
  -- 1. `R̃ = aeval f R` is homogeneous of degree `L * D`!
  have hRtilde_hom : (MvPolynomial.aeval f R).IsHomogeneous (L * D) := by
    have hsum : MvPolynomial.aeval f R = ∑ s ∈ R.support, MvPolynomial.aeval f (MvPolynomial.monomial s (R.coeff s)) := by
      conv_lhs => rw [R.as_sum]; exact map_sum _ _ _
    rw [hsum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
    have hsdeg : monomDeg s = D := by
      have hw := hR_hom (MvPolynomial.mem_support_iff.mp hs)
      rw [show (1 : Fin 3 → ℕ) = fun _ => 1 from rfl, ← Finsupp.degree_eq_weight_one] at hw
      exact hw
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      map_finsuppProd]
    have hC0 : (MvPolynomial.C (R.coeff s) : MvPolynomial (Fin 2) K).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C (Fin 2) (R.coeff s)
    have hprod : (s.prod fun i e => MvPolynomial.aeval f ((MvPolynomial.X i : MvPolynomial (Fin 3) K) ^ e)).IsHomogeneous (L * D) := by
      have h1 : (s.prod fun i e => (f i) ^ e).IsHomogeneous (∑ i ∈ s.support, L * s i) :=
        MvPolynomial.IsHomogeneous.prod s.support _ _ fun i _ => (hf_hom i).pow (s i)
      have hpeq : (s.prod fun i e => MvPolynomial.aeval f ((MvPolynomial.X i : MvPolynomial (Fin 3) K) ^ e)) =
          s.prod fun i e => (f i) ^ e :=
        Finset.prod_congr rfl fun i _ => by simp [map_pow]
      have hdeg_eq : ∑ i ∈ s.support, L * s i = L * D := by
        rw [← Finset.mul_sum]; exact congrArg (L * ·) hsdeg
      rw [hpeq, ← hdeg_eq]; exact h1
    simpa only [zero_add] using hC0.mul hprod
  -- 2. For each `p ∈ S`, `mvPolyMult C p * mvPolyMult R p ≤ ∑ q ∈ Q p, mvPolyMult R̃ q`!
  have hper_p : ∀ p ∈ S, mvPolyMult C p * mvPolyMult R p ≤ ∑ q ∈ Q p, mvPolyMult (MvPolynomial.aeval f R) q := fun p hp => by
    obtain ⟨T, Tinv, hTT, hTT', hTp, hord⟩ := hbirat p hp
    calc mvPolyMult C p * mvPolyMult R p
        ≤ (∑ q ∈ Q p, min (mvPolyMult (∑ j : Fin 3, MvPolynomial.C (Tinv 0 j) * f j) q)
            (mvPolyMult (∑ j : Fin 3, MvPolynomial.C (Tinv 1 j) * f j) q)) * mvPolyMult R p :=
          Nat.mul_le_mul_right _ hord
      _ = ∑ q ∈ Q p, mvPolyMult R p * min (mvPolyMult (∑ j : Fin 3, MvPolynomial.C (Tinv 0 j) * f j) q)
            (mvPolyMult (∑ j : Fin 3, MvPolynomial.C (Tinv 1 j) * f j) q) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => mul_comm _ _
      _ ≤ ∑ q ∈ Q p, mvPolyMult (MvPolynomial.aeval f R) q :=
          Finset.sum_le_sum fun q _ => mvPolyMult_pullback_ge R hR_hom f hRtilde p q T Tinv hTT hTT' hTp
  -- 3. Sum over `p ∈ S` and apply `sum_mvPolyMult_bivar_le_deg` to `Qall = S.biUnion Q`!
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin 3 → K)) Q := by
    intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint (Q p₁) (Q p₂)
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    have := hQ_distinct p₁ hp₁ q hq₁ p₂ hp₂ q hq₂ (Or.inl hne)
    exact this (by ring)
  calc ∑ p ∈ S, mvPolyMult C p * mvPolyMult R p
      ≤ ∑ p ∈ S, ∑ q ∈ Q p, mvPolyMult (MvPolynomial.aeval f R) q := Finset.sum_le_sum hper_p
    _ = ∑ q ∈ S.biUnion Q, mvPolyMult (MvPolynomial.aeval f R) q := (Finset.sum_biUnion hdisj).symm
    _ ≤ L * D := by
        refine sum_mvPolyMult_bivar_le_deg hRtilde_hom hRtilde (S.biUnion Q) ?_ ?_
        · intro q hq
          rcases Finset.mem_biUnion.mp hq with ⟨p, hp, hqp⟩
          exact hQ_ne0 p hp q hqp
        · intro q₁ hq₁ q₂ hq₂ hne
          rcases Finset.mem_biUnion.mp hq₁ with ⟨p₁, hp₁, hq₁p⟩
          rcases Finset.mem_biUnion.mp hq₂ with ⟨p₂, hp₂, hq₂p⟩
          exact hQ_distinct p₁ hp₁ q₁ hq₁p p₂ hp₂ q₂ hq₂p (Or.inr hne)

end RationalBezout

/-! ### Theorem 4(d): Universal Syzygy Matrix-Pencil Theorem ($\mu$-basis / Hilbert–Burch) -/

section SyzygyTheorem

variable {Fq : Type*} [Field Fq]

/-- Cross product of two triples in `(MvPolynomial (Fin 2) Fq)^3`. -/
noncomputable def polyCross (u v : Fin 3 → MvPolynomial (Fin 2) Fq) : Fin 3 → MvPolynomial (Fin 2) Fq :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Dot product of two triples in `(MvPolynomial (Fin 2) Fq)^3`. -/
noncomputable def polyDot (u v : Fin 3 → MvPolynomial (Fin 2) Fq) : MvPolynomial (Fin 2) Fq :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- The degree-`d` homogeneous polynomial subspace of `Fq[s, t]` (dimension `d + 1`),
identified with `Fin (d + 1) → Fq` via `c ↦ ∑ j : Fin (d + 1), C (c j) * X 0 ^ (d - j) * X 1 ^ j`. -/
noncomputable def homBivarOfVec (d : ℕ) : (Fin (d + 1) → Fq) →ₗ[Fq] MvPolynomial (Fin 2) Fq where
  toFun c := ∑ j : Fin (d + 1), MvPolynomial.C (c j) * MvPolynomial.X 0 ^ (d - j.val) * MvPolynomial.X 1 ^ j.val
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, MvPolynomial.smul_eq_C_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring

lemma homBivarOfVec_isHomogeneous (d : ℕ) (c : Fin (d + 1) → Fq) :
    (homBivarOfVec d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  have hC0 : (MvPolynomial.C (c j) : MvPolynomial (Fin 2) Fq).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin 2) (c j)
  have hX0 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) Fq) ^ (d - j.val)).IsHomogeneous (d - j.val) := by
    simpa only [one_mul] using (MvPolynomial.isHomogeneous_X Fq (0 : Fin 2)).pow (d - j.val)
  have hX1 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) Fq) ^ j.val).IsHomogeneous j.val := by
    simpa only [one_mul] using (MvPolynomial.isHomogeneous_X Fq (1 : Fin 2)).pow j.val
  have h1 := (hC0.mul hX0).mul hX1
  have hd : 0 + (d - j.val) + j.val = d := by omega
  rwa [hd] at h1

lemma homBivarOfVec_injective (d : ℕ) : Function.Injective (homBivarOfVec (Fq := Fq) d) := by
  intro c₁ c₂ heq
  ext j
  let m : Fin 2 →₀ ℕ := Finsupp.single 0 (d - j.val) + Finsupp.single 1 j.val
  have hcoeff : ∀ c : Fin (d + 1) → Fq, (homBivarOfVec d c).coeff m = c j := fun c => by
    dsimp only [homBivarOfVec, LinearMap.coe_mk, AddHom.coe_mk]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j]
    · rw [coeff_mul_X_pow_ite, if_pos (by simp [m])]
      rw [coeff_mul_X_pow_ite, if_pos (by simp [m])]
      have h0 : m - Finsupp.single 1 j.val - Finsupp.single 0 (d - j.val) = 0 := by
        ext i; fin_cases i <;> simp [m]
      rw [h0, MvPolynomial.coeff_C, if_pos rfl]
    · intro k _ hkj
      have hm_eq : MvPolynomial.C (c k) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) Fq) ^ (d - k.val) * MvPolynomial.X 1 ^ k.val =
          MvPolynomial.monomial (Finsupp.single 0 (d - k.val) + Finsupp.single 1 k.val) (c k) := by
        rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul, mul_one]
      rw [hm_eq, MvPolynomial.coeff_monomial, if_neg]
      intro h; apply hkj; apply Fin.ext
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
      simpa [m] using this
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [← hcoeff c₁, ← hcoeff c₂, heq]

/-- Every homogeneous bivariate polynomial of degree `d` lies in the range of `homBivarOfVec d`. -/
lemma exists_homBivarOfVec {d : ℕ} {g : MvPolynomial (Fin 2) Fq} (hg : g.IsHomogeneous d) :
    ∃ c : Fin (d + 1) → Fq, homBivarOfVec d c = g := by
  classical
  refine ⟨fun j => g.coeff (Finsupp.single 0 (d - j.val) + Finsupp.single 1 j.val), ?_⟩
  ext m
  by_cases hm : m ∈ g.support
  · have hdeg : m 0 + m 1 = d := by
      have hw := hg (MvPolynomial.mem_support_iff.mp hm)
      rw [show (1 : Fin 2 → ℕ) = fun _ => 1 from rfl, ← Finsupp.degree_eq_weight_one] at hw
      have hsum : m.degree = ∑ i : Fin 2, m i := by
        change m.sum (fun _ k => k) = _; exact Finsupp.sum_fintype m _ (fun _ => rfl)
      rw [Fin.sum_univ_two] at hsum; omega
    let j0 : Fin (d + 1) := ⟨m 1, by omega⟩
    have hm_eq : m = Finsupp.single 0 (d - j0.val) + Finsupp.single 1 j0.val := by
      ext i; fin_cases i <;> simp [j0] <;> omega
    dsimp only [homBivarOfVec, LinearMap.coe_mk, AddHom.coe_mk]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j0]
    · have hmon : MvPolynomial.C (g.coeff (Finsupp.single 0 (d - j0.val) + Finsupp.single 1 j0.val)) *
          MvPolynomial.X 0 ^ (d - j0.val) * MvPolynomial.X 1 ^ j0.val =
          MvPolynomial.monomial m (g.coeff m) := by
        rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul, mul_one, ← hm_eq]
      rw [hmon, MvPolynomial.coeff_monomial, if_pos rfl]
    · intro k _ hkj
      have hmon : MvPolynomial.C (g.coeff (Finsupp.single 0 (d - k.val) + Finsupp.single 1 k.val)) *
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) Fq) ^ (d - k.val) * MvPolynomial.X 1 ^ k.val =
          MvPolynomial.monomial (Finsupp.single 0 (d - k.val) + Finsupp.single 1 k.val)
            (g.coeff (Finsupp.single 0 (d - k.val) + Finsupp.single 1 k.val)) := by
        rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul, mul_one]
      rw [hmon, MvPolynomial.coeff_monomial, if_neg]
      intro h; apply hkj; apply Fin.ext
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
      simpa [j0] using this
    · intro h; exact absurd (Finset.mem_univ j0) h
  · rw [MvPolynomial.mem_support_iff, not_not] at hm
    rw [hm]
    dsimp only [homBivarOfVec, LinearMap.coe_mk, AddHom.coe_mk]
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hmon : MvPolynomial.C (g.coeff (Finsupp.single 0 (d - k.val) + Finsupp.single 1 k.val)) *
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) Fq) ^ (d - k.val) * MvPolynomial.X 1 ^ k.val =
        MvPolynomial.monomial (Finsupp.single 0 (d - k.val) + Finsupp.single 1 k.val)
          (g.coeff (Finsupp.single 0 (d - k.val) + Finsupp.single 1 k.val)) := by
      rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, mul_one]
    rw [hmon, MvPolynomial.coeff_monomial]
    split_ifs with h
    · rw [h, hm]
    · rfl

/-- The degree-`(L - 1)` syzygy space `Syz_{L-1}(f_0, f_1, f_2)` represented as triples of
coefficient vectors in `Fin 3 → Fin L → Fq`. -/
noncomputable def SyzVecSpace (f : Fin 3 → MvPolynomial (Fin 2) Fq) (L : ℕ) :
    Submodule Fq (Fin 3 → Fin L → Fq) :=
  LinearMap.ker
    ({ toFun := fun g =>
         ∑ i : Fin 3, (∑ j : Fin L, MvPolynomial.C (g i j) * MvPolynomial.X 0 ^ (L - 1 - j.val) * MvPolynomial.X 1 ^ j.val) * f i
       map_add' := fun g₁ g₂ => by
         simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
       map_smul' := fun a g => by
         simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, MvPolynomial.smul_eq_C_mul,
           Finset.mul_sum, Finset.sum_mul]
         refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring } :
      (Fin 3 → Fin L → Fq) →ₗ[Fq] MvPolynomial (Fin 2) Fq)

/-- Given a `μ`-basis `(μ₁, μ₂)` of `f = (f_0, f_1, f_2)` of degrees `d₁, d₂ ≥ 1` with
`d₁ + d₂ = L` and `μ₁ × μ₂ = lam0 • f` (`lam0 ≠ 0`), **Theorem 4(d) (Dimension Part)**:
`dim_{Fq} Syz_{L-1}(f_0, f_1, f_2) = L` exactly! -/
theorem thm_syzygy_d_dim {L d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hL : d₁ + d₂ = L)
    (f : Fin 3 → MvPolynomial (Fin 2) Fq)
    (hf_ne : ∃ i : Fin 3, f i ≠ 0)
    (hf_hom : ∀ i : Fin 3, (f i).IsHomogeneous L)
    (hf_coprime_div : ∀ (v : Fin 3 → MvPolynomial (Fin 2) Fq) (dv : ℕ),
      (∀ i : Fin 3, (v i).IsHomogeneous dv) →
      (∀ i j : Fin 3, f i * v j = f j * v i) →
      ∃ a : MvPolynomial (Fin 2) Fq, a.IsHomogeneous (dv - L) ∧ ∀ i : Fin 3, v i = a * f i)
    (μ₁ μ₂ : Fin 3 → MvPolynomial (Fin 2) Fq)
    (hμ₁_hom : ∀ i : Fin 3, (μ₁ i).IsHomogeneous d₁)
    (hμ₂_hom : ∀ i : Fin 3, (μ₂ i).IsHomogeneous d₂)
    (hμ₁_syz : polyDot μ₁ f = 0) (hμ₂_syz : polyDot μ₂ f = 0)
    (lam0 : Fq) (hlam0 : lam0 ≠ 0)
    (hcross : ∀ i : Fin 3, polyCross μ₁ μ₂ i = MvPolynomial.C lam0 * f i) :
    Module.finrank Fq (SyzVecSpace f L) = L := by
  classical
  have hL1 : L - 1 + 1 = L := by omega
  have hd₁1 : d₁ - 1 + 1 = d₁ := by omega
  have hd₂1 : d₂ - 1 + 1 = d₂ := by omega
  let vecOfHom (p : MvPolynomial (Fin 2) Fq) : Fin L → Fq :=
    fun j => p.coeff (Finsupp.single 0 (L - 1 - j.val) + Finsupp.single 1 j.val)
  have hvec_hom : ∀ p : MvPolynomial (Fin 2) Fq, p.IsHomogeneous (L - 1) →
      homBivarOfVec (L - 1) (vecOfHom p ∘ Fin.cast hL1) = p := by
    intro p hp
    obtain ⟨c, hc⟩ := exists_homBivarOfVec hp
    have hce : (vecOfHom p ∘ Fin.cast hL1) = c := by
      funext j
      dsimp only [Function.comp_apply, vecOfHom, Fin.cast]
      rw [← hc]
      dsimp only [homBivarOfVec, LinearMap.coe_mk, AddHom.coe_mk]
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j]
      · have hmon : (MvPolynomial.C (c j) : MvPolynomial (Fin 2) Fq) * MvPolynomial.X 0 ^ (L - 1 - j.val) * MvPolynomial.X 1 ^ j.val =
            MvPolynomial.monomial (Finsupp.single 0 (L - 1 - j.val) + Finsupp.single 1 j.val) (c j) := by
          rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul, mul_one]
        rw [congrArg (fun q : MvPolynomial (Fin 2) Fq => q.coeff (Finsupp.single 0 (L - 1 - j.val) + Finsupp.single 1 j.val)) hmon,
          MvPolynomial.coeff_monomial, if_pos rfl]
      · intro k _ hkj
        have hmon : (MvPolynomial.C (c k) : MvPolynomial (Fin 2) Fq) * MvPolynomial.X 0 ^ (L - 1 - k.val) * MvPolynomial.X 1 ^ k.val =
            MvPolynomial.monomial (Finsupp.single 0 (L - 1 - k.val) + Finsupp.single 1 k.val) (c k) := by
          rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul, mul_one]
        rw [congrArg (fun q : MvPolynomial (Fin 2) Fq => q.coeff (Finsupp.single 0 (L - 1 - j.val) + Finsupp.single 1 j.val)) hmon,
          MvPolynomial.coeff_monomial, if_neg]
        intro h; apply hkj; apply Fin.ext
        have := congrArg (fun u : Fin 2 →₀ ℕ => u 1) h
        simpa using this
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hce, hc]
  -- Sylvester map `Φ : (Fin (d₂ - 1 + 1) → Fq) × (Fin (d₁ - 1 + 1) → Fq) →ₗ[Fq] SyzVecSpace f L`!
  let Φ_raw (ab : (Fin (d₂ - 1 + 1) → Fq) × (Fin (d₁ - 1 + 1) → Fq)) (i : Fin 3) :
      MvPolynomial (Fin 2) Fq :=
    homBivarOfVec (d₂ - 1) ab.1 * μ₁ i + homBivarOfVec (d₁ - 1) ab.2 * μ₂ i
  have hΦ_hom : ∀ ab i, (Φ_raw ab i).IsHomogeneous (L - 1) := fun ab i => by
    have h1 := (homBivarOfVec_isHomogeneous (d₂ - 1) ab.1).mul (hμ₁_hom i)
    have h2 := (homBivarOfVec_isHomogeneous (d₁ - 1) ab.2).mul (hμ₂_hom i)
    have heq1 : d₂ - 1 + d₁ = L - 1 := by omega
    have heq2 : d₁ - 1 + d₂ = L - 1 := by omega
    rw [heq1] at h1; rw [heq2] at h2
    exact h1.add h2
  have hΦ_syz : ∀ ab, (fun i => vecOfHom (Φ_raw ab i)) ∈ SyzVecSpace f L := fun ab => by
    rw [SyzVecSpace, LinearMap.mem_ker]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hcast : ∀ i : Fin 3, homBivarOfVec (L - 1) (vecOfHom (Φ_raw ab i) ∘ Fin.cast hL1) = Φ_raw ab i :=
      fun i => hvec_hom (Φ_raw ab i) (hΦ_hom ab i)
    -- Relate `homBivarOfVec (L - 1) (vecOfHom ...)` (note `Fin L` vs `Fin (L - 1 + 1)`):
    have hsum_eq : ∑ i : Fin 3, homBivarOfVec (L - 1) (vecOfHom (Φ_raw ab i) ∘ Fin.cast hL1) * f i = 0 := by
      simp_rw [hcast, Φ_raw, Fin.sum_univ_three]
      unfold polyDot at hμ₁_syz hμ₂_syz
      linear_combination homBivarOfVec (d₂ - 1) ab.1 * hμ₁_syz + homBivarOfVec (d₁ - 1) ab.2 * hμ₂_syz
    convert hsum_eq using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    dsimp only [homBivarOfVec, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_bij (fun j _ => Fin.cast hL1.symm j) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.cast_injective hL1.symm h)
      (fun j _ => ⟨Fin.cast hL1 j, Finset.mem_univ _, by simp⟩)
      (fun j _ => by simp [Function.comp_apply])
  let Φ : ((Fin (d₂ - 1 + 1) → Fq) × (Fin (d₁ - 1 + 1) → Fq)) →ₗ[Fq] SyzVecSpace f L :=
    { toFun := fun ab => ⟨fun i => vecOfHom (Φ_raw ab i), hΦ_syz ab⟩
      map_add' := fun x y => Subtype.ext (by
        funext i j; dsimp only [vecOfHom, Φ_raw, Prod.fst_add, Prod.snd_add, Pi.add_apply]
        have hpoly : homBivarOfVec (d₂ - 1) (x.1 + y.1) * μ₁ i + homBivarOfVec (d₁ - 1) (x.2 + y.2) * μ₂ i =
            (homBivarOfVec (d₂ - 1) x.1 * μ₁ i + homBivarOfVec (d₁ - 1) x.2 * μ₂ i) +
            (homBivarOfVec (d₂ - 1) y.1 * μ₁ i + homBivarOfVec (d₁ - 1) y.2 * μ₂ i) := by
          rw [LinearMap.map_add, LinearMap.map_add]; ring
        rw [hpoly, MvPolynomial.coeff_add]; rfl)
      map_smul' := fun r x => Subtype.ext (by
        funext i j; dsimp only [vecOfHom, Φ_raw, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          RingHom.id_apply, smul_eq_mul]
        have hpoly : homBivarOfVec (d₂ - 1) (r • x.1) * μ₁ i + homBivarOfVec (d₁ - 1) (r • x.2) * μ₂ i =
            r • (homBivarOfVec (d₂ - 1) x.1 * μ₁ i + homBivarOfVec (d₁ - 1) x.2 * μ₂ i) := by
          rw [LinearMap.map_smul, LinearMap.map_smul, smul_mul_assoc, smul_mul_assoc, ← smul_add]
        rw [hpoly, MvPolynomial.coeff_smul, smul_eq_mul]; rfl) }
  -- `Φ` is injective!
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro ab hab
    have h0 : ∀ i : Fin 3, Φ_raw ab i = 0 := fun i => by
      have hvec0 : vecOfHom (Φ_raw ab i) = 0 := congrFun (congrArg Subtype.val hab) i
      rw [← hvec_hom (Φ_raw ab i) (hΦ_hom ab i)]
      have : vecOfHom (Φ_raw ab i) ∘ Fin.cast hL1 = 0 := by rw [hvec0]; rfl
      rw [this, map_zero]
    obtain ⟨i0, hfi0⟩ := hf_ne
    have hClam : (MvPolynomial.C lam0 : MvPolynomial (Fin 2) Fq) ≠ 0 := by
      intro hc; exact hlam0 (by simpa using congrArg (MvPolynomial.eval 0) hc)
    -- Cross `Φ_raw ab = 0` with `μ₂` to kill `b`, giving `a * lam0 * f i0 = 0`!
    have ha0 : homBivarOfVec (d₂ - 1) ab.1 = 0 := by
      have hprod : homBivarOfVec (d₂ - 1) ab.1 * (MvPolynomial.C lam0 * f i0) = 0 := by
        rw [← hcross i0]
        have h00 := h0 0; have h01 := h0 1; have h02 := h0 2
        dsimp only [Φ_raw] at h00 h01 h02
        match i0 with
        | 0 => change _ * (μ₁ 1 * μ₂ 2 - μ₁ 2 * μ₂ 1) = 0; linear_combination μ₂ 2 * h01 - μ₂ 1 * h02
        | 1 => change _ * (μ₁ 2 * μ₂ 0 - μ₁ 0 * μ₂ 2) = 0; linear_combination μ₂ 0 * h02 - μ₂ 2 * h00
        | 2 => change _ * (μ₁ 0 * μ₂ 1 - μ₁ 1 * μ₂ 0) = 0; linear_combination μ₂ 1 * h00 - μ₂ 0 * h01
      exact (mul_eq_zero.mp hprod).resolve_right (mul_ne_zero hClam hfi0)
    have hb0 : homBivarOfVec (d₁ - 1) ab.2 = 0 := by
      have hprod : homBivarOfVec (d₁ - 1) ab.2 * (MvPolynomial.C lam0 * f i0) = 0 := by
        rw [← hcross i0]
        have h00 := h0 0; have h01 := h0 1; have h02 := h0 2
        dsimp only [Φ_raw] at h00 h01 h02
        match i0 with
        | 0 => change _ * (μ₁ 1 * μ₂ 2 - μ₁ 2 * μ₂ 1) = 0; linear_combination μ₁ 1 * h02 - μ₁ 2 * h01
        | 1 => change _ * (μ₁ 2 * μ₂ 0 - μ₁ 0 * μ₂ 2) = 0; linear_combination μ₁ 2 * h00 - μ₁ 0 * h02
        | 2 => change _ * (μ₁ 0 * μ₂ 1 - μ₁ 1 * μ₂ 0) = 0; linear_combination μ₁ 0 * h01 - μ₁ 1 * h00
      exact (mul_eq_zero.mp hprod).resolve_right (mul_ne_zero hClam hfi0)
    ext j
    · exact congrFun (homBivarOfVec_injective (d₂ - 1) (ha0.trans (map_zero _).symm)) j
    · exact congrFun (homBivarOfVec_injective (d₁ - 1) (hb0.trans (map_zero _).symm)) j
  -- `Φ` is surjective!
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨g, hg⟩
    let gp (i : Fin 3) : MvPolynomial (Fin 2) Fq := homBivarOfVec (L - 1) (g i ∘ Fin.cast hL1)
    have hgp_hom : ∀ i : Fin 3, (gp i).IsHomogeneous (L - 1) := fun i =>
      homBivarOfVec_isHomogeneous (L - 1) _
    have hgp_syz : polyDot gp f = 0 := by
      rw [SyzVecSpace, LinearMap.mem_ker] at hg
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at hg
      unfold polyDot
      have hsum3 : gp 0 * f 0 + gp 1 * f 1 + gp 2 * f 2 = ∑ i : Fin 3, gp i * f i :=
        (Fin.sum_univ_three (fun i => gp i * f i)).symm
      rw [hsum3]
      convert hg using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; dsimp only [gp, homBivarOfVec, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_bij (fun j _ => Fin.cast hL1 j) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.cast_injective hL1 h)
        (fun j _ => ⟨Fin.cast hL1.symm j, Finset.mem_univ _, by simp⟩)
        (fun j _ => by simp [Function.comp_apply])
    -- `gp × μ₂` is proportional to `f` (homogeneous of degree `(L - 1) + d₂`)!
    have hgp_cross2_hom : ∀ i : Fin 3, (polyCross gp μ₂ i).IsHomogeneous (L - 1 + d₂) := fun i => by
      fin_cases i
      · exact ((hgp_hom 1).mul (hμ₂_hom 2)).sub ((hgp_hom 2).mul (hμ₂_hom 1))
      · exact ((hgp_hom 2).mul (hμ₂_hom 0)).sub ((hgp_hom 0).mul (hμ₂_hom 2))
      · exact ((hgp_hom 0).mul (hμ₂_hom 1)).sub ((hgp_hom 1).mul (hμ₂_hom 0))
    have hgp_cross2_prop : ∀ i j : Fin 3, f i * polyCross gp μ₂ j = f j * polyCross gp μ₂ i := fun i j => by
      unfold polyDot at hgp_syz hμ₂_syz
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 => rfl
      | 0, 1 => change f 0 * (gp 2 * μ₂ 0 - gp 0 * μ₂ 2) = f 1 * (gp 1 * μ₂ 2 - gp 2 * μ₂ 1); linear_combination -μ₂ 2 * hgp_syz + gp 2 * hμ₂_syz
      | 0, 2 => change f 0 * (gp 0 * μ₂ 1 - gp 1 * μ₂ 0) = f 2 * (gp 1 * μ₂ 2 - gp 2 * μ₂ 1); linear_combination μ₂ 1 * hgp_syz - gp 1 * hμ₂_syz
      | 1, 0 => change f 1 * (gp 1 * μ₂ 2 - gp 2 * μ₂ 1) = f 0 * (gp 2 * μ₂ 0 - gp 0 * μ₂ 2); linear_combination μ₂ 2 * hgp_syz - gp 2 * hμ₂_syz
      | 1, 2 => change f 1 * (gp 0 * μ₂ 1 - gp 1 * μ₂ 0) = f 2 * (gp 2 * μ₂ 0 - gp 0 * μ₂ 2); linear_combination -μ₂ 0 * hgp_syz + gp 0 * hμ₂_syz
      | 2, 0 => change f 2 * (gp 1 * μ₂ 2 - gp 2 * μ₂ 1) = f 0 * (gp 0 * μ₂ 1 - gp 1 * μ₂ 0); linear_combination -μ₂ 1 * hgp_syz + gp 1 * hμ₂_syz
      | 2, 1 => change f 2 * (gp 2 * μ₂ 0 - gp 0 * μ₂ 2) = f 1 * (gp 0 * μ₂ 1 - gp 1 * μ₂ 0); linear_combination μ₂ 0 * hgp_syz - gp 0 * hμ₂_syz
    obtain ⟨a, ha_hom, ha_eq⟩ := hf_coprime_div (polyCross gp μ₂) (L - 1 + d₂) hgp_cross2_hom hgp_cross2_prop
    -- `μ₁ × gp` is proportional to `f` (homogeneous of degree `d₁ + (L - 1)`)!
    have hgp_cross1_hom : ∀ i : Fin 3, (polyCross μ₁ gp i).IsHomogeneous (d₁ + (L - 1)) := fun i => by
      fin_cases i
      · exact ((hμ₁_hom 1).mul (hgp_hom 2)).sub ((hμ₁_hom 2).mul (hgp_hom 1))
      · exact ((hμ₁_hom 2).mul (hgp_hom 0)).sub ((hμ₁_hom 0).mul (hgp_hom 2))
      · exact ((hμ₁_hom 0).mul (hgp_hom 1)).sub ((hμ₁_hom 1).mul (hgp_hom 0))
    have hgp_cross1_prop : ∀ i j : Fin 3, f i * polyCross μ₁ gp j = f j * polyCross μ₁ gp i := fun i j => by
      unfold polyDot at hgp_syz hμ₁_syz
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 => rfl
      | 0, 1 => change f 0 * (μ₁ 2 * gp 0 - μ₁ 0 * gp 2) = f 1 * (μ₁ 1 * gp 2 - μ₁ 2 * gp 1); linear_combination -gp 2 * hμ₁_syz + μ₁ 2 * hgp_syz
      | 0, 2 => change f 0 * (μ₁ 0 * gp 1 - μ₁ 1 * gp 0) = f 2 * (μ₁ 1 * gp 2 - μ₁ 2 * gp 1); linear_combination gp 1 * hμ₁_syz - μ₁ 1 * hgp_syz
      | 1, 0 => change f 1 * (μ₁ 1 * gp 2 - μ₁ 2 * gp 1) = f 0 * (μ₁ 2 * gp 0 - μ₁ 0 * gp 2); linear_combination gp 2 * hμ₁_syz - μ₁ 2 * hgp_syz
      | 1, 2 => change f 1 * (μ₁ 0 * gp 1 - μ₁ 1 * gp 0) = f 2 * (μ₁ 2 * gp 0 - μ₁ 0 * gp 2); linear_combination -gp 0 * hμ₁_syz + μ₁ 0 * hgp_syz
      | 2, 0 => change f 2 * (μ₁ 1 * gp 2 - μ₁ 2 * gp 1) = f 0 * (μ₁ 0 * gp 1 - μ₁ 1 * gp 0); linear_combination -gp 1 * hμ₁_syz + μ₁ 1 * hgp_syz
      | 2, 1 => change f 2 * (μ₁ 2 * gp 0 - μ₁ 0 * gp 2) = f 1 * (μ₁ 0 * gp 1 - μ₁ 1 * gp 0); linear_combination gp 0 * hμ₁_syz - μ₁ 0 * hgp_syz
    obtain ⟨b, hb_hom, hb_eq⟩ := hf_coprime_div (polyCross μ₁ gp) (d₁ + (L - 1)) hgp_cross1_hom hgp_cross1_prop
    -- Key identity: `C lam0 * gp k = a * μ₁ k + b * μ₂ k` for all `k : Fin 3`!
    obtain ⟨i0, hfi0⟩ := hf_ne
    have hgp_decomp : ∀ k : Fin 3, MvPolynomial.C lam0 * gp k = a * μ₁ k + b * μ₂ k := fun k => by
      have hmul : f i0 * (MvPolynomial.C lam0 * gp k - (a * μ₁ k + b * μ₂ k)) = 0 := by
        have h1 : f i0 * (MvPolynomial.C lam0 * gp k - (a * μ₁ k + b * μ₂ k)) =
            (MvPolynomial.C lam0 * f i0) * gp k - (a * f i0) * μ₁ k - (b * f i0) * μ₂ k := by ring
        rw [h1, ← hcross i0, ← ha_eq i0, ← hb_eq i0]
        unfold polyDot at hgp_syz hμ₁_syz hμ₂_syz
        match i0, k with
        | 0, 1 => change (μ₁ 1 * μ₂ 2 - μ₁ 2 * μ₂ 1) * gp 1 - (gp 1 * μ₂ 2 - gp 2 * μ₂ 1) * μ₁ 1 - (μ₁ 1 * gp 2 - μ₁ 2 * gp 1) * μ₂ 1 = 0; ring
        | 0, 2 => change (μ₁ 1 * μ₂ 2 - μ₁ 2 * μ₂ 1) * gp 2 - (gp 1 * μ₂ 2 - gp 2 * μ₂ 1) * μ₁ 2 - (μ₁ 1 * gp 2 - μ₁ 2 * gp 1) * μ₂ 2 = 0; ring
        | 1, 0 => change (μ₁ 2 * μ₂ 0 - μ₁ 0 * μ₂ 2) * gp 0 - (gp 2 * μ₂ 0 - gp 0 * μ₂ 2) * μ₁ 0 - (μ₁ 2 * gp 0 - μ₁ 0 * gp 2) * μ₂ 0 = 0; ring
        | 1, 2 => change (μ₁ 2 * μ₂ 0 - μ₁ 0 * μ₂ 2) * gp 2 - (gp 2 * μ₂ 0 - gp 0 * μ₂ 2) * μ₁ 2 - (μ₁ 2 * gp 0 - μ₁ 0 * gp 2) * μ₂ 2 = 0; ring
        | 2, 0 => change (μ₁ 0 * μ₂ 1 - μ₁ 1 * μ₂ 0) * gp 0 - (gp 0 * μ₂ 1 - gp 1 * μ₂ 0) * μ₁ 0 - (μ₁ 0 * gp 1 - μ₁ 1 * gp 0) * μ₂ 0 = 0; ring
        | 2, 1 => change (μ₁ 0 * μ₂ 1 - μ₁ 1 * μ₂ 0) * gp 1 - (gp 0 * μ₂ 1 - gp 1 * μ₂ 0) * μ₁ 1 - (μ₁ 0 * gp 1 - μ₁ 1 * gp 0) * μ₂ 1 = 0; ring
        | 0, 0 =>
          change (μ₁ 1 * μ₂ 2 - μ₁ 2 * μ₂ 1) * gp 0 - (gp 1 * μ₂ 2 - gp 2 * μ₂ 1) * μ₁ 0 - (μ₁ 1 * gp 2 - μ₁ 2 * gp 1) * μ₂ 0 = 0
          have hdet0 : f 0 * ((μ₁ 1 * μ₂ 2 - μ₁ 2 * μ₂ 1) * gp 0 - (gp 1 * μ₂ 2 - gp 2 * μ₂ 1) * μ₁ 0 -
              (μ₁ 1 * gp 2 - μ₁ 2 * gp 1) * μ₂ 0) = 0 := by
            linear_combination (μ₁ 1 * μ₂ 2 - μ₁ 2 * μ₂ 1) * hgp_syz -
              (gp 1 * μ₂ 2 - gp 2 * μ₂ 1) * hμ₁_syz - (μ₁ 1 * gp 2 - μ₁ 2 * gp 1) * hμ₂_syz
          exact (mul_eq_zero.mp hdet0).resolve_left hfi0
        | 1, 1 =>
          change (μ₁ 2 * μ₂ 0 - μ₁ 0 * μ₂ 2) * gp 1 - (gp 2 * μ₂ 0 - gp 0 * μ₂ 2) * μ₁ 1 - (μ₁ 2 * gp 0 - μ₁ 0 * gp 2) * μ₂ 1 = 0
          have hdet1 : f 1 * ((μ₁ 2 * μ₂ 0 - μ₁ 0 * μ₂ 2) * gp 1 - (gp 2 * μ₂ 0 - gp 0 * μ₂ 2) * μ₁ 1 -
              (μ₁ 2 * gp 0 - μ₁ 0 * gp 2) * μ₂ 1) = 0 := by
            linear_combination (μ₁ 2 * μ₂ 0 - μ₁ 0 * μ₂ 2) * hgp_syz -
              (gp 2 * μ₂ 0 - gp 0 * μ₂ 2) * hμ₁_syz - (μ₁ 2 * gp 0 - μ₁ 0 * gp 2) * hμ₂_syz
          exact (mul_eq_zero.mp hdet1).resolve_left hfi0
        | 2, 2 =>
          change (μ₁ 0 * μ₂ 1 - μ₁ 1 * μ₂ 0) * gp 2 - (gp 0 * μ₂ 1 - gp 1 * μ₂ 0) * μ₁ 2 - (μ₁ 0 * gp 1 - μ₁ 1 * gp 0) * μ₂ 2 = 0
          have hdet2 : f 2 * ((μ₁ 0 * μ₂ 1 - μ₁ 1 * μ₂ 0) * gp 2 - (gp 0 * μ₂ 1 - gp 1 * μ₂ 0) * μ₁ 2 -
              (μ₁ 0 * gp 1 - μ₁ 1 * gp 0) * μ₂ 2) = 0 := by
            linear_combination (μ₁ 0 * μ₂ 1 - μ₁ 1 * μ₂ 0) * hgp_syz -
              (gp 0 * μ₂ 1 - gp 1 * μ₂ 0) * hμ₁_syz - (μ₁ 0 * gp 1 - μ₁ 1 * gp 0) * hμ₂_syz
          exact (mul_eq_zero.mp hdet2).resolve_left hfi0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hfi0)
    -- Scale by `lam0⁻¹` and express as `homBivarOfVec`!
    have ha'_hom : (MvPolynomial.C lam0⁻¹ * a).IsHomogeneous (d₂ - 1) := by
      have hC0 : (MvPolynomial.C lam0⁻¹ : MvPolynomial (Fin 2) Fq).IsHomogeneous 0 :=
        MvPolynomial.isHomogeneous_C (Fin 2) lam0⁻¹
      have hdeg : L - 1 + d₂ - L = d₂ - 1 := by omega
      rw [hdeg] at ha_hom
      simpa only [zero_add] using hC0.mul ha_hom
    have hb'_hom : (MvPolynomial.C lam0⁻¹ * b).IsHomogeneous (d₁ - 1) := by
      have hC0 : (MvPolynomial.C lam0⁻¹ : MvPolynomial (Fin 2) Fq).IsHomogeneous 0 :=
        MvPolynomial.isHomogeneous_C (Fin 2) lam0⁻¹
      have hdeg : d₁ + (L - 1) - L = d₁ - 1 := by omega
      rw [hdeg] at hb_hom
      simpa only [zero_add] using hC0.mul hb_hom
    obtain ⟨va, hva⟩ := exists_homBivarOfVec ha'_hom
    obtain ⟨vb, hvb⟩ := exists_homBivarOfVec hb'_hom
    refine ⟨(va, vb), Subtype.ext ?_⟩
    funext i
    have hΦ_eq : Φ_raw (va, vb) i = gp i := by
      dsimp only [Φ_raw]; rw [hva, hvb]
      have h1 := congrArg (MvPolynomial.C lam0⁻¹ * ·) (hgp_decomp i)
      rw [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hlam0, map_one, one_mul] at h1
      rw [h1]; ring
    have hvec_gp : vecOfHom (gp i) = g i := by
      funext j
      have h1 := congrArg (fun p : MvPolynomial (Fin 2) Fq =>
        p.coeff (Finsupp.single 0 (L - 1 - j.val) + Finsupp.single 1 j.val))
        (hvec_hom (gp i) (hgp_hom i))
      have h2 : vecOfHom (gp i) (Fin.cast hL1 (Fin.cast hL1.symm j)) = g i j := by
        dsimp only [vecOfHom, gp, homBivarOfVec, LinearMap.coe_mk, AddHom.coe_mk, Fin.cast]
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single (Fin.cast hL1.symm j)]
        · have hmon : (MvPolynomial.C ((g i ∘ Fin.cast hL1) (Fin.cast hL1.symm j)) : MvPolynomial (Fin 2) Fq) *
              MvPolynomial.X 0 ^ (L - 1 - j.val) * MvPolynomial.X 1 ^ j.val =
              MvPolynomial.monomial (Finsupp.single 0 (L - 1 - j.val) + Finsupp.single 1 j.val) (g i j) := by
            rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul, mul_one]; simp [Function.comp_apply]
          simp only [Fin.val_cast]
          rw [congrArg (fun q : MvPolynomial (Fin 2) Fq => q.coeff (Finsupp.single 0 (L - 1 - j.val) + Finsupp.single 1 j.val)) hmon,
            MvPolynomial.coeff_monomial, if_pos rfl]
        · intro k _ hkj
          have hmon : (MvPolynomial.C ((g i ∘ Fin.cast hL1) k) : MvPolynomial (Fin 2) Fq) *
              MvPolynomial.X 0 ^ (L - 1 - k.val) * MvPolynomial.X 1 ^ k.val =
              MvPolynomial.monomial (Finsupp.single 0 (L - 1 - k.val) + Finsupp.single 1 k.val) ((g i ∘ Fin.cast hL1) k) := by
            rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul, mul_one]
          rw [congrArg (fun q : MvPolynomial (Fin 2) Fq => q.coeff (Finsupp.single 0 (L - 1 - j.val) + Finsupp.single 1 j.val)) hmon,
            MvPolynomial.coeff_monomial, if_neg]
          intro h; apply hkj; apply Fin.ext
          have := congrArg (fun u : Fin 2 →₀ ℕ => u 1) h
          simpa using this
        · intro h; exact absurd (Finset.mem_univ _) h
      simpa using h2
    dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hΦ_eq, hvec_gp]
  -- `Φ` is a linear isomorphism, so `finrank (SyzVecSpace f L) = (d₂ - 1 + 1) + (d₁ - 1 + 1) = L`!
  let e := LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  omega

/-- **Theorem 4(d) (Normalized Syzygy Pencil & Exact Nullity = Multiplicity):**
Let `b` be any `Fq`-basis of `SyzVecSpace f L`, forming the pencil matrices
`A_m r c = (b r).1 m c` (`m ∈ Fin 3`) and `M(x, y, z) = x A_0 + y A_1 + z A_2`.
If `det M = C λ * C_poly` for a nonzero scalar `λ ∈ Fq`, then:
1. `A_0.det ≠ 0 ↔ MvPolynomial.eval (basePoint 2) C_poly ≠ 0`;
2. Whenever `A_0.det ≠ 0`, setting `B_1 = A_0⁻¹ * A_1` and `B_2 = A_0⁻¹ * A_2` gives a valid
   normalized pencil `M_norm = linearPencil ![B_1, B_2]` with
   `det M_norm = C (A_0.det⁻¹ * λ) * C_poly`, and at every point `p ∈ Fq^3` where there exists
   a `GL_3(Fq)` change of coordinates sending `(0, 0, 1) ↦ p` and a nonzero homogeneous
   `h ∈ Fq[s, t]` of degree `m ≥ mvPolyMult C_poly p` (`m ≤ L - 1`) dividing every `g̃_2` in the
   transformed syzygy space, we have the **exact identity**
   `L - rank(M_norm(p)) = mvPolyMult C_poly p`. -/
theorem thm_syzygy_d_pencil {L : ℕ} (hL : 2 ≤ L)
    (f : Fin 3 → MvPolynomial (Fin 2) Fq)
    (b : Module.Basis (Fin L) Fq (SyzVecSpace f L))
    (C_poly : MvPolynomial (Fin 3) Fq) (lam_sc : Fq) (hlam : lam_sc ≠ 0)
    (hdet :
      let A : Fin 3 → Matrix (Fin L) (Fin L) Fq := fun m => Matrix.of fun r c => (b r).1 m c
      let M : Matrix (Fin L) (Fin L) (MvPolynomial (Fin 3) Fq) :=
        (MvPolynomial.X 0 : MvPolynomial (Fin 3) Fq) • (A 0).map MvPolynomial.C +
        (MvPolynomial.X 1 : MvPolynomial (Fin 3) Fq) • (A 1).map MvPolynomial.C +
        (MvPolynomial.X 2 : MvPolynomial (Fin 3) Fq) • (A 2).map MvPolynomial.C
      M.det = MvPolynomial.C lam_sc * C_poly) :
    let A : Fin 3 → Matrix (Fin L) (Fin L) Fq := fun m => Matrix.of fun r c => (b r).1 m c
    ((A 0).det ≠ 0 ↔ MvPolynomial.eval (basePoint 2) C_poly ≠ 0) ∧
    ((A 0).det ≠ 0 →
      let B : Fin 2 → Matrix (Fin L) (Fin L) Fq := ![(A 0)⁻¹ * A 1, (A 0)⁻¹ * A 2]
      (linearPencil B).det = MvPolynomial.C ((A 0).det⁻¹ * lam_sc) * C_poly ∧
      ∀ p : Fin 3 → Fq,
        (∃ (h : MvPolynomial (Fin 2) Fq) (deg_h : ℕ),
          h ≠ 0 ∧ h.IsHomogeneous deg_h ∧ mvPolyMult C_poly p ≤ deg_h ∧ deg_h ≤ L - 1 ∧
          ∀ r : Fin L, h ∣ (p 0 • homBivarOfVec (L - 1) ((b r).1 0 ∘ Fin.cast (by omega)) +
            p 1 • homBivarOfVec (L - 1) ((b r).1 1 ∘ Fin.cast (by omega)) +
            p 2 • homBivarOfVec (L - 1) ((b r).1 2 ∘ Fin.cast (by omega)))) →
        L - ((linearPencil B).map (MvPolynomial.eval p)).rank = mvPolyMult C_poly p) := by
  classical
  intro A
  let M : Matrix (Fin L) (Fin L) (MvPolynomial (Fin 3) Fq) :=
    (MvPolynomial.X 0 : MvPolynomial (Fin 3) Fq) • (A 0).map MvPolynomial.C +
    (MvPolynomial.X 1 : MvPolynomial (Fin 3) Fq) • (A 1).map MvPolynomial.C +
    (MvPolynomial.X 2 : MvPolynomial (Fin 3) Fq) • (A 2).map MvPolynomial.C
  have hM_eval : ∀ p : Fin 3 → Fq,
      M.map (MvPolynomial.eval p) = p 0 • A 0 + p 1 • A 1 + p 2 • A 2 := fun p => by
    apply Matrix.ext; intro r c
    simp [M, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hdet_A0 : (A 0).det = lam_sc * MvPolynomial.eval (basePoint 2) C_poly := by
    have h1 : MvPolynomial.eval (basePoint 2) M.det = (M.map (MvPolynomial.eval (basePoint 2))).det := by
      simpa using RingHom.map_det (MvPolynomial.eval (basePoint 2)) M
    rw [hdet, map_mul, MvPolynomial.eval_C] at h1
    rw [hM_eval] at h1
    have hbp : basePoint (Fq := Fq) 2 0 • A 0 + basePoint (Fq := Fq) 2 1 • A 1 +
        basePoint (Fq := Fq) 2 2 • A 2 = A 0 := by
      simp [basePoint]
    rw [hbp] at h1; exact h1.symm
  refine ⟨?_, ?_⟩
  · rw [hdet_A0, mul_ne_zero_iff]; exact ⟨fun h => h.2, fun h => ⟨hlam, h⟩⟩
  · intro hA0_det
    have hA0_unit : IsUnit (A 0).det := isUnit_iff_ne_zero.mpr hA0_det
    have hA0_inv : (A 0)⁻¹ * A 0 = 1 := Matrix.nonsing_inv_mul (A 0) hA0_unit
    have hA0_mul_inv : A 0 * (A 0)⁻¹ = 1 := Matrix.mul_nonsing_inv (A 0) hA0_unit
    let B : Fin 2 → Matrix (Fin L) (Fin L) Fq := ![(A 0)⁻¹ * A 1, (A 0)⁻¹ * A 2]
    have hnorm : linearPencil B = (A 0)⁻¹.map MvPolynomial.C * M := by
      have hmap_mul : ∀ X Y : Matrix (Fin L) (Fin L) Fq,
          X.map (MvPolynomial.C (σ := Fin 3)) * Y.map MvPolynomial.C = (X * Y).map MvPolynomial.C := fun X Y => by
        apply Matrix.ext; intro r c
        simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
      have h1 : (A 0)⁻¹.map MvPolynomial.C * M =
          (MvPolynomial.X 0 : MvPolynomial (Fin 3) Fq) • ((A 0)⁻¹ * A 0).map MvPolynomial.C +
          (MvPolynomial.X 1 : MvPolynomial (Fin 3) Fq) • ((A 0)⁻¹ * A 1).map MvPolynomial.C +
          (MvPolynomial.X 2 : MvPolynomial (Fin 3) Fq) • ((A 0)⁻¹ * A 2).map MvPolynomial.C := by
        dsimp only [M]
        rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
          hmap_mul, hmap_mul, hmap_mul]
      rw [h1, hA0_inv]
      apply Matrix.ext; intro r c
      rw [linearPencil_entry, Fin.sum_univ_two, Fin.succ_zero_eq_one,
        show (1 : Fin 2).succ = (2 : Fin 3) from rfl]
      simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.one_apply]
      split_ifs <;> simp <;> ring
    have hdet_B : (linearPencil B).det = MvPolynomial.C ((A 0).det⁻¹ * lam_sc) * C_poly := by
      rw [hnorm, Matrix.det_mul]
      have hmap : ((A 0)⁻¹.map (MvPolynomial.C (σ := Fin 3))).det = MvPolynomial.C (A 0)⁻¹.det := by
        simpa using (RingHom.map_det (MvPolynomial.C (σ := Fin 3)) (A 0)⁻¹).symm
      rw [hmap, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hdet, ← mul_assoc, ← map_mul]
    refine ⟨hdet_B, fun p ⟨h, deg_h, hh_ne, hh_hom, hdeg_ge, hdeg_le, hdvd⟩ => ?_⟩
    -- Upper bound `L - rank(M_norm(p)) ≤ mvPolyMult C_poly p` from Theorem 4(a)!
    have hle : L - ((linearPencil B).map (MvPolynomial.eval p)).rank ≤ mvPolyMult C_poly p := by
      have h1 := (thm_syzygy_a B).2.2 p
      rw [hdet_B] at h1
      have hC_ne : (MvPolynomial.C ((A 0).det⁻¹ * lam_sc) : MvPolynomial (Fin 3) Fq) ≠ 0 := by
        intro hc
        have := congrArg (MvPolynomial.eval 0) hc
        simp only [MvPolynomial.eval_C, map_zero] at this
        exact mul_ne_zero (inv_ne_zero hA0_det) hlam this
      have hCp_ne : C_poly ≠ 0 := by
        intro hc; rw [hc, map_zero, mul_zero] at hdet_A0; exact hA0_det hdet_A0
      rw [mvPolyMult_mul hC_ne hCp_ne] at h1
      have hC_mult0 : mvPolyMult (MvPolynomial.C ((A 0).det⁻¹ * lam_sc) : MvPolynomial (Fin 3) Fq) p = 0 := by
        by_contra hpos
        have h2 : 1 ≤ mvPolyMult (MvPolynomial.C ((A 0).det⁻¹ * lam_sc) : MvPolynomial (Fin 3) Fq) p := by omega
        have := (mvPolyMult_pos_iff hC_ne).mp h2
        simp only [MvPolynomial.eval_C] at this
        exact mul_ne_zero (inv_ne_zero hA0_det) hlam this
      rw [hC_mult0, zero_add] at h1; exact h1
    -- Lower bound `L - rank(M_norm(p)) ≥ deg_h ≥ mvPolyMult C_poly p`!
    -- First, `rank(M_norm(p)) = rank(M(p))` since `M_norm(p) = (A 0)⁻¹ * M(p)` and `A 0` is invertible!
    have hrk_eq : ((linearPencil B).map (MvPolynomial.eval p)).rank = (M.map (MvPolynomial.eval p)).rank := by
      have hMp : (linearPencil B).map (MvPolynomial.eval p) = (A 0)⁻¹ * (M.map (MvPolynomial.eval p)) := by
        rw [hnorm]; apply Matrix.ext; intro r c
        simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, MvPolynomial.eval_C]
      rw [hMp]
      have hle_mul : ∀ X Y : Matrix (Fin L) (Fin L) Fq, (X * Y).rank ≤ Y.rank := fun X Y => by
        unfold Matrix.rank
        have hcomp : (X * Y).mulVecLin = X.mulVecLin.comp Y.mulVecLin := by
          ext v i; simp [Matrix.mulVec_mulVec]
        rw [hcomp, LinearMap.range_comp]
        exact Submodule.finrank_map_le _ _
      have h1 := hle_mul (A 0)⁻¹ (M.map (MvPolynomial.eval p))
      have h2 : (M.map (MvPolynomial.eval p)).rank ≤ ((A 0)⁻¹ * M.map (MvPolynomial.eval p)).rank := by
        calc (M.map (MvPolynomial.eval p)).rank
            = (A 0 * ((A 0)⁻¹ * M.map (MvPolynomial.eval p))).rank := by
                rw [← Matrix.mul_assoc, hA0_mul_inv, Matrix.one_mul]
          _ ≤ ((A 0)⁻¹ * M.map (MvPolynomial.eval p)).rank := hle_mul (A 0) _
      omega
    -- Second, `rank(M(p)) = rank(M(p)ᵀ) ≤ L - deg_h` because the row space of `M(p)` maps
    -- injectively via `homBivarOfVec (L - 1)` into `h * homBivar (L - 1 - deg_h)` (dim `L - deg_h`)!
    have hrk_le : (M.map (MvPolynomial.eval p)).rank ≤ L - deg_h := by
      rw [← Matrix.rank_transpose]
      -- Map `v ∈ Fin L → Fq` to `homBivarOfVec (L - 1) (v ∘ Fin.cast hL1)`!
      have hL1 : L - 1 + 1 = L := by omega
      let castLin : (Fin L → Fq) →ₗ[Fq] (Fin (L - 1 + 1) → Fq) :=
        { toFun := fun v => v ∘ Fin.cast hL1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let ψ : (Fin L → Fq) →ₗ[Fq] MvPolynomial (Fin 2) Fq :=
        (homBivarOfVec (L - 1)).comp castLin
      have hψ_inj : Function.Injective ψ := by
        intro v₁ v₂ h12
        have h2 := homBivarOfVec_injective (L - 1) h12
        funext j
        have := congrFun h2 (Fin.cast hL1.symm j)
        dsimp only [castLin, LinearMap.coe_mk, AddHom.coe_mk] at this
        simpa using this
      -- Map `q ∈ Fin (L - 1 - deg_h + 1) → Fq` to `h * homBivarOfVec (L - 1 - deg_h) q`!
      let θ : (Fin (L - 1 - deg_h + 1) → Fq) →ₗ[Fq] MvPolynomial (Fin 2) Fq :=
        (LinearMap.mulLeft Fq h).comp (homBivarOfVec (L - 1 - deg_h))
      -- Every row `r` of `M(p)` maps under `ψ` into `LinearMap.range θ`!
      have hrow_mem : ∀ r : Fin L, ψ ((M.map (MvPolynomial.eval p)) r) ∈ LinearMap.range θ := fun r => by
        obtain ⟨q, hq⟩ := hdvd r
        have hψ_row : ψ ((M.map (MvPolynomial.eval p)) r) =
            p 0 • homBivarOfVec (L - 1) ((b r).1 0 ∘ Fin.cast hL1) +
            p 1 • homBivarOfVec (L - 1) ((b r).1 1 ∘ Fin.cast hL1) +
            p 2 • homBivarOfVec (L - 1) ((b r).1 2 ∘ Fin.cast hL1) := by
          rw [hM_eval]
          have hrow : (p 0 • A 0 + p 1 • A 1 + p 2 • A 2) r =
              p 0 • (b r).1 0 + p 1 • (b r).1 1 + p 2 • (b r).1 2 := by
            funext c; simp [A, Matrix.add_apply, Matrix.smul_apply]
          rw [hrow, map_add, map_add, map_smul, map_smul, map_smul]; rfl
        rw [hψ_row, hq]
        -- `q` is homogeneous of degree `L - 1 - deg_h` because `h * q` is homogeneous of degree `L - 1` and `h` is homogeneous of degree `deg_h`!
        have hq_hom : q.IsHomogeneous (L - 1 - deg_h) := by
          have hhq_hom : (h * q).IsHomogeneous (L - 1) := by
            rw [← hq]
            have hsmul_hom : ∀ (c : Fq) (g : MvPolynomial (Fin 2) Fq), g.IsHomogeneous (L - 1) → (c • g).IsHomogeneous (L - 1) :=
              fun c g hg => by rw [MvPolynomial.smul_eq_C_mul]; simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 2) c).mul hg
            exact ((hsmul_hom _ _ (homBivarOfVec_isHomogeneous (L - 1) _)).add
              (hsmul_hom _ _ (homBivarOfVec_isHomogeneous (L - 1) _))).add
              (hsmul_hom _ _ (homBivarOfVec_isHomogeneous (L - 1) _))
          intro m hm
          -- If `q` had a monomial of degree `d ≠ L - 1 - deg_h`, take the max/min degree term of `q`;
          -- multiplying by nonzero homogeneous `h` gives a nonzero term of degree `deg_h + d ≠ L - 1`!
          have hq_ne : q ≠ 0 := fun h0 => hm (by simp [h0])
          by_contra hne_deg
          let d := Finsupp.weight (1 : Fin 2 → ℕ) m
          have hqd_ne : MvPolynomial.homogeneousComponent d q ≠ 0 := by
            intro h0
            have := congrArg (fun p : MvPolynomial (Fin 2) Fq => p.coeff m) h0
            rw [MvPolynomial.coeff_homogeneousComponent, if_pos (by
              rw [Finsupp.degree_eq_weight_one]; rfl), MvPolynomial.coeff_zero] at this
            exact hm this
          have hmul_ne : h * MvPolynomial.homogeneousComponent d q ≠ 0 := mul_ne_zero hh_ne hqd_ne
          have hmul_hom : (h * MvPolynomial.homogeneousComponent d q).IsHomogeneous (deg_h + d) :=
            hh_hom.mul (MvPolynomial.homogeneousComponent_isHomogeneous d q)
          -- Show `homogeneousComponent (deg_h + d) (h * q) = h * homogeneousComponent d q`!
          have hhc_eq : MvPolynomial.homogeneousComponent (deg_h + d) (h * q) =
              h * MvPolynomial.homogeneousComponent d q := by
            ext u
            rw [MvPolynomial.coeff_homogeneousComponent]
            by_cases hu : u.degree = deg_h + d
            · rw [if_pos hu, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
              refine Finset.sum_congr rfl fun x hx => ?_
              have hx_add := Finset.mem_antidiagonal.mp hx
              by_cases hx1 : x.1 ∈ h.support
              · have hw1 : x.1.degree = deg_h := by
                  rw [Finsupp.degree_eq_weight_one]; exact hh_hom (MvPolynomial.mem_support_iff.mp hx1)
                have hw2 : x.2.degree = d := by
                  have hadd : (x.1 + x.2).degree = x.1.degree + x.2.degree := by
                    simp only [Finsupp.degree_eq_weight_one, map_add]
                  rw [hx_add, hu, hw1] at hadd; omega
                rw [MvPolynomial.coeff_homogeneousComponent, if_pos hw2]
              · rw [MvPolynomial.mem_support_iff, not_not] at hx1; simp [hx1]
            · rw [if_neg hu]
              symm; by_contra hnz
              have := hmul_hom hnz
              rw [show (1 : Fin 2 → ℕ) = fun _ => 1 from rfl, ← Finsupp.degree_eq_weight_one] at this
              exact hu this
          -- But `h * q` is homogeneous of degree `L - 1`, and `deg_h + d ≠ L - 1`!
          have hhc0 : MvPolynomial.homogeneousComponent (deg_h + d) (h * q) = 0 := by
            ext u; rw [MvPolynomial.coeff_homogeneousComponent]
            split_ifs with hu
            · by_contra hnz
              have hL1' := hhq_hom hnz
              rw [show (1 : Fin 2 → ℕ) = fun _ => 1 from rfl, ← Finsupp.degree_eq_weight_one] at hL1'
              have : d = L - 1 - deg_h := by omega
              exact hne_deg this
            · rfl
          rw [hhc0] at hhc_eq
          exact hmul_ne hhc_eq.symm
        obtain ⟨vq, hvq⟩ := exists_homBivarOfVec hq_hom
        exact ⟨vq, by simp [θ, hvq]⟩
      have hmap_le : (LinearMap.range (M.map (MvPolynomial.eval p))ᵀ.mulVecLin).map ψ ≤ LinearMap.range θ := by
        rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
        have hmv : (M.map (MvPolynomial.eval p))ᵀ.mulVec v =
            ∑ r : Fin L, v r • (M.map (MvPolynomial.eval p)) r := by
          funext c; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, mul_comm]
        change ψ ((M.map (MvPolynomial.eval p))ᵀ.mulVec v) ∈ LinearMap.range θ
        rw [hmv, map_sum]
        exact Submodule.sum_mem _ fun r _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (hrow_mem r)
      have hdim_eq : Module.finrank Fq ((LinearMap.range (M.map (MvPolynomial.eval p))ᵀ.mulVecLin).map ψ) =
          (M.map (MvPolynomial.eval p))ᵀ.rank := by
        let S := LinearMap.range (M.map (MvPolynomial.eval p))ᵀ.mulVecLin
        have hrange : LinearMap.range (ψ.domRestrict S) = S.map ψ := by
          ext y; simp [Submodule.mem_map]
        rw [show S.map ψ = LinearMap.range (ψ.domRestrict S) from hrange.symm]
        exact (LinearEquiv.ofInjective (ψ.domRestrict S) (fun x y h => Subtype.ext (hψ_inj h))).finrank_eq.symm
      have hdim_θ : Module.finrank Fq (LinearMap.range θ) ≤ L - deg_h := by
        have h1 := LinearMap.finrank_range_le θ
        rw [Module.finrank_fin_fun] at h1; omega
      rw [← hdim_eq]
      exact (Submodule.finrank_mono hmap_le).trans hdim_θ
    change L - ((linearPencil B).map (MvPolynomial.eval p)).rank = mvPolyMult C_poly p
    rw [hrk_eq] at hle ⊢
    omega

end SyzygyTheorem

end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
