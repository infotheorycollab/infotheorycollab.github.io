import InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngletonSupport.Defs
import InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngletonSupport.SliceGeometry
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Theorem 3: Sharp Degree-`D` Semialgebraic Outer Approximation Order

Formalizes Theorem 3 (parts (a) and (b)) of `main.tex`:
- **(a) Lower bound (`thm_degree_lower`):**
  For any integer `D ≥ 1` and any set `S ⊆ ℝ^{2^4}` definable by a finite Boolean combination
  of polynomial sign conditions `p_m(h) > 0` and `p_m(h) = 0` of total degree at most `D`,
  if `cl(Γ*_4) ⊆ S`, then there exist `c > 0` and `x_* > 0` such that
  `h_x(c * x^(D-1)) ∈ S` for all `x ∈ (0, x_*]`. Moreover, `cl(Γ*_4) ⊂neq S`.
- **(b) Matching global degree-`D` outer approximation (`thm_degree_upper`):**
  With `K_1 = 1` and `K_D = max(1, (16/3) * (D / (2 e ln 2))^D)` for `D ≥ 2`,
  the homogeneous degree-`D` two-piece semialgebraic set
  `S_D = { h ∈ Γ_4 : V(h) ≤ 0 } ∪ { h ∈ Γ_4 : V(h) ≥ 0 ∧ V(h)^D ≤ K_D * J(h) * P(h)^(D-1) }`
  satisfies `cl(Γ*_4) ⊆ S_D` and every slice point `h_x(y) ∈ S_D` (`x, y ≥ 0`) obeys
  `y ≤ K_D * x^(D-1)`.
-/

open scoped BigOperators Topology
open Finset Polynomial Filter

namespace InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton

open InfoTheory
open InfoTheory.Solutions.EntropyRegionSupport

/-! ### Part (a): Degree-`D` semialgebraic lower bound -/

/-- Three-valued sign function `sgn : ℝ → ℤ`. -/
noncomputable def signOf (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- A set `S ⊆ (Finset (Fin 4) → ℝ)` is definable by a finite Boolean combination of
polynomial sign conditions of total degree at most `D` (in the 15 nonempty-subset coordinates). -/
def IsDegreeDSemialgebraic (D : ℕ) (S : Set (Finset (Fin 4) → ℝ)) : Prop :=
  ∃ (M : ℕ) (p : Fin M → MvPolynomial NE4 ℝ) (ψ : (Fin M → ℤ) → Prop),
    (∀ m, (p m).totalDegree ≤ D) ∧
    ∀ h, h ∈ S ↔ ψ (fun m => signOf (MvPolynomial.eval (restrictNE h) (p m)))

/-- Degree bound for substituting `h_x(y)` into a multivariate polynomial of total degree `≤ D`:
`q(x, y) = p(h_x(y)) = ∑_{j=0}^D a_j(x) y^j` with `deg(a_j) ≤ j`. -/
lemma slice_poly_deg_bound (D : ℕ) (p : MvPolynomial NE4 ℝ) (hp : p.totalDegree ≤ D) :
    let q : (ℝ[X])[X] := MvPolynomial.eval₂Hom EntropyPullback.constants
      (fun S : NE4 => EntropySlice.profile EntropyPullback.polyWeights (EntropyStability.maskOf S)) p
    (∀ x y : ℝ, EntropyPolynomialGraph.value q x y = MvPolynomial.eval (restrictNE (hSlice x y)) p) ∧
    (∀ j : ℕ, D < j → q.coeff j = 0) ∧
    (∀ j : ℕ, (q.coeff j).natDegree ≤ j) := by
  let φ : NE4 → (ℝ[X])[X] := fun S =>
    EntropySlice.profile EntropyPullback.polyWeights (EntropyStability.maskOf S)
  let lift : MvPolynomial NE4 ℝ →+* (ℝ[X])[X] := MvPolynomial.eval₂Hom EntropyPullback.constants φ
  -- Each coordinate φ S has coeff j = 0 for j > 1 and natDegree (coeff j) ≤ j!
  have hφ_prop : ∀ S : NE4, (∀ j : ℕ, 1 < j → (φ S).coeff j = 0) ∧
      (∀ j : ℕ, ((φ S).coeff j).natDegree ≤ j) := by
    intro S
    dsimp only [φ]
    generalize EntropyStability.maskOf S = i
    let P (f : (ℝ[X])[X]) : Prop := (∀ j, 1 < j → f.coeff j = 0) ∧ (∀ j, (f.coeff j).natDegree ≤ j)
    have hP_zero : P 0 := ⟨fun _ _ => by simp, fun _ => by simp⟩
    have hP_C : ∀ r : ℝ, P (Polynomial.C (Polynomial.C r)) := fun r =>
      ⟨fun j hj => by rw [Polynomial.coeff_C, if_neg (by omega)],
       fun j => by rw [Polynomial.coeff_C]; split_ifs <;> simp⟩
    have hP_one : P 1 := by simpa using hP_C 1
    have hP_X : P Polynomial.X :=
      ⟨fun j hj => by rw [Polynomial.coeff_X, if_neg (by omega)],
       fun j => by rw [Polynomial.coeff_X]; split_ifs with h <;> simp [h]⟩
    have hP_XY : ∀ r : ℝ, P (Polynomial.C (Polynomial.C r) * Polynomial.C Polynomial.X * Polynomial.X) := fun r =>
      ⟨fun j hj => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
        rw [show 2 + k = (k + 1) + 1 by omega, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
          Polynomial.coeff_C, if_neg (by omega), zero_mul],
       fun j => by
        match j with
        | 0 => simp [Polynomial.coeff_mul_X]
        | 1 =>
          rw [Polynomial.coeff_mul_X, ← Polynomial.C_mul, Polynomial.coeff_C_zero]
          exact (Polynomial.natDegree_mul_le).trans (by simp)
        | k + 2 =>
          rw [Polynomial.coeff_mul_X, ← Polynomial.C_mul, Polynomial.coeff_C, if_neg (by omega)]; simp⟩
    have hP_add : ∀ {f g}, P f → P g → P (f + g) := fun hf hg =>
      ⟨fun j hj => by rw [Polynomial.coeff_add, hf.1 j hj, hg.1 j hj, add_zero],
       fun j => by rw [Polynomial.coeff_add]; exact (Polynomial.natDegree_add_le _ _).trans (max_le (hf.2 j) (hg.2 j))⟩
    have hP_neg : ∀ {f}, P f → P (-f) := fun hf =>
      ⟨fun j hj => by rw [Polynomial.coeff_neg, hf.1 j hj, neg_zero],
       fun j => by rw [Polynomial.coeff_neg, Polynomial.natDegree_neg]; exact hf.2 j⟩
    have hP_sub : ∀ {f g}, P f → P g → P (f - g) := fun hf hg => by
      rw [sub_eq_add_neg]; exact hP_add hf (hP_neg hg)
    have hP_nsmul : ∀ (n : ℕ) {f}, P f → P ((n : (ℝ[X])[X]) * f) := by
      intro n f hf
      induction n with
      | zero => simpa using hP_zero
      | succ n ih => rw [Nat.cast_succ, add_mul, one_mul]; exact hP_add ih hf
    have hP_f : P (EntropyPullback.polyWeights 0) := hP_C (1 / 2)
    have hP_l : P (EntropyPullback.polyWeights 1) := hP_one
    have hP_m : P (EntropyPullback.polyWeights 2) := hP_one
    have hP_L : P (EntropyPullback.polyWeights 1 + EntropyPullback.polyWeights 2) := hP_add hP_l hP_m
    have hP_p : P (EntropyPullback.polyWeights 3) := hP_XY (1 / 4)
    have hP_v : P (EntropyPullback.polyWeights 4) := hP_X
    change P (EntropySlice.profile EntropyPullback.polyWeights i)
    unfold EntropySlice.profile
    fin_cases i
    · exact hP_zero
    · exact hP_add (hP_nsmul 2 hP_f) hP_L
    · exact hP_add (hP_nsmul 2 hP_f) hP_L
    · exact hP_add (hP_add (hP_add (hP_nsmul 2 hP_f) (hP_nsmul 2 hP_L)) (hP_nsmul 3 hP_p)) hP_v
    · exact hP_add hP_f hP_m
    · exact hP_add (hP_add (hP_nsmul 2 hP_f) hP_L) hP_m
    · exact hP_add (hP_add (hP_nsmul 2 hP_f) hP_L) hP_m
    · exact hP_add (hP_add (hP_add (hP_add (hP_nsmul 2 hP_f) (hP_nsmul 2 hP_L)) hP_m) (hP_nsmul 2 hP_p)) hP_v
    · exact hP_add hP_f hP_m
    · exact hP_add (hP_add (hP_nsmul 2 hP_f) hP_L) hP_m
    · exact hP_add (hP_add (hP_nsmul 2 hP_f) hP_L) hP_m
    · exact hP_add (hP_add (hP_add (hP_add (hP_nsmul 2 hP_f) (hP_nsmul 2 hP_L)) hP_m) (hP_nsmul 2 hP_p)) hP_v
    · exact hP_sub (hP_add (hP_nsmul 2 hP_f) (hP_nsmul 2 hP_m)) hP_p
    · exact hP_sub (hP_add (hP_add (hP_nsmul 2 hP_f) hP_L) (hP_nsmul 2 hP_m)) hP_p
    · exact hP_sub (hP_add (hP_add (hP_nsmul 2 hP_f) hP_L) (hP_nsmul 2 hP_m)) hP_p
    · exact hP_add (hP_add (hP_add (hP_add (hP_nsmul 2 hP_f) (hP_nsmul 2 hP_L)) hP_m) (hP_nsmul 2 hP_p)) hP_v
  -- Closure of the property `(∀ j > d, coeff j = 0) ∧ (∀ j, natDegree (coeff j) ≤ j)` under add and mul!
  have hmul_prop : ∀ {f g : (ℝ[X])[X]} {d₁ d₂ : ℕ},
      (∀ j, d₁ < j → f.coeff j = 0) → (∀ j, (f.coeff j).natDegree ≤ j) →
      (∀ j, d₂ < j → g.coeff j = 0) → (∀ j, (g.coeff j).natDegree ≤ j) →
      (∀ j, d₁ + d₂ < j → (f * g).coeff j = 0) ∧ (∀ j, ((f * g).coeff j).natDegree ≤ j) := by
    intro f g d₁ d₂ hf1 hf2 hg1 hg2
    constructor
    · intro j hj
      rw [Polynomial.coeff_mul]
      apply Finset.sum_eq_zero; intro p hp
      have hsum : p.1 + p.2 = j := by simpa using hp
      by_cases h1 : d₁ < p.1
      · rw [hf1 p.1 h1, zero_mul]
      · have h2 : d₂ < p.2 := by omega
        rw [hg1 p.2 h2, mul_zero]
    · intro j
      rw [Polynomial.coeff_mul]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le j, fun p hp => ?_⟩
      have hsum : p.1 + p.2 = j := by simpa using hp
      exact Polynomial.natDegree_mul_le.trans (by have := hf2 p.1; have := hg2 p.2; omega)
  have hadd_prop : ∀ {f g : (ℝ[X])[X]} {d : ℕ},
      (∀ j, d < j → f.coeff j = 0) → (∀ j, (f.coeff j).natDegree ≤ j) →
      (∀ j, d < j → g.coeff j = 0) → (∀ j, (g.coeff j).natDegree ≤ j) →
      (∀ j, d < j → (f + g).coeff j = 0) ∧ (∀ j, ((f + g).coeff j).natDegree ≤ j) := by
    intro f g d hf1 hf2 hg1 hg2
    exact ⟨fun j hj => by rw [Polynomial.coeff_add, hf1 j hj, hg1 j hj, add_zero],
      fun j => (Polynomial.natDegree_add_le _ _).trans (max_le (hf2 j) (hg2 j))⟩
  -- Prove evaluation identity
  have heval : ∀ x y : ℝ, EntropyPolynomialGraph.value (lift p) x y =
      MvPolynomial.eval (restrictNE (hSlice x y)) p := by
    intro x y
    change EntropyPullback.atPoint x y (MvPolynomial.eval₂Hom EntropyPullback.constants φ p) = _
    rw [MvPolynomial.map_eval₂Hom]
    have hh : (EntropyPullback.atPoint x y).comp EntropyPullback.constants = RingHom.id ℝ := by
      ext t; simp [EntropyPullback.atPoint, EntropyPullback.constants]
    rw [hh]
    have hφ_eval : (fun S : NE4 => EntropyPullback.atPoint x y (φ S)) = restrictNE (hSlice x y) := by
      funext S
      have := EntropyPullback.profile_at x y (EntropyStability.maskOf S)
      exact this
    rw [hφ_eval]; rfl
  -- Prove degree properties by expanding p as sum of monomials in p.support
  have hdeg : (∀ j : ℕ, D < j → (lift p).coeff j = 0) ∧ (∀ j : ℕ, ((lift p).coeff j).natDegree ≤ j) := by
    rw [p.as_sum, map_sum]
    have hmon : ∀ e ∈ p.support,
        (∀ j, D < j → (lift (MvPolynomial.monomial e (p.coeff e))).coeff j = 0) ∧
        (∀ j, ((lift (MvPolynomial.monomial e (p.coeff e))).coeff j).natDegree ≤ j) := by
      intro e he
      have he_deg : e.sum (fun _ n => n) ≤ D :=
        (Finset.le_sup (f := fun s => s.sum fun _ n => n) he).trans hp
      rw [MvPolynomial.eval₂Hom_monomial]
      have hprod : ∀ (s : Finset NE4),
          (∀ j, (∑ i ∈ s, e i) < j → (∏ i ∈ s, (φ i) ^ (e i)).coeff j = 0) ∧
          (∀ j, ((∏ i ∈ s, (φ i) ^ (e i)).coeff j).natDegree ≤ j) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty, Finset.prod_empty]
          exact ⟨fun j hj => by simp [Polynomial.coeff_one, hj.ne'],
            fun j => by by_cases hj0 : j = 0 <;> simp [Polynomial.coeff_one, hj0]⟩
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha]
          have hpow : ∀ k : ℕ, (∀ j, k < j → ((φ a) ^ k).coeff j = 0) ∧
              (∀ j, (((φ a) ^ k).coeff j).natDegree ≤ j) := by
            intro k
            induction k with
            | zero =>
              simp only [pow_zero]
              exact ⟨fun j hj => by simp [Polynomial.coeff_one, hj.ne'],
                fun j => by by_cases hj0 : j = 0 <;> simp [Polynomial.coeff_one, hj0]⟩
            | succ k ihk =>
              rw [pow_succ]
              exact hmul_prop ihk.1 ihk.2 (hφ_prop a).1 (hφ_prop a).2
          exact hmul_prop (hpow (e a)).1 (hpow (e a)).2 ih.1 ih.2
      have hconst_prop : (∀ j, 0 < j → (EntropyPullback.constants (p.coeff e)).coeff j = 0) ∧
          (∀ j, ((EntropyPullback.constants (p.coeff e)).coeff j).natDegree ≤ j) := by
        refine ⟨fun j hj => by simp [EntropyPullback.constants, Polynomial.coeff_C, hj.ne'], fun j => ?_⟩
        by_cases hj0 : j = 0
        · subst hj0; simp [EntropyPullback.constants]
        · simp [EntropyPullback.constants, Polynomial.coeff_C, hj0]
      have htot := hmul_prop hconst_prop.1 hconst_prop.2 (hprod e.support).1 (hprod e.support).2
      rw [zero_add] at htot
      exact ⟨fun j hj => htot.1 j (lt_of_le_of_lt he_deg hj), htot.2⟩
    -- Induction on Finset p.support
    suffices ∀ (s : Finset (NE4 →₀ ℕ)), s ⊆ p.support →
        (∀ j, D < j → (∑ e ∈ s, lift (MvPolynomial.monomial e (p.coeff e))).coeff j = 0) ∧
        (∀ j, ((∑ e ∈ s, lift (MvPolynomial.monomial e (p.coeff e))).coeff j).natDegree ≤ j) from
      this p.support (Finset.Subset.refl _)
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have h1 := hmon a (hs (Finset.mem_insert_self a s))
      have h2 := ih (Finset.Subset.trans (Finset.subset_insert a s) hs)
      exact hadd_prop h1.1 h1.2 h2.1 h2.2
  exact ⟨heval, hdeg.1, hdeg.2⟩

/-- Sign-constancy lemma for a single bivariate polynomial `q(x, y) = ∑_{j=0}^D a_j(x) y^j`
with `deg(a_j) ≤ j`. -/
lemma single_poly_sign_const (D : ℕ) (hD : 1 ≤ D) (q : (ℝ[X])[X])
    (hq_deg : ∀ j, D < j → q.coeff j = 0)
    (hq_a : ∀ j, (q.coeff j).natDegree ≤ j) :
    ∃ (c x_star : ℝ), 0 < c ∧ 0 < x_star ∧ x_star ≤ 1 ∧
      ∀ x : ℝ, 0 < x → x ≤ x_star →
        ∀ y₁ y₂ : ℝ, 0 < y₁ → y₁ ≤ c * x ^ (D - 1) → 0 < y₂ → y₂ ≤ c * x ^ (D - 1) →
          signOf (EntropyPolynomialGraph.value q x y₁) = signOf (EntropyPolynomialGraph.value q x y₂) := by
  classical
  by_cases hq0 : q = 0
  · subst hq0
    exact ⟨1, 1, one_pos, one_pos, le_rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  · -- Find least k ≤ D with q.coeff k ≠ 0
    have hex_k : ∃ k : ℕ, q.coeff k ≠ 0 := by
      by_contra hall; push Not at hall
      exact hq0 (Polynomial.ext fun k => by rw [hall k, Polynomial.coeff_zero])
    let k := Nat.find hex_k
    have hk_ne : q.coeff k ≠ 0 := Nat.find_spec hex_k
    have hk_min : ∀ j < k, q.coeff j = 0 := fun j hj => not_not.mp (Nat.find_min hex_k hj)
    have hk_leD : k ≤ D := by
      by_contra hgt; push Not at hgt
      exact hk_ne (hq_deg k hgt)
    -- Strip lowest power of X from a_k = q.coeff k: a_k = X^r * (C a₀ + X * T) with a₀ ≠ 0, r ≤ natDegree a_k ≤ k
    have hstrip : ∃ (r : ℕ) (a₀ : ℝ) (T : ℝ[X]), a₀ ≠ 0 ∧ r ≤ k ∧
        q.coeff k = Polynomial.X ^ r * (Polynomial.C a₀ + Polynomial.X * T) := by
      -- Use Nat.find on (q.coeff k).coeff j ≠ 0
      have hex_r : ∃ r : ℕ, (q.coeff k).coeff r ≠ 0 := by
        by_contra hall; push Not at hall
        exact hk_ne (Polynomial.ext fun r => by rw [hall r, Polynomial.coeff_zero])
      let r := Nat.find hex_r
      have hr_ne : (q.coeff k).coeff r ≠ 0 := Nat.find_spec hex_r
      have hr_min : ∀ j < r, (q.coeff k).coeff j = 0 := fun j hj => not_not.mp (Nat.find_min hex_r hj)
      have hr_le : r ≤ k := (Polynomial.le_natDegree_of_ne_zero hr_ne).trans (hq_a k)
      -- Write a_k = X^r * (C (a_k.coeff r) + X * T) where T has coeff j = a_k.coeff (r + 1 + j)
      let T : ℝ[X] := ∑ j ∈ Finset.range ((q.coeff k).natDegree + 1),
        Polynomial.monomial j ((q.coeff k).coeff (r + 1 + j))
      refine ⟨r, (q.coeff k).coeff r, T, hr_ne, hr_le, ?_⟩
      apply Polynomial.ext; intro n
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with hnr
      · rw [Polynomial.coeff_add, Polynomial.coeff_C]
        by_cases hnr0 : n - r = 0
        · have hne : n = r := by omega
          subst hne; simp [Polynomial.coeff_X_mul_zero]
        · rw [if_neg hnr0, zero_add]
          have hsub : n - r = (n - r - 1) + 1 := by omega
          rw [hsub, Polynomial.coeff_X_mul]
          dsimp [T]
          conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]
          simp only [Polynomial.lcoeff_apply]
          have hnr1 : r + 1 + (n - r - 1) = n := by omega
          by_cases hlt : n - r - 1 < (q.coeff k).natDegree + 1
          · rw [Finset.sum_eq_single (n - r - 1)]
            · simp [Polynomial.coeff_monomial, hnr1]
            · intro j _ hj; simp [Polynomial.coeff_monomial, hj]
            · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
          · rw [Finset.sum_eq_zero (fun j hj => by
              have : j ≠ n - r - 1 := by have := Finset.mem_range.mp hj; omega
              simp [Polynomial.coeff_monomial, this])]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (p := q.coeff k) (n := n) (by omega)
      · exact hr_min n (not_le.mp hnr)
    obtain ⟨r, a₀, T, ha₀, hr_le_k, hak_eq⟩ := hstrip
    -- Bound |T.eval x| ≤ M_T on [0, 1] and |a_j.eval x| ≤ M_j on [0, 1]
    have hbound1 : ∀ P : ℝ[X], ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |P.eval x| ≤ M := by
      intro P
      refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|,
        Finset.sum_nonneg fun _ _ => abs_nonneg _, fun x hx0 hx1 => ?_⟩
      rw [Polynomial.eval_eq_sum_range]
      calc |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i|
          ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| := by
            apply Finset.sum_le_sum; intro i _
            rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 i)]
            exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx0 hx1)
    obtain ⟨M_T, hMT0, hMT⟩ := hbound1 T
    have hex_M : ∀ j : Fin (D + 1), ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |(q.coeff j.val).eval x| ≤ M :=
      fun j => hbound1 (q.coeff j.val)
    choose M_arr hM_nn hM_bd using hex_M
    let C_sum : ℝ := ∑ j : Fin (D + 1), M_arr j
    have hC_nn : 0 ≤ C_sum := Finset.sum_nonneg fun j _ => hM_nn j
    let x_star : ℝ := min 1 (|a₀| / (2 * (M_T + 1)))
    have hx_star_pos : 0 < x_star := lt_min one_pos (div_pos (abs_pos.mpr ha₀) (by linarith))
    have hx_star_le1 : x_star ≤ 1 := min_le_left _ _
    let c : ℝ := min 1 (|a₀| / (4 * (C_sum + 1)))
    have hc_pos : 0 < c := lt_min one_pos (div_pos (abs_pos.mpr ha₀) (by linarith))
    have hc_le1 : c ≤ 1 := min_le_left _ _
    refine ⟨c, x_star, hc_pos, hx_star_pos, hx_star_le1, ?_⟩
    -- For every x ∈ (0, x_star] and y ∈ (0, c * x^(D-1)], show signOf (value q x y) = signOf a₀!
    suffices hconst : ∀ x : ℝ, 0 < x → x ≤ x_star →
        ∀ y : ℝ, 0 < y → y ≤ c * x ^ (D - 1) →
          signOf (EntropyPolynomialGraph.value q x y) = signOf a₀ by
      intro x hx0 hxle y₁ y₂ hy₁0 hy₁le hy₂0 hy₂le
      rw [hconst x hx0 hxle y₁ hy₁0 hy₁le, hconst x hx0 hxle y₂ hy₂0 hy₂le]
    intro x hx0 hxle y hy0 hyle
    have hx1 : x ≤ 1 := hxle.trans hx_star_le1
    have hy1 : y ≤ 1 := hyle.trans (mul_le_one₀ hc_le1 (pow_nonneg hx0.le _) (pow_le_one₀ hx0.le hx1))
    -- Express value q x y = ∑_{j=k}^D (q.coeff j).eval x * y^j
    have hval_sum : EntropyPolynomialGraph.value q x y =
        (q.coeff k).eval x * y ^ k +
        ∑ j ∈ (Finset.range (D + 1)).filter (fun j => k < j), (q.coeff j).eval x * y ^ j := by
      unfold EntropyPolynomialGraph.value
      rw [Polynomial.eval_eq_sum_range' (p := q) (n := D + 1)
        (Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => hq_deg j hj)))]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
      have hsplit : Finset.range (D + 1) =
          insert k ((Finset.range (D + 1)).filter (fun j => k < j)) ∪
            (Finset.range (D + 1)).filter (fun j => j < k) := by
        ext j; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
        omega
      nth_rw 1 [hsplit]
      rw [Finset.sum_union (by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_insert, Finset.mem_filter] at hj1 hj2; omega)]
      have hlow0 : ∑ j ∈ (Finset.range (D + 1)).filter (fun j => j < k), (q.coeff j).eval x * y ^ j = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        rw [hk_min j (Finset.mem_filter.mp hj).2, Polynomial.eval_zero, zero_mul]
      rw [hlow0, add_zero, Finset.sum_insert (by simp)]
    -- First show |(q.coeff k).eval x - a₀ * x^r| ≤ (1/2) * |a₀| * x^r
    have hak_eval : (q.coeff k).eval x = x ^ r * (a₀ + x * T.eval x) := by
      rw [hak_eq]; simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    have hxT : |x * T.eval x| ≤ |a₀| / 2 := by
      rw [abs_mul, abs_of_pos hx0]
      have hx_le2 : x ≤ |a₀| / (2 * (M_T + 1)) := hxle.trans (min_le_right _ _)
      have hMTx := hMT x hx0.le hx1
      have h1 : x * |T.eval x| ≤ (|a₀| / (2 * (M_T + 1))) * M_T :=
        mul_le_mul hx_le2 hMTx (abs_nonneg _) (by positivity)
      have h2 : (|a₀| / (2 * (M_T + 1))) * M_T ≤ |a₀| / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg a₀]
      exact h1.trans h2
    -- Next show the tail sum has magnitude ≤ (1/4) * |a₀| * x^r * y^k
    have htail : |∑ j ∈ (Finset.range (D + 1)).filter (fun j => k < j), (q.coeff j).eval x * y ^ j| ≤
        (|a₀| / 4) * x ^ r * y ^ k := by
      by_cases hkD : k = D
      · have hempty : (Finset.range (D + 1)).filter (fun j => k < j) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
        rw [hempty, Finset.sum_empty, abs_zero]
        positivity
      · have hk_ltD : k ≤ D - 1 := by omega
        have hxr_ge : x ^ (D - 1) ≤ x ^ r := pow_le_pow_of_le_one hx0.le hx1 (hr_le_k.trans hk_ltD)
        have hsum_bd : ∑ j ∈ (Finset.range (D + 1)).filter (fun j => k < j), |(q.coeff j).eval x * y ^ j| ≤
            C_sum * (y ^ k * y) := by
          have h1 : ∑ j ∈ (Finset.range (D + 1)).filter (fun j => k < j), |(q.coeff j).eval x * y ^ j| =
              ∑ i ∈ Finset.univ.filter (fun i : Fin (D + 1) => k < i.val), |(q.coeff i.val).eval x * y ^ i.val| := by
            symm
            apply Finset.sum_nbij Fin.val
            · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2⟩
            · intro i₁ _ i₂ _ h; exact Fin.ext h
            · intro j hj; exact ⟨⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩
            · intro _ _; rfl
          rw [h1]
          calc ∑ i ∈ Finset.univ.filter (fun i : Fin (D + 1) => k < i.val), |(q.coeff i.val).eval x * y ^ i.val|
              ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (D + 1) => k < i.val), M_arr i * (y ^ k * y) := by
                apply Finset.sum_le_sum; intro i hi
                have hik : k + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
                rw [abs_mul, abs_of_nonneg (pow_nonneg hy0.le i.val)]
                have hypow : y ^ i.val ≤ y ^ k * y := by
                  rw [← pow_succ]; exact pow_le_pow_of_le_one hy0.le hy1 hik
                exact mul_le_mul (hM_bd i x hx0.le hx1) hypow (pow_nonneg hy0.le _) (hM_nn i)
            _ = (∑ i ∈ Finset.univ.filter (fun i : Fin (D + 1) => k < i.val), M_arr i) * (y ^ k * y) :=
                (Finset.sum_mul ..).symm
            _ ≤ C_sum * (y ^ k * y) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hM_nn i)
        have hcC : C_sum * y ≤ (|a₀| / 4) * x ^ r := by
          have hc_le2 : c ≤ |a₀| / (4 * (C_sum + 1)) := min_le_right _ _
          have hy_le2 : y ≤ (|a₀| / (4 * (C_sum + 1))) * x ^ r := by
            calc y ≤ c * x ^ (D - 1) := hyle
              _ ≤ (|a₀| / (4 * (C_sum + 1))) * x ^ r :=
                  mul_le_mul hc_le2 hxr_ge (pow_nonneg hx0.le _) (by positivity)
          have h1 : C_sum * (|a₀| / (4 * (C_sum + 1))) ≤ |a₀| / 4 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [abs_nonneg a₀]
          calc C_sum * y ≤ C_sum * ((|a₀| / (4 * (C_sum + 1))) * x ^ r) :=
                mul_le_mul_of_nonneg_left hy_le2 hC_nn
            _ = (C_sum * (|a₀| / (4 * (C_sum + 1)))) * x ^ r := by ring
            _ ≤ (|a₀| / 4) * x ^ r := mul_le_mul_of_nonneg_right h1 (pow_nonneg hx0.le _)
        calc |∑ j ∈ (Finset.range (D + 1)).filter (fun j => k < j), (q.coeff j).eval x * y ^ j|
            ≤ ∑ j ∈ (Finset.range (D + 1)).filter (fun j => k < j), |(q.coeff j).eval x * y ^ j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ C_sum * (y ^ k * y) := hsum_bd
          _ = (C_sum * y) * y ^ k := by ring
          _ ≤ ((|a₀| / 4) * x ^ r) * y ^ k := mul_le_mul_of_nonneg_right hcC (pow_nonneg hy0.le k)
          _ = (|a₀| / 4) * x ^ r * y ^ k := by ring
    -- Conclude signOf (value q x y) = signOf a₀ since |value q x y - a₀ x^r y^k| ≤ (3/4) |a₀| x^r y^k!
    have hxy_pos : 0 < x ^ r * y ^ k := mul_pos (pow_pos hx0 r) (pow_pos hy0 k)
    have hdiff_bd : |EntropyPolynomialGraph.value q x y - a₀ * (x ^ r * y ^ k)| ≤
        (3 / 4) * |a₀| * (x ^ r * y ^ k) := by
      rw [hval_sum, hak_eval]
      have heq : x ^ r * (a₀ + x * T.eval x) * y ^ k +
          (∑ j ∈ (Finset.range (D + 1)).filter (fun j => k < j), (q.coeff j).eval x * y ^ j) -
          a₀ * (x ^ r * y ^ k) =
          (x * T.eval x) * (x ^ r * y ^ k) +
          ∑ j ∈ (Finset.range (D + 1)).filter (fun j => k < j), (q.coeff j).eval x * y ^ j := by ring
      rw [heq]
      calc |(x * T.eval x) * (x ^ r * y ^ k) +
              ∑ j ∈ (Finset.range (D + 1)).filter (fun j => k < j), (q.coeff j).eval x * y ^ j|
          ≤ |(x * T.eval x) * (x ^ r * y ^ k)| +
              |∑ j ∈ (Finset.range (D + 1)).filter (fun j => k < j), (q.coeff j).eval x * y ^ j| := abs_add_le _ _
        _ = |x * T.eval x| * (x ^ r * y ^ k) +
              |∑ j ∈ (Finset.range (D + 1)).filter (fun j => k < j), (q.coeff j).eval x * y ^ j| := by
              rw [abs_mul, abs_of_pos hxy_pos]
        _ ≤ (|a₀| / 2) * (x ^ r * y ^ k) + (|a₀| / 4) * x ^ r * y ^ k :=
              add_le_add (mul_le_mul_of_nonneg_right hxT hxy_pos.le) htail
        _ = (3 / 4) * |a₀| * (x ^ r * y ^ k) := by ring
    have hbd := abs_le.mp hdiff_bd
    rcases lt_or_gt_of_ne ha₀ with hneg | hpos
    · have habs : |a₀| = -a₀ := abs_of_neg hneg
      rw [habs] at hbd
      have hval_neg : EntropyPolynomialGraph.value q x y < 0 := by nlinarith
      simp [signOf, not_lt.mpr hval_neg.le, hval_neg, not_lt.mpr hneg.le, hneg]
    · have habs : |a₀| = a₀ := abs_of_pos hpos
      rw [habs] at hbd
      have hval_pos : 0 < EntropyPolynomialGraph.value q x y := by nlinarith
      simp [signOf, hval_pos, hpos]

/-- **Theorem 3(a):** Degree-`D` semialgebraic outer approximation lower bound. -/
theorem thm_degree_lower (D : ℕ) (hD : 1 ≤ D) (S : Set (Finset (Fin 4) → ℝ))
    (hS_deg : IsDegreeDSemialgebraic D S)
    (hsub : ∀ h, InAlmostEntropicCone 4 h → h ∈ S) :
    (∃ c x_star : ℝ, 0 < c ∧ 0 < x_star ∧
      ∀ x : ℝ, 0 < x → x ≤ x_star → hSlice x (c * x ^ (D - 1)) ∈ S) ∧
    (∃ h : Finset (Fin 4) → ℝ, h ∈ S ∧ ¬ InAlmostEntropicCone 4 h) := by
  obtain ⟨M, p, ψ, hp_deg, hS_iff⟩ := hS_deg
  -- For each m : Fin M, get (c_m, x_m) from slice_poly_deg_bound + single_poly_sign_const
  have hper : ∀ m : Fin M, ∃ (c xm : ℝ), 0 < c ∧ 0 < xm ∧ xm ≤ 1 ∧
      ∀ x : ℝ, 0 < x → x ≤ xm →
        ∀ y₁ y₂ : ℝ, 0 < y₁ → y₁ ≤ c * x ^ (D - 1) → 0 < y₂ → y₂ ≤ c * x ^ (D - 1) →
          signOf (MvPolynomial.eval (restrictNE (hSlice x y₁)) (p m)) =
            signOf (MvPolynomial.eval (restrictNE (hSlice x y₂)) (p m)) := by
    intro m
    obtain ⟨heval, hdeg, ha⟩ := slice_poly_deg_bound D (p m) (hp_deg m)
    obtain ⟨c, xm, hc, hxm, hxm1, hconst⟩ := single_poly_sign_const D hD _ hdeg ha
    refine ⟨c, xm, hc, hxm, hxm1, fun x hx0 hxle y₁ y₂ hy₁0 hy₁le hy₂0 hy₂le => ?_⟩
    rw [← heval x y₁, ← heval x y₂]
    exact hconst x hx0 hxle y₁ y₂ hy₁0 hy₁le hy₂0 hy₂le
  choose c_arr x_arr hc_pos hx_pos hx_le1 hconst_arr using hper
  let c : ℝ := 1 / (1 + ∑ m : Fin M, 1 / c_arr m)
  let x_star : ℝ := 1 / (1 + ∑ m : Fin M, 1 / x_arr m)
  have hc_den : 0 < 1 + ∑ m : Fin M, 1 / c_arr m := by
    have : 0 ≤ ∑ m : Fin M, 1 / c_arr m := Finset.sum_nonneg fun m _ => (one_div_pos.mpr (hc_pos m)).le
    linarith
  have hx_den : 0 < 1 + ∑ m : Fin M, 1 / x_arr m := by
    have : 0 ≤ ∑ m : Fin M, 1 / x_arr m := Finset.sum_nonneg fun m _ => (one_div_pos.mpr (hx_pos m)).le
    linarith
  have hc0 : 0 < c := div_pos one_pos hc_den
  have hx0 : 0 < x_star := div_pos one_pos hx_den
  have hc_le : ∀ m : Fin M, c ≤ c_arr m := fun m => by
    dsimp [c]; rw [div_le_iff₀ hc_den]
    have h1 : 1 / c_arr m ≤ ∑ k : Fin M, 1 / c_arr k :=
      Finset.single_le_sum (fun k _ => (one_div_pos.mpr (hc_pos k)).le) (Finset.mem_univ m)
    have h2 : 1 ≤ c_arr m * (1 / c_arr m) := by rw [mul_one_div_cancel (hc_pos m).ne']
    nlinarith [hc_pos m]
  have hx_le : ∀ m : Fin M, x_star ≤ x_arr m := fun m => by
    dsimp [x_star]; rw [div_le_iff₀ hx_den]
    have h1 : 1 / x_arr m ≤ ∑ k : Fin M, 1 / x_arr k :=
      Finset.single_le_sum (fun k _ => (one_div_pos.mpr (hx_pos k)).le) (Finset.mem_univ m)
    have h2 : 1 ≤ x_arr m * (1 / x_arr m) := by rw [mul_one_div_cancel (hx_pos m).ne']
    nlinarith [hx_pos m]
  -- Part 1: hSlice x (c * x^(D-1)) ∈ S for all x ∈ (0, x_star]
  have hpart1 : ∀ x : ℝ, 0 < x → x ≤ x_star → hSlice x (c * x ^ (D - 1)) ∈ S := by
    intro x hxpos hxle
    -- By Theorem 2(b), sliceB x > 0, so there exists y_b > 0 with hSlice x y_b ∈ cl(Γ*_4).
    have hBpos : 0 < sliceB x := thm_slice_lattice_inner.1 x hxpos
    have hex_y : ∃ y_b : ℝ, 0 < y_b ∧ InAlmostEntropicCone 4 (hSlice x y_b) := by
      by_contra hnone; push Not at hnone
      have hle0 : sliceB x ≤ 0 := csSup_le ⟨0, le_rfl, hSlice_zero_mem x⟩ (fun y ⟨hy0, hym⟩ => by
        by_contra hgt; push Not at hgt; exact hnone y hgt hym)
      linarith
    obtain ⟨y_b, hyb_pos, hyb_mem⟩ := hex_y
    -- Take y₁ = min (y_b / 2) (c * x^(D-1)) ∈ (0, min(y_b, c * x^(D-1))]
    let y₁ : ℝ := min (y_b / 2) (c * x ^ (D - 1))
    have hy₁_pos : 0 < y₁ := lt_min (by linarith) (by positivity)
    have hy₁_le_yb : y₁ ≤ y_b := le_trans (min_le_left _ _) (by linarith)
    have hy₁_le_cx : y₁ ≤ c * x ^ (D - 1) := min_le_right _ _
    -- Convex combination of hSlice x 0 and hSlice x y_b gives hSlice x y₁ ∈ cl(Γ*_4) ⊆ S
    have hy₁_cone : InAlmostEntropicCone 4 (hSlice x y₁) := by
      let θ : ℝ := y₁ / y_b
      have hθ0 : 0 ≤ θ := div_nonneg hy₁_pos.le hyb_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one hyb_pos).mpr hy₁_le_yb
      have hcomb := inAlmostEntropicCone_convex hθ0 hθ1 hyb_mem (hSlice_zero_mem x)
      have heq : θ • hSlice x y_b + (1 - θ) • hSlice x 0 = hSlice x y₁ := by
        unfold hSlice
        rw [profile4_smul, profile4_smul, profile4_add]
        congr 1 <;> dsimp [θ] <;> field_simp [hyb_pos.ne'] <;> ring
      rwa [heq] at hcomb
    have hy₁_in_S : hSlice x y₁ ∈ S := hsub _ hy₁_cone
    rw [hS_iff] at hy₁_in_S ⊢
    have hsigns : (fun m => signOf (MvPolynomial.eval (restrictNE (hSlice x (c * x ^ (D - 1)))) (p m))) =
        (fun m => signOf (MvPolynomial.eval (restrictNE (hSlice x y₁)) (p m))) := by
      funext m
      exact (hconst_arr m x hxpos (hxle.trans (hx_le m)) y₁ (c * x ^ (D - 1))
        hy₁_pos (hy₁_le_cx.trans (mul_le_mul_of_nonneg_right (hc_le m) (by positivity)))
        (by positivity) (mul_le_mul_of_nonneg_right (hc_le m) (by positivity))).symm
    rwa [hsigns]
  -- Part 2: ∃ h ∈ S, ¬ InAlmostEntropicCone 4 h (since B(1/t) ≤ t * 2^(-2t) < c * t^(-(D-1)) for large t)
  have hpart2 : ∃ h : Finset (Fin 4) → ℝ, h ∈ S ∧ ¬ InAlmostEntropicCone 4 h := by
    have hvanish : Tendsto (fun t : ℝ => t ^ D * (2 : ℝ) ^ (-(2 * t))) atTop (𝓝 0) := by
      have ha : 0 < 2 * Real.log 2 := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero D).comp (tendsto_id.const_mul_atTop ha)
      have h2 := h1.const_mul ((2 * Real.log 2) ^ D)⁻¹
      rw [mul_zero] at h2
      refine h2.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
        dsimp only [Function.comp_apply, id_eq]
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hne : (2 * Real.log 2) ^ D ≠ 0 := by positivity
        have hexp : Real.log 2 * -(2 * t) = -(2 * Real.log 2 * t) := by ring
        rw [hexp, mul_pow]
        field_simp [hne]; ring)
    obtain ⟨t₁, ht₁⟩ := Filter.eventually_atTop.mp (hvanish.eventually (gt_mem_nhds hc0))
    let t : ℝ := max t₁ (max (1 / x_star) 1)
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) (le_max_right _ _))
    have ht_t1 : t₁ ≤ t := le_max_left _ _
    have hx_le_star : 1 / t ≤ x_star := by
      rw [div_le_iff₀ ht_pos]
      have h1 : 1 / x_star ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
      have := mul_le_mul_of_nonneg_left h1 hx0.le
      rwa [mul_one_div_cancel hx0.ne'] at this
    refine ⟨hSlice (1 / t) (c * (1 / t) ^ (D - 1)), hpart1 (1 / t) (by positivity) hx_le_star, ?_⟩
    intro hmem
    have hB_le := (thm_slice_dfz_envelope ht_pos).2.2.2.1.trans (thm_slice_dfz_envelope ht_pos).2.2.2.2
    have hbdd : BddAbove { y : ℝ | 0 ≤ y ∧ InAlmostEntropicCone 4 (hSlice (1 / t) y) } := by
      refine ⟨1 / 2, ?_⟩
      rintro y ⟨hy0, hym⟩
      have hU := (isPolymatroid_of_inAlmostEntropicCone hym).2.2 {0, 2} {1, 2}
      have hu : ({0, 2} : Finset (Fin 4)) ∪ {1, 2} = {0, 1, 2} := by decide
      have hi : ({0, 2} : Finset (Fin 4)) ∩ {1, 2} = {2} := by decide
      rw [hu, hi] at hU
      have hU0 : 0 ≤ U4 (hSlice (1 / t) y) := by unfold U4; linarith
      rw [(hSlice_identities (1 / t) y).2.1] at hU0
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / t) hy0]
    have hcy_le : c * (1 / t) ^ (D - 1) ≤ t * (2 : ℝ) ^ (-(2 * t)) :=
      (le_csSup hbdd ⟨by positivity, hmem⟩).trans hB_le
    have hlt := ht₁ t ht_t1
    have hmul : t ^ (D - 1) * (t * (2 : ℝ) ^ (-(2 * t))) = t ^ D * (2 : ℝ) ^ (-(2 * t)) := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hD]
    have hmul2 : t ^ (D - 1) * (c * (1 / t) ^ (D - 1)) = c := by
      rw [one_div, inv_pow]; field_simp [ht_pos.ne']
    have := mul_le_mul_of_nonneg_left hcy_le (pow_nonneg ht_pos.le (D - 1))
    rw [hmul, hmul2] at this
    linarith
  exact ⟨⟨c, x_star, hc0, hx0, hpart1⟩, hpart2⟩

/-! ### Part (b): Matching global degree-`D` outer approximation `S_D` -/

/-- Explicit leading constant `K_D` (eq. (18) of `main.tex`). -/
noncomputable def K_deg (D : ℕ) : ℝ :=
  if D ≤ 1 then 1
  else max 1 ((16 / 3 : ℝ) * ((D : ℝ) / (2 * Real.exp 1 * Real.log 2)) ^ D)

/-- Global homogeneous degree-`D` two-piece semialgebraic outer set `S_D` (eq. (19) of `main.tex`). -/
def S_deg (D : ℕ) : Set (Finset (Fin 4) → ℝ) :=
  { h | IsPolymatroid 4 h ∧
    (V4 h ≤ 0 ∨ (0 ≤ V4 h ∧ V4 h ^ D ≤ K_deg D * J4 h * P4 h ^ (D - 1))) }

/-- Elementary inequality: for all `t > 1`, with `k = ⌊2t⌋ - 1 ≥ 1`,
`2^(k+1) - t - 1 ≥ (3/8) * 2^(k+1)`. -/
lemma two_pow_sub_t_sub_one_ge {t : ℝ} (ht : 1 < t) :
    let k : ℕ := Nat.floor (2 * t) - 1
    (3 / 8 : ℝ) * (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) - t - 1 := by
  dsimp only
  set m : ℕ := Nat.floor (2 * t)
  have hm2 : 2 ≤ m := Nat.le_floor (by norm_cast; linarith)
  have hk1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
  rw [hk1]
  -- Equivalent to t + 1 ≤ (5/8) * 2^m.
  suffices h : t + 1 ≤ (5 / 8 : ℝ) * (2 : ℝ) ^ m by linarith
  by_cases hm3 : m = 2
  · have hlt : 2 * t < 3 := by
      have hfl : 2 * t < (m : ℝ) + 1 := Nat.lt_floor_add_one (2 * t)
      rw [hm3] at hfl; norm_num at hfl; linarith
    rw [hm3]; norm_num; linarith
  · by_cases hm4 : m = 3
    · have hlt : 2 * t < 4 := by
        have hfl : 2 * t < (m : ℝ) + 1 := Nat.lt_floor_add_one (2 * t)
        rw [hm4] at hfl; norm_num at hfl; linarith
      rw [hm4]; norm_num; linarith
    · -- m ≥ 4: since 2t < m + 1, it suffices to show (m + 1)/2 + 1 ≤ (5/8) * 2^m, i.e., 4(m+3) ≤ 5 * 2^m!
      have hm_ge4 : 4 ≤ m := by omega
      have hlt : 2 * t < (m : ℝ) + 1 := Nat.lt_floor_add_one (2 * t)
      have hnat_all : ∀ n : ℕ, 4 ≤ n → 4 * (n + 3) ≤ 5 * 2 ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => decide
        | succ k hk ih => rw [pow_succ]; omega
      have hnat : 4 * (m + 3) ≤ 5 * 2 ^ m := hnat_all m hm_ge4
      have hcast : (4 * ((m : ℝ) + 3)) ≤ 5 * (2 : ℝ) ^ m := by exact_mod_cast hnat
      linarith

/-- Maximum of `t^D * exp(-a * t)` for `t > 0, a > 0, D ≥ 1` is `(D / (a * e))^D`. -/
lemma pow_mul_exp_neg_le (D : ℕ) (hD : 1 ≤ D) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    t ^ D * Real.exp (-(a * t)) ≤ ((D : ℝ) / (a * Real.exp 1)) ^ D := by
  -- Equivalent to (a * t / D)^D ≤ exp(a * t - D), i.e., a * t / D ≤ exp(a * t / D - 1)!
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have h1 : a * t / (D : ℝ) ≤ Real.exp (a * t / (D : ℝ) - 1) := by
    have := Real.add_one_le_exp (a * t / (D : ℝ) - 1)
    linarith
  have hpow : (a * t / (D : ℝ)) ^ D ≤ (Real.exp (a * t / (D : ℝ) - 1)) ^ D :=
    pow_le_pow_left₀ (by positivity) h1 D
  rw [← Real.exp_nat_mul] at hpow
  have hexp_eq : (D : ℝ) * (a * t / (D : ℝ) - 1) = a * t - (D : ℝ) := by
    field_simp [hDpos.ne']
  have hDexp : Real.exp (D : ℝ) = (Real.exp 1) ^ D := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_eq, Real.exp_sub, hDexp] at hpow
  -- Now (a * t / D)^D ≤ exp(a * t) / exp(1)^D, multiply by exp(-a * t) * (D / a)^D!
  have hpos_exp : 0 < Real.exp (a * t) := Real.exp_pos _
  have h2 : t ^ D * Real.exp (-(a * t)) * (a / (D : ℝ)) ^ D * (Real.exp 1) ^ D ≤ 1 := by
    have hlhs : t ^ D * Real.exp (-(a * t)) * (a / (D : ℝ)) ^ D * (Real.exp 1) ^ D =
        (a * t / (D : ℝ)) ^ D * ((Real.exp 1) ^ D / Real.exp (a * t)) := by
      rw [Real.exp_neg, show t ^ D * (Real.exp (a * t))⁻¹ * (a / (D : ℝ)) ^ D * (Real.exp 1) ^ D =
        (t ^ D * (a / (D : ℝ)) ^ D) * ((Real.exp 1) ^ D / Real.exp (a * t)) by ring, ← mul_pow]
      congr 1; ring
    rw [hlhs]
    have := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (Real.exp 1) ^ D / Real.exp (a * t))
    have hcancel : Real.exp (a * t) / (Real.exp 1) ^ D * ((Real.exp 1) ^ D / Real.exp (a * t)) = 1 := by
      field_simp [hpos_exp.ne', (pow_pos (Real.exp_pos 1) D).ne']
    linarith
  have hfac_pos : 0 < (a / (D : ℝ)) ^ D * (Real.exp 1) ^ D := by positivity
  have h3 : t ^ D * Real.exp (-(a * t)) ≤ ((a / (D : ℝ)) ^ D * (Real.exp 1) ^ D)⁻¹ := by
    rw [← one_div, le_div_iff₀ hfac_pos]; linarith
  refine h3.trans_eq ?_
  rw [← mul_pow, ← inv_pow]
  congr 1; field_simp [ha.ne', hDpos.ne', (Real.exp_pos 1).ne']

/-- **Theorem 3(b):** `cl(Γ*_4) ⊆ S_D` and every slice point `h_x(y) ∈ S_D` (`x, y ≥ 0`)
obeys `y ≤ K_D * x^(D - 1)`. -/
theorem thm_degree_upper (D : ℕ) (hD : 1 ≤ D) :
    (∀ h : Finset (Fin 4) → ℝ, InAlmostEntropicCone 4 h → h ∈ S_deg D) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → hSlice x y ∈ S_deg D → y ≤ K_deg D * x ^ (D - 1)) := by
  constructor
  · intro h hh
    refine ⟨isPolymatroid_of_inAlmostEntropicCone hh, ?_⟩
    by_cases hV0 : V4 h ≤ 0
    · exact Or.inl hV0
    · push Not at hV0
      refine Or.inr ⟨hV0.le, ?_⟩
      have hP_pos : 0 < P4 h := by
        have hP_nn : 0 ≤ P4 h := by
          have hp := isPolymatroid_of_inAlmostEntropicCone hh
          have h1 := hp.2.2 {0, 1} {1, 2}; have h2 := hp.2.2 {0, 1} {0, 2}
          have h3 := hp.2.2 {0, 1} {1, 3}; have h4 := hp.2.2 {0, 1} {0, 3}
          have e1 : ({0, 1} : Finset (Fin 4)) ∪ {1, 2} = {0, 1, 2} := by decide
          have e2 : ({0, 1} : Finset (Fin 4)) ∩ {1, 2} = {1} := by decide
          have e3 : ({0, 1} : Finset (Fin 4)) ∪ {0, 2} = {0, 1, 2} := by decide
          have e4 : ({0, 1} : Finset (Fin 4)) ∩ {0, 2} = {0} := by decide
          have e5 : ({0, 1} : Finset (Fin 4)) ∪ {1, 3} = {0, 1, 3} := by decide
          have e6 : ({0, 1} : Finset (Fin 4)) ∩ {1, 3} = {1} := by decide
          have e7 : ({0, 1} : Finset (Fin 4)) ∪ {0, 3} = {0, 1, 3} := by decide
          have e8 : ({0, 1} : Finset (Fin 4)) ∩ {0, 3} = {0} := by decide
          rw [e1, e2] at h1; rw [e3, e4] at h2; rw [e5, e6] at h3; rw [e7, e8] at h4
          unfold P4 cDef4 dDef4; linarith
        by_contra hP0
        have hPeq : P4 h = 0 := le_antisymm (not_lt.mp hP0) hP_nn
        have := (lemma_dfz_symmetrized h hh).2.2 hPeq
        linarith
      have hV_le_J : V4 h ≤ J4 h := by
        have h0 := (lemma_dfz_symmetrized h hh).2.1 0
        norm_num at h0; exact h0
      have hJ_pos : 0 < J4 h := lt_of_lt_of_le hV0 hV_le_J
      by_cases hD1 : D = 1
      · subst hD1; simp [K_deg]; exact hV_le_J
      · have hD2 : 2 ≤ D := by omega
        set t : ℝ := V4 h / P4 h
        have ht_pos : 0 < t := div_pos hV0 hP_pos
        have hK_ge1 : 1 ≤ K_deg D := by unfold K_deg; rw [if_neg (by omega)]; exact le_max_left _ _
        by_cases ht1 : t ≤ 1
        · have ht_pow : t ^ (D - 1) ≤ 1 := pow_le_one₀ ht_pos.le ht1
          have h1 : V4 h ^ D / (J4 h * P4 h ^ (D - 1)) = (V4 h / J4 h) * t ^ (D - 1) := by
            dsimp [t]; rw [div_pow]
            have hpow : V4 h ^ D = V4 h * V4 h ^ (D - 1) := by rw [← pow_succ', Nat.sub_add_cancel hD]
            rw [hpow]; field_simp [hJ_pos.ne', hP_pos.ne']
          have h2 : (V4 h / J4 h) * t ^ (D - 1) ≤ 1 :=
            mul_le_one₀ ((div_le_one hJ_pos).mpr hV_le_J) (pow_nonneg ht_pos.le _) ht_pow
          rw [mul_assoc, ← div_le_iff₀ (by positivity : 0 < J4 h * P4 h ^ (D - 1)), h1]
          exact h2.trans hK_ge1
        · push Not at ht1
          -- Use DFZ at k = ⌊2t⌋ - 1 ≥ 1
          let k : ℕ := Nat.floor (2 * t) - 1
          have hm2 : 2 ≤ Nat.floor (2 * t) := Nat.le_floor (by norm_cast; linarith)
          have hk1_eq : k + 1 = Nat.floor (2 * t) := Nat.sub_add_cancel (by omega)
          have h2t_k : (2 : ℝ) ≤ 2 * t - (k : ℝ) + 1 := by
            have hfl : (Nat.floor (2 * t) : ℝ) ≤ 2 * t := Nat.floor_le (by positivity)
            have : (k : ℝ) + 1 = (Nat.floor (2 * t) : ℝ) := by exact_mod_cast hk1_eq
            linarith
          have hk1_gt : 2 * t - 1 < ((k + 1 : ℕ) : ℝ) := by
            rw [hk1_eq]; linarith [Nat.lt_floor_add_one (2 * t)]
          have hdfz := (lemma_dfz_symmetrized h hh).2.1 k
          have hP_eq : P4 h = V4 h / t := by dsimp [t]; field_simp [hP_pos.ne', hV0.ne']
          rw [hP_eq] at hdfz
          have hden_ge := two_pow_sub_t_sub_one_ge ht1
          have hden_pos : 0 < (2 : ℝ) ^ (k + 1) - t - 1 := by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (k + 1)]
          have hVJ_le : V4 h / J4 h ≤ t / ((2 : ℝ) ^ (k + 1) - t - 1) := by
            rw [div_le_div_iff₀ hJ_pos hden_pos]
            have hmul := mul_le_mul_of_nonneg_right hdfz ht_pos.le
            have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
            have hsimp : (((k : ℝ) - 1) * (2 : ℝ) ^ k + 1) * (V4 h / t) * t =
                (((k : ℝ) - 1) * (2 : ℝ) ^ k + 1) * V4 h := by field_simp [ht_pos.ne']
            rw [add_mul, hsimp] at hmul
            have hcoef : ((2 : ℝ) ^ (k + 1) - t - 1) * V4 h ≤
                (((2 : ℝ) ^ (k + 1) - 1) * t - (((k : ℝ) - 1) * (2 : ℝ) ^ k + 1)) * V4 h := by
              apply mul_le_mul_of_nonneg_right _ hV0.le
              have : ((2 : ℝ) ^ (k + 1) - 1) * t - (((k : ℝ) - 1) * (2 : ℝ) ^ k + 1) =
                  (2 : ℝ) ^ k * (2 * t - (k : ℝ) + 1) - t - 1 := by rw [hpow]; ring
              rw [this]; rw [hpow]
              nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
            linarith
          have hVJ_exp : V4 h / J4 h ≤ (16 / 3 : ℝ) * t * (2 : ℝ) ^ (-(2 * t)) := by
            have h1 : t / ((2 : ℝ) ^ (k + 1) - t - 1) ≤ (8 / 3 : ℝ) * t / (2 : ℝ) ^ (k + 1) := by
              rw [div_le_div_iff₀ hden_pos (by positivity)]; nlinarith
            have h2 : (2 : ℝ) ^ (2 * t - 1) ≤ (2 : ℝ) ^ (k + 1) := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk1_gt.le
            have h3 : (2 : ℝ) ^ (2 * t) / 2 = (2 : ℝ) ^ (2 * t - 1) := by
              rw [Real.rpow_sub (by norm_num), Real.rpow_one]
            have h4 : (8 / 3 : ℝ) * t / (2 : ℝ) ^ (k + 1) ≤ (16 / 3 : ℝ) * t * (2 : ℝ) ^ (-(2 * t)) := by
              rw [Real.rpow_neg (by norm_num), div_le_iff₀ (by positivity)]
              have h5 : (2 : ℝ) ^ (2 * t) / 2 ≤ (2 : ℝ) ^ (k + 1) := by linarith
              have hinv_pos : 0 < ((2 : ℝ) ^ (2 * t))⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
              have hinv : ((2 : ℝ) ^ (2 * t))⁻¹ * (2 : ℝ) ^ (2 * t) = 1 := inv_mul_cancel₀ (by positivity)
              have h6 : (1 / 2 : ℝ) ≤ ((2 : ℝ) ^ (2 * t))⁻¹ * (2 : ℝ) ^ (k + 1) := by
                have := mul_le_mul_of_nonneg_left h5 hinv_pos.le
                nlinarith
              nlinarith
            exact hVJ_le.trans (h1.trans h4)
          have hmain : V4 h ^ D / (J4 h * P4 h ^ (D - 1)) ≤ K_deg D := by
            have h1 : V4 h ^ D / (J4 h * P4 h ^ (D - 1)) = (V4 h / J4 h) * t ^ (D - 1) := by
              dsimp [t]; rw [div_pow]
              have hpow : V4 h ^ D = V4 h * V4 h ^ (D - 1) := by rw [← pow_succ', Nat.sub_add_cancel hD]
              rw [hpow]; field_simp [hJ_pos.ne', hP_pos.ne']
            rw [h1]
            have h2 : (V4 h / J4 h) * t ^ (D - 1) ≤ (16 / 3 : ℝ) * (t ^ D * Real.exp (-(2 * Real.log 2 * t))) := by
              have hexp_eq : (2 : ℝ) ^ (-(2 * t)) = Real.exp (-(2 * Real.log 2 * t)) := by
                rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
              have htD : t * t ^ (D - 1) = t ^ D := by rw [← pow_succ', Nat.sub_add_cancel hD]
              have hmul := mul_le_mul_of_nonneg_right hVJ_exp (pow_nonneg ht_pos.le (D - 1))
              rw [hexp_eq] at hmul
              linarith [show (16 / 3 : ℝ) * t * Real.exp (-(2 * Real.log 2 * t)) * t ^ (D - 1) =
                (16 / 3 : ℝ) * (t ^ D * Real.exp (-(2 * Real.log 2 * t))) by rw [← htD]; ring]
            have hmax := pow_mul_exp_neg_le D hD (a := 2 * Real.log 2) (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]) ht_pos
            have h3 : (16 / 3 : ℝ) * (t ^ D * Real.exp (-(2 * Real.log 2 * t))) ≤
                (16 / 3 : ℝ) * ((D : ℝ) / (2 * Real.exp 1 * Real.log 2)) ^ D := by
              have : 2 * Real.log 2 * Real.exp 1 = 2 * Real.exp 1 * Real.log 2 := by ring
              rw [this] at hmax
              exact mul_le_mul_of_nonneg_left hmax (by norm_num)
            have hK_ge : (16 / 3 : ℝ) * ((D : ℝ) / (2 * Real.exp 1 * Real.log 2)) ^ D ≤ K_deg D := by
              unfold K_deg; rw [if_neg (by omega)]; exact le_max_right _ _
            exact h2.trans (h3.trans hK_ge)
          rw [mul_assoc]
          exact (div_le_iff₀ (by positivity : 0 < J4 h * P4 h ^ (D - 1))).mp hmain
  · -- Slice bound: hSlice x y ∈ S_deg D → y ≤ K_deg D * x^(D-1)
    intro x y hx0 hy0 hmem
    have hK_nn : 0 ≤ K_deg D := by
      unfold K_deg; split_ifs; norm_num; exact le_trans zero_le_one (le_max_left _ _)
    by_cases hy_eq0 : y = 0
    · subst hy_eq0; positivity
    · have hy_pos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy_eq0)
      have hid := hSlice_identities x y
      rcases hmem.2 with hVle0 | ⟨_, hVpow⟩
      · rw [hid.2.2.2.2.2] at hVle0; linarith
      · rw [hid.1, hid.2.2.2.2.1, hid.2.2.2.2.2] at hVpow
        have hJ_le1 : 1 - (3 / 4) * (x * y) - y ≤ 1 := by nlinarith
        have h1 : y ^ D ≤ K_deg D * (x * y) ^ (D - 1) := by
          have : K_deg D * (1 - (3 / 4) * (x * y) - y) * (x * y) ^ (D - 1) ≤
              K_deg D * 1 * (x * y) ^ (D - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ_le1 hK_nn) (by positivity)
          linarith
        rw [mul_pow] at h1
        have hpow : y ^ D = y * y ^ (D - 1) := by rw [← pow_succ', Nat.sub_add_cancel hD]
        rw [hpow] at h1
        have hyDm1 : 0 < y ^ (D - 1) := pow_pos hy_pos (D - 1)
        nlinarith

end InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton
