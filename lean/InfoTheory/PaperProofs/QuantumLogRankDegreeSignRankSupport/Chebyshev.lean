import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Explicit Chebyshev-integral odd sign-approximation polynomial (Lemma 3, Appendix B). -/

open Polynomial Finset MeasureTheory

namespace InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank

/-- Degree parameter `m = ⌈(1/γ) ln(4(1 + 1/ε)/γ)⌉` of Lemma 3. -/
noncomputable def chebM (γ ε : ℝ) : ℕ :=
  ⌈(1 / γ) * Real.log (4 * (1 + 1 / ε) / γ)⌉₊

/-- The quadratic change of variables `v ↦ (1 + γ² - 2 v²) / (1 - γ²)` as a polynomial. -/
noncomputable def quadPoly (γ : ℝ) : ℝ[X] :=
  C ((1 + γ ^ 2) / (1 - γ ^ 2)) - C (2 / (1 - γ ^ 2)) * X ^ 2

/-- Even degree-`2m` polynomial `q_m(v) = T_m((1 + γ² - 2 v²) / (1 - γ²))`. -/
noncomputable def chebQPoly (γ : ℝ) (m : ℕ) : ℝ[X] :=
  (Chebyshev.T ℝ (m : ℤ)).comp (quadPoly γ)

/-- Term-by-term formal antiderivative of a real polynomial, vanishing at `0`. -/
noncomputable def polyIntegral (p : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ p.support, C (p.coeff i / (i + 1 : ℝ)) * X ^ (i + 1)

/-- Explicit odd Chebyshev-integral sign polynomial `P_{2m+1}` of Lemma 3. -/
noncomputable def chebSignPoly (γ : ℝ) (m : ℕ) : ℝ[X] :=
  C ((polyIntegral (chebQPoly γ m)).eval 1)⁻¹ * polyIntegral (chebQPoly γ m)

theorem polyIntegral_eval_zero (p : ℝ[X]) : (polyIntegral p).eval 0 = 0 := by
  unfold polyIntegral
  change (evalRingHom (0 : ℝ)) (∑ i ∈ p.support, C (p.coeff i / (i + 1 : ℝ)) * X ^ (i + 1)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  simp

theorem polyIntegral_derivative (p : ℝ[X]) : (polyIntegral p).derivative = p := by
  unfold polyIntegral
  rw [map_sum]
  have hterm : ∀ i ∈ p.support,
      (C (p.coeff i / (i + 1 : ℝ)) * X ^ (i + 1)).derivative = C (p.coeff i) * X ^ i := by
    intro i _
    rw [derivative_C_mul, derivative_X_pow, ← mul_assoc, ← C_mul, Nat.add_sub_cancel]
    have hne : (i + 1 : ℝ) ≠ 0 := by positivity
    congr 2
    push_cast
    exact div_mul_cancel₀ _ hne
  rw [Finset.sum_congr rfl hterm]
  exact p.as_sum_support_C_mul_X_pow.symm

theorem polyIntegral_eval_eq_integral (p : ℝ[X]) (u : ℝ) :
    (polyIntegral p).eval u = ∫ v in (0 : ℝ)..u, p.eval v := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) u, HasDerivAt (fun t => (polyIntegral p).eval t) (p.eval x) x := by
    intro x _
    have h := Polynomial.hasDerivAt (polyIntegral p) x
    rwa [polyIntegral_derivative] at h
  have hint : IntervalIntegrable (fun t => p.eval t) volume 0 u := p.continuous.intervalIntegrable 0 u
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc, polyIntegral_eval_zero, sub_zero]

theorem polyIntegral_coeff (p : ℝ[X]) (k : ℕ) :
    (polyIntegral p).coeff k = if k = 0 then 0 else p.coeff (k - 1) / (k : ℝ) := by
  unfold polyIntegral
  change (lcoeff ℝ k) (∑ i ∈ p.support, C (p.coeff i / (i + 1 : ℝ)) * X ^ (i + 1)) = _
  rw [map_sum]
  change (∑ i ∈ p.support, (C (p.coeff i / (i + 1 : ℝ)) * X ^ (i + 1)).coeff k) = _
  split_ifs with hk
  · subst hk
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_C_mul_X_pow]
    simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp only [Nat.succ_sub_one]
    by_cases hj : j ∈ p.support
    · rw [Finset.sum_eq_single j]
      · rw [coeff_C_mul_X_pow]
        simp [Nat.cast_add, Nat.cast_one]
      · intro i _ hij
        rw [coeff_C_mul_X_pow]
        simp [hij.symm]
      · intro hnot; exact (hnot hj).elim
    · rw [notMem_support_iff.mp hj, zero_div]
      apply Finset.sum_eq_zero
      intro i hi
      rw [coeff_C_mul_X_pow]
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [hij.symm]

private theorem T_eval_cos (m : ℕ) (θ : ℝ) :
    (Chebyshev.T ℝ (m : ℤ)).eval (Real.cos θ) = Real.cos (m * θ) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp [Chebyshev.T_zero]
    | 1 => simp [Chebyshev.T_one]
    | k + 2 =>
      have hrec : Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
          2 * X * Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) - Chebyshev.T ℝ (k : ℤ) := by
        push_cast
        exact Chebyshev.T_add_two ℝ (k : ℤ)
      rw [hrec, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X,
        ih (k + 1) (by omega), ih k (by omega)]
      have h1 : Real.cos (((k + 2 : ℕ) : ℝ) * θ) + Real.cos ((k : ℝ) * θ) =
          2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos θ := by
        have ha : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
        have hb : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
        rw [ha, hb, Real.cos_add, Real.cos_sub]
        ring
      linarith

private theorem T_eval_cosh (m : ℕ) (θ : ℝ) :
    (Chebyshev.T ℝ (m : ℤ)).eval (Real.cosh θ) = Real.cosh (m * θ) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp [Chebyshev.T_zero]
    | 1 => simp [Chebyshev.T_one]
    | k + 2 =>
      have hrec : Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
          2 * X * Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) - Chebyshev.T ℝ (k : ℤ) := by
        push_cast
        exact Chebyshev.T_add_two ℝ (k : ℤ)
      rw [hrec, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X,
        ih (k + 1) (by omega), ih k (by omega)]
      have h1 : Real.cosh (((k + 2 : ℕ) : ℝ) * θ) + Real.cosh ((k : ℝ) * θ) =
          2 * Real.cosh (((k + 1 : ℕ) : ℝ) * θ) * Real.cosh θ := by
        have ha : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
        have hb : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
        rw [ha, hb, Real.cosh_add, Real.cosh_sub]
        ring
      linarith

private theorem T_abs_le_one {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) :
    |(Chebyshev.T ℝ (m : ℤ)).eval x| ≤ 1 := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  rw [← hcos, T_eval_cos]
  exact Real.abs_cos_le_one _

private theorem exists_cosh_eq {x : ℝ} (hx : 1 ≤ x) : ∃ θ : ℝ, 0 ≤ θ ∧ Real.cosh θ = x := by
  have hsq : 0 ≤ x ^ 2 - 1 := by nlinarith
  let y := x + Real.sqrt (x ^ 2 - 1)
  have hy1 : 1 ≤ y := by
    have : 0 ≤ Real.sqrt (x ^ 2 - 1) := Real.sqrt_nonneg _
    linarith
  have hypos : 0 < y := by linarith
  refine ⟨Real.log y, Real.log_nonneg hy1, ?_⟩
  rw [Real.cosh_eq, Real.exp_log hypos, Real.exp_neg, Real.exp_log hypos]
  have hprod : (x + Real.sqrt (x ^ 2 - 1)) * (x - Real.sqrt (x ^ 2 - 1)) = 1 := by
    have hs := Real.sq_sqrt hsq
    nlinarith
  have hinv : y⁻¹ = x - Real.sqrt (x ^ 2 - 1) := by
    apply inv_eq_of_mul_eq_one_right
    exact hprod
  rw [hinv]
  ring

private theorem one_le_cosh_real (θ : ℝ) : 1 ≤ Real.cosh θ := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hpos : 0 < Real.exp θ := Real.exp_pos θ
  have hsq : 0 ≤ (Real.exp θ - 1) ^ 2 := sq_nonneg _
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have hmul : (Real.exp θ + (Real.exp θ)⁻¹) * Real.exp θ = Real.exp θ ^ 2 + 1 := by
    field_simp [hpos.ne']
  nlinarith

private theorem cosh_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
  have hea : 1 ≤ Real.exp a := Real.one_le_exp ha
  have heb : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have hposa : 0 < Real.exp a := Real.exp_pos a
  have hposb : 0 < Real.exp b := Real.exp_pos b
  have hdiff : 0 ≤ (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) :=
    mul_nonneg (by linarith) (by nlinarith)
  have hident : (Real.exp b + (Real.exp b)⁻¹) - (Real.exp a + (Real.exp a)⁻¹) =
      (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) / (Real.exp a * Real.exp b) := by
    field_simp [hposa.ne', hposb.ne']
    ring
  have hge : 0 ≤ (Real.exp b + (Real.exp b)⁻¹) - (Real.exp a + (Real.exp a)⁻¹) := by
    rw [hident]
    exact div_nonneg hdiff (mul_pos hposa hposb).le
  linarith

private theorem T_ge_one_of_ge_one {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    1 ≤ (Chebyshev.T ℝ (m : ℤ)).eval x := by
  obtain ⟨θ, _, rfl⟩ := exists_cosh_eq hx
  rw [T_eval_cosh]
  exact one_le_cosh_real _

private theorem T_gt_half_exp_of_gt_cosh {x γ : ℝ} (_hγ : 0 < γ) (hx : Real.cosh γ < x) (m : ℕ) :
    (1 / 2 : ℝ) * Real.exp (m * γ) < (Chebyshev.T ℝ (m : ℤ)).eval x := by
  have hx1 : 1 ≤ x := (one_le_cosh_real γ).trans hx.le
  obtain ⟨θ, hθ0, rfl⟩ := exists_cosh_eq hx1
  have hγθ : γ < θ := by
    by_contra hle
    push Not at hle
    have hmon : Real.cosh θ ≤ Real.cosh γ := cosh_mono_nonneg hθ0 hle
    linarith
  rw [T_eval_cosh, Real.cosh_eq]
  have hm : (m : ℝ) * γ ≤ (m : ℝ) * θ := by nlinarith
  have hexp : Real.exp ((m : ℝ) * γ) ≤ Real.exp ((m : ℝ) * θ) := Real.exp_le_exp.mpr hm
  have hneg : 0 < Real.exp (-((m : ℝ) * θ)) := Real.exp_pos _
  linarith

/-- For `γ ∈ (0, 1)`, `cosh(γ) < 1 + (3/2) γ²`. -/
private theorem cosh_lt_one_add_three_halves_sq {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Real.cosh γ < 1 + (3 / 2 : ℝ) * γ ^ 2 := by
  have h1 : Real.exp γ ≤ 1 + γ + γ ^ 2 := by
    have hb := Real.exp_bound (x := γ) (n := 2) (by rw [abs_of_pos hγ0]; linarith) (by positivity)
    simp [Finset.sum_range_succ, Nat.factorial] at hb
    have hle := (abs_le.mp hb).2
    nlinarith [pow_nonneg hγ0.le 2]
  have h2 : Real.exp (-γ) ≤ 1 - γ + γ ^ 2 := by
    have hb := Real.exp_bound (x := -γ) (n := 2) (by rw [abs_neg, abs_of_pos hγ0]; linarith) (by positivity)
    simp [Finset.sum_range_succ, Nat.factorial] at hb
    have hle := (abs_le.mp hb).2
    nlinarith [pow_nonneg hγ0.le 2]
  rw [Real.cosh_eq]
  nlinarith [sq_pos_of_pos hγ0]

theorem quadPoly_eval (γ v : ℝ) :
    (quadPoly γ).eval v = (1 + γ ^ 2 - 2 * v ^ 2) / (1 - γ ^ 2) := by
  simp only [quadPoly, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  ring

theorem chebQPoly_eval (γ : ℝ) (m : ℕ) (v : ℝ) :
    (chebQPoly γ m).eval v = (Chebyshev.T ℝ (m : ℤ)).eval ((1 + γ ^ 2 - 2 * v ^ 2) / (1 - γ ^ 2)) := by
  rw [chebQPoly, eval_comp, quadPoly_eval]

theorem chebQPoly_natDegree_le (γ : ℝ) (m : ℕ) : (chebQPoly γ m).natDegree ≤ 2 * m := by
  have hT : (Chebyshev.T ℝ (m : ℤ)).natDegree ≤ m := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      match m with
      | 0 => simp [Chebyshev.T_zero]
      | 1 => simp [Chebyshev.T_one]
      | k + 2 =>
        have hrec : Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
            2 * X * Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) - Chebyshev.T ℝ (k : ℤ) := by
          push_cast; exact Chebyshev.T_add_two ℝ (k : ℤ)
        rw [hrec]
        refine (natDegree_sub_le _ _).trans (max_le ?_ ((ih k (by omega)).trans (by omega)))
        refine (natDegree_mul_le).trans ?_
        have h2X : (2 * X : ℝ[X]).natDegree ≤ 1 := by
          refine (natDegree_mul_le).trans ?_
          simp
        have hk1 := ih (k + 1) (by omega)
        omega
  have hq : (quadPoly γ).natDegree ≤ 2 := by
    unfold quadPoly
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (natDegree_mul_le).trans ?_
    simp
  unfold chebQPoly
  have hc := natDegree_comp_le (p := Chebyshev.T ℝ (m : ℤ)) (q := quadPoly γ)
  nlinarith

/-- The quadratic substitution preserves the leading term and doubles the degree. -/
theorem chebQPoly_natDegree {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (m : ℕ) :
    (chebQPoly γ m).natDegree = 2 * m := by
  have hdenom : 0 < 1 - γ ^ 2 := by nlinarith
  have hquad : (quadPoly γ).natDegree = 2 := by
    unfold quadPoly
    have hterm := natDegree_C_mul_X_pow 2 (2 / (1 - γ ^ 2)) (by positivity)
    rw [natDegree_sub_eq_right_of_natDegree_lt, hterm]
    rw [natDegree_C, hterm]
    decide
  rw [chebQPoly, natDegree_comp, hquad, Chebyshev.natDegree_T]
  simp [Nat.mul_comm]

theorem chebQPoly_even (γ : ℝ) (m : ℕ) (v : ℝ) :
    (chebQPoly γ m).eval (-v) = (chebQPoly γ m).eval v := by
  simp [chebQPoly_eval]

private theorem comp_X_sq_coeff_odd (r : ℝ[X]) {k : ℕ} (hk : Odd k) :
    (r.comp (X ^ 2)).coeff k = 0 := by
  rw [r.as_sum_support_C_mul_X_pow, Polynomial.sum_comp]
  change (lcoeff ℝ k) (∑ i ∈ r.support, (C (r.coeff i) * X ^ i).comp (X ^ 2)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  change ((C (r.coeff i) * X ^ i).comp (X ^ 2)).coeff k = 0
  rw [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, coeff_C_mul_X_pow]
  obtain ⟨j, rfl⟩ := hk
  have hne : 2 * j + 1 ≠ 2 * i := by omega
  simp [hne]

theorem chebQPoly_coeff_odd_eq_zero (γ : ℝ) (m : ℕ) {k : ℕ} (hk : Odd k) :
    (chebQPoly γ m).coeff k = 0 := by
  let lin : ℝ[X] := C ((1 + γ ^ 2) / (1 - γ ^ 2)) - C (2 / (1 - γ ^ 2)) * X
  have hq : quadPoly γ = lin.comp (X ^ 2) := by
    simp [quadPoly, lin, sub_comp, mul_comp, C_comp, X_comp]
  rw [chebQPoly, hq, ← comp_assoc]
  exact comp_X_sq_coeff_odd _ hk

theorem chebSignPoly_natDegree_le (γ : ℝ) (m : ℕ) :
    (chebSignPoly γ m).natDegree ≤ 2 * m + 1 := by
  unfold chebSignPoly
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [polyIntegral_coeff]
  split_ifs with h0
  · rfl
  · have hq := chebQPoly_natDegree_le γ m
    have hgt : (chebQPoly γ m).natDegree < k - 1 := by omega
    rw [coeff_eq_zero_of_natDegree_lt hgt, zero_div]

theorem chebSignPoly_coeff_even_eq_zero (γ : ℝ) (m : ℕ) {k : ℕ} (hk : Even k) :
    (chebSignPoly γ m).coeff k = 0 := by
  unfold chebSignPoly
  rw [coeff_C_mul, polyIntegral_coeff]
  split_ifs with h0
  · simp
  · obtain ⟨r, rfl⟩ := hk
    have hodd : Odd (r + r - 1) := by
      refine ⟨r - 1, ?_⟩
      omega
    rw [chebQPoly_coeff_odd_eq_zero γ m hodd, zero_div, mul_zero]

theorem chebSignPoly_odd (γ : ℝ) (m : ℕ) (u : ℝ) :
    (chebSignPoly γ m).eval (-u) = -(chebSignPoly γ m).eval u := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (chebSignPoly_natDegree_le γ m)),
    eval_eq_sum_range' (Nat.lt_succ_of_le (chebSignPoly_natDegree_le γ m)),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rcases Nat.even_or_odd k with he | ⟨r, rfl⟩
  · rw [chebSignPoly_coeff_even_eq_zero γ m he]
    simp
  · simp [pow_add, pow_mul]

/-- Odd polynomial expansion `P_{2m+1}(u) = ∑_{j=0}^m c_{2j+1} u^{2j+1}`. -/
theorem chebSignPoly_odd_expansion (γ : ℝ) (m : ℕ) (u : ℝ) :
    (chebSignPoly γ m).eval u =
      ∑ j ∈ Finset.range (m + 1), (chebSignPoly γ m).coeff (2 * j + 1) * u ^ (2 * j + 1) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (chebSignPoly_natDegree_le γ m))]
  have hsplit : Finset.range (2 * m + 1 + 1) =
      (Finset.range (m + 1)).image (fun j => 2 * j) ∪
      (Finset.range (m + 1)).image (fun j => 2 * j + 1) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hk
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · left; exact ⟨r, by omega, by omega⟩
      · right; exact ⟨r, by omega, rfl⟩
    · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.range (m + 1)).image (fun j => 2 * j))
      ((Finset.range (m + 1)).image (fun j => 2 * j + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_image] at hk1 hk2
    rcases hk1 with ⟨r1, _, rfl⟩
    rcases hk2 with ⟨r2, _, h⟩
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have heven : ∑ k ∈ (Finset.range (m + 1)).image (fun j => 2 * j),
      (chebSignPoly γ m).coeff k * u ^ k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨r, _, rfl⟩
    rw [chebSignPoly_coeff_even_eq_zero γ m (even_two_mul r), zero_mul]
  rw [heven, zero_add, Finset.sum_image]
  intro a _ b _ hab
  dsimp only at hab
  omega

/-- Lemma 3 (Explicit Chebyshev-Integral Sign Polynomial): positive denominator, odd degree `≤ 2m+1`,
and uniform sign approximation error `≤ 1 / ((γ/4) exp(mγ) - 1) ≤ ε` on `[-1, -γ] ∪ [γ, 1]`. -/
theorem chebyshev_integral_sign_poly {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hε0 : 0 < ε) (_hε1 : ε < 1) :
    let m := chebM γ ε
    let P := chebSignPoly γ m
    let I := ∫ v in (0 : ℝ)..1, (chebQPoly γ m).eval v
    0 < I ∧
    P.natDegree ≤ 2 * m + 1 ∧
    (∀ k, Even k → P.coeff k = 0) ∧
    (∀ u : ℝ, (u ∈ Set.Icc (-1 : ℝ) (-γ) ∨ u ∈ Set.Icc γ 1) →
      |P.eval u - (if 0 ≤ u then (1 : ℝ) else -1)| ≤ 1 / ((γ / 4) * Real.exp (m * γ) - 1) ∧
      1 / ((γ / 4) * Real.exp (m * γ) - 1) ≤ ε) := by
  intro m P I
  have h1γ2 : 0 < 1 - γ ^ 2 := by nlinarith
  have hcont : Continuous (fun v => (chebQPoly γ m).eval v) := (chebQPoly γ m).continuous
  -- Interval 1: on [γ, 1], |q_m(v)| ≤ 1
  have hq_mid : ∀ v ∈ Set.Icc γ 1, |(chebQPoly γ m).eval v| ≤ 1 := by
    intro v hv
    rw [chebQPoly_eval]
    apply T_abs_le_one
    constructor
    · rw [le_div_iff₀ h1γ2]; nlinarith [hv.1, hv.2]
    · rw [div_le_iff₀ h1γ2]; nlinarith [hv.1, hv.2]
  -- Interval 2: on [0, γ], q_m(v) ≥ 1 > 0
  have hq_low : ∀ v ∈ Set.Icc (0 : ℝ) γ, 1 ≤ (chebQPoly γ m).eval v := by
    intro v hv
    rw [chebQPoly_eval]
    apply T_ge_one_of_ge_one
    rw [le_div_iff₀ h1γ2]
    nlinarith [hv.1, hv.2]
  -- Interval 3: on [0, γ/2], q_m(v) > (1/2) exp(m γ)
  have hq_inner : ∀ v ∈ Set.Icc (0 : ℝ) (γ / 2),
      (1 / 2 : ℝ) * Real.exp (m * γ) < (chebQPoly γ m).eval v := by
    intro v hv
    rw [chebQPoly_eval]
    apply T_gt_half_exp_of_gt_cosh hγ0
    have hcosh := cosh_lt_one_add_three_halves_sq hγ0 hγ1
    have hquad : 1 + (3 / 2 : ℝ) * γ ^ 2 < (1 + γ ^ 2 - 2 * v ^ 2) / (1 - γ ^ 2) := by
      rw [lt_div_iff₀ h1γ2]
      have hv2 : v ^ 2 ≤ γ ^ 2 / 4 := by nlinarith [hv.1, hv.2]
      nlinarith [sq_pos_of_pos hγ0]
    exact hcosh.trans hquad
  -- Lower bound on I₀ = ∫_0^γ q_m(v) dv ≥ (γ/4) exp(mγ)
  let I0 := ∫ v in (0 : ℝ)..γ, (chebQPoly γ m).eval v
  let I1 := ∫ v in γ..1, (chebQPoly γ m).eval v
  have hI_split : I = I0 + I1 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 γ) (hcont.intervalIntegrable γ 1)).symm
  have hI0_ge : (γ / 4) * Real.exp (m * γ) ≤ I0 := by
    have hsplit0 : I0 = (∫ v in (0 : ℝ)..(γ / 2), (chebQPoly γ m).eval v) +
        (∫ v in (γ / 2)..γ, (chebQPoly γ m).eval v) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 (γ / 2)) (hcont.intervalIntegrable (γ / 2) γ)).symm
    have hpart1 : (γ / 4) * Real.exp (m * γ) ≤ ∫ v in (0 : ℝ)..(γ / 2), (chebQPoly γ m).eval v := by
      have hconst : ∫ _ in (0 : ℝ)..(γ / 2), (1 / 2 : ℝ) * Real.exp (m * γ) =
          (γ / 4) * Real.exp (m * γ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [← hconst]
      exact intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const (hcont.intervalIntegrable 0 (γ / 2))
        (fun v hv => (hq_inner v hv).le)
    have hpart2 : 0 ≤ ∫ v in (γ / 2)..γ, (chebQPoly γ m).eval v := by
      exact intervalIntegral.integral_nonneg (by linarith) (fun v hv => by
        have := hq_low v ⟨by linarith [hv.1], hv.2⟩
        linarith)
    linarith
  -- Upper bound on |∫_u^1 q_m(v) dv| ≤ 1 - u ≤ 1 - γ < 1 for u ∈ [γ, 1]
  have htail : ∀ u ∈ Set.Icc γ 1, |∫ v in u..1, (chebQPoly γ m).eval v| ≤ 1 - u := by
    intro u hu
    have hle : |∫ v in u..1, (chebQPoly γ m).eval v| ≤
        ∫ v in u..1, |(chebQPoly γ m).eval v| :=
      intervalIntegral.abs_integral_le_integral_abs hu.2
    have hle2 : (∫ v in u..1, |(chebQPoly γ m).eval v|) ≤ ∫ _ in u..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hu.2
        (hcont.abs.intervalIntegrable u 1) intervalIntegrable_const
        (fun v hv => hq_mid v ⟨hu.1.trans hv.1, hv.2⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle2
    exact hle.trans hle2
  have hI1_abs : |I1| ≤ 1 - γ := htail γ ⟨le_rfl, hγ1.le⟩
  -- Exponential bound from choice of m = chebM γ ε
  have hexp_ge : 1 + 1 / ε ≤ (γ / 4) * Real.exp (m * γ) := by
    have harg_pos : 0 < 4 * (1 + 1 / ε) / γ := by positivity
    have hm_ge : (1 / γ) * Real.log (4 * (1 + 1 / ε) / γ) ≤ (m : ℝ) :=
      Nat.le_ceil _
    have hlog_le : Real.log (4 * (1 + 1 / ε) / γ) ≤ (m : ℝ) * γ := by
      have h1 := mul_le_mul_of_nonneg_right hm_ge hγ0.le
      have h2 : (1 / γ) * Real.log (4 * (1 + 1 / ε) / γ) * γ = Real.log (4 * (1 + 1 / ε) / γ) := by
        field_simp [hγ0.ne']
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log harg_pos] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ γ / 4)
    have hcancel : (γ / 4) * (4 * (1 + 1 / ε) / γ) = 1 + 1 / ε := by
      field_simp [hγ0.ne']
    linarith
  have hdenom_lb : (γ / 4) * Real.exp (m * γ) - 1 < I := by
    have hI1_lb : -(1 - γ) ≤ I1 := (abs_le.mp hI1_abs).1
    linarith
  have hlb_pos : 0 < (γ / 4) * Real.exp (m * γ) - 1 := by
    have : 0 < 1 / ε := by positivity
    linarith
  have hI_pos : 0 < I := hlb_pos.trans hdenom_lb
  have hbound_le_eps : 1 / ((γ / 4) * Real.exp (m * γ) - 1) ≤ ε := by
    rw [div_le_iff₀ hlb_pos]
    have h1 : 1 / ε ≤ (γ / 4) * Real.exp (m * γ) - 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hε0.le
    rw [mul_one_div_cancel hε0.ne'] at h2
    exact h2
  refine ⟨hI_pos, chebSignPoly_natDegree_le γ m, fun k hk => chebSignPoly_coeff_even_eq_zero γ m hk, ?_⟩
  have hP_pos : ∀ u ∈ Set.Icc γ 1, |P.eval u - 1| ≤ 1 / ((γ / 4) * Real.exp (m * γ) - 1) := by
    intro u hu
    have hI_eval : (polyIntegral (chebQPoly γ m)).eval 1 = I :=
      polyIntegral_eval_eq_integral (chebQPoly γ m) 1
    have hPeval : P.eval u = (∫ v in (0 : ℝ)..u, (chebQPoly γ m).eval v) / I := by
      simp only [P, chebSignPoly, eval_mul, eval_C, polyIntegral_eval_eq_integral, hI_eval]
      ring
    have hsplit_u : I = (∫ v in (0 : ℝ)..u, (chebQPoly γ m).eval v) +
        (∫ v in u..1, (chebQPoly γ m).eval v) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 u) (hcont.intervalIntegrable u 1)).symm
    have hdiff : P.eval u - 1 = -(∫ v in u..1, (chebQPoly γ m).eval v) / I := by
      rw [hPeval]
      field_simp [hI_pos.ne']
      linarith
    rw [hdiff, abs_div, abs_neg, abs_of_pos hI_pos]
    have hnum : |∫ v in u..1, (chebQPoly γ m).eval v| ≤ 1 := by
      have := htail u hu
      linarith [hu.1]
    calc |∫ v in u..1, (chebQPoly γ m).eval v| / I
        ≤ 1 / I := div_le_div_of_nonneg_right hnum hI_pos.le
      _ ≤ 1 / ((γ / 4) * Real.exp (m * γ) - 1) :=
          one_div_le_one_div_of_le hlb_pos hdenom_lb.le
  intro u hu
  rcases hu with hneg | hpos
  · have hu_lt : ¬ (0 ≤ u) := by linarith [hneg.2]
    simp only [hu_lt, ↓reduceIte]
    have hnegu : -u ∈ Set.Icc γ 1 := ⟨by linarith [hneg.2], by linarith [hneg.1]⟩
    have hodd : P.eval u = -P.eval (-u) := by
      have := chebSignPoly_odd γ m u
      linarith
    rw [hodd, show -P.eval (-u) - -1 = -(P.eval (-u) - 1) by ring, abs_neg]
    exact ⟨hP_pos (-u) hnegu, hbound_le_eps⟩
  · have hu_ge : 0 ≤ u := by linarith [hpos.1]
    simp only [hu_ge, ↓reduceIte]
    exact ⟨hP_pos u hpos, hbound_le_eps⟩

/-- The two degrees printed in Lemma 3 are attained. -/
theorem chebyshev_integral_sign_poly_exact_degrees {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let m := chebM γ ε
    (chebQPoly γ m).natDegree = 2 * m ∧ (chebSignPoly γ m).natDegree = 2 * m + 1 := by
  intro m
  have hqdeg := chebQPoly_natDegree hγ0 hγ1 m
  refine ⟨hqdeg, natDegree_eq_of_le_of_coeff_ne_zero (chebSignPoly_natDegree_le γ m) ?_⟩
  have hI : 0 < (polyIntegral (chebQPoly γ m)).eval 1 := by
    rw [polyIntegral_eval_eq_integral]
    exact (chebyshev_integral_sign_poly hγ0 hγ1 hε0 hε1).1
  have hq : chebQPoly γ m ≠ 0 := by
    intro hz
    have h0 : (polyIntegral (chebQPoly γ m)).eval 1 = 0 := by simp [hz, polyIntegral]
    exact hI.ne' h0
  have hleading : (chebQPoly γ m).coeff (2 * m) ≠ 0 := by
    rw [← hqdeg, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hq
  rw [chebSignPoly, coeff_C_mul, polyIntegral_coeff, ite_eq_right (by omega), Nat.add_sub_cancel]
  exact mul_ne_zero (inv_ne_zero hI.ne') (div_ne_zero hleading (by positivity))

end InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank
