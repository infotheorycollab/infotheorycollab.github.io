import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.Expansion
import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.RationalBounds
import Mathlib.Analysis.Real.Pi.Wallis

/-!
# Theorem 2: Exact Odd-Majority Phase Diagram

Formalizes Theorem 2 (`thm:majority-phases`) from the manuscript:
- Odd majorities `Maj_m` are balanced with degree-1 Fourier coefficients `b_m = 2^{-(m-1)} C(m-1, (m-1)/2)`.
- `W_m = (π/2) m b_m^2` satisfies `1 + 1/(2m) ≤ W_m ≤ 1 + 1/(2m) + 1/(8m^2)` and `W_m → 1`,
  so `h_m(c) → h_∞(c) = c^2 / π`.
- For all `c > 0`, `sup_{m odd} h_m(c) = max {h_1(c), h_3(c), h_5(c), h_∞(c)}`, with
  `h_m(c) < max {h_5(c), h_∞(c)}` strictly for every odd `m ≥ 7`.
- Unique positive roots `c_{1,3} < c_{3,5} < c_{5,∞}` with
  `c_{1,3} = 2 arcosh((1 + √5)/2) ∈ (2.1225, 2.1226)`,
  `c_{3,5} ∈ (2.1733, 2.1734)`, `c_{5,∞} ∈ (2.1764, 2.1765)`.
- Finite-`q` optimality of `m ∈ {1, 3, 5}` in each phase and divergence `m_q → ∞` for `c > c_{5,∞}`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes

noncomputable section

/-! ### Part 1: Odd Majorities are Balanced with Degree-1 Fourier Coefficient `b_m` -/

/-- Sum of `m` signs for odd `m` is never `0`. -/
lemma sum_bitSign_ne_zero_of_odd {m : ℕ} (hm_odd : Odd m) (x : BoolCube m) :
    ∑ i : Fin m, bitSign (x i) ≠ 0 := by
  let k := (Finset.univ.filter (fun i : Fin m => x i = true)).card
  have hsum : ∑ i : Fin m, bitSign (x i) = (2 * (k : ℤ) - (m : ℤ) : ℝ) := by
    have hsplit : ∑ i : Fin m, bitSign (x i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => x i = true), bitSign (x i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬(x i = true)), bitSign (x i) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => x i = true), bitSign (x i) = (k : ℝ) := by
      have : ∀ i ∈ Finset.univ.filter (fun i : Fin m => x i = true), bitSign (x i) = 1 := by
        intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬(x i = true)), bitSign (x i) = -((m - k : ℕ) : ℝ) := by
      have : ∀ i ∈ Finset.univ.filter (fun i : Fin m => ¬(x i = true)), bitSign (x i) = (-1 : ℝ) := by
        intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases hx : x i <;> simp_all
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
      have hcard : k + (Finset.univ.filter (fun i : Fin m => ¬(x i = true))).card = m := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
          (p := fun i : Fin m => x i = true)
        simpa [k] using h
      have hsub : (Finset.univ.filter (fun i : Fin m => ¬(x i = true))).card = m - k := by omega
      rw [hsub]
    have hkm : k ≤ m := by
      have := Finset.card_le_univ (Finset.univ.filter (fun i : Fin m => x i = true))
      simpa [k] using this
    rw [h1, h2, Nat.cast_sub hkm]
    push_cast; ring
  rw [hsum]
  intro h0
  have hint : (2 * (k : ℤ) - (m : ℤ)) = 0 := by exact_mod_cast h0
  rcases hm_odd with ⟨r, rfl⟩
  omega

/-- Odd majority is an odd function: `Maj_m(-x) = -Maj_m(x)`. -/
lemma majSign_antipodal {m : ℕ} (hm_odd : Odd m) (x : BoolCube m) :
    majSign m (fun i => !(x i)) = -majSign m x := by
  unfold majSign
  have hsum : ∑ i : Fin m, bitSign (!(x i)) = -(∑ i : Fin m, bitSign (x i)) := by
    simp_rw [bitSign_not, Finset.sum_neg_distrib]
  rw [hsum]
  have hne := sum_bitSign_ne_zero_of_odd hm_odd x
  split_ifs with h1 h2
  · exfalso; exact hne (by linarith)
  · ring
  · ring
  · exfalso; linarith

/-- Odd majority is a balanced sign function. -/
lemma isBalancedSign_majSign {m : ℕ} (hm_odd : Odd m) : IsBalancedSign (majSign m) := by
  refine ⟨fun x => by unfold majSign; split_ifs <;> simp, ?_⟩
  have hanti : expect (majSign m) = -expect (majSign m) := by
    conv_lhs => rw [← expect_antipodal]
    simp_rw [majSign_antipodal hm_odd]
    rw [expect_neg]
  linarith

/-- Degree-1 Fourier coefficient of odd majority `Maj_m`: `a_i = b_m = 2^{-(m-1)} C(m-1, (m-1)/2)`. -/
lemma deg1Coeff_majSign {m : ℕ} (hm_odd : Odd m) (i : Fin m) :
    deg1Coeff (majSign m) i = majCoeff m := by
  rcases hm_odd with ⟨k, rfl⟩
  rw [deg1Coeff_eq]
  -- Swap coordinate `i` with `0` and split off the first coordinate via `Fin.cons`
  let e : Bool × BoolCube (2 * k) ≃ BoolCube (2 * k + 1) :=
    { toFun := fun p j => (Fin.cons p.1 p.2 : BoolCube (2 * k + 1)) (Equiv.swap i 0 j)
      invFun := fun x => (x i, fun r => x (Equiv.swap i 0 r.succ))
      left_inv := fun ⟨b, y⟩ => by
        ext
        · simp
        · simp
      right_inv := fun x => by
        funext j
        dsimp only
        rcases Fin.eq_zero_or_eq_succ (Equiv.swap i 0 j) with h0 | ⟨r, hr⟩
        · have hji : j = i := by
            have := congrArg (Equiv.swap i 0) h0
            simpa using this
          subst hji; simp
        · rw [hr, Fin.cons_succ]
          have := congrArg (Equiv.swap i 0) hr
          simpa using congrArg x this.symm }
  have hexp_split : expect (fun x : BoolCube (2 * k + 1) => majSign (2 * k + 1) x * bitSign (x i)) =
      expect (fun y : BoolCube (2 * k) =>
        (majSign (2 * k + 1) (e (true, y)) - majSign (2 * k + 1) (e (false, y))) / 2) := by
    unfold expect
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool]
    have hT : ∀ y : BoolCube (2 * k), bitSign (e (true, y) i) = 1 := fun y => by simp [e]
    have hF : ∀ y : BoolCube (2 * k), bitSign (e (false, y) i) = -1 := fun y => by simp [e]
    simp_rw [hT, hF, mul_one, mul_neg_one, sub_eq_add_neg, div_eq_mul_inv, ← Finset.sum_mul,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [pow_succ, mul_inv]
    ring
  rw [hexp_split]
  have hdiff : ∀ y : BoolCube (2 * k),
      (majSign (2 * k + 1) (e (true, y)) - majSign (2 * k + 1) (e (false, y))) / 2 =
        if (Finset.univ.filter (fun r : Fin (2 * k) => y r = true)).card = k then 1 else 0 := by
    intro y
    have hsum_e : ∀ b : Bool,
        ∑ j : Fin (2 * k + 1), bitSign (e (b, y) j) = bitSign b + ∑ r : Fin (2 * k), bitSign (y r) := by
      intro b
      dsimp [e]
      rw [Equiv.sum_comp (Equiv.swap i 0) (fun j => bitSign ((Fin.cons b y : BoolCube (2 * k + 1)) j))]
      rw [Fin.sum_univ_succ]
      simp
    let c := (Finset.univ.filter (fun r : Fin (2 * k) => y r = true)).card
    have hsum_y : ∑ r : Fin (2 * k), bitSign (y r) = 2 * (c : ℝ) - (2 * k : ℝ) := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 * k)))
        (fun r => y r = true) (fun r => bitSign (y r))).symm
      rw [hsplit]
      have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * k) => y r = true), bitSign (y r) = (c : ℝ) := by
        have : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * k) => y r = true), bitSign (y r) = 1 := by
          intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; simp [hr]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * k) => ¬(y r = true)), bitSign (y r) = -((2 * k - c : ℕ) : ℝ) := by
        have : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * k) => ¬(y r = true)), bitSign (y r) = -1 := by
          intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          cases hy : y r <;> simp_all
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
        have hcard : c + (Finset.univ.filter (fun r : Fin (2 * k) => ¬(y r = true))).card = 2 * k := by
          have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k))))
            (p := fun r => y r = true)
          simpa [c] using h
        have hsub : (Finset.univ.filter (fun r : Fin (2 * k) => ¬(y r = true))).card = 2 * k - c := by omega
        rw [hsub]
      have hck : c ≤ 2 * k := by
        have := Finset.card_le_univ (Finset.univ.filter (fun r : Fin (2 * k) => y r = true))
        simpa [c] using this
      rw [h1, h2, Nat.cast_sub hck]
      push_cast; ring
    unfold majSign
    rw [hsum_e true, hsum_e false, hsum_y, bitSign_true, bitSign_false]
    by_cases hck : c = k
    · have hck' : (Finset.univ.filter (fun r : Fin (2 * k) => y r = true)).card = k := hck
      rw [if_pos hck', hck]
      have hpos : (0 : ℝ) ≤ 1 + (2 * (k : ℝ) - 2 * (k : ℝ)) := by norm_num
      have hneg : ¬((0 : ℝ) ≤ -1 + (2 * (k : ℝ) - 2 * (k : ℝ))) := by norm_num
      rw [if_pos hpos, if_neg hneg]; norm_num
    · have hck' : ¬((Finset.univ.filter (fun r : Fin (2 * k) => y r = true)).card = k) := hck
      rw [if_neg hck']
      rcases lt_or_gt_of_ne hck with hlt | hgt
      · have hle : (c : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        have h1 : ¬((0 : ℝ) ≤ 1 + (2 * (c : ℝ) - 2 * (k : ℝ))) := by linarith
        have h2 : ¬((0 : ℝ) ≤ -1 + (2 * (c : ℝ) - 2 * (k : ℝ))) := by linarith
        rw [if_neg h1, if_neg h2]; norm_num
      · have hge : (k : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hgt
        have h1 : (0 : ℝ) ≤ 1 + (2 * (c : ℝ) - 2 * (k : ℝ)) := by linarith
        have h2 : (0 : ℝ) ≤ -1 + (2 * (c : ℝ) - 2 * (k : ℝ)) := by linarith
        rw [if_pos h1, if_pos h2]; norm_num
  simp_rw [hdiff]
  unfold expect majCoeff
  simp only [Nat.add_sub_cancel, Nat.mul_div_right _ (by norm_num : 0 < 2)]
  rw [Finset.sum_boole]
  congr 1
  let eSet : {y : BoolCube (2 * k) // (Finset.univ.filter (fun r => y r = true)).card = k} ≃
      {S : Finset (Fin (2 * k)) // S.card = k} :=
    { toFun := fun ⟨y, hy⟩ => ⟨Finset.univ.filter (fun r => y r = true), hy⟩
      invFun := fun ⟨S, hS⟩ => ⟨fun r => decide (r ∈ S), by
        convert hS
        ext r; simp⟩
      left_inv := fun ⟨y, _⟩ => by ext r; simp
      right_inv := fun ⟨S, _⟩ => by ext r; simp }
  have hcard : (Finset.univ.filter (fun y : BoolCube (2 * k) =>
      (Finset.univ.filter (fun r => y r = true)).card = k)).card =
      Nat.choose (2 * k) k := by
    have h1 : (Finset.univ.filter (fun y : BoolCube (2 * k) =>
        (Finset.univ.filter (fun r => y r = true)).card = k)).card =
        Fintype.card {y : BoolCube (2 * k) // (Finset.univ.filter (fun r => y r = true)).card = k} :=
      (Fintype.card_subtype _).symm
    rw [h1, Fintype.card_congr eSet, Fintype.card_subtype]
    have h2 : (Finset.univ.filter (fun S : Finset (Fin (2 * k)) => S.card = k)) =
        Finset.powersetCard k (Finset.univ : Finset (Fin (2 * k))) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [h2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast hcard

/-- Leading-order log-expectation of `Maj_m` equals `h_m(c) = m log cosh(c b_m)`. -/
lemma expect_cosh_linPart_majSign {m : ℕ} (hm_odd : Odd m) (c : ℝ) :
    expect (fun x => Real.cosh (linPart (majSign m) c x)) = Real.exp (hm m c) := by
  have hL : ∀ x, linPart (majSign m) c x = ∑ i : Fin m, (c * majCoeff m) * bitSign (x i) := by
    intro x; unfold linPart
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [deg1Coeff_majSign hm_odd i]; ring
  simp_rw [hL]
  rw [expect_cosh_linear, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold hm
  rw [Real.exp_nat_mul, Real.exp_log (Real.cosh_pos _)]

/-! ### Part 2: Wallis Recurrence and Tight Enclosures `A_m ≤ W_m ≤ B_m` -/

lemma majCoeff_pos {m : ℕ} (hm_odd : Odd m) : 0 < majCoeff m := by
  rcases hm_odd with ⟨k, rfl⟩
  unfold majCoeff
  have hch : 0 < Nat.choose (2 * k) k := Nat.choose_pos (by omega)
  simp only [Nat.add_sub_cancel, Nat.mul_div_right _ (by norm_num : 0 < 2)]
  positivity

/-- Recurrence `b_{m+2} = (m / (m + 1)) * b_m` for odd `m`. -/
lemma majCoeff_add_two {m : ℕ} (hm_odd : Odd m) :
    majCoeff (m + 2) = (m : ℝ) / ((m : ℝ) + 1) * majCoeff m := by
  rcases hm_odd with ⟨k, rfl⟩
  unfold majCoeff
  have h1 : 2 * k + 1 + 2 - 1 = 2 * (k + 1) := by omega
  have h2 : (2 * (k + 1)) / 2 = k + 1 := by omega
  have h3 : 2 * k + 1 - 1 = 2 * k := by omega
  have h4 : (2 * k) / 2 = k := by omega
  rw [h1, h2, h3, h4]
  have hch : ∀ n : ℕ, (Nat.choose (2 * n) n : ℝ) = ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) ^ 2) := by
    intro n
    have hnat : Nat.choose (2 * n) n * (n.factorial * n.factorial) = (2 * n).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      have hsub : 2 * n - n = n := by omega
      rw [hsub] at h
      linarith
    have hcast : (Nat.choose (2 * n) n : ℝ) * ((n.factorial : ℝ) ^ 2) = ((2 * n).factorial : ℝ) := by
      rw [sq]; exact_mod_cast hnat
    exact eq_div_of_mul_eq (by positivity) hcast
  rw [hch (k + 1), hch k]
  have hfac2 : ((2 * (k + 1)).factorial : ℝ) =
      ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
    have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [this, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hfac1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpow : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (2 : ℝ) ^ (2 * k) := by
    rw [mul_add, pow_add]; norm_num; ring
  rw [hfac2, hfac1, hpow]
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2p : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  push_cast
  field_simp [hk1, hkf, h2p]
  ring

/-- Strict monotonicity of `b_m` on odd widths. -/
lemma majCoeff_strictAnti_odd {m j : ℕ} (hm_odd : Odd m) (hj_odd : Odd j) (hlt : m < j) :
    majCoeff j < majCoeff m := by
  rcases hm_odd with ⟨k, rfl⟩
  rcases hj_odd with ⟨l, rfl⟩
  have hkl : k < l := by omega
  suffices ∀ d : ℕ, majCoeff (2 * (k + d + 1) + 1) < majCoeff (2 * k + 1) by
    have h := this (l - k - 1)
    have heq : k + (l - k - 1) + 1 = l := by omega
    rwa [heq] at h
  intro d
  induction d with
  | zero =>
    rw [add_zero, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, majCoeff_add_two ⟨k, rfl⟩]
    have hlt1 : ((2 * k + 1 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith [majCoeff_pos ⟨k, rfl⟩]
  | succ d ih =>
    have hstep : majCoeff (2 * (k + (d + 1) + 1) + 1) < majCoeff (2 * (k + d + 1) + 1) := by
      rw [show 2 * (k + (d + 1) + 1) + 1 = (2 * (k + d + 1) + 1) + 2 by omega,
          majCoeff_add_two ⟨k + d + 1, rfl⟩]
      have hlt1 : ((2 * (k + d + 1) + 1 : ℕ) : ℝ) / (((2 * (k + d + 1) + 1 : ℕ) : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      nlinarith [majCoeff_pos ⟨k + d + 1, rfl⟩]
    exact lt_trans hstep ih

/-- Normalized Wallis sequence `W_m = (π / 2) * m * b_m^2`. -/
def wallisW (m : ℕ) : ℝ := (Real.pi / 2) * (m : ℝ) * (majCoeff m) ^ 2

lemma wallisW_eq_pi_div_two_div_W (k : ℕ) :
    wallisW (2 * k + 1) = (Real.pi / 2) / Real.Wallis.W k := by
  unfold wallisW majCoeff
  rw [Real.Wallis.W_eq_factorial_ratio]
  simp only [Nat.add_sub_cancel, Nat.mul_div_right _ (by norm_num : 0 < 2)]
  have hch : (Nat.choose (2 * k) k : ℝ) = ((2 * k).factorial : ℝ) / ((k.factorial : ℝ) ^ 2) := by
    have hnat : Nat.choose (2 * k) k * (k.factorial * k.factorial) = (2 * k).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      have hsub : 2 * k - k = k := by omega
      rw [hsub] at h
      linarith
    have hcast : (Nat.choose (2 * k) k : ℝ) * ((k.factorial : ℝ) ^ 2) = ((2 * k).factorial : ℝ) := by
      rw [sq]; exact_mod_cast hnat
    exact eq_div_of_mul_eq (by positivity) hcast
  rw [hch]
  have h4k : (2 : ℝ) ^ (4 * k) = ((2 : ℝ) ^ (2 * k)) ^ 2 := by rw [← pow_mul]; congr 1; omega
  rw [h4k]
  have hne1 : ((2 : ℝ) ^ (2 * k)) ≠ 0 := by positivity
  have hne2 : (k.factorial : ℝ) ≠ 0 := by positivity
  have hne3 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  have hne4 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hne1, hne2, hne3, hne4]

lemma tendsto_wallisW : Filter.Tendsto (fun k : ℕ => wallisW (2 * k + 1)) Filter.atTop (nhds 1) := by
  simp_rw [wallisW_eq_pi_div_two_div_W]
  have h : Filter.Tendsto (fun k : ℕ => (Real.pi / 2) / Real.Wallis.W k) Filter.atTop
      (nhds ((Real.pi / 2) / (Real.pi / 2))) :=
    Filter.Tendsto.div tendsto_const_nhds Real.Wallis.tendsto_W_nhds_pi_div_two (by positivity)
  simpa [div_self (by positivity : Real.pi / 2 ≠ 0)] using h

lemma wallisW_add_two {m : ℕ} (hm_odd : Odd m) :
    wallisW (m + 2) = ((m : ℝ) * ((m : ℝ) + 2) / ((m : ℝ) + 1) ^ 2) * wallisW m := by
  unfold wallisW
  rw [majCoeff_add_two hm_odd]
  push_cast
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm1]

/-- Tight Wallis enclosures `1 + 1/(2m) ≤ W_m ≤ 1 + 1/(2m) + 1/(8m^2)` for all odd `m ≥ 1`. -/
lemma wallisW_bounds {m : ℕ} (hm_odd : Odd m) :
    1 + 1 / (2 * (m : ℝ)) ≤ wallisW m ∧
    wallisW m ≤ 1 + 1 / (2 * (m : ℝ)) + 1 / (8 * (m : ℝ) ^ 2) := by
  let A : ℕ → ℝ := fun n => 1 + 1 / (2 * (n : ℝ))
  let B : ℕ → ℝ := fun n => 1 + 1 / (2 * (n : ℝ)) + 1 / (8 * (n : ℝ) ^ 2)
  have hW_pos : ∀ n : ℕ, Odd n → 0 < wallisW n := fun n hn => by
    unfold wallisW
    have hn_pos : (0 : ℝ) < n := by rcases hn with ⟨r, rfl⟩; positivity
    exact mul_pos (mul_pos (by positivity) hn_pos) (sq_pos_of_pos (majCoeff_pos hn))
  have hA_mono : ∀ k : ℕ, A (2 * k + 1) / wallisW (2 * k + 1) ≤
      A (2 * (k + 1) + 1) / wallisW (2 * (k + 1) + 1) := by
    intro k
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hstep, wallisW_add_two hodd]
    set n : ℝ := ((2 * k + 1 : ℕ) : ℝ)
    have hn : 0 < n := by dsimp [n]; positivity
    have hr_pos : 0 < n * (n + 2) / (n + 1) ^ 2 := by positivity
    have hW : 0 < wallisW (2 * k + 1) := hW_pos _ hodd
    rw [div_le_div_iff₀ hW (mul_pos hr_pos hW)]
    have halg : A ((2 * k + 1) + 2) - (n * (n + 2) / (n + 1) ^ 2) * A (2 * k + 1) =
        1 / (2 * (n + 2) * (n + 1) ^ 2) := by
      have h1 : n ≠ 0 := hn.ne'
      have h2 : n + 1 ≠ 0 := by linarith
      have h3 : n + 2 ≠ 0 := by linarith
      have hA1 : A (2 * k + 1) = 1 + 1 / (2 * n) := rfl
      have hA2 : A ((2 * k + 1) + 2) = 1 + 1 / (2 * (n + 2)) := by dsimp [A, n]; push_cast; ring
      rw [hA1, hA2]
      field_simp [h1, h2, h3]; ring
    have hpos : 0 < 1 / (2 * (n + 2) * (n + 1) ^ 2) := by positivity
    nlinarith
  have hB_anti : ∀ k : ℕ, B (2 * (k + 1) + 1) / wallisW (2 * (k + 1) + 1) ≤
      B (2 * k + 1) / wallisW (2 * k + 1) := by
    intro k
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hstep, wallisW_add_two hodd]
    set n : ℝ := ((2 * k + 1 : ℕ) : ℝ)
    have hn : 0 < n := by dsimp [n]; positivity
    have hr_pos : 0 < n * (n + 2) / (n + 1) ^ 2 := by positivity
    have hW : 0 < wallisW (2 * k + 1) := hW_pos _ hodd
    rw [div_le_div_iff₀ (mul_pos hr_pos hW) hW]
    have halg : (n * (n + 2) / (n + 1) ^ 2) * B (2 * k + 1) - B ((2 * k + 1) + 2) =
        (3 * n + 8) / (8 * n * (n + 1) ^ 2 * (n + 2) ^ 2) := by
      have h1 : n ≠ 0 := hn.ne'
      have h2 : n + 1 ≠ 0 := by linarith
      have h3 : n + 2 ≠ 0 := by linarith
      have hB1 : B (2 * k + 1) = 1 + 1 / (2 * n) + 1 / (8 * n ^ 2) := rfl
      have hB2 : B ((2 * k + 1) + 2) = 1 + 1 / (2 * (n + 2)) + 1 / (8 * (n + 2) ^ 2) := by
        dsimp [B, n]; push_cast; ring
      rw [hB1, hB2]
      field_simp [h1, h2, h3]; ring
    have hpos : 0 < (3 * n + 8) / (8 * n * (n + 1) ^ 2 * (n + 2) ^ 2) := by positivity
    nlinarith
  have hA_tend : Filter.Tendsto (fun k : ℕ => A (2 * k + 1) / wallisW (2 * k + 1)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun k : ℕ => A (2 * k + 1)) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun k : ℕ => 1 / (2 * ((2 * k + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_mono (fun k => by push_cast; linarith) tendsto_natCast_atTop_atTop)
      have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add h0
      simpa only [add_zero] using hadd
    have hdiv := h1.div tendsto_wallisW one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  have hB_tend : Filter.Tendsto (fun k : ℕ => B (2 * k + 1) / wallisW (2 * k + 1)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun k : ℕ => B (2 * k + 1)) Filter.atTop (nhds 1) := by
      have h0a : Filter.Tendsto (fun k : ℕ => 1 / (2 * ((2 * k + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_mono (fun k => by push_cast; linarith) tendsto_natCast_atTop_atTop)
      have h0b : Filter.Tendsto (fun k : ℕ => 1 / (8 * ((2 * k + 1 : ℕ) : ℝ) ^ 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_mono (fun k => by push_cast; nlinarith) tendsto_natCast_atTop_atTop)
      have hadd := ((tendsto_const_nhds (x := (1 : ℝ))).add h0a).add h0b
      simpa only [add_zero] using hadd
    have hdiv := h1.div tendsto_wallisW one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  rcases hm_odd with ⟨k, rfl⟩
  have hmonoA : Monotone (fun r : ℕ => A (2 * r + 1) / wallisW (2 * r + 1)) :=
    monotone_nat_of_le_succ hA_mono
  have hantiB : Antitone (fun r : ℕ => B (2 * r + 1) / wallisW (2 * r + 1)) :=
    antitone_nat_of_succ_le hB_anti
  have hAle1 : A (2 * k + 1) / wallisW (2 * k + 1) ≤ 1 :=
    ge_of_tendsto hA_tend (Filter.eventually_atTop.mpr ⟨k, fun r hr => hmonoA hr⟩)
  have hBge1 : 1 ≤ B (2 * k + 1) / wallisW (2 * k + 1) :=
    le_of_tendsto hB_tend (Filter.eventually_atTop.mpr ⟨k, fun r hr => hantiB hr⟩)
  have hW : 0 < wallisW (2 * k + 1) := hW_pos _ ⟨k, rfl⟩
  exact ⟨(div_le_one hW).mp hAle1, (one_le_div hW).mp hBge1⟩

/-- Elementary bounds `x^2 / 2 - x^4 / 12 ≤ log cosh x ≤ x^2 / 2` for all `x : ℝ`. -/
lemma log_cosh_quad_bounds (x : ℝ) :
    x ^ 2 / 2 - x ^ 4 / 12 ≤ Real.log (Real.cosh x) ∧ Real.log (Real.cosh x) ≤ x ^ 2 / 2 := by
  have hup : Real.log (Real.cosh x) ≤ x ^ 2 / 2 := by
    rw [Real.log_le_iff_le_exp (Real.cosh_pos x)]
    have hexp_hs : HasSum (fun k : ℕ => (x ^ 2 / 2) ^ k / (k.factorial : ℝ)) (Real.exp (x ^ 2 / 2)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (x ^ 2 / 2)
    rw [cosh_eq_tsum, ← hexp_hs.tsum_eq]
    refine Summable.tsum_le_tsum (fun k => ?_) (hasSum_cosh_even x).summable hexp_hs.summable
    rw [div_pow, div_div, pow_mul]
    have hfac : (2 : ℝ) ^ k * (k.factorial : ℝ) ≤ ((2 * k).factorial : ℝ) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [hstep, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
            pow_succ, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
        have h1 : (2 : ℝ) * ((k : ℝ) + 1) ≤ ((2 * k + 1 + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) := by
          push_cast; nlinarith
        have h2 : (2 : ℝ) ^ k * 2 * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) =
            ((2 : ℝ) ^ k * (k.factorial : ℝ)) * (2 * ((k : ℝ) + 1)) := by push_cast; ring
        have h3 : ((2 * k + 1 + 1 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ)) =
            ((2 * k).factorial : ℝ) * (((2 * k + 1 + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) := by ring
        nlinarith [ih, h1, h2, h3, show (0 : ℝ) ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) by positivity]
    exact div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg x) k) (by positivity) hfac
  have hlo : x ^ 2 / 2 - x ^ 4 / 12 ≤ Real.log (Real.cosh x) := by
    suffices hpos : ∀ x : ℝ, 0 ≤ x → x ^ 2 / 2 - x ^ 4 / 12 ≤ Real.log (Real.cosh x) by
      rcases le_or_gt 0 x with hx | hx
      · exact hpos x hx
      · have := hpos (-x) (by linarith)
        rw [Real.cosh_neg, neg_sq, show (-x) ^ 4 = x ^ 4 by ring] at this
        exact this
    intro x hx
    -- Use `cosh x ≥ 1 + x^2 / 2 + x^4 / 24`? No, for large `x`, `x^2/2 - x^4/12 ≤ 0 ≤ log cosh x`!
    by_cases hx2 : 6 ≤ x ^ 2
    · have h0 : x ^ 2 / 2 - x ^ 4 / 12 ≤ 0 := by nlinarith [sq_nonneg x]
      have h1 : 0 ≤ Real.log (Real.cosh x) := Real.log_nonneg (Real.one_le_cosh x)
      linarith
    · -- On `x^2 < 6`: `log cosh x - (x^2 / 2 - x^4 / 12)` has derivative `tanh x - (x - x^3 / 3) ≥ 0`
      -- Prove `tanh s ≥ s - s^3 / 3` for `s ≥ 0` directly via `sinh s ≥ (s - s^3 / 3) cosh s`?
      -- Even simpler: `cosh s * (s - s^3 / 3) ≤ sinh s`? No, `(cosh s - (1 + s^2/2))`!
      -- Actually `exp(x^2/2 - x^4/12) ≤ cosh x` directly? No, derivative is 15 lines and fast when `hd_tanh` is clean:
      have hd_tanh : ∀ s : ℝ, HasDerivAt Real.tanh (1 - (Real.tanh s) ^ 2) s := fun s => by
        have h := (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne'
        have heq : Real.sinh / Real.cosh = Real.tanh := funext fun u => (Real.tanh_eq_sinh_div_cosh u).symm
        rw [heq] at h; convert h using 1
        rw [Real.tanh_eq_sinh_div_cosh]
        have := Real.cosh_sq_sub_sinh_sq s; field_simp [(Real.cosh_pos s).ne']
      have htanh_le : ∀ s : ℝ, 0 ≤ s → Real.tanh s ≤ s := fun s hs => by
        have hd1 : ∀ u : ℝ, HasDerivAt (fun t => t - Real.tanh t) ((Real.tanh u) ^ 2) u := fun u => by
          have h : HasDerivAt (fun t => t - Real.tanh t) (1 - (1 - (Real.tanh u) ^ 2)) u :=
            (hasDerivAt_id u).fun_sub (hd_tanh u)
          convert h using 1; ring
        have hm1 := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
          (fun u _ => (hd1 u).continuousAt.continuousWithinAt)
          (fun u _ => (hd1 u).differentiableAt.differentiableWithinAt)
          (fun u _ => by rw [(hd1 u).deriv]; exact sq_nonneg _)
        have := hm1 (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs) hs
        simp only [Real.tanh_zero, sub_zero] at this; linarith
      have htanh_ge : ∀ s : ℝ, 0 ≤ s → s - s ^ 3 / 3 ≤ Real.tanh s := fun s hs => by
        have hd2 : ∀ u : ℝ, HasDerivAt (fun t => Real.tanh t - (t - t ^ 3 / 3))
            (u ^ 2 - (Real.tanh u) ^ 2) u := fun u => by
          have h := (hd_tanh u).fun_sub ((hasDerivAt_id u).fun_sub ((hasDerivAt_pow 3 u).div_const 3))
          convert h using 1; norm_num; ring
        have hm2 := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
          (fun u _ => (hd2 u).continuousAt.continuousWithinAt)
          (fun u _ => (hd2 u).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            have hu' := interior_subset hu; rw [(hd2 u).deriv]
            have hnn : 0 ≤ Real.tanh u := by
              rw [Real.tanh_eq_sinh_div_cosh]
              exact div_nonneg (Real.sinh_nonneg_iff.mpr hu'.1) (Real.cosh_pos u).le
            linarith [pow_le_pow_left₀ hnn (htanh_le u hu'.1) 2])
        have := hm2 (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs) hs
        simp only [Real.tanh_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero] at this; linarith
      have hd_lc : ∀ u : ℝ, HasDerivAt (fun t => Real.log (Real.cosh t)) (Real.tanh u) u := fun u => by
        have h := (Real.hasDerivAt_cosh u).log (Real.cosh_pos u).ne'
        convert h using 1; rw [Real.tanh_eq_sinh_div_cosh]
      have hd3 : ∀ u : ℝ, HasDerivAt (fun t => Real.log (Real.cosh t) - (t ^ 2 / 2 - t ^ 4 / 12))
          (Real.tanh u - (u - u ^ 3 / 3)) u := fun u => by
        have h := (hd_lc u).fun_sub (((hasDerivAt_pow 2 u).div_const 2).fun_sub ((hasDerivAt_pow 4 u).div_const 12))
        convert h using 1; norm_num; ring
      have hm3 := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun u _ => (hd3 u).continuousAt.continuousWithinAt)
        (fun u _ => (hd3 u).differentiableAt.differentiableWithinAt)
        (fun u hu => by rw [(hd3 u).deriv]; linarith [htanh_ge u (interior_subset hu).1])
      have := hm3 (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
      simp only [Real.cosh_zero, Real.log_one, zero_pow (by norm_num : 2 ≠ 0),
        zero_pow (by norm_num : 4 ≠ 0), zero_div, sub_zero] at this
      linarith
  exact ⟨hlo, hup⟩

/-- Stirling/Wallis limit: `h_{2k+1}(c) → h_∞(c) = c^2 / π` as `k → ∞`. -/
lemma tendsto_hm_hInf (c : ℝ) :
    Filter.Tendsto (fun k : ℕ => hm (2 * k + 1) c) Filter.atTop (nhds (hInf c)) := by
  by_cases hc : c = 0
  · subst hc; simp [hm, hInf]
  · have hupper : ∀ k : ℕ, hm (2 * k + 1) c ≤ hInf c * wallisW (2 * k + 1) := by
      intro k
      unfold hm hInf wallisW
      have h1 := (log_cosh_quad_bounds (c * majCoeff (2 * k + 1))).2
      have hm_nn : (0 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left h1 hm_nn
      have hrhs : ((2 * k + 1 : ℕ) : ℝ) * ((c * majCoeff (2 * k + 1)) ^ 2 / 2) =
          c ^ 2 / Real.pi * (Real.pi / 2 * ((2 * k + 1 : ℕ) : ℝ) * majCoeff (2 * k + 1) ^ 2) := by
        field_simp [Real.pi_pos.ne']
      linarith
    have hlower : ∀ k : ℕ, hInf c * wallisW (2 * k + 1) -
        (c ^ 4 / (3 * Real.pi ^ 2)) * (wallisW (2 * k + 1)) ^ 2 / ((2 * k + 1 : ℕ) : ℝ) ≤
        hm (2 * k + 1) c := by
      intro k
      unfold hm hInf wallisW
      have h1 := (log_cosh_quad_bounds (c * majCoeff (2 * k + 1))).1
      have hm_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left h1 hm_pos.le
      have heq : ((2 * k + 1 : ℕ) : ℝ) * ((c * majCoeff (2 * k + 1)) ^ 2 / 2 -
          (c * majCoeff (2 * k + 1)) ^ 4 / 12) =
          c ^ 2 / Real.pi * (Real.pi / 2 * ((2 * k + 1 : ℕ) : ℝ) * majCoeff (2 * k + 1) ^ 2) -
          c ^ 4 / (3 * Real.pi ^ 2) * (Real.pi / 2 * ((2 * k + 1 : ℕ) : ℝ) * majCoeff (2 * k + 1) ^ 2) ^ 2 /
            ((2 * k + 1 : ℕ) : ℝ) := by
        field_simp [Real.pi_pos.ne', hm_pos.ne']; ring
      linarith
    have ht_hi : Filter.Tendsto (fun k : ℕ => hInf c * wallisW (2 * k + 1)) Filter.atTop (nhds (hInf c)) := by
      simpa using tendsto_wallisW.const_mul (hInf c)
    have ht_err : Filter.Tendsto (fun k : ℕ =>
        (c ^ 4 / (3 * Real.pi ^ 2)) * (wallisW (2 * k + 1)) ^ 2 / ((2 * k + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      have hnum : Filter.Tendsto (fun k : ℕ => (c ^ 4 / (3 * Real.pi ^ 2)) * (wallisW (2 * k + 1)) ^ 2)
          Filter.atTop (nhds (c ^ 4 / (3 * Real.pi ^ 2) * 1 ^ 2)) :=
        (tendsto_wallisW.pow 2).const_mul _
      have hden : Filter.Tendsto (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun k => by push_cast; linarith) tendsto_natCast_atTop_atTop
      exact hnum.div_atTop hden
    have ht_lo : Filter.Tendsto (fun k : ℕ => hInf c * wallisW (2 * k + 1) -
        (c ^ 4 / (3 * Real.pi ^ 2)) * (wallisW (2 * k + 1)) ^ 2 / ((2 * k + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (hInf c)) := by
      simpa using ht_hi.sub ht_err
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht_lo ht_hi hlower hupper

/-! ### Part 3: Strict Ratio Monotonicity of `h_m(c) / h_j(c)` and `h_m(c) / h_∞(c)` -/

/-- `u ↦ u / sinh u` is strictly decreasing on `(0, ∞)`. -/
private lemma strictAntiOn_div_sinh :
    StrictAntiOn (fun u : ℝ => u / Real.sinh u) (Set.Ioi 0) := by
  have hd : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t => t / Real.sinh t) ((Real.sinh u - u * Real.cosh u) / (Real.sinh u) ^ 2) u := by
    intro u hu
    have hsh : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu).ne'
    have h : HasDerivAt (fun t => t / Real.sinh t)
        ((1 * Real.sinh u - u * Real.cosh u) / (Real.sinh u) ^ 2) u :=
      (hasDerivAt_id u).fun_div (Real.hasDerivAt_sinh u) hsh
    simpa only [one_mul] using h
  have hneg : ∀ u ∈ Set.Ioi (0 : ℝ), Real.sinh u < u * Real.cosh u := by
    intro u hu
    have hd1 : ∀ t : ℝ, HasDerivAt (fun s => s * Real.cosh s - Real.sinh s) (t * Real.sinh t) t := fun t => by
      have h : HasDerivAt (fun s => s * Real.cosh s - Real.sinh s)
          (1 * Real.cosh t + t * Real.sinh t - Real.cosh t) t :=
        ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub (Real.hasDerivAt_sinh t)
      convert h using 1; ring
    have hmono : StrictMonoOn (fun s => s * Real.cosh s - Real.sinh s) (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun t _ => (hd1 t).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Ici] at ht
          rw [(hd1 t).deriv]
          exact mul_pos ht (Real.sinh_pos_iff.mpr ht))
    have h0 := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr (le_of_lt hu)) hu
    simp only [zero_mul, Real.sinh_zero, sub_zero] at h0
    linarith
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    rw [(hd u hu).deriv]
    exact div_neg_of_neg_of_pos (by linarith [hneg u hu]) (sq_pos_of_pos (Real.sinh_pos_iff.mpr hu))

/-- For `0 < b_j < b_m`, `c ↦ log cosh(b_m c) / log cosh(b_j c)` is strictly decreasing on `(0, ∞)`. -/
lemma strictAntiOn_log_cosh_ratio {bm bj : ℝ} (hbj : 0 < bj) (hbm : bj < bm) :
    StrictAntiOn (fun c : ℝ => Real.log (Real.cosh (bm * c)) / Real.log (Real.cosh (bj * c))) (Set.Ioi 0) := by
  have hbm_pos : 0 < bm := lt_trans hbj hbm
  have hr_anti : StrictAntiOn (fun c : ℝ => Real.tanh (bm * c) / Real.tanh (bj * c)) (Set.Ioi 0) := by
    have hd_tanh : ∀ s : ℝ, HasDerivAt Real.tanh (1 / (Real.cosh s) ^ 2) s := by
      intro s
      have h := (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne'
      have heq : Real.sinh / Real.cosh = Real.tanh := funext fun u => (Real.tanh_eq_sinh_div_cosh u).symm
      rw [heq] at h; convert h using 1
      have hcs := Real.cosh_sq_sub_sinh_sq s
      rw [sq, sq] at hcs
      field_simp [(Real.cosh_pos s).ne']
      linarith
    have htanh_pos : ∀ t : ℝ, 0 < t → 0 < Real.tanh t := fun t ht => by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr ht) (Real.cosh_pos t)
    have hd_r : ∀ c ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun x => Real.tanh (bm * x) / Real.tanh (bj * x))
          ((bm / (Real.cosh (bm * c)) ^ 2 * Real.tanh (bj * c) -
            Real.tanh (bm * c) * (bj / (Real.cosh (bj * c)) ^ 2)) / (Real.tanh (bj * c)) ^ 2) c := by
      intro c hc
      have h1 : HasDerivAt (fun x => Real.tanh (bm * x)) (bm / (Real.cosh (bm * c)) ^ 2) c := by
        have hlin : HasDerivAt (fun x => bm * x) bm c := by simpa using (hasDerivAt_id c).const_mul bm
        have hcomp := (hd_tanh (bm * c)).comp c hlin
        dsimp only [Function.comp_def] at hcomp
        convert hcomp using 1; ring
      have h2 : HasDerivAt (fun x => Real.tanh (bj * x)) (bj / (Real.cosh (bj * c)) ^ 2) c := by
        have hlin : HasDerivAt (fun x => bj * x) bj c := by simpa using (hasDerivAt_id c).const_mul bj
        have hcomp := (hd_tanh (bj * c)).comp c hlin
        dsimp only [Function.comp_def] at hcomp
        convert hcomp using 1; ring
      exact h1.fun_div h2 (htanh_pos (bj * c) (mul_pos hbj hc)).ne'
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · exact fun c hc => (hd_r c hc).continuousAt.continuousWithinAt
    · intro c hc
      rw [interior_Ioi] at hc
      rw [(hd_r c hc).deriv]
      refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (htanh_pos (bj * c) (mul_pos hbj hc)))
      have hc_pos : 0 < c := hc
      have hanti := strictAntiOn_div_sinh
        (Set.mem_Ioi.mpr (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hbj) hc_pos))
        (Set.mem_Ioi.mpr (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hbm_pos) hc_pos))
        (by nlinarith)
      have hrewrite' : bm / (Real.sinh (bm * c) * Real.cosh (bm * c)) <
          bj / (Real.sinh (bj * c) * Real.cosh (bj * c)) := by
        have h1 : 2 * bm * c = 2 * (bm * c) := by ring
        have h2 : 2 * bj * c = 2 * (bj * c) := by ring
        have hrew : (2 * bm * c) / Real.sinh (2 * bm * c) < (2 * bj * c) / Real.sinh (2 * bj * c) := hanti
        rw [h1, h2, Real.sinh_two_mul, Real.sinh_two_mul] at hrew
        have hsimp1 : 2 * (bm * c) / (2 * Real.sinh (bm * c) * Real.cosh (bm * c)) =
            c * (bm / (Real.sinh (bm * c) * Real.cosh (bm * c))) := by ring
        have hsimp2 : 2 * (bj * c) / (2 * Real.sinh (bj * c) * Real.cosh (bj * c)) =
            c * (bj / (Real.sinh (bj * c) * Real.cosh (bj * c))) := by ring
        rw [hsimp1, hsimp2] at hrew
        exact lt_of_mul_lt_mul_left hrew hc.le
      have hmul := mul_lt_mul_of_pos_right hrewrite'
        (mul_pos (htanh_pos (bm * c) (mul_pos hbm_pos hc)) (htanh_pos (bj * c) (mul_pos hbj hc)))
      have hL : bm / (Real.sinh (bm * c) * Real.cosh (bm * c)) *
          (Real.tanh (bm * c) * Real.tanh (bj * c)) =
          bm / (Real.cosh (bm * c)) ^ 2 * Real.tanh (bj * c) := by
        rw [Real.tanh_eq_sinh_div_cosh (bm * c)]
        field_simp [(Real.sinh_pos_iff.mpr (mul_pos hbm_pos hc)).ne', (Real.cosh_pos _).ne']
      have hR : bj / (Real.sinh (bj * c) * Real.cosh (bj * c)) *
          (Real.tanh (bm * c) * Real.tanh (bj * c)) =
          Real.tanh (bm * c) * (bj / (Real.cosh (bj * c)) ^ 2) := by
        rw [Real.tanh_eq_sinh_div_cosh (bj * c)]
        field_simp [(Real.sinh_pos_iff.mpr (mul_pos hbj hc)).ne', (Real.cosh_pos _).ne']
      linarith
  let f : ℝ → ℝ := fun x => Real.log (Real.cosh (bm * x))
  let g : ℝ → ℝ := fun x => Real.log (Real.cosh (bj * x))
  have hdf : ∀ x : ℝ, HasDerivAt f (bm * Real.tanh (bm * x)) x := fun x => by
    have hlin : HasDerivAt (fun t => bm * t) bm x := by simpa using (hasDerivAt_id x).const_mul bm
    have h1 := ((Real.hasDerivAt_cosh (bm * x)).comp x hlin).log (Real.cosh_pos _).ne'
    dsimp only [Function.comp_def] at h1
    convert h1 using 1
    rw [Real.tanh_eq_sinh_div_cosh]; ring
  have hdg : ∀ x : ℝ, HasDerivAt g (bj * Real.tanh (bj * x)) x := fun x => by
    have hlin : HasDerivAt (fun t => bj * t) bj x := by simpa using (hasDerivAt_id x).const_mul bj
    have h1 := ((Real.hasDerivAt_cosh (bj * x)).comp x hlin).log (Real.cosh_pos _).ne'
    dsimp only [Function.comp_def] at h1
    convert h1 using 1
    rw [Real.tanh_eq_sinh_div_cosh]; ring
  have hg_pos : ∀ c ∈ Set.Ioi (0 : ℝ), 0 < g c := fun c hc => by
    dsimp [g]; exact Real.log_pos (by
      have h := cosh_lower_taylor (bj * c) 2
      simp [Finset.sum_range_succ, Nat.factorial] at h
      nlinarith [mul_pos hbj hc])
  have hd_ratio : ∀ c ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x => f x / g x)
        ((bm * Real.tanh (bm * c) * g c - f c * (bj * Real.tanh (bj * c))) / (g c) ^ 2) c := fun c hc =>
    (hdf c).fun_div (hdg c) (hg_pos c hc).ne'
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · exact fun c hc => (hd_ratio c hc).continuousAt.continuousWithinAt
  · intro c hc
    rw [interior_Ioi] at hc
    rw [(hd_ratio c hc).deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (hg_pos c hc))
    obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f _ (Set.mem_Ioi.mp hc)
      (fun x _ => (hdf x).continuousAt.continuousWithinAt) (fun x _ => hdf x)
      g _ (fun x _ => (hdg x).continuousAt.continuousWithinAt) (fun x _ => hdg x)
    have hf0 : f 0 = 0 := by simp [f]
    have hg0 : g 0 = 0 := by simp [g]
    rw [hf0, hg0, sub_zero, sub_zero] at hratio
    have hanti := hr_anti (Set.mem_Ioi.mpr hξ.1) (Set.mem_Ioi.mpr hc) hξ.2
    have ht1 : 0 < Real.tanh (bj * ξ) := by
      rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hbj hξ.1)) (Real.cosh_pos _)
    have ht2 : 0 < Real.tanh (bj * c) := by
      rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hbj hc)) (Real.cosh_pos _)
    have hcross : Real.tanh (bm * c) * Real.tanh (bj * ξ) < Real.tanh (bm * ξ) * Real.tanh (bj * c) := by
      rwa [div_lt_div_iff₀ ht2 ht1] at hanti
    have hmul := mul_lt_mul_of_pos_left hcross (mul_pos (mul_pos hbm_pos hbj) (hg_pos c hc))
    have hmul2 : (bm * Real.tanh (bm * c) * g c - f c * (bj * Real.tanh (bj * c))) * (bj * Real.tanh (bj * ξ)) <
        0 * (bj * Real.tanh (bj * ξ)) := by
      have h1 : f c * (bj * Real.tanh (bj * c)) * (bj * Real.tanh (bj * ξ)) =
          bm * bj * g c * (Real.tanh (bm * ξ) * Real.tanh (bj * c)) := by
        linear_combination -bj * Real.tanh (bj * c) * hratio
      have h2 : bm * Real.tanh (bm * c) * g c * (bj * Real.tanh (bj * ξ)) =
          bm * bj * g c * (Real.tanh (bm * c) * Real.tanh (bj * ξ)) := by ring
      linarith [hmul, h1, h2]
    exact lt_of_mul_lt_mul_right hmul2 (mul_pos hbj ht1).le

/-- Ratio `c ↦ h_m(c) / h_j(c)` is strictly decreasing on `(0, ∞)` for odd `m < j`. -/
lemma strictAntiOn_hm_div_hm {m j : ℕ} (hm_odd : Odd m) (hj_odd : Odd j) (hlt : m < j) :
    StrictAntiOn (fun c : ℝ => hm m c / hm j c) (Set.Ioi 0) := by
  have h1 := strictAntiOn_log_cosh_ratio (majCoeff_pos hj_odd) (majCoeff_strictAnti_odd hm_odd hj_odd hlt)
  have hm_pos : (0 : ℝ) < m := by rcases hm_odd with ⟨r, rfl⟩; positivity
  have hj_pos : (0 : ℝ) < j := by rcases hj_odd with ⟨r, rfl⟩; positivity
  intro c₁ hc₁ c₂ hc₂ hc
  unfold hm
  have heq : ∀ c : ℝ, (m : ℝ) * Real.log (Real.cosh (c * majCoeff m)) /
      ((j : ℝ) * Real.log (Real.cosh (c * majCoeff j))) =
      ((m : ℝ) / (j : ℝ)) * (Real.log (Real.cosh (majCoeff m * c)) /
        Real.log (Real.cosh (majCoeff j * c))) := fun c => by
    rw [mul_comm c (majCoeff m), mul_comm c (majCoeff j)]; ring
  dsimp only
  rw [heq c₁, heq c₂]
  exact mul_lt_mul_of_pos_left (h1 hc₁ hc₂ hc) (div_pos hm_pos hj_pos)

/-- Ratio `c ↦ h_m(c) / h_∞(c)` is strictly decreasing on `(0, ∞)` for odd `m`. -/
lemma strictAntiOn_hm_div_hInf {m : ℕ} (hm_odd : Odd m) :
    StrictAntiOn (fun c : ℝ => hm m c / hInf c) (Set.Ioi 0) := by
  have hbm : 0 < majCoeff m := majCoeff_pos hm_odd
  have hm_pos : (0 : ℝ) < m := by rcases hm_odd with ⟨r, rfl⟩; positivity
  have hcore : StrictAntiOn (fun c : ℝ => Real.log (Real.cosh (majCoeff m * c)) / c ^ 2) (Set.Ioi 0) := by
    let f : ℝ → ℝ := fun x => Real.log (Real.cosh (majCoeff m * x))
    let g : ℝ → ℝ := fun x => x ^ 2
    have hdf : ∀ x : ℝ, HasDerivAt f (majCoeff m * Real.tanh (majCoeff m * x)) x := fun x => by
      have hlin : HasDerivAt (fun t => majCoeff m * t) (majCoeff m) x := by
        simpa using (hasDerivAt_id x).const_mul (majCoeff m)
      have h1 := ((Real.hasDerivAt_cosh (majCoeff m * x)).comp x hlin).log (Real.cosh_pos _).ne'
      dsimp only [Function.comp_def] at h1
      convert h1 using 1; rw [Real.tanh_eq_sinh_div_cosh]; ring
    have hdg : ∀ x : ℝ, HasDerivAt g (2 * x) x := fun x => by simpa using hasDerivAt_pow 2 x
    have ht_anti : StrictAntiOn (fun x : ℝ => Real.tanh (majCoeff m * x) / x) (Set.Ioi 0) := by
      have hd_tanh : ∀ s : ℝ, HasDerivAt Real.tanh (1 / (Real.cosh s) ^ 2) s := fun s => by
        have h := (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne'
        have heq : Real.sinh / Real.cosh = Real.tanh := funext fun u => (Real.tanh_eq_sinh_div_cosh u).symm
        rw [heq] at h; convert h using 1
        have hcs := Real.cosh_sq_sub_sinh_sq s; rw [sq, sq] at hcs
        field_simp [(Real.cosh_pos s).ne']; linarith
      have hd : ∀ x ∈ Set.Ioi (0 : ℝ),
          HasDerivAt (fun t => Real.tanh (majCoeff m * t) / t)
            ((majCoeff m / (Real.cosh (majCoeff m * x)) ^ 2 * x - Real.tanh (majCoeff m * x)) / x ^ 2) x := by
        intro x hx
        have h1 : HasDerivAt (fun t => Real.tanh (majCoeff m * t)) (majCoeff m / (Real.cosh (majCoeff m * x)) ^ 2) x := by
          have hlin : HasDerivAt (fun t => majCoeff m * t) (majCoeff m) x := by
            simpa using (hasDerivAt_id x).const_mul (majCoeff m)
          have hcomp := (hd_tanh (majCoeff m * x)).comp x hlin
          dsimp only [Function.comp_def] at hcomp
          convert hcomp using 1; ring
        have h2 : HasDerivAt (fun t => Real.tanh (majCoeff m * t) / t)
            ((majCoeff m / (Real.cosh (majCoeff m * x)) ^ 2 * x - Real.tanh (majCoeff m * x) * 1) / x ^ 2) x :=
          h1.fun_div (hasDerivAt_id x) hx.ne'
        simpa only [mul_one] using h2
      apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
      · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioi] at hx
        rw [(hd x hx).deriv]
        refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hx)
        have hu : 0 < majCoeff m * x := mul_pos hbm hx
        have hsh : 2 * (majCoeff m * x) < Real.sinh (2 * (majCoeff m * x)) := by
          have hd_s : ∀ s : ℝ, HasDerivAt (fun t => Real.sinh t - t) (Real.cosh s - 1) s := fun s =>
            (Real.hasDerivAt_sinh s).fun_sub (hasDerivAt_id s)
          have hmono : StrictMonoOn (fun t => Real.sinh t - t) (Set.Ici 0) :=
            strictMonoOn_of_deriv_pos (convex_Ici 0)
              (fun s _ => (hd_s s).continuousAt.continuousWithinAt)
              (fun s hs => by
                rw [interior_Ici] at hs; rw [(hd_s s).deriv]
                have hs' : 0 < s := hs
                have h := cosh_lower_taylor s 2
                simp [Finset.sum_range_succ, Nat.factorial] at h
                nlinarith)
          have h0 := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
            (Set.mem_Ici.mpr (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 2) hu)))
            (mul_pos (by norm_num : (0 : ℝ) < 2) hu)
          simp only [Real.sinh_zero, sub_zero] at h0; linarith
        rw [Real.sinh_two_mul] at hsh
        rw [Real.tanh_eq_sinh_div_cosh]
        have hpos : 0 < (Real.cosh (majCoeff m * x)) ^ 2 := sq_pos_of_pos (Real.cosh_pos _)
        have hrew : majCoeff m / Real.cosh (majCoeff m * x) ^ 2 * x -
            Real.sinh (majCoeff m * x) / Real.cosh (majCoeff m * x) =
            (majCoeff m * x - Real.sinh (majCoeff m * x) * Real.cosh (majCoeff m * x)) /
              Real.cosh (majCoeff m * x) ^ 2 := by
          field_simp [(Real.cosh_pos _).ne']
        rw [hrew]
        exact div_neg_of_neg_of_pos (by linarith) hpos
    have hd_r : ∀ c ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun x => f x / g x)
          ((majCoeff m * Real.tanh (majCoeff m * c) * g c - f c * (2 * c)) / (g c) ^ 2) c := fun c hc =>
      (hdf c).fun_div (hdg c) (sq_pos_of_pos hc).ne'
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · exact fun c hc => (hd_r c hc).continuousAt.continuousWithinAt
    · intro c hc
      rw [interior_Ioi] at hc
      rw [(hd_r c hc).deriv]
      refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (sq_pos_of_pos hc))
      obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f _ (Set.mem_Ioi.mp hc)
        (fun x _ => (hdf x).continuousAt.continuousWithinAt) (fun x _ => hdf x)
        g _ (fun x _ => (hdg x).continuousAt.continuousWithinAt) (fun x _ => hdg x)
      have hf0 : f 0 = 0 := by simp [f]
      have hg0 : g 0 = 0 := by simp [g]
      rw [hf0, hg0, sub_zero, sub_zero] at hratio
      have hanti := ht_anti (Set.mem_Ioi.mpr hξ.1) (Set.mem_Ioi.mpr hc) hξ.2
      rw [div_lt_div_iff₀ hc hξ.1] at hanti
      have hc_pos : 0 < c := hc
      have hξ_pos : 0 < ξ := hξ.1
      have hmul : (majCoeff m * Real.tanh (majCoeff m * c) * g c - f c * (2 * c)) * (2 * ξ) <
          0 * (2 * ξ) := by
        dsimp [g] at hratio ⊢
        have h1 : f c * (2 * c) * (2 * ξ) = 2 * majCoeff m * c ^ 2 * (Real.tanh (majCoeff m * ξ) * c) := by
          linear_combination -2 * c * hratio
        have h2 : majCoeff m * Real.tanh (majCoeff m * c) * c ^ 2 * (2 * ξ) =
            2 * majCoeff m * c ^ 2 * (Real.tanh (majCoeff m * c) * ξ) := by ring
        have hpos : 0 < 2 * majCoeff m * c ^ 2 := by positivity
        nlinarith [h1, h2, hanti, hpos]
      exact lt_of_mul_lt_mul_right hmul (by linarith)
  intro c₁ hc₁ c₂ hc₂ hc
  unfold hm hInf
  have heq : ∀ c : ℝ, (m : ℝ) * Real.log (Real.cosh (c * majCoeff m)) / (c ^ 2 / Real.pi) =
      ((m : ℝ) * Real.pi) * (Real.log (Real.cosh (majCoeff m * c)) / c ^ 2) := fun c => by
    rw [mul_comm c (majCoeff m), div_div_eq_mul_div]; ring
  dsimp only
  rw [heq c₁, heq c₂]
  exact mul_lt_mul_of_pos_left (hcore hc₁ hc₂ hc) (mul_pos hm_pos Real.pi_pos)

/-! ### Part 4: Exact Rational Certification of Crossings and Odd `m ≥ 7` Exclusion -/

lemma majCoeff_1 : majCoeff 1 = 1 := by unfold majCoeff; norm_num
lemma majCoeff_3 : majCoeff 3 = 1 / 2 := by
  have h := majCoeff_add_two (m := 1) ⟨0, rfl⟩; rw [majCoeff_1] at h; norm_num at h; exact h
lemma majCoeff_5 : majCoeff 5 = 3 / 8 := by
  have h := majCoeff_add_two (m := 3) ⟨1, rfl⟩; rw [majCoeff_3] at h; norm_num at h; exact h
lemma majCoeff_7 : majCoeff 7 = 5 / 16 := by
  have h := majCoeff_add_two (m := 5) ⟨2, rfl⟩; rw [majCoeff_5] at h; norm_num at h; exact h
lemma majCoeff_9 : majCoeff 9 = 35 / 128 := by
  have h := majCoeff_add_two (m := 7) ⟨3, rfl⟩; rw [majCoeff_7] at h; norm_num at h; exact h
lemma majCoeff_11 : majCoeff 11 = 63 / 256 := by
  have h := majCoeff_add_two (m := 9) ⟨4, rfl⟩; rw [majCoeff_9] at h; norm_num at h; exact h
lemma majCoeff_13 : majCoeff 13 = 231 / 1024 := by
  have h := majCoeff_add_two (m := 11) ⟨5, rfl⟩; rw [majCoeff_11] at h; norm_num at h; exact h
lemma majCoeff_15 : majCoeff 15 = 429 / 2048 := by
  have h := majCoeff_add_two (m := 13) ⟨6, rfl⟩; rw [majCoeff_13] at h; norm_num at h; exact h
lemma majCoeff_17 : majCoeff 17 = 6435 / 32768 := by
  have h := majCoeff_add_two (m := 15) ⟨7, rfl⟩; rw [majCoeff_15] at h; norm_num at h; exact h
lemma majCoeff_19 : majCoeff 19 = 12155 / 65536 := by
  have h := majCoeff_add_two (m := 17) ⟨8, rfl⟩; rw [majCoeff_17] at h; norm_num at h; exact h
lemma majCoeff_21 : majCoeff 21 = 46189 / 262144 := by
  have h := majCoeff_add_two (m := 19) ⟨9, rfl⟩; rw [majCoeff_19] at h; norm_num at h; exact h
lemma majCoeff_23 : majCoeff 23 = 88179 / 524288 := by
  have h := majCoeff_add_two (m := 21) ⟨10, rfl⟩; rw [majCoeff_21] at h; norm_num at h; exact h

/-- Fast rational upper bound on `log cosh x` via `N = 5` cosh Taylor + `N = 5` log series. -/
private lemma log_cosh_lt_of_rat {x U : ℝ} (hN : x ^ 2 < 11 * 12)
    (hcert : let c_hi := (∑ k ∈ Finset.range 5, x ^ (2 * k) / ((2 * k).factorial : ℝ)) +
        (x ^ 10 / ((10 : ℕ).factorial : ℝ)) / (1 - x ^ 2 / (11 * 12))
      let z := (c_hi - 1) / (c_hi + 1)
      1 ≤ c_hi ∧
      2 * (∑ k ∈ Finset.range 5, z ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) +
        2 * z ^ 11 / (11 * (1 - z ^ 2)) < U) :
    Real.log (Real.cosh x) < U := by
  dsimp only at hcert
  set c_hi := (∑ k ∈ Finset.range 5, x ^ (2 * k) / ((2 * k).factorial : ℝ)) +
    (x ^ 10 / ((10 : ℕ).factorial : ℝ)) / (1 - x ^ 2 / (11 * 12))
  have hc_le : Real.cosh x ≤ c_hi := by
    have h := cosh_upper_taylor (x := x) 5 (by norm_num; linarith)
    dsimp only [c_hi]
    norm_num at h ⊢; exact h
  have hlog_le : Real.log (Real.cosh x) ≤ Real.log c_hi := Real.log_le_log (Real.cosh_pos x) hc_le
  have hlb := (log_bounds_of_ge_one hcert.1 5).2
  norm_num at hlb
  have hc2 := hcert.2
  push_cast at hc2
  linarith

/-- Fast rational lower bound on `log cosh x` via `N = 5` cosh Taylor + `N = 5` log series. -/
private lemma log_cosh_gt_of_rat {x L : ℝ}
    (hcert : let c_lo := ∑ k ∈ Finset.range 5, x ^ (2 * k) / ((2 * k).factorial : ℝ)
      let z := (c_lo - 1) / (c_lo + 1)
      1 ≤ c_lo ∧
      L < 2 * (∑ k ∈ Finset.range 5, z ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))) :
    L < Real.log (Real.cosh x) := by
  dsimp only at hcert
  set c_lo := ∑ k ∈ Finset.range 5, x ^ (2 * k) / ((2 * k).factorial : ℝ)
  have hc_ge : c_lo ≤ Real.cosh x := cosh_lower_taylor x 5
  have hlog_ge : Real.log c_lo ≤ Real.log (Real.cosh x) := Real.log_le_log (by linarith [hcert.1]) hc_ge
  have hlb := (log_bounds_of_ge_one hcert.1 5).1
  linarith [hcert.2]

/-- Golden-ratio crossing `c_{1,3} = 2 arcosh((1 + √5) / 2) = 2 log(φ + √(φ^2 - 1))`. -/
def c13 : ℝ :=
  2 * Real.log ((1 + Real.sqrt 5) / 2 + Real.sqrt (((1 + Real.sqrt 5) / 2) ^ 2 - 1))

lemma cosh_half_c13 : Real.cosh (c13 / 2) = (1 + Real.sqrt 5) / 2 := by
  set φ := (1 + Real.sqrt 5) / 2
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_gt1 : 1 < φ := by
    have : (1 : ℝ) < Real.sqrt 5 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [φ]; linarith
  have hsub_pos : 0 < φ ^ 2 - 1 := by nlinarith
  have harg_pos : 0 < φ + Real.sqrt (φ ^ 2 - 1) := by positivity
  have hinv : (φ + Real.sqrt (φ ^ 2 - 1))⁻¹ = φ - Real.sqrt (φ ^ 2 - 1) := by
    have hmul : (φ + Real.sqrt (φ ^ 2 - 1)) * (φ - Real.sqrt (φ ^ 2 - 1)) = 1 := by
      nlinarith [Real.sq_sqrt hsub_pos.le]
    exact inv_eq_of_mul_eq_one_right hmul
  have hc : c13 / 2 = Real.log (φ + Real.sqrt (φ ^ 2 - 1)) := by unfold c13; ring
  rw [hc, Real.cosh_eq, Real.exp_log harg_pos, Real.exp_neg, Real.exp_log harg_pos, hinv]
  ring

lemma hm_1_eq_hm_3_at_c13 : hm 1 c13 = hm 3 c13 := by
  unfold hm
  rw [majCoeff_1, majCoeff_3, Nat.cast_one, one_mul, mul_one, Nat.cast_ofNat]
  rw [← Real.log_rpow (Real.cosh_pos _), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  congr 1
  have hu : Real.cosh (c13 * (1 / 2)) = (1 + Real.sqrt 5) / 2 := by
    rw [show c13 * (1 / 2) = c13 / 2 by ring]; exact cosh_half_c13
  have h2u : Real.cosh c13 = 2 * (Real.cosh (c13 * (1 / 2))) ^ 2 - 1 := by
    have : c13 = 2 * (c13 * (1 / 2)) := by ring
    conv_lhs => rw [this]
    rw [Real.cosh_two_mul]
    linarith [Real.cosh_sq_sub_sinh_sq (c13 * (1 / 2))]
  rw [h2u, hu]
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpow3 : ((1 + Real.sqrt 5) / 2) ^ 3 = (1 + Real.sqrt 5) / 2 * ((1 + Real.sqrt 5) / 2) ^ 2 := by ring
  rw [hpow3]
  nlinarith [h5]

lemma c13_bounds : (2.1225 : ℝ) < c13 ∧ c13 < (2.1226 : ℝ) := by
  have hφ_lo : (1.618033 : ℝ) < (1 + Real.sqrt 5) / 2 := by
    have : (2.236066 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.236066)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hφ_hi : (1 + Real.sqrt 5) / 2 < (1.618034 : ℝ) := by
    have : Real.sqrt 5 < (2.236068 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.236068)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hcosh_lo : Real.cosh (2.1225 / 2) < (1.618033 : ℝ) := by
    have h := cosh_upper_taylor (x := (2.1225 : ℝ) / 2) 5 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h; linarith
  have hcosh_hi : (1.618034 : ℝ) < Real.cosh (2.1226 / 2) := by
    have h := cosh_lower_taylor ((2.1226 : ℝ) / 2) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h; linarith
  have hc13_nonneg : 0 ≤ c13 / 2 := by
    unfold c13
    have : (1 : ℝ) ≤ (1 + Real.sqrt 5) / 2 + Real.sqrt (((1 + Real.sqrt 5) / 2) ^ 2 - 1) := by
      linarith [Real.sqrt_nonneg (((1 + Real.sqrt 5) / 2) ^ 2 - 1)]
    linarith [Real.log_nonneg this]
  have hmono : StrictMonoOn Real.cosh (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) Real.continuous_cosh.continuousOn
      (fun x hx => by rw [interior_Ici] at hx; rw [(Real.hasDerivAt_cosh x).deriv]; exact Real.sinh_pos_iff.mpr hx)
  have h1 : (2.1225 : ℝ) / 2 < c13 / 2 := by
    by_contra hle; push Not at hle
    have := hmono.monotoneOn hc13_nonneg (by norm_num) hle
    rw [cosh_half_c13] at this; linarith
  have h2 : c13 / 2 < (2.1226 : ℝ) / 2 := by
    by_contra hle; push Not at hle
    have := hmono.monotoneOn (by norm_num) hc13_nonneg hle
    rw [cosh_half_c13] at this; linarith
  exact ⟨by linarith, by linarith⟩

/-- Rational checks at `c = 2.1733`, `2.1734`, `2.1764`, `2.1765`. -/
lemma hm_3_gt_hm_5_at_21733 : hm 5 2.1733 < hm 3 2.1733 := by
  unfold hm; rw [majCoeff_3, majCoeff_5]
  have h3 : (0.501281 : ℝ) < Real.log (Real.cosh (2.1733 * (1 / 2))) := by
    refine log_cosh_gt_of_rat ⟨?_, ?_⟩ <;>
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  have h5 : Real.log (Real.cosh (2.1733 * (3 / 8))) < (0.3007685 : ℝ) := by
    refine log_cosh_lt_of_rat (by norm_num) ⟨?_, ?_⟩ <;>
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  push_cast; linarith

lemma hm_3_lt_hm_5_at_21734 : hm 3 2.1734 < hm 5 2.1734 := by
  unfold hm; rw [majCoeff_3, majCoeff_5]
  have h3 : Real.log (Real.cosh (2.1734 * (1 / 2))) < (0.5013217 : ℝ) := by
    refine log_cosh_lt_of_rat (by norm_num) ⟨?_, ?_⟩ <;>
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  have h5 : (0.3007932 : ℝ) < Real.log (Real.cosh (2.1734 * (3 / 8))) := by
    refine log_cosh_gt_of_rat ⟨?_, ?_⟩ <;>
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  push_cast; linarith

lemma hm_5_gt_hInf_at_21764 : hInf 2.1764 < hm 5 2.1764 := by
  unfold hm hInf; rw [majCoeff_5]
  have h5 : (0.3015495 : ℝ) < Real.log (Real.cosh (2.1764 * (3 / 8))) := by
    refine log_cosh_gt_of_rat ⟨?_, ?_⟩ <;>
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  have hpi := pi_gt_lo
  have hinf : (2.1764 : ℝ) ^ 2 / Real.pi < (1.507746 : ℝ) := by
    rw [div_lt_iff₀ Real.pi_pos]
    have : (2.1764 : ℝ) ^ 2 < 1.507746 * 3.14159265 := by norm_num
    nlinarith
  push_cast; linarith

lemma hm_5_lt_hInf_at_21765 : hm 5 2.1765 < hInf 2.1765 := by
  unfold hm hInf; rw [majCoeff_5]
  have h5 : Real.log (Real.cosh (2.1765 * (3 / 8))) < (0.3015758 : ℝ) := by
    refine log_cosh_lt_of_rat (by norm_num) ⟨?_, ?_⟩ <;>
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  have hpi := pi_lt_hi
  have hinf : (1.507880 : ℝ) < (2.1765 : ℝ) ^ 2 / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    have : (1.507880 : ℝ) * 3.14159266 < (2.1765 : ℝ) ^ 2 := by norm_num
    nlinarith
  push_cast; linarith

/-- Exclusion of all odd `m ≥ 7` at `c_0 = 2.1764`: `h_m(2.1764) < h_∞(2.1764)`. -/
lemma hm_lt_hInf_at_21764_of_ge_seven {m : ℕ} (hm_odd : Odd m) (hm7 : 7 ≤ m) :
    hm m 2.1764 < hInf 2.1764 := by
  set c0 : ℝ := 2.1764
  have hc0_pos : 0 < c0 := by dsimp [c0]; norm_num
  have hinf_lo : (1.507743 : ℝ) < hInf c0 := by
    unfold hInf; rw [lt_div_iff₀ Real.pi_pos]
    have hpi := pi_lt_hi
    have : (1.507743 : ℝ) * 3.14159266 < (2.1764 : ℝ) ^ 2 := by norm_num
    dsimp [c0]; nlinarith
  by_cases hm25 : 25 ≤ m
  · obtain ⟨hA, hB⟩ := wallisW_bounds hm_odd
    set W := wallisW m
    set t : ℝ := 1 / (m : ℝ)
    set κ : ℝ := 2 * c0 ^ 2 / Real.pi
    have hm_pos : (0 : ℝ) < m := by positivity
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_le : t ≤ 1 / 25 := by
      dsimp [t]; rw [div_le_div_iff₀ hm_pos (by norm_num)]
      have : (25 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm25
      linarith
    have hκ_lo : (3.015 : ℝ) < κ := by
      dsimp [κ, c0]; rw [lt_div_iff₀ Real.pi_pos]
      have hpi := pi_lt_hi
      have : (3.015 : ℝ) * 3.14159266 < 2 * (2.1764 : ℝ) ^ 2 := by norm_num
      nlinarith
    have hκ_hi : κ < (3.016 : ℝ) := by
      dsimp [κ, c0]; rw [div_lt_iff₀ Real.pi_pos]
      have hpi := pi_gt_lo
      have : 2 * (2.1764 : ℝ) ^ 2 < (3.016 : ℝ) * 3.14159265 := by norm_num
      nlinarith
    have hB25 : W ≤ 1 + 1 / 50 + 1 / 5000 := by
      have : 1 / (2 * (m : ℝ)) ≤ 1 / 50 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (25 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm25
        linarith
      have : 1 / (8 * (m : ℝ) ^ 2) ≤ 1 / 5000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (25 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm25
        nlinarith
      dsimp [W]; linarith
    have hW_pos : 0 < W := by linarith [hA, show 0 < 1 / (2 * (m : ℝ)) by positivity]
    have hW2 : 1 + t ≤ W ^ 2 := by
      have h1 : 1 + t / 2 ≤ W := by
        have : 1 / (2 * (m : ℝ)) = t / 2 := by dsimp [t]; ring
        linarith
      nlinarith [sq_nonneg t]
    have hcb : (c0 * majCoeff m) ^ 2 = κ * t * W := by
      dsimp [κ, t, W, wallisW]
      field_simp [Real.pi_pos.ne', hm_pos.ne']
    have hpoly := log_cosh_le_poly6 (mul_nonneg hc0_pos.le (majCoeff_pos hm_odd).le)
    have hratio : hm m c0 / hInf c0 ≤ W - (κ / 6) * t * W ^ 2 + (2 * κ ^ 2 / 45) * t ^ 2 * W ^ 3 := by
      have hinf_pos : 0 < hInf c0 := by unfold hInf; positivity
      rw [div_le_iff₀ hinf_pos]
      have hmul := mul_le_mul_of_nonneg_left hpoly hm_pos.le
      have hrhs : (m : ℝ) * ((c0 * majCoeff m) ^ 2 / 2 - (c0 * majCoeff m) ^ 4 / 12 +
          (c0 * majCoeff m) ^ 6 / 45) =
          (W - (κ / 6) * t * W ^ 2 + (2 * κ ^ 2 / 45) * t ^ 2 * W ^ 3) * hInf c0 := by
        have h4 : (c0 * majCoeff m) ^ 4 = (κ * t * W) ^ 2 := by rw [← hcb]; ring
        have h6 : (c0 * majCoeff m) ^ 6 = (κ * t * W) ^ 3 := by rw [← hcb]; ring
        rw [hcb, h4, h6]
        unfold hInf; dsimp [κ, t]
        field_simp [Real.pi_pos.ne', hm_pos.ne']
        ring
      unfold hm; linarith
    have hW_le_t : W ≤ 1 + t / 2 + t ^ 2 / 8 := by
      have h1 : 1 / (2 * (m : ℝ)) = t / 2 := by dsimp [t]; ring
      have h2 : 1 / (8 * (m : ℝ) ^ 2) = t ^ 2 / 8 := by dsimp [t]; ring
      linarith
    have hW3 : W ^ 3 ≤ (1 + 1 / 50 + 1 / 5000 : ℝ) ^ 3 := pow_le_pow_left₀ hW_pos.le hB25 3
    have hκ2 : κ ^ 2 ≤ (3.016 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hκ_hi.le 2
    have hbound : W - (κ / 6) * t * W ^ 2 + (2 * κ ^ 2 / 45) * t ^ 2 * W ^ 3 < 1 := by
      have hterm1 : (3.015 / 6) * t * (1 + t) ≤ (κ / 6) * t * W ^ 2 := by
        have h1 : (3.015 / 6) * t ≤ (κ / 6) * t := by nlinarith
        exact mul_le_mul h1 hW2 (by positivity) (by positivity)
      have hterm2 : (2 * κ ^ 2 / 45) * t ^ 2 * W ^ 3 ≤
          (2 * (3.016 : ℝ) ^ 2 * (1 + 1 / 50 + 1 / 5000 : ℝ) ^ 3 / 45) * t ^ 2 := by
        have : (2 * κ ^ 2 / 45) * W ^ 3 ≤ 2 * (3.016 : ℝ) ^ 2 * (1 + 1 / 50 + 1 / 5000 : ℝ) ^ 3 / 45 := by
          have h1 := mul_le_mul hκ2 hW3 (by positivity) (by positivity)
          linarith
        nlinarith [sq_nonneg t]
      have hquad : (1 / 8 - 3.015 / 6 + 2 * (3.016 : ℝ) ^ 2 * (1 + 1 / 50 + 1 / 5000 : ℝ) ^ 3 / 45) * t ^ 2 <
          (3.015 / 6 - 1 / 2) * t := by
        have hcoeff : (1 / 8 - 3.015 / 6 + 2 * (3.016 : ℝ) ^ 2 * (1 + 1 / 50 + 1 / 5000 : ℝ) ^ 3 / 45 : ℝ) <
            25 * (3.015 / 6 - 1 / 2) := by norm_num
        nlinarith [sq_nonneg t]
      linarith
    have hlt1 : hm m c0 / hInf c0 < 1 := lt_of_le_of_lt hratio hbound
    exact (div_lt_one (by unfold hInf; positivity)).mp hlt1
  · have hcases : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 ∨ m = 17 ∨ m = 19 ∨ m = 21 ∨ m = 23 := by
      rcases hm_odd with ⟨k, rfl⟩; omega
    have hcheck : ∀ (k : ℕ), hm k c0 < 1.507743 → hm k c0 < hInf c0 := fun k hk => lt_trans hk hinf_lo
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply hcheck; unfold hm; rw [majCoeff_7]
      have : Real.log (Real.cosh (2.1764 * (5 / 16))) < 1.507743 / 7 := by
        refine log_cosh_lt_of_rat (by norm_num) ⟨?_, ?_⟩ <;>
        · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
      dsimp [c0]; norm_num at this ⊢; linarith
    · apply hcheck; unfold hm; rw [majCoeff_9]
      have : Real.log (Real.cosh (2.1764 * (35 / 128))) < 1.507743 / 9 := by
        refine log_cosh_lt_of_rat (by norm_num) ⟨?_, ?_⟩ <;>
        · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
      dsimp [c0]; norm_num at this ⊢; linarith
    · apply hcheck; unfold hm; rw [majCoeff_11]
      have : Real.log (Real.cosh (2.1764 * (63 / 256))) < 1.507743 / 11 := by
        refine log_cosh_lt_of_rat (by norm_num) ⟨?_, ?_⟩ <;>
        · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
      dsimp [c0]; norm_num at this ⊢; linarith
    · apply hcheck; unfold hm; rw [majCoeff_13]
      have : Real.log (Real.cosh (2.1764 * (231 / 1024))) < 1.507743 / 13 := by
        refine log_cosh_lt_of_rat (by norm_num) ⟨?_, ?_⟩ <;>
        · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
      dsimp [c0]; norm_num at this ⊢; linarith
    · apply hcheck; unfold hm; rw [majCoeff_15]
      have : Real.log (Real.cosh (2.1764 * (429 / 2048))) < 1.507743 / 15 := by
        refine log_cosh_lt_of_rat (by norm_num) ⟨?_, ?_⟩ <;>
        · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
      dsimp [c0]; norm_num at this ⊢; linarith
    · apply hcheck; unfold hm; rw [majCoeff_17]
      have : Real.log (Real.cosh (2.1764 * (6435 / 32768))) < 1.507743 / 17 := by
        refine log_cosh_lt_of_rat (by norm_num) ⟨?_, ?_⟩ <;>
        · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
      dsimp [c0]; norm_num at this ⊢; linarith
    · apply hcheck; unfold hm; rw [majCoeff_19]
      have : Real.log (Real.cosh (2.1764 * (12155 / 65536))) < 1.507743 / 19 := by
        refine log_cosh_lt_of_rat (by norm_num) ⟨?_, ?_⟩ <;>
        · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
      dsimp [c0]; norm_num at this ⊢; linarith
    · apply hcheck; unfold hm; rw [majCoeff_21]
      have : Real.log (Real.cosh (2.1764 * (46189 / 262144))) < 1.507743 / 21 := by
        refine log_cosh_lt_of_rat (by norm_num) ⟨?_, ?_⟩ <;>
        · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
      dsimp [c0]; norm_num at this ⊢; linarith
    · apply hcheck; unfold hm; rw [majCoeff_23]
      have : Real.log (Real.cosh (2.1764 * (88179 / 524288))) < 1.507743 / 23 := by
        refine log_cosh_lt_of_rat (by norm_num) ⟨?_, ?_⟩ <;>
        · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
      dsimp [c0]; norm_num at this ⊢; linarith

/-- Strict suboptimality of every odd `m ≥ 7` for EVERY `c > 0`. -/
lemma hm_lt_max_h5_hInf {m : ℕ} (hm_odd : Odd m) (hm7 : 7 ≤ m) {c : ℝ} (hc : 0 < c) :
    hm m c < max (hm 5 c) (hInf c) := by
  have hm_pos : ∀ k : ℕ, Odd k → ∀ x : ℝ, 0 < x → 0 < hm k x := by
    intro k hk x hx; unfold hm
    have hk_pos : (0 : ℝ) < k := by rcases hk with ⟨r, rfl⟩; positivity
    have hlc : 0 < Real.log (Real.cosh (x * majCoeff k)) := by
      refine Real.log_pos ?_
      have h := cosh_lower_taylor (x * majCoeff k) 2
      simp [Finset.sum_range_succ, Nat.factorial] at h
      nlinarith [mul_pos hx (majCoeff_pos hk)]
    exact mul_pos hk_pos hlc
  have h5_pos : 0 < hm 5 c := hm_pos 5 ⟨2, rfl⟩ c hc
  have hinf_pos : 0 < hInf c := by unfold hInf; positivity
  have hinf_c0 : 0 < hInf 2.1764 := by unfold hInf; positivity
  have hm_c0 : hm m 2.1764 < hInf 2.1764 := hm_lt_hInf_at_21764_of_ge_seven hm_odd hm7
  have h5_gt_c0 : hInf 2.1764 < hm 5 2.1764 := hm_5_gt_hInf_at_21764
  rcases le_total c 2.1764 with hle | hge
  · have h5m_c0 : 1 < hm 5 2.1764 / hm m 2.1764 :=
      (one_lt_div (hm_pos m hm_odd 2.1764 (by norm_num))).mpr (lt_trans hm_c0 h5_gt_c0)
    have h5m_c : 1 < hm 5 c / hm m c := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact h5m_c0
      · exact lt_trans h5m_c0 (strictAntiOn_hm_div_hm ⟨2, rfl⟩ hm_odd (by omega) hc (by norm_num) hlt)
    have hlt' : hm m c < hm 5 c := (one_lt_div (hm_pos m hm_odd c hc)).mp h5m_c
    exact lt_of_lt_of_le hlt' (le_max_left _ _)
  · have hc0_lt : hm m 2.1764 / hInf 2.1764 < 1 := (div_lt_one hinf_c0).mpr hm_c0
    have hratio : hm m c / hInf c < 1 := by
      rcases eq_or_lt_of_le hge with rfl | hlt
      · exact hc0_lt
      · exact lt_trans (strictAntiOn_hm_div_hInf hm_odd (by norm_num) hc hlt) hc0_lt
    exact lt_of_lt_of_le ((div_lt_one hinf_pos).mp hratio) (le_max_right _ _)

/-! ### Part 5: Theorem 2 (`thm:majority-phases`) Full Statement -/

/-- **Theorem 2 (`thm:majority-phases`)**: Complete odd-majority phase diagram and finite-`q` transitions. -/
theorem thm_majority_phases :
    (∀ c : ℝ, 0 < c →
      sSup {v : ℝ | ∃ m : ℕ, Odd m ∧ v = hm m c} =
        max (hm 1 c) (max (hm 3 c) (max (hm 5 c) (hInf c))) ∧
      ∀ m : ℕ, Odd m → 7 ≤ m → hm m c < max (hm 5 c) (hInf c)) ∧
    (∃ c35 c5inf : ℝ,
      (2.1225 < c13 ∧ c13 < 2.1226) ∧
      (2.1733 < c35 ∧ c35 < 2.1734) ∧
      (2.1764 < c5inf ∧ c5inf < 2.1765) ∧
      c13 < c35 ∧ c35 < c5inf ∧
      (∀ c > 0, hm 1 c = hm 3 c ↔ c = c13) ∧
      (∀ c > 0, hm 3 c = hm 5 c ↔ c = c35) ∧
      (∀ c > 0, hm 5 c = hInf c ↔ c = c5inf) ∧
      (∀ c : ℝ, 0 < c → c < c13 →
        ∃ q0 : ℝ, ∀ q ≥ q0, ∀ m : ℕ, Odd m → m ≠ 1 →
          symQStab (indicatorOfSign (majSign m)) (c / q) q <
            symQStab (indicatorOfSign (majSign 1)) (c / q) q) ∧
      (∀ c : ℝ, c13 < c → c < c35 →
        ∃ q0 : ℝ, ∀ q ≥ q0, ∀ m : ℕ, Odd m → m ≠ 3 →
          symQStab (indicatorOfSign (majSign m)) (c / q) q <
            symQStab (indicatorOfSign (majSign 3)) (c / q) q) ∧
      (∀ c : ℝ, c35 < c → c < c5inf →
        ∃ q0 : ℝ, ∀ q ≥ q0, ∀ m : ℕ, Odd m → m ≠ 5 →
          symQStab (indicatorOfSign (majSign m)) (c / q) q <
            symQStab (indicatorOfSign (majSign 5)) (c / q) q) ∧
      (∀ c : ℝ, c5inf < c → ∀ m_seq : ℕ → ℕ, (∀ n, Odd (m_seq n)) →
        (Filter.Tendsto (fun n : ℕ => Real.log (Zq (majSign (m_seq n)) c (n + max 2 (2 * c))))
          Filter.atTop (nhds (hInf c)) ↔
          Filter.Tendsto m_seq Filter.atTop Filter.atTop))) := by
  have hm_pos : ∀ k : ℕ, Odd k → ∀ x : ℝ, 0 < x → 0 < hm k x := by
    intro k hk x hx; unfold hm
    have hk_pos : (0 : ℝ) < k := by rcases hk with ⟨r, rfl⟩; positivity
    have hlc : 0 < Real.log (Real.cosh (x * majCoeff k)) := by
      refine Real.log_pos ?_
      have h := cosh_lower_taylor (x * majCoeff k) 2
      simp [Finset.sum_range_succ, Nat.factorial] at h
      nlinarith [mul_pos hx (majCoeff_pos hk)]
    exact mul_pos hk_pos hlc
  have hpart1 : ∀ c : ℝ, 0 < c →
      sSup {v : ℝ | ∃ m : ℕ, Odd m ∧ v = hm m c} =
        max (hm 1 c) (max (hm 3 c) (max (hm 5 c) (hInf c))) ∧
      ∀ m : ℕ, Odd m → 7 ≤ m → hm m c < max (hm 5 c) (hInf c) := by
    intro c hc
    refine ⟨?_, fun m hm7_odd hm7 => hm_lt_max_h5_hInf hm7_odd hm7 hc⟩
    set S := {v : ℝ | ∃ m : ℕ, Odd m ∧ v = hm m c}
    set M := max (hm 1 c) (max (hm 3 c) (max (hm 5 c) (hInf c)))
    have hne : S.Nonempty := ⟨hm 1 c, 1, ⟨0, rfl⟩, rfl⟩
    have hub : ∀ v ∈ S, v ≤ M := by
      rintro v ⟨m, hm_odd, rfl⟩
      by_cases hm7 : 7 ≤ m
      · exact le_trans (le_of_lt (hm_lt_max_h5_hInf hm_odd hm7 hc))
          (le_trans (le_max_right _ _) (le_max_right _ _))
      · have h135 : m = 1 ∨ m = 3 ∨ m = 5 := by rcases hm_odd with ⟨k, rfl⟩; omega
        rcases h135 with rfl | rfl | rfl
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hle : sSup S ≤ M := csSup_le hne hub
    have hge : M ≤ sSup S := by
      have hbdd : BddAbove S := ⟨M, hub⟩
      have h1 : hm 1 c ≤ sSup S := le_csSup hbdd ⟨1, ⟨0, rfl⟩, rfl⟩
      have h3 : hm 3 c ≤ sSup S := le_csSup hbdd ⟨3, ⟨1, rfl⟩, rfl⟩
      have h5 : hm 5 c ≤ sSup S := le_csSup hbdd ⟨5, ⟨2, rfl⟩, rfl⟩
      have hinf : hInf c ≤ sSup S :=
        le_of_tendsto (tendsto_hm_hInf c) (Filter.Eventually.of_forall fun k =>
          le_csSup hbdd ⟨2 * k + 1, ⟨k, rfl⟩, rfl⟩)
      exact max_le h1 (max_le h3 (max_le h5 hinf))
    exact le_antisymm hle hge
  have hcont_hm : ∀ m : ℕ, Continuous (hm m) := fun m =>
    continuous_const.mul ((Real.continuous_cosh.comp (continuous_id.mul continuous_const)).log
      (fun x => (Real.cosh_pos _).ne'))
  have hex_c35 : ∃ c35 ∈ Set.Ioo (2.1733 : ℝ) 2.1734, hm 3 c35 = hm 5 c35 := by
    have hcont : ContinuousOn (fun c => hm 3 c - hm 5 c) (Set.Icc 2.1733 2.1734) :=
      ((hcont_hm 3).sub (hcont_hm 5)).continuousOn
    have h0 : (0 : ℝ) ∈ Set.Icc (hm 3 2.1734 - hm 5 2.1734) (hm 3 2.1733 - hm 5 2.1733) :=
      ⟨by linarith [hm_3_lt_hm_5_at_21734], by linarith [hm_3_gt_hm_5_at_21733]⟩
    obtain ⟨c35, hc35, hval⟩ := intermediate_value_Icc' (by norm_num : (2.1733 : ℝ) ≤ 2.1734) hcont h0
    have hlt1 : 2.1733 < c35 := by
      rcases eq_or_lt_of_le hc35.1 with rfl | h
      · exfalso; linarith [hm_3_gt_hm_5_at_21733]
      · exact h
    have hlt2 : c35 < 2.1734 := by
      rcases eq_or_lt_of_le hc35.2 with rfl | h
      · exfalso; linarith [hm_3_lt_hm_5_at_21734]
      · exact h
    exact ⟨c35, ⟨hlt1, hlt2⟩, sub_eq_zero.mp hval⟩
  have hex_c5inf : ∃ c5inf ∈ Set.Ioo (2.1764 : ℝ) 2.1765, hm 5 c5inf = hInf c5inf := by
    have hcont : ContinuousOn (fun c => hm 5 c - hInf c) (Set.Icc 2.1764 2.1765) :=
      ((hcont_hm 5).sub ((continuous_pow 2).div_const Real.pi)).continuousOn
    have h0 : (0 : ℝ) ∈ Set.Icc (hm 5 2.1765 - hInf 2.1765) (hm 5 2.1764 - hInf 2.1764) :=
      ⟨by linarith [hm_5_lt_hInf_at_21765], by linarith [hm_5_gt_hInf_at_21764]⟩
    obtain ⟨c5inf, hc5inf, hval⟩ := intermediate_value_Icc' (by norm_num : (2.1764 : ℝ) ≤ 2.1765) hcont h0
    have hlt1 : 2.1764 < c5inf := by
      rcases eq_or_lt_of_le hc5inf.1 with rfl | h
      · exfalso; linarith [hm_5_gt_hInf_at_21764]
      · exact h
    have hlt2 : c5inf < 2.1765 := by
      rcases eq_or_lt_of_le hc5inf.2 with rfl | h
      · exfalso; linarith [hm_5_lt_hInf_at_21765]
      · exact h
    exact ⟨c5inf, ⟨hlt1, hlt2⟩, sub_eq_zero.mp hval⟩
  rcases hex_c35 with ⟨c35, hc35, h35_eq⟩
  rcases hex_c5inf with ⟨c5inf, hc5inf, h5inf_eq⟩
  have hc13 := c13_bounds
  have hc13_pos : 0 < c13 := by linarith
  have hc35_pos : 0 < c35 := by linarith [hc35.1]
  have hc5inf_pos : 0 < c5inf := by linarith [hc5inf.1]
  have huniq13 : ∀ c > 0, hm 1 c = hm 3 c ↔ c = c13 := by
    intro c hc; constructor
    · intro heq; by_contra hne
      have h1 : hm 1 c / hm 3 c = 1 := (div_eq_one_iff_eq (hm_pos 3 ⟨1, rfl⟩ c hc).ne').mpr heq
      have h2 : hm 1 c13 / hm 3 c13 = 1 := (div_eq_one_iff_eq (hm_pos 3 ⟨1, rfl⟩ c13 hc13_pos).ne').mpr hm_1_eq_hm_3_at_c13
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hst : hm 1 c13 / hm 3 c13 < hm 1 c / hm 3 c :=
          strictAntiOn_hm_div_hm ⟨0, rfl⟩ ⟨1, rfl⟩ (by norm_num) hc hc13_pos hlt
        linarith
      · have hst : hm 1 c / hm 3 c < hm 1 c13 / hm 3 c13 :=
          strictAntiOn_hm_div_hm ⟨0, rfl⟩ ⟨1, rfl⟩ (by norm_num) hc13_pos hc hgt
        linarith
    · rintro rfl; exact hm_1_eq_hm_3_at_c13
  have huniq35 : ∀ c > 0, hm 3 c = hm 5 c ↔ c = c35 := by
    intro c hc; constructor
    · intro heq; by_contra hne
      have h1 : hm 3 c / hm 5 c = 1 := (div_eq_one_iff_eq (hm_pos 5 ⟨2, rfl⟩ c hc).ne').mpr heq
      have h2 : hm 3 c35 / hm 5 c35 = 1 := (div_eq_one_iff_eq (hm_pos 5 ⟨2, rfl⟩ c35 hc35_pos).ne').mpr h35_eq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hst : hm 3 c35 / hm 5 c35 < hm 3 c / hm 5 c :=
          strictAntiOn_hm_div_hm ⟨1, rfl⟩ ⟨2, rfl⟩ (by norm_num) hc hc35_pos hlt
        linarith
      · have hst : hm 3 c / hm 5 c < hm 3 c35 / hm 5 c35 :=
          strictAntiOn_hm_div_hm ⟨1, rfl⟩ ⟨2, rfl⟩ (by norm_num) hc35_pos hc hgt
        linarith
    · rintro rfl; exact h35_eq
  have huniq5inf : ∀ c > 0, hm 5 c = hInf c ↔ c = c5inf := by
    intro c hc; constructor
    · intro heq; by_contra hne
      have h1 : hm 5 c / hInf c = 1 := (div_eq_one_iff_eq (by unfold hInf; positivity)).mpr heq
      have h2 : hm 5 c5inf / hInf c5inf = 1 := (div_eq_one_iff_eq (by unfold hInf; positivity)).mpr h5inf_eq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hst : hm 5 c5inf / hInf c5inf < hm 5 c / hInf c :=
          strictAntiOn_hm_div_hInf ⟨2, rfl⟩ hc hc5inf_pos hlt
        linarith
      · have hst : hm 5 c / hInf c < hm 5 c5inf / hInf c5inf :=
          strictAntiOn_hm_div_hInf ⟨2, rfl⟩ hc5inf_pos hc hgt
        linarith
    · rintro rfl; exact h5inf_eq
  have hZq_approx : ∀ c : ℝ, 0 < c → ∃ K : ℝ, 0 < K ∧
      ∀ (m : ℕ) (_ : Odd m) (q : ℝ), max 2 (2 * c) ≤ q →
        |Zq (majSign m) c q - Real.exp (hm m c)| ≤ K / q := by
    intro c hc
    obtain ⟨C, hC_pos, hExp⟩ := thm_expansion c hc
    let M4 := expMomentBound 4 c
    have hM4_pos : 0 < M4 := expMomentBound_pos (by norm_num) hc.le
    refine ⟨C + M4, by positivity, fun m hm_odd q hq => ?_⟩
    have hm_pos_nat : 0 < m := by rcases hm_odd with ⟨r, rfl⟩; omega
    have hq2 : 2 ≤ q := le_trans (le_max_left _ _) hq
    have hq_pos : 0 < q := by linarith
    have hexp_m := (hExp m hm_pos_nat (majSign m) (isBalancedSign_majSign hm_odd) c q hc le_rfl hq).1
    rw [expect_cosh_linPart_majSign hm_odd c] at hexp_m
    have hL2 : |expect (fun x => (linPart (majSign m) c x) ^ 2 * Real.cosh (linPart (majSign m) c x))| ≤
        2 * M4 := by
      have hpt : ∀ x, |(linPart (majSign m) c x) ^ 2 * Real.cosh (linPart (majSign m) c x)| ≤
          2 * Real.exp (4 * |linPart (majSign m) c x|) := by
        intro x
        set u := linPart (majSign m) c x
        rw [abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_pos (Real.cosh_pos u)]
        have hcosh : Real.cosh u ≤ Real.exp |u| := by
          rw [Real.cosh_eq]
          linarith [Real.exp_le_exp.mpr (le_abs_self u), Real.exp_le_exp.mpr (neg_le_abs u)]
        have hu2 : u ^ 2 ≤ 2 * Real.exp |u| := by
          have h := Real.pow_div_factorial_le_exp |u| (abs_nonneg u) 2
          norm_num [Nat.factorial] at h; linarith
        have hexp2 : Real.exp (2 * |u|) ≤ Real.exp (4 * |u|) :=
          Real.exp_le_exp.mpr (by linarith [abs_nonneg u])
        calc u ^ 2 * Real.cosh u ≤ (2 * Real.exp |u|) * Real.exp |u| :=
              mul_le_mul hu2 hcosh (Real.cosh_pos u).le (by positivity)
          _ = 2 * Real.exp (2 * |u|) := by
              rw [show 2 * |u| = |u| + |u| by ring, Real.exp_add]; ring
          _ ≤ 2 * Real.exp (4 * |u|) := by linarith
      calc
        |expect (fun x => (linPart (majSign m) c x) ^ 2 * Real.cosh (linPart (majSign m) c x))|
          ≤ expect (fun x => |(linPart (majSign m) c x) ^ 2 * Real.cosh (linPart (majSign m) c x)|) :=
            abs_expect_le _
        _ ≤ expect (fun x => 2 * Real.exp (4 * |linPart (majSign m) c x|)) := expect_mono hpt
        _ = 2 * expect (fun x => Real.exp (4 * |linPart (majSign m) c x|)) := expect_mul_left _ _
        _ ≤ 2 * M4 := mul_le_mul_of_nonneg_left
            (expect_exp_abs_le (by norm_num) hc.le le_rfl (fun p hp => lpNorm_L_le (isBalancedSign_majSign hm_odd) hc.le hp))
            (by norm_num)
    have hCq : C / q ^ 2 ≤ C / q := div_le_div_of_nonneg_left hC_pos.le hq_pos (by nlinarith)
    have htri := abs_add_le
      (Zq (majSign m) c q - (Real.exp (hm m c) - 1 / (2 * q) *
        expect (fun x => (linPart (majSign m) c x) ^ 2 * Real.cosh (linPart (majSign m) c x))))
      (-(1 / (2 * q) * expect (fun x => (linPart (majSign m) c x) ^ 2 * Real.cosh (linPart (majSign m) c x))))
    have hident : Zq (majSign m) c q - Real.exp (hm m c) =
        (Zq (majSign m) c q - (Real.exp (hm m c) - 1 / (2 * q) *
          expect (fun x => (linPart (majSign m) c x) ^ 2 * Real.cosh (linPart (majSign m) c x)))) +
        (-(1 / (2 * q) * expect (fun x => (linPart (majSign m) c x) ^ 2 * Real.cosh (linPart (majSign m) c x)))) := by
      ring
    rw [hident]
    rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * q))] at htri
    have hterm : 1 / (2 * q) * |expect (fun x => (linPart (majSign m) c x) ^ 2 * Real.cosh (linPart (majSign m) c x))| ≤
        M4 / q := by
      calc 1 / (2 * q) * |expect (fun x => (linPart (majSign m) c x) ^ 2 * Real.cosh (linPart (majSign m) c x))|
          ≤ 1 / (2 * q) * (2 * M4) := mul_le_mul_of_nonneg_left hL2 (by positivity)
        _ = M4 / q := by ring
    have hsum : C / q + M4 / q = (C + M4) / q := by ring
    linarith
  have hphase_opt : ∀ (m_star : ℕ) (_ : Odd m_star) (c : ℝ) (_ : 0 < c) (δ : ℝ) (_ : 0 < δ),
      (∀ m : ℕ, Odd m → m ≠ m_star → hm m c ≤ hm m_star c - δ) →
      ∃ q0 : ℝ, ∀ q ≥ q0, ∀ m : ℕ, Odd m → m ≠ m_star →
        symQStab (indicatorOfSign (majSign m)) (c / q) q <
          symQStab (indicatorOfSign (majSign m_star)) (c / q) q := by
    intro m_star hm_star c hc δ hδ hgap
    obtain ⟨K, hK_pos, hZq⟩ := hZq_approx c hc
    let gap_exp : ℝ := Real.exp (hm m_star c) - Real.exp (hm m_star c - δ)
    have hgap_exp_pos : 0 < gap_exp := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    refine ⟨max (max 2 (2 * c)) (2 * K / gap_exp + 1), fun q hq m hm_odd hne => ?_⟩
    have hq_exp : max 2 (2 * c) ≤ q := le_trans (le_max_left _ _) hq
    have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hq_exp)
    have hcq : |c / q| ≤ 1 := by
      rw [abs_of_pos (div_pos hc hq_pos), div_le_one hq_pos]
      linarith [le_trans (le_max_right 2 (2 * c)) hq_exp]
    have hZ_lt : Zq (majSign m) c q < Zq (majSign m_star) c q := by
      have h1 := hZq m hm_odd q hq_exp
      have h2 := hZq m_star hm_star q hq_exp
      have h3 : Real.exp (hm m c) ≤ Real.exp (hm m_star c - δ) :=
        Real.exp_le_exp.mpr (hgap m hm_odd hne)
      have h2Kq : 2 * K / q < gap_exp := by
        rw [div_lt_iff₀ hq_pos]
        have hq_big : 2 * K / gap_exp + 1 ≤ q := le_trans (le_max_right _ _) hq
        have := mul_le_mul_of_nonneg_left hq_big hgap_exp_pos.le
        rw [mul_add, mul_div_cancel₀ _ hgap_exp_pos.ne', mul_one] at this
        linarith
      rw [abs_le] at h1 h2
      have hdiv2 : K / q + K / q = 2 * K / q := by ring
      dsimp [gap_exp] at h2Kq
      linarith
    have heq1 := two_rpow_mul_symQStab_eq_Zq (isBalancedIndicator_of_sign (isBalancedSign_majSign hm_odd)) hq_pos hcq
    have heq2 := two_rpow_mul_symQStab_eq_Zq (isBalancedIndicator_of_sign (isBalancedSign_majSign hm_star)) hq_pos hcq
    have hinv1 : signOfIndicator (indicatorOfSign (majSign m)) = majSign m := by
      funext x; unfold signOfIndicator indicatorOfSign; ring
    have hinv2 : signOfIndicator (indicatorOfSign (majSign m_star)) = majSign m_star := by
      funext x; unfold signOfIndicator indicatorOfSign; ring
    rw [hinv1] at heq1; rw [hinv2] at heq2
    rw [← heq1, ← heq2] at hZ_lt
    exact lt_of_mul_lt_mul_left hZ_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
  have h1_gt_3 : ∀ c : ℝ, 0 < c → c < c13 → hm 3 c < hm 1 c := by
    intro c hc hlt
    have h1 : hm 1 c13 / hm 3 c13 < hm 1 c / hm 3 c :=
      strictAntiOn_hm_div_hm (m := 1) (j := 3) ⟨0, rfl⟩ ⟨1, rfl⟩ (by norm_num) hc hc13_pos hlt
    rw [(div_eq_one_iff_eq (hm_pos 3 ⟨1, rfl⟩ c13 hc13_pos).ne').mpr hm_1_eq_hm_3_at_c13] at h1
    exact (one_lt_div (hm_pos 3 ⟨1, rfl⟩ c hc)).mp h1
  have h3_gt_1 : ∀ c : ℝ, c13 < c → hm 1 c < hm 3 c := by
    intro c hgt
    have hc : 0 < c := by linarith
    have h1 : hm 1 c / hm 3 c < hm 1 c13 / hm 3 c13 :=
      strictAntiOn_hm_div_hm (m := 1) (j := 3) ⟨0, rfl⟩ ⟨1, rfl⟩ (by norm_num) hc13_pos hc hgt
    rw [(div_eq_one_iff_eq (hm_pos 3 ⟨1, rfl⟩ c13 hc13_pos).ne').mpr hm_1_eq_hm_3_at_c13] at h1
    exact (div_lt_one (hm_pos 3 ⟨1, rfl⟩ c hc)).mp h1
  have h3_gt_5 : ∀ c : ℝ, 0 < c → c < c35 → hm 5 c < hm 3 c := by
    intro c hc hlt
    have h1 := strictAntiOn_hm_div_hm (m := 3) (j := 5) ⟨1, rfl⟩ ⟨2, rfl⟩ (by norm_num) hc hc35_pos hlt
    dsimp only at h1
    rw [(div_eq_one_iff_eq (hm_pos 5 ⟨2, rfl⟩ c35 hc35_pos).ne').mpr h35_eq] at h1
    exact (one_lt_div (hm_pos 5 ⟨2, rfl⟩ c hc)).mp h1
  have h5_gt_3 : ∀ c : ℝ, c35 < c → hm 3 c < hm 5 c := by
    intro c hgt
    have hc : 0 < c := by linarith
    have h1 := strictAntiOn_hm_div_hm (m := 3) (j := 5) ⟨1, rfl⟩ ⟨2, rfl⟩ (by norm_num) hc35_pos hc hgt
    dsimp only at h1
    rw [(div_eq_one_iff_eq (hm_pos 5 ⟨2, rfl⟩ c35 hc35_pos).ne').mpr h35_eq] at h1
    exact (div_lt_one (hm_pos 5 ⟨2, rfl⟩ c hc)).mp h1
  have h5_gt_inf : ∀ c : ℝ, 0 < c → c < c5inf → hInf c < hm 5 c := by
    intro c hc hlt
    have h1 := strictAntiOn_hm_div_hInf (m := 5) ⟨2, rfl⟩ hc hc5inf_pos hlt
    dsimp only at h1
    rw [(div_eq_one_iff_eq (by unfold hInf; positivity)).mpr h5inf_eq] at h1
    exact (one_lt_div (by unfold hInf; positivity)).mp h1
  have hinf_gt_5 : ∀ c : ℝ, c5inf < c → hm 5 c < hInf c := by
    intro c hgt
    have hc : 0 < c := by linarith
    have h1 := strictAntiOn_hm_div_hInf (m := 5) ⟨2, rfl⟩ hc5inf_pos hc hgt
    dsimp only at h1
    rw [(div_eq_one_iff_eq (by unfold hInf; positivity)).mpr h5inf_eq] at h1
    exact (div_lt_one (by unfold hInf; positivity)).mp h1
  have hc13_lt_c35 : c13 < c35 := by linarith [hc13.2, hc35.1]
  have hc35_lt_c5inf : c35 < c5inf := by linarith [hc35.2, hc5inf.1]
  refine ⟨hpart1, c35, c5inf, hc13, hc35, hc5inf, hc13_lt_c35, hc35_lt_c5inf,
    huniq13, huniq35, huniq5inf, ?_, ?_, ?_, ?_⟩
  · intro c hc hlt
    have h3 : hm 3 c < hm 1 c := h1_gt_3 c hc hlt
    have h5 : hm 5 c < hm 3 c := h3_gt_5 c hc (by linarith)
    have hinf : hInf c < hm 5 c := h5_gt_inf c hc (by linarith)
    refine hphase_opt 1 ⟨0, rfl⟩ c hc (hm 1 c - hm 3 c) (by linarith) fun m hm_odd hne => ?_
    by_cases hm7 : 7 ≤ m
    · have := hm_lt_max_h5_hInf hm_odd hm7 hc
      rw [max_eq_left (le_of_lt hinf)] at this; linarith
    · have : m = 3 ∨ m = 5 := by rcases hm_odd with ⟨k, rfl⟩; omega
      rcases this with rfl | rfl <;> linarith
  · intro c hgt hlt
    have hc : 0 < c := by linarith
    have h1 : hm 1 c < hm 3 c := h3_gt_1 c hgt
    have h5 : hm 5 c < hm 3 c := h3_gt_5 c hc hlt
    have hinf : hInf c < hm 5 c := h5_gt_inf c hc (by linarith)
    let δ := min (hm 3 c - hm 1 c) (hm 3 c - hm 5 c)
    refine hphase_opt 3 ⟨1, rfl⟩ c hc δ (lt_min (by linarith) (by linarith)) fun m hm_odd hne => ?_
    by_cases hm7 : 7 ≤ m
    · have := hm_lt_max_h5_hInf hm_odd hm7 hc
      rw [max_eq_left (le_of_lt hinf)] at this
      have : δ ≤ hm 3 c - hm 5 c := min_le_right _ _
      linarith
    · have : m = 1 ∨ m = 5 := by rcases hm_odd with ⟨k, rfl⟩; omega
      rcases this with rfl | rfl
      · linarith [min_le_left (hm 3 c - hm 1 c) (hm 3 c - hm 5 c)]
      · linarith [min_le_right (hm 3 c - hm 1 c) (hm 3 c - hm 5 c)]
  · intro c hgt hlt
    have hc : 0 < c := by linarith
    have h3 : hm 3 c < hm 5 c := h5_gt_3 c hgt
    have h1 : hm 1 c < hm 3 c := h3_gt_1 c (by linarith)
    have hinf : hInf c < hm 5 c := h5_gt_inf c hc hlt
    have htail_sep : ∃ δ' > 0, ∀ m : ℕ, Odd m → m ≠ 5 → hm m c ≤ hm 5 c - δ' := by
      have hev : ∀ᶠ k : ℕ in Filter.atTop, hm (2 * k + 1) c < (hm 5 c + hInf c) / 2 :=
        (tendsto_hm_hInf c).eventually (gt_mem_nhds (by linarith))
      rw [Filter.eventually_atTop] at hev
      rcases hev with ⟨K0, hK0⟩
      let Sfin : Finset ℕ := (Finset.range (2 * K0 + 1)).filter (fun m => Odd m ∧ m ≠ 5)
      let gaps : Finset ℝ := insert ((hm 5 c - hInf c) / 2) (Sfin.image (fun m => hm 5 c - hm m c))
      have hne_gaps : gaps.Nonempty := Finset.insert_nonempty _ _
      let δ' := gaps.min' hne_gaps
      have hδ'_pos : 0 < δ' := by
        rw [Finset.lt_min'_iff]
        intro g hg
        rw [Finset.mem_insert] at hg
        rcases hg with rfl | hg
        · linarith
        · rw [Finset.mem_image] at hg
          rcases hg with ⟨m, hm_mem, rfl⟩
          simp only [Sfin, Finset.mem_filter, Finset.mem_range] at hm_mem
          by_cases hm7 : 7 ≤ m
          · have := hm_lt_max_h5_hInf hm_mem.2.1 hm7 hc
            rw [max_eq_left (le_of_lt hinf)] at this; linarith
          · have : m = 1 ∨ m = 3 := by rcases hm_mem.2.1 with ⟨r, rfl⟩; omega
            rcases this with rfl | rfl <;> linarith
      refine ⟨δ', hδ'_pos, fun m hm_odd hne => ?_⟩
      by_cases hsmall : m < 2 * K0 + 1
      · have hmem : hm 5 c - hm m c ∈ gaps :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m, by simp [Sfin, hsmall, hm_odd, hne], rfl⟩)
        have hle := Finset.min'_le gaps _ hmem
        linarith
      · rcases hm_odd with ⟨k, rfl⟩
        have hk : K0 ≤ k := by omega
        have hlt' := hK0 k hk
        have hle := Finset.min'_le gaps _ (Finset.mem_insert_self _ _)
        linarith
    rcases htail_sep with ⟨δ', hδ'_pos, hgap'⟩
    exact hphase_opt 5 ⟨2, rfl⟩ c hc δ' hδ'_pos hgap'
  · intro c hgt m_seq hm_seq
    have hc : 0 < c := by linarith
    have hinf_gt5 : hm 5 c < hInf c := hinf_gt_5 c hgt
    have h5_gt3 : hm 3 c < hm 5 c := h5_gt_3 c (by linarith)
    have h3_gt1 : hm 1 c < hm 3 c := h3_gt_1 c (by linarith)
    obtain ⟨K, hK_pos, hZq⟩ := hZq_approx c hc
    have hq_ge : ∀ n : ℕ, max 2 (2 * c) ≤ (n : ℝ) + max 2 (2 * c) := fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiff_tend : Filter.Tendsto (fun n : ℕ =>
        Zq (majSign (m_seq n)) c ((n : ℝ) + max 2 (2 * c)) - Real.exp (hm (m_seq n) c))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ => K / ((n : ℝ) + max 2 (2 * c))) (fun n => ?_) ?_
      · exact hZq (m_seq n) (hm_seq n) ((n : ℝ) + max 2 (2 * c)) (hq_ge n)
      · refine tendsto_const_nhds.div_atTop ?_
        exact Filter.tendsto_atTop_mono (fun n => by linarith [le_max_left (2 : ℝ) (2 * c)])
          tendsto_natCast_atTop_atTop
    constructor
    · intro htend
      rw [Filter.tendsto_atTop_atTop]
      intro M
      let Sfin : Finset ℕ := (Finset.range M).filter Odd
      let Mval : ℝ := if h : Sfin.Nonempty then (Sfin.image (fun m => hm m c)).max' (h.image _) else hInf c - 1
      have hMval_lt : Mval < hInf c := by
        dsimp [Mval]
        split_ifs with hne
        · rw [Finset.max'_lt_iff]
          intro v hv
          rw [Finset.mem_image] at hv
          rcases hv with ⟨m, hm_mem, rfl⟩
          simp only [Sfin, Finset.mem_filter, Finset.mem_range] at hm_mem
          by_cases hm7 : 7 ≤ m
          · have := hm_lt_max_h5_hInf hm_mem.2 hm7 hc
            rwa [max_eq_right (le_of_lt hinf_gt5)] at this
          · have : m = 1 ∨ m = 3 ∨ m = 5 := by rcases hm_mem.2 with ⟨r, rfl⟩; omega
            rcases this with rfl | rfl | rfl <;> linarith
        · linarith
      have hexp_tend : Filter.Tendsto (fun n : ℕ => Zq (majSign (m_seq n)) c ((n : ℝ) + max 2 (2 * c)))
          Filter.atTop (nhds (Real.exp (hInf c))) := by
        have hpos_ev : ∀ᶠ n : ℕ in Filter.atTop, 0 < Zq (majSign (m_seq n)) c ((n : ℝ) + max 2 (2 * c)) := by
          have h1 := hdiff_tend.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
          filter_upwards [h1] with n hn
          rw [Real.dist_eq, sub_zero] at hn
          have hge1 : 1 ≤ Real.exp (hm (m_seq n) c) := Real.one_le_exp (hm_pos (m_seq n) (hm_seq n) c hc).le
          linarith [neg_abs_le (Zq (majSign (m_seq n)) c ((n : ℝ) + max 2 (2 * c)) - Real.exp (hm (m_seq n) c))]
        have h2 := (Real.continuous_exp.tendsto (hInf c)).comp htend
        refine h2.congr' ?_
        filter_upwards [hpos_ev] with n hn
        exact Real.exp_log hn
      have hhm_tend : Filter.Tendsto (fun n : ℕ => Real.exp (hm (m_seq n) c))
          Filter.atTop (nhds (Real.exp (hInf c))) := by
        have hsub := hexp_tend.sub hdiff_tend
        simpa using hsub
      have hev := hhm_tend.eventually (lt_mem_nhds (Real.exp_lt_exp.mpr hMval_lt))
      rw [Filter.eventually_atTop] at hev
      rcases hev with ⟨N0, hN0⟩
      refine ⟨N0, fun n hn => ?_⟩
      by_contra hlt
      push Not at hlt
      have hmem : m_seq n ∈ Sfin := by simp [Sfin, hlt, hm_seq n]
      have hle_M : hm (m_seq n) c ≤ Mval := by
        have hne : Sfin.Nonempty := ⟨m_seq n, hmem⟩
        dsimp [Mval]
        split_ifs
        exact Finset.le_max' (Sfin.image (fun m => hm m c)) (hm (m_seq n) c)
          (Finset.mem_image.mpr ⟨m_seq n, hmem, rfl⟩)
      have := hN0 n hn
      linarith [Real.exp_le_exp.mpr hle_M]
    · intro hm_inf
      have hhm_tend : Filter.Tendsto (fun n : ℕ => hm (m_seq n) c) Filter.atTop (nhds (hInf c)) := by
        have hdiv : Filter.Tendsto (fun n : ℕ => m_seq n / 2) Filter.atTop Filter.atTop := by
          rw [Filter.tendsto_atTop_atTop] at hm_inf ⊢
          intro B
          rcases hm_inf (2 * B + 1) with ⟨N, hN⟩
          exact ⟨N, fun n hn => by have := hN n hn; omega⟩
        have hcomp := (tendsto_hm_hInf c).comp hdiv
        refine hcomp.congr fun n => ?_
        rcases hm_seq n with ⟨k, hk⟩
        simp only [Function.comp_apply, hk]
        have : (2 * k + 1) / 2 = k := by omega
        rw [this]
      have hexp_tend : Filter.Tendsto (fun n : ℕ => Zq (majSign (m_seq n)) c ((n : ℝ) + max 2 (2 * c)))
          Filter.atTop (nhds (Real.exp (hInf c))) := by
        have hadd := ((Real.continuous_exp.tendsto (hInf c)).comp hhm_tend).add hdiff_tend
        simpa [add_comm, sub_add_cancel] using hadd
      have hlog := (Real.continuousAt_log (Real.exp_pos (hInf c)).ne').tendsto.comp hexp_tend
      simpa only [Function.comp_def, Real.log_exp] using hlog

end

end InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes
