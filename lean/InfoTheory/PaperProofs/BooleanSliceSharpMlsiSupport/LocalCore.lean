import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.ClipOdds
import Mathlib.Algebra.Order.Chebyshev

/-! The clipped Fenchel comparison and the covariance remainder, for any array of one-site and
two-site moments with a conserved number of ones. -/

namespace InfoTheory.PaperProofs.BooleanSliceSharpMlsi

open Finset Real

/-- The Fenchel--Young inequality used in Proposition 3. -/
theorem fenchel_young {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℝ) :
    a * z - b * (exp z - 1) + a - b ≤ a * log (a / b) := by
  have h := add_one_le_exp (z - log (a / b))
  have e : a * exp (z - log (a / b)) = b * exp z := by
    rw [exp_sub, exp_log (div_pos ha hb)]
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left h ha.le]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_erase_mul_le (b : ι → ℝ) (hm : 2 ≤ Fintype.card ι) :
    ∑ i, |b i| * (|b i| + (∑ j ∈ univ.erase i, |b j|) / ((Fintype.card ι : ℝ) - 1)) ≤
      2 * ∑ i, b i ^ 2 := by
  have hm1 : 0 < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hm
    linarith
  have hcs : (∑ i, |b i|) ^ 2 ≤ Fintype.card ι * ∑ i, b i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun i => |b i|)
    simpa [sq_abs] using this
  have e : ∑ i, |b i| * (|b i| + (∑ j ∈ univ.erase i, |b j|) / ((Fintype.card ι : ℝ) - 1)) =
      (∑ i, b i ^ 2) + ((∑ i, |b i|) ^ 2 - ∑ i, b i ^ 2) / ((Fintype.card ι : ℝ) - 1) := by
    have h1 (i : ι) : |b i| * (|b i| + (∑ j ∈ univ.erase i, |b j|) / ((Fintype.card ι : ℝ) - 1)) =
        b i ^ 2 + (|b i| * (∑ j, |b j|) - b i ^ 2) / ((Fintype.card ι : ℝ) - 1) := by
      rw [Finset.sum_erase_eq_sub (mem_univ i), ← sq_abs (b i)]
      ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [e, two_mul]
  refine add_le_add le_rfl ((div_le_iff₀ hm1).mpr ?_)
  linarith

/-- One pair contributes nonnegatively to the independent-product term. -/
theorem indep_pair_nonneg {q x y : ℝ} (hq : 0 < q) (hhalf : q ≤ 1 / 2)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ -(y * (1 - x) * (clippedOdds q x / clippedOdds q y - 1)) +
      -(x * (1 - y) * (clippedOdds q y / clippedOdds q x - 1)) := by
  wlog hxy : y ≤ x generalizing x y with H
  · have := H hy hx (le_of_not_ge hxy)
    linarith
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have hx0 := hx.1
  have hy0 := hy.1
  have rx := clippedOdds_pos (q := q) (x := x)
  have ry := clippedOdds_pos (q := q) (x := y)
  have hl : logOdds y ≤ logOdds x := (logOdds_strictMono hy hx).mpr hxy
  have hshift : clippedShift q y ≤ clippedShift q x ∧
      clippedShift q x - clippedShift q y ≤ logOdds x - logOdds y := by
    unfold clippedShift
    constructor
    · gcongr
    · have h1 : max (clipLower q) (logOdds x - logOdds q) ≤
          max (clipLower q) (logOdds y - logOdds q) + (logOdds x - logOdds y) :=
        max_le (by linarith [le_max_left (clipLower q) (logOdds y - logOdds q)])
          (by linarith [le_max_right (clipLower q) (logOdds y - logOdds q)])
      rcases min_choice (clipUpper q) (max (clipLower q) (logOdds y - logOdds q)) with h | h
      · rw [h]; linarith [min_le_left (clipUpper q) (max (clipLower q) (logOdds x - logOdds q))]
      · rw [h]; linarith [min_le_right (clipUpper q) (max (clipLower q) (logOdds x - logOdds q))]
  have hρ : clippedOdds q x / clippedOdds q y = exp (clippedShift q x - clippedShift q y) := by
    rw [clippedOdds, clippedOdds, ← exp_sub]; ring_nf
  set ρ := clippedOdds q x / clippedOdds q y with hρdef
  have hinv : clippedOdds q y / clippedOdds q x = ρ⁻¹ := (inv_div _ _).symm
  have h1 : 1 ≤ ρ := by rw [hρ]; exact one_le_exp (by linarith [hshift.1])
  have h2 : ρ * (y * (1 - x)) ≤ x * (1 - y) := by
    have h3 : ρ ≤ x / (1 - x) / (y / (1 - y)) := by
      rw [hρ, ← exp_logOdds hx, ← exp_logOdds hy, ← exp_sub]
      exact exp_le_exp.mpr hshift.2
    rw [div_div_div_eq, le_div_iff₀ (by positivity)] at h3
    linarith
  rw [hinv]
  have e : -(y * (1 - x) * (ρ - 1)) + -(x * (1 - y) * (ρ⁻¹ - 1)) =
      (ρ - 1) / ρ * (x * (1 - y) - ρ * (y * (1 - x))) := by
    field_simp
    ring
  rw [e]
  exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)

/-- The covariance energy `T` of an array of moments. -/
noncomputable def arrayCovEnergy (x : ι → ℝ) (K : ι → ι → ℝ) : ℝ :=
  (∑ i, ∑ j ∈ univ.erase i,
    (K i j + x i * (1 - x i) / ((Fintype.card ι : ℝ) - 1)) ^ 2 / (x i * (1 - x i))) /
    ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))

theorem arrayCovEnergy_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i * (1 - x i)) (K : ι → ι → ℝ) :
    0 ≤ arrayCovEnergy x K := by
  unfold arrayCovEnergy
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · simp [h]
  have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h
  refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    div_nonneg (sq_nonneg _) (hx i)) (mul_nonneg (by linarith) (by linarith))

section core
variable {q : ℝ} {x : ι → ℝ} {K : ι → ι → ℝ}

/-- The covariance remainder bound. -/
theorem covariance_remainder (hm : 2 ≤ Fintype.card ι) (hq : 0 < q) (hhalf : q ≤ 1 / 2)
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) (hdiag : ∀ i, K i i = x i * (1 - x i))
    (hsum : ∑ i, x i = Fintype.card ι * q) :
    |∑ i, ∑ j, K i j * invOddsShift q (x i) * oddsShift q (x j)| ≤
      68 * (∑ i, binaryKL (x i) q) / q +
        Fintype.card ι * (136 * √2 * √(Fintype.card ι * (∑ i, binaryKL (x i) q) *
          arrayCovEnergy x K / q)) := by
  set m : ℝ := (Fintype.card ι : ℝ) with hmdef
  have hm2 : 2 ≤ m := by rw [hmdef]; exact_mod_cast hm
  have hm1 : 0 < m - 1 := by linarith
  have hq' : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq, by linarith⟩
  set A := ∑ i, binaryKL (x i) q with hA
  set T := arrayCovEnergy x K with hT
  let u : ι → ℝ := fun i => oddsShift q (x i)
  let v : ι → ℝ := fun i => invOddsShift q (x i)
  let b : ι → ℝ := fun i => x i - q
  let s : ι → ℝ := fun i => x i * (1 - x i)
  have hs (i : ι) : 0 < s i := mul_pos (hx i).1 (by linarith [(hx i).2])
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => binaryKL_nonneg' (hx i) hq'
  have hT0 : 0 ≤ T := arrayCovEnergy_nonneg (fun i => (hs i).le) K
  have hb2 : 2 * ∑ i, b i ^ 2 ≤ A := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (binaryKL_quadratic_lower (hx i) hq').1
  have hsplit : ∑ i, ∑ j, K i j * v i * u j =
      ∑ i, s i * v i * (u i - (∑ j ∈ univ.erase i, u j) / (m - 1)) +
        ∑ i, ∑ j ∈ univ.erase i, (K i j + s i / (m - 1)) * v i * u j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (mem_univ i), hdiag i]
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    field_simp
    ring
  have hfirst : |∑ i, s i * v i * (u i - (∑ j ∈ univ.erase i, u j) / (m - 1))| ≤ 68 * A / q := by
    calc _ ≤ ∑ i, |s i * v i * (u i - (∑ j ∈ univ.erase i, u j) / (m - 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, 68 / q * (|b i| * (|b i| + (∑ j ∈ univ.erase i, |b j|) / (m - 1))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : |u i - (∑ j ∈ univ.erase i, u j) / (m - 1)| ≤
              34 * (|b i| + (∑ j ∈ univ.erase i, |b j|) / (m - 1)) := by
            have h2 : |∑ j ∈ univ.erase i, u j| ≤ 34 * ∑ j ∈ univ.erase i, |b j| := by
              rw [Finset.mul_sum]
              exact (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun j _ => abs_oddsShift_le hq hhalf (hx j))
            have h3 : |(∑ j ∈ univ.erase i, u j) / (m - 1)| ≤
                34 * ((∑ j ∈ univ.erase i, |b j|) / (m - 1)) := by
              rw [abs_div, abs_of_pos hm1, mul_div_assoc']
              gcongr
            have h4 := abs_sub (u i) ((∑ j ∈ univ.erase i, u j) / (m - 1))
            have h5 : |u i| ≤ 34 * |b i| := abs_oddsShift_le hq hhalf (hx i)
            linarith
          have h6 : |s i * v i| ≤ 2 * |b i| / q := by
            rw [abs_mul, abs_of_pos (hs i)]
            exact mul_abs_invOddsShift_le hq hhalf (hx i)
          rw [abs_mul]
          calc _ ≤ 2 * |b i| / q * (34 * (|b i| + (∑ j ∈ univ.erase i, |b j|) / (m - 1))) :=
                mul_le_mul h6 h1 (abs_nonneg _) (by positivity)
            _ = _ := by ring
      _ ≤ 68 / q * (2 * ∑ i, b i ^ 2) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_erase_mul_le b hm) (by positivity)
      _ ≤ 68 / q * A := by gcongr
      _ = _ := by ring
  have hsecond : |∑ i, ∑ j ∈ univ.erase i, (K i j + s i / (m - 1)) * v i * u j| ≤
      m * (136 * √2 * √(m * A * T / q)) := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ.sigma fun i : ι => univ.erase i)
      (fun p => (K p.1 p.2 + s p.1 / (m - 1)) / √(s p.1)) (fun p => √(s p.1) * v p.1 * u p.2)
    simp only [Finset.sum_sigma] at hcs
    have e1 : (∑ i, ∑ j ∈ univ.erase i, (K i j + s i / (m - 1)) / √(s i) * (√(s i) * v i * u j)) =
        ∑ i, ∑ j ∈ univ.erase i, (K i j + s i / (m - 1)) * v i * u j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have := (sqrt_pos.mpr (hs i)).ne'
      field_simp
    have e2 : (∑ i, ∑ j ∈ univ.erase i, ((K i j + s i / (m - 1)) / √(s i)) ^ 2) =
        m * (m - 1) * T := by
      have : (∑ i, ∑ j ∈ univ.erase i, ((K i j + s i / (m - 1)) / √(s i)) ^ 2) =
          ∑ i, ∑ j ∈ univ.erase i, (K i j + s i / (m - 1)) ^ 2 / s i :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [div_pow, sq_sqrt (hs i).le]
      rw [this, hT, arrayCovEnergy, mul_div_cancel₀ _ (by positivity)]
    have e3 : (∑ i, ∑ j ∈ univ.erase i, (√(s i) * v i * u j) ^ 2) ≤
        (∑ i, s i * v i ^ 2) * ∑ j, u j ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have : ∀ j, (√(s i) * v i * u j) ^ 2 = s i * v i ^ 2 * u j ^ 2 := fun j => by
        rw [mul_pow, mul_pow, sq_sqrt (hs i).le]
      simp_rw [this, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun _ _ _ => sq_nonneg _) (mul_nonneg (hs i).le (sq_nonneg _))
    have e4 : ∑ i, s i * v i ^ 2 ≤ 32 * A / q ^ 2 := by
      rw [hA, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_le_sum fun i _ => mul_sq_invOddsShift_le hq hhalf (hx i)
    have e5 : ∑ j, u j ^ 2 ≤ 34 ^ 2 * (m * q) := by
      have h1 : ∑ j, u j ^ 2 ≤ 34 ^ 2 * ∑ j, b j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have := pow_le_pow_left₀ (abs_nonneg _) (abs_oddsShift_le hq hhalf (hx j)) 2
        rwa [mul_pow, sq_abs, sq_abs] at this
      have h2 : ∑ j, b j ^ 2 ≤ m * q := by
        have h3 : ∑ j, b j ^ 2 ≤ ∑ j, (x j - 2 * q * x j + q ^ 2) :=
          Finset.sum_le_sum fun j _ => by
            have := hx j
            dsimp [b]
            nlinarith [this.1, this.2]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hmdef] at h3
        nlinarith
      linarith
    rw [e1, e2] at hcs
    refine hcs.trans ?_
    have hmT : m * (m - 1) * T ≤ m ^ 2 * T := by nlinarith
    calc _ ≤ m ^ 2 * T * (32 * A / q ^ 2 * (34 ^ 2 * (m * q))) := by
          apply mul_le_mul hmT _ (by positivity) (by positivity)
          exact e3.trans (mul_le_mul e4 e5 (by positivity) (by positivity))
      _ = (m * (136 * √2 * √(m * A * T / q))) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, sq_sqrt (by norm_num), sq_sqrt (by positivity)]
          field_simp
          ring
  change |∑ i, ∑ j, K i j * v i * u j| ≤ _
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hfirst hsecond)

/-- The clipped comparison for `q ≤ 1/2`, before dividing by the number of sites. -/
theorem local_core_mul (hm : 2 ≤ Fintype.card ι) (hq : 0 < q) (hhalf : q ≤ 1 / 2)
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) (hsymm : ∀ i j, K i j = K j i)
    (hdiag : ∀ i, K i i = x i * (1 - x i)) (hrow : ∀ i, ∑ j, K i j = 0)
    (hsum : ∑ i, x i = Fintype.card ι * q)
    (hflux : ∀ i j, i ≠ j → 0 < x i * (1 - x j) - K i j) {E : ℝ}
    (hE : ∑ i, ∑ j, (x i * (1 - x j) - K i j) *
      log ((x i * (1 - x j) - K i j) / (x j * (1 - x i) - K j i)) ≤ E) :
    Fintype.card ι * (dictatorConstant q * ∑ i, binaryKL (x i) q) ≤ E +
      |∑ i, ∑ j, K i j * invOddsShift q (x i) * oddsShift q (x j)| := by
  set m : ℝ := (Fintype.card ι : ℝ) with hmdef
  let a : ι → ι → ℝ := fun i j => x i * (1 - x j) - K i j
  let h : ι → ℝ := fun i => clippedShift q (x i)
  let r : ι → ℝ := fun i => clippedOdds q (x i)
  have hr (i : ι) : 0 < r i := clippedOdds_pos
  have haii (i : ι) : a i i = 0 := by simp [a, hdiag]
  have hrow' (i : ι) : ∑ j, a i j = m * (1 - q) * x i := by
    simp only [a, Finset.sum_sub_distrib, hrow, ← Finset.mul_sum, hsum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, sub_zero]
    ring
  have hcol' (i : ι) : ∑ j, a j i = m * q * (1 - x i) := by
    simp only [a, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
    rw [show ∑ j, K j i = 0 from (Finset.sum_congr rfl fun j _ => hsymm j i).trans (hrow i),
      sub_zero]
  have hexp (i j : ι) : exp (h i - h j) = r i / r j := by
    simp only [r, h, clippedOdds]; rw [← exp_sub]; ring_nf
  have hF (i j : ι) : a i j * (h i - h j) - a j i * (r i / r j - 1) + a i j - a j i ≤
      a i j * log (a i j / a j i) := by
    by_cases hij : i = j
    · subst hij; simp [haii]
    · rw [← hexp]
      exact fenchel_young (hflux i j hij) (hflux j i (Ne.symm hij)) _
  have hF' := Finset.sum_le_sum fun i (_ : i ∈ univ) => Finset.sum_le_sum fun j (_ : j ∈ univ) => hF i j
  have hswap : ∑ i, ∑ j, a j i = ∑ i, ∑ j, a i j := Finset.sum_comm
  have hlin : ∑ i, ∑ j, a i j * (h i - h j) = m * ∑ i, (x i - q) * h i := by
    have e1 : ∑ i, ∑ j, a i j * (h i - h j) = ∑ i, h i * (∑ j, a i j - ∑ j, a j i) := by
      have e2 : ∑ i, ∑ j, a i j * h j = ∑ i, ∑ j, a j i * h i := Finset.sum_comm
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [e2]
      simp_rw [← Finset.sum_mul]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrow', hcol']
    ring
  have hen : dictatorConstant q * ∑ i, binaryKL (x i) q ≤ ∑ i, (x i - q) * h i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => clippedShift_energy hq hhalf (hx i)
  have hindep : 0 ≤ ∑ i, ∑ j, -(x j * (1 - x i) * (r i / r j - 1)) := by
    have h2 : 0 ≤ ∑ i, ∑ j, (-(x j * (1 - x i) * (r i / r j - 1)) +
        -(x i * (1 - x j) * (r j / r i - 1))) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        indep_pair_nonneg hq hhalf (hx i) (hx j)
    simp_rw [Finset.sum_add_distrib] at h2
    rw [Finset.sum_comm (f := fun i j => -(x i * (1 - x j) * (r j / r i - 1)))] at h2
    linarith
  have hcov : ∑ i, ∑ j, K i j * (r i / r j - 1) =
      ∑ i, ∑ j, K i j * invOddsShift q (x i) * oddsShift q (x j) := by
    have hrs : 0 < q / (1 - q) := div_pos hq (by linarith)
    have hcolz (j : ι) : ∑ i, K i j = 0 :=
      (Finset.sum_congr rfl fun i _ => hsymm i j).trans (hrow j)
    have e1 : ∑ i, ∑ j, K i j * (r i / r j - 1) = ∑ i, ∑ j, K i j * (r j / r i) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hrow, Finset.sum_const_zero, sub_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsymm]
    rw [e1]
    have e2 (i j : ι) : K i j * invOddsShift q (x i) * oddsShift q (x j) =
        K i j * (r j / r i) - K i j * (1 / r i * (q / (1 - q))) -
          K i j * (1 / (q / (1 - q)) * r j) + K i j := by
      have hi := (hr i).ne'
      have hc := hrs.ne'
      change K i j * (1 / r i - 1 / (q / (1 - q))) * (r j - q / (1 - q)) = _
      generalize q / (1 - q) = c at hc
      field_simp
      ring
    simp_rw [e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, hrow, ← Finset.sum_mul, hrow]
    rw [Finset.sum_comm (f := fun i j => K i j * (1 / (q / (1 - q)) * r j))]
    simp_rw [← Finset.sum_mul, hcolz]
    simp
  have hexpterm : -∑ i, ∑ j, a j i * (r i / r j - 1) =
      ∑ i, ∑ j, -(x j * (1 - x i) * (r i / r j - 1)) +
        ∑ i, ∑ j, K i j * (r i / r j - 1) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [a]
    rw [hsymm j i]
    ring
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hF'
  rw [hswap, hlin] at hF'
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hen hm0
  have h2 := neg_abs_le (∑ i, ∑ j, K i j * invOddsShift q (x i) * oddsShift q (x j))
  rw [← hcov] at h2
  rw [← hcov]
  have hE' : ∑ i, ∑ j, a i j * log (a i j / a j i) ≤ E := hE
  linarith

/-- Proposition 3 for an array of moments with `q ≤ 1/2`. -/
theorem local_core (hm : 2 ≤ Fintype.card ι) (hq : 0 < q) (hhalf : q ≤ 1 / 2)
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) (hsymm : ∀ i j, K i j = K j i)
    (hdiag : ∀ i, K i i = x i * (1 - x i)) (hrow : ∀ i, ∑ j, K i j = 0)
    (hsum : ∑ i, x i = Fintype.card ι * q)
    (hflux : ∀ i j, i ≠ j → 0 < x i * (1 - x j) - K i j) {I : ℝ}
    (hI : ∑ i, ∑ j, (x i * (1 - x j) - K i j) *
      log ((x i * (1 - x j) - K i j) / (x j * (1 - x i) - K j i)) ≤ Fintype.card ι * I) :
    dictatorConstant q * ∑ i, binaryKL (x i) q ≤
      I + 68 * (∑ i, binaryKL (x i) q) / (Fintype.card ι * q) +
        136 * √2 * √(Fintype.card ι * (∑ i, binaryKL (x i) q) * arrayCovEnergy x K / q) := by
  have h1 := local_core_mul hm hq hhalf hx hsymm hdiag hrow hsum hflux hI
  have h2 := covariance_remainder (K := K) hm hq hhalf hx hdiag hsum
  have hm0 : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have h3 := h1.trans (add_le_add le_rfl h2)
  refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) hm0
  field_simp
  ring

/-- Proposition 3 for an array of moments and every density `q ∈ (0,1)`. -/
theorem local_core_general (hm : 2 ≤ Fintype.card ι) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) (hsymm : ∀ i j, K i j = K j i)
    (hdiag : ∀ i, K i i = x i * (1 - x i)) (hrow : ∀ i, ∑ j, K i j = 0)
    (hsum : ∑ i, x i = Fintype.card ι * q)
    (hflux : ∀ i j, i ≠ j → 0 < x i * (1 - x j) - K i j) {I : ℝ}
    (hI : ∑ i, ∑ j, (x i * (1 - x j) - K i j) *
      log ((x i * (1 - x j) - K i j) / (x j * (1 - x i) - K j i)) ≤ Fintype.card ι * I) :
    dictatorConstant q * ∑ i, binaryKL (x i) q ≤
      I + 68 * (∑ i, binaryKL (x i) q) / (Fintype.card ι * min q (1 - q)) +
        136 * √2 * √(Fintype.card ι * (∑ i, binaryKL (x i) q) *
          arrayCovEnergy x K / min q (1 - q)) := by
  rcases le_total q (1 / 2) with h | h
  · rw [min_eq_left (by linarith)]
    exact local_core hm hq.1 h hx hsymm hdiag hrow hsum hflux hI
  · rw [min_eq_right (by linarith)]
    have h1 := local_core (q := 1 - q) (x := fun i => 1 - x i) (K := K) (I := I) hm
      (by linarith [hq.2]) (by linarith) (fun i => one_sub_mem (hx i)) hsymm
      (fun i => by rw [hdiag]; ring) hrow
      (by rw [Finset.sum_sub_distrib, hsum]; simp; ring)
      (fun i j hij => by have := hflux j i (Ne.symm hij); rw [hsymm]; linarith)
      (by
        rw [Finset.sum_comm]
        refine le_trans (le_of_eq ?_) hI
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hsymm j i]
        ring_nf)
    have e : arrayCovEnergy (fun i => 1 - x i) K = arrayCovEnergy x K := by
      unfold arrayCovEnergy
      simp only [sub_sub_cancel, mul_comm]
    simpa only [dictatorConstant_one_sub hq, binaryKL_one_sub, e] using h1

end core

end InfoTheory.PaperProofs.BooleanSliceSharpMlsi
