import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Cliff
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Constructions
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.CyclicHalf

/-!
# Asymptotic statements: Theorems 1(2)-(3), 4(1) bootstrap, 4(3) and 5

Each asymptotic statement is derived from explicit finite-`n` inequalities plus one limit step
(`log n / n ≤ δ` for `n ≥ 4/δ^2`). Prime-number-theorem inputs enter only as the explicit
hypotheses `ShortIntervalPrimes` and `BMOR_theta_4_1`, and Preparata codes as `PreparataCodes`.
-/

open Finset Real

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds

/-! ### Scalar limit step -/

theorem logdiv_le {δ : ℝ} (hδ : 0 < δ) {n : ℝ} (hn : 4 / δ ^ 2 ≤ n) (hn1 : 1 ≤ n) :
    log n / n ≤ δ := by
  have hn0 : 0 < n := by linarith
  have hs : 2 / δ ≤ Real.sqrt n := by
    rw [show 4 / δ ^ 2 = (2 / δ) ^ 2 by ring] at hn
    calc 2 / δ = Real.sqrt ((2 / δ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hn
  have h3 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have h4 : 2 ≤ δ * Real.sqrt n := by rw [div_le_iff₀ hδ] at hs; linarith
  have h5 := log_le_two_sqrt hn0
  rw [div_le_iff₀ hn0]
  nlinarith [mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg n)]

theorem logdiv_nonneg {n : ℝ} (hn : 1 ≤ n) : 0 ≤ log n / n :=
  div_nonneg (Real.log_nonneg hn) (by linarith)

theorem small_terms {M lam : ℝ} (hM : 10 ^ 4 ≤ M) (hl1 : 1 ≤ lam) :
    6 * lam / M + 1 / M ^ 2 ≤ lam * 6300 * (log M / M) := by
  have hM0 : 0 < M := by linarith
  have hlogM : 9 < log M := nine_lt_log hM
  have e1 : 1 / M ^ 2 ≤ 1 / M := by
    apply one_div_le_one_div_of_le hM0; nlinarith
  have e2 : 1 / M ≤ lam * (log M / M) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hM0]; nlinarith
  have e3 : 6 * lam / M ≤ lam * 6 * (log M / M) := by
    rw [show lam * 6 * (log M / M) = 6 * lam * log M / M by ring]
    exact div_le_div_of_nonneg_right (by nlinarith) hM0.le
  have e4 : 0 ≤ lam * (log M / M) := mul_nonneg (by linarith) (by positivity)
  linarith

/-! ### Uniform upper bounds for valid classes -/

variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Admissible tuples: `n^2 μ_a(s) ≤ λ (1 + 6300 ln n/n)` for `n ≥ 10^4`. -/
theorem adm_upper {a : ι → G} {U : Finset ι} (hadm : Admissible a U) (hm : 10 ^ 4 ≤ U.card)
    {lam : ℝ} (hlam : LamHyp G lam) (s : G) :
    (U.card : ℝ) ^ 2 * mu a U s ≤ lam * (1 + 6300 * (log U.card / U.card)) := by
  obtain ⟨hl1, hl2⟩ := hlam.bounds
  set M : ℝ := (U.card : ℝ) with hMdef
  have hM : (10 : ℝ) ^ 4 ≤ M := by rw [hMdef]; exact_mod_cast hm
  have hM0 : 0 < M := by linarith
  have hY : 0 ≤ log M / M := logdiv_nonneg (by linarith)
  rcases adm_dichotomy hadm hm hl1 hl2 (energy_le_lam hadm hlam) with hA | hB
  · have h := hA s
    rw [← hMdef] at h
    calc M ^ 2 * mu a U s ≤ M ^ 2 * (lam / 2 * (1 + 6300 * (log M / M)) / M ^ 2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = lam / 2 * (1 + 6300 * (log M / M)) := by field_simp
      _ ≤ lam * (1 + 6300 * (log M / M)) := by nlinarith
  · have hPK := Pstar_le_of_equi hB (by positivity)
    have hK := inv_card_K_lam hadm hlam (by omega)
    rw [← hMdef] at hPK hK
    have hmu := (mu_le_Pstar (a := a) (U := U) s).trans hPK
    have hs := small_terms hM hl1
    calc M ^ 2 * mu a U s ≤ M ^ 2 * (lam * (1 + 6 / M) / M ^ 2 + (M ^ 4)⁻¹) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ = lam + (6 * lam / M + 1 / M ^ 2) := by field_simp; ring
      _ ≤ lam * (1 + 6300 * (log M / M)) := by linarith

/-- Every valid class, admissible or not: `n^2 μ_a(s) ≤ λ + 2·10^5 ln n/n` for `n ≥ 150000`. -/
theorem valid_upper (a : ι → G) (U : Finset ι) (s : G) (hn : 150000 ≤ U.card)
    (hV : IsTwoAEC (fiber a U s)) {lam : ℝ} (hlam : LamHyp G lam) :
    (U.card : ℝ) ^ 2 * mu a U s ≤ lam + 200000 * (log U.card / U.card) := by
  obtain ⟨hl1, hl2⟩ := hlam.bounds
  have hz : 0 ≤ log (U.card : ℝ) / U.card :=
    logdiv_nonneg (by have : (1 : ℝ) ≤ 150000 := by norm_num
                      exact this.trans (by exact_mod_cast hn))
  by_cases hadm : Admissible a U
  · have h := adm_upper hadm (by omega) hlam s
    nlinarith
  · have h := cliff_large a U s hn hadm hV hlam
    linarith

/-- Choice of `N₀` making `ln n / n ≤ δ` and `n ≥ B`. -/
theorem exists_N0 (δ B : ℝ) (hδ : 0 < δ) : ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
    B ≤ n ∧ 1 ≤ (n : ℝ) ∧ log n / n ≤ δ := by
  refine ⟨⌈max (max B 1) (4 / δ ^ 2)⌉₊, fun n hn => ?_⟩
  have h := (Nat.le_ceil _).trans (show (⌈max (max B 1) (4 / δ ^ 2)⌉₊ : ℝ) ≤ n by
    exact_mod_cast hn)
  have h1 := (le_max_left _ _).trans h
  have h2 := (le_max_right _ _).trans h
  have h3 := (le_max_left _ _).trans h1
  have h4 := (le_max_right _ _).trans h1
  exact ⟨h3, h4, logdiv_le hδ h2 h4⟩

/-! ### Theorem 1(2)-(3): asymptotic upper bounds -/

/-- **Theorem 1(2)-(3), upper bounds.** For every `ε > 0` and all large `n`, every admissible
tuple satisfies `n^2 P_*(a) ≤ λ + ε` (`λ = 1` cyclic/odd, `λ = 2` in general). -/
theorem thm1_upper_asymp (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ,
    ∀ {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
      (a : ι → G) (U : Finset ι) (s : G) (lam : ℝ), LamHyp G lam → Admissible a U →
      N0 ≤ U.card → (U.card : ℝ) ^ 2 * mu a U s ≤ lam + ε := by
  obtain ⟨N0, hN0⟩ := exists_N0 (ε / 12600) (10 ^ 4) (by positivity)
  refine ⟨N0, fun a U s lam hlam hadm hn => ?_⟩
  obtain ⟨hB, -, hz⟩ := hN0 U.card hn
  obtain ⟨hl1, hl2⟩ := hlam.bounds
  have h := adm_upper hadm (by exact_mod_cast hB) hlam s
  have hz0 : 0 ≤ log (U.card : ℝ) / U.card := logdiv_nonneg (by linarith)
  nlinarith

theorem pow34_small {n : ℝ} (hn : 0 < n) : n ^ 2 * (3 / 4 : ℝ) ^ (n / 2) ≤ 98304 / n ^ 2 := by
  have hlog : log (3 / 4 : ℝ) ≤ -1 / 4 := by
    have h := Real.add_one_le_exp (-1 / 4 : ℝ)
    have : log (3 / 4 : ℝ) ≤ log (exp (-1 / 4)) := Real.log_le_log (by norm_num) (by linarith)
    rwa [Real.log_exp] at this
  have h1 : (3 / 4 : ℝ) ^ (n / 2) ≤ exp (-(n / 8)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : (n / 8) ^ 4 / (Nat.factorial 4 : ℝ) ≤ exp (n / 8) :=
    Real.pow_div_factorial_le_exp (x := n / 8) (by positivity) 4
  have hf : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf] at h2
  have h3 : exp (-(n / 8)) ≤ 98304 / n ^ 4 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    calc n ^ 4 / 98304 = (n / 8) ^ 4 / 24 := by ring
      _ ≤ _ := h2
  calc n ^ 2 * (3 / 4 : ℝ) ^ (n / 2) ≤ n ^ 2 * (98304 / n ^ 4) :=
        mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
    _ = 98304 / n ^ 2 := by field_simp

/-- **Theorem 1(3), coset statement.** For fixed `ε, δ > 0` and all large `n`, if an admissible
tuple has `n^2 P_*(a) ≥ 1 + ε`, then some coset of `G[2]` contains at least `(ε - δ) n` labels. -/
theorem thm1_coset_asymp (ε δ : ℝ) (hδ : 0 < δ) : ∃ N0 : ℕ,
    ∀ {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
      (a : ι → G) (U : Finset ι) (s : G), Admissible a U → N0 ≤ U.card →
      1 + ε ≤ (U.card : ℝ) ^ 2 * mu a U s → (ε - δ) * U.card ≤ cosetMax a U := by
  obtain ⟨N0, hN0⟩ := exists_N0 1 (max 100000 ((5 + 2 * |ε|) / δ + 1)) one_pos
  refine ⟨N0, fun a U s hadm hn hP => ?_⟩
  obtain ⟨hB, -, -⟩ := hN0 U.card hn
  set n : ℝ := (U.card : ℝ) with hndef
  have hn5 : 100000 ≤ n := (le_max_left _ _).trans hB
  have hnd : (5 + 2 * |ε|) / δ + 1 ≤ n := (le_max_right _ _).trans hB
  have hn36 : 36 ≤ U.card := by
    have : (36 : ℝ) ≤ U.card := by linarith
    exact_mod_cast this
  have hg := (thm1_general hadm hn36 s).2
  rw [← hndef] at hg
  have hpow := pow34_small (n := n) (by linarith)
  set b : ℝ := (cosetMax a U : ℝ) with hbdef
  by_contra hcon
  push Not at hcon
  have hn0 : 0 < n := by linarith
  have hw : 98304 / n ^ 2 ≤ 1 / n := by
    rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
  have hD : 0 < (n - 1) ^ 2 := by nlinarith
  have hfrac : n * (n + b + 2) / (n - 1) ^ 2 ≥ 1 + ε - 1 / n := by linarith
  rw [ge_iff_le, le_div_iff₀ hD] at hfrac
  have hnum : n * (n + b + 2) ≤ n ^ 2 * (1 + ε - δ) + 2 * n := by nlinarith
  have hdn : (5 + 2 * |ε|) < δ * n := by
    have := (div_le_iff₀ hδ).1 (by linarith : (5 + 2 * |ε|) / δ ≤ n - 1)
    nlinarith
  have hεabs : ε ≤ |ε| := le_abs_self ε
  have hεabs2 : -ε ≤ |ε| := neg_le_abs ε
  have e1 : (1 + ε - 1 / n) * (n - 1) ^ 2 = (1 + ε) * (n - 1) ^ 2 - (n - 2 + 1 / n) := by
    field_simp; ring
  have e2 : 0 ≤ 1 / n := by positivity
  have e3 : 1 / n ≤ 1 := by rw [div_le_one hn0]; linarith
  nlinarith [mul_lt_mul_of_pos_right hdn hn0]

/-! ### Primes from the cited inputs -/

/-- From `BMOR_theta_4_1`: for every `δ > 0`, all large `x` have a prime `p ≡ 1 (mod 4)` in
`(x, (1+δ)x]`. -/
theorem bmor_short (hB : BMOR_theta_4_1) (δ : ℝ) (hδ : 0 < δ) : ∃ X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ x < p ∧ (p : ℝ) ≤ (1 + δ) * x := by
  refine ⟨max (8 * 10 ^ 9) (exp ((2 + δ) / (80 * δ))), fun x hx => ?_⟩
  have hx8 : (8 * 10 ^ 9 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hxe : exp ((2 + δ) / (80 * δ)) ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  by_contra hcon
  push Not at hcon
  set y := (1 + δ) * x with hydef
  have hxy : x ≤ y := by rw [hydef]; nlinarith
  have hθ : theta41 y = theta41 x := by
    unfold theta41
    congr 1
    ext p
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hp, hpr, hp4⟩
      refine ⟨?_, hpr, hp4⟩
      by_contra hge
      push Not at hge
      have h1 : x < p := by
        have := Nat.lt_floor_add_one x
        have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hge
        push_cast at h2; linarith
      have h3 := hcon p hpr hp4 h1
      have h4 : (p : ℝ) ≤ y := by
        have : p ≤ ⌊y⌋₊ := by omega
        exact (Nat.cast_le.2 this).trans (Nat.floor_le (by linarith))
      linarith
    · rintro ⟨hp, hpr, hp4⟩
      exact ⟨lt_of_lt_of_le hp (Nat.succ_le_succ (Nat.floor_le_floor hxy)), hpr, hp4⟩
  have hX := abs_lt.1 (hB x hx8)
  have hY := abs_lt.1 (hB y (hx8.trans hxy))
  rw [hθ] at hY
  set L := log x with hLdef
  have hL : (2 + δ) / (80 * δ) ≤ L := by
    rw [hLdef, ← Real.log_exp ((2 + δ) / (80 * δ))]
    exact Real.log_le_log (Real.exp_pos _) hxe
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hLy : L ≤ log y := Real.log_le_log hx0 hxy
  have e1 : y / (160 * log y) ≤ y / (160 * L) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  have key : δ * x / 2 < (2 + δ) * x / (160 * L) := by
    have : (2 + δ) * x / (160 * L) = y / (160 * L) + x / (160 * L) := by
      rw [hydef]; field_simp; ring
    rw [this]
    have : y / 2 - x / 2 = δ * x / 2 := by rw [hydef]; ring
    linarith
  have h80 : 2 + δ ≤ 80 * δ * L := by
    rw [div_le_iff₀ (by positivity)] at hL; linarith
  have key2 : δ * x / 2 * (160 * L) < (2 + δ) * x := (lt_div_iff₀ (by positivity)).1 key
  nlinarith [mul_le_mul_of_nonneg_left h80 hx0.le]

/-- A prime `q` with `n + 1 < q ≤ (1+δ)(n+1)` for all large `n`. -/
theorem prime_near (hP : ShortIntervalPrimes) (δ : ℝ) (hδ : 0 < δ) : ∃ N1 : ℕ, ∀ n : ℕ,
    N1 ≤ n → ∃ q : ℕ, q.Prime ∧ n + 1 < q ∧ (q : ℝ) ≤ (1 + δ) * (n + 1) := by
  obtain ⟨X0, hX0⟩ := hP δ hδ
  refine ⟨⌈X0⌉₊, fun n hn => ?_⟩
  have : X0 ≤ (n : ℝ) + 1 := by
    have := Nat.le_ceil X0
    have h2 : (⌈X0⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨q, hq, h1, h2⟩ := hX0 _ this
  refine ⟨q, hq, ?_, h2⟩
  have : ((n + 1 : ℕ) : ℝ) < q := by push_cast; exact h1
  exact_mod_cast this

/-- Lower-bound conversion: `P ≤ Q · |C|` with `Q ≤ (1+t)^2 n^2` gives
`(1 - 2t) P ≤ n^2 |C|`. -/
theorem lower_conv {n Q c t P : ℝ} (hn : 0 < n) (ht : 0 ≤ t) (hQ0 : 0 < Q)
    (hQ : Q ≤ (1 + t) ^ 2 * n ^ 2) (h : P ≤ Q * c) (hc : 0 ≤ c) (hP0 : 0 ≤ P) :
    (1 - 2 * t) * P ≤ n ^ 2 * c := by
  have h1 : (1 - 2 * t) * (1 + t) ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
  have h3 : (1 - 2 * t) * P ≤ (1 - 2 * t) * (Q * c) ∨ 1 - 2 * t < 0 := by
    by_cases hneg : 1 - 2 * t < 0
    · exact Or.inr hneg
    · exact Or.inl (mul_le_mul_of_nonneg_left h (by linarith))
  rcases h3 with h3 | h3
  · have h4 : (1 - 2 * t) * (Q * c) ≤ (1 - 2 * t) * ((1 + t) ^ 2 * n ^ 2 * c) ∨ 1 - 2 * t < 0 := by
      by_cases hneg : 1 - 2 * t < 0
      · exact Or.inr hneg
      · exact Or.inl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ hc) (by linarith))
    rcases h4 with h4 | h4
    · have : (1 - 2 * t) * ((1 + t) ^ 2 * n ^ 2 * c) ≤ n ^ 2 * c := by
        have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ n ^ 2 * c)
        linarith
      linarith
    · nlinarith [mul_nonneg (sq_nonneg n) hc, mul_nonneg (by linarith : (0:ℝ) ≤ 2 * t - 1) hP0]
  · nlinarith [mul_nonneg (sq_nonneg n) hc, mul_nonneg (by linarith : (0:ℝ) ≤ 2 * t - 1) hP0]

/-! ### Theorem 1(2): the matching constructions -/

/-- **Theorem 1(2), lower bounds** (assuming primes in short intervals). For every `ε > 0` and
all large `n`, the parabola in `𝔽_q^2` (odd order) and the exponential labels in
`ℤ_{q-1} × 𝔽_q` (cyclic) are admissible of length `n` and have a class of size at least
`(1-ε) 2^n/n^2`. -/
theorem thm1_lower_asymp (hP : ShortIntervalPrimes) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ,
    ∀ n : ℕ, N0 ≤ n → ∃ q : ℕ, ∃ _ : Fact q.Prime, q ≠ 2 ∧ n + 1 < q ∧
      Admissible (parab q) (Icc 1 n) ∧ Odd (Fintype.card (ZMod q × ZMod q)) ∧
      (∃ s, (1 - ε) * 2 ^ n ≤ (n : ℝ) ^ 2 * (fiber (parab q) (Icc 1 n) s).card) ∧
      ∃ g : ZMod q, orderOf g = q - 1 ∧ Admissible (expLab q 1 g) (Icc 1 n) ∧
        IsAddCyclic (ZMod (1 * (q - 1)) × ZMod q) ∧
        ∃ s, (1 - ε) * 2 ^ n ≤ (n : ℝ) ^ 2 * (fiber (expLab q 1 g) (Icc 1 n) s).card := by
  set t := ε / 4 with htdef
  have ht : 0 < t := by positivity
  obtain ⟨N1, hN1⟩ := prime_near hP (t / 2) (by positivity)
  refine ⟨max N1 (⌈2 / t⌉₊ + 2), fun n hn => ?_⟩
  obtain ⟨q, hq, hq1, hq2⟩ := hN1 n ((le_max_left _ _).trans hn)
  haveI hF : Fact q.Prime := ⟨hq⟩
  have hn2 : ⌈2 / t⌉₊ + 2 ≤ n := (le_max_right _ _).trans hn
  have hnr : 2 / t + 1 ≤ (n : ℝ) := by
    have := Nat.le_ceil (2 / t)
    have h2 : ((⌈2 / t⌉₊ + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn2
    push_cast at h2; linarith
  have hn0 : (0 : ℝ) < n := by
    have : (0 : ℝ) < 2 / t := by positivity
    linarith
  have hq2' : (q : ℝ) ≤ (1 + t) * n := by
    have h1 : (1 : ℝ) + t / 2 ≤ t / 2 * n := by
      have := (div_le_iff₀ ht).1 (by linarith : 2 / t ≤ (n : ℝ) - 1)
      nlinarith
    nlinarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hqsq : (q : ℝ) ^ 2 ≤ (1 + t) ^ 2 * (n : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ hq0.le hq2' 2; nlinarith
  have hcon := thm1_constructions
  obtain ⟨hpa, hpodd, s1, hs1⟩ := hcon.1 q (by omega) n (by omega)
  obtain ⟨g, hg, hexp⟩ := hcon.2 q
  obtain ⟨hea, hecyc, s2, hs2⟩ := hexp n (by omega)
  have hε2 : 1 - ε ≤ 1 - 2 * t := by rw [htdef]; linarith
  refine ⟨q, hF, by omega, hq1, hpa, hpodd, ⟨s1, ?_⟩, g, hg, hea, hecyc, s2, ?_⟩
  · have h := lower_conv hn0 ht.le (by positivity) hqsq
      (c := (fiber (parab q) (Icc 1 n) s1).card) (P := (2 : ℝ) ^ n) (by exact_mod_cast hs1)
      (by positivity) (by positivity)
    have : (1 - ε) * 2 ^ n ≤ (1 - 2 * t) * 2 ^ n :=
      mul_le_mul_of_nonneg_right hε2 (by positivity)
    exact_mod_cast this.trans (by exact_mod_cast h)
  · have hQ : ((q * (q - 1) : ℕ) : ℝ) ≤ (1 + t) ^ 2 * (n : ℝ) ^ 2 := by
      have : q * (q - 1) ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact (Nat.cast_le.2 this).trans (by push_cast; exact hqsq)
    have hQ0 : (0 : ℝ) < ((q * (q - 1) : ℕ) : ℝ) := by
      have : 0 < q * (q - 1) := Nat.mul_pos hq.pos (by have := hq.two_le; omega)
      exact_mod_cast this
    have h := lower_conv hn0 ht.le hQ0 hQ
      (c := (fiber (expLab q 1 g) (Icc 1 n) s2).card) (P := (2 : ℝ) ^ n) (by exact_mod_cast hs2)
      (by positivity) (by positivity)
    have : (1 - ε) * 2 ^ n ≤ (1 - 2 * t) * 2 ^ n :=
      mul_le_mul_of_nonneg_right hε2 (by positivity)
    exact_mod_cast this.trans (by exact_mod_cast h)

end InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds
