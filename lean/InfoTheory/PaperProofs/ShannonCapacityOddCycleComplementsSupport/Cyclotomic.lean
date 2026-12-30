import Mathlib
import InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.CitedInputs

/-!
# Proposition 2: cyclotomic irrationality of `(1 + sec(π/q))^n`

For odd `q ≥ 7` and `n ≥ 1`, `t^n` is irrational, where `t = 1 + sec(π/q)` (`= ϑ(C̄_q)` by Lovász),
and so is `(q/t)^n` (`= ϑ(C_q)^n`).  Under Lovász's upper bound `ϑ(C̄_q) ≤ t` (cited input),
`α(C̄_q^{⊠n}) < t^n`.

Proof: if `t^n = r ∈ ℚ` then `ζ = e^{iπ/q}` is a root of `F = (X+1)^{2n} - r (X^2+1)^n ∈ ℚ[X]`,
hence so is every primitive `2q`-th root of unity (the cyclotomic polynomial is the minimal
polynomial of `ζ`), in particular `ζ^{q-2} = e^{i(π - 2π/q)}`; this forces
`((1 - c)/c)^n = r` with `c = cos(2π/q) ∈ (1/2, 1)`, contradicting `r > 1`.
-/

namespace InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Cyclotomic

open InfoTheory InfoTheory.Known Polynomial Complex

/-- The polynomial `(X+1)^{2n} - r (X^2+1)^n`. -/
noncomputable def F (n : ℕ) (r : ℚ) : ℚ[X] := (X + 1) ^ (2 * n) - C r * (X ^ 2 + 1) ^ n

theorem aeval_F (n : ℕ) (r : ℚ) (z : ℂ) :
    aeval z (F n r) = (z + 1) ^ (2 * n) - (r : ℂ) * (z ^ 2 + 1) ^ n := by
  simp [F]

theorem exp_identities (φ : ℝ) :
    (exp (φ * I) + 1) ^ 2 = exp (φ * I) * (2 + 2 * (Real.cos φ : ℂ)) ∧
      exp (φ * I) ^ 2 + 1 = exp (φ * I) * (2 * (Real.cos φ : ℂ)) := by
  have hc : (Real.cos φ : ℂ) = (exp (φ * I) + exp (-(φ : ℂ) * I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
  have hinv : exp (φ * I) * exp (-(φ : ℂ) * I) = 1 := by
    rw [← Complex.exp_add, show (φ : ℂ) * I + -(φ : ℂ) * I = 0 by ring, Complex.exp_zero]
  rw [hc]
  constructor
  · linear_combination (-1 : ℂ) * hinv
  · linear_combination (-1 : ℂ) * hinv

/-- `F(e^{iφ}) = 0` iff `(2 + 2 cos φ)^n = r (2 cos φ)^n`. -/
theorem aeval_F_exp_eq_zero_iff (n : ℕ) (r : ℚ) (φ : ℝ) :
    aeval (exp (φ * I)) (F n r) = 0 ↔
      (2 + 2 * Real.cos φ) ^ n = (r : ℝ) * (2 * Real.cos φ) ^ n := by
  obtain ⟨h1, h2⟩ := exp_identities φ
  rw [aeval_F, pow_mul, h1, h2, mul_pow, mul_pow, ← mul_assoc, mul_comm (r : ℂ), mul_assoc,
    ← mul_sub, mul_eq_zero, sub_eq_zero]
  have hne : exp (φ * I) ^ n ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  simp only [hne, false_or]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem coprime_sub_two {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) : Nat.Coprime (q - 2) (2 * q) := by
  obtain ⟨t, rfl⟩ := hodd
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have e1 : 2 * (s + 1) + 1 - 2 = 2 * s + 1 := by omega
  have e2 : 2 * (2 * (s + 1) + 1) = 4 + 2 * (2 * s + 1) := by ring
  rw [e1, e2, Nat.coprime_add_mul_right_right]
  have h2 : Nat.Coprime (2 * s + 1) 2 :=
    Nat.Coprime.symm ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega))
  have := h2.pow_right 2
  norm_num at this
  exact this

/-- **Proposition 2.** For odd `q ≥ 7` and `n ≥ 1`, `(1 + sec(π/q))^n` is irrational. -/
theorem theta_pow_irrational {q : ℕ} (hq : 7 ≤ q) (hodd : Odd q) {n : ℕ} (hn : 1 ≤ n) :
    Irrational ((1 + 1 / Real.cos (Real.pi / q)) ^ n) := by
  rintro ⟨r, hr⟩
  have hpi := Real.pi_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  set θ : ℝ := Real.pi / q with hθ
  have hθpos : 0 < θ := div_pos hpi hq0
  have hθlt : θ < Real.pi / 2 := by
    rw [hθ]; apply div_lt_div_of_pos_left hpi (by norm_num)
    exact_mod_cast (show 2 < q by omega)
  have hcθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθlt⟩
  set t := 1 + 1 / Real.cos θ with ht
  have ht1 : 1 < t := by rw [ht]; have := one_div_pos.mpr hcθ; linarith
  have hr1 : 1 < (r : ℝ) := by rw [hr]; exact one_lt_pow₀ ht1 (by omega)
  -- the root `ζ = e^{iθ}`
  have hζ : (2 + 2 * Real.cos θ) ^ n = (r : ℝ) * (2 * Real.cos θ) ^ n := by
    have hc0 := hcθ.ne'
    rw [hr, ← mul_pow]; congr 1; rw [ht]; field_simp
    try ring
  have hF : aeval (exp (θ * I)) (F n r) = 0 := (aeval_F_exp_eq_zero_iff n r θ).mpr hζ
  have hprim : IsPrimitiveRoot (exp (θ * I)) (2 * q) := by
    have := Complex.isPrimitiveRoot_exp (2 * q) (by omega)
    convert this using 2
    rw [hθ]; push_cast; ring
  have hdvd : cyclotomic (2 * q) ℚ ∣ F n r := by
    rw [cyclotomic_eq_minpoly_rat hprim (by omega)]
    exact minpoly.dvd ℚ _ hF
  -- the conjugate root `ζ^{q-2}`
  have hprim' : IsPrimitiveRoot (exp (θ * I) ^ (q - 2)) (2 * q) :=
    hprim.pow_of_coprime _ (coprime_sub_two (by omega) hodd)
  have hcyc : aeval (exp (θ * I) ^ (q - 2)) (cyclotomic (2 * q) ℚ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (isRoot_cyclotomic_iff_charZero (by omega)).mpr hprim'
  have hF' : aeval (exp (θ * I) ^ (q - 2)) (F n r) = 0 := by
    obtain ⟨g, hg⟩ := hdvd
    rw [hg, map_mul, hcyc, zero_mul]
  set φ : ℝ := Real.pi - 2 * Real.pi / q with hφ
  have hexp : exp (θ * I) ^ (q - 2) = exp (φ * I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    rw [hφ, hθ, Nat.cast_sub (by omega)]
    push_cast
    field_simp
    try ring
  rw [hexp] at hF'
  have hφeq := (aeval_F_exp_eq_zero_iff n r φ).mp hF'
  -- `cos φ = -c` with `c = cos(2π/q) ∈ (1/2, 1)`
  set c := Real.cos (2 * Real.pi / q) with hc
  have hcφ : Real.cos φ = -c := by rw [hφ, Real.cos_pi_sub]
  have h2π : 2 * Real.pi / q < Real.pi / 3 := by
    rw [div_lt_div_iff₀ hq0 (by norm_num)]
    have : (7 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hc_half : 1 / 2 < c := by
    rw [hc, ← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) h2π
  have h2πpos : 0 < 2 * Real.pi / q := div_pos (by positivity) hq0
  have h2πle : 2 * Real.pi / q ≤ Real.pi := by
    rw [div_le_iff₀ hq0]
    have : (7 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hc_one : c < 1 := by
    rw [hc, ← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h2πle h2πpos
  rw [hcφ, show (2 : ℝ) + 2 * -c = 2 - 2 * c by ring, show (2 : ℝ) * -c = -(2 * c) by ring]
    at hφeq
  have habs := congrArg abs hφeq
  rw [abs_mul, abs_pow, abs_pow, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 2 - 2 * c),
    abs_of_pos (by linarith : (0 : ℝ) < r), abs_of_pos (by linarith : (0 : ℝ) < 2 * c)] at habs
  have hlt : (2 - 2 * c) ^ n < (2 * c) ^ n :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
  have hpos : 0 < (2 * c) ^ n := by positivity
  nlinarith

/-- **Proposition 2, `ϑ(C_q)` form.** `(q / (1 + sec(π/q)))^n` is irrational. -/
theorem theta_cycle_pow_irrational {q : ℕ} (hq : 7 ≤ q) (hodd : Odd q) {n : ℕ} (hn : 1 ≤ n) :
    Irrational (((q : ℝ) / (1 + 1 / Real.cos (Real.pi / q))) ^ n) := by
  rw [div_pow]
  have h := (theta_pow_irrational hq hodd hn).natCast_div (m := q ^ n) (pow_ne_zero _ (by omega))
  simpa using h

/-- **Proposition 2, consequence.** Under Lovász's bound `ϑ(C̄_q) ≤ 1 + sec(π/q)`,
`α(C̄_q^{⊠n}) < (1 + sec(π/q))^n`, so `α(C̄_q^{⊠n})^{1/n} < 1 + sec(π/q)`. -/
theorem alpha_lt_theta_pow {q : ℕ} [NeZero q] (hq : 7 ≤ q) (hodd : Odd q)
    (hL : CitedInputs.LovaszThetaOddCycleComplUpper q) {n : ℕ} (hn : 1 ≤ n) :
    (indepNumber (strongPower (cycleGraph q)ᶜ n) : ℝ) < (1 + 1 / Real.cos (Real.pi / q)) ^ n := by
  set t := 1 + 1 / Real.cos (Real.pi / q) with ht
  set α := (indepNumber (strongPower (cycleGraph q)ᶜ n) : ℝ) with hα
  have hroot := indepNumber_strongPower_rpow_le_shannonCapacity (cycleGraph q)ᶜ
    (k := n) (by omega)
  have hcap := shannonCapacity_le_lovaszTheta (cycleGraph q)ᶜ
  have hle : α ^ ((1 : ℝ) / n) ≤ t := hroot.trans (hcap.trans hL)
  have hα0 : 0 ≤ α := Nat.cast_nonneg _
  have hle' : α ≤ t ^ n := by
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hα0 _) hle n
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hα0, one_div_mul_cancel hn0,
      Real.rpow_one] at hpow
  refine lt_of_le_of_ne hle' ?_
  intro heq
  exact theta_pow_irrational hq hodd hn ⟨(indepNumber (strongPower (cycleGraph q)ᶜ n) : ℚ),
    by rw [Rat.cast_natCast]; exact heq⟩

end InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Cyclotomic
