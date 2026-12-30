import InfoTheory.PaperProofs.IharaConstantPpavSimplexSupport.CitedInputs

/-!
# Target Residue Class Modulo `D = p l ℓ²` (Lemma 3) and Ramification Lemma

Proves Lemma 3 (`lem:congruences`): given prime power `q = p^r`, odd prime `ℓ | (4q - 1)`,
and prime `l ∉ {p, ℓ}`, for sufficiently large `g` and any integer prefix `(p_1, …, p_K)`,
there exists a monic residue polynomial `P̄_D ∈ (ℤ/Dℤ)[X]` such that every monic lift
`P ∈ ℤ[X]` satisfies (1) `P mod p` irreducible and `gcd(P(0), q) = 1`, (2) `P mod l = X Q(X)`
with `Q` monic irreducible of degree `g - 1`, and (3) `v_ℓ(Res(P, X² - 4q)) = 1`.
-/

noncomputable section

open Real Polynomial Finset BigOperators

namespace InfoTheory.PaperProofs.IharaConstantPpavSimplex

/-! ### Existence of primes `ℓ | (4q - 1)` and `l ∉ {p, ℓ}` -/

lemma exists_odd_prime_dvd_four_q_sub_one {q p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hq : q = p ^ r) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ≠ p ∧ ℓ ∣ (4 * q - 1) := by
  have hq2 : 2 ≤ q := by
    rw [hq]
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  have h4q : 7 ≤ 4 * q - 1 := by omega
  obtain ⟨ℓ, hℓp, hℓdvd⟩ := Nat.exists_prime_and_dvd (by omega : 4 * q - 1 ≠ 1)
  refine ⟨ℓ, hℓp, ?_, ?_, hℓdvd⟩
  · intro h2
    subst h2
    have hodd : ¬ (2 ∣ (4 * q - 1)) := by omega
    exact hodd hℓdvd
  · intro hEq
    subst hEq
    have hpq : ℓ ∣ q := by
      rw [hq]
      exact dvd_pow_self ℓ (by omega)
    have h4 : ℓ ∣ 4 * q := dvd_mul_of_dvd_right hpq 4
    have h1 : ℓ ∣ 1 := by
      have hsub : 4 * q - (4 * q - 1) = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub h4 hℓdvd
    exact hℓp.not_dvd_one h1

lemma exists_third_prime (p ℓ : ℕ) : ∃ l : ℕ, l.Prime ∧ l ≠ p ∧ l ≠ ℓ := by
  obtain ⟨l, hlge, hlp⟩ := Nat.exists_infinite_primes (max p ℓ + 1)
  exact ⟨l, hlp, by omega, by omega⟩

/-! ### Mod-`ℓ²` Hensel Lift and Quadratic Resultant Valuation -/

private lemma eval_modEq_of_modEq {m : ℤ} {P : Polynomial ℤ} {a b : ℤ} (hab : a ≡ b [ZMOD m]) :
    P.eval a ≡ P.eval b [ZMOD m] := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.add hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Int.ModEq.mul_left c (hab.pow n)

private lemma poly_eval_modEq_of_coeff_modEq {m : ℤ} {P Q : Polynomial ℤ}
    (h : ∀ k, P.coeff k ≡ Q.coeff k [ZMOD m]) (x : ℤ) :
    P.eval x ≡ Q.eval x [ZMOD m] := by
  set N := max P.natDegree Q.natDegree + 1
  rw [Polynomial.eval_eq_sum_range' (n := N) (by omega),
    Polynomial.eval_eq_sum_range' (n := N) (by omega)]
  exact Int.ModEq.sum fun k _ => Int.ModEq.mul_right (x ^ k) (h k)

lemma resultantQuad_modEq_eval_mul {ℓ : ℕ} {q : ℕ} {u : ℤ}
    (hu : u ^ 2 ≡ 4 * (q : ℤ) [ZMOD (ℓ : ℤ) ^ 2]) (P : Polynomial ℤ) :
    resultantQuad P q ≡ P.eval u * P.eval (-u) [ZMOD (ℓ : ℤ) ^ 2] := by
  have hev1 : P.eval u = (polyEven P).eval (u ^ 2) + u * (polyOdd P).eval (u ^ 2) :=
    eval_eq_even_add_odd P u
  have hev2 : P.eval (-u) = (polyEven P).eval (u ^ 2) - u * (polyOdd P).eval (u ^ 2) := by
    have := eval_eq_even_add_odd P (-u)
    rw [neg_sq] at this
    linarith
  have hmul : P.eval u * P.eval (-u) =
      ((polyEven P).eval (u ^ 2)) ^ 2 - u ^ 2 * ((polyOdd P).eval (u ^ 2)) ^ 2 := by
    rw [hev1, hev2]; ring
  rw [hmul]
  unfold resultantQuad
  have he := (eval_modEq_of_modEq (P := polyEven P) hu).symm
  have ho := (eval_modEq_of_modEq (P := polyOdd P) hu).symm
  exact (he.pow 2).sub (hu.symm.mul (ho.pow 2))

lemma exists_mod_ell_sq_poly {q ℓ g K : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hℓdvd : ℓ ∣ (4 * q - 1)) (hq : 1 ≤ q) (hKg : K + 2 ≤ g)
    (prefixCoeffs : ℕ → ℤ) :
    ∃ Pℓ : Polynomial ℤ,
      Pℓ.Monic ∧ Pℓ.natDegree = g ∧
      (∀ j ∈ Finset.Icc 1 K, Pℓ.coeff (g - j) = prefixCoeffs j) ∧
      ∀ P : Polynomial ℤ,
        (∀ k, P.coeff k ≡ Pℓ.coeff k [ZMOD (ℓ : ℤ) ^ 2]) →
        padicValInt ℓ (resultantQuad P q) = 1 := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓodd : ℓ % 2 = 1 := hℓ.eq_two_or_odd.resolve_left hℓ2
  -- Write 4q = 1 + k * ℓ
  obtain ⟨k, hk⟩ := hℓdvd
  have hk_int : 4 * (q : ℤ) = 1 + (k : ℤ) * (ℓ : ℤ) := by
    have h1 : 4 * q = 1 + ℓ * k := by omega
    have h2 : (4 * q : ℤ) = ((1 + ℓ * k : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  -- Set h = (ℓ + 1) / 2, so 2 * h = ℓ + 1
  set h : ℤ := (((ℓ + 1) / 2 : ℕ) : ℤ) with hh_def
  have h2h : 2 * h = (ℓ : ℤ) + 1 := by
    have hnat : 2 * ((ℓ + 1) / 2) = ℓ + 1 := by omega
    have hint : ((2 * ((ℓ + 1) / 2) : ℕ) : ℤ) = ((ℓ + 1 : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast at hint
    simpa [hh_def] using hint
  -- Hensel lift u = 1 + (h * k) * ℓ satisfies u^2 ≡ 4q (mod ℓ^2)
  set m : ℤ := h * (k : ℤ)
  set u : ℤ := 1 + m * (ℓ : ℤ)
  have hu_sq : u ^ 2 ≡ 4 * (q : ℤ) [ZMOD (ℓ : ℤ) ^ 2] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-((k : ℤ) + m ^ 2), ?_⟩
    have h2m : 2 * m = (k : ℤ) * (ℓ : ℤ) + (k : ℤ) := by
      calc 2 * m = (2 * h) * (k : ℤ) := by ring
        _ = ((ℓ : ℤ) + 1) * (k : ℤ) := by rw [h2h]
        _ = (k : ℤ) * (ℓ : ℤ) + (k : ℤ) := by ring
    calc 4 * (q : ℤ) - u ^ 2
        = (1 + (k : ℤ) * (ℓ : ℤ)) - (1 + 2 * m * (ℓ : ℤ) + m ^ 2 * (ℓ : ℤ) ^ 2) := by
          rw [hk_int]; ring
      _ = (ℓ : ℤ) ^ 2 * -((k : ℤ) + m ^ 2) := by
          rw [h2m]; ring
  have hu_mod1 : u ≡ 1 [ZMOD (ℓ : ℤ)] := by
    rw [Int.modEq_iff_dvd]; exact ⟨-m, by ring⟩
  -- Build R(X) = X^g + ∑_{j=1}^K prefixCoeffs j * X^{g - j}
  set R : Polynomial ℤ :=
    Polynomial.X ^ g + ∑ j ∈ Finset.Icc 1 K, Polynomial.C (prefixCoeffs j) * Polynomial.X ^ (g - j)
  have hR_coeff : ∀ i, i < g → R.coeff i =
      if g - K ≤ i ∧ i ≤ g - 1 then prefixCoeffs (g - i) else 0 := by
    intro i hi
    have hsum : (∑ j ∈ Finset.Icc 1 K, Polynomial.C (prefixCoeffs j) * Polynomial.X ^ (g - j)).coeff i =
        ∑ j ∈ Finset.Icc 1 K, (Polynomial.C (prefixCoeffs j) * Polynomial.X ^ (g - j)).coeff i :=
      map_sum (Polynomial.lcoeff ℤ i) _ _
    rw [show R.coeff i = (Polynomial.X ^ g).coeff i +
      (∑ j ∈ Finset.Icc 1 K, Polynomial.C (prefixCoeffs j) * Polynomial.X ^ (g - j)).coeff i from
        Polynomial.coeff_add _ _ i,
      Polynomial.coeff_X_pow, if_neg (by omega), zero_add, hsum]
    have hterm : ∀ j ∈ Finset.Icc 1 K,
        (Polynomial.C (prefixCoeffs j) * Polynomial.X ^ (g - j)).coeff i =
          if i = g - j then prefixCoeffs j else 0 := by
      intro j _
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hrange : g - K ≤ i ∧ i ≤ g - 1
    · rw [if_pos hrange, Finset.sum_eq_single (g - i)]
      · simp [show g - (g - i) = i by omega]
      · intro j hj hne
        have hj' := Finset.mem_Icc.mp hj
        rw [if_neg (by omega)]
      · intro hnot
        exfalso; apply hnot
        exact Finset.mem_Icc.mpr (by omega)
    · rw [if_neg hrange]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := Finset.mem_Icc.mp hj
      rw [if_neg (by omega)]
  -- Solve 2x2 system mod ℓ
  set c0_init : ℤ := h * (1 - R.eval 1 - R.eval (-1))
  set c1 : ℤ := h * (-1 - R.eval 1 + R.eval (-1))
  set P0 : Polynomial ℤ := R + Polynomial.C c1 * Polynomial.X + Polynomial.C c0_init
  set c0 : ℤ := if (ℓ : ℤ) ^ 2 ∣ P0.eval u then c0_init + (ℓ : ℤ) else c0_init
  set Pℓ : Polynomial ℤ := R + Polynomial.C c1 * Polynomial.X + Polynomial.C c0
  have hP0_1 : (ℓ : ℤ) ∣ P0.eval 1 := by
    refine ⟨-R.eval 1, ?_⟩
    have : P0.eval 1 = R.eval 1 + c1 + c0_init := by simp [P0]
    rw [this]
    calc R.eval 1 + c1 + c0_init
        = R.eval 1 - (2 * h) * R.eval 1 := by ring
      _ = R.eval 1 - ((ℓ : ℤ) + 1) * R.eval 1 := by rw [h2h]
      _ = (ℓ : ℤ) * -R.eval 1 := by ring
  have hP0_neg1 : P0.eval (-1) ≡ 1 [ZMOD (ℓ : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨R.eval (-1) - 1, ?_⟩
    have : P0.eval (-1) = R.eval (-1) - c1 + c0_init := by simp [P0]; ring
    rw [this]
    calc 1 - (R.eval (-1) - c1 + c0_init)
        = 1 - R.eval (-1) - (2 * h) * (1 - R.eval (-1)) := by ring
      _ = 1 - R.eval (-1) - ((ℓ : ℤ) + 1) * (1 - R.eval (-1)) := by rw [h2h]
      _ = (ℓ : ℤ) * (R.eval (-1) - 1) := by ring
  have hPℓ_u_dvd : (ℓ : ℤ) ∣ Pℓ.eval u := by
    have h1 : Pℓ.eval u ≡ P0.eval u [ZMOD (ℓ : ℤ)] := by
      have hdiff : Pℓ.eval u - P0.eval u = c0 - c0_init := by simp [Pℓ, P0]
      rw [Int.modEq_iff_dvd]
      by_cases hd : (ℓ : ℤ) ^ 2 ∣ P0.eval u
      · have hceq : c0 = c0_init + (ℓ : ℤ) := if_pos hd
        exact ⟨-1, by linarith⟩
      · have hceq : c0 = c0_init := if_neg hd
        exact ⟨0, by linarith⟩
    have h2 : P0.eval u ≡ P0.eval 1 [ZMOD (ℓ : ℤ)] := eval_modEq_of_modEq hu_mod1
    have h3 : P0.eval 1 ≡ 0 [ZMOD (ℓ : ℤ)] := Int.modEq_zero_iff_dvd.mpr hP0_1
    exact Int.modEq_zero_iff_dvd.mp ((h1.trans h2).trans h3)
  have hPℓ_u_not_sq : ¬ ((ℓ : ℤ) ^ 2 ∣ Pℓ.eval u) := by
    by_cases hd : (ℓ : ℤ) ^ 2 ∣ P0.eval u
    · have hceq : c0 = c0_init + (ℓ : ℤ) := if_pos hd
      have heq : Pℓ.eval u = P0.eval u + (ℓ : ℤ) := by simp [Pℓ, P0, hceq]; ring
      rw [heq]
      intro hd'
      have hℓsq_dvd_ℓ : (ℓ : ℤ) ^ 2 ∣ (ℓ : ℤ) := by
        have := dvd_sub hd' hd
        simpa using this
      obtain ⟨t, ht⟩ := hℓsq_dvd_ℓ
      have hℓ0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
      have h1 : 1 = (ℓ : ℤ) * t := mul_left_cancel₀ hℓ0 (by nlinarith)
      have hdiv1 : (ℓ : ℤ) ∣ 1 := ⟨t, h1⟩
      exact hℓ.not_dvd_one (Int.ofNat_dvd.mp hdiv1)
    · have hceq : c0 = c0_init := if_neg hd
      have heq : Pℓ.eval u = P0.eval u := by simp [Pℓ, P0, hceq]
      rw [heq]; exact hd
  have hPℓ_negu : Pℓ.eval (-u) ≡ 1 [ZMOD (ℓ : ℤ)] := by
    have h1 : Pℓ.eval (-u) ≡ P0.eval (-u) [ZMOD (ℓ : ℤ)] := by
      have hdiff : Pℓ.eval (-u) - P0.eval (-u) = c0 - c0_init := by simp [Pℓ, P0]
      rw [Int.modEq_iff_dvd]
      by_cases hd : (ℓ : ℤ) ^ 2 ∣ P0.eval u
      · have hceq : c0 = c0_init + (ℓ : ℤ) := if_pos hd
        exact ⟨-1, by linarith⟩
      · have hceq : c0 = c0_init := if_neg hd
        exact ⟨0, by linarith⟩
    have h2 : P0.eval (-u) ≡ P0.eval (-1) [ZMOD (ℓ : ℤ)] := eval_modEq_of_modEq hu_mod1.neg
    exact (h1.trans h2).trans hP0_neg1
  -- Degree and monicity of Pℓ
  have hdeg_tail : (∑ j ∈ Finset.Icc 1 K, Polynomial.C (prefixCoeffs j) * Polynomial.X ^ (g - j) +
      Polynomial.C c1 * Polynomial.X + Polynomial.C c0).natDegree < g := by
    have h1 : (∑ j ∈ Finset.Icc 1 K, Polynomial.C (prefixCoeffs j) * Polynomial.X ^ (g - j)).natDegree < g := by
      have hle : (∑ j ∈ Finset.Icc 1 K, Polynomial.C (prefixCoeffs j) * Polynomial.X ^ (g - j)).natDegree ≤ g - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
        have hj' := Finset.mem_Icc.mp hj
        calc (Polynomial.C (prefixCoeffs j) * Polynomial.X ^ (g - j)).natDegree
            ≤ (Polynomial.C (prefixCoeffs j)).natDegree + (Polynomial.X ^ (g - j) : Polynomial ℤ).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + (g - j) := by simp [Polynomial.natDegree_X_pow_le]
          _ ≤ g - 1 := by omega
      omega
    have h2 : (Polynomial.C c1 * Polynomial.X).natDegree < g := by
      calc (Polynomial.C c1 * Polynomial.X).natDegree
          ≤ (Polynomial.C c1).natDegree + (Polynomial.X : Polynomial ℤ).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + 1 := by simp
        _ < g := by omega
    have h3 : (Polynomial.C c0).natDegree < g := by simp; omega
    calc (∑ j ∈ Finset.Icc 1 K, Polynomial.C (prefixCoeffs j) * Polynomial.X ^ (g - j) +
          Polynomial.C c1 * Polynomial.X + Polynomial.C c0).natDegree
        ≤ max (∑ j ∈ Finset.Icc 1 K, Polynomial.C (prefixCoeffs j) * Polynomial.X ^ (g - j) +
          Polynomial.C c1 * Polynomial.X).natDegree (Polynomial.C c0).natDegree :=
            Polynomial.natDegree_add_le _ _
      _ < g := max_lt (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt h1 h2)) h3
  have hPℓ_eq : Pℓ = Polynomial.X ^ g +
      (∑ j ∈ Finset.Icc 1 K, Polynomial.C (prefixCoeffs j) * Polynomial.X ^ (g - j) +
        Polynomial.C c1 * Polynomial.X + Polynomial.C c0) := by
    simp only [Pℓ, R]; ring
  have hPℓ_deg : Pℓ.natDegree = g := by
    rw [hPℓ_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simpa using hdeg_tail
  have hPℓ_monic : Pℓ.Monic := by
    rw [hPℓ_eq]
    exact (Polynomial.monic_X_pow g).add_of_left (by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hdeg_tail))
  refine ⟨Pℓ, hPℓ_monic, hPℓ_deg, ?_, ?_⟩
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hge2 : 2 ≤ g - j := by omega
    simp only [Pℓ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C]
    rw [if_neg (by omega), if_neg (by omega), mul_zero, add_zero, add_zero]
    rw [hR_coeff (g - j) (by omega), if_pos (by omega)]
    congr 1; omega
  · intro P hPmod
    have hPu : P.eval u ≡ Pℓ.eval u [ZMOD (ℓ : ℤ) ^ 2] := poly_eval_modEq_of_coeff_modEq hPmod u
    have hPnu : P.eval (-u) ≡ Pℓ.eval (-u) [ZMOD (ℓ : ℤ) ^ 2] :=
      poly_eval_modEq_of_coeff_modEq hPmod (-u)
    have hRes : resultantQuad P q ≡ Pℓ.eval u * Pℓ.eval (-u) [ZMOD (ℓ : ℤ) ^ 2] :=
      (resultantQuad_modEq_eval_mul hu_sq P).trans (hPu.mul hPnu)
    have hℓ_dvd_sq : (ℓ : ℤ) ∣ (ℓ : ℤ) ^ 2 := dvd_pow_self _ (by norm_num)
    have hRes_modℓ : resultantQuad P q ≡ Pℓ.eval u * Pℓ.eval (-u) [ZMOD (ℓ : ℤ)] :=
      hRes.of_dvd hℓ_dvd_sq
    have hℓ_dvd_prod : (ℓ : ℤ) ∣ Pℓ.eval u * Pℓ.eval (-u) := dvd_mul_of_dvd_left hPℓ_u_dvd _
    have hℓ_dvd_Res : (ℓ : ℤ) ∣ resultantQuad P q := by
      exact (Int.modEq_zero_iff_dvd.mp (hRes_modℓ.trans (Int.modEq_zero_iff_dvd.mpr hℓ_dvd_prod)))
    have hℓsq_ndvd_prod : ¬ ((ℓ : ℤ) ^ 2 ∣ Pℓ.eval u * Pℓ.eval (-u)) := by
      intro hd
      obtain ⟨a, ha⟩ := hPℓ_u_dvd
      rw [ha] at hd
      have hℓ0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
      have hℓ_dvd_ab : (ℓ : ℤ) ∣ a * Pℓ.eval (-u) := by
        obtain ⟨t, ht⟩ := hd
        exact ⟨t, mul_left_cancel₀ hℓ0 (by nlinarith)⟩
      have hprime_int : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
      rcases hprime_int.dvd_or_dvd hℓ_dvd_ab with h1 | h2
      · obtain ⟨s, hs⟩ := h1
        exact hPℓ_u_not_sq ⟨s, by rw [ha, hs]; ring⟩
      · have h01 : (0 : ℤ) ≡ 1 [ZMOD (ℓ : ℤ)] :=
          (Int.modEq_zero_iff_dvd.mpr h2).symm.trans hPℓ_negu
        have hd1 : (ℓ : ℤ) ∣ 1 := by
          have := Int.modEq_iff_dvd.mp h01
          simpa using this
        exact hℓ.not_dvd_one (Int.ofNat_dvd.mp hd1)
    have hℓsq_ndvd_Res : ¬ ((ℓ : ℤ) ^ 2 ∣ resultantQuad P q) := by
      intro hd
      have := Int.modEq_zero_iff_dvd.mp (hRes.symm.trans (Int.modEq_zero_iff_dvd.mpr hd))
      exact hℓsq_ndvd_prod this
    have hRes_ne : resultantQuad P q ≠ 0 := by
      intro h0; rw [h0] at hℓsq_ndvd_Res; exact hℓsq_ndvd_Res (dvd_zero _)
    -- Now conclude padicValInt ℓ (resultantQuad P q) = 1
    have hle1 : 1 ≤ padicValInt ℓ (resultantQuad P q) := by
      rw [padicValInt]
      exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hRes_ne) (Int.ofNat_dvd_left.mp hℓ_dvd_Res)
    have hlt2 : padicValInt ℓ (resultantQuad P q) < 2 := by
      by_contra hge2
      push_neg at hge2
      have hd2 : ((ℓ : ℤ) ^ 2) ∣ resultantQuad P q := by
        have hd := padicValInt_dvd (p := ℓ) (a := resultantQuad P q)
        exact dvd_trans (pow_dvd_pow (ℓ : ℤ) hge2) hd
      exact hℓsq_ndvd_Res hd2
    omega

/-! ### Lemma 3: Target Residue Class Modulo `D = p l ℓ²` -/

/-- **Lemma 3 (`lem:congruences`):** For all sufficiently large `g` and any integer prefix
`(p_1, …, p_K) ∈ ℤ^K`, assuming Gao (2022, Corollary 2), there exists a monic residue polynomial
`P̄_D ∈ (ℤ/Dℤ)[X]` (`D = p l ℓ²`) matching `(p_1, …, p_K) mod D` such that every monic lift
`P ∈ ℤ[X]` of degree `g` with `P ≡ P̄_D (mod D)` satisfies:
1. `P mod p` is irreducible over `𝔽_p` and `gcd(P(0), q) = 1`;
2. `P mod l = X Q(X)` with `Q ∈ 𝔽_l[X]` monic irreducible of degree `g - 1`; and
3. `v_ℓ(Res(P, X² - 4q)) = 1`. -/
theorem lemma_congruences
    (hGao : GaoPrescribedPrefixIrred)
    {q p r ℓ l : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hq : q = p ^ r)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓp : ℓ ≠ p) (hℓdvd : ℓ ∣ (4 * q - 1))
    (hl : l.Prime) (hlp : l ≠ p) (hlℓ : l ≠ ℓ)
    {g K : ℕ} (hg : 3 ≤ g) (hKg : K + 2 ≤ g) (hKhalf : K + 1 ≤ g / 2)
    (hGp : (K + 1 : ℝ) * (p : ℝ) ^ ((g : ℝ) / 2) < (p : ℝ) ^ (g - K))
    (hGl : (K + 1 : ℝ) * (l : ℝ) ^ (((g - 1 : ℕ) : ℝ) / 2) < (l : ℝ) ^ (g - 1 - K))
    (prefixCoeffs : ℕ → ℤ) :
    let D := p * l * ℓ ^ 2
    ∃ Pbar : Polynomial (ZMod D),
      Pbar.Monic ∧ Pbar.natDegree = g ∧
      (∀ j ∈ Finset.Icc 1 K, Pbar.coeff (g - j) = (prefixCoeffs j : ZMod D)) ∧
      ∀ P : Polynomial ℤ,
        P.Monic → P.natDegree = g →
        P.map (Int.castRingHom (ZMod D)) = Pbar →
        Irreducible (P.map (Int.castRingHom (ZMod p))) ∧
        Int.gcd (P.eval 0) q = 1 ∧
        (∃ Q : Polynomial (ZMod l), Q.Monic ∧ Q.natDegree = g - 1 ∧ Irreducible Q ∧
          P.map (Int.castRingHom (ZMod l)) = Polynomial.X * Q) ∧
        padicValInt ℓ (resultantQuad P q) = 1 := by
  intro D
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact l.Prime := ⟨hl⟩
  have hq1 : 1 ≤ q := by rw [hq]; exact Nat.one_le_pow r p hp.pos
  -- 1. Mod p via Gao
  obtain ⟨Pp, hPp_monic, hPp_deg, hPp_irred, hPp_pref⟩ :=
    hGao p g K (by omega) (by omega) hGp (fun j => (prefixCoeffs j : ZMod p))
  -- 2. Mod l via Gao for degree g - 1, then multiply by X
  obtain ⟨Ql, hQl_monic, hQl_deg, hQl_irred, hQl_pref⟩ :=
    hGao l (g - 1) K (by omega) (by omega) hGl (fun j => (prefixCoeffs j : ZMod l))
  set Pl : Polynomial (ZMod l) := Polynomial.X * Ql
  have hPl_monic : Pl.Monic := Polynomial.monic_X.mul hQl_monic
  have hPl_deg : Pl.natDegree = g := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hQl_monic.ne_zero,
      Polynomial.natDegree_X, hQl_deg]; omega
  have hPl_pref : ∀ j ∈ Finset.Icc 1 K, Pl.coeff (g - j) = (prefixCoeffs j : ZMod l) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have heq : g - j = (g - 1 - j) + 1 := by omega
    rw [heq, show Pl = Polynomial.X * Ql from rfl, Polynomial.coeff_X_mul]
    exact hQl_pref j hj
  -- 3. Mod ℓ² via exists_mod_ell_sq_poly
  obtain ⟨Pℓ, hPℓ_monic, hPℓ_deg, hPℓ_pref, hPℓ_res⟩ :=
    exists_mod_ell_sq_poly hℓ hℓ2 hℓdvd hq1 hKg prefixCoeffs
  -- 4. Combine via CRT on each coefficient 0 ≤ k < g (and coeff g = 1)
  have hcop_pl : Nat.Coprime p l := (Nat.coprime_primes hp hl).mpr (Ne.symm hlp)
  have hcop_pl_ℓ2 : Nat.Coprime (p * l) (ℓ ^ 2) := by
    refine Nat.Coprime.pow_right 2 (Nat.Coprime.mul_left ?_ ?_)
    · exact (Nat.coprime_primes hp hℓ).mpr (Ne.symm hℓp)
    · exact (Nat.coprime_primes hl hℓ).mpr hlℓ
  let e1 : ZMod (p * l) ≃+* ZMod p × ZMod l := ZMod.chineseRemainder hcop_pl
  let e2 : ZMod D ≃+* ZMod (p * l) × ZMod (ℓ ^ 2) := ZMod.chineseRemainder hcop_pl_ℓ2
  let coeffD : ℕ → ZMod D := fun k =>
    if k = g then 1
    else if k < g then
      e2.symm (e1.symm (Pp.coeff k, Pl.coeff k), (Pℓ.coeff k : ZMod (ℓ ^ 2)))
    else 0
  set Pbar : Polynomial (ZMod D) :=
    ∑ k ∈ Finset.range (g + 1), Polynomial.C (coeffD k) * Polynomial.X ^ k
  have hPbar_coeff : ∀ k, Pbar.coeff k = coeffD k := by
    intro k
    have hsum : Pbar.coeff k =
        ∑ i ∈ Finset.range (g + 1), (Polynomial.C (coeffD i) * Polynomial.X ^ i).coeff k := by
      simpa [Pbar] using map_sum (Polynomial.lcoeff (ZMod D) k)
        (fun i => Polynomial.C (coeffD i) * Polynomial.X ^ i) (Finset.range (g + 1))
    rw [hsum]
    have hterm : ∀ i ∈ Finset.range (g + 1),
        (Polynomial.C (coeffD i) * Polynomial.X ^ i).coeff k = if k = i then coeffD i else 0 := by
      intro i _
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hk : k < g + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hne; rw [if_neg (Ne.symm hne)]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    · rw [Finset.sum_eq_zero]
      · simp only [coeffD, if_neg (by omega : k ≠ g), if_neg (by omega : ¬ k < g)]
      · intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [if_neg (by omega)]
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos hp.pos hl.pos) (pow_pos hℓ.pos 2)
  have hD_ne1 : D ≠ 1 := by
    have h1 : 2 ≤ p := hp.two_le
    have h2 : 2 ≤ l := hl.two_le
    have h3 : 2 ≤ ℓ := hℓ.two_le
    have h4 : 4 ≤ ℓ ^ 2 := by nlinarith
    have h5 : 4 ≤ p * l := by nlinarith
    have : 16 ≤ p * l * ℓ ^ 2 := by nlinarith
    omega
  haveI : Nontrivial (ZMod D) := ZMod.nontrivial_iff.mpr hD_ne1
  have hPbar_deg : Pbar.natDegree = g := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hPbar_coeff]
      simp [coeffD, show k ≠ g by omega, show ¬ k < g by omega]
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hPbar_coeff]; simp [coeffD])
  have hPbar_monic : Pbar.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hPbar_deg, hPbar_coeff]
    simp [coeffD]
  -- Helper: projection of coeffD k to ZMod p, ZMod l, ZMod (ℓ^2)
  have hproj_p : ∀ k, ZMod.castHom (dvd_trans (dvd_mul_right p l) (dvd_mul_right (p * l) (ℓ ^ 2)))
      (ZMod p) (coeffD k) = Pp.coeff k := by
    intro k
    by_cases hkg : k = g
    · subst hkg
      simp only [coeffD, ↓reduceIte, map_one]
      rw [← hPp_deg]; exact hPp_monic.coeff_natDegree.symm
    · by_cases hklt : k < g
      · simp only [coeffD, if_neg hkg, if_pos hklt]
        have hcomp : ZMod.castHom (dvd_trans (dvd_mul_right p l) (dvd_mul_right (p * l) (ℓ ^ 2)))
            (ZMod p) = (ZMod.castHom (dvd_mul_right p l) (ZMod p)).comp
              (ZMod.castHom (dvd_mul_right (p * l) (ℓ ^ 2)) (ZMod (p * l))) := by
          ext; simp
        rw [hcomp, RingHom.comp_apply]
        have h1 : ZMod.castHom (dvd_mul_right (p * l) (ℓ ^ 2)) (ZMod (p * l))
            (e2.symm (e1.symm (Pp.coeff k, Pl.coeff k), (Pℓ.coeff k : ZMod (ℓ ^ 2)))) =
            e1.symm (Pp.coeff k, Pl.coeff k) := by
          have := congrArg Prod.fst (e2.apply_symm_apply
            (e1.symm (Pp.coeff k, Pl.coeff k), (Pℓ.coeff k : ZMod (ℓ ^ 2))))
          simpa [e2, ZMod.chineseRemainder] using this
        rw [h1]
        have := congrArg Prod.fst (e1.apply_symm_apply (Pp.coeff k, Pl.coeff k))
        simpa [e1, ZMod.chineseRemainder] using this
      · simp only [coeffD, if_neg hkg, if_neg hklt, map_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hproj_l : ∀ k, ZMod.castHom (dvd_trans (dvd_mul_left l p) (dvd_mul_right (p * l) (ℓ ^ 2)))
      (ZMod l) (coeffD k) = Pl.coeff k := by
    intro k
    by_cases hkg : k = g
    · subst hkg
      simp only [coeffD, ↓reduceIte, map_one]
      rw [← hPl_deg]; exact hPl_monic.coeff_natDegree.symm
    · by_cases hklt : k < g
      · simp only [coeffD, if_neg hkg, if_pos hklt]
        have hcomp : ZMod.castHom (dvd_trans (dvd_mul_left l p) (dvd_mul_right (p * l) (ℓ ^ 2)))
            (ZMod l) = (ZMod.castHom (dvd_mul_left l p) (ZMod l)).comp
              (ZMod.castHom (dvd_mul_right (p * l) (ℓ ^ 2)) (ZMod (p * l))) := by
          ext; simp
        rw [hcomp, RingHom.comp_apply]
        have h1 : ZMod.castHom (dvd_mul_right (p * l) (ℓ ^ 2)) (ZMod (p * l))
            (e2.symm (e1.symm (Pp.coeff k, Pl.coeff k), (Pℓ.coeff k : ZMod (ℓ ^ 2)))) =
            e1.symm (Pp.coeff k, Pl.coeff k) := by
          have := congrArg Prod.fst (e2.apply_symm_apply
            (e1.symm (Pp.coeff k, Pl.coeff k), (Pℓ.coeff k : ZMod (ℓ ^ 2))))
          simpa [e2, ZMod.chineseRemainder] using this
        rw [h1]
        have := congrArg Prod.snd (e1.apply_symm_apply (Pp.coeff k, Pl.coeff k))
        simpa [e1, ZMod.chineseRemainder] using this
      · simp only [coeffD, if_neg hkg, if_neg hklt, map_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hproj_ℓ2 : ∀ k, ZMod.castHom (dvd_mul_left (ℓ ^ 2) (p * l))
      (ZMod (ℓ ^ 2)) (coeffD k) = (Pℓ.coeff k : ZMod (ℓ ^ 2)) := by
    intro k
    by_cases hkg : k = g
    · subst hkg
      simp only [coeffD, ↓reduceIte, map_one]
      rw [← hPℓ_deg, hPℓ_monic.coeff_natDegree, Int.cast_one]
    · by_cases hklt : k < g
      · simp only [coeffD, if_neg hkg, if_pos hklt]
        have := congrArg Prod.snd (e2.apply_symm_apply
          (e1.symm (Pp.coeff k, Pl.coeff k), (Pℓ.coeff k : ZMod (ℓ ^ 2))))
        simpa [e2, ZMod.chineseRemainder] using this
      · simp only [coeffD, if_neg hkg, if_neg hklt, map_zero]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero]
  refine ⟨Pbar, hPbar_monic, hPbar_deg, ?_, ?_⟩
  · -- Prefix matching mod D
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    rw [hPbar_coeff]
    apply e2.injective
    apply Prod.ext
    · apply e1.injective
      apply Prod.ext
      · have hcomp : ZMod.castHom (dvd_trans (dvd_mul_right p l) (dvd_mul_right (p * l) (ℓ ^ 2)))
            (ZMod p) = (ZMod.castHom (dvd_mul_right p l) (ZMod p)).comp
              (ZMod.castHom (dvd_mul_right (p * l) (ℓ ^ 2)) (ZMod (p * l))) := by ext; simp
        have h1 : (e1 (e2 (coeffD (g - j))).1).1 =
            ZMod.castHom (dvd_trans (dvd_mul_right p l) (dvd_mul_right (p * l) (ℓ ^ 2)))
              (ZMod p) (coeffD (g - j)) := by
          rw [hcomp, RingHom.comp_apply]; simp [e1, e2, ZMod.chineseRemainder]
        have h2 : (e1 (e2 ((prefixCoeffs j : ZMod D))).1).1 = (prefixCoeffs j : ZMod p) := by
          simp [e1, e2, ZMod.chineseRemainder]
        rw [h1, h2, hproj_p, hPp_pref j hj]
      · have hcomp : ZMod.castHom (dvd_trans (dvd_mul_left l p) (dvd_mul_right (p * l) (ℓ ^ 2)))
            (ZMod l) = (ZMod.castHom (dvd_mul_left l p) (ZMod l)).comp
              (ZMod.castHom (dvd_mul_right (p * l) (ℓ ^ 2)) (ZMod (p * l))) := by ext; simp
        have h1 : (e1 (e2 (coeffD (g - j))).1).2 =
            ZMod.castHom (dvd_trans (dvd_mul_left l p) (dvd_mul_right (p * l) (ℓ ^ 2)))
              (ZMod l) (coeffD (g - j)) := by
          rw [hcomp, RingHom.comp_apply]; simp [e1, e2, ZMod.chineseRemainder]
        have h2 : (e1 (e2 ((prefixCoeffs j : ZMod D))).1).2 = (prefixCoeffs j : ZMod l) := by
          simp [e1, e2, ZMod.chineseRemainder]
        rw [h1, h2, hproj_l, hPl_pref j hj]
    · have h1 : (e2 (coeffD (g - j))).2 =
          ZMod.castHom (dvd_mul_left (ℓ ^ 2) (p * l)) (ZMod (ℓ ^ 2)) (coeffD (g - j)) := by
        simp [e2, ZMod.chineseRemainder]
      have h2 : (e2 ((prefixCoeffs j : ZMod D))).2 = (prefixCoeffs j : ZMod (ℓ ^ 2)) := by
        simp [e2, ZMod.chineseRemainder]
      rw [h1, h2, hproj_ℓ2, hPℓ_pref j hj]
  · -- Properties of any monic lift P ≡ Pbar (mod D)
    intro P _ _ hPbar
    have hPp_eq : P.map (Int.castRingHom (ZMod p)) = Pp := by
      ext k
      rw [Polynomial.coeff_map]
      have hcast : (Int.castRingHom (ZMod p)) =
          (ZMod.castHom (dvd_trans (dvd_mul_right p l) (dvd_mul_right (p * l) (ℓ ^ 2)))
            (ZMod p)).comp (Int.castRingHom (ZMod D)) := by ext; simp
      rw [hcast, RingHom.comp_apply, ← Polynomial.coeff_map, hPbar, hPbar_coeff, hproj_p]
    have hPl_eq : P.map (Int.castRingHom (ZMod l)) = Pl := by
      ext k
      rw [Polynomial.coeff_map]
      have hcast : (Int.castRingHom (ZMod l)) =
          (ZMod.castHom (dvd_trans (dvd_mul_left l p) (dvd_mul_right (p * l) (ℓ ^ 2)))
            (ZMod l)).comp (Int.castRingHom (ZMod D)) := by ext; simp
      rw [hcast, RingHom.comp_apply, ← Polynomial.coeff_map, hPbar, hPbar_coeff, hproj_l]
    have hPℓ_mod : ∀ k, P.coeff k ≡ Pℓ.coeff k [ZMOD (ℓ : ℤ) ^ 2] := by
      intro k
      have hcast : (Int.castRingHom (ZMod (ℓ ^ 2))) =
          (ZMod.castHom (dvd_mul_left (ℓ ^ 2) (p * l)) (ZMod (ℓ ^ 2))).comp
            (Int.castRingHom (ZMod D)) := by ext; simp
      have hEq : (P.coeff k : ZMod (ℓ ^ 2)) = (Pℓ.coeff k : ZMod (ℓ ^ 2)) := by
        calc (P.coeff k : ZMod (ℓ ^ 2))
            = (Int.castRingHom (ZMod (ℓ ^ 2))) (P.coeff k) := rfl
          _ = ZMod.castHom (dvd_mul_left (ℓ ^ 2) (p * l)) (ZMod (ℓ ^ 2))
                ((P.map (Int.castRingHom (ZMod D))).coeff k) := by
              rw [hcast, RingHom.comp_apply, Polynomial.coeff_map]
          _ = (Pℓ.coeff k : ZMod (ℓ ^ 2)) := by rw [hPbar, hPbar_coeff, hproj_ℓ2]
      rw [ZMod.intCast_eq_intCast_iff] at hEq
      exact_mod_cast hEq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hPp_eq]; exact hPp_irred
    · -- gcd(P(0), q) = 1 since p ∤ P(0) (as P mod p is irreducible of degree g ≥ 3)
      have hP0_ne : ((P.eval 0 : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        have heval : Pp.eval 0 = 0 := by
          rw [← hPp_eq, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
            Polynomial.coeff_zero_eq_eval_zero]
          exact h0
        have hXdvd : Polynomial.X ∣ Pp := Polynomial.X_dvd_iff.mpr (by
          rw [Polynomial.coeff_zero_eq_eval_zero]; exact heval)
        obtain ⟨Q, hQ⟩ := hXdvd
        rcases hPp_irred.isUnit_or_isUnit hQ with hXu | hQu
        · exact Polynomial.not_isUnit_X hXu
        · have hQdeg : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hQu
          have hPpdeg1 : Pp.natDegree ≤ 1 := by
            rw [hQ]
            calc (Polynomial.X * Q).natDegree
                ≤ (Polynomial.X : Polynomial (ZMod p)).natDegree + Q.natDegree :=
                  Polynomial.natDegree_mul_le
              _ = 1 := by simp [hQdeg]
          omega
      have hp_ndvd : ¬ ((p : ℤ) ∣ P.eval 0) := by
        intro hd
        exact hP0_ne ((ZMod.intCast_zmod_eq_zero_iff_dvd (P.eval 0) p).mpr hd)
      have hcop_p : Nat.Coprime (P.eval 0).natAbs p := by
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hd
        exact hp_ndvd (Int.ofNat_dvd_left.mpr hd)
      rw [Int.gcd, hq]
      exact hcop_p.pow_right r
    · exact ⟨Ql, hQl_monic, hQl_deg, hQl_irred, hPl_eq⟩
    · exact hPℓ_res P hPℓ_mod

end InfoTheory.PaperProofs.IharaConstantPpavSimplex
