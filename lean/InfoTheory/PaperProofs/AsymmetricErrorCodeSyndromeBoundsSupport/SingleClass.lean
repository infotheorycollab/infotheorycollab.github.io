import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Asymptotics

/-!
# Theorem 4(1) bootstrap, Theorem 4(3) and the asymptotic form of Theorem 5
-/

open Finset Real

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds

/-! ### Theorem 5, asymptotic form -/

/-- **Theorem 5, asymptotic form** (assuming Bennett et al. for primes `≡ 1 (mod 4)`). For every
`ε > 0` and all large `n`, the least-prime construction gives a nonadmissible cyclic tuple of
length `n` with a valid class of size at least `(1/2 - ε) 2^n/n^2`. -/
theorem thm5_asymptotic (hB : BMOR_theta_4_1) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ n : ℕ,
    N0 ≤ n → ∃ p : ℕ, ∃ _ : Fact p.Prime, p % 4 = 1 ∧ 13 ≤ p ∧ n ≤ p + 2 ∧
      IsAddCyclic (CyclicHalf.GG p) ∧ ∃ a : ℕ ⊕ Fin 4 → CyclicHalf.GG p,
        (CyclicHalf.UU n).card = n ∧ ¬ Admissible a (CyclicHalf.UU n) ∧
        ∃ s, IsTwoAEC (fiber a (CyclicHalf.UU n) s) ∧
          (1 / 2 - ε) * 2 ^ n ≤ (n : ℝ) ^ 2 * (fiber a (CyclicHalf.UU n) s).card := by
  obtain ⟨X0, hX0⟩ := bmor_short hB ε hε
  refine ⟨max 13 ⌈X0⌉₊, fun n hn => ?_⟩
  have hn13 : 13 ≤ n := (le_max_left _ _).trans hn
  have hX : X0 ≤ (n : ℝ) := (Nat.le_ceil X0).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  obtain ⟨p, hp, hp4, hp1, hp2⟩ := hX0 n hX
  haveI hF : Fact p.Prime := ⟨hp⟩
  have hpn : n < p := by exact_mod_cast hp1
  obtain ⟨hcyc, -, a, hcard, hna, -, -, s, hs, hbound⟩ :=
    CyclicHalf.thm5_finite (p := p) hp4 (by omega) n (by omega) (by omega)
  refine ⟨p, hF, hp4, by omega, by omega, hcyc, a, hcard, hna, s, hs, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hQ : ((p : ℝ)) ^ 2 ≤ (1 + ε) ^ 2 * (n : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ hp0.le hp2 2; nlinarith
  have hb : (2 : ℝ) ^ n ≤ (p : ℝ) ^ 2 * (2 * (fiber a (CyclicHalf.UU n) s).card) := by
    have h1 : 2 * p * (p - 1) ≤ p ^ 2 * 2 := by
      rw [sq]; have := Nat.sub_le p 1; nlinarith
    have h2 : 2 ^ n ≤ p ^ 2 * 2 * (fiber a (CyclicHalf.UU n) s).card :=
      hbound.trans (Nat.mul_le_mul_right _ h1)
    have h3 : ((2 ^ n : ℕ) : ℝ) ≤ ((p ^ 2 * 2 * (fiber a (CyclicHalf.UU n) s).card : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h3; linarith
  have h := lower_conv hn0 hε.le (by positivity) hQ hb (by positivity) (by positivity)
  linarith

/-! ### Theorem 4(1): the bootstrap -/

variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem boot_core (a : ι → G) (U : Finset ι) (s : G) (hn : 150000 ≤ U.card)
    (hV : IsTwoAEC (fiber a U s)) (l : List (Finset ι × Finset ι)) (hl : IsDisjFam a U l) :
    (U.card : ℝ) ^ 2 * mu a U s ≤ (7 / 8 : ℝ) ^ l.length * (2 + 200000 * (log U.card / U.card)) ∨
    (U.card : ℝ) ^ 2 * mu a U s ≤ 1 / U.card := by
  set n : ℝ := (U.card : ℝ) with hndef
  have hnr : (150000 : ℝ) ≤ n := by rw [hndef]; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  have h192 := log_small hnr
  have hlog9 : 9 < log n := nine_lt_log (by linarith)
  obtain ⟨l', hl', hlen, -, -, hadmJ⟩ := exists_maximal_extension l hl
  set J := U \ famSupp l' with hJdef
  have hDU : famSupp l' ⊆ U := famSupp_subset hl'
  have hdel := thm4_deletion l' hl' s hV
  have hP0 := Pstar_nonneg (a := a) (U := J)
  have hP1 := Pstar_le_one (a := a) (U := J)
  have h780 : 0 ≤ (7 / 8 : ℝ) ^ l'.length := by positivity
  by_cases hcase : 24 * log n ≤ l'.length
  · right
    have h3 := pow_seven_eighths_le (by linarith) hcase
    have : mu a U s ≤ (n ^ 3)⁻¹ := by
      calc mu a U s ≤ (7 / 8 : ℝ) ^ l'.length * Pstar a J := hdel
        _ ≤ (7 / 8 : ℝ) ^ l'.length * 1 := mul_le_mul_of_nonneg_left hP1 h780
        _ ≤ (n ^ 3)⁻¹ := by rw [mul_one]; exact h3
    calc n ^ 2 * mu a U s ≤ n ^ 2 * (n ^ 3)⁻¹ := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 / n := by field_simp
  · left
    push Not at hcase
    have hDc : ((famSupp l').card : ℝ) ≤ 4 * l'.length := by exact_mod_cast famSupp_card_le hl'
    have hJc : J.card + (famSupp l').card = U.card := by
      rw [hJdef, card_sdiff_of_subset hDU]; have := card_le_card hDU; omega
    set M : ℝ := (J.card : ℝ) with hMdef
    have hJr : M + (famSupp l').card = n := by rw [hMdef, hndef]; exact_mod_cast hJc
    have hm1 : n - 96 * log n ≤ M := by linarith
    have hm2 : M ≤ n := by
      have : (0 : ℝ) ≤ (famSupp l').card := by positivity
      linarith
    have hm4 : 10 ^ 4 ≤ J.card := by
      have : (10 : ℝ) ^ 4 ≤ M := by linarith
      rw [hMdef] at this; exact_mod_cast this
    have hMr : (10 : ℝ) ^ 4 ≤ M := by rw [hMdef]; exact_mod_cast hm4
    obtain ⟨u, hu⟩ := exists_mu_eq_Pstar (a := a) (U := J)
    have hA := adm_upper hadmJ hm4 (lam := 2) (Or.inl rfl) u
    rw [← hMdef, hu] at hA
    have hM0 : 0 < M := by linarith
    have hPJ : Pstar a J / 2 ≤ 2 / 2 * (1 + 6300 * (log M / M)) / M ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hconv := convert_bound hnr hm1 hm2 (by norm_num) (by norm_num) hPJ
    have hnP : n ^ 2 * Pstar a J ≤ 2 + 200000 * (log n / n) := by linarith
    have hpow : (7 / 8 : ℝ) ^ l'.length ≤ (7 / 8 : ℝ) ^ l.length :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hlen
    calc n ^ 2 * mu a U s ≤ n ^ 2 * ((7 / 8 : ℝ) ^ l'.length * Pstar a J) :=
          mul_le_mul_of_nonneg_left hdel (by positivity)
      _ = (7 / 8 : ℝ) ^ l'.length * (n ^ 2 * Pstar a J) := by ring
      _ ≤ (7 / 8 : ℝ) ^ l'.length * (2 + 200000 * (log n / n)) :=
          mul_le_mul_of_nonneg_left hnP h780
      _ ≤ (7 / 8 : ℝ) ^ l.length * (2 + 200000 * (log n / n)) := by
          apply mul_le_mul_of_nonneg_right hpow
          have : 0 ≤ log n / n := logdiv_nonneg (by linarith)
          positivity

/-- **Theorem 4(1), bootstrap.** Fix `c, ε > 0`. For all large `n`, every valid class with
`|C_s(a)| ≥ c 2^n/n^2` satisfies `c ≤ (7/8)^q (2 + ε)` for every disjoint collision family of
size `q`; in particular every such family has size at most a constant `Q(c, ε)`, and deleting
at most `4Q` coordinates leaves an admissible subtuple. -/
theorem thm4_bootstrap (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) : ∃ N0 Q : ℕ,
    ∀ {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
      (a : ι → G) (U : Finset ι) (s : G), N0 ≤ U.card → IsTwoAEC (fiber a U s) →
      c ≤ (U.card : ℝ) ^ 2 * mu a U s →
      (∀ l : List (Finset ι × Finset ι), IsDisjFam a U l →
        c ≤ (7 / 8 : ℝ) ^ l.length * (2 + ε) ∧ l.length ≤ Q) ∧
      ∃ l : List (Finset ι × Finset ι), IsDisjFam a U l ∧ l.length ≤ Q ∧
        (famSupp l).card ≤ 4 * Q ∧ Admissible a (U \ famSupp l) := by
  obtain ⟨N0, hN0⟩ := exists_N0 (ε / 200000) (max 150000 (2 / c)) (by positivity)
  obtain ⟨Q, hQ⟩ := exists_pow_lt_of_lt_one (show 0 < c / (2 + ε) by positivity)
    (show (7 / 8 : ℝ) < 1 by norm_num)
  have hmain : ∀ {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
      (a : ι → G) (U : Finset ι) (s : G), N0 ≤ U.card → IsTwoAEC (fiber a U s) →
      c ≤ (U.card : ℝ) ^ 2 * mu a U s →
      ∀ l : List (Finset ι × Finset ι), IsDisjFam a U l →
        c ≤ (7 / 8 : ℝ) ^ l.length * (2 + ε) ∧ l.length ≤ Q := by
    intro ι G _ _ _ _ a U s hn hV hc' l hl
    obtain ⟨hB, h1, hz⟩ := hN0 U.card hn
    have hB1 : (150000 : ℝ) ≤ U.card := (le_max_left _ _).trans hB
    have hB2 : 2 / c ≤ (U.card : ℝ) := (le_max_right _ _).trans hB
    have hbig : 150000 ≤ U.card := by exact_mod_cast hB1
    have hn0 : (0 : ℝ) < U.card := by linarith
    have hbound : c ≤ (7 / 8 : ℝ) ^ l.length * (2 + ε) := by
      rcases boot_core a U s hbig hV l hl with h | h
      · have : 2 + 200000 * (log U.card / U.card) ≤ 2 + ε := by
          have := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 200000)
          rw [mul_div_cancel₀ _ (by norm_num)] at this; linarith
        exact hc'.trans (h.trans (mul_le_mul_of_nonneg_left this (by positivity)))
      · exfalso
        have h2 : 1 / (U.card : ℝ) ≤ c / 2 := by
          rw [div_le_div_iff₀ hn0 (by norm_num)]
          rw [div_le_iff₀ hc] at hB2; linarith
        linarith
    refine ⟨hbound, ?_⟩
    by_contra hlt
    push Not at hlt
    have : (7 / 8 : ℝ) ^ l.length ≤ (7 / 8 : ℝ) ^ Q :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt.le
    have h3 : (7 / 8 : ℝ) ^ l.length * (2 + ε) < c := by
      rw [lt_div_iff₀ (by positivity)] at hQ
      nlinarith
    linarith
  refine ⟨N0, Q, fun a U s hn hV hc' => ⟨hmain a U s hn hV hc', ?_⟩⟩
  obtain ⟨l, hl, -, -, -, hadm⟩ := exists_maximal_extension (a := a) (U := U) [] trivial
  have hQl := (hmain a U s hn hV hc' l hl).2
  exact ⟨l, hl, hQl, (famSupp_card_le hl).trans (by omega), hadm⟩

/-! ### Theorem 4(3) -/

/-- A prime `q` with `n + 1 < q ≤ (1 + t) n`, together with the two admissible constructions of
length `n` and their large classes. -/
theorem prime_setup (hP : ShortIntervalPrimes) (t : ℝ) (ht : 0 < t) : ∃ N1 : ℕ, ∀ n : ℕ,
    N1 ≤ n → ∃ q : ℕ, ∃ _ : Fact q.Prime, q ≠ 2 ∧ n + 1 < q ∧ (q : ℝ) ≤ (1 + t) * n ∧
      Admissible (parab q) (Icc 1 n) ∧ Odd (Fintype.card (ZMod q × ZMod q)) ∧
      (∃ s, 2 ^ n ≤ q ^ 2 * (fiber (parab q) (Icc 1 n) s).card) ∧
      ∃ g : ZMod q, orderOf g = q - 1 ∧ Admissible (expLab q 1 g) (Icc 1 n) ∧
        IsAddCyclic (ZMod (1 * (q - 1)) × ZMod q) ∧
        ∃ s, 2 ^ n ≤ q ^ 2 * (fiber (expLab q 1 g) (Icc 1 n) s).card := by
  obtain ⟨N1, hN1⟩ := prime_near hP (t / 2) (by positivity)
  refine ⟨max N1 (⌈2 / t⌉₊ + 2), fun n hn => ?_⟩
  obtain ⟨q, hq, hq1, hq2⟩ := hN1 n ((le_max_left _ _).trans hn)
  haveI hF : Fact q.Prime := ⟨hq⟩
  have hn2 : ⌈2 / t⌉₊ + 2 ≤ n := (le_max_right _ _).trans hn
  have hnr : 2 / t + 1 ≤ (n : ℝ) := by
    have := Nat.le_ceil (2 / t)
    have h2 : ((⌈2 / t⌉₊ + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn2
    push_cast at h2; linarith
  have hq2' : (q : ℝ) ≤ (1 + t) * n := by
    have h1 : (1 : ℝ) + t / 2 ≤ t / 2 * n := by
      have := (div_le_iff₀ ht).1 (by linarith : 2 / t ≤ (n : ℝ) - 1)
      nlinarith
    nlinarith
  have hcon := thm1_constructions
  obtain ⟨hpa, hpodd, s1, hs1⟩ := hcon.1 q (by omega) n (by omega)
  obtain ⟨g, hg, hexp⟩ := hcon.2 q
  obtain ⟨hea, hecyc, s2, hs2⟩ := hexp n (by omega)
  refine ⟨q, hF, by omega, hq1, hq2', hpa, hpodd, ⟨s1, hs1⟩, g, hg, hea, hecyc, s2, ?_⟩
  refine hs2.trans (Nat.mul_le_mul_right _ ?_)
  rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem card_eq_mu_mul {a : ι → G} {U : Finset ι} (s : G) :
    ((fiber a U s).card : ℝ) = mu a U s * 2 ^ U.card := by
  unfold mu; field_simp

/-- **Theorem 4(3), `M_one = (1 + o(1)) M_all`** (assuming primes in short intervals). For every
`ε > 0` and all large `n` there is an admissible parabola tuple of length `n` in an odd-order
group with a class `C'` such that every valid class of length `n` is either the class of an
admissible tuple or has size at most `(1 + ε)|C'|`. -/
theorem thm4_equivalence (hP : ShortIntervalPrimes) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ,
    ∀ n : ℕ, N0 ≤ n → ∃ q : ℕ, ∃ _ : Fact q.Prime, q ≠ 2 ∧ n < q ∧
      Admissible (parab q) (Icc 1 n) ∧ Odd (Fintype.card (ZMod q × ZMod q)) ∧ ∃ s' : ZMod q × ZMod q,
      ∀ {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
        (a : ι → G) (U : Finset ι) (s : G), U.card = n → IsTwoAEC (fiber a U s) →
        Admissible a U ∨
          ((fiber a U s).card : ℝ) ≤ (1 + ε) * (fiber (parab q) (Icc 1 n) s').card := by
  set η := min ε 1 with hηdef
  have hη0 : 0 < η := lt_min hε one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηε : η ≤ ε := min_le_left _ _
  set t := η / 8 with htdef
  have ht : 0 < t := by positivity
  obtain ⟨N1, hN1⟩ := prime_setup hP t ht
  obtain ⟨N2, hN2⟩ := exists_N0 (t / 100000) 150000 (by positivity)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  obtain ⟨q, hF, hq2, hq1, hqle, hpa, hpodd, ⟨s1, hs1⟩, -⟩ := hN1 n ((le_max_left _ _).trans hn)
  obtain ⟨hB, h1, hz⟩ := hN2 n ((le_max_right _ _).trans hn)
  refine ⟨q, hF, hq2, by omega, hpa, hpodd, s1, fun a U s hU hV => ?_⟩
  by_cases hadm : Admissible a U
  · exact Or.inl hadm
  right
  subst hU
  have hbig : 150000 ≤ U.card := by exact_mod_cast hB
  have hc := cliff_large a U s hbig hadm hV (lam := 2) (Or.inl rfl)
  set n : ℝ := (U.card : ℝ) with hndef
  have hn0 : 0 < n := by linarith
  have hmu : n ^ 2 * mu a U s ≤ 1 + t := by
    have := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 100000)
    rw [mul_div_cancel₀ _ (by norm_num)] at this
    linarith
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hqsq : (q : ℝ) ^ 2 ≤ (1 + t) ^ 2 * n ^ 2 := by
    have := pow_le_pow_left₀ hq0 hqle 2; nlinarith
  have hs1r : (2 : ℝ) ^ U.card ≤ (q : ℝ) ^ 2 * ((fiber (parab q) (Icc 1 U.card) s1).card : ℝ) := by
    exact_mod_cast hs1
  set c' : ℝ := ((fiber (parab q) (Icc 1 U.card) s1).card : ℝ)
  have hc'0 : 0 ≤ c' := by positivity
  have hcard := card_eq_mu_mul (a := a) (U := U) s
  have hmu0 := mu_nonneg (a := a) (U := U) s
  have h2 : (0 : ℝ) < 2 ^ U.card := by positivity
  have key : n ^ 2 * (fiber a U s).card ≤ n ^ 2 * ((1 + t) ^ 3 * c') := by
    rw [hcard]
    calc n ^ 2 * (mu a U s * 2 ^ U.card) = (n ^ 2 * mu a U s) * 2 ^ U.card := by ring
      _ ≤ (1 + t) * 2 ^ U.card := mul_le_mul_of_nonneg_right hmu h2.le
      _ ≤ (1 + t) * ((1 + t) ^ 2 * n ^ 2 * c') := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact hs1r.trans (mul_le_mul_of_nonneg_right hqsq hc'0)
      _ = n ^ 2 * ((1 + t) ^ 3 * c') := by ring
  have key2 := le_of_mul_le_mul_left key (by positivity)
  have h7 : (1 + t) ^ 3 ≤ 1 + ε := by
    have : t ≤ 1 / 8 := by rw [htdef]; linarith
    nlinarith [mul_pos ht ht]
  exact key2.trans (mul_le_mul_of_nonneg_right h7 hc'0)

/-- **Theorem 4(3), exact cyclic and odd-order equalities** (assuming primes in short intervals).
For all large `n` there are admissible length-`n` tuples in an odd-order group (parabola) and in
a cyclic group (exponential labels) each having a class strictly larger than every valid class
of every nonadmissible length-`n` tuple over any cyclic or odd-order group. Hence
`M_one^cyc(n) = M_all^cyc(n)` and `M_one^odd(n) = M_all^odd(n)` for all large `n`. -/
theorem thm4_exact_cyc_odd (hP : ShortIntervalPrimes) : ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
    ∃ q : ℕ, ∃ _ : Fact q.Prime, q ≠ 2 ∧ n + 1 < q ∧
      Admissible (parab q) (Icc 1 n) ∧ Odd (Fintype.card (ZMod q × ZMod q)) ∧
      (∃ s' : ZMod q × ZMod q,
        ∀ {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
          (a : ι → G) (U : Finset ι) (s : G), (IsAddCyclic G ∨ Odd (Fintype.card G)) →
          U.card = n → IsTwoAEC (fiber a U s) → ¬ Admissible a U →
          (fiber a U s).card < (fiber (parab q) (Icc 1 n) s').card) ∧
      ∃ g : ZMod q, orderOf g = q - 1 ∧ Admissible (expLab q 1 g) (Icc 1 n) ∧
        IsAddCyclic (ZMod (1 * (q - 1)) × ZMod q) ∧
        ∃ s'' : ZMod (1 * (q - 1)) × ZMod q,
        ∀ {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
          (a : ι → G) (U : Finset ι) (s : G), (IsAddCyclic G ∨ Odd (Fintype.card G)) →
          U.card = n → IsTwoAEC (fiber a U s) → ¬ Admissible a U →
          (fiber a U s).card < (fiber (expLab q 1 g) (Icc 1 n) s'').card := by
  obtain ⟨N1, hN1⟩ := prime_setup hP (1 / 10) (by norm_num)
  obtain ⟨N2, hN2⟩ := exists_N0 (1 / 1000000) 150000 (by norm_num)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  obtain ⟨q, hF, hq2, hq1, hqle, hpa, hpodd, ⟨s1, hs1⟩, g, hg, hea, hecyc, s2, hs2⟩ :=
    hN1 n ((le_max_left _ _).trans hn)
  obtain ⟨hB, h1, hz⟩ := hN2 n ((le_max_right _ _).trans hn)
  have hnr : (0 : ℝ) < n := by linarith
  have hqsq : (q : ℝ) ^ 2 ≤ (1 + 1 / 10) ^ 2 * (n : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ q) hqle 2; nlinarith
  -- every nonadmissible valid class in a cyclic/odd group: `n^2 |C| ≤ (6/10) 2^n`
  have hsmall : ∀ {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
      (a : ι → G) (U : Finset ι) (s : G), (IsAddCyclic G ∨ Odd (Fintype.card G)) →
      U.card = n → IsTwoAEC (fiber a U s) → ¬ Admissible a U →
      (n : ℝ) ^ 2 * (fiber a U s).card ≤ 6 / 10 * 2 ^ n := by
    intro ι G _ _ _ _ a U s hG hU hV hna
    subst hU
    have hc := cliff_large a U s (by exact_mod_cast hB) hna hV (lam := 1) (Or.inr ⟨rfl, hG⟩)
    have hmu : (U.card : ℝ) ^ 2 * mu a U s ≤ 6 / 10 := by
      have := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 100000)
      linarith
    rw [card_eq_mu_mul s]
    have h2 : (0 : ℝ) < 2 ^ U.card := by positivity
    calc (U.card : ℝ) ^ 2 * (mu a U s * 2 ^ U.card) = ((U.card : ℝ) ^ 2 * mu a U s) * 2 ^ U.card :=
          by ring
      _ ≤ 6 / 10 * 2 ^ U.card := mul_le_mul_of_nonneg_right hmu h2.le
  have hlarge : ∀ c : ℕ, 2 ^ n ≤ q ^ 2 * c → 6 / 10 * (2 : ℝ) ^ n < (n : ℝ) ^ 2 * c := by
    intro c hc
    have hcr : (2 : ℝ) ^ n ≤ (q : ℝ) ^ 2 * c := by exact_mod_cast hc
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have hc0 : (0 : ℝ) ≤ c := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hqsq hc0]
  have hfinal : ∀ c d : ℕ, (n : ℝ) ^ 2 * d ≤ 6 / 10 * 2 ^ n → 2 ^ n ≤ q ^ 2 * c → d < c := by
    intro c d hd hc
    have := hd.trans_lt (hlarge c hc)
    have : (d : ℝ) < c := lt_of_mul_lt_mul_left this (by positivity)
    exact_mod_cast this
  refine ⟨q, hF, hq2, hq1, hpa, hpodd, ⟨s1, fun a U s hG hU hV hna =>
    hfinal _ _ (hsmall a U s hG hU hV hna) hs1⟩, g, hg, hea, hecyc, s2,
    fun a U s hG hU hV hna => hfinal _ _ (hsmall a U s hG hU hV hna) hs2⟩

/-! ### Theorem 4(3): Preparata separation -/

theorem four_mul_le_four_pow (k : ℕ) : 4 * k ≤ 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : k < 4 ^ k := Nat.lt_pow_self (by norm_num)
    rw [pow_succ]; omega

theorem preparata_size_identity (k : ℕ) :
    2 ^ (4 ^ k - 4 * k) * (4 ^ k) ^ 2 = 2 * 2 ^ (4 ^ k - 1) := by
  have h1 := four_mul_le_four_pow k
  have h4 : (4 : ℕ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
  rw [show (4 ^ k) ^ 2 = 2 ^ (4 * k) by rw [h4, ← pow_mul]; ring_nf]
  rw [← pow_add, Nat.sub_add_cancel h1, ← pow_succ']
  congr 1; omega

theorem card_symmDiff_eq (x y : Finset ι) : (symmDiff x y).card = (x \ y).card + (y \ x).card := by
  rw [symmDiff_def, sup_eq_union, card_union_of_disjoint disjoint_sdiff_sdiff]

/-- **Theorem 4(3), Preparata separation** (assuming the existence of extended Preparata codes).
For every `ε > 0` and all large `k`, the punctured Preparata code of length `n = 4^k - 1` is a
binary `2`-AEC code whose size is at least `(2 - ε)` times every valid syndrome class of length
`n` over any cyclic or odd-order group. -/
theorem preparata_separation (hPrep : PreparataCodes) (ε : ℝ) (hε : 0 < ε) : ∃ K0 : ℕ,
    ∀ k : ℕ, K0 ≤ k → ∃ C : Finset (Finset (Fin (4 ^ k))),
      (∀ x ∈ C, x ⊆ univ.erase ⟨0, pow_pos (by norm_num) k⟩) ∧
      (univ.erase (⟨0, pow_pos (by norm_num) k⟩ : Fin (4 ^ k))).card = 4 ^ k - 1 ∧
      IsTwoAEC C ∧ C.card = 2 ^ (4 ^ k - 4 * k) ∧
      ∀ {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
        (a : ι → G) (U : Finset ι) (s : G), (IsAddCyclic G ∨ Odd (Fintype.card G)) →
        U.card = 4 ^ k - 1 → IsTwoAEC (fiber a U s) →
        (2 - ε) * (fiber a U s).card ≤ C.card := by
  set η := min ε 1 with hηdef
  have hη0 : 0 < η := lt_min hε one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηε : η ≤ ε := min_le_left _ _
  obtain ⟨N0, hN0⟩ := exists_N0 (η / 1000000) 150000 (by positivity)
  refine ⟨max N0 2, fun k hk => ?_⟩
  have hk2 : 2 ≤ k := (le_max_right _ _).trans hk
  obtain ⟨C, hCcard, hCdist⟩ := hPrep k hk2
  set z0 : Fin (4 ^ k) := ⟨0, pow_pos (by norm_num) k⟩
  have hsd : ∀ x y : Finset (Fin (4 ^ k)),
      (symmDiff x y).card ≤ (symmDiff (x.erase z0) (y.erase z0)).card + 1 := by
    intro x y
    have : symmDiff x y ⊆ insert z0 (symmDiff (x.erase z0) (y.erase z0)) := by
      intro i hi
      by_cases h : i = z0
      · exact h ▸ mem_insert_self _ _
      · refine mem_insert_of_mem ?_
        simp only [mem_symmDiff, mem_erase] at hi ⊢
        tauto
    exact (card_le_card this).trans (card_insert_le _ _)
  have hinj : Set.InjOn (fun x : Finset (Fin (4 ^ k)) => x.erase z0) C := by
    intro x hx y hy hxy
    by_contra hne
    have h1 := hCdist x hx y hy hne
    have h2 := hsd x y
    simp only at hxy
    rw [hxy, symmDiff_self] at h2
    simp at h2; omega
  refine ⟨C.image (fun x => x.erase z0), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := mem_image.1 hx
    exact erase_subset_erase _ (subset_univ _)
  · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  · intro x hx y hy hxy
    obtain ⟨x0, hx0, rfl⟩ := mem_image.1 hx
    obtain ⟨y0, hy0, rfl⟩ := mem_image.1 hy
    have hne : x0 ≠ y0 := by rintro rfl; exact hxy rfl
    have h1 := hCdist x0 hx0 y0 hy0 hne
    have h2 := hsd x0 y0
    rw [card_symmDiff_eq (x0.erase z0) (y0.erase z0)] at h2
    unfold dA
    rw [le_max_iff]
    omega
  · rw [card_image_of_injOn hinj, hCcard]
  · intro ι G _ _ _ _ a U s hG hU hV
    rw [card_image_of_injOn hinj, hCcard]
    have hk' : k < 4 ^ k := Nat.lt_pow_self (by norm_num)
    have hnN : N0 ≤ U.card := by rw [hU]; have := (le_max_left _ _).trans hk; omega
    obtain ⟨hB, h1, hz⟩ := hN0 U.card hnN
    have hup := valid_upper a U s (by exact_mod_cast hB) hV (lam := 1) (Or.inr ⟨rfl, hG⟩)
    set n : ℝ := (U.card : ℝ) with hndef
    have hn0 : 0 < n := by linarith
    have hlog1 : 1 ≤ log n := by
      have := nine_lt_log (show (10 : ℝ) ^ 4 ≤ n by linarith); linarith
    have hz1 : 1 / n ≤ log n / n := div_le_div_of_nonneg_right hlog1 hn0.le
    -- `|C| (n+1)^2 = 2 · 2^n`
    have hid := preparata_size_identity k
    have hn1 : (n + 1) = ((4 ^ k : ℕ) : ℝ) := by
      rw [hndef, hU]; have : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
      push_cast [Nat.cast_sub this]; ring
    have hidr : ((2 ^ (4 ^ k - 4 * k) : ℕ) : ℝ) * (n + 1) ^ 2 = 2 * 2 ^ U.card := by
      rw [hn1, hU]; exact_mod_cast hid
    have hcard := card_eq_mu_mul (a := a) (U := U) s
    set m := mu a U s
    have hm0 : 0 ≤ m := mu_nonneg s
    set w := log n / n with hwdef
    have hw0 : 0 ≤ w := by positivity
    have hP2 : (0 : ℝ) < 2 ^ U.card := by positivity
    -- `(n+1)^2 ≤ n^2 (1 + 3w)`
    have hsq : (n + 1) ^ 2 ≤ n ^ 2 * (1 + 3 * w) := by
      have : n * 1 ≤ n ^ 2 * w := by
        have := mul_le_mul_of_nonneg_left hz1 (by positivity : (0 : ℝ) ≤ n ^ 2)
        rw [hwdef]; field_simp at this ⊢; nlinarith
      nlinarith
    have hfac : (2 - ε) * (1 + 200000 * w) * (1 + 3 * w) ≤ 2 := by
      have hw : w ≤ η / 1000000 := hz
      have : (2 - ε) ≤ 2 - η := by linarith
      by_cases hneg : 2 - ε < 0
      · have : 0 ≤ (1 + 200000 * w) * (1 + 3 * w) := by positivity
        nlinarith
      · push Not at hneg
        have e1 : (1 + 200000 * w) * (1 + 3 * w) ≤ 1 + η / 2 := by nlinarith
        nlinarith
    -- assemble
    have hlhs : (2 - ε) * (m * 2 ^ U.card) * (n + 1) ^ 2 ≤ 2 * 2 ^ U.card * n ^ 2 * m * 0 +
        (2 - ε) * (1 + 200000 * w) * (1 + 3 * w) * 2 ^ U.card ∨ 2 - ε < 0 := by
      by_cases hneg : 2 - ε < 0
      · exact Or.inr hneg
      · left
        push Not at hneg
        have hA : m * (n + 1) ^ 2 ≤ (n ^ 2 * m) * (1 + 3 * w) := by
          nlinarith [mul_le_mul_of_nonneg_left hsq hm0]
        have hB' : (n ^ 2 * m) * (1 + 3 * w) ≤ (1 + 200000 * w) * (1 + 3 * w) :=
          mul_le_mul_of_nonneg_right hup (by positivity)
        have := mul_le_mul_of_nonneg_left (hA.trans hB') (mul_nonneg hneg hP2.le)
        nlinarith
    rw [hcard]
    have hfinal : (2 - ε) * (m * 2 ^ U.card) * (n + 1) ^ 2 ≤
        ((2 ^ (4 ^ k - 4 * k) : ℕ) : ℝ) * (n + 1) ^ 2 := by
      rw [hidr]
      rcases hlhs with h | h
      · have := mul_le_mul_of_nonneg_right hfac hP2.le
        linarith
      · have : 0 ≤ m * 2 ^ U.card * (n + 1) ^ 2 := by positivity
        nlinarith
    push_cast at hfinal ⊢
    exact le_of_mul_le_mul_right hfinal (by positivity)

end InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds
