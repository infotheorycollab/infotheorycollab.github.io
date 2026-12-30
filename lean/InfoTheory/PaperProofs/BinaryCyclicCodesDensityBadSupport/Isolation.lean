import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.LargeG

/-!
# Theorem 3, Step 3: order isolation

Deterministic part of the density theorem.  If `p₁, …, p_k` are primes exactly dividing `N`,
`p_i > 16`, `p_i ≡ 3, 5, 7 (mod 8)`, and no odd prime `ℓ ∣ p_i - 1` divides `q - 1` for another
prime `q ∣ N` or satisfies `ℓ² ∣ N`, then every nonzero binary cyclic code of length `N` has
`Rδ ≤ ∏_i (1 - 1/Q_i + 1/p_i)` with `Q_i = 4, 16, 2` for `p_i ≡ 3, 5, 7 (mod 8)`.
-/

open Finset

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

noncomputable section
open Classical
open scoped Function

/-- The class constant `Q(p) = 4, 16, 2` for `p ≡ 3, 5, 7 (mod 8)`. -/
def Qcls (p : ℕ) : ℕ := if p % 8 = 7 then 2 else if p % 8 = 3 then 4 else 16

/-- The isolation condition of Step 3. -/
def Isolated (N p : ℕ) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ p - 1 →
    (∀ q : ℕ, q.Prime → q ∣ N → q ≠ p → ¬ ℓ ∣ q - 1) ∧ ¬ ℓ ^ 2 ∣ N

lemma two_pow_totient_eq_one {M : ℕ} (hM : Odd M) : (2 : ZMod M) ^ Nat.totient M = 1 := by
  have hc : Nat.Coprime 2 M := Nat.coprime_two_left.mpr hM
  have := ZMod.pow_totient (ZMod.unitOfCoprime 2 hc)
  have h2 := congrArg Units.val this
  rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at h2
  exact_mod_cast h2

/-- A prime dividing `ord_M(2)` divides `q - 1` for some prime `q ∣ M`, or `ℓ² ∣ M`. -/
lemma prime_dvd_ordTwo {M : ℕ} (hM : Odd M) {ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ ∣ ordTwo M) :
    (∃ q, q.Prime ∧ q ∣ M ∧ ℓ ∣ q - 1) ∨ ℓ ^ 2 ∣ M := by
  have hM0 : M ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hM)
  have h1 : ordTwo M ∣ Nat.totient M := ordTwo_dvd_iff.mpr (two_pow_totient_eq_one hM)
  have h2 := h.trans h1
  rw [Nat.totient_eq_prod_factorization hM0, Finsupp.prod, Nat.support_factorization] at h2
  obtain ⟨q, hq, hdvd⟩ := (Prime.dvd_finsetProd_iff hℓ.prime _).mp h2
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  rcases (Nat.Prime.dvd_mul hℓ).mp hdvd with h3 | h3
  · right
    have hk : q ^ (M.factorization q - 1) ≠ 1 := by
      intro h4; rw [h4] at h3; exact hℓ.one_lt.ne' (Nat.dvd_one.mp h3)
    have hk2 : 2 ≤ M.factorization q := by
      by_contra hlt
      apply hk
      have : M.factorization q - 1 = 0 := by omega
      rw [this, pow_zero]
    have hlq : ℓ = q := (Nat.prime_dvd_prime_iff_eq hℓ hqp).mp (hℓ.dvd_of_dvd_pow h3)
    subst hlq
    exact (Nat.pow_dvd_pow ℓ hk2).trans (Nat.ordProj_dvd M ℓ)
  · left
    exact ⟨q, hqp, Nat.dvd_of_mem_primeFactors hq, h3⟩

lemma two_ne_zero_zmod_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp this)

lemma ordTwo_dvd_sub_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ordTwo p ∣ p - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact ZMod.orderOf_dvd_card_sub_one (two_ne_zero_zmod_prime hp2)

lemma ordTwo_dvd_half {p : ℕ} (hp : p.Prime) (h7 : p % 8 = 7) : ordTwo p ∣ p / 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hsq : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr h7)
  exact ordTwo_dvd_iff.mpr ((ZMod.euler_criterion p (two_ne_zero_zmod_prime hp2)).mp hsq)

/-- If `g ∣ ord_p(2)` has no odd prime factor, then `2^g ≤ Q(p)`. -/
lemma two_pow_le_Qcls {p : ℕ} (hp : p.Prime) (hcls : p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7)
    {g : ℕ} (hg : g ∣ ordTwo p) (hodd : ∀ ℓ, ℓ.Prime → ℓ ≠ 2 → ¬ ℓ ∣ g) :
    2 ^ g ≤ Qcls p := by
  have hp2 : p ≠ 2 := by omega
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd g with ⟨j, hj⟩ | ⟨ℓ, hℓ, hℓg, hℓo⟩
  · subst hj
    have hsub := hg.trans (ordTwo_dvd_sub_one hp hp2)
    unfold Qcls
    rcases hcls with h | h | h
    · have hj1 : j ≤ 1 := by
        by_contra hj
        have : 4 ∣ p - 1 := (Nat.pow_dvd_pow 2 (show 2 ≤ j by omega)).trans hsub
        omega
      have : 2 ^ j ≤ 2 := by
        calc 2 ^ j ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hj1
          _ = 2 := by norm_num
      rw [if_neg (show ¬ p % 8 = 7 by omega), if_pos h]
      calc 2 ^ 2 ^ j ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) this
        _ = 4 := by norm_num
    · have hj1 : j ≤ 2 := by
        by_contra hj
        have : 8 ∣ p - 1 := (Nat.pow_dvd_pow 2 (show 3 ≤ j by omega)).trans hsub
        omega
      have : 2 ^ j ≤ 4 := by
        calc 2 ^ j ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hj1
          _ = 4 := by norm_num
      rw [if_neg (show ¬ p % 8 = 7 by omega), if_neg (show ¬ p % 8 = 3 by omega)]
      calc 2 ^ 2 ^ j ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) this
        _ = 16 := by norm_num
    · have hhalf := hg.trans (ordTwo_dvd_half hp h)
      have hj0 : j = 0 := by
        by_contra hj
        have : 2 ∣ p / 2 := (dvd_pow_self 2 hj).trans hhalf
        omega
      subst hj0
      rw [if_pos h]; norm_num
  · exact absurd hℓg (hodd ℓ hℓ (by rintro rfl; exact (Nat.not_even_iff_odd.mpr hℓo) even_two))

lemma Qcls_ge_two (p : ℕ) : 2 ≤ Qcls p := by unfold Qcls; split_ifs <;> norm_num

lemma Qcls_le (p : ℕ) : Qcls p ≤ 16 := by unfold Qcls; split_ifs <;> norm_num

/-- `2^{ord_p(2)} > p`. -/
lemma lt_two_pow_ordTwo {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p < 2 ^ ordTwo p := by
  have h1 : p ∣ 2 ^ ordTwo p - 1 := by
    rw [← CharP.cast_eq_zero_iff (ZMod p) p, Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    rw [show (2 : ZMod p) ^ ordTwo p = 1 from pow_orderOf_eq_one _, sub_self]
  have h2 : 0 < 2 ^ ordTwo p - 1 := by
    haveI : NeZero p := ⟨hp.ne_zero⟩
    have := ordTwo_pos (n := p) (hp.eq_two_or_odd'.resolve_left hp2)
    have : 2 ≤ 2 ^ ordTwo p := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ ordTwo p := Nat.pow_le_pow_right (by norm_num) this
    omega
  have := Nat.le_of_dvd h2 h1
  omega

/-- Local estimate at an isolated prime: `E[β] ≤ 1 - 2^{-g} + 1/p` when `g ∣ ord_p(2)` and
`2^g ≤ p`. -/
lemma meanBeta_prime_le {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) {g : ℕ} (hg0 : 0 < g)
    (hg : g ∣ ordTwo p) (hgp : 2 ^ g ≤ p) :
    meanBeta p g ≤ 1 - 1 / (2 : ℝ) ^ g + 1 / p := by
  have hodd : Odd p := hp.eq_two_or_odd'.resolve_left hp2
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  set Q : ℝ := (2 : ℝ) ^ g with hQ
  have hQ2 : 2 ≤ Q := two_le_two_pow hg0
  -- bound at units
  have hunit : ∀ y : ZMod p, y ≠ 0 → betaLoc p g y ≤ (1 - 1 / Q) / (1 - 1 / (p : ℝ)) := by
    intro y hy
    have hcop : Nat.Coprime y.val p := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro hd
      apply hy
      rw [← ZMod.natCast_zmod_val y, ZMod.natCast_eq_zero_iff]; exact hd
    have ht : tildeB p y = p := tildeB_of_coprime hcop
    have hh : hLoc p g y = g := by
      unfold hLoc; rw [ht]; exact Nat.gcd_eq_left hg
    have hr : rLoc p g y = ordTwo p / g := by unfold rLoc; rw [ht, hh]
    have h1 := beta_le_ratio hodd g y
    rw [hh, hr] at h1
    have hpow : ((2 : ℝ) ^ g) ^ (ordTwo p / g) = 2 ^ ordTwo p := by
      rw [← pow_mul, Nat.mul_div_cancel' hg]
    rw [hpow] at h1
    refine h1.trans ?_
    have hlt : (p : ℝ) < 2 ^ ordTwo p := by exact_mod_cast lt_two_pow_ordTwo hp hp2
    have hA : 0 ≤ 1 - 1 / Q := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hB : 0 < 1 - 1 / (p : ℝ) := by
      rw [sub_pos, div_lt_one hppos]; exact hp1
    have hC : 1 - 1 / (p : ℝ) ≤ 1 - 1 / (2 : ℝ) ^ ordTwo p := by
      apply sub_le_sub_left
      exact one_div_le_one_div_of_le hppos hlt.le
    exact div_le_div_of_nonneg_left hA hB hC
  unfold meanBeta
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
  have hsum : ∑ y ∈ univ.erase (0 : ZMod p), betaLoc p g y ≤
      ((p : ℝ) - 1) * ((1 - 1 / Q) / (1 - 1 / (p : ℝ))) := by
    calc ∑ y ∈ univ.erase (0 : ZMod p), betaLoc p g y
        ≤ ∑ _y ∈ univ.erase (0 : ZMod p), (1 - 1 / Q) / (1 - 1 / (p : ℝ)) :=
          Finset.sum_le_sum fun y hy => hunit y (ne_of_mem_erase hy)
      _ = ((p : ℝ) - 1) * ((1 - 1 / Q) / (1 - 1 / (p : ℝ))) := by
          rw [Finset.sum_const, card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card,
            nsmul_eq_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
  have h0 := beta_le_one hodd g (0 : ZMod p)
  have hp1' : (p : ℝ) - 1 ≠ 0 := by linarith
  have hQ0 : Q ≠ 0 := by linarith
  have heq : ((p : ℝ) - 1) * ((1 - 1 / Q) / (1 - 1 / (p : ℝ))) = p * (1 - 1 / Q) := by
    field_simp <;> ring
  rw [heq] at hsum
  calc 1 / (p : ℝ) * (betaLoc p g 0 + ∑ y ∈ univ.erase (0 : ZMod p), betaLoc p g y)
      ≤ 1 / (p : ℝ) * (1 + p * (1 - 1 / Q)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    _ = 1 - 1 / Q + 1 / p := by field_simp <;> ring

/-- **Theorem 3, Step 3 (order isolation).** -/
theorem isolation_bound {N : ℕ} [NeZero N] (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ∣ N ∧ ¬ p ^ 2 ∣ N ∧ 16 < p ∧
      (p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) ∧ Isolated N p)
    (C : CyclicCode N) (hC : C.IsNonzero) :
    C.rate * C.relDist ≤ ∏ p ∈ P, (1 - 1 / (Qcls p : ℝ) + 1 / p) := by
  obtain ⟨a, m, hm, hN⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne N)
  have hm0 : m ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hm
  have hpr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hp2 : ∀ p ∈ P, p ≠ 2 := fun p hp => by have := (hP p hp).2.2.2.1; omega
  have hpm : ∀ p ∈ P, p ∣ m := by
    intro p hp
    have h1 : p ∣ 2 ^ a * m := hN ▸ (hP p hp).2.1
    rcases (Nat.Prime.dvd_mul (hpr p hp)).mp h1 with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq (hpr p hp) Nat.prime_two).mp
        ((hpr p hp).dvd_of_dvd_pow h)) (hp2 p hp)
    · exact h
  have hprodP : ∏ p ∈ P, p ∣ m := by
    exact prod_dvd_of_pairwise_coprime P id
      (fun p hp q hq hpq => (Nat.coprime_primes (hpr p hp) (hpr q hq)).mpr hpq) m hpm
  set b0 := m / ∏ p ∈ P, p with hb0
  have hmb : m = b0 * ∏ p ∈ P, p := (Nat.div_mul_cancel hprodP).symm
  let b : Option P → ℕ := fun i => match i with
    | none => b0
    | some p => p.1
  have hprod : ∏ i, b i = m := by
    rw [Fintype.prod_option]
    simp only [b]
    rw [Finset.prod_coe_sort P (fun p => p)]; exact hmb.symm
  have hNm : N = 2 ^ a * ∏ i, b i := by rw [hprod]; exact hN
  have hsq : ∀ p ∈ P, ¬ p ∣ b0 := by
    intro p hp hd
    apply (hP p hp).2.2.1
    have : p * p ∣ m := by
      rw [hmb]; exact Nat.mul_dvd_mul hd (Finset.dvd_prod_of_mem id hp)
    rw [pow_two, hN]
    exact this.trans (Dvd.intro_left _ rfl)
  have hcop : Pairwise (Nat.Coprime on b) := by
    intro i j hij
    match i, j with
    | none, none => exact absurd rfl hij
    | none, some q =>
      show Nat.Coprime b0 q.1
      exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (hpr q.1 q.2)).mpr (hsq q.1 q.2))
    | some p, none =>
      show Nat.Coprime p.1 b0
      exact (Nat.Prime.coprime_iff_not_dvd (hpr p.1 p.2)).mpr (hsq p.1 p.2)
    | some p, some q =>
      show Nat.Coprime p.1 q.1
      exact (Nat.coprime_primes (hpr p.1 p.2) (hpr q.1 q.2)).mpr
        (fun h => hij (congrArg some (Subtype.ext h)))
  have hodd : Odd (∏ i, b i) := hprod ▸ hm
  subst hNm
  haveI : NeZero (∏ i, b i) := ⟨by rw [hprod]; exact hm0⟩
  haveI : ∀ i, NeZero (b i) := ne_zero_of_prod b
  obtain ⟨hD, hR, hδ⟩ := odd_reduction C hC
  have h1 : C.rate * C.relDist ≤ (oddCode C).rate * (oddCode C).relDist :=
    mul_le_mul hR hδ C.relDist_nonneg (C.rate_nonneg.trans hR)
  refine h1.trans ((rate_relDist_le_prod b hcop hodd _).trans ?_)
  have hM0 : ∀ i, 0 ≤ meanBeta (b i) (gFac b i) := fun i => meanBeta_nonneg _
  have hMle : ∀ i, meanBeta (b i) (gFac b i) ≤
      (match i with
        | none => (1 : ℝ)
        | some p => 1 - 1 / (Qcls p.1 : ℝ) + 1 / p.1) := by
    intro i
    cases i with
    | none =>
      exact @meanBeta_le_one (b none) (ne_zero_of_prod b none) (odd_of_prod b hodd none) _
    | some p =>
      show _ ≤ 1 - 1 / (Qcls p.1 : ℝ) + 1 / p.1
      obtain ⟨hpp, hpN, hpsq, hp16, hcls, hiso⟩ := hP p.1 p.2
      have hpne2 : p.1 ≠ 2 := hp2 p.1 p.2
      haveI : NeZero p.1 := ⟨hpp.ne_zero⟩
      have hbsome : b (some p) = p.1 := rfl
      set g := gFac b (some p) with hgdef
      have hgdvd : g ∣ ordTwo p.1 := gFac_dvd b (some p)
      have hg0 : 0 < g := gFac_pos b hodd (some p)
      -- no odd prime divides `g`
      have hnoodd : ∀ ℓ, ℓ.Prime → ℓ ≠ 2 → ¬ ℓ ∣ g := by
        intro ℓ hℓ hℓ2 hℓg
        have hℓp : ℓ ∣ p.1 - 1 := (hℓg.trans hgdvd).trans (ordTwo_dvd_sub_one hpp hpne2)
        obtain ⟨hq, hsq2⟩ := hiso ℓ hℓ hℓ2 hℓp
        have hℓM : ℓ ∣ ordTwo ((∏ j, b j) / b (some p)) := hℓg.trans (Nat.gcd_dvd_right _ _)
        have hMdvd : (∏ j, b j) / b (some p) ∣ ∏ j, b j := Nat.div_dvd_of_dvd
          (Finset.dvd_prod_of_mem b (mem_univ (some p)))
        have hModd : Odd ((∏ j, b j) / b (some p)) := Odd.of_dvd_nat hodd hMdvd
        have hMN : (∏ j, b j) / b (some p) ∣ 2 ^ a * ∏ j, b j := hMdvd.trans (Dvd.intro_left _ rfl)
        rcases prime_dvd_ordTwo hModd hℓ hℓM with ⟨q, hqp, hqM, hℓq⟩ | h2
        · have hqp' : q ≠ p.1 := by
            intro hqe
            -- `p ∣ m / p` would give `p² ∣ N`
            apply hpsq
            have hpd : p.1 ∣ (∏ j, b j) / b (some p) := by rw [← hqe]; exact hqM
            have hpdvd : b (some p) ∣ ∏ j, b j := Finset.dvd_prod_of_mem b (mem_univ (some p))
            have h3 := Nat.mul_dvd_mul_left (b (some p)) hpd
            rw [Nat.mul_div_cancel' hpdvd] at h3
            rw [pow_two]
            exact h3.trans (Dvd.intro_left _ rfl)
          exact hq q hqp (hqM.trans hMN) hqp' hℓq
        · exact hsq2 (h2.trans hMN)
      have hQ := two_pow_le_Qcls hpp hcls hgdvd hnoodd
      have hgp : 2 ^ g ≤ p.1 := hQ.trans ((Qcls_le p.1).trans hp16.le)
      have h1 := meanBeta_prime_le hpp hpne2 hg0 hgdvd hgp
      change meanBeta p.1 g ≤ _
      refine h1.trans ?_
      have : (2 : ℝ) ^ g ≤ Qcls p.1 := by exact_mod_cast hQ
      have h2g : (0 : ℝ) < 2 ^ g := by positivity
      have : 1 / (Qcls p.1 : ℝ) ≤ 1 / (2 : ℝ) ^ g := one_div_le_one_div_of_le h2g this
      linarith
  calc ∏ i, meanBeta (b i) (gFac b i)
      ≤ ∏ i : Option P, (match i with
          | none => (1 : ℝ)
          | some p => 1 - 1 / (Qcls p.1 : ℝ) + 1 / p.1) :=
        Finset.prod_le_prod₀ (fun i _ => hM0 i) (fun i _ => hMle i)
    _ = ∏ p ∈ P, (1 - 1 / (Qcls p : ℝ) + 1 / p) := by
        rw [Fintype.prod_option, one_mul]
        exact Finset.prod_coe_sort P (fun p => (1 - 1 / (Qcls p : ℝ) + 1 / p))

end

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad
