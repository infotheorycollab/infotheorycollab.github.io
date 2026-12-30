import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.CitedInputs

/-! Step 1 of Theorem 3, deterministic part: Brun's pure sieve.

For the odd primes `ℓ ≤ Y` and an odd truncation level `J`, the Bonferroni
inequality, the Chinese remainder theorem and `φ(8d) = 4φ(d)` turn the
`Y`-sieved prime sum into a signed sum of progression sums `ψ(t; 8d, r_{a,d})`.
The main term is compared with `W(Y) = ∏ (1 - 1/(ℓ-1))` through Rankin's trick,
and `ψ` is compared with `θ` through Chebyshev's bound on prime powers. -/

noncomputable section

open Real Finset ArithmeticFunction

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

/-- The odd primes `3 ≤ ℓ ≤ Y`. -/
def oddPrimesLE (Y : ℕ) : Finset ℕ := (Icc 3 Y).filter Nat.Prime

/-- `n` is `Y`-sieved: no odd prime `ℓ ≤ Y` divides `n - 1`
(equivalently `gcd(n - 1, P(Y)) = 1`). -/
def Sieved (Y n : ℕ) : Prop := ∀ ℓ ∈ oddPrimesLE Y, ¬ ℓ ∣ n - 1

instance (Y n : ℕ) : Decidable (Sieved Y n) := by unfold Sieved; infer_instance

/-- The squarefree moduli `d ∣ P(Y)` with `ω(d) ≤ J`, as sets of prime factors. -/
def sieveSets (Y J : ℕ) : Finset (Finset ℕ) := (oddPrimesLE Y).powerset.filter (·.card ≤ J)

/-- `ψ` restricted to `Y`-sieved integers in the class `a (mod 8)`. -/
def psiSieve (Y a t : ℕ) : ℝ := ∑ n ∈ Ioc 0 t with n ≡ a [MOD 8] ∧ Sieved Y n, Λ n

/-- `θ` restricted to `Y`-sieved primes in the class `a (mod 8)`. -/
def thetaSieve (Y a t : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 t with n.Prime ∧ n ≡ a [MOD 8] ∧ Sieved Y n, Real.log n

/-- `W(Y) = ∏_{3 ≤ ℓ ≤ Y} (1 - 1/(ℓ - 1))`. -/
def sieveW (Y : ℕ) : ℝ := ∏ ℓ ∈ oddPrimesLE Y, (1 - 1 / ((ℓ : ℝ) - 1))

/-- `S(Y) = ∑_{3 ≤ ℓ ≤ Y} 1/(ℓ - 1)`. -/
def sieveS (Y : ℕ) : ℝ := ∑ ℓ ∈ oddPrimesLE Y, 1 / ((ℓ : ℝ) - 1)

lemma mem_oddPrimesLE {Y ℓ : ℕ} : ℓ ∈ oddPrimesLE Y ↔ 3 ≤ ℓ ∧ ℓ ≤ Y ∧ ℓ.Prime := by
  simp [oddPrimesLE, and_assoc]

lemma prime_of_mem_oddPrimesLE {Y ℓ : ℕ} (h : ℓ ∈ oddPrimesLE Y) : ℓ.Prime :=
  (mem_oddPrimesLE.1 h).2.2

lemma three_le_of_mem_oddPrimesLE {Y ℓ : ℕ} (h : ℓ ∈ oddPrimesLE Y) : 3 ≤ ℓ :=
  (mem_oddPrimesLE.1 h).1

lemma coprime_eight_of_mem {Y ℓ : ℕ} (h : ℓ ∈ oddPrimesLE Y) : Nat.Coprime 8 ℓ := by
  have hp := prime_of_mem_oddPrimesLE h
  have h3 := three_le_of_mem_oddPrimesLE h
  have h2 : Nat.Coprime 2 ℓ := (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
  have := Nat.Coprime.pow_left 3 h2
  norm_num at this
  exact this

lemma card_oddPrimesLE_le (Y : ℕ) : (oddPrimesLE Y).card ≤ Y := by
  calc (oddPrimesLE Y).card ≤ (Icc 3 Y).card := card_filter_le _ _
    _ ≤ Y := by simp

/-! ### Bonferroni (Brun's pure sieve) -/

/-- The odd-`J` Bonferroni inequality: `1[U = ∅] ≥ ∑_{T ⊆ U, |T| ≤ J} (-1)^{|T|}`. -/
theorem bonferroni (U : Finset ℕ) {J : ℕ} (hJ : Odd J) :
    ∑ T ∈ U.powerset with T.card ≤ J, ((-1 : ℝ) ^ T.card) ≤ if U = ∅ then 1 else 0 := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp [Finset.filter_singleton]
  rw [if_neg hne.ne_empty]
  have key : ∑ T ∈ U.powerset with T.card ≤ J, ((-1 : ℝ) ^ T.card)
      = ∑ m ∈ range (J + 1), (-1 : ℝ) ^ m * (U.card.choose m : ℝ) := by
    rw [sum_filter]
    have hpa := Finset.sum_powerset_apply_card
      (fun m => if m ≤ J then (-1 : ℝ) ^ m else 0) (x := U)
    rw [hpa]
    have h1 : ∑ m ∈ range (U.card + 1), (U.card.choose m) • (if m ≤ J then (-1 : ℝ) ^ m else 0)
        = ∑ m ∈ range (U.card + J + 2),
            (U.card.choose m) • (if m ≤ J then (-1 : ℝ) ^ m else 0) := by
      apply sum_subset
      · intro m hm; simp only [mem_range] at hm ⊢; omega
      · intro m _ hm
        simp only [mem_range] at hm
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have h2 : ∑ m ∈ range (U.card + J + 2),
            (U.card.choose m) • (if m ≤ J then (-1 : ℝ) ^ m else 0)
        = ∑ m ∈ range (U.card + J + 2),
            (if m ≤ J then (-1 : ℝ) ^ m * (U.card.choose m : ℝ) else 0) := by
      refine sum_congr rfl fun m _ => ?_
      split_ifs <;> simp [nsmul_eq_mul, mul_comm]
    have h3 : ∑ m ∈ range (U.card + J + 2),
            (if m ≤ J then (-1 : ℝ) ^ m * (U.card.choose m : ℝ) else 0)
        = ∑ m ∈ range (J + 1), (-1 : ℝ) ^ m * (U.card.choose m : ℝ) := by
      rw [← sum_filter]
      congr 1
      ext m; simp only [mem_filter, mem_range]; omega
    rw [h1, h2, h3]
  obtain ⟨n, hn⟩ : ∃ n, U.card = n + 1 := ⟨U.card - 1, by have := hne.card_pos; omega⟩
  have hInt := Int.alternating_sum_range_choose_eq_choose (n := n) (m := J)
  have hR : ∑ k ∈ range (J + 1), ((-1 : ℝ) ^ k * ((n + 1).choose k : ℝ))
      = (-1) ^ J * (n.choose J : ℝ) := by exact_mod_cast hInt
  rw [key, hn, hR, hJ.neg_one_pow]
  have : (0 : ℝ) ≤ n.choose J := Nat.cast_nonneg _
  linarith

lemma prod_dvd_iff_of_subset {T : Finset ℕ} {Y : ℕ} (hT : T ⊆ oddPrimesLE Y) (m : ℕ) :
    (∏ ℓ ∈ T, ℓ) ∣ m ↔ ∀ ℓ ∈ T, ℓ ∣ m := by
  constructor
  · intro h ℓ hℓ; exact (dvd_prod_of_mem _ hℓ).trans h
  · intro h
    exact Finset.prod_primes_dvd m (fun ℓ hℓ => (prime_of_mem_oddPrimesLE (hT hℓ)).prime) h

/-- Pointwise Brun sieve: the truncated Möbius sum bounds the sieve indicator. -/
theorem sieve_indicator (Y : ℕ) {J : ℕ} (hJ : Odd J) (n : ℕ) :
    ∑ T ∈ sieveSets Y J, (if (∏ ℓ ∈ T, ℓ) ∣ n - 1 then (-1 : ℝ) ^ T.card else 0)
      ≤ if Sieved Y n then 1 else 0 := by
  have heq : ∑ T ∈ sieveSets Y J, (if (∏ ℓ ∈ T, ℓ) ∣ n - 1 then (-1 : ℝ) ^ T.card else 0)
      = ∑ T ∈ ((oddPrimesLE Y).filter (· ∣ n - 1)).powerset with T.card ≤ J,
          ((-1 : ℝ) ^ T.card) := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [sieveSets, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hTS, hc⟩, hd⟩
      refine ⟨fun ℓ hℓ => mem_filter.2 ⟨hTS hℓ, (prod_dvd_iff_of_subset hTS _).1 hd ℓ hℓ⟩, hc⟩
    · rintro ⟨hTU, hc⟩
      have hTS : T ⊆ oddPrimesLE Y := hTU.trans (filter_subset _ _)
      exact ⟨⟨hTS, hc⟩, (prod_dvd_iff_of_subset hTS _).2 fun ℓ hℓ => (mem_filter.1 (hTU hℓ)).2⟩
  rw [heq]
  have hsv : Sieved Y n ↔ (oddPrimesLE Y).filter (· ∣ n - 1) = ∅ := by
    simp only [Sieved, filter_eq_empty_iff]
  have hb := bonferroni ((oddPrimesLE Y).filter (· ∣ n - 1)) hJ
  by_cases h : Sieved Y n
  · rw [if_pos h]; rwa [if_pos (hsv.1 h)] at hb
  · rw [if_neg h]; rwa [if_neg (fun h' => h (hsv.2 h'))] at hb

/-! ### Chinese remainder residues and totients -/

/-- The residue `r_{a,d} (mod 8d)` with `r ≡ a (mod 8)` and `r ≡ 1 (mod d)`. -/
def crtRes (a d : ℕ) : ℕ :=
  if h : Nat.Coprime 8 d then (Nat.chineseRemainder h a 1 : ℕ) else 0

lemma crtRes_spec {a d : ℕ} (h8 : Nat.Coprime 8 d) {n : ℕ} (hn : 1 ≤ n) :
    n ≡ crtRes a d [MOD 8 * d] ↔ n ≡ a [MOD 8] ∧ d ∣ n - 1 := by
  unfold crtRes
  rw [dif_pos h8]
  have hk := (Nat.chineseRemainder h8 a 1).2
  rw [← Nat.modEq_and_modEq_iff_modEq_mul h8]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans hk.1, (Nat.modEq_iff_dvd' hn).1 (h2.trans hk.2).symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans hk.1.symm, ((Nat.modEq_iff_dvd' hn).2 h2).symm.trans hk.2.symm⟩

lemma crtRes_coprime {a d : ℕ} (ha : Odd a) (h8 : Nat.Coprime 8 d) :
    (crtRes a d).Coprime (8 * d) := by
  unfold crtRes
  rw [dif_pos h8]
  have hk := (Nat.chineseRemainder h8 a 1).2
  apply Nat.Coprime.mul_right
  · have ha8 : Nat.Coprime a 8 := by
      have := Nat.Coprime.pow_right 3 (Nat.coprime_two_right.2 ha)
      norm_num at this; exact this
    unfold Nat.Coprime at ha8 ⊢
    rw [hk.1.gcd_eq]; exact ha8
  · unfold Nat.Coprime
    rw [hk.2.gcd_eq]; simp

lemma totient_prod_primes {T : Finset ℕ} (hT : ∀ ℓ ∈ T, ℓ.Prime) :
    (∏ ℓ ∈ T, ℓ).totient = ∏ ℓ ∈ T, (ℓ - 1) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert ℓ T hℓ ih =>
    rw [prod_insert hℓ, prod_insert hℓ]
    have hp := hT ℓ (mem_insert_self _ _)
    have hcop : Nat.Coprime ℓ (∏ m ∈ T, m) := Nat.Coprime.prod_right fun m hm =>
      (Nat.coprime_primes hp (hT m (mem_insert_of_mem hm))).2 (fun h => hℓ (h ▸ hm))
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, ih fun m hm => hT m (mem_insert_of_mem hm)]

lemma totient_eight : Nat.totient 8 = 4 := by
  have := Nat.totient_prime_pow Nat.prime_two (show 0 < 3 by norm_num)
  norm_num at this
  exact this

lemma totient_eight_mul {Y : ℕ} {T : Finset ℕ} (hT : T ⊆ oddPrimesLE Y) :
    ((8 * ∏ ℓ ∈ T, ℓ).totient : ℝ) = 4 * ∏ ℓ ∈ T, ((ℓ : ℝ) - 1) := by
  have h8 : Nat.Coprime 8 (∏ ℓ ∈ T, ℓ) :=
    Nat.Coprime.prod_right fun ℓ hℓ => coprime_eight_of_mem (hT hℓ)
  rw [Nat.totient_mul h8, totient_eight,
    totient_prod_primes fun ℓ hℓ => prime_of_mem_oddPrimesLE (hT hℓ)]
  push_cast
  congr 1
  refine prod_congr rfl fun ℓ hℓ => ?_
  rw [Nat.cast_sub (prime_of_mem_oddPrimesLE (hT hℓ)).one_le, Nat.cast_one]

/-! ### The signed progression sum -/

theorem psiSieve_ge (Y : ℕ) {J : ℕ} (hJ : Odd J) (a t : ℕ) :
    ∑ T ∈ sieveSets Y J,
        (-1 : ℝ) ^ T.card * psiAP t (8 * ∏ ℓ ∈ T, ℓ) (crtRes a (∏ ℓ ∈ T, ℓ))
      ≤ psiSieve Y a t := by
  have hsub : ∀ T ∈ sieveSets Y J, T ⊆ oddPrimesLE Y := fun T hT =>
    mem_powerset.1 (mem_filter.1 hT).1
  have hcop : ∀ T ∈ sieveSets Y J, Nat.Coprime 8 (∏ ℓ ∈ T, ℓ) := fun T hT =>
    Nat.Coprime.prod_right fun ℓ hℓ => coprime_eight_of_mem (hsub T hT hℓ)
  have hpsi : ∀ T ∈ sieveSets Y J, psiAP t (8 * ∏ ℓ ∈ T, ℓ) (crtRes a (∏ ℓ ∈ T, ℓ)) =
      ∑ n ∈ Ioc 0 t, if n ≡ a [MOD 8] ∧ (∏ ℓ ∈ T, ℓ) ∣ n - 1 then Λ n else 0 := by
    intro T hT
    unfold psiAP
    rw [Nat.floor_natCast, sum_filter]
    refine sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (mem_Ioc.1 hn).1
    simp only [crtRes_spec (hcop T hT) hn1]
  calc ∑ T ∈ sieveSets Y J,
        (-1 : ℝ) ^ T.card * psiAP t (8 * ∏ ℓ ∈ T, ℓ) (crtRes a (∏ ℓ ∈ T, ℓ))
      = ∑ T ∈ sieveSets Y J, ∑ n ∈ Ioc 0 t, (-1 : ℝ) ^ T.card *
          (if n ≡ a [MOD 8] ∧ (∏ ℓ ∈ T, ℓ) ∣ n - 1 then Λ n else 0) := by
        refine sum_congr rfl fun T hT => ?_
        rw [hpsi T hT, mul_sum]
    _ = ∑ n ∈ Ioc 0 t, ∑ T ∈ sieveSets Y J, (-1 : ℝ) ^ T.card *
          (if n ≡ a [MOD 8] ∧ (∏ ℓ ∈ T, ℓ) ∣ n - 1 then Λ n else 0) := sum_comm
    _ ≤ ∑ n ∈ Ioc 0 t, if n ≡ a [MOD 8] ∧ Sieved Y n then Λ n else 0 := by
        refine sum_le_sum fun n _ => ?_
        by_cases ha : n ≡ a [MOD 8]
        · have hb := sieve_indicator Y hJ n
          have hrw : ∑ T ∈ sieveSets Y J, (-1 : ℝ) ^ T.card *
              (if n ≡ a [MOD 8] ∧ (∏ ℓ ∈ T, ℓ) ∣ n - 1 then Λ n else 0)
              = Λ n * ∑ T ∈ sieveSets Y J,
                  (if (∏ ℓ ∈ T, ℓ) ∣ n - 1 then (-1 : ℝ) ^ T.card else 0) := by
            rw [mul_sum]
            refine sum_congr rfl fun T _ => ?_
            by_cases hd : (∏ ℓ ∈ T, ℓ) ∣ n - 1 <;> simp [ha, hd, mul_comm]
          rw [hrw]
          have hΛ : (0 : ℝ) ≤ Λ n := vonMangoldt_nonneg
          by_cases hs : Sieved Y n
          · rw [if_pos ⟨ha, hs⟩]
            rw [if_pos hs] at hb
            nlinarith
          · rw [if_neg (fun h => hs h.2)]
            rw [if_neg hs] at hb
            nlinarith
        · simp [ha]
    _ = psiSieve Y a t := by unfold psiSieve; rw [sum_filter]

/-- Expanding the main terms: `(-1)^{|T|} t/φ(8d) = (t/4) ∏_{ℓ ∈ T} (-1/(ℓ-1))`. -/
lemma main_term_eq {Y : ℕ} {T : Finset ℕ} (hT : T ⊆ oddPrimesLE Y) (t : ℝ) :
    (-1 : ℝ) ^ T.card * (t / ((8 * ∏ ℓ ∈ T, ℓ).totient : ℝ))
      = t / 4 * ∏ ℓ ∈ T, (-(1 / ((ℓ : ℝ) - 1))) := by
  rw [totient_eight_mul hT, prod_neg, prod_div_distrib, prod_const_one]
  have hpos : 0 < ∏ ℓ ∈ T, ((ℓ : ℝ) - 1) := prod_pos fun ℓ hℓ => by
    have := three_le_of_mem_oddPrimesLE (hT hℓ)
    have : (3 : ℝ) ≤ ℓ := by exact_mod_cast this
    linarith
  field_simp

theorem psiSieve_lower (Y : ℕ) {J : ℕ} (hJ : Odd J) (a t : ℕ) (B : ℝ)
    (hB : ∀ T ∈ sieveSets Y J,
      |psiAP t (8 * ∏ ℓ ∈ T, ℓ) (crtRes a (∏ ℓ ∈ T, ℓ)) -
        t / ((8 * ∏ ℓ ∈ T, ℓ).totient : ℝ)| ≤ B) :
    (t / 4 : ℝ) * ∑ T ∈ sieveSets Y J, ∏ ℓ ∈ T, (-(1 / ((ℓ : ℝ) - 1)))
      - (sieveSets Y J).card * B ≤ psiSieve Y a t := by
  have hsub : ∀ T ∈ sieveSets Y J, T ⊆ oddPrimesLE Y := fun T hT =>
    mem_powerset.1 (mem_filter.1 hT).1
  refine le_trans ?_ (psiSieve_ge Y hJ a t)
  rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  refine sum_le_sum fun T hT => ?_
  rw [← main_term_eq (hsub T hT)]
  have h := hB T hT
  set ψT := psiAP t (8 * ∏ ℓ ∈ T, ℓ) (crtRes a (∏ ℓ ∈ T, ℓ))
  set MT := (t : ℝ) / ((8 * ∏ ℓ ∈ T, ℓ).totient : ℝ)
  have habs : |(-1 : ℝ) ^ T.card * (ψT - MT)| = |ψT - MT| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have := neg_abs_le ((-1 : ℝ) ^ T.card * (ψT - MT))
  rw [habs] at this
  nlinarith

/-! ### Rankin's trick for the truncated main term -/

theorem main_term_tail (S : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ ℓ ∈ S, 0 ≤ x ℓ) (J : ℕ) :
    ∏ ℓ ∈ S, (1 - x ℓ) - Real.exp (-(J : ℝ)) * Real.exp (Real.exp 1 * ∑ ℓ ∈ S, x ℓ)
      ≤ ∑ T ∈ S.powerset with T.card ≤ J, ∏ ℓ ∈ T, (-(x ℓ)) := by
  have hexp : ∏ ℓ ∈ S, (1 - x ℓ) = ∑ T ∈ S.powerset, ∏ ℓ ∈ T, (-(x ℓ)) := by
    rw [← prod_one_add]; simp [sub_eq_add_neg]
  have hsplit := sum_filter_add_sum_filter_not S.powerset (fun T : Finset ℕ => T.card ≤ J)
    (fun T => ∏ ℓ ∈ T, (-(x ℓ)))
  have htail : ∑ T ∈ S.powerset with ¬ T.card ≤ J, ∏ ℓ ∈ T, (-(x ℓ))
      ≤ Real.exp (-(J : ℝ)) * Real.exp (Real.exp 1 * ∑ ℓ ∈ S, x ℓ) := by
    calc ∑ T ∈ S.powerset with ¬ T.card ≤ J, ∏ ℓ ∈ T, (-(x ℓ))
        ≤ ∑ T ∈ S.powerset with ¬ T.card ≤ J,
            Real.exp (-(J : ℝ)) * ∏ ℓ ∈ T, (Real.exp 1 * x ℓ) := by
          refine sum_le_sum fun T hT => ?_
          have hTS : T ⊆ S := mem_powerset.1 (mem_filter.1 hT).1
          have hcard : J ≤ T.card := by have := (mem_filter.1 hT).2; omega
          have hnn : 0 ≤ ∏ ℓ ∈ T, x ℓ := prod_nonneg fun ℓ hℓ => hx ℓ (hTS hℓ)
          have h1 : ∏ ℓ ∈ T, (-(x ℓ)) ≤ ∏ ℓ ∈ T, x ℓ := by
            refine (le_abs_self _).trans (le_of_eq ?_)
            rw [abs_prod]
            exact prod_congr rfl fun ℓ hℓ => by rw [abs_neg, abs_of_nonneg (hx ℓ (hTS hℓ))]
          have h2 : ∏ ℓ ∈ T, (Real.exp 1 * x ℓ) = Real.exp (T.card : ℝ) * ∏ ℓ ∈ T, x ℓ := by
            rw [prod_mul_distrib, prod_const, ← Real.exp_nat_mul, mul_one]
          have h3 : 1 ≤ Real.exp (-(J : ℝ)) * Real.exp (T.card : ℝ) := by
            rw [← Real.exp_add]
            apply Real.one_le_exp
            have : (J : ℝ) ≤ T.card := by exact_mod_cast hcard
            linarith
          rw [h2, ← mul_assoc]
          nlinarith
      _ ≤ ∑ T ∈ S.powerset, Real.exp (-(J : ℝ)) * ∏ ℓ ∈ T, (Real.exp 1 * x ℓ) := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T hT _ => ?_
          have hTS : T ⊆ S := mem_powerset.1 hT
          exact mul_nonneg (Real.exp_pos _).le
            (prod_nonneg fun ℓ hℓ => mul_nonneg (Real.exp_pos _).le (hx ℓ (hTS hℓ)))
      _ = Real.exp (-(J : ℝ)) * ∏ ℓ ∈ S, (1 + Real.exp 1 * x ℓ) := by
          rw [← mul_sum, prod_one_add]
      _ ≤ Real.exp (-(J : ℝ)) * Real.exp (Real.exp 1 * ∑ ℓ ∈ S, x ℓ) := by
          gcongr
          rw [mul_sum, Real.exp_sum]
          refine prod_le_prod₀ (fun ℓ hℓ => ?_) (fun ℓ hℓ => ?_)
          · have := hx ℓ hℓ; positivity
          · have := Real.add_one_le_exp (Real.exp 1 * x ℓ); linarith
  rw [hexp, ← hsplit]
  linarith

/-! ### From `ψ` to `θ` -/

theorem thetaSieve_ge (Y a t : ℕ) :
    psiSieve Y a t - 2 * Real.sqrt t * Real.log t ≤ thetaSieve Y a t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [psiSieve, thetaSieve]
  have hsplit := sum_filter_add_sum_filter_not
    ((Ioc 0 t).filter (fun n => n ≡ a [MOD 8] ∧ Sieved Y n)) Nat.Prime (fun n => Λ n)
  have hprime : ∑ n ∈ ((Ioc 0 t).filter (fun n => n ≡ a [MOD 8] ∧ Sieved Y n)).filter
      Nat.Prime, Λ n = thetaSieve Y a t := by
    unfold thetaSieve
    rw [filter_filter]
    have : ((Ioc 0 t).filter (fun n => (n ≡ a [MOD 8] ∧ Sieved Y n) ∧ n.Prime))
        = (Ioc 0 t).filter (fun n => n.Prime ∧ n ≡ a [MOD 8] ∧ Sieved Y n) := by
      ext n; simp only [mem_filter]; tauto
    rw [this]
    exact sum_congr rfl fun n hn => vonMangoldt_apply_prime (mem_filter.1 hn).2.1
  have hnp : ∑ n ∈ ((Ioc 0 t).filter (fun n => n ≡ a [MOD 8] ∧ Sieved Y n)).filter
      (fun n => ¬ n.Prime), Λ n ≤ Chebyshev.psi t - Chebyshev.theta t := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, filter_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => vonMangoldt_nonneg
    intro n hn
    simp only [mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.2⟩
  have habs := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := (t : ℝ))
    (by exact_mod_cast ht)
  have hle := le_abs_self (Chebyshev.psi t - Chebyshev.theta t)
  have : psiSieve Y a t = ∑ n ∈ (Ioc 0 t).filter (fun n => n ≡ a [MOD 8] ∧ Sieved Y n), Λ n :=
    rfl
  rw [this, ← hsplit, hprime]
  linarith

/-! ### The deterministic sieve lower bound -/

lemma card_sieveSets_le (Y J : ℕ) : ((sieveSets Y J).card : ℝ) ≤ 2 ^ Y := by
  have h1 : (sieveSets Y J).card ≤ 2 ^ Y :=
    calc (sieveSets Y J).card ≤ (oddPrimesLE Y).powerset.card := card_filter_le _ _
      _ = 2 ^ (oddPrimesLE Y).card := card_powerset _
      _ ≤ 2 ^ Y := Nat.pow_le_pow_right (by norm_num) (card_oddPrimesLE_le Y)
  exact_mod_cast h1

/-- **Step 1, deterministic form.** For odd `J`, odd `a` and any uniform bound `B`
on the progression errors of the truncated sieve,
`θ_{a,Y}(t) ≥ (t/4)(W(Y) - e^{-J} e^{e S(Y)}) - 2^Y B - 2√t log t`. -/
theorem thetaSieve_lower (Y : ℕ) {J : ℕ} (hJ : Odd J) (a t : ℕ) (B : ℝ)
    (hB : ∀ T ∈ sieveSets Y J,
      |psiAP t (8 * ∏ ℓ ∈ T, ℓ) (crtRes a (∏ ℓ ∈ T, ℓ)) -
        t / ((8 * ∏ ℓ ∈ T, ℓ).totient : ℝ)| ≤ B) :
    (t / 4 : ℝ) * (sieveW Y - Real.exp (-(J : ℝ)) * Real.exp (Real.exp 1 * sieveS Y))
      - 2 ^ Y * B - 2 * Real.sqrt t * Real.log t ≤ thetaSieve Y a t := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB ∅ (by simp [sieveSets]))
  have hx : ∀ ℓ ∈ oddPrimesLE Y, 0 ≤ 1 / ((ℓ : ℝ) - 1) := fun ℓ hℓ => by
    have := three_le_of_mem_oddPrimesLE hℓ
    have : (3 : ℝ) ≤ ℓ := by exact_mod_cast this
    apply div_nonneg zero_le_one; linarith
  have htail := main_term_tail (oddPrimesLE Y) (fun ℓ => 1 / ((ℓ : ℝ) - 1)) hx J
  have hmain : (t / 4 : ℝ) * (sieveW Y - Real.exp (-(J : ℝ)) * Real.exp (Real.exp 1 * sieveS Y))
      ≤ (t / 4 : ℝ) * ∑ T ∈ sieveSets Y J, ∏ ℓ ∈ T, (-(1 / ((ℓ : ℝ) - 1))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact htail
  have hcard := card_sieveSets_le Y J
  have h1 := psiSieve_lower Y hJ a t B hB
  have h2 := thetaSieve_ge Y a t
  have h3 : ((sieveSets Y J).card : ℝ) * B ≤ 2 ^ Y * B := mul_le_mul_of_nonneg_right hcard hB0
  linarith

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad
