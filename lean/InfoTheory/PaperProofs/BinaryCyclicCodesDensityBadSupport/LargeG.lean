import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.Necessary

/-!
# Proposition 1: bad squarefree families with large pairwise order gcd
-/

open Finset

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

noncomputable section
open Classical
open scoped Function

lemma prod_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι) (b : ι → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (b i) (b j)) (z : ℕ) (h : ∀ i ∈ s, b i ∣ z) :
    ∏ i ∈ s, b i ∣ z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.prod_insert his]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · exact Nat.Coprime.prod_right fun j hj =>
        hcop i (mem_insert_self i s) j (mem_insert_of_mem hj) (fun h => his (h ▸ hj))
    · exact h i (mem_insert_self i s)
    · exact ih (fun a ha c hc hac => hcop a (mem_insert_of_mem ha) c (mem_insert_of_mem hc) hac)
        (fun j hj => h j (mem_insert_of_mem hj))

lemma ordTwo_dvd_of_dvd_two_pow_sub_one {d M : ℕ} (h : d ∣ 2 ^ M - 1) : ordTwo d ∣ M := by
  rw [ordTwo_dvd_iff]
  have h2 : (((2 ^ M - 1 : ℕ)) : ZMod d) = 0 := (CharP.cast_eq_zero_iff (ZMod d) d _).mpr h
  rw [Nat.cast_sub Nat.one_le_two_pow] at h2
  push_cast at h2
  exact sub_eq_zero.mp h2

lemma dvd_two_pow_sub_one_of_ordTwo_dvd {d M : ℕ} (h : ordTwo d ∣ M) : d ∣ 2 ^ M - 1 := by
  rw [ordTwo_dvd_iff] at h
  rw [← CharP.cast_eq_zero_iff (ZMod d) d, Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  rw [h, sub_self]

/-- The order computation: a prime `p ∣ (z^ℓ+1)/(z+1)` with `z = 2^{g/2}`, `g = 2^h`, `ℓ > 2^g` prime,
has `ord_p(2) = gℓ`. -/
lemma ord_of_dvd_Q {h : ℕ} (hh : 1 ≤ h) {ℓ : ℕ} (hℓ : ℓ.Prime) (hbig : 2 ^ (2 ^ h) < ℓ) {p : ℕ}
    (hp : p.Prime) (hpQ : p ∣ ((2 ^ (2 ^ (h - 1))) ^ ℓ + 1) / (2 ^ (2 ^ (h - 1)) + 1)) :
    ordTwo p = 2 ^ h * ℓ ∧ p ≠ 2 := by
  have hexp : 2 ^ (h - 1) * 2 = 2 ^ h := by rw [← pow_succ]; congr 1; omega
  have h2g2 : 2 ≤ 2 ^ (2 ^ h) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 ^ h) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hℓ2 : 2 < ℓ := by omega
  obtain ⟨z, hz⟩ : ∃ z, z = 2 ^ (2 ^ (h - 1)) := ⟨_, rfl⟩
  rw [← hz] at hpQ
  have hz2 : z ^ 2 = 2 ^ (2 ^ h) := by rw [hz, ← pow_mul, hexp]
  have hzge : 2 ≤ z := by
    rw [hz]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 ^ (h - 1)) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hℓodd : Odd ℓ := hℓ.eq_two_or_odd'.resolve_left (by omega)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (z ^ ℓ + 1) / (z + 1) := ⟨_, rfl⟩
  rw [← hQ] at hpQ
  have hdvd : z + 1 ∣ z ^ ℓ + 1 := by
    simpa using hℓodd.nat_add_dvd_pow_add_pow z 1
  have hQmul : Q * (z + 1) = z ^ ℓ + 1 := by rw [hQ]; exact Nat.div_mul_cancel hdvd
  -- `Q = ∑ (-z)^j` over `ℤ`
  have hQsum : (Q : ℤ) = ∑ j ∈ range ℓ, (-(z : ℤ)) ^ j := by
    have h1 := geom_sum_mul (-(z : ℤ)) ℓ
    rw [hℓodd.neg_pow] at h1
    have h2 : (Q : ℤ) * ((z : ℤ) + 1) = (z : ℤ) ^ ℓ + 1 := by exact_mod_cast hQmul
    have hne : ((z : ℤ) + 1) ≠ 0 := by positivity
    apply mul_right_cancel₀ hne
    rw [h2]; linear_combination h1
  -- `p` is odd
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h1 : 2 ∣ z ^ ℓ + 1 := hpQ.trans (Dvd.intro _ hQmul)
    have h2 : 2 ∣ z ^ ℓ :=
      dvd_pow (by rw [hz]; exact dvd_pow_self 2 (by positivity)) hℓ.ne_zero
    have := (Nat.dvd_add_right h2).mp h1
    omega
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ : ∃ x : ZMod p, x = (z : ZMod p) := ⟨_, rfl⟩
  have hneg1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      have e : ((2 : ℕ) : ZMod p) = 1 - (-1) := by push_cast; ring
      rw [e, h, sub_self]
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  have hQ0 : (Q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpQ
  have hxℓ : x ^ ℓ = -1 := by
    have h1 : ((Q * (z + 1) : ℕ) : ZMod p) = 0 := by push_cast; rw [hQ0, zero_mul]
    rw [hQmul] at h1
    push_cast at h1
    rw [← hx] at h1
    linear_combination h1
  have hxne : x ≠ -1 := by
    intro hxm
    have hQℓ : (Q : ZMod p) = ℓ := by
      have h1 := congrArg (fun t : ℤ => (t : ZMod p)) hQsum
      simp only [Int.cast_natCast, Int.cast_sum, Int.cast_pow, Int.cast_neg] at h1
      rw [h1, ← hx, hxm, neg_neg]
      simp
    rw [hQ0, eq_comm, ZMod.natCast_eq_zero_iff] at hQℓ
    have hpℓ := (Nat.prime_dvd_prime_iff_eq hp hℓ).mp hQℓ
    have hpz : p ∣ z + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [← hx, hxm]; ring
    have h3 := Nat.le_of_dvd (by omega) hpz
    have h4 : z + 1 ≤ 2 ^ (2 ^ h) := by rw [← hz2]; nlinarith
    omega
  have h2g : (2 : ZMod p) ^ (2 ^ h) = x ^ 2 := by
    rw [hx, ← hexp, pow_mul, hz, Nat.cast_pow, Nat.cast_ofNat]
  set d := orderOf (2 : ZMod p) with hd
  have hdvd1 : d ∣ 2 ^ h * ℓ := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, h2g, ← pow_mul, mul_comm, pow_mul, hxℓ]; norm_num
  have hndvd : ¬ d ∣ 2 ^ (h - 1) * ℓ := by
    intro hd1
    have h1 : (2 : ZMod p) ^ (2 ^ (h - 1) * ℓ) = 1 := by
      obtain ⟨c, hc⟩ := hd1; rw [hc, pow_mul, pow_orderOf_eq_one, one_pow]
    have h2 : (2 : ZMod p) ^ (2 ^ (h - 1) * ℓ) = x ^ ℓ := by
      rw [pow_mul, hx, hz, Nat.cast_pow, Nat.cast_ofNat]
    rw [h2, hxℓ] at h1
    exact hneg1 h1
  have hcop : Nat.Coprime (2 ^ h) ℓ := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_primes Nat.prime_two hℓ]; omega
  have hdeq : d = Nat.gcd d (2 ^ h) * Nat.gcd d ℓ := by
    rw [← Nat.Coprime.gcd_mul d hcop, Nat.gcd_eq_left hdvd1]
  obtain ⟨i, hi, hi2⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right d (2 ^ h))
  have hih : i = h := by
    by_contra hne
    have hi' : i ≤ h - 1 := by omega
    apply hndvd
    rw [hdeq, hi2]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 hi') (Nat.gcd_dvd_right d ℓ)
  rw [hih] at hi2
  rcases (Nat.dvd_prime hℓ).mp (Nat.gcd_dvd_right d ℓ) with h1 | h1
  · exfalso
    have hdg : d = 2 ^ h := by rw [hdeq, hi2, h1, mul_one]
    have h3 : (2 : ZMod p) ^ (2 ^ h) = 1 := by rw [← hdg, hd]; exact pow_orderOf_eq_one _
    rw [h2g] at h3
    have h4 : (x - 1) * (x + 1) = 0 := by linear_combination h3
    rcases mul_eq_zero.mp h4 with h5 | h5
    · have : x = 1 := sub_eq_zero.mp h5
      rw [this, one_pow] at hxℓ
      exact hneg1 hxℓ.symm
    · exact hxne (eq_neg_of_add_eq_zero_left h5)
  · refine ⟨?_, hp2⟩
    show d = _
    rw [hdeq, hi2, h1]

/-- **Proposition 1.** -/
theorem large_g_family {h : ℕ} (hh : 1 ≤ h) :
    ∃ P : Finset ℕ, P.card = 2 ^ h * 2 ^ (2 ^ h) ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Nat.gcd (ordTwo p) (ordTwo q) = 2 ^ h) ∧
      (∀ d, d ∣ ∏ p ∈ P, p → d ≠ 1 → 2 ^ h ∣ ordTwo d) ∧
      ∀ [NeZero (∏ p ∈ P, p)], ∀ C : CyclicCode (∏ p ∈ P, p), C.IsNonzero →
        C.rate * C.relDist ≤ Real.exp (-((2 ^ h : ℕ) : ℝ) / 2) := by
  set g := 2 ^ h with hg
  set s := g * 2 ^ g with hs
  have hgpos : 0 < g := by rw [hg]; positivity
  -- primes `ℓ > 2^g`
  have hinf : {ℓ : ℕ | ℓ.Prime ∧ 2 ^ g < ℓ}.Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (B + 2 ^ g + 1)
    have h3 := hB ⟨hq2, by omega⟩
    have h4 : B < q := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right B (2 ^ g))) hq1
    exact absurd h3 (not_le.mpr h4)
  obtain ⟨L, hLsub, hLcard⟩ := Set.Infinite.exists_subset_card_eq hinf s
  have hL : ∀ ℓ ∈ L, ℓ.Prime ∧ 2 ^ g < ℓ := fun ℓ hℓ => hLsub hℓ
  -- a prime factor of each `Q_ℓ`
  have hQ : ∀ ℓ ∈ L, ∃ p, p.Prime ∧ p ∣ ((2 ^ (2 ^ (h - 1))) ^ ℓ + 1) / (2 ^ (2 ^ (h - 1)) + 1) := by
    intro ℓ hℓ
    apply Nat.exists_prime_and_dvd
    set z := 2 ^ (2 ^ (h - 1))
    have hzge : 2 ≤ z := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 ^ (h - 1)) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    have hℓ3 : 2 ≤ ℓ := (hL ℓ hℓ).1.two_le
    intro h1
    have hdvd : z + 1 ∣ z ^ ℓ + 1 := by
      have hodd : Odd ℓ := (hL ℓ hℓ).1.eq_two_or_odd'.resolve_left (by
        intro h2
        have := (hL ℓ hℓ).2
        have : 2 ≤ 2 ^ g := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (by rw [hg]; exact Nat.one_le_two_pow)
        omega)
      simpa using hodd.nat_add_dvd_pow_add_pow z 1
    have h2 := Nat.div_mul_cancel hdvd
    rw [h1, one_mul] at h2
    have : z ^ 2 ≤ z ^ ℓ := Nat.pow_le_pow_right (by omega) hℓ3
    nlinarith
  choose! pf hpf hpfQ using hQ
  have hord : ∀ ℓ ∈ L, ordTwo (pf ℓ) = g * ℓ ∧ pf ℓ ≠ 2 := fun ℓ hℓ =>
    ord_of_dvd_Q hh (hL ℓ hℓ).1 (hL ℓ hℓ).2 (hpf ℓ hℓ) (hpfQ ℓ hℓ)
  have hinj : Set.InjOn pf L := by
    intro ℓ hℓ ℓ' hℓ' he
    have h1 := (hord ℓ hℓ).1
    have h2 := (hord ℓ' hℓ').1
    rw [he] at h1
    rw [h1] at h2
    exact Nat.eq_of_mul_eq_mul_left hgpos h2
  set P := L.image pf with hP
  have hPmem : ∀ p ∈ P, ∃ ℓ ∈ L, pf ℓ = p := fun p hp => by simpa [hP] using hp
  have hgcd : ∀ ℓ ∈ L, ∀ ℓ' ∈ L, ℓ ≠ ℓ' → Nat.gcd (g * ℓ) (g * ℓ') = g := by
    intro ℓ hℓ ℓ' hℓ' hne
    rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one ((Nat.coprime_primes (hL ℓ hℓ).1 (hL ℓ' hℓ').1).mpr hne),
      mul_one]
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP, card_image_of_injOn hinj, hLcard]
  · intro p hp
    obtain ⟨ℓ, hℓ, rfl⟩ := hPmem p hp
    exact ⟨hpf ℓ hℓ, (hord ℓ hℓ).2⟩
  · intro p hp q hq hpq
    obtain ⟨ℓ, hℓ, rfl⟩ := hPmem p hp
    obtain ⟨ℓ', hℓ', rfl⟩ := hPmem q hq
    rw [(hord ℓ hℓ).1, (hord ℓ' hℓ').1]
    exact hgcd ℓ hℓ ℓ' hℓ' (fun he => hpq (by rw [he]))
  · intro d hd hd1
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd1
    have hqP : ∃ p ∈ P, q = p := by
      have := (Prime.dvd_finsetProd_iff hq.prime _).mp (hqd.trans hd)
      obtain ⟨p, hp, hqp⟩ := this
      obtain ⟨ℓ, hℓ, rfl⟩ := hPmem p hp
      exact ⟨pf ℓ, hp, (Nat.prime_dvd_prime_iff_eq hq (hpf ℓ hℓ)).mp hqp⟩
    obtain ⟨p, hp, rfl⟩ := hqP
    obtain ⟨ℓ, hℓ, rfl⟩ := hPmem _ hp
    have := ordTwo_dvd_of_dvd hqd
    rw [(hord ℓ hℓ).1] at this
    exact (Dvd.intro _ rfl).trans this
  · intro _ C hC
    -- index by `P` itself
    let b : P → ℕ := fun p => p.1
    have hprodP : ∏ p ∈ P, p = 2 ^ 0 * ∏ i : P, b i := by
      rw [pow_zero, one_mul]; exact (Finset.prod_coe_sort P id).symm
    have hprime : ∀ i : P, (b i).Prime ∧ b i ≠ 2 := fun i => by
      obtain ⟨ℓ, hℓ, he⟩ := hPmem i.1 i.2
      simp only [b]; rw [← he]; exact ⟨hpf ℓ hℓ, (hord ℓ hℓ).2⟩
    have hcop : Pairwise (Nat.Coprime on b) := by
      intro i j hij
      exact (Nat.coprime_primes (hprime i).1 (hprime j).1).mpr (fun h => hij (Subtype.ext h))
    have hodd : Odd (∏ i : P, b i) := by
      rw [Nat.odd_iff, Finset.prod_nat_mod]
      have : ∀ i ∈ (univ : Finset P), b i % 2 = 1 := fun i _ =>
        Nat.odd_iff.mp ((hprime i).1.eq_two_or_odd'.resolve_left (hprime i).2)
      rw [Finset.prod_congr rfl this]; simp
    haveI : NeZero (∏ p ∈ P, p) := ⟨by
      rw [Finset.prod_ne_zero_iff]; intro p hp
      obtain ⟨ℓ, hℓ, rfl⟩ := hPmem p hp; exact (hpf ℓ hℓ).ne_zero⟩
    have hbound := exp_bound b hcop hodd hprodP C hC
    have hprodb : ∏ i : P, b i = ∏ p ∈ P, p := by rw [hprodP, pow_zero, one_mul]
    haveI : NeZero (∏ i : P, b i) := ⟨by rw [hprodb]; exact NeZero.ne _⟩
    have hordb : ∀ j : P, ∃ ℓj ∈ L, ordTwo (b j) = g * ℓj ∧ pf ℓj = b j := by
      intro j
      obtain ⟨ℓj, hℓj, hej⟩ := hPmem j.1 j.2
      exact ⟨ℓj, hℓj, by simp only [b]; rw [← hej]; exact (hord ℓj hℓj).1, hej⟩
    have hgi : ∀ i : P, gFac b i ∣ g := by
      intro i
      have hbpos : 0 < b i := (hprime i).1.pos
      have hdiv : (∏ j, b j) / b i ∣ 2 ^ (∏ j ∈ (univ : Finset P).erase i, ordTwo (b j)) - 1 := by
        rw [prod_div_eq_prod_erase b i hbpos]
        apply prod_dvd_of_pairwise_coprime
        · intro j _ k _ hjk; exact hcop hjk
        · intro j hj
          apply dvd_two_pow_sub_one_of_ordTwo_dvd
          exact Finset.dvd_prod_of_mem _ hj
      have h1 : ordTwo ((∏ j, b j) / b i) ∣ ∏ j ∈ (univ : Finset P).erase i, ordTwo (b j) :=
        ordTwo_dvd_of_dvd_two_pow_sub_one hdiv
      obtain ⟨ℓi, hℓi, hoi, hei⟩ := hordb i
      have hcopℓ : Nat.Coprime ℓi (∏ j ∈ (univ : Finset P).erase i, ordTwo (b j) / g) := by
        apply Nat.Coprime.prod_right
        intro j hj
        obtain ⟨ℓj, hℓj, hoj, hej⟩ := hordb j
        rw [hoj, Nat.mul_div_cancel_left _ (by positivity)]
        apply (Nat.coprime_primes (hL ℓi hℓi).1 (hL ℓj hℓj).1).mpr
        intro heq
        apply (mem_erase.mp hj).1
        apply Subtype.ext
        show b j = b i
        rw [← hej, ← hei, heq]
      have hprodeq : ∏ j ∈ (univ : Finset P).erase i, ordTwo (b j) ∣
          g ^ ((univ : Finset P).erase i).card * ∏ j ∈ (univ : Finset P).erase i, ordTwo (b j) / g := by
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        apply Finset.prod_dvd_prod_of_dvd
        intro j _
        obtain ⟨ℓj, hℓj, hoj, _⟩ := hordb j
        rw [hoj, Nat.mul_div_cancel_left _ (by positivity)]
      have hX := h1.trans hprodeq
      have hℓg : Nat.Coprime ℓi (g ^ ((univ : Finset P).erase i).card) := by
        apply Nat.Coprime.pow_right
        rw [hg]; apply Nat.Coprime.pow_right
        exact (Nat.coprime_primes (hL ℓi hℓi).1 Nat.prime_two).mpr (by
          have := (hL ℓi hℓi).2
          have : 2 ≤ 2 ^ g := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (by rw [hg]; exact Nat.one_le_two_pow)
          omega)
      have hcopX : Nat.Coprime ℓi (ordTwo ((∏ j, b j) / b i)) :=
        Nat.Coprime.coprime_dvd_right hX (Nat.Coprime.mul_right hℓg hcopℓ)
      unfold gFac
      rw [hoi, Nat.Coprime.gcd_mul_right_cancel g hcopX]
      exact Nat.gcd_dvd_left _ _
    have hfilter : (univ.filter fun i : P => gFac b i < ordTwo (b i)) = univ := by
      apply Finset.filter_true_of_mem
      intro i _
      obtain ⟨ℓi, hℓi, hoi, _⟩ := hordb i
      have h1 := Nat.le_of_dvd hgpos (hgi i)
      have h2 := (hL ℓi hℓi).1.two_le
      rw [hoi]; nlinarith
    have hG : (4 : ℝ) ≤ 2 ^ g := by
      have : 2 ≤ g := by
        rw [hg]; calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) this
    have hterm : ∀ i : P, 2 / (3 * ((2 : ℝ) ^ g + 1)) ≤
        max (2 / (3 * ((2 : ℝ) ^ gFac b i + 1)))
          ((Nat.totient (b i) / (b i : ℝ)) * ((((ordTwo (b i) / gFac b i : ℕ) : ℝ) - 1) / b i)) := by
      intro i
      apply le_max_of_le_left
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have : (2 : ℝ) ^ gFac b i ≤ 2 ^ g :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_of_dvd hgpos (hgi i))
      linarith
    have hcardP : Fintype.card P = s := by
      rw [Fintype.card_coe, hP, card_image_of_injOn hinj, hLcard]
    have hhalf : (1 : ℝ) / 2 ≤ 2 ^ g * (2 / (3 * ((2 : ℝ) ^ g + 1))) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith [hG]
    have hnec : (g : ℝ) / 2 ≤ necExp b := by
      unfold necExp
      rw [hfilter]
      calc (g : ℝ) / 2 = (g : ℝ) * (1 / 2) := by ring
        _ ≤ (g : ℝ) * (2 ^ g * (2 / (3 * ((2 : ℝ) ^ g + 1)))) :=
            mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg _)
        _ = ∑ _i : P, 2 / (3 * ((2 : ℝ) ^ g + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, hcardP, nsmul_eq_mul, hs]
            push_cast; ring
        _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i
    refine hbound.trans (Real.exp_le_exp.mpr ?_)
    linarith

end

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad
