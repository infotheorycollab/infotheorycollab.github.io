import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Tactic

/-!
# Appendix A: Elementary Number-Theoretic Lemmas

Formalizes:
- Lemma 1 (`lem:crt-omega`): infinitely many primes `p ≡ 1 [MOD q - 1]` and CRT lift of an
  element `ω ∈ (ZMod m)ˣ` of exact order `q - 1` with `ω^r - 1` a unit for all `1 ≤ r ≤ q - 2`.
- Lemma 2 (`lem:kronecker`): elementary two-prime density `x ≤ p₁^a p₂^b ≤ (1 + η) x`.
-/

namespace InfoTheory.PaperProofs.LiftedAffinePirCodes

/-! ### Lemma 1 (1): Infinitely many primes `p ≡ 1 [MOD q - 1]` -/

/-- Lemma 1(1): For every integer `q ≥ 3` and any bound `N`, there exists a prime `p > N`
satisfying `p ≡ 1 [MOD q - 1]`. -/
theorem lemma1_infinitely_many_primes {q : ℕ} (hq : 3 ≤ q) (N : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ N < p ∧ p ≡ 1 [MOD q - 1] :=
  Nat.exists_prime_gt_modEq_one N (by omega)

/-- Corollary of Lemma 1(1): For every `q ≥ 3`, there exist two distinct primes
`p₁, p₂ ≡ 1 [MOD q - 1]`. -/
theorem lemma1_two_distinct_primes {q : ℕ} (hq : 3 ≤ q) :
    ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ≠ p₂ ∧
      p₁ ≡ 1 [MOD q - 1] ∧ p₂ ≡ 1 [MOD q - 1] := by
  rcases lemma1_infinitely_many_primes hq 0 with ⟨p₁, hp₁, _, hmod₁⟩
  rcases lemma1_infinitely_many_primes hq p₁ with ⟨p₂, hp₂, hlt, hmod₂⟩
  exact ⟨p₁, p₂, hp₁, hp₂, ne_of_lt hlt, hmod₁, hmod₂⟩

/-! ### Lemma 1 (2): CRT lift of `ω ∈ (ZMod m)ˣ` -/

/-- Lifting a congruence `x ≡ 1 [MOD p]` by raising to the `p`-th power increases the `p`-adic
valuation by at least one: `p ^ (k + 1) ∣ (1 + p * y) ^ (p ^ k) - 1` in `ℤ`, or directly in
`ZMod (p ^ e)`. -/
private lemma one_add_mul_pow_prime_pow {p : ℕ} (hp : Nat.Prime p) :
    ∀ k : ℕ, ∀ y : ℤ, (p : ℤ) ^ (k + 1) ∣ (1 + (p : ℤ) * y) ^ (p ^ k) - 1
  | 0, y => by simp
  | k + 1, y => by
    have ih := one_add_mul_pow_prime_pow hp k y
    rcases ih with ⟨c, hc⟩
    have hbase : (1 + (p : ℤ) * y) ^ (p ^ k) = 1 + (p : ℤ) ^ (k + 1) * c := by linarith
    have hpow_step : (1 + (p : ℤ) * y) ^ (p ^ (k + 1)) = ((1 + (p : ℤ) * y) ^ (p ^ k)) ^ p := by
      rw [pow_succ, pow_mul]
    rw [hpow_step, hbase, add_comm 1 _, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
    refine Finset.dvd_sum fun i hi => ?_
    rw [mul_pow, ← pow_mul]
    by_cases h1 : i = 0
    · subst h1
      simp only [zero_add, Nat.choose_one_right, pow_one, mul_one]
      have : (p : ℤ) ^ (k + 1 + 1) = (p : ℤ) ^ (k + 1) * (p : ℤ) := by ring
      rw [this]
      exact ⟨c, by ring⟩
    · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero h1
      have hexp : k + 1 + 1 ≤ (k + 1) * (i + 1) := by nlinarith
      have hdvd1 : (p : ℤ) ^ (k + 1 + 1) ∣ (p : ℤ) ^ ((k + 1) * (i + 1)) :=
        pow_dvd_pow (p : ℤ) hexp
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd1 _) _

/-- In `ZMod (p ^ e)` with `e ≥ 1`, if `x.val ≡ 1 [MOD p]` (i.e. `castHom x = 1` in `ZMod p`),
then `x ^ (p ^ (e - 1)) = 1`. -/
private lemma zmod_pow_prime_pow_eq_one_of_cast_eq_one {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    (x : ZMod (p ^ e)) (hx : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) x = 1) :
    x ^ (p ^ (e - 1)) = 1 := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hcast : ((x.val : ℤ) : ZMod p) = 1 := by
    rw [← ZMod.natCast_zmod_val x] at hx
    simpa [Int.cast_natCast] using hx
  have hdvd : (p : ℤ) ∣ (x.val : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Int.cast_sub, Int.cast_one, hcast, sub_self]
  rcases hdvd with ⟨y, hy⟩
  have hval : (x.val : ℤ) = 1 + (p : ℤ) * y := by linarith
  have hpow := one_add_mul_pow_prime_pow hp (e - 1) y
  have heq : e - 1 + 1 = e := by omega
  rw [heq, ← hval] at hpow
  have hzero : (((x.val : ℤ) ^ (p ^ (e - 1)) - 1 : ℤ) : ZMod (p ^ e)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hpow)
  have hxcast : ((x.val : ℤ) : ZMod (p ^ e)) = x := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [Int.cast_sub, Int.cast_pow, Int.cast_one, hxcast] at hzero
  exact sub_eq_zero.mp hzero

/-- Prime-power case of Lemma 1(2). -/
private lemma exists_omega_prime_pow {q p e : ℕ} (hq : 3 ≤ q) (hp : Nat.Prime p) (he : 1 ≤ e)
    (hmod : p ≡ 1 [MOD q - 1]) :
    ∃ ω : (ZMod (p ^ e))ˣ, ω ^ (q - 1) = 1 ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ q - 2 → IsUnit ((ω : ZMod (p ^ e)) ^ r - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_ge : q ≤ p := by
    have hdvd : q - 1 ∣ p - 1 := (Nat.modEq_iff_dvd' hp.pos).mp hmod.symm
    have hpos : 0 < p - 1 := by
      have := hp.two_le
      have hne : p ≠ 1 := hp.ne_one
      omega
    have hle : q - 1 ≤ p - 1 := Nat.le_of_dvd hpos hdvd
    omega
  have hp2 : p ≠ 2 := by omega
  have : IsCyclic (ZMod (p ^ e))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod (p ^ e))ˣ)
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hcard : Fintype.card (ZMod (p ^ e))ˣ = Nat.totient (p ^ e) := ZMod.card_units_eq_totient (p ^ e)
  have htot : Nat.totient (p ^ e) = p ^ (e - 1) * (p - 1) := Nat.totient_prime_pow hp (by omega)
  have hdvd_p1 : q - 1 ∣ p - 1 := (Nat.modEq_iff_dvd' hp.pos).mp hmod.symm
  have hdvd_card : q - 1 ∣ Fintype.card (ZMod (p ^ e))ˣ := by
    rw [hcard, htot]
    exact dvd_mul_of_dvd_right hdvd_p1 _
  have hord_g : orderOf g = Fintype.card (ZMod (p ^ e))ˣ := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  let k := Fintype.card (ZMod (p ^ e))ˣ / (q - 1)
  let ω : (ZMod (p ^ e))ˣ := g ^ k
  have hord_ω : orderOf ω = q - 1 := by
    rw [orderOf_pow, hord_g]
    have hmul : k * (q - 1) = Fintype.card (ZMod (p ^ e))ˣ := Nat.div_mul_cancel hdvd_card
    have hkpos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      rw [hk0, zero_mul] at hmul
      have hpos := Fintype.card_pos (α := (ZMod (p ^ e))ˣ)
      omega
    rw [← hmul, Nat.gcd_mul_right_left]
    exact Nat.mul_div_cancel_left (q - 1) hkpos
  refine ⟨ω, ?_, ?_⟩
  · rw [← hord_ω, pow_orderOf_eq_one]
  · intro r hr1 hr2
    -- In `ZMod (p ^ e)`, `x` is a unit iff its reduction mod `p` is nonzero.
    have hne : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) ((ω : ZMod (p ^ e)) ^ r - 1) ≠ 0 := by
      intro hzero
      rw [map_sub, map_one, sub_eq_zero] at hzero
      have hpow1 := zmod_pow_prime_pow_eq_one_of_cast_eq_one hp he ((ω : ZMod (p ^ e)) ^ r) hzero
      have hpow_u : (ω ^ r) ^ (p ^ (e - 1)) = 1 := by
        ext
        simpa using hpow1
      rw [← pow_mul] at hpow_u
      have hdvd_ord : orderOf ω ∣ r * p ^ (e - 1) := orderOf_dvd_of_pow_eq_one hpow_u
      rw [hord_ω] at hdvd_ord
      have hcop_p : Nat.Coprime (q - 1) p := by
        have h1 : p % (q - 1) = 1 % (q - 1) := hmod
        rw [Nat.mod_eq_of_lt (by omega : 1 < q - 1)] at h1
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, h1, Nat.gcd_one_left]
      have hcop_pow : Nat.Coprime (q - 1) (p ^ (e - 1)) := hcop_p.pow_right (e - 1)
      have hdvd_r : q - 1 ∣ r := hcop_pow.dvd_of_dvd_mul_right hdvd_ord
      have hle_r : q - 1 ≤ r := Nat.le_of_dvd (by omega) hdvd_r
      omega
    -- Lift non-zero mod `p` to `IsUnit` in `ZMod (p ^ e)`.
    have hcop_val : Nat.Coprime (((ω : ZMod (p ^ e)) ^ r - 1).val) p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hdvd
      apply hne
      have h1 : ((((ω : ZMod (p ^ e)) ^ r - 1).val : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      have h2 : (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
          ((((ω : ZMod (p ^ e)) ^ r - 1).val : ℕ) : ZMod (p ^ e)) = 0 := by
        simpa using h1
      simpa [ZMod.natCast_zmod_val] using h2
    have hcop_pe : Nat.Coprime (((ω : ZMod (p ^ e)) ^ r - 1).val) (p ^ e) :=
      hcop_val.pow_right e
    have hunit_cast : IsUnit ((((ω : ZMod (p ^ e)) ^ r - 1).val : ℕ) : ZMod (p ^ e)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcop_pe
    simpa [ZMod.natCast_zmod_val] using hunit_cast

/-- Lemma 1(2): For every integer `q ≥ 3` and every `m > 1` all of whose prime factors satisfy
`p ≡ 1 [MOD q - 1]`, there exists `ω ∈ (ZMod m)ˣ` of exact order `q - 1` such that `ω^r - 1`
is a unit in `ZMod m` for all `1 ≤ r ≤ q - 2`. -/
theorem lemma1_crt_omega {q m : ℕ} (hq : 3 ≤ q) (hm : 1 < m)
    (hprimes : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ≡ 1 [MOD q - 1]) :
    ∃ ω : (ZMod m)ˣ, orderOf ω = q - 1 ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ q - 2 → IsUnit ((ω : ZMod m) ^ r - 1) := by
  -- First prove existence of `ω` with `ω^(q-1) = 1` and `IsUnit (ω^r - 1)` by strong induction on `m`.
  suffices hmain : ∀ n : ℕ, 1 < n → (∀ p : ℕ, Nat.Prime p → p ∣ n → p ≡ 1 [MOD q - 1]) →
      ∃ ω : (ZMod n)ˣ, ω ^ (q - 1) = 1 ∧
        ∀ r : ℕ, 1 ≤ r → r ≤ q - 2 → IsUnit ((ω : ZMod n) ^ r - 1) by
    rcases hmain m hm hprimes with ⟨ω, hpow, hunit⟩
    refine ⟨ω, ?_, hunit⟩
    have hdvd : orderOf ω ∣ q - 1 := orderOf_dvd_of_pow_eq_one hpow
    have hpos : 0 < orderOf ω := orderOf_pos ω
    have hle : orderOf ω ≤ q - 1 := Nat.le_of_dvd (by omega) hdvd
    by_contra hne
    have hlt : orderOf ω ≤ q - 2 := by omega
    have hu := hunit (orderOf ω) hpos hlt
    have h0 : (ω : ZMod m) ^ orderOf ω - 1 = 0 := by
      have h1 : (ω : ZMod m) ^ orderOf ω = 1 := by
        rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]; rfl
      exact sub_eq_zero.mpr h1
    rw [h0] at hu
    have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
    exact not_isUnit_zero hu
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hpn
    let p := n.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    let e := n.factorization p
    have he : 1 ≤ e := by
      have := hp.dvd_iff_one_le_factorization (by omega : n ≠ 0)
      exact this.mp hpdvd
    have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
    let m2 := n / p ^ e
    have hmul : p ^ e * m2 = n := Nat.mul_div_cancel' hpe_dvd
    by_cases hm2 : m2 = 1
    · have hneq : n = p ^ e := by rw [← hmul, hm2, mul_one]
      have hres := exists_omega_prime_pow hq hp he (hpn p hp hpdvd)
      rwa [← hneq] at hres
    · have hm2_pos : 0 < m2 := by
        by_contra h0
        have hm20 : m2 = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm20, mul_zero] at hmul
        omega
      have hm2_gt : 1 < m2 := by omega
      have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
      have hm2_lt : m2 < n := by
        rw [← hmul]
        exact lt_mul_of_one_lt_left hm2_pos hpe_gt
      have hcop : Nat.Coprime (p ^ e) m2 := by
        rw [Nat.coprime_comm]
        have hnotdvd : ¬ p ∣ m2 := Nat.not_dvd_ordCompl hp (by omega : n ≠ 0)
        exact (hp.coprime_iff_not_dvd.mpr hnotdvd).symm.pow_right e
      have hpm2 : ∀ p' : ℕ, Nat.Prime p' → p' ∣ m2 → p' ≡ 1 [MOD q - 1] := fun p' hp' hd =>
        hpn p' hp' (dvd_trans hd ⟨p ^ e, by rw [mul_comm, hmul]⟩)
      rcases exists_omega_prime_pow hq hp he (hpn p hp hpdvd) with ⟨ω1, hpow1, hunit1⟩
      rcases ih m2 hm2_lt hm2_gt hpm2 with ⟨ω2, hpow2, hunit2⟩
      -- Combine via Chinese Remainder Theorem
      have hcrt : ZMod n ≃+* ZMod (p ^ e) × ZMod m2 := by
        rw [← hmul]
        exact ZMod.chineseRemainder hcop
      let ω_val : ZMod n := hcrt.symm ((ω1 : ZMod (p ^ e)), (ω2 : ZMod m2))
      have hω_unit : IsUnit ω_val := by
        have hprod : IsUnit ((ω1 : ZMod (p ^ e)), (ω2 : ZMod m2)) :=
          isUnit_iff_exists_inv.mpr ⟨((ω1⁻¹ : (ZMod (p ^ e))ˣ), (ω2⁻¹ : (ZMod m2)ˣ)), by
            ext <;> simp⟩
        exact hprod.map hcrt.symm.toRingHom
      obtain ⟨ω, hω⟩ := hω_unit
      refine ⟨ω, ?_, ?_⟩
      · ext
        apply hcrt.injective
        rw [Units.val_pow_eq_pow_val, hω, map_pow, Units.val_one, map_one]
        simp only [ω_val, RingEquiv.apply_symm_apply]
        ext
        · simpa [← Units.val_pow_eq_pow_val] using congrArg Units.val hpow1
        · simpa [← Units.val_pow_eq_pow_val] using congrArg Units.val hpow2
      · intro r hr1 hr2
        have hmap : hcrt ((ω : ZMod n) ^ r - 1) =
            ((ω1 : ZMod (p ^ e)) ^ r - 1, (ω2 : ZMod m2) ^ r - 1) := by
          rw [hω, map_sub, map_pow, map_one]
          simp [ω_val]
          rfl
        have hu1 := hunit1 r hr1 hr2
        have hu2 := hunit2 r hr1 hr2
        rcases isUnit_iff_exists_inv.mp hu1 with ⟨inv1, hinv1⟩
        rcases isUnit_iff_exists_inv.mp hu2 with ⟨inv2, hinv2⟩
        have hprod_u : IsUnit ((ω1 : ZMod (p ^ e)) ^ r - 1, (ω2 : ZMod m2) ^ r - 1) :=
          isUnit_iff_exists_inv.mpr ⟨(inv1, inv2), by ext <;> simp [hinv1, hinv2]⟩
        have hback := hprod_u.map hcrt.symm.toRingHom
        rw [← hmap] at hback
        simpa using hback

/-! ### Lemma 2: Elementary Two-Prime Density -/

/-- `log p₁ / log p₂` is irrational for distinct primes `p₁, p₂`. -/
private lemma log_div_log_irrational {p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (hne : p₁ ≠ p₂) : ∀ a b : ℕ, 0 < b → (a : ℝ) / (b : ℝ) ≠ Real.log p₁ / Real.log p₂ := by
  intro a b hb heq
  have hp1_gt : (1 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp₁.one_lt
  have hp2_gt : (1 : ℝ) < (p₂ : ℝ) := by exact_mod_cast hp₂.one_lt
  have hlog1 : 0 < Real.log (p₁ : ℝ) := Real.log_pos hp1_gt
  have hlog2 : 0 < Real.log (p₂ : ℝ) := Real.log_pos hp2_gt
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hmul : (a : ℝ) * Real.log (p₂ : ℝ) = (b : ℝ) * Real.log (p₁ : ℝ) := by
    field_simp at heq
    linarith
  have hexp : Real.exp ((a : ℝ) * Real.log (p₂ : ℝ)) = Real.exp ((b : ℝ) * Real.log (p₁ : ℝ)) :=
    congrArg Real.exp hmul
  have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by linarith
  have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by linarith
  rw [← Real.log_pow, ← Real.log_pow, Real.exp_log (pow_pos hp2_pos a),
      Real.exp_log (pow_pos hp1_pos b)] at hexp
  have hnat : p₂ ^ a = p₁ ^ b := by exact_mod_cast hexp
  have hdvd : p₁ ∣ p₂ ^ a := by
    rw [hnat]
    exact dvd_pow_self p₁ (by omega)
  have hdvd2 : p₁ ∣ p₂ := hp₁.dvd_of_dvd_pow hdvd
  have heq_p : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hdvd2
  exact hne heq_p

/-- Lemma 2 (`lem:kronecker`): For distinct primes `p₁, p₂` and `η > 0`, there exists `x₀ > 0`
such that for every `x ≥ x₀`, there exist `a, b : ℕ` with `x ≤ p₁^a * p₂^b ≤ (1 + η) * x`. -/
theorem lemma2_two_prime_density {p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (hne : p₁ ≠ p₂) {η : ℝ} (hη : 0 < η) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∃ a b : ℕ, x ≤ (p₁ : ℝ) ^ a * (p₂ : ℝ) ^ b ∧
        (p₁ : ℝ) ^ a * (p₂ : ℝ) ^ b ≤ (1 + η) * x := by
  have hp1_gt : (1 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp₁.one_lt
  have hp2_gt : (1 : ℝ) < (p₂ : ℝ) := by exact_mod_cast hp₂.one_lt
  have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by linarith
  have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by linarith
  have hlog1 : 0 < Real.log (p₁ : ℝ) := Real.log_pos hp1_gt
  have hlog2 : 0 < Real.log (p₂ : ℝ) := Real.log_pos hp2_gt
  let θ : ℝ := Real.log (p₁ : ℝ) / Real.log (p₂ : ℝ)
  have hθ_pos : 0 < θ := div_pos hlog1 hlog2
  -- Choose `δ ∈ (0, 1)` with `p₂ ^ δ ≤ 1 + η`.
  let δ : ℝ := min (1 / 2) (Real.log (1 + η) / Real.log (p₂ : ℝ))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (Real.log_pos (by linarith)) hlog2)
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hp2_δ : (p₂ : ℝ) ^ δ ≤ 1 + η := by
    rw [Real.rpow_def_of_pos hp2_pos]
    have hle : Real.log (p₂ : ℝ) * δ ≤ Real.log (1 + η) := by
      have h1 : δ ≤ Real.log (1 + η) / Real.log (p₂ : ℝ) := min_le_right _ _
      calc Real.log (p₂ : ℝ) * δ
          ≤ Real.log (p₂ : ℝ) * (Real.log (1 + η) / Real.log (p₂ : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hlog2)
        _ = Real.log (1 + η) := mul_div_cancel₀ _ (ne_of_gt hlog2)
    calc Real.exp (Real.log (p₂ : ℝ) * δ)
        ≤ Real.exp (Real.log (1 + η)) := Real.exp_le_exp.mpr hle
      _ = 1 + η := Real.exp_log (by linarith)
  -- Pigeonhole on `K + 1` fractional parts `{k * θ}` into `K` bins of width `1 / K ≤ δ`.
  let K : ℕ := Nat.ceil (1 / δ)
  have hK_pos : 0 < K := Nat.ceil_pos.mpr (div_pos one_pos hδ_pos)
  have hK_inv : (1 : ℝ) / (K : ℝ) ≤ δ := by
    have h1 : 1 / δ ≤ (K : ℝ) := Nat.le_ceil (1 / δ)
    have hK_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    rw [div_le_iff₀ hK_r]
    rw [div_le_iff₀ hδ_pos] at h1
    linarith
  let bin : Fin (K + 1) → Fin K := fun k =>
    ⟨Nat.floor ((K : ℝ) * Int.fract ((k.val : ℝ) * θ)), by
      have hlt : Int.fract ((k.val : ℝ) * θ) < 1 := Int.fract_lt_one _
      have hmul : (K : ℝ) * Int.fract ((k.val : ℝ) * θ) < (K : ℝ) := by
        have hK_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
        nlinarith
      exact Nat.floor_lt (mul_nonneg (Nat.cast_nonneg K) (Int.fract_nonneg _)) |>.mpr hmul⟩
  have hnotinj : ¬ Function.Injective bin := by
    intro hinj
    have := Fintype.card_le_of_injective bin hinj
    simp at this
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨i₁, i₂, hbin, hne_i⟩
  -- Ensure `k₁ < k₂`.
  have hex_pair : ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧ k₂ ≤ K ∧
      |Int.fract ((k₂ : ℝ) * θ) - Int.fract ((k₁ : ℝ) * θ)| < δ := by
    have hclose : ∀ a b : Fin (K + 1), bin a = bin b →
        |Int.fract ((b.val : ℝ) * θ) - Int.fract ((a.val : ℝ) * θ)| < δ := by
      intro a b hab
      have hf : Nat.floor ((K : ℝ) * Int.fract ((a.val : ℝ) * θ)) =
          Nat.floor ((K : ℝ) * Int.fract ((b.val : ℝ) * θ)) := congrArg Fin.val hab
      set m := Nat.floor ((K : ℝ) * Int.fract ((a.val : ℝ) * θ))
      have ha_lo : (m : ℝ) ≤ (K : ℝ) * Int.fract ((a.val : ℝ) * θ) :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (Int.fract_nonneg _))
      have ha_hi : (K : ℝ) * Int.fract ((a.val : ℝ) * θ) < (m : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hb_lo : (m : ℝ) ≤ (K : ℝ) * Int.fract ((b.val : ℝ) * θ) := by
        rw [hf]; exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (Int.fract_nonneg _))
      have hb_hi : (K : ℝ) * Int.fract ((b.val : ℝ) * θ) < (m : ℝ) + 1 := by
        rw [hf]; exact Nat.lt_floor_add_one _
      have hK_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
      have hdiff : |(K : ℝ) * Int.fract ((b.val : ℝ) * θ) - (K : ℝ) * Int.fract ((a.val : ℝ) * θ)| < 1 := by
        rw [abs_lt]; constructor <;> linarith
      have hfact : |(K : ℝ) * (Int.fract ((b.val : ℝ) * θ) - Int.fract ((a.val : ℝ) * θ))| < 1 := by
        simpa [mul_sub] using hdiff
      rw [abs_mul, abs_of_pos hK_r] at hfact
      have hlt_inv : |Int.fract ((b.val : ℝ) * θ) - Int.fract ((a.val : ℝ) * θ)| < 1 / (K : ℝ) := by
        rw [lt_div_iff₀ hK_r]; linarith
      exact lt_of_lt_of_le hlt_inv hK_inv
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_i) with hlt | hgt
    · exact ⟨i₁.val, i₂.val, hlt, Nat.le_of_lt_succ i₂.isLt, hclose i₁ i₂ hbin⟩
    · exact ⟨i₂.val, i₁.val, hgt, Nat.le_of_lt_succ i₁.isLt, hclose i₂ i₁ hbin.symm⟩
  rcases hex_pair with ⟨k₁, k₂, hk_lt, _, hdiff⟩
  let h : ℕ := k₂ - k₁
  have hh_pos : 0 < h := by omega
  let γ : ℝ := Int.fract ((h : ℝ) * θ)
  have hγ_ne_zero : γ ≠ 0 := by
    intro h0
    have hint : (h : ℝ) * θ = (⌊(h : ℝ) * θ⌋ : ℝ) := by
      have : (h : ℝ) * θ - (⌊(h : ℝ) * θ⌋ : ℝ) = 0 := h0
      linarith
    set n : ℤ := ⌊(h : ℝ) * θ⌋
    have hn_pos : 0 < n := by
      by_contra hle
      have : (n : ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp hle)
      have : (0 : ℝ) < (h : ℝ) * θ := mul_pos (by exact_mod_cast hh_pos) hθ_pos
      linarith
    have hnat : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (le_of_lt hn_pos)
    have hdiv : (n.toNat : ℝ) / (h : ℝ) = Real.log (p₁ : ℝ) / Real.log (p₂ : ℝ) := by
      rw [hnat, ← hint]
      have hh_r : (h : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hh_pos)
      simp [θ, mul_div_cancel_left₀ _ hh_r]
    exact log_div_log_irrational hp₁ hp₂ hne n.toNat h hh_pos hdiv
  have hγ_pos : 0 < γ := lt_of_le_of_ne (Int.fract_nonneg _) hγ_ne_zero.symm
  have hγ_lt_one : γ < 1 := Int.fract_lt_one _
  -- Show `min γ (1 - γ) < δ`.
  have hγ_small : γ < δ ∨ 1 - γ < δ := by
    have hsub : (h : ℝ) * θ = ((k₂ : ℝ) * θ) - ((k₁ : ℝ) * θ) := by
      have : (h : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) := by exact_mod_cast (Nat.cast_sub (le_of_lt hk_lt))
      rw [this]; ring
    set f₁ := Int.fract ((k₁ : ℝ) * θ)
    set f₂ := Int.fract ((k₂ : ℝ) * θ)
    have hdiff_eq : (h : ℝ) * θ - (f₂ - f₁) = ((⌊(k₂ : ℝ) * θ⌋ - ⌊(k₁ : ℝ) * θ⌋ : ℤ) : ℝ) := by
      rw [hsub]
      simp only [f₁, f₂, Int.fract, Int.cast_sub]
      ring
    by_cases hle : f₁ ≤ f₂
    · left
      have hf_ge : 0 ≤ f₂ - f₁ := by linarith
      have hf_lt : f₂ - f₁ < 1 := by
        have := Int.fract_nonneg ((k₁ : ℝ) * θ)
        have := Int.fract_lt_one ((k₂ : ℝ) * θ)
        linarith
      have hγ_eq : γ = f₂ - f₁ := by
        have h1 : (h : ℝ) * θ = (f₂ - f₁) + ((⌊(k₂ : ℝ) * θ⌋ - ⌊(k₁ : ℝ) * θ⌋ : ℤ) : ℝ) := by
          linarith
        rw [show γ = Int.fract ((h : ℝ) * θ) from rfl, h1, Int.fract_add_intCast,
            Int.fract_eq_self.mpr ⟨hf_ge, hf_lt⟩]
      rw [hγ_eq]
      exact (abs_lt.mp hdiff).2
    · right
      have hf_gt : f₂ < f₁ := not_le.mp hle
      have hf_ge : 0 ≤ f₂ - f₁ + 1 := by
        have := Int.fract_nonneg ((k₂ : ℝ) * θ)
        have := Int.fract_lt_one ((k₁ : ℝ) * θ)
        linarith
      have hf_lt : f₂ - f₁ + 1 < 1 := by linarith
      have hγ_eq : γ = f₂ - f₁ + 1 := by
        have h1 : (h : ℝ) * θ = (f₂ - f₁ + 1) + ((⌊(k₂ : ℝ) * θ⌋ - ⌊(k₁ : ℝ) * θ⌋ - 1 : ℤ) : ℝ) := by
          rw [Int.cast_sub, Int.cast_sub, Int.cast_one]
          rw [Int.cast_sub] at hdiff_eq
          linarith
        rw [show γ = Int.fract ((h : ℝ) * θ) from rfl, h1, Int.fract_add_intCast,
            Int.fract_eq_self.mpr ⟨hf_ge, hf_lt⟩]
      rw [hγ_eq]
      have := (abs_lt.mp hdiff).1
      linarith
  let α : ℝ := min γ (1 - γ)
  have hα_pos : 0 < α := lt_min hγ_pos (by linarith)
  have hα_lt_δ : α < δ := by
    rcases hγ_small with h1 | h2
    · exact lt_of_le_of_lt (min_le_left _ _) h1
    · exact lt_of_le_of_lt (min_le_right _ _) h2
  let L : ℕ := Nat.ceil (1 / α)
  let M : ℕ := L * h
  refine ⟨(p₁ : ℝ) ^ M, pow_pos hp1_pos M, fun x hx => ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (pow_pos hp1_pos M) hx
  let y : ℝ := Real.log x / Real.log (p₂ : ℝ)
  have hy_ge : (M : ℝ) * θ ≤ y := by
    have hlogx : Real.log ((p₁ : ℝ) ^ M) ≤ Real.log x := Real.log_le_log (pow_pos hp1_pos M) hx
    rw [Real.log_pow] at hlogx
    have : (M : ℝ) * θ = (M : ℝ) * Real.log (p₁ : ℝ) / Real.log (p₂ : ℝ) := by ring
    rw [this]
    exact div_le_div_of_nonneg_right hlogx (le_of_lt hlog2)
  -- Find `j ≤ L` so that `Int.fract ((j * h : ℕ) * θ - y) < δ`.
  have hex_j : ∃ j : ℕ, j ≤ L ∧ Int.fract (((j * h : ℕ) : ℝ) * θ - y) ≤ δ := by
    set t := Int.fract (-y)
    have ht_ge : 0 ≤ t := Int.fract_nonneg _
    have ht_lt : t < 1 := Int.fract_lt_one _
    have hstep : ∀ j : ℕ, Int.fract (((j * h : ℕ) : ℝ) * θ - y) = Int.fract (t + (j : ℝ) * γ) := by
      intro j
      have h1 : (((j * h : ℕ) : ℝ) * θ - y) - (t + (j : ℝ) * γ) =
          (((j : ℤ) * ⌊(h : ℝ) * θ⌋ + ⌊-y⌋ : ℤ) : ℝ) := by
        simp only [t, γ, Int.fract, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        ring
      have h2 : (((j * h : ℕ) : ℝ) * θ - y) =
          (t + (j : ℝ) * γ) + (((j : ℤ) * ⌊(h : ℝ) * θ⌋ + ⌊-y⌋ : ℤ) : ℝ) := by linarith
      rw [h2, Int.fract_add_intCast]
    rcases hγ_small with hγ_δ | h1γ_δ
    · -- Case 1: `γ < δ`.
      by_cases ht0 : t = 0
      · refine ⟨0, Nat.zero_le L, ?_⟩
        rw [hstep 0, ht0]
        simp [le_of_lt hδ_pos]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht_ge (Ne.symm ht0)
        let j : ℕ := Nat.ceil ((1 - t) / γ)
        have hj_le : j ≤ L := by
          apply Nat.ceil_mono
          calc (1 - t) / γ ≤ 1 / γ := div_le_div_of_nonneg_right (by linarith) (le_of_lt hγ_pos)
            _ ≤ 1 / α := div_le_div_of_nonneg_left zero_le_one hα_pos (min_le_left _ _)
        refine ⟨j, hj_le, ?_⟩
        rw [hstep j]
        have hj_pos : 0 < j := Nat.ceil_pos.mpr (div_pos (by linarith) hγ_pos)
        have hj_lo : (1 - t) / γ ≤ (j : ℝ) := Nat.le_ceil _
        have hj_hi : ((j - 1 : ℕ) : ℝ) < (1 - t) / γ := by
          have := Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ 1 - t) (le_of_lt hγ_pos))
          have hsub1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by exact_mod_cast (Nat.cast_sub hj_pos)
          have hnot : ¬ (1 - t) / γ ≤ ((j - 1 : ℕ) : ℝ) := by
            intro hle
            have := Nat.ceil_le.mpr hle
            omega
          exact not_le.mp hnot
        have hlo1 : 1 ≤ t + (j : ℝ) * γ := by
          rw [div_le_iff₀ hγ_pos] at hj_lo; linarith
        have hhi1 : t + (j : ℝ) * γ < 1 + γ := by
          rw [lt_div_iff₀ hγ_pos] at hj_hi
          have hsub1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by exact_mod_cast (Nat.cast_sub hj_pos)
          rw [hsub1] at hj_hi
          linarith
        have hfr : Int.fract (t + (j : ℝ) * γ) = t + (j : ℝ) * γ - 1 := by
          have h1 : t + (j : ℝ) * γ = (t + (j : ℝ) * γ - 1) + ((1 : ℤ) : ℝ) := by push_cast; ring
          conv_lhs => rw [h1]
          rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        rw [hfr]
        linarith
    · -- Case 2: `1 - γ < δ`.
      set β := 1 - γ
      have hβ_pos : 0 < β := by linarith
      let j : ℕ := Nat.floor (t / β)
      have hj_le : j ≤ L := by
        have h1 : (j : ℝ) ≤ t / β := Nat.floor_le (div_nonneg ht_ge (le_of_lt hβ_pos))
        have h2 : t / β ≤ 1 / β := div_le_div_of_nonneg_right (le_of_lt ht_lt) (le_of_lt hβ_pos)
        have h3 : 1 / β ≤ 1 / α := div_le_div_of_nonneg_left zero_le_one hα_pos (min_le_right _ _)
        have h4 : 1 / α ≤ (L : ℝ) := Nat.le_ceil _
        exact_mod_cast (le_trans h1 (le_trans h2 (le_trans h3 h4)))
      refine ⟨j, hj_le, ?_⟩
      rw [hstep j]
      have hj_lo : (j : ℝ) ≤ t / β := Nat.floor_le (div_nonneg ht_ge (le_of_lt hβ_pos))
      have hj_hi : t / β < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlo0 : 0 ≤ t - (j : ℝ) * β := by
        rw [le_div_iff₀ hβ_pos] at hj_lo; linarith
      have hhi0 : t - (j : ℝ) * β < β := by
        rw [div_lt_iff₀ hβ_pos] at hj_hi; linarith
      have hfr : Int.fract (t + (j : ℝ) * γ) = t - (j : ℝ) * β := by
        have : t + (j : ℝ) * γ = (t - (j : ℝ) * β) + ((j : ℤ) : ℝ) := by
          simp only [β, Int.cast_natCast]; ring
        rw [this, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hlo0, by linarith⟩]
      rw [hfr]
      linarith
  rcases hex_j with ⟨j, hj_le, hr_le⟩
  let a : ℕ := j * h
  have ha_le : a ≤ M := Nat.mul_le_mul_right h hj_le
  set r_a := Int.fract ((a : ℝ) * θ - y)
  have hr_ge : 0 ≤ r_a := Int.fract_nonneg _
  let b_int : ℤ := -⌊(a : ℝ) * θ - y⌋
  have hb_eq : (b_int : ℝ) = y + r_a - (a : ℝ) * θ := by
    simp only [b_int, r_a, Int.fract, Int.cast_neg]
    ring
  have hb_nonneg : 0 ≤ b_int := by
    have hreal : (0 : ℝ) ≤ (b_int : ℝ) := by
      rw [hb_eq]
      have ha_r : (a : ℝ) ≤ (M : ℝ) := by exact_mod_cast ha_le
      have : (a : ℝ) * θ ≤ (M : ℝ) * θ := mul_le_mul_of_nonneg_right ha_r (le_of_lt hθ_pos)
      linarith
    exact_mod_cast hreal
  let b : ℕ := b_int.toNat
  have hb_nat : (b : ℝ) = y + r_a - (a : ℝ) * θ := by
    rw [← hb_eq]
    exact_mod_cast Int.toNat_of_nonneg hb_nonneg
  refine ⟨a, b, ?_, ?_⟩
  · -- `x ≤ p₁^a * p₂^b`
    have heq : (p₁ : ℝ) ^ a * (p₂ : ℝ) ^ b = x * (p₂ : ℝ) ^ r_a := by
      have h1 : (p₁ : ℝ) ^ a = Real.exp ((a : ℝ) * Real.log (p₁ : ℝ)) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos hp1_pos a)]
      have h2 : (p₂ : ℝ) ^ b = Real.exp ((b : ℝ) * Real.log (p₂ : ℝ)) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos hp2_pos b)]
      have h3 : (p₂ : ℝ) ^ r_a = Real.exp (r_a * Real.log (p₂ : ℝ)) := by
        rw [Real.rpow_def_of_pos hp2_pos, mul_comm]
      have h4 : x = Real.exp (y * Real.log (p₂ : ℝ)) := by
        simp only [y, div_mul_cancel₀ _ (ne_of_gt hlog2), Real.exp_log hx_pos]
      rw [h1, h2, h3, h4, ← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [hb_nat]
      have hθ_mul : θ * Real.log (p₂ : ℝ) = Real.log (p₁ : ℝ) :=
        div_mul_cancel₀ _ (ne_of_gt hlog2)
      calc (a : ℝ) * Real.log (p₁ : ℝ) + (y + r_a - (a : ℝ) * θ) * Real.log (p₂ : ℝ)
          = (a : ℝ) * (Real.log (p₁ : ℝ) - θ * Real.log (p₂ : ℝ)) +
              (y * Real.log (p₂ : ℝ) + r_a * Real.log (p₂ : ℝ)) := by ring
        _ = y * Real.log (p₂ : ℝ) + r_a * Real.log (p₂ : ℝ) := by rw [hθ_mul]; ring
    rw [heq]
    have hge1 : 1 ≤ (p₂ : ℝ) ^ r_a := Real.one_le_rpow (le_of_lt hp2_gt) hr_ge
    nlinarith
  · -- `p₁^a * p₂^b ≤ (1 + η) * x`
    have heq : (p₁ : ℝ) ^ a * (p₂ : ℝ) ^ b = x * (p₂ : ℝ) ^ r_a := by
      have h1 : (p₁ : ℝ) ^ a = Real.exp ((a : ℝ) * Real.log (p₁ : ℝ)) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos hp1_pos a)]
      have h2 : (p₂ : ℝ) ^ b = Real.exp ((b : ℝ) * Real.log (p₂ : ℝ)) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos hp2_pos b)]
      have h3 : (p₂ : ℝ) ^ r_a = Real.exp (r_a * Real.log (p₂ : ℝ)) := by
        rw [Real.rpow_def_of_pos hp2_pos, mul_comm]
      have h4 : x = Real.exp (y * Real.log (p₂ : ℝ)) := by
        simp only [y, div_mul_cancel₀ _ (ne_of_gt hlog2), Real.exp_log hx_pos]
      rw [h1, h2, h3, h4, ← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [hb_nat]
      have hθ_mul : θ * Real.log (p₂ : ℝ) = Real.log (p₁ : ℝ) :=
        div_mul_cancel₀ _ (ne_of_gt hlog2)
      calc (a : ℝ) * Real.log (p₁ : ℝ) + (y + r_a - (a : ℝ) * θ) * Real.log (p₂ : ℝ)
          = (a : ℝ) * (Real.log (p₁ : ℝ) - θ * Real.log (p₂ : ℝ)) +
              (y * Real.log (p₂ : ℝ) + r_a * Real.log (p₂ : ℝ)) := by ring
        _ = y * Real.log (p₂ : ℝ) + r_a * Real.log (p₂ : ℝ) := by rw [hθ_mul]; ring
    rw [heq]
    have hle_δ : (p₂ : ℝ) ^ r_a ≤ (p₂ : ℝ) ^ δ :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hp2_gt) hr_le
    calc x * (p₂ : ℝ) ^ r_a ≤ x * (p₂ : ℝ) ^ δ := mul_le_mul_of_nonneg_left hle_δ (le_of_lt hx_pos)
      _ ≤ x * (1 + η) := mul_le_mul_of_nonneg_left hp2_δ (le_of_lt hx_pos)
      _ = (1 + η) * x := mul_comm _ _

end InfoTheory.PaperProofs.LiftedAffinePirCodes
