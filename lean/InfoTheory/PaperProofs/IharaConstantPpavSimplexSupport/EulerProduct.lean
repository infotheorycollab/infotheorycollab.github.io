import InfoTheory.PaperProofs.IharaConstantPpavSimplexSupport.Defs

/-!
# Euler-Product Integrality, Prefix Matching (Lemma 1), and Möbius Tail Positivity

Proves Lemma 1 (`lem:euler-int`):
1. For any `L(z) = ∏_{i=1}^{2g} (1 - α_i z) ∈ 1 + z ℤ[z]`, the virtual place counts
   `B_d = (1/d) ∑_{m | d} μ(d/m) N_m` are integers for all `d ≥ 1`, and the formal power series
   identities `Z^{virt}(z) = ∏_{d ≥ 1} (1 - z^d)^{-B_d}` and
   `L(z) = ∏_{d ≥ 1} (1 - z^d)^{-(B_d - B_d(ℙ¹))}` hold in `ℤ[[z]]`.
2. If `L(z) ≡ ∏_{d=1}^{D₀} (1 - z^d)^{-m_d} (mod z^{K+1})` for `m_d ∈ ℕ`, then
   `B_d = B_d(ℙ¹) + m_d` for every `1 ≤ d ≤ K`.

Also proves the elementary Möbius tail positivity bound (Step 5 of Theorem 1):
`m * B_m > s^m * (s^m - 9g - 3)` whenever `q ≥ 2` and all roots satisfy `‖α_i‖ = √q`.
-/

noncomputable section

open Real Complex Polynomial PowerSeries Finset BigOperators ArithmeticFunction

namespace InfoTheory.PaperProofs.IharaConstantPpavSimplex

/-! ### Helper: Möbius Divisor Sum -/

lemma sum_moebius_divisors_eq_zero {n : ℕ} (hn : 1 < n) :
    ∑ d ∈ Nat.divisors n, (ArithmeticFunction.moebius d : ℤ) = 0 := by
  have h1 := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.coe_zeta_mul_moebius
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply_ne (by omega)] at h1
  have h2 : ∑ x ∈ Nat.divisorsAntidiagonal n,
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) x.1 : ℤ) *
        ArithmeticFunction.moebius x.2 =
      ∑ d ∈ Nat.divisors n, (ArithmeticFunction.moebius d : ℤ) := by
    rw [Nat.sum_divisorsAntidiagonal' (f := fun a b =>
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) a : ℤ) * ArithmeticFunction.moebius b)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1) hd_pos
    simp [ArithmeticFunction.zeta_apply, Nat.ne_of_gt hnd_pos]
  rw [← h2]
  exact h1

/-! ### Formal Power Series Units and Logarithmic Derivative -/

/-- A power series `F ∈ R[[X]]` with constant coefficient `1` is a unit. -/
def unitOfCoeffZeroOne {R : Type*} [CommRing R] (F : PowerSeries R)
    (h0 : PowerSeries.constantCoeff F = 1) : (PowerSeries R)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [h0]; exact isUnit_one)).unit

@[simp]
lemma val_unitOfCoeffZeroOne {R : Type*} [CommRing R] (F : PowerSeries R)
    (h0 : PowerSeries.constantCoeff F = 1) :
    ((unitOfCoeffZeroOne F h0 : (PowerSeries R)ˣ) : PowerSeries R) = F := rfl

lemma constantCoeff_unit_inv {R : Type*} [CommRing R] (u : (PowerSeries R)ˣ)
    (hu0 : PowerSeries.constantCoeff (u : PowerSeries R) = 1) :
    PowerSeries.constantCoeff ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) = 1 := by
  have hm := congrArg PowerSeries.constantCoeff (Units.mul_inv u)
  rw [map_mul, hu0, one_mul, map_one] at hm
  exact hm

lemma constantCoeff_unit_zpow {R : Type*} [CommRing R] (u : (PowerSeries R)ˣ)
    (hu0 : PowerSeries.constantCoeff (u : PowerSeries R) = 1) (c : ℤ) :
    PowerSeries.constantCoeff ((u ^ c : (PowerSeries R)ˣ) : PowerSeries R) = 1 := by
  cases c with
  | ofNat n =>
    change PowerSeries.constantCoeff ((u : PowerSeries R) ^ n) = 1
    rw [map_pow, hu0, one_pow]
  | negSucc n =>
    change PowerSeries.constantCoeff (((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) ^ (n + 1)) = 1
    rw [map_pow, constantCoeff_unit_inv u hu0, one_pow]

/-- The unit `(1 - X^d) ∈ (R[[X]])ˣ` for `d ≥ 1` (and `1` for `d = 0`). -/
def oneSubXPowUnit {R : Type*} [CommRing R] (d : ℕ) : (PowerSeries R)ˣ :=
  unitOfCoeffZeroOne (if d = 0 then 1 else 1 - PowerSeries.X ^ d) (by
    split_ifs with h
    · exact map_one _
    · rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow h, sub_zero])

lemma val_oneSubXPowUnit {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d) :
    ((oneSubXPowUnit (R := R) d : (PowerSeries R)ˣ) : PowerSeries R) = 1 - PowerSeries.X ^ d := by
  simp [oneSubXPowUnit, show d ≠ 0 by omega]

lemma constantCoeff_oneSubXPowUnit {R : Type*} [CommRing R] (d : ℕ) :
    PowerSeries.constantCoeff ((oneSubXPowUnit (R := R) d : (PowerSeries R)ˣ) : PowerSeries R) = 1 := by
  unfold oneSubXPowUnit
  simp only [val_unitOfCoeffZeroOne]
  split_ifs with h
  · exact map_one _
  · rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow h, sub_zero]

/-- The unit `(1 - c * X) ∈ (R[[X]])ˣ`. -/
def oneSubCMulXUnit {R : Type*} [CommRing R] (c : R) : (PowerSeries R)ˣ :=
  unitOfCoeffZeroOne (1 - PowerSeries.C c * PowerSeries.X) (by simp)

/-- The finite Euler product `∏_{d=1}^N (1 - X^d)^{-e_d}` in `R[[X]]`. -/
def finiteEulerProd {R : Type*} [CommRing R] (N : ℕ) (e : ℕ → ℤ) : PowerSeries R :=
  ∏ d ∈ Finset.Icc 1 N,
    (((oneSubXPowUnit (R := R) d) ^ (-(e d)) : (PowerSeries R)ˣ) : PowerSeries R)

lemma constantCoeff_finiteEulerProd {R : Type*} [CommRing R] (N : ℕ) (e : ℕ → ℤ) :
    PowerSeries.constantCoeff (finiteEulerProd (R := R) N e) = 1 := by
  unfold finiteEulerProd
  rw [map_prod]
  refine Finset.prod_eq_one fun d _ =>
    constantCoeff_unit_zpow (oneSubXPowUnit (R := R) d) (constantCoeff_oneSubXPowUnit d) (-(e d))

/-- Inductively extract the unique integer Euler exponents `B̃_d ∈ ℤ` from any `F ∈ 1 + X ℤ[[X]]`.
At step `N`, `F_N = F * ∏_{d=1}^N (1 - X^d)^{B̃_d}` satisfies `F_N ≡ 1 (mod X^{N+1})`. -/
def eulerFactorStep (F : PowerSeries ℤ) : ℕ → PowerSeries ℤ × (ℕ → ℤ)
  | 0 => (F, fun _ => 0)
  | n + 1 =>
    let prev := eulerFactorStep F n
    let c := PowerSeries.coeff (n + 1) prev.1
    let u := oneSubXPowUnit (R := ℤ) (n + 1)
    (prev.1 * ((u ^ c : (PowerSeries ℤ)ˣ) : PowerSeries ℤ),
     fun d => if d = n + 1 then c else prev.2 d)

lemma coeff_oneSubXPow_zpow_lt {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d) (c : ℤ)
    {k : ℕ} (hk0 : 1 ≤ k) (hkd : k < d) :
    PowerSeries.coeff k (((oneSubXPowUnit (R := R) d ^ c : (PowerSeries R)ˣ) : PowerSeries R)) = 0 := by
  have hbase : ∀ j, 1 ≤ j → j < d →
      PowerSeries.coeff j ((oneSubXPowUnit (R := R) d : (PowerSeries R)ˣ) : PowerSeries R) = 0 := by
    intro j hj1 hj2
    rw [val_oneSubXPowUnit hd, map_sub, PowerSeries.coeff_one, if_neg (by omega),
      PowerSeries.coeff_X_pow, if_neg (by omega), sub_zero]
  have hmul : ∀ (A B : PowerSeries R),
      (∀ j, 1 ≤ j → j < d → PowerSeries.coeff j A = 0) →
      (∀ j, 1 ≤ j → j < d → PowerSeries.coeff j B = 0) →
      ∀ j, 1 ≤ j → j < d → PowerSeries.coeff j (A * B) = 0 := by
    intro A B hA hB j hj1 hj2
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp1 : p.1 = 0
    · rw [hB p.2 (by omega) (by omega), mul_zero]
    · rw [hA p.1 (by omega) (by omega), zero_mul]
  have hinv_zero : ∀ j, 1 ≤ j → j < d →
      PowerSeries.coeff j (((oneSubXPowUnit (R := R) d)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj1 hj2
      have hprod := congrArg (PowerSeries.coeff j) (Units.mul_inv (oneSubXPowUnit (R := R) d))
      rw [PowerSeries.coeff_one, if_neg (by omega), PowerSeries.coeff_mul] at hprod
      have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j,
          PowerSeries.coeff p.1 ((oneSubXPowUnit (R := R) d : (PowerSeries R)ˣ) : PowerSeries R) *
          PowerSeries.coeff p.2 (((oneSubXPowUnit (R := R) d)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) =
          PowerSeries.coeff j (((oneSubXPowUnit (R := R) d)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) := by
        rw [Finset.sum_eq_single (0, j)]
        · have h0 : PowerSeries.coeff 0 ((oneSubXPowUnit (R := R) d : (PowerSeries R)ˣ) : PowerSeries R) = 1 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact constantCoeff_oneSubXPowUnit d
          rw [h0, one_mul]
        · intro p hp hne
          simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          have hp1 : p.1 ≠ 0 := by intro h0; apply hne; ext <;> omega
          rw [hbase p.1 (by omega) (by omega), zero_mul]
        · intro hnot
          exact absurd (by simp : (0, j) ∈ Finset.HasAntidiagonal.antidiagonal j) hnot
      rw [hsum] at hprod
      exact hprod
  have hpow : ∀ (u : PowerSeries R),
      (∀ j, 1 ≤ j → j < d → PowerSeries.coeff j u = 0) →
      ∀ n : ℕ, ∀ j, 1 ≤ j → j < d → PowerSeries.coeff j (u ^ n) = 0 := by
    intro u hu n
    induction n with
    | zero => intro j hj1 _; rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega)]
    | succ n ih =>
      intro j hj1 hj2
      rw [pow_succ]
      exact hmul _ _ ih hu j hj1 hj2
  cases c with
  | ofNat n =>
    change PowerSeries.coeff k (((oneSubXPowUnit (R := R) d : (PowerSeries R)ˣ) : PowerSeries R) ^ n) = 0
    exact hpow _ hbase n k hk0 hkd
  | negSucc n =>
    change PowerSeries.coeff k ((((oneSubXPowUnit (R := R) d)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) ^ (n + 1)) = 0
    exact hpow _ hinv_zero (n + 1) k hk0 hkd

lemma coeff_oneSubXPow_zpow_self {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d) (c : ℤ) :
    PowerSeries.coeff d (((oneSubXPowUnit (R := R) d ^ c : (PowerSeries R)ˣ) : PowerSeries R)) = -c := by
  have hu0 := constantCoeff_oneSubXPowUnit (R := R) d
  have huinv0 := constantCoeff_unit_inv (oneSubXPowUnit (R := R) d) hu0
  have hbase_self : PowerSeries.coeff d ((oneSubXPowUnit (R := R) d : (PowerSeries R)ˣ) : PowerSeries R) = -1 := by
    rw [val_oneSubXPowUnit hd, map_sub, PowerSeries.coeff_one, if_neg (by omega),
      PowerSeries.coeff_X_pow, if_pos rfl, zero_sub]
  have hmul_self : ∀ (A B : PowerSeries R),
      PowerSeries.constantCoeff A = 1 → PowerSeries.constantCoeff B = 1 →
      (∀ k, 1 ≤ k → k < d → PowerSeries.coeff k A = 0) →
      PowerSeries.coeff d (A * B) = PowerSeries.coeff d A + PowerSeries.coeff d B := by
    intro A B hA0 hB0 hA
    rw [PowerSeries.coeff_mul]
    have hsub : ({(0, d), (d, 0)} : Finset (ℕ × ℕ)) ⊆ Finset.HasAntidiagonal.antidiagonal d := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega)]
      have hA0' : PowerSeries.coeff 0 A = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hA0
      have hB0' : PowerSeries.coeff 0 B = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hB0
      rw [hA0', hB0', one_mul, mul_one, add_comm]
    · intro p hp hnot
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hp1 : 1 ≤ p.1 ∧ p.1 < d := by
        constructor
        · by_contra h; apply hnot.1; ext <;> omega
        · by_contra h; apply hnot.2; ext <;> omega
      rw [hA p.1 hp1.1 hp1.2, zero_mul]
  have hinv_self : PowerSeries.coeff d (((oneSubXPowUnit (R := R) d)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) = 1 := by
    have hm := congrArg (PowerSeries.coeff d) (Units.mul_inv (oneSubXPowUnit (R := R) d))
    rw [PowerSeries.coeff_one, if_neg (by omega)] at hm
    rw [hmul_self _ _ hu0 huinv0 (fun k h1 h2 => by
      simpa using coeff_oneSubXPow_zpow_lt (R := R) hd 1 h1 h2)] at hm
    rw [hbase_self] at hm
    linear_combination hm
  have hpow_self : ∀ (u : PowerSeries R) (val : R),
      PowerSeries.constantCoeff u = 1 →
      (∀ k, 1 ≤ k → k < d → PowerSeries.coeff k u = 0) →
      PowerSeries.coeff d u = val →
      ∀ n : ℕ, PowerSeries.coeff d (u ^ n) = (n : R) * val := by
    intro u val hu0' hu' hval n
    induction n with
    | zero => simp [PowerSeries.coeff_one, show d ≠ 0 by omega]
    | succ n ih =>
      have hpow_lt : ∀ m k, 1 ≤ k → k < d → PowerSeries.coeff k (u ^ m) = 0 := by
        intro m
        induction m with
        | zero => intro k h1 _; rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega)]
        | succ m ihm =>
          intro k h1 h2
          rw [pow_succ, PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          by_cases hp1 : p.1 = 0
          · rw [hu' p.2 (by omega) (by omega), mul_zero]
          · rw [ihm p.1 (by omega) (by omega), zero_mul]
      rw [pow_succ, hmul_self _ _ (by rw [map_pow, hu0', one_pow]) hu0' (hpow_lt n), ih, hval]
      push_cast; ring
  cases c with
  | ofNat n =>
    have hpos : PowerSeries.coeff d (((oneSubXPowUnit (R := R) d ^ (Int.ofNat n) : (PowerSeries R)ˣ) : PowerSeries R)) =
        PowerSeries.coeff d (((oneSubXPowUnit (R := R) d : (PowerSeries R)ˣ) : PowerSeries R) ^ n) := by
      simp
    rw [hpos, hpow_self _ (-1) hu0 (fun k h1 h2 => by simpa using coeff_oneSubXPow_zpow_lt (R := R) hd 1 h1 h2) hbase_self n]
    simp
  | negSucc n =>
    have hneg : PowerSeries.coeff d (((oneSubXPowUnit (R := R) d ^ (Int.negSucc n) : (PowerSeries R)ˣ) : PowerSeries R)) =
        PowerSeries.coeff d ((((oneSubXPowUnit (R := R) d)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) ^ (n + 1)) := by
      simp [zpow_negSucc]
    rw [hneg, hpow_self _ 1 huinv0 (fun k h1 h2 => by simpa using coeff_oneSubXPow_zpow_lt (R := R) hd (-1) h1 h2) hinv_self (n + 1)]
    simp [Int.negSucc_eq]

lemma eulerFactorStep_spec (F : PowerSeries ℤ) (hF0 : PowerSeries.constantCoeff F = 1) (N : ℕ) :
    PowerSeries.constantCoeff (eulerFactorStep F N).1 = 1 ∧
    (∀ k, 1 ≤ k → k ≤ N → PowerSeries.coeff k (eulerFactorStep F N).1 = 0) ∧
    (∀ d, 1 ≤ d → d ≤ N → (eulerFactorStep F N).2 d = (eulerFactorStep F d).2 d) ∧
    (eulerFactorStep F N).1 =
      F * ∏ d ∈ Finset.Icc 1 N,
        (((oneSubXPowUnit (R := ℤ) d) ^ ((eulerFactorStep F N).2 d) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  induction N with
  | zero =>
    refine ⟨hF0, fun k h1 h2 => by omega, fun d h1 h2 => by omega, ?_⟩
    simp [eulerFactorStep]
  | succ n ih =>
    rcases ih with ⟨h0, hzero, hstab, hprod⟩
    set prev := eulerFactorStep F n
    set c := PowerSeries.coeff (n + 1) prev.1
    set u := oneSubXPowUnit (R := ℤ) (n + 1)
    have huc0 : PowerSeries.constantCoeff ((u ^ c : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 :=
      constantCoeff_unit_zpow u (constantCoeff_oneSubXPowUnit (n + 1)) c
    refine ⟨?_, ?_, ?_, ?_⟩
    · change PowerSeries.constantCoeff (prev.1 * ((u ^ c : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) = 1
      rw [map_mul, h0, huc0, one_mul]
    · intro k hk1 hk2
      change PowerSeries.coeff k (prev.1 * ((u ^ c : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) = 0
      rw [PowerSeries.coeff_mul]
      by_cases hkeq : k = n + 1
      · subst hkeq
        have hsub : ({(0, n + 1), (n + 1, 0)} : Finset (ℕ × ℕ)) ⊆ Finset.HasAntidiagonal.antidiagonal (n + 1) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega)]
          have h0p : PowerSeries.coeff 0 prev.1 = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact h0
          have h0u : PowerSeries.coeff 0 ((u ^ c : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact huc0
          rw [h0p, h0u, one_mul, mul_one, coeff_oneSubXPow_zpow_self (Nat.succ_pos n) c]
          change -c + c = 0; ring
        · intro p hp hnot
          simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hp1 : 1 ≤ p.1 ∧ p.1 ≤ n := by
            constructor
            · by_contra h; apply hnot.1; ext <;> omega
            · by_contra h; apply hnot.2; ext <;> omega
          rw [hzero p.1 hp1.1 hp1.2, zero_mul]
      · refine Finset.sum_eq_zero fun p hp => ?_
        simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        by_cases hp1 : p.1 = 0
        · rw [coeff_oneSubXPow_zpow_lt (Nat.succ_pos n) c (by omega) (by omega), mul_zero]
        · rw [hzero p.1 (by omega) (by omega), zero_mul]
    · intro d hd1 hd2
      by_cases hdeq : d = n + 1
      · subst hdeq; rfl
      · change (if d = n + 1 then c else prev.2 d) = (eulerFactorStep F d).2 d
        rw [if_neg hdeq]
        exact hstab d hd1 (by omega)
    · change prev.1 * ((u ^ c : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = _
      rw [hprod, mul_assoc]
      congr 1
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), mul_comm]
      congr 1
      · change (((u ^ c : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) =
          (((oneSubXPowUnit (n + 1)) ^ (if n + 1 = n + 1 then c else prev.2 (n + 1)) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
        simp [u]
      · refine Finset.prod_congr rfl fun d hd => ?_
        have hd' := Finset.mem_Icc.mp hd
        have hne : d ≠ n + 1 := by omega
        change (((oneSubXPowUnit d) ^ prev.2 d : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
          (((oneSubXPowUnit d) ^ (if d = n + 1 then c else prev.2 d) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
        rw [if_neg hne]

/-- The canonical integer Euler exponent sequence `B̃_d(F) ∈ ℤ` for any `F ∈ 1 + X ℤ[[X]]`. -/
def eulerExpInt (F : PowerSeries ℤ) (d : ℕ) : ℤ :=
  (eulerFactorStep F d).2 d

/-! ### Logarithmic Derivative on `PowerSeries ℂ` -/

/-- Logarithmic derivative `X * F' * F⁻¹` on units of `ℂ[[X]]`. -/
def logDerivPS (u : (PowerSeries ℂ)ˣ) : PowerSeries ℂ :=
  PowerSeries.X * PowerSeries.derivative (u : PowerSeries ℂ) * ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)

lemma logDerivPS_mul (u v : (PowerSeries ℂ)ˣ) :
    logDerivPS (u * v) = logDerivPS u + logDerivPS v := by
  unfold logDerivPS
  simp only [Units.val_mul, mul_inv_rev, PowerSeries.derivative.leibniz, smul_eq_mul]
  have huv : (u : PowerSeries ℂ) * ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 := Units.mul_inv u
  have hvv : (v : PowerSeries ℂ) * ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 := Units.mul_inv v
  calc PowerSeries.X * ((u : PowerSeries ℂ) * PowerSeries.derivative (v : PowerSeries ℂ) +
        (v : PowerSeries ℂ) * PowerSeries.derivative (u : PowerSeries ℂ)) *
        (((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))
      = PowerSeries.X * PowerSeries.derivative (v : PowerSeries ℂ) *
          ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
          ((u : PowerSeries ℂ) * ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) +
        PowerSeries.X * PowerSeries.derivative (u : PowerSeries ℂ) *
          ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
          ((v : PowerSeries ℂ) * ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) := by ring
    _ = PowerSeries.X * PowerSeries.derivative (v : PowerSeries ℂ) *
          ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) +
        PowerSeries.X * PowerSeries.derivative (u : PowerSeries ℂ) *
          ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by rw [huv, hvv, mul_one, mul_one]
    _ = _ := add_comm _ _

lemma logDerivPS_one : logDerivPS 1 = 0 := by
  unfold logDerivPS
  simp

lemma logDerivPS_inv (u : (PowerSeries ℂ)ˣ) : logDerivPS u⁻¹ = -logDerivPS u := by
  have h := logDerivPS_mul u u⁻¹
  rw [mul_inv_cancel, logDerivPS_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma logDerivPS_pow_nat (u : (PowerSeries ℂ)ˣ) (n : ℕ) :
    logDerivPS (u ^ n) = (n : ℂ) • logDerivPS u := by
  induction n with
  | zero => simp [logDerivPS_one]
  | succ m ih =>
    rw [pow_succ, logDerivPS_mul, ih]
    push_cast; rw [add_smul, one_smul]

lemma logDerivPS_zpow (u : (PowerSeries ℂ)ˣ) (n : ℤ) :
    logDerivPS (u ^ n) = (n : ℂ) • logDerivPS u := by
  cases n with
  | ofNat m => simpa using logDerivPS_pow_nat u m
  | negSucc m =>
    rw [zpow_negSucc, logDerivPS_inv, logDerivPS_pow_nat]
    push_cast; rw [neg_smul]

lemma logDerivPS_prod {ι : Type*} (s : Finset ι) (f : ι → (PowerSeries ℂ)ˣ) :
    logDerivPS (∏ i ∈ s, f i) = ∑ i ∈ s, logDerivPS (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logDerivPS_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, logDerivPS_mul, ih, Finset.sum_insert ha]

lemma coeff_logDerivPS_eq_zero_of_equiv_one {u : (PowerSeries ℂ)ˣ} {N : ℕ}
    (hz : ∀ k, 1 ≤ k → k ≤ N → PowerSeries.coeff k (u : PowerSeries ℂ) = 0)
    {m : ℕ} (hmN : m ≤ N) :
    PowerSeries.coeff m (logDerivPS u) = 0 := by
  unfold logDerivPS
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_cases hp1 : p.1 = 0
  · rw [hp1, PowerSeries.coeff_zero_X_mul, zero_mul]
  · rw [show p.1 = (p.1 - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative]
    have hcoeff : PowerSeries.coeff ((p.1 - 1) + 1) (u : PowerSeries ℂ) = 0 :=
      hz ((p.1 - 1) + 1) (by omega) (by omega)
    rw [hcoeff, zero_mul, zero_mul]

lemma coeff_logDerivPS_oneSubCMulX (α : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.coeff m (logDerivPS (oneSubCMulXUnit α)) = -(α ^ m) := by
  have hderiv : PowerSeries.derivative (1 - PowerSeries.C α * PowerSeries.X : PowerSeries ℂ) =
      -PowerSeries.C α := by
    ext k
    rw [PowerSeries.coeff_derivative, map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k),
      zero_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, map_neg, PowerSeries.coeff_C]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  have h1 : (1 - PowerSeries.C α * PowerSeries.X) * logDerivPS (oneSubCMulXUnit α) =
      -(PowerSeries.C α * PowerSeries.X) := by
    unfold logDerivPS
    have hu : (oneSubCMulXUnit α : PowerSeries ℂ) = 1 - PowerSeries.C α * PowerSeries.X := rfl
    have hmul : (oneSubCMulXUnit α : PowerSeries ℂ) *
        (((oneSubCMulXUnit α)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 := Units.mul_inv _
    calc (1 - PowerSeries.C α * PowerSeries.X) *
          (PowerSeries.X * PowerSeries.derivative (oneSubCMulXUnit α : PowerSeries ℂ) *
            (((oneSubCMulXUnit α)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))
        = PowerSeries.X * PowerSeries.derivative (oneSubCMulXUnit α : PowerSeries ℂ) *
            ((1 - PowerSeries.C α * PowerSeries.X) *
              (((oneSubCMulXUnit α)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) := by ring
      _ = PowerSeries.X * (-PowerSeries.C α) * 1 := by rw [← hu, hmul, hu, hderiv]
      _ = -(PowerSeries.C α * PowerSeries.X) := by ring
  set G := logDerivPS (oneSubCMulXUnit α)
  have hG0 : PowerSeries.coeff 0 G = 0 := by
    unfold G logDerivPS
    rw [PowerSeries.coeff_mul]
    simp [PowerSeries.coeff_zero_X_mul]
  have hstep : ∀ k, PowerSeries.coeff (k + 1) G - α * PowerSeries.coeff k G =
      if k = 0 then -α else 0 := by
    intro k
    have hc := congrArg (PowerSeries.coeff (k + 1)) h1
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_X] at hc
    by_cases hk : k = 0
    · subst hk; simpa using hc
    · have hk1 : k + 1 ≠ 1 := by omega
      simpa [hk, hk1] using hc
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      have := hstep 0
      simp [hG0] at this
      simpa using this
    · have := hstep k
      rw [if_neg hk] at this
      have ih' := ih (by omega)
      rw [ih'] at this
      rw [pow_succ']
      linear_combination this

lemma coeff_logDerivPS_oneSubXPow {d : ℕ} (hd : 1 ≤ d) {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.coeff m (logDerivPS (oneSubXPowUnit (R := ℂ) d)) =
      if d ∣ m then -(d : ℂ) else 0 := by
  have hderiv : PowerSeries.derivative (1 - PowerSeries.X ^ d : PowerSeries ℂ) =
      -(PowerSeries.C (d : ℂ) * PowerSeries.X ^ (d - 1)) := by
    ext k
    rw [PowerSeries.coeff_derivative, map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k),
      zero_sub, PowerSeries.coeff_X_pow, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hk : k + 1 = d
    · have hk' : k = d - 1 := by omega
      rw [if_pos hk, if_pos hk', ← hk]; push_cast; ring
    · have hk' : k ≠ d - 1 := by omega
      rw [if_neg hk, if_neg hk']; ring
  have h1 : (1 - PowerSeries.X ^ d) * logDerivPS (oneSubXPowUnit (R := ℂ) d) =
      -(PowerSeries.C (d : ℂ) * PowerSeries.X ^ d) := by
    unfold logDerivPS
    have hu : (oneSubXPowUnit (R := ℂ) d : PowerSeries ℂ) = 1 - PowerSeries.X ^ d :=
      val_oneSubXPowUnit hd
    have hmul : (oneSubXPowUnit (R := ℂ) d : PowerSeries ℂ) *
        (((oneSubXPowUnit (R := ℂ) d)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 := Units.mul_inv _
    calc (1 - PowerSeries.X ^ d) *
          (PowerSeries.X * PowerSeries.derivative (oneSubXPowUnit (R := ℂ) d : PowerSeries ℂ) *
            (((oneSubXPowUnit (R := ℂ) d)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))
        = PowerSeries.X * PowerSeries.derivative (oneSubXPowUnit (R := ℂ) d : PowerSeries ℂ) *
            ((1 - PowerSeries.X ^ d) *
              (((oneSubXPowUnit (R := ℂ) d)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) := by ring
      _ = PowerSeries.X * (-(PowerSeries.C (d : ℂ) * PowerSeries.X ^ (d - 1))) * 1 := by
          rw [← hu, hmul, hu, hderiv]
      _ = -(PowerSeries.C (d : ℂ) * (PowerSeries.X * PowerSeries.X ^ (d - 1))) := by ring
      _ = -(PowerSeries.C (d : ℂ) * PowerSeries.X ^ d) := by
          rw [← pow_succ', Nat.sub_add_cancel hd]
  set G := logDerivPS (oneSubXPowUnit (R := ℂ) d)
  have hG0 : PowerSeries.coeff 0 G = 0 := by
    unfold G logDerivPS
    rw [PowerSeries.coeff_mul]
    simp [PowerSeries.coeff_zero_X_mul]
  have hstep : ∀ k, PowerSeries.coeff k G -
      (if d ≤ k then PowerSeries.coeff (k - d) G else 0) =
      if k = d then -(d : ℂ) else 0 := by
    intro k
    have hc := congrArg (PowerSeries.coeff k) h1
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', map_neg,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at hc
    by_cases hkd : k = d
    · subst hkd; simpa using hc
    · simpa [hkd] using hc
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hs := hstep m
    by_cases hmd : m < d
    · have hndvd : ¬ (d ∣ m) := Nat.not_dvd_of_pos_of_lt hm hmd
      rw [if_neg (by omega), if_neg (by omega)] at hs
      simpa [hndvd] using hs
    · by_cases hmeq : m = d
      · subst hmeq
        rw [if_pos le_rfl, Nat.sub_self, hG0, if_pos rfl] at hs
        simpa using hs
      · rw [if_pos (by omega), if_neg hmeq] at hs
        have ih' := ih (m - d) (by omega) (by omega)
        rw [ih'] at hs
        have hdvd_iff : d ∣ m ↔ d ∣ (m - d) := by
          have := Nat.dvd_sub_self_right (m := m) (n := d)
          have hnot : ¬ (m ≤ d) := by omega
          tauto
        by_cases hdm : d ∣ m
        · rw [if_pos (hdvd_iff.mp hdm)] at hs
          rw [if_pos hdm]
          linear_combination hs
        · rw [if_neg (fun h => hdm (hdvd_iff.mpr h))] at hs
          rw [if_neg hdm]
          linear_combination hs

/-! ### Helper: Mapping Units from `ℤ[[X]]` to `ℂ[[X]]` -/

private lemma map_unit_inv_eq (u : (PowerSeries ℤ)ˣ) (v : (PowerSeries ℂ)ˣ)
    (h : PowerSeries.map (Int.castRingHom ℂ) (u : PowerSeries ℤ) = (v : PowerSeries ℂ)) :
    PowerSeries.map (Int.castRingHom ℂ) ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
  have hm : (v : PowerSeries ℂ) *
      PowerSeries.map (Int.castRingHom ℂ) ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := by
    rw [← h, ← map_mul, Units.mul_inv, map_one]
  calc PowerSeries.map (Int.castRingHom ℂ) ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
      = ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
          ((v : PowerSeries ℂ) *
            PowerSeries.map (Int.castRingHom ℂ) ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by rw [hm, mul_one]

private lemma map_oneSubXPowUnit_zpow (d : ℕ) (c : ℤ) :
    PowerSeries.map (Int.castRingHom ℂ)
      (((oneSubXPowUnit (R := ℤ) d) ^ c : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      (((oneSubXPowUnit (R := ℂ) d) ^ c : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
  have hbase : PowerSeries.map (Int.castRingHom ℂ)
      ((oneSubXPowUnit (R := ℤ) d : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      ((oneSubXPowUnit (R := ℂ) d : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
    unfold oneSubXPowUnit; simp only [val_unitOfCoeffZeroOne]
    split_ifs <;> simp
  have hinv := map_unit_inv_eq (oneSubXPowUnit (R := ℤ) d) (oneSubXPowUnit (R := ℂ) d) hbase
  cases c with
  | ofNat n =>
    change PowerSeries.map (Int.castRingHom ℂ)
      (((oneSubXPowUnit (R := ℤ) d : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ n) =
      ((oneSubXPowUnit (R := ℂ) d : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) ^ n
    rw [map_pow, hbase]
  | negSucc n =>
    change PowerSeries.map (Int.castRingHom ℂ)
      ((((oneSubXPowUnit (R := ℤ) d)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ (n + 1)) =
      (((oneSubXPowUnit (R := ℂ) d)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) ^ (n + 1)
    rw [map_pow, hinv]

/-! ### Helper: Möbius Inversion on Complex Sequences -/

private lemma moebius_inversion_complex (f g : ℕ → ℂ) {K : ℕ}
    (hfg : ∀ m, 1 ≤ m → m ≤ K → g m = ∑ k ∈ Nat.divisors m, f k)
    {d : ℕ} (hd1 : 1 ≤ d) (hdK : d ≤ K) :
    ∑ m ∈ Nat.divisors d, ((ArithmeticFunction.moebius (d / m) : ℤ) : ℂ) * g m = f d := by
  calc ∑ m ∈ Nat.divisors d, ((ArithmeticFunction.moebius (d / m) : ℤ) : ℂ) * g m
      = ∑ m ∈ Nat.divisors d, ((ArithmeticFunction.moebius (d / m) : ℤ) : ℂ) *
          ∑ k ∈ Nat.divisors m, f k :=
        Finset.sum_congr rfl fun m hm => by
          have hm1 : 1 ≤ m := Nat.pos_of_mem_divisors hm
          have hmd : m ≤ d := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hm).1
          rw [hfg m hm1 (by omega)]
    _ = ∑ m ∈ Nat.divisors d, ∑ k ∈ Nat.divisors m,
          ((ArithmeticFunction.moebius (d / m) : ℤ) : ℂ) * f k :=
        Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
    _ = ∑ k ∈ Nat.divisors d, f k *
          ∑ r ∈ Nat.divisors (d / k), ((ArithmeticFunction.moebius r : ℤ) : ℂ) := by
        rw [Finset.sum_sigma']
        symm
        have hmul_in : ∑ k ∈ Nat.divisors d, f k *
            ∑ r ∈ Nat.divisors (d / k), ((ArithmeticFunction.moebius r : ℤ) : ℂ) =
            ∑ k ∈ Nat.divisors d, ∑ r ∈ Nat.divisors (d / k),
              f k * ((ArithmeticFunction.moebius r : ℤ) : ℂ) :=
          Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
        rw [hmul_in, Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨d / p.2, p.1⟩) ?_ ?_ ?_ ?_
        · rintro ⟨k, r⟩ hp
          simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
          rcases hp with ⟨⟨hkd, hd0⟩, ⟨hrdk, _⟩⟩
          have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hrdk
            (Nat.div_pos (Nat.le_of_dvd (by omega) hkd) (Nat.pos_of_dvd_of_pos hkd (by omega)))
          have hrd : r ∣ d := dvd_trans hrdk (Nat.div_dvd_of_dvd hkd)
          refine ⟨⟨Nat.div_dvd_of_dvd hrd, hd0⟩, ?_,
            Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hrd) hr_pos)⟩
          obtain ⟨t, ht⟩ := hrdk
          have hdm : d / r = k * t := by
            apply Nat.eq_of_mul_eq_mul_left hr_pos
            rw [Nat.mul_div_cancel' hrd]
            calc d = k * (d / k) := (Nat.mul_div_cancel' hkd).symm
              _ = k * (r * t) := by rw [ht]
              _ = r * (k * t) := by ring
          exact ⟨t, hdm⟩
        · rintro ⟨k1, r1⟩ h1 ⟨k2, r2⟩ h2 heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨hdiv, rfl⟩
          simp only [Finset.mem_sigma, Nat.mem_divisors] at h1 h2
          have hr1d : r1 ∣ d := dvd_trans h1.2.1 (Nat.div_dvd_of_dvd h1.1.1)
          have hr2d : r2 ∣ d := dvd_trans h2.2.1 (Nat.div_dvd_of_dvd h2.1.1)
          have hr12 : r1 = r2 := by
            have h1' : r1 * (d / r1) = d := Nat.mul_div_cancel' hr1d
            have h2' : r2 * (d / r2) = d := Nat.mul_div_cancel' hr2d
            rw [hdiv] at h1'
            have hpos : 0 < d / r2 := Nat.div_pos (Nat.le_of_dvd (by omega) hr2d)
              (Nat.pos_of_dvd_of_pos hr2d (by omega))
            exact Nat.eq_of_mul_eq_mul_right hpos (h1'.trans h2'.symm)
          subst hr12; rfl
        · rintro ⟨m, k⟩ hp
          simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
          rcases hp with ⟨⟨hmd, hd0⟩, ⟨hkm, hm0⟩⟩
          have hkd : k ∣ d := dvd_trans hkm hmd
          refine ⟨⟨k, d / m⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Nat.mem_divisors]
            refine ⟨⟨hkd, hd0⟩, ?_,
              Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hkd) (Nat.pos_of_dvd_of_pos hkd (by omega)))⟩
            obtain ⟨t, ht⟩ := hkm
            refine ⟨t, ?_⟩
            have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
            have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos ⟨t, ht⟩ hm_pos
            apply Nat.eq_of_mul_eq_mul_left hk_pos
            rw [Nat.mul_div_cancel' hkd]
            calc d = m * (d / m) := (Nat.mul_div_cancel' hmd).symm
              _ = (k * t) * (d / m) := by rw [ht]
              _ = k * ((d / m) * t) := by ring
          · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
            exact Nat.div_div_self hmd hd0
        · rintro ⟨k, r⟩ hp
          simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
          have hrd : r ∣ d := dvd_trans hp.2.1 (Nat.div_dvd_of_dvd hp.1.1)
          rw [Nat.div_div_self hrd hp.1.2, mul_comm]
    _ = f d := by
        rw [Finset.sum_eq_single d]
        · rw [Nat.div_self (by omega)]; simp
        · intro k hk hne
          have hkd : k ∣ d := (Nat.mem_divisors.mp hk).1
          have hgt1 : 1 < d / k := by
            have hle := Nat.le_of_dvd (by omega) hkd
            have hlt : k < d := lt_of_le_of_ne hle hne
            have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkd (by omega)
            have hmul : k * (d / k) = d := Nat.mul_div_cancel' hkd
            by_contra h
            have hle1 : d / k ≤ 1 := by omega
            have hdk : d ≤ k := by nlinarith
            omega
          have hmoeb : ∑ r ∈ Nat.divisors (d / k), ((ArithmeticFunction.moebius r : ℤ) : ℂ) = 0 := by
            exact_mod_cast (sum_moebius_divisors_eq_zero hgt1)
          rw [hmoeb, mul_zero]
        · intro hnot; exact absurd (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩) hnot

/-! ### Lemma 1: Euler-Product Integrality and Prefix Matching -/

lemma logDerivPS_multiset_prod (S : Multiset ℂ) :
    logDerivPS (S.map oneSubCMulXUnit).prod = (S.map (fun α => logDerivPS (oneSubCMulXUnit α))).sum := by
  induction S using Multiset.induction_on with
  | empty => simp [logDerivPS_one]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, logDerivPS_mul, ih, Multiset.map_cons,
      Multiset.sum_cons]

lemma coeff_multiset_sum (m : ℕ) (S : Multiset (PowerSeries ℂ)) :
    PowerSeries.coeff m S.sum = (S.map (PowerSeries.coeff m)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, map_add, ih, Multiset.map_cons, Multiset.sum_cons]

lemma multiset_sum_neg_map (m : ℕ) (S : Multiset ℂ) :
    (S.map (fun α => -(α ^ m))).sum = -(S.map (· ^ m)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]; ring

/-- The virtual zeta power series `Z^{virt}(z) = L(z) * (1 - z)⁻¹ * (1 - qz)⁻¹` in `ℤ[[z]]`. -/
def virtualZetaPS (q : ℕ) (L : Polynomial ℤ) : PowerSeries ℤ :=
  (L : PowerSeries ℤ) *
    (((oneSubCMulXUnit (R := ℤ) 1)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
    (((oneSubCMulXUnit (R := ℤ) (q : ℤ))⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)

lemma constantCoeff_virtualZetaPS (q : ℕ) (L : Polynomial ℤ) (hL0 : L.coeff 0 = 1) :
    PowerSeries.constantCoeff (virtualZetaPS q L) = 1 := by
  unfold virtualZetaPS
  have h1 := constantCoeff_unit_inv (oneSubCMulXUnit (R := ℤ) 1) (by simp [oneSubCMulXUnit])
  have hq := constantCoeff_unit_inv (oneSubCMulXUnit (R := ℤ) (q : ℤ)) (by simp [oneSubCMulXUnit])
  rw [map_mul, map_mul, h1, hq, mul_one, mul_one]
  simpa using hL0

/-- **Lemma 1(1) (`lem:euler-int`, Integrality & Euler Product):**
For any `L ∈ ℤ[z]` with `L(0) = 1` and multiset `S` of complex numbers such that
`L(z) = ∏_{α ∈ S} (1 - α z)` in `ℂ[z]`:
1. `B_d = (1/d) ∑_{m | d} μ(d/m) (q^m + 1 - ∑_{α ∈ S} α^m)` is an integer `B̃_d ∈ ℤ` for all `d ≥ 1`.
2. For every `N ≥ 1` and `0 ≤ k ≤ N`, `Z^{virt}(z) ≡ ∏_{d=1}^N (1 - z^d)^{-B̃_d} (mod z^{N+1})`
   in `ℤ[[z]]`. -/
theorem lemma_euler_integrality (q : ℕ) (L : Polynomial ℤ) (hL0 : L.coeff 0 = 1)
    (S : Multiset ℂ)
    (hLprod : L.map (Int.castRingHom ℂ) = (S.map (fun α => 1 - Polynomial.C α * Polynomial.X)).prod) :
    let Btilde := eulerExpInt (virtualZetaPS q L)
    (∀ d : ℕ, 1 ≤ d →
      (1 / (d : ℂ)) * ∑ m ∈ Nat.divisors d,
        ((ArithmeticFunction.moebius (d / m) : ℤ) : ℂ) *
          ((q : ℂ) ^ m + 1 - (S.map (· ^ m)).sum) = (Btilde d : ℂ)) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ k ≤ N,
      PowerSeries.coeff k (virtualZetaPS q L) =
        PowerSeries.coeff k (finiteEulerProd (R := ℤ) N Btilde)) := by
  intro Btilde
  have hZ0 : PowerSeries.constantCoeff (virtualZetaPS q L) = 1 := constantCoeff_virtualZetaPS q L hL0
  have hseries : ∀ N ≥ 1, ∀ k ≤ N,
      PowerSeries.coeff k (virtualZetaPS q L) =
        PowerSeries.coeff k (finiteEulerProd (R := ℤ) N Btilde) := by
    intro N hN k hk
    obtain ⟨h0, hzero, hstab, hprod⟩ := eulerFactorStep_spec (virtualZetaPS q L) hZ0 N
    have hprod' : (eulerFactorStep (virtualZetaPS q L) N).1 *
        finiteEulerProd (R := ℤ) N Btilde = virtualZetaPS q L := by
      rw [hprod, mul_assoc]
      have hcancel : (∏ d ∈ Finset.Icc 1 N,
          (((oneSubXPowUnit (R := ℤ) d) ^ ((eulerFactorStep (virtualZetaPS q L) N).2 d) :
            (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) * finiteEulerProd (R := ℤ) N Btilde = 1 := by
        unfold finiteEulerProd
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun d hd => ?_
        have hd' := Finset.mem_Icc.mp hd
        rw [hstab d hd'.1 hd'.2]
        change (((oneSubXPowUnit (R := ℤ) d) ^ (Btilde d) *
          (oneSubXPowUnit (R := ℤ) d) ^ (-(Btilde d)) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1
        rw [← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
      rw [hcancel, mul_one]
    rw [← hprod', PowerSeries.coeff_mul, Finset.sum_eq_single (0, k)]
    · have h0' : PowerSeries.coeff 0 (eulerFactorStep (virtualZetaPS q L) N).1 = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact h0
      rw [h0', one_mul]
    · intro p hp hne
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hp1 : 1 ≤ p.1 ∧ p.1 ≤ N := by
        constructor
        · by_contra h; apply hne; ext <;> omega
        · omega
      rw [hzero p.1 hp1.1 hp1.2, zero_mul]
    · intro hnot
      exact absurd (by simp : (0, k) ∈ Finset.HasAntidiagonal.antidiagonal k) hnot
  refine ⟨?_, hseries⟩
  have hNm_eq : ∀ m ≥ 1,
      (q : ℂ) ^ m + 1 - (S.map (· ^ m)).sum =
        ∑ d ∈ Nat.divisors m, (d : ℂ) * (Btilde d : ℂ) := by
    intro m hm
    obtain ⟨h0, hzero, hstab, hprod⟩ := eulerFactorStep_spec (virtualZetaPS q L) hZ0 m
    let φ := PowerSeries.map (Int.castRingHom ℂ)
    let uF : (PowerSeries ℂ)ˣ := unitOfCoeffZeroOne (φ (eulerFactorStep (virtualZetaPS q L) m).1) (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, h0, _root_.map_one])
    have huF_zero : PowerSeries.coeff m (logDerivPS uF) = 0 := by
      refine coeff_logDerivPS_eq_zero_of_equiv_one (N := m) ?_ le_rfl
      intro k hk1 hkm
      simp only [uF, val_unitOfCoeffZeroOne, φ, PowerSeries.coeff_map]
      rw [hzero k hk1 hkm, _root_.map_zero]
    have hL_ps : φ (L : PowerSeries ℤ) =
        (S.map (fun α => ((oneSubCMulXUnit α : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))).prod := by
      have h1 : φ (L : PowerSeries ℤ) = ((L.map (Int.castRingHom ℂ) : Polynomial ℂ) : PowerSeries ℂ) := by
        ext k; simp [φ, Polynomial.coeff_coe]
      rw [h1, hLprod]
      have hcoe : (((S.map (fun α => (1 : Polynomial ℂ) - Polynomial.C α * Polynomial.X)).prod :
            Polynomial ℂ) : PowerSeries ℂ) =
          ((S.map (fun α => (1 : Polynomial ℂ) - Polynomial.C α * Polynomial.X)).map
            (Polynomial.coeToPowerSeries.ringHom (R := ℂ))).prod :=
        map_multiset_prod (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) _
      rw [hcoe, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun α _ => ?_
      simp [oneSubCMulXUnit, Polynomial.coeToPowerSeries.ringHom]
    let uL : (PowerSeries ℂ)ˣ := (S.map oneSubCMulXUnit).prod
    have huL_val : (uL : PowerSeries ℂ) = φ (L : PowerSeries ℤ) := by
      rw [hL_ps]
      have hval : (((S.map oneSubCMulXUnit).prod : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
          ((S.map oneSubCMulXUnit).map (Units.coeHom (PowerSeries ℂ))).prod :=
        map_multiset_prod (Units.coeHom (PowerSeries ℂ)) _
      rw [show (uL : PowerSeries ℂ) = _ from hval, Multiset.map_map]
      rfl
    let uProd : (PowerSeries ℂ)ˣ :=
      uL * (oneSubCMulXUnit (1 : ℂ))⁻¹ * (oneSubCMulXUnit (q : ℂ))⁻¹ *
        ∏ d ∈ Finset.Icc 1 m, (oneSubXPowUnit (R := ℂ) d) ^ (Btilde d)
    have huF_eq : uF = uProd := by
      apply Units.ext
      change φ (eulerFactorStep (virtualZetaPS q L) m).1 = (uProd : PowerSeries ℂ)
      rw [hprod, map_mul]
      simp only [uProd, Units.val_mul, huL_val]
      rw [show (((∏ d ∈ Finset.Icc 1 m, (oneSubXPowUnit (R := ℂ) d) ^ (Btilde d)) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
          ∏ d ∈ Finset.Icc 1 m, (((oneSubXPowUnit (R := ℂ) d) ^ (Btilde d) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) from
        map_prod (Units.coeHom (PowerSeries ℂ)) _ _]
      have hZ_map : φ (virtualZetaPS q L) =
          φ (L : PowerSeries ℤ) *
            (((oneSubCMulXUnit (1 : ℂ))⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
            (((oneSubCMulXUnit (q : ℂ))⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
        unfold virtualZetaPS
        rw [map_mul, map_mul]
        have hinv1 := map_unit_inv_eq (oneSubCMulXUnit (R := ℤ) 1) (oneSubCMulXUnit (1 : ℂ))
          (by simp [oneSubCMulXUnit])
        have hinvq := map_unit_inv_eq (oneSubCMulXUnit (R := ℤ) (q : ℤ)) (oneSubCMulXUnit (q : ℂ))
          (by simp [oneSubCMulXUnit])
        rw [show φ (((oneSubCMulXUnit (R := ℤ) 1)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = _ from hinv1,
            show φ (((oneSubCMulXUnit (R := ℤ) (q : ℤ))⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = _ from hinvq]
      rw [hZ_map, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun d hd => ?_
      have hd' := Finset.mem_Icc.mp hd
      rw [hstab d hd'.1 hd'.2]
      exact map_oneSubXPowUnit_zpow d (Btilde d)
    rw [huF_eq] at huF_zero
    simp only [uProd, logDerivPS_mul, logDerivPS_inv, logDerivPS_prod, logDerivPS_zpow] at huF_zero
    rw [show logDerivPS uL = (S.map (fun α => logDerivPS (oneSubCMulXUnit α))).sum from
      logDerivPS_multiset_prod S] at huF_zero
    simp only [map_add, map_neg, map_sum, map_smul, smul_eq_mul] at huF_zero
    have hS_coeff : PowerSeries.coeff m (S.map (fun α => logDerivPS (oneSubCMulXUnit α))).sum =
        -(S.map (· ^ m)).sum := by
      rw [coeff_multiset_sum, Multiset.map_map]
      have hneg : (S.map (PowerSeries.coeff m ∘ fun α => logDerivPS (oneSubCMulXUnit α))).sum =
          (S.map (fun α => -(α ^ m))).sum := by
        congr 1; refine Multiset.map_congr rfl fun α _ => coeff_logDerivPS_oneSubCMulX α hm
      rw [hneg, multiset_sum_neg_map]
    rw [hS_coeff, coeff_logDerivPS_oneSubCMulX 1 hm, one_pow,
      coeff_logDerivPS_oneSubCMulX (q : ℂ) hm] at huF_zero
    have hsum_d : ∑ d ∈ Finset.Icc 1 m, (Btilde d : ℂ) *
        PowerSeries.coeff m (logDerivPS (oneSubXPowUnit (R := ℂ) d)) =
        -(∑ d ∈ Nat.divisors m, (d : ℂ) * (Btilde d : ℂ)) := by
      have h1 : ∑ d ∈ Finset.Icc 1 m, (Btilde d : ℂ) *
          PowerSeries.coeff m (logDerivPS (oneSubXPowUnit (R := ℂ) d)) =
          ∑ d ∈ Finset.Icc 1 m, if d ∣ m then -((d : ℂ) * (Btilde d : ℂ)) else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd' := Finset.mem_Icc.mp hd
        rw [coeff_logDerivPS_oneSubXPow hd'.1 hm]
        split_ifs <;> ring
      rw [h1, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, _⟩, hdvd⟩; exact ⟨hdvd, by omega⟩
      · rintro ⟨hdvd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hm, Nat.le_of_dvd hm hdvd⟩, hdvd⟩
    rw [hsum_d] at huF_zero
    linear_combination huF_zero
  intro d hd
  have hinv := moebius_inversion_complex
    (fun k => (k : ℂ) * (Btilde k : ℂ))
    (fun m => (q : ℂ) ^ m + 1 - (S.map (· ^ m)).sum)
    (K := d) (fun m hm _ => hNm_eq m hm) hd le_rfl
  rw [hinv]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [one_div, inv_mul_cancel_left₀ hd0]

private lemma coeff_mul_congr_upto {F G U V : PowerSeries ℤ} {N : ℕ}
    (hFG : ∀ k ≤ N, PowerSeries.coeff k F = PowerSeries.coeff k G)
    (hUV : ∀ k ≤ N, PowerSeries.coeff k U = PowerSeries.coeff k V)
    (k : ℕ) (hk : k ≤ N) :
    PowerSeries.coeff k (F * U) = PowerSeries.coeff k (G * V) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [hFG p.1 (by omega), hUV p.2 (by omega)]

/-- **Lemma 1(1), quotient identity.** For each cutoff, the Euler product with exponents
`B_d - B_d(ℙ¹)` agrees with `L` through that cutoff. The integer Euler exponents of
`virtualZetaPS q 1` are exactly the projective-line place counts. -/
theorem lemma_euler_quotient (q : ℕ) (L : Polynomial ℤ) (hL0 : L.coeff 0 = 1)
    (S : Multiset ℂ)
    (hLprod : L.map (Int.castRingHom ℂ) = (S.map (fun α => 1 - Polynomial.C α * Polynomial.X)).prod) :
    let B := eulerExpInt (virtualZetaPS q L)
    let Bline := eulerExpInt (virtualZetaPS q 1)
    (∀ d ≥ 1, (Bline d : ℂ) = p1PlaceCountC q d) ∧
    (∀ N ≥ 1, ∀ k ≤ N, PowerSeries.coeff k (L : PowerSeries ℤ) =
      PowerSeries.coeff k (finiteEulerProd N (fun d => B d - Bline d))) := by
  intro B Bline
  obtain ⟨hBline, hline⟩ := lemma_euler_integrality q 1 (by simp) (0 : Multiset ℂ) (by simp)
  refine ⟨fun d hd => ?_, ?_⟩
  · simpa [p1PlaceCountC] using (hBline d hd).symm
  · intro N hN k hk
    let E := finiteEulerProd (R := ℤ) N (fun d => B d - Bline d)
    let Eline := finiteEulerProd (R := ℤ) N Bline
    have hE : E * Eline = finiteEulerProd N B := by
      dsimp only [E, Eline, finiteEulerProd]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun d _ => ?_
      rw [← Units.val_mul, ← zpow_add]
      congr 3
      ring
    let u : (PowerSeries ℤ)ˣ :=
      (oneSubCMulXUnit 1)⁻¹ * (oneSubCMulXUnit (q : ℤ))⁻¹
    have hu : virtualZetaPS q 1 = (u : PowerSeries ℤ) := by
      simp [virtualZetaPS, u]
    have hLu : virtualZetaPS q L = (L : PowerSeries ℤ) * (u : PowerSeries ℤ) := by
      simp [virtualZetaPS, u, mul_assoc]
    have hprod : ∀ j ≤ N, PowerSeries.coeff j ((L : PowerSeries ℤ) * (u : PowerSeries ℤ)) =
        PowerSeries.coeff j (E * (u : PowerSeries ℤ)) := by
      intro j hj
      calc
        _ = PowerSeries.coeff j (virtualZetaPS q L) := by rw [hLu]
        _ = PowerSeries.coeff j (finiteEulerProd N B) :=
          (lemma_euler_integrality q L hL0 S hLprod).2 N hN j hj
        _ = PowerSeries.coeff j (E * Eline) := by rw [hE]
        _ = PowerSeries.coeff j (E * (u : PowerSeries ℤ)) :=
          coeff_mul_congr_upto (fun _ _ => rfl) (fun i hi => by
            rw [← hu]
            exact (hline N hN i hi).symm) j hj
    have hcancel := coeff_mul_congr_upto hprod
      (U := (u⁻¹ : (PowerSeries ℤ)ˣ)) (V := (u⁻¹ : (PowerSeries ℤ)ˣ)) (fun _ _ => rfl) k hk
    simpa only [mul_assoc, Units.mul_inv, mul_one] using hcancel

/-- **Lemma 1(2) (`lem:euler-int`, Prefix Matching):**
If `L(z) ≡ ∏_{d=1}^{D₀} (1 - z^d)^{-m_d} (mod z^{K+1})` for nonnegative integers `m_d` and
`K ≥ 1`, then `B_d = B_d(ℙ¹) + m_d` for every `1 ≤ d ≤ K` (taking `m_d = 0` for `d > D₀`). -/
theorem lemma_euler_prefix_matching (q : ℕ) (L : Polynomial ℤ)
    (S : Multiset ℂ)
    (hLprod : L.map (Int.castRingHom ℂ) = (S.map (fun α => 1 - Polynomial.C α * Polynomial.X)).prod)
    (D₀ K : ℕ) (m : ℕ → ℕ)
    (hm_zero : ∀ d, D₀ < d → m d = 0)
    (hcong : ∀ k ≤ K, PowerSeries.coeff k (L : PowerSeries ℤ) =
      PowerSeries.coeff k (finiteEulerProd (R := ℤ) D₀ (fun d => (m d : ℤ)))) :
    ∀ d ∈ Finset.Icc 1 K,
      (1 / (d : ℂ)) * ∑ j ∈ Nat.divisors d,
        ((ArithmeticFunction.moebius (d / j) : ℤ) : ℂ) *
          ((q : ℂ) ^ j + 1 - (S.map (· ^ j)).sum) =
      p1PlaceCountC q d + (m d : ℂ) := by
  have hS_pow : ∀ j, 1 ≤ j → j ≤ K →
      -(S.map (· ^ j)).sum = ∑ d ∈ Nat.divisors j, (d : ℂ) * (m d : ℂ) := by
    intro j hj1 hjK
    let φ := PowerSeries.map (Int.castRingHom ℂ)
    let uL : (PowerSeries ℂ)ˣ := (S.map oneSubCMulXUnit).prod
    let uE : (PowerSeries ℂ)ˣ :=
      ∏ d ∈ Finset.Icc 1 D₀, (oneSubXPowUnit (R := ℂ) d) ^ (-(m d : ℤ))
    have huL_val : (uL : PowerSeries ℂ) = φ (L : PowerSeries ℤ) := by
      have h1 : φ (L : PowerSeries ℤ) = ((L.map (Int.castRingHom ℂ) : Polynomial ℂ) : PowerSeries ℂ) := by
        ext k; simp [φ, Polynomial.coeff_coe]
      rw [h1, hLprod]
      have hcoe : (((S.map (fun α => (1 : Polynomial ℂ) - Polynomial.C α * Polynomial.X)).prod :
            Polynomial ℂ) : PowerSeries ℂ) =
          ((S.map (fun α => (1 : Polynomial ℂ) - Polynomial.C α * Polynomial.X)).map
            (Polynomial.coeToPowerSeries.ringHom (R := ℂ))).prod :=
        map_multiset_prod (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) _
      rw [hcoe]
      have hval : (((S.map oneSubCMulXUnit).prod : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
          ((S.map oneSubCMulXUnit).map (Units.coeHom (PowerSeries ℂ))).prod :=
        map_multiset_prod (Units.coeHom (PowerSeries ℂ)) _
      rw [show (uL : PowerSeries ℂ) = _ from hval, Multiset.map_map, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun α _ => ?_
      simp [oneSubCMulXUnit, Polynomial.coeToPowerSeries.ringHom]
    have huE_val : (uE : PowerSeries ℂ) = φ (finiteEulerProd (R := ℤ) D₀ (fun d => (m d : ℤ))) := by
      unfold finiteEulerProd
      rw [map_prod]
      rw [show (uE : PowerSeries ℂ) =
          ∏ d ∈ Finset.Icc 1 D₀, (((oneSubXPowUnit (R := ℂ) d) ^ (-(m d : ℤ)) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) from
        map_prod (Units.coeHom (PowerSeries ℂ)) _ _]
      refine Finset.prod_congr rfl fun d _ => (map_oneSubXPowUnit_zpow d (-(m d : ℤ))).symm
    have hratio_zero : PowerSeries.coeff j (logDerivPS (uL * uE⁻¹)) = 0 := by
      refine coeff_logDerivPS_eq_zero_of_equiv_one (N := K) ?_ hjK
      intro k hk1 hkK
      have hdiff : ∀ i ≤ K, PowerSeries.coeff i (uL : PowerSeries ℂ) = PowerSeries.coeff i (uE : PowerSeries ℂ) := by
        intro i hi
        rw [huL_val, huE_val]
        simp only [φ, PowerSeries.coeff_map]
        rw [hcong i hi]
      have h1 : PowerSeries.coeff k ((uL : PowerSeries ℂ) * ((uE⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) =
          PowerSeries.coeff k ((uE : PowerSeries ℂ) * ((uE⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [hdiff p.1 (by omega)]
      rw [Units.val_mul, h1, Units.mul_inv, PowerSeries.coeff_one, if_neg (by omega)]
    rw [logDerivPS_mul, logDerivPS_inv, map_add, map_neg] at hratio_zero
    have hlogL : PowerSeries.coeff j (logDerivPS uL) = -(S.map (· ^ j)).sum := by
      rw [show logDerivPS uL = (S.map (fun α => logDerivPS (oneSubCMulXUnit α))).sum from
        logDerivPS_multiset_prod S]
      rw [coeff_multiset_sum, Multiset.map_map]
      have hneg : (S.map (PowerSeries.coeff j ∘ fun α => logDerivPS (oneSubCMulXUnit α))).sum =
          (S.map (fun α => -(α ^ j))).sum := by
        congr 1; refine Multiset.map_congr rfl fun α _ => coeff_logDerivPS_oneSubCMulX α hj1
      rw [hneg, multiset_sum_neg_map]
    have hlogE : PowerSeries.coeff j (logDerivPS uE) = ∑ d ∈ Nat.divisors j, (d : ℂ) * (m d : ℂ) := by
      simp only [uE, logDerivPS_prod, logDerivPS_zpow, map_sum, map_smul, smul_eq_mul]
      have h1 : ∑ d ∈ Finset.Icc 1 D₀, ((-(m d : ℤ) : ℤ) : ℂ) *
          PowerSeries.coeff j (logDerivPS (oneSubXPowUnit (R := ℂ) d)) =
          ∑ d ∈ Finset.Icc 1 D₀, if d ∣ j then (d : ℂ) * (m d : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd' := Finset.mem_Icc.mp hd
        rw [coeff_logDerivPS_oneSubXPow hd'.1 hj1]
        split_ifs <;> push_cast <;> ring
      rw [h1, ← Finset.sum_filter]
      refine Finset.sum_subset ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_Icc] at hd
        exact Nat.mem_divisors.mpr ⟨hd.2, by omega⟩
      · intro d hd hnot
        have hd' := Nat.mem_divisors.mp hd
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd'.1 hj1
        have hgt : D₀ < d := by
          by_contra hle
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, by omega⟩, hd'.1⟩)
        rw [hm_zero d hgt, Nat.cast_zero, mul_zero]
    rw [hlogL, hlogE] at hratio_zero
    linear_combination hratio_zero
  intro d hd
  have hd' := Finset.mem_Icc.mp hd
  unfold p1PlaceCountC
  have hsplit : ∑ j ∈ Nat.divisors d,
      ((ArithmeticFunction.moebius (d / j) : ℤ) : ℂ) * ((q : ℂ) ^ j + 1 - (S.map (· ^ j)).sum) =
      (∑ j ∈ Nat.divisors d, ((ArithmeticFunction.moebius (d / j) : ℤ) : ℂ) * ((q : ℂ) ^ j + 1)) +
      (∑ j ∈ Nat.divisors d, ((ArithmeticFunction.moebius (d / j) : ℤ) : ℂ) * (-(S.map (· ^ j)).sum)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit, mul_add]
  congr 1
  have hsum2 := moebius_inversion_complex
    (fun k => (k : ℂ) * (m k : ℂ))
    (fun j => -(S.map (· ^ j)).sum)
    hS_pow hd'.1 hd'.2
  rw [hsum2]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  field_simp [hd0]

/-! ### Elementary Inequalities and Möbius Tail Positivity (Step 5 of Theorem 1) -/

lemma two_pow_ge_half_sq (m : ℕ) (hm : 1 ≤ m) : ((m : ℝ) ^ 2) / 2 ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    match k with
    | 0 => norm_num
    | 1 => norm_num
    | 2 => norm_num
    | n + 3 =>
      have ih' := ih (by omega)
      have hn : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
      have hcast : (((n + 3 + 1 : ℕ) : ℝ)) = ((n + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast, pow_succ (2 : ℝ)]
      have hsq : (((n + 3 : ℕ) : ℝ) + 1) ^ 2 ≤ 2 * ((n + 3 : ℕ) : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (((n + 3 : ℕ) : ℝ) - 3)]
      linarith

lemma p1PlaceCount_nonneg {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    0 ≤ p1PlaceCount q d := by
  unfold p1PlaceCount p1PlaceCountC
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hre : ((1 / (d : ℂ)) * ∑ m ∈ Nat.divisors d,
      ((ArithmeticFunction.moebius (d / m) : ℤ) : ℂ) * ((q : ℂ) ^ m + 1)).re =
      (1 / (d : ℝ)) * ∑ m ∈ Nat.divisors d,
        ((ArithmeticFunction.moebius (d / m) : ℤ) : ℝ) * ((q : ℝ) ^ m + 1) := by
    have h1 : (1 / (d : ℂ)) = ((1 / (d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun m _ => ?_
    have h2 : ((ArithmeticFunction.moebius (d / m) : ℤ) : ℂ) * ((q : ℂ) ^ m + 1) =
        ((((ArithmeticFunction.moebius (d / m) : ℤ) : ℝ) * ((q : ℝ) ^ m + 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h2, Complex.ofReal_re]
  rw [hre]
  apply mul_nonneg (by positivity)
  by_cases hd1 : d = 1
  · subst hd1; simp; positivity
  · have hsplit : ∑ m ∈ Nat.divisors d,
        ((ArithmeticFunction.moebius (d / m) : ℤ) : ℝ) * ((q : ℝ) ^ m + 1) =
        ((q : ℝ) ^ d + 1) + ∑ m ∈ (Nat.divisors d).erase d,
          ((ArithmeticFunction.moebius (d / m) : ℤ) : ℝ) * ((q : ℝ) ^ m + 1) := by
      rw [← Finset.add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)]
      rw [Nat.div_self (by omega)]
      simp
    rw [hsplit]
    have hmoeb0 : ∑ m ∈ Nat.divisors d, ((ArithmeticFunction.moebius (d / m) : ℤ) : ℝ) = 0 := by
      have h0 : ∑ r ∈ Nat.divisors d, (ArithmeticFunction.moebius r : ℤ) = 0 :=
        sum_moebius_divisors_eq_zero (by omega)
      have hbij : ∑ m ∈ Nat.divisors d, (ArithmeticFunction.moebius (d / m) : ℤ) =
          ∑ r ∈ Nat.divisors d, (ArithmeticFunction.moebius r : ℤ) := by
        refine Finset.sum_bij (fun m _ => d / m) ?_ ?_ ?_ ?_
        · intro m hm
          exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hm).1, by omega⟩
        · intro m1 h1 m2 h2 heq
          have hm1 := (Nat.mem_divisors.mp h1).1
          have hm2 := (Nat.mem_divisors.mp h2).1
          rw [← Nat.div_div_self hm1 (by omega), ← Nat.div_div_self hm2 (by omega), heq]
        · intro r hr
          have hrd := (Nat.mem_divisors.mp hr).1
          exact ⟨d / r, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hrd, by omega⟩,
            Nat.div_div_self hrd (by omega)⟩
        · intro _ _; rfl
      rw [← hbij] at h0
      exact_mod_cast h0
    have hq_only : ((q : ℝ) ^ d + 1) + ∑ m ∈ (Nat.divisors d).erase d,
        ((ArithmeticFunction.moebius (d / m) : ℤ) : ℝ) * ((q : ℝ) ^ m + 1) =
        (q : ℝ) ^ d + ∑ m ∈ (Nat.divisors d).erase d,
          ((ArithmeticFunction.moebius (d / m) : ℤ) : ℝ) * (q : ℝ) ^ m := by
      have h1 := Finset.add_sum_erase (Nat.divisors d)
        (fun m => ((ArithmeticFunction.moebius (d / m) : ℤ) : ℝ))
        (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)
      rw [Nat.div_self (by omega)] at h1
      simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one] at h1
      have h2 : ∑ m ∈ (Nat.divisors d).erase d,
          ((ArithmeticFunction.moebius (d / m) : ℤ) : ℝ) * ((q : ℝ) ^ m + 1) =
          (∑ m ∈ (Nat.divisors d).erase d, ((ArithmeticFunction.moebius (d / m) : ℤ) : ℝ) * (q : ℝ) ^ m) +
          (∑ m ∈ (Nat.divisors d).erase d, ((ArithmeticFunction.moebius (d / m) : ℤ) : ℝ)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ => by ring
      rw [h2]; linarith
    rw [hq_only]
    have hbound : |∑ m ∈ (Nat.divisors d).erase d,
        ((ArithmeticFunction.moebius (d / m) : ℤ) : ℝ) * (q : ℝ) ^ m| ≤
        ∑ m ∈ Finset.Icc 1 (d / 2), (q : ℝ) ^ m := by
      calc |∑ m ∈ (Nat.divisors d).erase d,
            ((ArithmeticFunction.moebius (d / m) : ℤ) : ℝ) * (q : ℝ) ^ m|
          ≤ ∑ m ∈ (Nat.divisors d).erase d,
            |((ArithmeticFunction.moebius (d / m) : ℤ) : ℝ) * (q : ℝ) ^ m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ (Nat.divisors d).erase d, (q : ℝ) ^ m := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [abs_mul, abs_of_nonneg (a := (q : ℝ) ^ m) (pow_nonneg (Nat.cast_nonneg q) m)]
            have hmu : |((ArithmeticFunction.moebius (d / m) : ℤ) : ℝ)| ≤ 1 := by
              exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d / m))
            exact mul_le_of_le_one_left (pow_nonneg (Nat.cast_nonneg q) m) hmu
        _ ≤ ∑ m ∈ Finset.Icc 1 (d / 2), (q : ℝ) ^ m := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro m hm
            rw [Finset.mem_erase, Nat.mem_divisors] at hm
            rw [Finset.mem_Icc]
            have hmpos : 1 ≤ m := Nat.pos_of_dvd_of_pos hm.2.1 (by omega)
            obtain ⟨k, hk⟩ := hm.2.1
            have hk2 : 2 ≤ k := by
              by_contra h
              have : k = 0 ∨ k = 1 := by omega
              rcases this with rfl | rfl <;> simp_all
            have h2m : 2 * m ≤ d := by nlinarith
            exact ⟨hmpos, by omega⟩
    have hgeom : ∑ m ∈ Finset.Icc 1 (d / 2), (q : ℝ) ^ m < (q : ℝ) ^ d := by
      have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
      have hsum : ((q : ℝ) - 1) * ∑ m ∈ Finset.Icc 1 (d / 2), (q : ℝ) ^ m =
          (q : ℝ) ^ (d / 2 + 1) - (q : ℝ) := by
        have h1 : ∑ m ∈ Finset.Icc 1 (d / 2), (q : ℝ) ^ m =
            (∑ m ∈ Finset.range (d / 2 + 1), (q : ℝ) ^ m) - 1 := by
          have : Finset.range (d / 2 + 1) = insert 0 (Finset.Icc 1 (d / 2)) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [this, Finset.sum_insert (by simp), pow_zero]; ring
        rw [h1, mul_sub, mul_one]
        have hg := geom_sum_mul (q : ℝ) (d / 2 + 1)
        linarith
      have hpow_le : (q : ℝ) ^ (d / 2 + 1) ≤ (q : ℝ) ^ d :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hS_nonneg : 0 ≤ ∑ m ∈ Finset.Icc 1 (d / 2), (q : ℝ) ^ m :=
        Finset.sum_nonneg fun _ _ => by positivity
      nlinarith
    linarith [neg_abs_le (∑ m ∈ (Nat.divisors d).erase d,
      ((ArithmeticFunction.moebius (d / m) : ℤ) : ℝ) * (q : ℝ) ^ m)]

/-- **Möbius tail positivity (Step 5 of Theorem 1, Eq. (24)):**
For `q ≥ 2`, `s = √q`, any monic `f ∈ ℤ[X]` of degree `2g` whose complex roots all satisfy
`‖α‖ = s`, and any `m ≥ 1`:
`m * B_m(f) > s^m * (s^m - 9g - 3)`. -/
theorem mobius_tail_positivity {q g m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    {f : Polynomial ℤ} (hf_deg : f.natDegree = 2 * g)
    (hf_weil : ∀ α ∈ f.aroots ℂ, ‖α‖ = Real.sqrt q) :
    let s := Real.sqrt q
    s ^ m * (s ^ m - 9 * (g : ℝ) - 3) < (m : ℝ) * virtualPlaceCount q f m := by
  intro s
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hs_ge : Real.sqrt 2 ≤ s := Real.sqrt_le_sqrt hqR
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = (q : ℝ) := Real.sq_sqrt (by linarith)
  have hs_gt1 : 1 < s := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hcard : (f.aroots ℂ).card = 2 * g := by
    rw [← hf_deg]
    have hsplit : (f.map (Int.castRingHom ℂ)).Splits := IsAlgClosed.splits _
    rw [← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective f]
    have hroots : f.aroots ℂ = (f.map (Int.castRingHom ℂ)).roots := rfl
    rw [hroots]
    exact (hsplit.natDegree_eq_card_roots).symm
  have hnorm_ms : ∀ (M : Multiset ℂ), ‖M.sum‖ ≤ (M.map (‖·‖)).sum := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
      exact (norm_add_le a s.sum).trans (add_le_add_right ih ‖a‖)
  have hN_bound : ∀ d : ℕ, ‖rootPowerSum f d‖ ≤ (2 * g : ℝ) * s ^ d := by
    intro d
    unfold rootPowerSum
    calc ‖((f.aroots ℂ).map (· ^ d)).sum‖
        ≤ (((f.aroots ℂ).map (· ^ d)).map (‖·‖)).sum := hnorm_ms _
      _ = ((f.aroots ℂ).map (fun _ => s ^ d)).sum := by
          rw [Multiset.map_map]
          congr 1
          refine Multiset.map_congr rfl fun α hα => ?_
          simp only [Function.comp_apply, norm_pow, hf_weil α hα]; rfl
      _ = (2 * g : ℝ) * s ^ d := by
          rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hcard]
          push_cast; ring
  have hNm_lower : (q : ℝ) ^ m + 1 - 2 * (g : ℝ) * s ^ m ≤ (virtualPointCountC q f m).re := by
    unfold virtualPointCountC
    have hqre : ((q : ℂ) ^ m).re = (q : ℝ) ^ m := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
    have h1 : ((q : ℂ) ^ m + 1 - rootPowerSum f m).re = (q : ℝ) ^ m + 1 - (rootPowerSum f m).re := by
      simp [hqre]
    rw [h1]
    have hre : (rootPowerSum f m).re ≤ ‖rootPowerSum f m‖ := Complex.re_le_norm _
    linarith [hN_bound m]
  have hNd_abs : ∀ d : ℕ, |(virtualPointCountC q f d).re| ≤ (q : ℝ) ^ d + 1 + 2 * (g : ℝ) * s ^ d := by
    intro d
    unfold virtualPointCountC
    have hqre : ((q : ℂ) ^ d).re = (q : ℝ) ^ d := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
    have h1 : ((q : ℂ) ^ d + 1 - rootPowerSum f d).re = (q : ℝ) ^ d + 1 - (rootPowerSum f d).re := by
      simp [hqre]
    rw [h1]
    have hre : |(rootPowerSum f d).re| ≤ ‖rootPowerSum f d‖ := Complex.abs_re_le_norm _
    have hb := hN_bound d
    rw [abs_le] at hre ⊢
    constructor <;> linarith [pow_nonneg (by linarith : (0 : ℝ) ≤ q) d]
  have hmB : (m : ℝ) * virtualPlaceCount q f m =
      (virtualPointCountC q f m).re +
        ∑ d ∈ (Nat.divisors m).erase m,
          ((ArithmeticFunction.moebius (m / d) : ℤ) : ℝ) * (virtualPointCountC q f d).re := by
    unfold virtualPlaceCount virtualPlaceCountC
    have h1 : (1 / (m : ℂ)) = ((1 / (m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.re_ofReal_mul, Complex.re_sum]
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [← mul_assoc, mul_one_div_cancel hm0, one_mul]
    rw [← Finset.add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)]
    rw [Nat.div_self (by omega)]
    simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    have h2 : (((ArithmeticFunction.moebius (m / d) : ℤ) : ℂ)) =
        ((((ArithmeticFunction.moebius (m / d) : ℤ) : ℝ) : ℂ)) := by push_cast; rfl
    rw [h2, Complex.re_ofReal_mul]
  rw [hmB]
  have hsum_le : |∑ d ∈ (Nat.divisors m).erase m,
      ((ArithmeticFunction.moebius (m / d) : ℤ) : ℝ) * (virtualPointCountC q f d).re| ≤
      ∑ d ∈ Finset.Icc 1 (m / 2), ((q : ℝ) ^ d + 1 + 2 * (g : ℝ) * s ^ d) := by
    calc |∑ d ∈ (Nat.divisors m).erase m,
          ((ArithmeticFunction.moebius (m / d) : ℤ) : ℝ) * (virtualPointCountC q f d).re|
        ≤ ∑ d ∈ (Nat.divisors m).erase m,
          |((ArithmeticFunction.moebius (m / d) : ℤ) : ℝ) * (virtualPointCountC q f d).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ (Nat.divisors m).erase m, ((q : ℝ) ^ d + 1 + 2 * (g : ℝ) * s ^ d) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [abs_mul]
          have hmu : |((ArithmeticFunction.moebius (m / d) : ℤ) : ℝ)| ≤ 1 := by
            exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m / d))
          have h1 : |((ArithmeticFunction.moebius (m / d) : ℤ) : ℝ)| * |(virtualPointCountC q f d).re| ≤
              |(virtualPointCountC q f d).re| := mul_le_of_le_one_left (abs_nonneg _) hmu
          linarith [hNd_abs d]
      _ ≤ ∑ d ∈ Finset.Icc 1 (m / 2), ((q : ℝ) ^ d + 1 + 2 * (g : ℝ) * s ^ d) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro d hd
          rw [Finset.mem_erase, Nat.mem_divisors] at hd
          rw [Finset.mem_Icc]
          have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.2.1 (by omega)
          obtain ⟨k, hk⟩ := hd.2.1
          have hk2 : 2 ≤ k := by
            by_contra h
            have : k = 0 ∨ k = 1 := by omega
            rcases this with rfl | rfl <;> simp_all
          have h2d : 2 * d ≤ m := by nlinarith
          exact ⟨hdpos, by omega⟩
  have hsplit3 : ∑ d ∈ Finset.Icc 1 (m / 2), ((q : ℝ) ^ d + 1 + 2 * (g : ℝ) * s ^ d) =
      (∑ d ∈ Finset.Icc 1 (m / 2), (q : ℝ) ^ d) +
      (∑ _d ∈ Finset.Icc 1 (m / 2), (1 : ℝ)) +
      (2 * (g : ℝ) * ∑ d ∈ Finset.Icc 1 (m / 2), s ^ d) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hb1 : ∑ d ∈ Finset.Icc 1 (m / 2), (q : ℝ) ^ d < 2 * s ^ m := by
    have hsum : ((q : ℝ) - 1) * ∑ d ∈ Finset.Icc 1 (m / 2), (q : ℝ) ^ d =
        (q : ℝ) ^ (m / 2 + 1) - (q : ℝ) := by
      have h1 : ∑ d ∈ Finset.Icc 1 (m / 2), (q : ℝ) ^ d =
          (∑ d ∈ Finset.range (m / 2 + 1), (q : ℝ) ^ d) - 1 := by
        have : Finset.range (m / 2 + 1) = insert 0 (Finset.Icc 1 (m / 2)) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [this, Finset.sum_insert (by simp), pow_zero]; ring
      rw [h1, mul_sub, mul_one]
      have hg := geom_sum_mul (q : ℝ) (m / 2 + 1)
      linarith
    have hqm : (q : ℝ) ^ (m / 2) ≤ s ^ m := by
      rw [← hs_sq, ← pow_mul]
      exact pow_le_pow_right₀ hs_gt1.le (by omega)
    have hpow_succ : (q : ℝ) ^ (m / 2 + 1) = (q : ℝ) * (q : ℝ) ^ (m / 2) := by ring
    rw [hpow_succ] at hsum
    nlinarith [pow_pos hs_pos m]
  have hb2 : ∑ _d ∈ Finset.Icc 1 (m / 2), (1 : ℝ) < s ^ m := by
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have hle : ((m / 2 + 1 - 1 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
      have hnat : 2 * (m / 2 + 1 - 1) ≤ m := by omega
      have h' : (2 : ℝ) * ((m / 2 + 1 - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
      linarith
    have hsq : ((m : ℝ) / 2) ^ 2 < (s ^ m) ^ 2 := by
      have h2m : (2 : ℝ) ^ m ≤ (s ^ m) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul, hs_sq]
        exact pow_le_pow_left₀ (by norm_num) hqR m
      have hm2 := two_pow_ge_half_sq m hm
      have hmpos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
      nlinarith
    have hm_lt : (m : ℝ) / 2 < s ^ m := by nlinarith [pow_pos hs_pos m]
    linarith
  have hb3 : 2 * (g : ℝ) * ∑ d ∈ Finset.Icc 1 (m / 2), s ^ d ≤ 7 * (g : ℝ) * s ^ m := by
    have hsum : (s - 1) * ∑ d ∈ Finset.Icc 1 (m / 2), s ^ d = s ^ (m / 2 + 1) - s := by
      have h1 : ∑ d ∈ Finset.Icc 1 (m / 2), s ^ d =
          (∑ d ∈ Finset.range (m / 2 + 1), s ^ d) - 1 := by
        have : Finset.range (m / 2 + 1) = insert 0 (Finset.Icc 1 (m / 2)) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [this, Finset.sum_insert (by simp), pow_zero]; ring
      rw [h1, mul_sub, mul_one]
      have hg := geom_sum_mul s (m / 2 + 1)
      linarith
    have h2s : 2 * s < 7 * (s - 1) := by
      have hsq50 : (7 : ℝ) ^ 2 < (5 * Real.sqrt 2) ^ 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have h5s : 7 < 5 * Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
      linarith
    have hsm_le : s ^ (m / 2) ≤ s ^ m := pow_le_pow_right₀ hs_gt1.le (by omega)
    have hgeom_s : 2 * ∑ d ∈ Finset.Icc 1 (m / 2), s ^ d ≤ 7 * s ^ m := by
      have hpow_succ : s ^ (m / 2 + 1) = s * s ^ (m / 2) := by ring
      rw [hpow_succ] at hsum
      have hmul : (s - 1) * (2 * ∑ d ∈ Finset.Icc 1 (m / 2), s ^ d) ≤ (s - 1) * (7 * s ^ m) := by
        have h1 : (s - 1) * (2 * ∑ d ∈ Finset.Icc 1 (m / 2), s ^ d) = 2 * s * s ^ (m / 2) - 2 * s := by
          linarith
        rw [h1]
        nlinarith [pow_pos hs_pos (m / 2), pow_pos hs_pos m]
      exact le_of_mul_le_mul_left hmul (by linarith)
    have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    nlinarith
  have hqm_eq : (q : ℝ) ^ m = s ^ m * s ^ m := by
    rw [← hs_sq, sq, mul_pow]
  have hneg := neg_abs_le (∑ d ∈ (Nat.divisors m).erase m,
    ((ArithmeticFunction.moebius (m / d) : ℤ) : ℝ) * (virtualPointCountC q f d).re)
  nlinarith

end InfoTheory.PaperProofs.IharaConstantPpavSimplex
