import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.Counting

/-! Step 1 of Theorem 3, asymptotic part.

The parameters `u = log log X`, `Y = ⌊u (log u)²⌋`, `J = 2⌈4 log Y⌉ + 1`,
`t₁ = ⌈exp((8 Y^J)²)⌉`, the twin-prime constant `C₂` and the constant
`c_* = C₂ e^{-γ} log(128/45) / 2`. From Mertens' third theorem and the
Siegel–Walfisz theorem we prove `θ_{a,Y}(t) ≥ (κ - 3η) t / log Y` for `t ≥ t₁`
(`κ = C₂ e^{-γ}/2`), and then `A_a = ∑_{p ∈ 𝒜_a} 1/p ≥ (κ - η) u / log u`. -/

noncomputable section

open Real Finset Filter
open scoped Topology

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

/-! ### Constants -/

/-- The twin-prime constant `C₂ = ∏_{ℓ ≥ 3} (1 - (ℓ - 1)^{-2})`, the infimum (= limit) of
the decreasing partial products. -/
def twinPrimeConst : ℝ := ⨅ Y : ℕ, ∏ ℓ ∈ oddPrimesLE Y, (1 - 1 / ((ℓ : ℝ) - 1) ^ 2)

/-- `κ = C₂ e^{-γ} / 2`. -/
def kappa : ℝ := twinPrimeConst * Real.exp (-eulerMascheroniConstant) / 2

/-- `c_* = C₂ e^{-γ} log(128/45) / 2`. -/
def cStar : ℝ :=
  twinPrimeConst * Real.exp (-eulerMascheroniConstant) * Real.log (128 / 45) / 2

lemma cStar_eq : cStar = kappa * Real.log (128 / 45) := by
  unfold cStar kappa; ring

lemma twin_factor_mem {Y ℓ : ℕ} (h : ℓ ∈ oddPrimesLE Y) :
    0 ≤ 1 - 1 / ((ℓ : ℝ) - 1) ^ 2 ∧ 1 - 1 / ((ℓ : ℝ) - 1) ^ 2 ≤ 1 := by
  have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast three_le_of_mem_oddPrimesLE h
  have h4 : (4 : ℝ) ≤ ((ℓ : ℝ) - 1) ^ 2 := by nlinarith
  have hp : 0 < ((ℓ : ℝ) - 1) ^ 2 := by linarith
  constructor
  · rw [sub_nonneg, div_le_one hp]; linarith
  · have : 0 ≤ 1 / ((ℓ : ℝ) - 1) ^ 2 := by positivity
    linarith

lemma twinProd_nonneg (Y : ℕ) : 0 ≤ ∏ ℓ ∈ oddPrimesLE Y, (1 - 1 / ((ℓ : ℝ) - 1) ^ 2) :=
  prod_nonneg fun ℓ h => (twin_factor_mem h).1

lemma twinPrimeConst_le (Y : ℕ) :
    twinPrimeConst ≤ ∏ ℓ ∈ oddPrimesLE Y, (1 - 1 / ((ℓ : ℝ) - 1) ^ 2) :=
  ciInf_le ⟨0, by rintro _ ⟨Y, rfl⟩; exact twinProd_nonneg Y⟩ Y

lemma twinPrimeConst_nonneg : 0 ≤ twinPrimeConst := le_ciInf fun Y => twinProd_nonneg Y

lemma twinPrimeConst_le_one : twinPrimeConst ≤ 1 := by
  refine (twinPrimeConst_le 0).trans (le_of_eq ?_)
  have : oddPrimesLE 0 = ∅ := by
    ext ℓ; simp only [mem_oddPrimesLE, Finset.notMem_empty, iff_false]; omega
  rw [this, prod_empty]

lemma kappa_nonneg : 0 ≤ kappa := by
  unfold kappa; have := twinPrimeConst_nonneg; positivity

lemma kappa_le_half : kappa ≤ 1 / 2 := by
  unfold kappa
  have h1 := twinPrimeConst_le_one
  have h0 := twinPrimeConst_nonneg
  have h2 := mertens_limit_mem.2
  have h3 := mertens_limit_mem.1
  have : twinPrimeConst * Real.exp (-eulerMascheroniConstant) ≤ 1 := by nlinarith
  linarith

/-! ### `W(Y)` and Mertens -/

lemma primes_Ioc_eq {Y : ℕ} (hY : 2 ≤ Y) :
    (Ioc 0 Y).filter Nat.Prime = insert 2 (oddPrimesLE Y) := by
  ext p
  simp only [mem_filter, mem_Ioc, mem_insert, mem_oddPrimesLE]
  constructor
  · rintro ⟨⟨_, hpY⟩, hp⟩
    rcases hp.eq_two_or_odd with h | h
    · left; exact h
    · right; have := hp.two_le; exact ⟨by omega, hpY, hp⟩
  · rintro (rfl | ⟨h3, hY', hp⟩)
    · exact ⟨⟨by norm_num, hY⟩, Nat.prime_two⟩
    · exact ⟨⟨by omega, hY'⟩, hp⟩

lemma sieveW_eq {Y : ℕ} (hY : 2 ≤ Y) :
    sieveW Y = 2 * mertensProd Y * ∏ ℓ ∈ oddPrimesLE Y, (1 - 1 / ((ℓ : ℝ) - 1) ^ 2) := by
  unfold sieveW mertensProd
  rw [Nat.floor_natCast, primes_Ioc_eq hY, prod_insert (by simp [mem_oddPrimesLE])]
  rw [show (2 : ℝ) * ((1 - 1 / ((2 : ℕ) : ℝ)) * ∏ p ∈ oddPrimesLE Y, (1 - 1 / (p : ℝ))) *
      ∏ ℓ ∈ oddPrimesLE Y, (1 - 1 / ((ℓ : ℝ) - 1) ^ 2)
      = ∏ ℓ ∈ oddPrimesLE Y, ((1 - 1 / (ℓ : ℝ)) * (1 - 1 / ((ℓ : ℝ) - 1) ^ 2)) by
    rw [prod_mul_distrib]; push_cast; ring]
  refine prod_congr rfl fun ℓ h => ?_
  have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast three_le_of_mem_oddPrimesLE h
  have h1 : (ℓ : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (ℓ : ℝ) ≠ 0 := by linarith
  field_simp
  ring

lemma sieveW_ge {Y : ℕ} (hY : 2 ≤ Y) : 2 * twinPrimeConst * mertensProd Y ≤ sieveW Y := by
  rw [sieveW_eq hY]
  have := (mertensProd_mem (Y : ℝ)).1
  have := twinPrimeConst_le Y
  nlinarith

lemma sieveS_le (Y : ℕ) : sieveS Y ≤ 2 + 2 * Real.log Y := by
  unfold sieveS
  calc ∑ ℓ ∈ oddPrimesLE Y, 1 / ((ℓ : ℝ) - 1) ≤ ∑ ℓ ∈ oddPrimesLE Y, 2 * (1 / (ℓ : ℝ)) := by
        refine sum_le_sum fun ℓ h => ?_
        have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast three_le_of_mem_oddPrimesLE h
        rw [div_le_iff₀ (by linarith)]
        field_simp
        linarith
    _ ≤ ∑ k ∈ Icc 1 Y, 2 * (1 / (k : ℝ)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro ℓ h
          have := mem_oddPrimesLE.1 h
          exact mem_Icc.2 ⟨by omega, this.2.1⟩
        · intro k _ _; positivity
    _ = 2 * (harmonic Y : ℝ) := by
        rw [← mul_sum, harmonic_eq_sum_Icc]; push_cast
        congr 1; refine sum_congr rfl fun k _ => ?_; rw [one_div]
    _ ≤ 2 * (1 + Real.log Y) := by
        have := harmonic_le_one_add_log Y
        linarith
    _ = 2 + 2 * Real.log Y := by ring

/-! ### Parameters -/

/-- `J = 2⌈4 log Y⌉ + 1`. -/
def Jpar (Y : ℕ) : ℕ := 2 * ⌈4 * Real.log Y⌉₊ + 1

/-- `L₁ = (8 Y^J)²`, so that `t₁ = ⌈exp L₁⌉`. -/
def L1par (Y : ℕ) : ℝ := (8 * (Y : ℝ) ^ Jpar Y) ^ 2

/-- `t₁ = ⌈exp((8 Y^J)²)⌉`. -/
def t1par (Y : ℕ) : ℕ := ⌈Real.exp (L1par Y)⌉₊

lemma Jpar_odd (Y : ℕ) : Odd (Jpar Y) := ⟨_, rfl⟩

lemma Jpar_ge (Y : ℕ) : 8 * Real.log Y + 1 ≤ (Jpar Y : ℝ) := by
  unfold Jpar; push_cast
  have := Nat.le_ceil (4 * Real.log Y)
  linarith

lemma Jpar_le {Y : ℕ} (hY : 1 ≤ Y) : (Jpar Y : ℝ) ≤ 8 * Real.log Y + 3 := by
  unfold Jpar; push_cast
  have hl : 0 ≤ Real.log Y := Real.log_nonneg (by exact_mod_cast hY)
  have := Nat.ceil_lt_add_one (show 0 ≤ 4 * Real.log Y by linarith)
  linarith

lemma two_le_Jpar {Y : ℕ} (hY : 2 ≤ Y) : 2 ≤ Jpar Y := by
  unfold Jpar
  have hl : 0 < 4 * Real.log Y := by
    have : 0 < Real.log Y := Real.log_pos (by exact_mod_cast hY)
    linarith
  have := Nat.ceil_pos.2 hl
  omega

lemma log_gt_one_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x :=
  lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) hx)

lemma Ypow_ge {Y : ℕ} (hY : 2 ≤ Y) : (Y : ℝ) ^ 2 ≤ (Y : ℝ) ^ Jpar Y :=
  pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ Y)) (two_le_Jpar hY)

lemma L1par_ge {Y : ℕ} (hY : 2 ≤ Y) : 64 * (Y : ℝ) ^ 2 ≤ L1par Y := by
  unfold L1par
  have h := Ypow_ge hY
  have : (Y : ℝ) ≤ (Y : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
    nlinarith
  nlinarith

lemma t1par_ge (Y : ℕ) : Real.exp (L1par Y) ≤ t1par Y := Nat.le_ceil _

lemma log_t_ge {Y t : ℕ} (ht : t1par Y ≤ t) : L1par Y ≤ Real.log t := by
  have h1 : Real.exp (L1par Y) ≤ t := (t1par_ge Y).trans (by exact_mod_cast ht)
  have := Real.log_le_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at this

lemma four_le_t1par {Y : ℕ} (hY : 2 ≤ Y) : 4 ≤ t1par Y := by
  have h := L1par_ge hY
  have hY2 : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have h1 := Real.add_one_le_exp (L1par Y)
  have h2 := t1par_ge Y
  have : (4 : ℝ) ≤ t1par Y := by nlinarith
  exact_mod_cast this

/-! ### Step 1: the sieve lower bound for large `Y` -/

theorem theta_lower_Y (hM : MertensThird) (hSW : SiegelWalfisz) {η1 : ℝ} (hη1 : 0 < η1) :
    ∀ᶠ Y : ℕ in atTop, ∀ a : ℕ, Odd a → ∀ t : ℕ, t1par Y ≤ t →
      (kappa - 3 * η1) / Real.log Y * t ≤ thetaSieve Y a t := by
  obtain ⟨c, hc, K, hK, hSWb⟩ := hSW 1 one_pos
  have hMY : ∀ᶠ Y : ℕ in atTop,
      Real.exp (-eulerMascheroniConstant) - η1 < Real.log Y * mertensProd Y :=
    (hM.comp tendsto_natCast_atTop_atTop).eventually (Ioi_mem_nhds (by linarith))
  set Lk := |Real.log (K / η1)| with hLk
  have hbig : ∀ᶠ Y : ℕ in atTop, 243 / η1 + (Lk + 3) / (8 * c) + 3 ≤ (Y : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hMY, hbig] with Y hMY hYb a ha t ht
  have hLk0 : 0 ≤ Lk := abs_nonneg _
  have hA : 0 ≤ 243 / η1 := by positivity
  have hB : 0 ≤ (Lk + 3) / (8 * c) := by positivity
  have hY3 : (3 : ℝ) ≤ Y := by linarith
  have hYn : 3 ≤ Y := by exact_mod_cast hY3
  have hY243 : 243 ≤ η1 * Y := by
    have : 243 / η1 ≤ Y := by linarith
    rwa [div_le_iff₀ hη1, mul_comm] at this
  have hYc : Lk + 3 ≤ 8 * c * Y := by
    have : (Lk + 3) / (8 * c) ≤ Y := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  set LY := Real.log Y with hLY
  have hLY1 : 1 < LY := log_gt_one_of_three_le hY3
  have hLY0 : 0 < LY := by linarith
  have hLYY : LY ≤ Y := by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Y by linarith); linarith
  set J := Jpar Y with hJ
  have hJge := Jpar_ge Y
  set Z := (Y : ℝ) ^ J with hZ
  have hZY : (Y : ℝ) ^ 2 ≤ Z := Ypow_ge (by omega)
  have hZ1 : 1 ≤ Z := by nlinarith
  have ht1 := ht
  have htL : L1par Y ≤ Real.log t := log_t_ge ht
  have hL1 : L1par Y = (8 * Z) ^ 2 := rfl
  have hL1ge : 64 * (Y : ℝ) ^ 2 ≤ L1par Y := L1par_ge (by omega)
  have ht4 : 4 ≤ t := (four_le_t1par (by omega)).trans ht
  have htr : (4 : ℝ) ≤ t := by exact_mod_cast ht4
  -- the progression errors
  set B := K * t * Real.exp (-c * (8 * Z)) with hBdef
  have hBb : ∀ T ∈ sieveSets Y J,
      |psiAP t (8 * ∏ ℓ ∈ T, ℓ) (crtRes a (∏ ℓ ∈ T, ℓ)) -
        t / ((8 * ∏ ℓ ∈ T, ℓ).totient : ℝ)| ≤ B := by
    intro T hT
    have hTS : T ⊆ oddPrimesLE Y := mem_powerset.1 (mem_filter.1 hT).1
    have hTJ : T.card ≤ J := (mem_filter.1 hT).2
    have h8 : Nat.Coprime 8 (∏ ℓ ∈ T, ℓ) :=
      Nat.Coprime.prod_right fun ℓ hℓ => coprime_eight_of_mem (hTS hℓ)
    have hprodpos : 0 < ∏ ℓ ∈ T, ℓ :=
      prod_pos fun ℓ hℓ => (prime_of_mem_oddPrimesLE (hTS hℓ)).pos
    have hprodle : ((∏ ℓ ∈ T, ℓ : ℕ) : ℝ) ≤ Z := by
      have h1 : ∏ ℓ ∈ T, ℓ ≤ Y ^ T.card :=
        prod_le_pow_card _ _ _ fun ℓ hℓ => (mem_oddPrimesLE.1 (hTS hℓ)).2.1
      have h2 : Y ^ T.card ≤ Y ^ J := Nat.pow_le_pow_right (by omega) hTJ
      have : ∏ ℓ ∈ T, ℓ ≤ Y ^ J := h1.trans h2
      rw [hZ]; exact_mod_cast this
    have hq1 : 1 ≤ 8 * ∏ ℓ ∈ T, ℓ := by omega
    have hqle : ((8 * ∏ ℓ ∈ T, ℓ : ℕ) : ℝ) ≤ Real.log t ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      have : 8 * Z ≤ (8 * Z) ^ 2 := by nlinarith
      rw [hL1] at htL
      push_cast at hprodle ⊢
      linarith
    have hsw := hSWb t (by linarith) (8 * ∏ ℓ ∈ T, ℓ) (crtRes a (∏ ℓ ∈ T, ℓ)) hq1 hqle
      (crtRes_coprime ha h8)
    refine hsw.trans ?_
    rw [hBdef]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.2
    have hsq : 8 * Z ≤ Real.sqrt (Real.log t) := by
      rw [← Real.sqrt_sq (show 0 ≤ 8 * Z by positivity)]
      exact Real.sqrt_le_sqrt (by rw [← hL1]; exact htL)
    have := mul_le_mul_of_nonneg_left hsq hc.le
    linarith
  have hmain := thetaSieve_lower Y (Jpar_odd Y) a t B hBb
  -- (i) the main term
  have hWm : (Real.exp (-eulerMascheroniConstant) - η1) / LY ≤ mertensProd Y := by
    rw [div_le_iff₀ hLY0]; linarith
  have hC0 := twinPrimeConst_nonneg
  have hC1 := twinPrimeConst_le_one
  have hW : 2 * twinPrimeConst * ((Real.exp (-eulerMascheroniConstant) - η1) / LY) ≤ sieveW Y :=
    le_trans (mul_le_mul_of_nonneg_left hWm (by positivity)) (sieveW_ge (by omega))
  -- (ii) the truncation tail
  have htail : Real.exp (-(J : ℝ)) * Real.exp (Real.exp 1 * sieveS Y) ≤ η1 / LY := by
    have hS := sieveS_le Y
    have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have hS0 : 0 ≤ sieveS Y := sum_nonneg fun ℓ h => by
      have : (3 : ℝ) ≤ ℓ := by exact_mod_cast three_le_of_mem_oddPrimesLE h
      apply div_nonneg zero_le_one; linarith
    have hes : Real.exp 1 * sieveS Y ≤ 6 + 6 * LY := by
      have : Real.exp 1 * sieveS Y ≤ 3 * sieveS Y :=
        mul_le_mul_of_nonneg_right he3 hS0
      linarith
    rw [← Real.exp_add]
    have hexp : Real.exp (-(J : ℝ) + Real.exp 1 * sieveS Y) ≤ Real.exp (5 - 2 * LY) :=
      Real.exp_le_exp.2 (by linarith)
    have h5 : Real.exp (5 - 2 * LY) = Real.exp 5 / (Y : ℝ) ^ 2 := by
      rw [Real.exp_sub, show 2 * LY = LY + LY by ring, Real.exp_add, hLY,
        Real.exp_log (by linarith)]; ring
    have he5 : Real.exp 5 ≤ 243 := by
      have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc Real.exp 1 ^ 5 ≤ 3 ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 5
        _ = 243 := by norm_num
    refine hexp.trans ?_
    rw [h5, div_le_div_iff₀ (by positivity) hLY0]
    have h1 := mul_le_mul_of_nonneg_right hY243 hLY0.le
    have h2 := mul_le_mul_of_nonneg_left hLYY (show 0 ≤ η1 * Y by positivity)
    have h3 := mul_le_mul_of_nonneg_right he5 hLY0.le
    linarith
  -- (iii) the Siegel–Walfisz errors
  have hSWerr : 2 ^ Y * B ≤ t * (η1 / LY) := by
    have h2Y : (2 : ℝ) ^ Y ≤ Real.exp Y := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (by norm_num) (by have := Real.exp_one_gt_d9; linarith) Y
    have hYe : (Y : ℝ) ≤ Real.exp Y := by have := Real.add_one_le_exp (Y : ℝ); linarith
    have hcz : -c * (8 * Z) ≤ -(8 * c * (Y : ℝ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hZY (show 0 ≤ 8 * c by positivity)
      linarith
    have hkey : 8 * c * (Y : ℝ) ^ 2 - 2 * Y ≥ Lk := by
      have : 8 * c * (Y : ℝ) ^ 2 - 2 * Y = Y * (8 * c * Y - 2) := by ring
      rw [this]
      have h1 : (1 : ℝ) ≤ Y := by linarith
      have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 8 * c * Y - 2 by linarith)
      linarith
    have hKe : K * Real.exp (-Lk) ≤ η1 := by
      have : -Lk ≤ -Real.log (K / η1) := by rw [hLk]; linarith [le_abs_self (Real.log (K / η1))]
      calc K * Real.exp (-Lk) ≤ K * Real.exp (-Real.log (K / η1)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) hK.le
        _ = η1 := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
    have hprod : (2 : ℝ) ^ Y * K * Real.exp (-c * (8 * Z)) * LY ≤ η1 := by
      calc (2 : ℝ) ^ Y * K * Real.exp (-c * (8 * Z)) * LY
          ≤ Real.exp Y * K * Real.exp (-(8 * c * (Y : ℝ) ^ 2)) * Real.exp Y := by
            have e1 : Real.exp (-c * (8 * Z)) ≤ Real.exp (-(8 * c * (Y : ℝ) ^ 2)) :=
              Real.exp_le_exp.2 hcz
            have e2 : LY ≤ Real.exp Y := hLYY.trans hYe
            gcongr
        _ = K * Real.exp (-(8 * c * (Y : ℝ) ^ 2 - 2 * Y)) := by
            rw [mul_comm (Real.exp (Y : ℝ)) K, mul_assoc K, mul_assoc K, ← Real.exp_add,
              ← Real.exp_add]
            ring_nf
        _ ≤ K * Real.exp (-Lk) := by
            apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hK.le
        _ ≤ η1 := hKe
    have : 2 ^ Y * B = t * ((2 : ℝ) ^ Y * K * Real.exp (-c * (8 * Z))) := by rw [hBdef]; ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [le_div_iff₀ hLY0]; exact hprod
  -- (iv) prime powers
  have hpp : 2 * Real.sqrt t * Real.log t ≤ t * (η1 / LY) := by
    have ht0 : (0 : ℝ) < t := by linarith
    have hlog : Real.log t ≤ 4 * (t : ℝ) ^ (1 / 4 : ℝ) := by
      have := Real.log_le_rpow_div (x := (t : ℝ)) (ε := 1 / 4) ht0.le (by norm_num)
      linarith [show (t : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) = 4 * (t : ℝ) ^ (1 / 4 : ℝ) by ring]
    have hsq : Real.sqrt t = (t : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow t
    have hsplit : (t : ℝ) = (t : ℝ) ^ (1 / 2 : ℝ) * (t : ℝ) ^ (1 / 4 : ℝ) * (t : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; norm_num
    have hq4 : 16 * (Y : ℝ) ^ 2 ≤ (t : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : Real.exp (L1par Y / 4) ≤ (t : ℝ) ^ (1 / 4 : ℝ) := by
        have h2 : Real.exp (L1par Y) ≤ t := (t1par_ge Y).trans (by exact_mod_cast ht)
        have h3 := Real.rpow_le_rpow (Real.exp_pos _).le h2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.exp_mul] at h3
        convert h3 using 2; ring
      have h4 := Real.add_one_le_exp (L1par Y / 4)
      linarith
    have hp1 : 0 < (t : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht0 _
    have hp2 : 0 < (t : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ht0 _
    have h8 : 8 * LY ≤ η1 * (t : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hY243 (show (0 : ℝ) ≤ 16 * Y by positivity)
      have h2 := mul_le_mul_of_nonneg_left hq4 hη1.le
      have e : η1 * (16 * (Y : ℝ) ^ 2) = η1 * Y * (16 * Y) := by ring
      linarith
    rw [hsq]
    calc 2 * (t : ℝ) ^ (1 / 2 : ℝ) * Real.log t
        ≤ 2 * (t : ℝ) ^ (1 / 2 : ℝ) * (4 * (t : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (t : ℝ) ^ (1 / 2 : ℝ) * (t : ℝ) ^ (1 / 4 : ℝ) * (8 * LY) / LY := by
          rw [mul_div_assoc, mul_div_cancel_right₀ _ hLY0.ne']; ring
      _ ≤ (t : ℝ) ^ (1 / 2 : ℝ) * (t : ℝ) ^ (1 / 4 : ℝ) * (η1 * (t : ℝ) ^ (1 / 4 : ℝ)) / LY := by
          rw [div_le_div_iff_of_pos_right hLY0]
          exact mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = t * (η1 / LY) := by
          conv_rhs => rw [hsplit]
          ring
  -- combine
  have hWt : (2 * twinPrimeConst * (Real.exp (-eulerMascheroniConstant) - η1) - η1) / LY
      ≤ sieveW Y - Real.exp (-(J : ℝ)) * Real.exp (Real.exp 1 * sieveS Y) := by
    have : (2 * twinPrimeConst * (Real.exp (-eulerMascheroniConstant) - η1) - η1) / LY
        = 2 * twinPrimeConst * ((Real.exp (-eulerMascheroniConstant) - η1) / LY) - η1 / LY := by
      ring
    rw [this]; linarith
  have hfin : (kappa - 3 * η1) / LY * t ≤
      (t / 4 : ℝ) * ((2 * twinPrimeConst * (Real.exp (-eulerMascheroniConstant) - η1) - η1) / LY)
        - t * (η1 / LY) - t * (η1 / LY) := by
    have e1 : (kappa - 3 * η1) / LY * t = t / LY * (kappa - 3 * η1) := by ring
    have e2 : (t / 4 : ℝ) * ((2 * twinPrimeConst * (Real.exp (-eulerMascheroniConstant) - η1) - η1)
        / LY) - t * (η1 / LY) - t * (η1 / LY)
        = t / LY * ((2 * twinPrimeConst * (Real.exp (-eulerMascheroniConstant) - η1) - η1) / 4
          - 2 * η1) := by ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold kappa
    have := mul_le_mul_of_nonneg_right hC1 hη1.le
    linarith
  have hmono : (t / 4 : ℝ) *
      ((2 * twinPrimeConst * (Real.exp (-eulerMascheroniConstant) - η1) - η1) / LY)
      ≤ (t / 4 : ℝ) * (sieveW Y - Real.exp (-(J : ℝ)) * Real.exp (Real.exp 1 * sieveS Y)) :=
    mul_le_mul_of_nonneg_left hWt (by positivity)
  linarith

/-! ### The parameters as functions of `X` -/

/-- `u = log log X`. -/
def uX (X : ℕ) : ℝ := Real.log (Real.log X)

/-- `Y = ⌊u (log u)²⌋`. -/
def Yof (u : ℝ) : ℕ := ⌊u * Real.log u ^ 2⌋₊

/-- `𝒜_a`: the `Y`-sieved primes `t₁ < p ≤ √X` with `p ≡ a (mod 8)`. -/
def Aset (X a : ℕ) : Finset ℕ :=
  (Ioc (t1par (Yof (uX X))) (Nat.sqrt X)).filter
    (fun p => p.Prime ∧ p ≡ a [MOD 8] ∧ Sieved (Yof (uX X)) p)

/-- `A_a = ∑_{p ∈ 𝒜_a} 1/p`. -/
def recipA (X a : ℕ) : ℝ := ∑ p ∈ Aset X a, 1 / (p : ℝ)

lemma tendsto_uX : Tendsto uX atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma tendsto_Yof : Tendsto Yof atTop atTop := by
  apply tendsto_nat_floor_atTop.comp
  apply tendsto_atTop_mono' _ _ tendsto_id
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with u hu
  have hu0 : 0 < u := (Real.exp_pos 1).trans_le hu
  have hl : 1 ≤ Real.log u := by rwa [Real.le_log_iff_exp_le hu0]
  simp only [id]
  have h1 : 1 ≤ Real.log u ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left h1 hu0.le
  linarith

/-- For every `C`, eventually `C (log u)² ≤ u`. -/
lemma ev_log_sq_le (C : ℝ) : ∀ᶠ u : ℝ in atTop, C * Real.log u ^ 2 ≤ u := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hpos : (0 : ℝ) < 1 / (|C| + 1) := by positivity
  filter_upwards [h.eventually (gt_mem_nhds hpos), eventually_gt_atTop 0] with u h1 hu
  simp only [one_mul, add_zero] at h1
  rw [div_lt_iff₀ hu] at h1
  have h2 : (|C| + 1) * Real.log u ^ 2 ≤ u := by
    have := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < |C| + 1 by positivity)
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
    linarith
  have h3 : C * Real.log u ^ 2 ≤ (|C| + 1) * Real.log u ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (sq_nonneg _)
  linarith

/-- For every `C`, eventually `C log u ≤ u`. -/
lemma ev_log_le (C : ℝ) : ∀ᶠ u : ℝ in atTop, C * Real.log u ≤ u := by
  filter_upwards [ev_log_sq_le (|C| + 1), eventually_ge_atTop (Real.exp 1)] with u h hu
  have hu0 : 0 < u := (Real.exp_pos 1).trans_le hu
  have hl : 1 ≤ Real.log u := by rwa [Real.le_log_iff_exp_le hu0]
  have : C * Real.log u ≤ (|C| + 1) * Real.log u ^ 2 := by
    have h1 : C * Real.log u ≤ (|C| + 1) * Real.log u :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by linarith)
    have h2 : (|C| + 1) * Real.log u ≤ (|C| + 1) * Real.log u ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  linarith

lemma loglog_sqrt_ge {X : ℕ} (hX : 3 ≤ X) :
    uX X - Real.log 2 ≤ Real.log (Real.log ((Nat.sqrt X : ℝ) + 1)) := by
  have hX3 : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlt : (X : ℝ) < ((Nat.sqrt X : ℝ) + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt X
    have h' : (X : ℝ) < ((Nat.sqrt X + 1 : ℕ) : ℝ) * ((Nat.sqrt X + 1 : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h'; nlinarith
  have h1 : Real.log X < 2 * Real.log ((Nat.sqrt X : ℝ) + 1) := by
    have := Real.log_lt_log (by linarith) hlt
    rw [Real.log_pow] at this; push_cast at this; linarith
  have h2 : Real.log X / 2 ≤ Real.log ((Nat.sqrt X : ℝ) + 1) := by linarith
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_div hlX.ne' (by norm_num)] at h3
  unfold uX; linarith

lemma log_65_lt_5 : Real.log 65 < 5 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have he := Real.exp_one_gt_d9
  calc (65 : ℝ) < 2.7 ^ 5 := by norm_num
    _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5

/-- `log log (t₁ + 1) ≤ log 65 + 16 (log Y)² + 6 log Y`. -/
lemma loglog_t1_le {Y : ℕ} (hY : 2 ≤ Y) :
    Real.log (Real.log ((t1par Y : ℝ) + 1)) ≤
      Real.log 65 + 16 * Real.log Y ^ 2 + 6 * Real.log Y := by
  have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
  have hLY : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hL1ge := L1par_ge hY
  have hL1 : 1 ≤ L1par Y := by nlinarith
  have hexp1 := Real.add_one_le_exp (L1par Y)
  have ht1 : (t1par Y : ℝ) < Real.exp (L1par Y) + 1 :=
    Nat.ceil_lt_add_one (Real.exp_pos _).le
  have he := Real.exp_one_gt_d9
  have hstep : (t1par Y : ℝ) + 1 ≤ Real.exp (L1par Y + 1) := by
    rw [Real.exp_add]; nlinarith
  have hlog1 : Real.log ((t1par Y : ℝ) + 1) ≤ L1par Y + 1 := by
    have := Real.log_le_log (by positivity) hstep
    rwa [Real.log_exp] at this
  have hpos : 0 < Real.log ((t1par Y : ℝ) + 1) := Real.log_pos (by
    have : (0 : ℝ) ≤ t1par Y := Nat.cast_nonneg _
    have : (4 : ℝ) ≤ t1par Y := by exact_mod_cast four_le_t1par hY
    linarith)
  have hYJ1 : 1 ≤ (Y : ℝ) ^ (2 * Jpar Y) := one_le_pow₀ hY1
  have hL1eq : L1par Y = 64 * (Y : ℝ) ^ (2 * Jpar Y) := by
    unfold L1par; rw [pow_mul]; ring
  have hle65 : L1par Y + 1 ≤ 65 * (Y : ℝ) ^ (2 * Jpar Y) := by rw [hL1eq]; linarith
  have h2 := Real.log_le_log hpos (hlog1.trans hle65)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
  have hJ := Jpar_le (by omega : 1 ≤ Y)
  push_cast at h2
  have := mul_le_mul_of_nonneg_right hJ hLY
  linarith

/-- **Step 1, conclusion.** For every `η ∈ (0, 1]`, eventually
`A_a ≥ (κ - η) · u / log u` for every odd `a`. -/
theorem recipA_lower (hM : MertensThird) (hSW : SiegelWalfisz) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ a : ℕ, Odd a →
      (kappa - η) * (uX X / Real.log (uX X)) ≤ recipA X a := by
  set η1 := η / 8 with hη1def
  have hη1 : 0 < η1 := by positivity
  have hη1ne : η1 ≠ 0 := hη1.ne'
  have hY := theta_lower_Y hM hSW hη1
  have hu : ∀ᶠ u : ℝ in atTop,
      (∀ a : ℕ, Odd a → ∀ t : ℕ, t1par (Yof u) ≤ t →
        (kappa - 3 * η1) / Real.log (Yof u) * t ≤ thetaSieve (Yof u) a t) ∧
      3 ≤ Yof u ∧
      2 * Real.log (Real.log u) ≤ η1 * Real.log u ∧
      (16 * 4 + 6 * 2) * Real.log u ^ 2 ≤ (η1 / 2) * u ∧
      (2 / η1) * (Real.log 65 + Real.log 2 + 1) ≤ u ∧
      (1 / η1) * Real.log u ≤ u ∧
      Real.exp 1 ≤ Real.log u ∧ 0 < u := by
    have hlog_ev : ∀ᶠ u : ℝ in atTop, 2 * Real.log (Real.log u) ≤ η1 * Real.log u := by
      have := Real.tendsto_log_atTop.eventually (ev_log_le (2 / η1))
      filter_upwards [this] with u hu'
      have : 2 / η1 * Real.log (Real.log u) * η1 ≤ Real.log u * η1 :=
        mul_le_mul_of_nonneg_right hu' hη1.le
      have e : 2 / η1 * Real.log (Real.log u) * η1 = 2 * Real.log (Real.log u) := by
        field_simp
      linarith
    have hsq := ev_log_sq_le ((16 * 4 + 6 * 2) / (η1 / 2))
    filter_upwards [tendsto_Yof.eventually hY, tendsto_Yof.eventually_ge_atTop 3, hlog_ev, hsq,
      eventually_ge_atTop ((2 / η1) * (Real.log 65 + Real.log 2 + 1)), ev_log_le (1 / η1),
      Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1), eventually_gt_atTop 0]
      with u h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨h1, h2, h3, ?_, h5, h6, h7, h8⟩
    have : (16 * 4 + 6 * 2) / (η1 / 2) * Real.log u ^ 2 * (η1 / 2) ≤ u * (η1 / 2) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have e : (16 * 4 + 6 * 2) / (η1 / 2) * Real.log u ^ 2 * (η1 / 2) =
        (16 * 4 + 6 * 2) * Real.log u ^ 2 := by field_simp
    linarith
  filter_upwards [tendsto_uX.eventually hu, eventually_ge_atTop 3] with X hX hX3 a ha
  obtain ⟨hθ, hY3, hll, hsq, hbig, hlogle, hle, hu0⟩ := hX
  set u := uX X with hudef
  set Y := Yof u with hYdef
  have he1 : (1 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hlu : 1 < Real.log u := lt_of_lt_of_le he1 hle
  have hlu0 : 0 < Real.log u := by linarith
  have hrpos : 0 < u / Real.log u := div_pos hu0 (by linarith)
  -- trivial case
  by_cases hk : kappa - 3 * η1 < 0
  · have : kappa - η < 0 := by linarith
    have : (kappa - η) * (u / Real.log u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this.le hrpos.le
    exact this.trans (sum_nonneg fun p _ => by positivity)
  push_neg at hk
  have hY3r : (3 : ℝ) ≤ Y := by exact_mod_cast hY3
  have hLY : 1 < Real.log Y := log_gt_one_of_three_le hY3r
  -- `log Y ≤ (1 + η1) log u`
  have hYle : (Y : ℝ) ≤ u * Real.log u ^ 2 := Nat.floor_le (by positivity)
  have hLYle : Real.log Y ≤ (1 + η1) * Real.log u := by
    have := Real.log_le_log (by linarith) hYle
    rw [Real.log_mul hu0.ne' (by positivity), Real.log_pow] at this
    push_cast at this
    linarith
  -- `log log (t₁+1) ≤ η1 u - log 2`
  have hη1le : η1 ≤ 1 ∨ 1 < η1 := le_or_gt η1 1
  have hLY2 : Real.log Y ≤ 2 * Real.log u ∨ 1 < η1 := by
    rcases hη1le with h | h
    · left
      have := mul_le_mul_of_nonneg_right h (show 0 ≤ Real.log u by linarith)
      linarith
    · right; exact h
  have hV := loglog_sqrt_ge hX3
  have ht1 := loglog_t1_le (Y := Y) (by omega)
  have h65 := log_65_lt_5
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- in the regime `η1 > 1` the claimed bound is trivial
  rcases hLY2 with hLY2 | hη1big
  swap
  · have : kappa - η < 0 := by linarith [kappa_le_half]
    have : (kappa - η) * (u / Real.log u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this.le hrpos.le
    exact this.trans (sum_nonneg fun p _ => by positivity)
  have hgap : (1 - η1) * u ≤
      Real.log (Real.log ((Nat.sqrt X : ℝ) + 1)) - Real.log (Real.log ((t1par Y : ℝ) + 1)) := by
    have : 16 * Real.log Y ^ 2 + 6 * Real.log Y ≤ (16 * 4 + 6 * 2) * Real.log u ^ 2 := by
      have h1 : Real.log Y ^ 2 ≤ (2 * Real.log u) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hLY2 2
      have h2 : Real.log u ≤ Real.log u ^ 2 := by
        have := mul_le_mul_of_nonneg_left hlu.le hlu0.le
        rw [sq]; linarith
      have e : (2 * Real.log u) ^ 2 = 4 * Real.log u ^ 2 := by ring
      linarith [sq_nonneg (Real.log u)]
    have : (2 / η1) * (Real.log 65 + Real.log 2 + 1) * η1 ≤ u * η1 :=
      mul_le_mul_of_nonneg_right hbig hη1.le
    have e : (2 / η1) * (Real.log 65 + Real.log 2 + 1) * η1 = 2 * (Real.log 65 + Real.log 2 + 1) := by
      field_simp
    linarith
  -- `t₁ ≤ √X`
  have hη1small : η1 < 1 := by
    by_contra h; push_neg at h
    linarith [kappa_le_half]
  have htV : t1par Y ≤ Nat.sqrt X := by
    by_contra h; push_neg at h
    have h1 : (Nat.sqrt X : ℝ) + 1 ≤ (t1par Y : ℝ) + 1 := by
      have : (Nat.sqrt X : ℝ) ≤ t1par Y := by exact_mod_cast h.le
      linarith
    have h0 : 0 < Real.log ((Nat.sqrt X : ℝ) + 1) := by
      have : (0 : ℝ) ≤ Nat.sqrt X := Nat.cast_nonneg _
      have hs : 1 ≤ Nat.sqrt X := Nat.le_sqrt.2 (by omega)
      have : (1 : ℝ) ≤ Nat.sqrt X := by exact_mod_cast hs
      exact Real.log_pos (by linarith)
    have := Real.log_le_log h0 (Real.log_le_log (by positivity) h1)
    have : 0 < (1 - η1) * u := mul_pos (by linarith) hu0
    linarith
  -- partial summation
  set κ' := (kappa - 3 * η1) / Real.log Y with hκ'
  have hκ'0 : 0 ≤ κ' := div_nonneg hk (by linarith)
  have hsum := recip_sum_lower Y a (t1par Y) (Nat.sqrt X) (four_le_t1par (by omega)) htV κ' hκ'0
    (fun n hn => hθ a ha n (mem_Icc.1 hn).1)
  have hrecip : recipA X a = ∑ p ∈ Ioc (t1par Y) (Nat.sqrt X) with
      p.Prime ∧ p ≡ a [MOD 8] ∧ Sieved Y p, (1 / (p : ℝ)) := rfl
  rw [hrecip]
  refine le_trans ?_ hsum
  -- algebra
  have hκ'ge : (kappa - 3 * η1) / ((1 + η1) * Real.log u) ≤ κ' := by
    rw [hκ']
    exact div_le_div_of_nonneg_left hk (by linarith) hLYle
  have h1 : κ' * ((1 - η1) * u) ≤ κ' * (Real.log (Real.log ((Nat.sqrt X : ℝ) + 1)) -
      Real.log (Real.log ((t1par Y : ℝ) + 1))) := mul_le_mul_of_nonneg_left hgap hκ'0
  have h2 : (kappa - 3 * η1) / ((1 + η1) * Real.log u) * ((1 - η1) * u) ≤ κ' * ((1 - η1) * u) :=
    mul_le_mul_of_nonneg_right hκ'ge (mul_nonneg (by linarith) hu0.le)
  have h3 : (kappa - 3 * η1) * (1 - 2 * η1) * (u / Real.log u) ≤
      (kappa - 3 * η1) / ((1 + η1) * Real.log u) * ((1 - η1) * u) := by
    have e : (kappa - 3 * η1) / ((1 + η1) * Real.log u) * ((1 - η1) * u)
        = (kappa - 3 * η1) * ((1 - η1) / (1 + η1)) * (u / Real.log u) := by
      have h1 : (1 + η1) ≠ 0 := by linarith
      have h2 : Real.log u ≠ 0 := by linarith
      field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_right _ hrpos.le
    apply mul_le_mul_of_nonneg_left _ hk
    rw [le_div_iff₀ (by linarith)]
    linarith [sq_nonneg η1]
  have h4 : 1 ≤ η1 * (u / Real.log u) := by
    rw [mul_div_assoc', le_div_iff₀ hlu0]
    have : (1 / η1) * Real.log u * η1 ≤ u * η1 := mul_le_mul_of_nonneg_right hlogle hη1.le
    have e : (1 / η1) * Real.log u * η1 = Real.log u := by field_simp
    linarith
  have hkh := kappa_le_half
  have h5 : (kappa - η) * (u / Real.log u) ≤
      (kappa - 3 * η1) * (1 - 2 * η1) * (u / Real.log u) - η1 * (u / Real.log u) := by
    have e : (kappa - 3 * η1) * (1 - 2 * η1) * (u / Real.log u) - η1 * (u / Real.log u)
        = ((kappa - 3 * η1) * (1 - 2 * η1) - η1) * (u / Real.log u) := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ hrpos.le
    have h1 := mul_le_mul_of_nonneg_right hkh hη1.le
    linarith [sq_nonneg η1]
  linarith

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad
