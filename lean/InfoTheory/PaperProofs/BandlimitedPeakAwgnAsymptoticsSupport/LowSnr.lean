import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Waveform
import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.FastTransition

/-! # Achievability of the `ρ^{3/2}` law: choice of parameters -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory Filter Set
open scoped Topology ENNReal

/-- Integers near `1 / s` and `ℓ / s ^ 5`. -/
lemma exists_ints {s ℓ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hℓ : 0 < ℓ) (hsℓ : s ≤ ℓ / 2) :
    ∃ N L : ℕ, 0 < N ∧ 0 < L ∧ 1 ≤ (N : ℝ) * s ∧ (N : ℝ) * s ≤ 2 ∧ (L : ℝ) * s ^ 5 ≤ ℓ ∧
      1 / (L : ℝ) ≤ s ^ 5 / ℓ * (1 + 2 * (s ^ 5 / ℓ)) ∧ 1 / (L : ℝ) ≤ 2 * (s ^ 5 / ℓ) := by
  set q := s ^ 5 / ℓ with hq
  have hq0 : 0 < q := by positivity
  have hs5 : s ^ 5 ≤ s := by
    calc s ^ 5 ≤ s ^ 1 := pow_le_pow_of_le_one hs0.le hs1 (by norm_num)
      _ = s := pow_one s
  have hq2 : q ≤ 1 / 2 := by rw [hq, div_le_iff₀ hℓ]; linarith
  have h1q : 2 ≤ 1 / q := by rw [le_div_iff₀ hq0]; linarith
  have hN1 := Nat.le_ceil (1 / s)
  have hN2 := (Nat.ceil_lt_add_one (show 0 ≤ 1 / s by positivity)).le
  have hL1 := Nat.floor_le (show 0 ≤ 1 / q by positivity)
  have hL2 := (Nat.lt_floor_add_one (1 / q)).le
  set N := ⌈1 / s⌉₊
  set L := ⌊1 / q⌋₊
  have hNp : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN1
  have hLp : (0 : ℝ) < L := by linarith
  have hLq : 1 - q ≤ L * q := by
    have h3 : 1 / q * q ≤ ((L : ℝ) + 1) * q := by gcongr
    rw [div_mul_cancel₀ _ hq0.ne'] at h3; linarith
  refine ⟨N, L, by exact_mod_cast hNp, by exact_mod_cast hLp, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [div_le_iff₀ hs0] at hN1
  · have h3 : (N : ℝ) * s ≤ (1 / s + 1) * s := by gcongr
    have h4 : (1 / s + 1) * s = 1 + s := by field_simp
    linarith
  · rw [le_div_iff₀ hq0, hq, mul_div_assoc', div_le_iff₀ hℓ] at hL1; linarith
  · rw [div_le_iff₀ hLp]
    have h3 : (1 - q) * (1 + 2 * q) ≤ L * q * (1 + 2 * q) := by gcongr
    nlinarith
  · rw [div_le_iff₀ hLp]; nlinarith

lemma block_balance {σ X n N Z u : ℝ} (h1 : 0 ≤ n * (X - (σ / 2 - Z + u))) (h2 : σ * N = n * u)
    (h3 : 0 ≤ X * (2 * N)) : (σ / 2 - X) * (n + 2 * N) ≤ n * Z := by
  have e : n * Z - (σ / 2 - X) * (n + 2 * N)
      = n * (X - (σ / 2 - Z + u)) + X * (2 * N) + (n * u - σ * N) := by ring
  rw [h2, sub_self, add_zero] at e
  linarith

set_option maxHeartbeats 4000000 in
/-- The parameter estimate behind achievability. -/
lemma parameters {ℓ d c Kt C : ℝ} (hℓ : 0 < ℓ) (hd : ℓ ^ 2 = 3 * d / 2) (hc : 0 ≤ c) (hKt : 0 < Kt)
    (hC : 0 < C) : ∃ A s₀ : ℝ, 0 < A ∧ 0 < s₀ ∧ ∀ s, 0 < s → s ≤ s₀ → ∃ N L : ℕ, 0 < N ∧ 0 < L ∧
      ovr L (N ^ 2) Kt ≤ 1 ∧ s ^ 10 * (N ^ 2 * L : ℕ) ≤ 1 ∧
      (s ^ 10 / 2 - (ℓ / 3 + A * s) * s ^ 15) * (blk L (N ^ 2) N : ℕ)
        ≤ s ^ 10 * (N ^ 2 * L : ℕ) / 2 * (1 - 4 * ovr L (N ^ 2) Kt) - s ^ 10 * (N ^ 2 : ℕ) * d / 4
          - (s ^ 10) ^ 2 / 4 * ((N ^ 2 * L : ℕ) * ((2 * L ^ 2 + 1) / (3 * L) + 2 * c
            + (N ^ 2 : ℕ) * c ^ 2 / L)) - (1 + C0) * (s ^ 10 * (N ^ 2 * L : ℕ)) ^ 3
          - 2 * (s ^ 10 * (N ^ 2 * L : ℕ)) * (4 * C / (1 + N) ^ 8) := by
  have hC0 := C0_pos
  have hd0 : 0 < d := by nlinarith [sq_pos_of_pos hℓ]
  set c₁ := 262144 * Kt / ℓ ^ 8 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set A := 2 * c₁ + d / (2 * ℓ ^ 2) + 1 / 12 + c / 2 + c ^ 2 + 16 * ℓ ^ 2 * (1 + C0) + 8 * C + 2 / ℓ
    with hA
  refine ⟨A, min (min 1 (ℓ / 2)) (min (1 / c₁) (1 / (4 * ℓ))), by positivity, by positivity,
    fun s hs0 hs => ?_⟩
  have hs1 : s ≤ 1 := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : s ≤ ℓ / 2 := hs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hs3 : s ≤ 1 / c₁ := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs4 : s ≤ 1 / (4 * ℓ) := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N, L, hN, hL, hN1, hN2, hL1, hy1, hy2⟩ := exists_ints hs0 hs1 hℓ hs2
  have hpow : ∀ {i j : ℕ}, i ≤ j → s ^ j ≤ s ^ i := fun h => pow_le_pow_of_le_one hs0.le hs1 h
  have p38 : s ^ 38 ≤ s ^ 1 := hpow (by norm_num)
  have p3 : s ^ 3 ≤ s ^ 1 := hpow (by norm_num)
  have p48 : s ^ 48 ≤ s ^ 16 := hpow (by norm_num)
  have p20 : s ^ 20 ≤ s ^ 16 := hpow (by norm_num)
  have p18 : s ^ 18 ≤ s ^ 16 := hpow (by norm_num)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hN0 : (0 : ℝ) < N := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  set y := 1 / (L : ℝ) with hy
  have hy0 : 0 < y := by positivity
  have hyL : y * L = 1 := by rw [hy]; field_simp
  have hyle : y ≤ 1 := by rw [hy, div_le_one hL0]; exact hLr
  -- overshoot
  have he : ovr L (N ^ 2) Kt ≤ c₁ * s ^ 38 := by
    have e1 : ovr L (N ^ 2) Kt = (N : ℝ) ^ 2 * (Kt * (2 * y) ^ 8) := by
      unfold ovr; rw [hy]; push_cast; ring
    have h1 : s ^ 2 * ovr L (N ^ 2) Kt ≤ s ^ 2 * (c₁ * s ^ 38) := by
      calc s ^ 2 * ovr L (N ^ 2) Kt = ((N : ℝ) * s) ^ 2 * (Kt * (2 * y) ^ 8) := by rw [e1]; ring
        _ ≤ 2 ^ 2 * (Kt * (2 * (2 * (s ^ 5 / ℓ))) ^ 8) := by gcongr
        _ = _ := by rw [hc₁]; ring
    exact le_of_mul_le_mul_left h1 (by positivity)
  have he0 : 0 ≤ ovr L (N ^ 2) Kt := by unfold ovr; positivity
  have hen : ovr L (N ^ 2) Kt ≤ 1 := by
    refine he.trans ?_
    calc c₁ * s ^ 38 ≤ c₁ * s ^ 1 := by gcongr
      _ ≤ c₁ * (1 / c₁) := by rw [pow_one]; gcongr
      _ = 1 := by field_simp
  -- block length
  have hNL : s ^ 7 * ((N : ℝ) ^ 2 * L) ≤ 4 * ℓ := by
    calc s ^ 7 * ((N : ℝ) ^ 2 * L) = ((N : ℝ) * s) ^ 2 * (L * s ^ 5) := by ring
      _ ≤ 2 ^ 2 * ℓ := by gcongr
      _ = _ := by ring
  have hE : s ^ 10 * ((N : ℝ) ^ 2 * L) ≤ 1 := by
    calc s ^ 10 * ((N : ℝ) ^ 2 * L) = s ^ 3 * (s ^ 7 * ((N : ℝ) ^ 2 * L)) := by ring
      _ ≤ s ^ 1 * (4 * ℓ) := by gcongr
      _ ≤ 1 / (4 * ℓ) * (4 * ℓ) := by rw [pow_one]; gcongr
      _ = 1 := by field_simp
  refine ⟨N, L, hN, hL, hen, by push_cast; exact hE, ?_⟩
  set e := ovr L (N ^ 2) Kt with hedef
  have t1 : 2 * s ^ 10 * e ≤ 2 * c₁ * s ^ 16 := by
    calc 2 * s ^ 10 * e ≤ 2 * s ^ 10 * (c₁ * s ^ 38) := by gcongr
      _ = 2 * c₁ * s ^ 48 := by ring
      _ ≤ _ := by gcongr
  have t2 : s ^ 10 * d * y / 4 ≤ d / (4 * ℓ) * s ^ 15 + d / (2 * ℓ ^ 2) * s ^ 16 := by
    calc s ^ 10 * d * y / 4 ≤ s ^ 10 * d * (s ^ 5 / ℓ * (1 + 2 * (s ^ 5 / ℓ))) / 4 := by gcongr
      _ = d / (4 * ℓ) * s ^ 15 + d / (2 * ℓ ^ 2) * s ^ 20 := by field_simp; ring
      _ ≤ _ := by gcongr
  have t3 : s ^ 20 * L / 6 ≤ ℓ / 6 * s ^ 15 := by
    calc s ^ 20 * L / 6 = s ^ 15 * (L * s ^ 5) / 6 := by ring
      _ ≤ s ^ 15 * ℓ / 6 := by gcongr
      _ = _ := by ring
  have t4 : s ^ 20 * y / 12 ≤ 1 / 12 * s ^ 16 := by
    calc s ^ 20 * y / 12 ≤ s ^ 16 * 1 / 12 := by gcongr
      _ = _ := by ring
  have t5 : s ^ 20 * c / 2 ≤ c / 2 * s ^ 16 := by
    calc s ^ 20 * c / 2 ≤ s ^ 16 * c / 2 := by gcongr
      _ = _ := by ring
  have t6 : s ^ 20 * ((N : ℝ) ^ 2 * c ^ 2 * y) / 4 ≤ c ^ 2 * s ^ 16 := by
    calc s ^ 20 * ((N : ℝ) ^ 2 * c ^ 2 * y) / 4 = s ^ 18 * (((N : ℝ) * s) ^ 2 * c ^ 2 * y) / 4 := by
          ring
      _ ≤ s ^ 16 * (2 ^ 2 * c ^ 2 * 1) / 4 := by gcongr
      _ = _ := by ring
  have t7 : (1 + C0) * (s ^ 30 * ((N : ℝ) ^ 2 * L) ^ 2) ≤ 16 * ℓ ^ 2 * (1 + C0) * s ^ 16 := by
    calc (1 + C0) * (s ^ 30 * ((N : ℝ) ^ 2 * L) ^ 2)
        = (1 + C0) * (s ^ 16 * (s ^ 7 * ((N : ℝ) ^ 2 * L)) ^ 2) := by ring
      _ ≤ (1 + C0) * (s ^ 16 * (4 * ℓ) ^ 2) := by gcongr
      _ = _ := by ring
  have t8 : 2 * s ^ 10 * (4 * C / (1 + (N : ℝ)) ^ 8) ≤ 8 * C * s ^ 16 := by
    have h1 : 1 / (1 + (N : ℝ)) ^ 8 ≤ s ^ 8 := by
      rw [div_le_iff₀ (by positivity), ← mul_pow]
      exact one_le_pow₀ (by nlinarith)
    calc 2 * s ^ 10 * (4 * C / (1 + (N : ℝ)) ^ 8) = 8 * C * s ^ 10 * (1 / (1 + (N : ℝ)) ^ 8) := by
          ring
      _ ≤ 8 * C * s ^ 10 * s ^ 8 := by gcongr
      _ = 8 * C * s ^ 18 := by ring
      _ ≤ _ := by gcongr
  have t9 : s ^ 10 * y * (1 / N) ≤ 2 / ℓ * s ^ 16 := by
    have h1 : 1 / (N : ℝ) ≤ s := by rw [div_le_iff₀ hN0]; linarith
    calc s ^ 10 * y * (1 / N) ≤ s ^ 10 * (2 * (s ^ 5 / ℓ)) * s := by gcongr
      _ = _ := by ring
  set n : ℝ := (N : ℝ) ^ 2 * L with hn
  have hn0 : 0 < n := by positivity
  set Z := s ^ 10 / 2 * (1 - 4 * e) - s ^ 10 * d * y / 4
    - (s ^ 20 * L / 6 + s ^ 20 * y / 12 + s ^ 20 * c / 2 + s ^ 20 * ((N : ℝ) ^ 2 * c ^ 2 * y) / 4)
    - (1 + C0) * (s ^ 30 * n ^ 2) - 2 * s ^ 10 * (4 * C / (1 + (N : ℝ)) ^ 8) with hZ
  have hℓ3 : d / (4 * ℓ) + ℓ / 6 = ℓ / 3 := by
    have : d = 2 * ℓ ^ 2 / 3 := by linarith
    rw [this]; field_simp; ring
  have hsum : s ^ 10 / 2 - Z + s ^ 10 * y * (1 / N) ≤ (ℓ / 3 + A * s) * s ^ 15 := by
    have h1 : (ℓ / 3 + A * s) * s ^ 15
        = d / (4 * ℓ) * s ^ 15 + ℓ / 6 * s ^ 15 + A * s ^ 16 := by rw [← hℓ3]; ring
    have h2 : A * s ^ 16 = 2 * c₁ * s ^ 16 + d / (2 * ℓ ^ 2) * s ^ 16 + 1 / 12 * s ^ 16
        + c / 2 * s ^ 16 + c ^ 2 * s ^ 16 + 16 * ℓ ^ 2 * (1 + C0) * s ^ 16 + 8 * C * s ^ 16
        + 2 / ℓ * s ^ 16 := by rw [hA]; ring
    rw [h1, h2, hZ]; linarith
  have hR : s ^ 10 * ((N ^ 2 * L : ℕ) : ℝ) / 2 * (1 - 4 * e) - s ^ 10 * ((N ^ 2 : ℕ) : ℝ) * d / 4
          - (s ^ 10) ^ 2 / 4 * (((N ^ 2 * L : ℕ) : ℝ) * ((2 * L ^ 2 + 1) / (3 * L) + 2 * c
            + ((N ^ 2 : ℕ) : ℝ) * c ^ 2 / L)) - (1 + C0) * (s ^ 10 * ((N ^ 2 * L : ℕ) : ℝ)) ^ 3
          - 2 * (s ^ 10 * ((N ^ 2 * L : ℕ) : ℝ)) * (4 * C / (1 + N) ^ 8) = n * Z := by
    push_cast
    rw [hZ, hn, hy]
    field_simp
    ring
  rw [hR]
  have hB : ((blk L (N ^ 2) N : ℕ) : ℝ) = n + 2 * N := by unfold blk; push_cast; rw [hn]
  have hNn : (N : ℝ) = n * (y * (1 / N)) := by
    rw [hn, hy]; field_simp
  rw [hB]
  have hX : 0 ≤ (ℓ / 3 + A * s) * s ^ 15 := by positivity
  have h1 : 0 ≤ n * ((ℓ / 3 + A * s) * s ^ 15 - (s ^ 10 / 2 - Z + s ^ 10 * y * (1 / N))) :=
    mul_nonneg hn0.le (by linarith)
  have h2 : s ^ 10 * (N : ℝ) = n * (s ^ 10 * y * (1 / N)) := by
    calc s ^ 10 * (N : ℝ) = s ^ 10 * (n * (y * (1 / N))) := by rw [← hNn]
      _ = _ := by ring
  have h3 : 0 ≤ (ℓ / 3 + A * s) * s ^ 15 * (2 * N) := by positivity
  exact block_balance h1 h2 h3

/-- **Achievability at low signal-to-noise ratio.** -/
theorem achievability_low_snr {η : ℝ} (hη : 0 < η) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {W : Sig → Ω → ℝ} {P : Measure Ω},
      IsWhiteNoise W P → ∀ {S : ℝ → Set ℝ} {ρ : ℝ}, (∀ T, MeasurableSet (S T)) →
      (∀ T, Icc 0 T ⊆ S T) → 0 < ρ → ρ ≤ ρ₀ →
      Achievable W P S ρ (ρ / 2 - (Real.sqrt (transitionCost / 6) + η) * ρ ^ (3 / 2 : ℝ)) := by
  have hD := transitionCost_pos
  set D := transitionCost with hDdef
  set τ := 6 * (η / 2) ^ 2 with hτ
  have hτ0 : 0 < τ := by positivity
  obtain ⟨g, κ, Kt, hκ0, hκ1, hKt, hg, hb, hlat, hl, hr⟩ := exists_code_transition hτ0
  obtain ⟨w, C, hw, hwB⟩ := exists_taper hκ0
  have h : IsPulse g (D + τ) Kt := ⟨hKt, hb, hlat, hl, hr⟩
  set ℓ := Real.sqrt (3 * (D + τ) / 2) with hℓ
  have hℓ0 : 0 < ℓ := Real.sqrt_pos.2 (by positivity)
  have hℓ2 : ℓ ^ 2 = 3 * (D + τ) / 2 := Real.sq_sqrt (by positivity)
  have hℓ3 : ℓ / 3 ≤ Real.sqrt (D / 6) + η / 2 := by
    have h1 := Real.sq_sqrt (show 0 ≤ D / 6 by positivity)
    have h2 := Real.sqrt_nonneg (D / 6)
    refine le_of_sq_le_sq ?_ (by positivity)
    have h3 : (ℓ / 3) ^ 2 = D / 6 + (η / 2) ^ 2 := by rw [div_pow, hℓ2, hτ]; ring
    rw [h3]
    nlinarith [mul_nonneg h2 hη.le]
  obtain ⟨A, s₀, hA, hs₀, H⟩ := parameters (c := 3 * Kt * C8) hℓ0 hℓ2
    (by have := C8_nonneg; positivity) hKt hw.pos
  -- the rate is nonnegative for small signal-to-noise ratio
  set q := Real.sqrt (D / 6) + η with hq
  have hq0 : 0 < q := by positivity
  set s₁ := min s₀ (min (η / (4 * A)) (min 1 (1 / (2 * q)))) with hs₁
  have hs₁0 : 0 < s₁ := by positivity
  refine ⟨s₁ ^ 10, by positivity, ?_⟩
  intro Ω _ W P hW S ρ hS hTS hρ hρ1
  set s := ρ ^ (1 / 10 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hρ _
  have hs10 : s ^ 10 = ρ := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; norm_num
  have hs15 : s ^ 15 = ρ ^ (3 / 2 : ℝ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; norm_num
  have hss : s ≤ s₁ := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) hs₁0.le ?_
    rw [hs10]; exact hρ1
  have hsA : A * s ≤ η / 4 := by
    have h1 : s ≤ η / (4 * A) := hss.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc A * s ≤ A * (η / (4 * A)) := by gcongr
      _ = η / 4 := by field_simp
  have hs1 : s ≤ 1 :=
    hss.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsq : s ≤ 1 / (2 * q) :=
    hss.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨N, L, hN, hL, hov, hE, hpar⟩ := H s hs0 (hss.trans (min_le_left _ _))
  rw [← hs15, ← hs10]
  have hρ' : 0 < s ^ 10 := by positivity
  have hinfo := letter_info h (by positivity) hL (Nat.pow_pos hN) hov hρ' hE
  refine achievable_of_block hW hS hTS h hw hκ0.le hκ1.le hg hwB (G := N) hL
    (Nat.pow_pos (n := 2) hN) hρ' ?_ ?_
  · have h1 : q * s ^ 15 ≤ s ^ 10 / 2 := by
      calc q * s ^ 15 = s ^ 10 * (q * s ^ 5) := by ring
        _ ≤ s ^ 10 * (q * s ^ 1) := by
            have h5 : s ^ 5 ≤ s ^ 1 := pow_le_pow_of_le_one hs0.le hs1 (by norm_num)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hq0.le) hρ'.le
        _ ≤ s ^ 10 * (q * (1 / (2 * q))) := by rw [pow_one]; gcongr
        _ = _ := by field_simp
    linarith
  · have hblk : (0 : ℝ) < (blk L (N ^ 2) N : ℕ) := by
      have : 0 < blk L (N ^ 2) N := by unfold blk; omega
      exact_mod_cast this
    have h1 : s ^ 10 / 2 - q * s ^ 15 < s ^ 10 / 2 - (ℓ / 3 + A * s) * s ^ 15 := by
      have h2 : ℓ / 3 + A * s < q := by rw [hq]; linarith
      have := mul_lt_mul_of_pos_right h2 (show 0 < s ^ 15 by positivity)
      linarith
    have h3 := mul_lt_mul_of_pos_right h1 hblk
    linarith

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
