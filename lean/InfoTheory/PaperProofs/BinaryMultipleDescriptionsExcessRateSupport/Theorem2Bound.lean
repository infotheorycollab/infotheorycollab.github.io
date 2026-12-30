import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Theorem2Code

/-!
# Theorem 2, upper bound: Steps 1 and 4 for one code

`code_bound2`: for a code with `d̄₀ ≤ d' ∈ (0,1/2)`, `A_{d'} ≥ A_d/2`, and any
`σ' ∈ (0, 1/4]` with `σ' ≥ ρ₁ + ρ₂ - 1 + h(d')`,
`2D_*(d') - (d̄₁ + d̄₂) ≤ √σ' (√(ln 2 · E*) + c₁)`, where, with `δ = √σ'`,
`E* = (κ + ε + c₂ √δ)(2 + ln(1/δ)) + 4K₂ + 1`, `c₂ = (4 + 48/(A_d b₀))/γ²` and
`c₁ = 1/2 + ln 2/(2 A_d b₀) + √(2 ln 2)`.  Step 1 (near-equilibrium, `M_eq + Z ≤ 8 √δ/(A_d b₀)`)
uses the master inequality with `E_L ≤ T_L`; Step 4 inserts the sharper `E_L ≤ E*` of
`Eterm_thr`.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real Finset

/-- `c₁ = 1/2 + ln 2/(2 A_d b₀) + √(2 ln 2)`. -/
noncomputable def c1c (d : ℝ) : ℝ :=
  1 / 2 + Real.log 2 / (2 * Ad d * b0C) + Real.sqrt (2 * Real.log 2)

/-- `c₂ = (4 + 48/(A_d b₀))/γ²`. -/
noncomputable def c2c (d γ : ℝ) : ℝ := (4 + 48 / (Ad d * b0C)) / γ ^ 2

/-- `E*(δ) = (κ + ε + c₂ √δ)(2 + ln(1/δ)) + 4K₂ + 1`. -/
noncomputable def Estar (d ε γ δ : ℝ) : ℝ :=
  (kappaC + ε + c2c d γ * Real.sqrt δ) * (2 + Real.log (1 / δ)) + 4 * K2c γ + 1

/-- The code-level bound `Φ(σ') = √σ' (√(ln 2 · E*(√σ')) + c₁)`. -/
noncomputable def Phi2 (d ε γ σ : ℝ) : ℝ :=
  Real.sqrt σ * (Real.sqrt (Real.log 2 * Estar d ε γ (Real.sqrt σ)) + c1c d)

lemma K2c_pos {γ : ℝ} (hγ : 0 < γ) : 0 < K2c γ := by unfold K2c; positivity

lemma b0C_le_half : b0C ≤ 1 / 2 := by
  unfold b0C qC; linarith [kC_pos]

lemma c1c_pos {d : ℝ} (hd : d < 1 / 2) : 0 < c1c d := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAd : 0 < Ad d := by unfold Ad; linarith
  unfold c1c
  have := div_pos hl2 (mul_pos (mul_pos two_pos hAd) b0C_pos)
  have := Real.sqrt_nonneg (2 * Real.log 2)
  linarith

lemma Phi2_nonneg {d : ℝ} (hd : d < 1 / 2) (ε γ σ : ℝ) : 0 ≤ Phi2 d ε γ σ :=
  mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (c1c_pos hd).le)

/-- **Theorem 2, upper bound, for one code** (Steps 1–4). -/
theorem code_bound2 (hC : LowerEnvelopeAttained) {n K1 K2 : ℕ} (C : MDCode n K1 K2) (hn : 0 < n)
    (d d' : ℝ) (hd1 : d < 1 / 2) (hd'0 : 0 < d') (hd'1 : d' < 1 / 2)
    (hA : Ad d ≤ 2 * Ad d') (hdist : C.dist0 ≤ d') (ε γ : ℝ) (hε : 0 < ε) (hγ0 : 0 < γ)
    (hγ : CellBound ε γ) (σ' : ℝ) (hσ0 : 0 < σ') (hσ1 : σ' ≤ 1 / 4)
    (hσc : Real.logb 2 K1 / n + Real.logb 2 K2 / n - 1 + InfoTheory.binaryEntropy d' ≤ σ') :
    2 * d' + Ad d' * sC - (C.dist1 + C.dist2) ≤ Phi2 d ε γ σ' := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have hAd : 0 < Ad d := by unfold Ad; linarith
  have hAd' : 0 < Ad d' := by unfold Ad; linarith
  have hAd'1 : Ad d' ≤ 1 := by unfold Ad; linarith
  have hb0 := b0C_pos
  have hb0h := b0C_le_half
  have hk := kappaC_pos
  have hK2 := K2c_pos hγ0
  have hPhi0 := Phi2_nonneg hd1 ε γ σ'
  unfold Phi2
  set δ := Real.sqrt σ' with hδ
  have hδ0 : 0 < δ := Real.sqrt_pos.mpr hσ0
  have hδsq : δ ^ 2 = σ' := Real.sq_sqrt hσ0.le
  have hδh : δ ≤ 1 / 2 := by
    have : Real.sqrt σ' ≤ Real.sqrt ((1 / 2) ^ 2) := Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hδ1 : δ < 1 := by linarith
  set ℓ := Real.log (1 / δ) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hℓδ : ℓ ≤ 1 / δ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / δ by positivity); linarith
  set rδ := Real.sqrt δ with hrδ
  have hrδ0 : 0 ≤ rδ := Real.sqrt_nonneg _
  have hrδsq : rδ ^ 2 = δ := Real.sq_sqrt hδ0.le
  have hδr : δ ≤ rδ := by
    have : rδ ≤ 1 := by rw [hrδ, Real.sqrt_le_one]; linarith
    rw [← hrδsq, sq]; exact mul_le_of_le_one_right hrδ0 this
  -- the number of levels
  set L : ℕ := Nat.ceil (ℓ ^ 2 + ℓ) + 1 with hLdef
  have hL0 : 0 < L := by omega
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL0
  have hLc : ℓ ^ 2 + ℓ ≤ L := by
    rw [hLdef]; push_cast; have := Nat.le_ceil (ℓ ^ 2 + ℓ); linarith
  have hLa : ℓ ≤ L := by linarith [sq_nonneg ℓ]
  have hL2 : ℓ ^ 2 / L ≤ 1 := by rw [div_le_one hLR]; linarith
  obtain ⟨h0, hLδ, hpos, hanti, -⟩ := thr_facts δ hδ0 hδ1 L hL0
  obtain ⟨Q, hF⟩ := filt_exists hC L (thr δ L) C.PM C.PM_isLaw
  have hM := C.master Q hF hn d' hd'0 hd'1 h0 (fun j _ => hpos j) (fun j _ => hanti j)
    (fun j => (hpos j).le)
  rw [hLδ] at hM
  -- the budget
  obtain ⟨hω0, hz0, -, hωz⟩ := C.budget hn d' hd'0 hd'1.le hdist
  have hωN0 : 0 ≤ C.ωN := by
    have := mul_nonneg hω0 hl2.le; rwa [div_mul_cancel₀ _ hl2.ne'] at this
  have hzN0 : 0 ≤ C.zN d' := by
    have := mul_nonneg hz0 hl2.le; rwa [div_mul_cancel₀ _ hl2.ne'] at this
  have hωN : C.ωN ≤ Real.log 2 * δ ^ 2 := by
    have h : C.ωN / Real.log 2 ≤ σ' := by linarith
    rw [div_le_iff₀ hl2] at h; rw [hδsq]; linarith
  have hzN : C.zN d' ≤ Real.log 2 * δ ^ 2 := by
    have h : C.zN d' / Real.log 2 ≤ σ' := by linarith
    rw [div_le_iff₀ hl2] at h; rw [hδsq]; linarith
  have hE0 := C.Eterm_le Q hF hn h0 (fun j _ => hpos j) (fun j _ => hanti j)
    (fun j => (hpos j).le)
  have hTL := thr_sum_le δ hδ0 hδ1 L hL0 hLa
  have hE1 : C.Eterm Q L (thr δ L) ≤ 3 + ℓ := by unfold Tdel at hTL; linarith
  obtain ⟨hZ0, hZ1⟩ := C.Zterm_mem Q hF hn
  have hMe := C.Meq_nonneg Q hF
  set g2 := 2 * d' + Ad d' * sC - (C.dist1 + C.dist2) with hg2
  have hPhi0' : 0 ≤ δ * (Real.sqrt (Real.log 2 * Estar d ε γ δ) + c1c d) :=
    mul_nonneg hδ0.le (add_nonneg (Real.sqrt_nonneg _) (c1c_pos hd1).le)
  by_cases hg : g2 < 0
  · linarith
  push_neg at hg
  -- Step 1: near-equilibrium
  have hsqrt1 : Real.sqrt (C.ωN * (C.Eterm Q L (thr δ L) + C.Zterm Q L / δ)) ≤ 2 * rδ := by
    have h1 : C.Eterm Q L (thr δ L) + C.Zterm Q L / δ ≤ 3 + ℓ + 1 / δ := by
      have : C.Zterm Q L / δ ≤ 1 / δ := div_le_div_of_nonneg_right hZ1 hδ0.le
      linarith
    have h2 : 0 ≤ 3 + ℓ + 1 / δ := by positivity
    have h3 : δ ^ 2 * (3 + ℓ + 1 / δ) ≤ 7 / 2 * δ := by
      have e : δ ^ 2 * (3 + 2 / δ) = 3 * δ ^ 2 + 2 * δ := by
        first | (field_simp; done) | (field_simp; ring)
      have e2 : 1 / δ + 1 / δ = 2 / δ := by ring
      have : δ ^ 2 * (3 + ℓ + 1 / δ) ≤ δ ^ 2 * (3 + 2 / δ) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg δ)
      have hq : δ ^ 2 ≤ δ / 2 := by
        have := mul_le_mul_of_nonneg_left hδh hδ0.le
        rw [sq]; linarith
      linarith
    have hX : C.ωN * (C.Eterm Q L (thr δ L) + C.Zterm Q L / δ) ≤ (2 * rδ) ^ 2 := by
      calc C.ωN * (C.Eterm Q L (thr δ L) + C.Zterm Q L / δ)
          ≤ C.ωN * (3 + ℓ + 1 / δ) := mul_le_mul_of_nonneg_left h1 hωN0
        _ ≤ Real.log 2 * δ ^ 2 * (3 + ℓ + 1 / δ) := mul_le_mul_of_nonneg_right hωN h2
        _ = Real.log 2 * (δ ^ 2 * (3 + ℓ + 1 / δ)) := by ring
        _ ≤ Real.log 2 * (7 / 2 * δ) := mul_le_mul_of_nonneg_left h3 hl2.le
        _ ≤ 7 / 10 * (7 / 2 * δ) := mul_le_mul_of_nonneg_right hl2'.le (by positivity)
        _ ≤ (2 * rδ) ^ 2 := by rw [mul_pow, hrδsq]; linarith
    calc _ ≤ Real.sqrt ((2 * rδ) ^ 2) := Real.sqrt_le_sqrt hX
      _ = 2 * rδ := Real.sqrt_sq (by positivity)
  have hsqrt2 : Real.sqrt (2 * C.zN d') ≤ 6 / 5 * rδ := by
    have hX : 2 * C.zN d' ≤ (6 / 5 * rδ) ^ 2 := by
      rw [mul_pow, hrδsq]
      linarith [mul_le_mul_of_nonneg_right hl2'.le (sq_nonneg δ),
        mul_le_mul_of_nonneg_left hδh hδ0.le]
    calc _ ≤ Real.sqrt ((6 / 5 * rδ) ^ 2) := Real.sqrt_le_sqrt hX
      _ = 6 / 5 * rδ := Real.sqrt_sq (by positivity)
  have hAδ : Ad d' * δ / 2 ≤ rδ / 2 := by
    have : Ad d' * δ ≤ 1 * rδ := mul_le_mul hAd'1 hδr hδ0.le zero_le_one
    linarith
  have hS1 : C.Meq Q L + C.Zterm Q L ≤ 8 * rδ / (Ad d * b0C) := by
    have hMZ : 0 ≤ C.Meq Q L + C.Zterm Q L := by linarith
    have h1 : Ad d' * b0C * (C.Meq Q L + C.Zterm Q L) ≤ 37 / 10 * rδ := by
      have : Ad d' * b0C * C.Meq Q L ≤ Ad d' / 2 * C.Meq Q L :=
        mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hb0h hAd'.le]) hMe
      linarith
    have h2 : Ad d * b0C * (C.Meq Q L + C.Zterm Q L)
        ≤ 2 * (Ad d' * b0C * (C.Meq Q L + C.Zterm Q L)) := by
      have := mul_le_mul_of_nonneg_right hA (mul_nonneg hb0.le hMZ)
      linarith
    rw [le_div_iff₀ (mul_pos hAd hb0)]
    linarith
  -- Step 2–3: the sharper energy bound
  set aS := kappaC + ε + c2c d γ * rδ with haS
  have haS0 : 0 ≤ aS := by
    have : 0 ≤ c2c d γ * rδ := mul_nonneg (by unfold c2c; have := mul_pos hAd hb0; positivity)
      hrδ0
    linarith
  have ha : (4 * δ + 6 * C.Zterm Q L + 4 * C.Meq Q L) / γ ^ 2 ≤ c2c d γ * rδ := by
    unfold c2c
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [add_mul]
    have e : 48 / (Ad d * b0C) * rδ = 6 * (8 * rδ / (Ad d * b0C)) := by ring
    linarith
  have hcov : ∀ j ≤ L, covC Q j C.Av C.Bv ≤ n * (thr δ L j * aS + thr δ L j ^ 2 * K2c γ) := by
    intro j hj
    have h := C.covC_level2 Q ε γ hγ0 hγ hF (fun j => (hpos j).le) h0 hn j hj
    rw [hLδ] at h
    have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : thr δ L j * (kappaC + ε + (4 * δ + 6 * C.Zterm Q L + 4 * C.Meq Q L) / γ ^ 2)
        ≤ thr δ L j * aS := mul_le_mul_of_nonneg_left (by linarith) (hpos j).le
    have := mul_le_mul_of_nonneg_left (add_le_add_right this (thr δ L j ^ 2 * K2c γ)) hnR
    linarith
  have hE2 := C.Eterm_thr Q δ hF hn hδ0 hδ1 hL0 hLa aS (K2c γ) haS0 hK2.le hcov
  rw [← hℓ] at hE2
  set Es := Estar d ε γ δ with hEsd
  have hEs : C.Eterm Q L (thr δ L) ≤ Es := by
    have : aS * (1 + ℓ + ℓ ^ 2 / L) ≤ aS * (2 + ℓ) := mul_le_mul_of_nonneg_left (by linarith) haS0
    rw [hEsd]; unfold Estar; rw [← hrδ, ← hℓ, ← haS]; linarith
  have hEs0 : 0 ≤ Es := by
    rw [hEsd]; unfold Estar; rw [← hrδ, ← hℓ, ← haS]
    have := mul_nonneg haS0 (by linarith : (0 : ℝ) ≤ 2 + ℓ)
    linarith
  -- Step 4
  have hw1 : Real.sqrt (C.ωN * (C.Eterm Q L (thr δ L) + C.Zterm Q L / δ))
      ≤ Real.sqrt (C.ωN * Es) + Real.sqrt (C.ωN * C.Zterm Q L / δ) := by
    have h : C.ωN * (C.Eterm Q L (thr δ L) + C.Zterm Q L / δ) ≤ C.ωN * Es + C.ωN * C.Zterm Q L / δ := by
      have := mul_le_mul_of_nonneg_left hEs hωN0
      have e : C.ωN * (C.Eterm Q L (thr δ L) + C.Zterm Q L / δ)
          = C.ωN * C.Eterm Q L (thr δ L) + C.ωN * C.Zterm Q L / δ := by ring
      linarith
    exact (Real.sqrt_le_sqrt h).trans (sqrt_add_le' _ _ (mul_nonneg hωN0 hEs0)
      (div_nonneg (mul_nonneg hωN0 hZ0) hδ0.le))
  have hw2 := sqrt_sub_lin_le C.ωN (C.Zterm Q L) δ (Ad d' * b0C) hωN0 hZ0 hδ0 (mul_pos hAd' hb0)
  have hw3 : C.ωN / (4 * (Ad d' * b0C) * δ) ≤ δ * (Real.log 2 / (2 * Ad d * b0C)) := by
    rw [div_le_iff₀ (by positivity)]
    have e : δ * (Real.log 2 / (2 * Ad d * b0C)) * (4 * (Ad d' * b0C) * δ)
        = Real.log 2 * δ ^ 2 * (2 * Ad d') / Ad d := by
      first | (field_simp; done) | (field_simp; ring)
    rw [e, le_div_iff₀ hAd]
    have : Real.log 2 * δ ^ 2 * Ad d ≤ Real.log 2 * δ ^ 2 * (2 * Ad d') :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    linarith [mul_le_mul_of_nonneg_right hωN hAd.le]
  have hw4 : Real.sqrt (C.ωN * Es) ≤ δ * Real.sqrt (Real.log 2 * Es) := by
    have h : C.ωN * Es ≤ δ ^ 2 * (Real.log 2 * Es) := by
      have := mul_le_mul_of_nonneg_right hωN hEs0; linarith
    calc _ ≤ Real.sqrt (δ ^ 2 * (Real.log 2 * Es)) := Real.sqrt_le_sqrt h
      _ = δ * Real.sqrt (Real.log 2 * Es) := by
        rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ0.le]
  have hw5 : Real.sqrt (2 * C.zN d') ≤ δ * Real.sqrt (2 * Real.log 2) := by
    have h : 2 * C.zN d' ≤ δ ^ 2 * (2 * Real.log 2) := by linarith
    calc _ ≤ Real.sqrt (δ ^ 2 * (2 * Real.log 2)) := Real.sqrt_le_sqrt h
      _ = δ * Real.sqrt (2 * Real.log 2) := by
        rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ0.le]
  have hAδ2 : Ad d' * δ / 2 ≤ δ / 2 := by linarith [mul_le_mul_of_nonneg_right hAd'1 hδ0.le]
  have hAM : 0 ≤ Ad d' / 2 * C.Meq Q L := mul_nonneg (by linarith) hMe
  have hfin : g2 ≤ δ / 2 + δ * Real.sqrt (Real.log 2 * Es)
      + δ * (Real.log 2 / (2 * Ad d * b0C)) + δ * Real.sqrt (2 * Real.log 2) := by
    linarith
  calc g2 ≤ _ := hfin
    _ = δ * (Real.sqrt (Real.log 2 * Es) + c1c d) := by unfold c1c; ring

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
