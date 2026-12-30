import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.ConverseFinite

/-! # The converse half of the low-SNR law -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {W : Sig → Ω → ℝ} {P : Measure Ω}

/-- A linear-in-`T` comparison: if `T g ≤ K + T g / 2` for all large `T` then `g ≤ 0`. -/
lemma nonpos_of_linear {g K T₀ : ℝ} (h : ∀ T ≥ T₀, T * g ≤ K + T * (g / 2)) : g ≤ 0 := by
  by_contra hg
  rw [not_le] at hg
  have h1 := h (max T₀ (2 * (|K| + 1) / g)) (le_max_left _ _)
  have h2 : 2 * (|K| + 1) / g ≤ max T₀ (2 * (|K| + 1) / g) := le_max_right _ _
  rw [div_le_iff₀ hg] at h2
  have := le_abs_self K
  nlinarith

lemma Code.energy_le {S : Set ℝ} {M : ℕ} (C : Code S M) {T δ : ℝ} (hT : 0 ≤ T) (w : Fin M)
    (h : C.exterior T w ≤ δ) : ∫ t, C.word w t ^ 2 ≤ T + δ := by
  have h2 := integral_add_compl (μ := volume) (s := Icc 0 T) measurableSet_Icc
    (C.bandlimited w).integrable_sq
  have h3 : ∫ t in Icc 0 T, C.word w t ^ 2 ≤ T := by
    calc _ ≤ ∫ _t in Icc 0 T, (1 : ℝ) :=
          integral_mono (C.bandlimited w).integrable_sq.integrableOn (integrable_const _)
            fun t => (sq_le_one_iff_abs_le_one _).2 (C.peak w t)
      _ = T := by rw [setIntegral_const, Real.volume_real_Icc_of_le hT]; simp
  unfold Code.exterior at h
  linarith

/-- Unpack achievability: one code for each large duration. -/
lemma Achievable.code {S : ℝ → Set ℝ} {ρ R : ℝ} (h : Achievable W P S ρ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ T ≥ T₀, ∃ (M : ℕ) (C : Code (S T) M), 0 < M ∧ T * R ≤ Real.log M ∧
      (∀ w, C.err W P (Real.sqrt ρ)⁻¹ w ≤ ENNReal.ofReal ε) ∧ ∀ w, C.exterior T w ≤ ε * T := by
  obtain ⟨T₀, hT₀⟩ := h ε hε
  refine ⟨max T₀ 0, le_max_right _ _, fun T hT => ?_⟩
  obtain ⟨M, C, h1, h2, h3⟩ := hT₀ T ((le_max_left _ _).trans hT)
  have hM : (0 : ℝ) < M := lt_of_lt_of_le (Real.exp_pos _) h1
  exact ⟨M, C, by exact_mod_cast hM, (Real.le_log_iff_exp_le hM).2 h1, h2, h3⟩

/-- The peak limit costs at least the average-power bound: `R ≤ ρ / 2`. -/
theorem rate_le_half (hW : IsWhiteNoise W P) {S : ℝ → Set ℝ} {ρ R : ℝ} (hρ : 0 < ρ)
    (h : Achievable W P S ρ R) : R ≤ ρ / 2 := by
  rw [← sub_nonpos]
  by_contra hg
  rw [not_le] at hg
  set g := R - ρ / 2 with hgdef
  set ε := min (1 / 2) (g / (2 * (|R| + ρ / 2 + 1))) with hε
  have hpos : 0 < |R| + ρ / 2 + 1 := by positivity
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε2 : ε * (|R| + ρ / 2) ≤ g / 2 := by
    calc ε * (|R| + ρ / 2) ≤ g / (2 * (|R| + ρ / 2 + 1)) * (|R| + ρ / 2 + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
      _ = g / 2 := by field_simp
  obtain ⟨T₀, hT₀, H⟩ := h.code hε0
  refine absurd (nonpos_of_linear (g := g) (K := Real.log 2) (T₀ := T₀) fun T hT => ?_) (not_le.2 hg)
  obtain ⟨M, C, hM, hR, herr, hext⟩ := H T hT
  have hT' : 0 ≤ T := hT₀.trans hT
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := converse_blocks hW hM C hρ hε0.le herr 0 0 0
  have hE : (∑ w, ∫ t, C.word w t ^ 2) / M ≤ T + ε * T := by
    rw [div_le_iff₀ hMp]
    calc _ ≤ ∑ _w : Fin M, (T + ε * T) :=
          Finset.sum_le_sum fun w _ => C.energy_le hT' w (hext w)
      _ = _ := by simp; ring
  simp only [Nat.cast_zero, zero_mul, add_zero, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
    sub_zero] at h1
  have h2 : ρ / 2 * ((∑ w, ∫ t, C.word w t ^ 2) / M) ≤ ρ / 2 * (T + ε * T) := by gcongr
  have h3 : (1 - ε) * (T * R) ≤ (1 - ε) * Real.log M := by gcongr; linarith
  have h4 : R ≤ |R| := le_abs_self R
  have h5 : ε * R ≤ ε * |R| := by gcongr
  have h6 : T * (ε * (|R| + ρ / 2)) ≤ T * (g / 2) := by gcongr
  have h7 : T * (ε * R) ≤ T * (ε * |R|) := by gcongr
  have h8 : T * g = T * R - T * (ρ / 2) := by rw [hgdef]; ring
  rw [h8]
  nlinarith

/-- Rate bound with free parameters `L` (lag) and `n` (block length). -/
theorem rate_le {ε' : ℝ} (hε' : 0 < ε') (hε'D : ε' < transitionCost) :
    ∃ A : ℝ, 0 < A ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {W : Sig → Ω → ℝ} {P : Measure Ω},
      IsWhiteNoise W P → ∀ {S : ℝ → Set ℝ} {ρ R : ℝ} {L n : ℕ}, 0 < ρ → Achievable W P S ρ R →
      0 < L → L ≤ n → ρ * (A * L + 2 * L ^ 2 / (3 * (transitionCost - ε'))) ≤ 1 →
      R ≤ ρ / 2 + ρ ^ 3 * n ^ 2 / 6
        - ρ ^ 2 / 4 * (((n : ℝ) - L) / n * (2 * L - (2 * L ^ 2 + 1) / (3 * L))) := by
  obtain ⟨A, R₀, hA, hR₀, Hc⟩ := converse_finite hε' hε'D
  refine ⟨A, hA, ?_⟩
  intro Ω _ W P hW S ρ R L n hρ h hL hLn hcond
  have hn : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hL hLn
  set q := ((n : ℝ) - L) / n * (2 * L - (2 * L ^ 2 + 1) / (3 * L)) with hq
  set U := ρ / 2 + ρ ^ 3 * n ^ 2 / 6 - ρ ^ 2 / 4 * q with hU
  rw [← sub_nonpos]
  by_contra hg
  rw [not_le] at hg
  set g := R - U with hgdef
  set ε := min (1 / 2) (g / (2 * (|R| + ρ / 2 + 1))) with hε
  have hpos : 0 < |R| + ρ / 2 + 1 := by positivity
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε2 : ε * (|R| + ρ / 2) ≤ g / 2 := by
    calc ε * (|R| + ρ / 2) ≤ g / (2 * (|R| + ρ / 2 + 1)) * (|R| + ρ / 2 + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
      _ = g / 2 := by field_simp
  obtain ⟨T₀, hT₀, H⟩ := h.code hε0
  refine absurd (nonpos_of_linear (g := g)
    (K := Real.log 2 + (ρ * n) ^ 3 / 6 + ρ ^ 2 / 4 * ((n + 2 * R₀) * q))
    (T₀ := max T₀ (n + 2 * R₀)) fun T hT => ?_) (not_le.2 hg)
  have hT1 : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT2 : n + 2 * R₀ ≤ T := (le_max_right _ _).trans hT
  obtain ⟨M, C, hM, hR, herr, hext⟩ := H T hT1
  have hT' : 0 ≤ T := hT₀.trans hT1
  set J := ⌈T / n⌉₊ with hJ
  have hJ1 : T ≤ J * n := by
    have := Nat.le_ceil (T / n); rwa [div_le_iff₀ hn] at this
  have hJ2 : (J : ℝ) ≤ T / n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h1 := Hc hW hM C hρ hε0.le herr hext hL hLn hT2 hJ1 hcond
  have hJ3 : (J : ℝ) * ((ρ * n) ^ 3 / 6) ≤ (T / n + 1) * ((ρ * n) ^ 3 / 6) := by gcongr
  have hJ4 : (T / n + 1) * ((ρ * n) ^ 3 / 6) = T * (ρ ^ 3 * n ^ 2 / 6) + (ρ * n) ^ 3 / 6 := by
    field_simp
  have h3 : (1 - ε) * (T * R) ≤ (1 - ε) * Real.log M := by gcongr; linarith
  have h5 : T * (ε * R) ≤ T * (ε * |R|) := by gcongr; exact le_abs_self R
  have h6 : T * (ε * (|R| + ρ / 2)) ≤ T * (g / 2) := by gcongr
  have h8 : T * g = T * R - T * U := by rw [hgdef]; ring
  have h9 : ρ ^ 2 / 4 * ((T - n - 2 * R₀) * (((n : ℝ) - L) / n)
      * (2 * L - (2 * L ^ 2 + 1) / (3 * L)))
      = T * (ρ ^ 2 / 4 * q) - ρ ^ 2 / 4 * ((n + 2 * R₀) * q) := by rw [hq]; ring
  rw [h9] at h1
  have h10 : T * U = T * (ρ / 2) + T * (ρ ^ 3 * n ^ 2 / 6) - T * (ρ ^ 2 / 4 * q) := by
    rw [hU]; ring
  rw [h8, h10]
  linarith

lemma rpow_three_halves {ρ : ℝ} (hρ : 0 ≤ ρ) : ρ ^ (3 / 2 : ℝ) = Real.sqrt ρ ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hρ]; norm_num

/-- The final comparison of constants in the converse. -/
lemma final_arith {s η t y r l n K : ℝ} (hs0 : 0 < s) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) (hr0 : 0 < r)
    (hys : (1 - t) * s ≤ y / 3) (hl : (1 - t) * y - r ≤ l) (hK : K = n ^ 2 * y ^ 2 / 6 + 1)
    (hrc : r * (2 * K) ≤ η) (ht2 : 3 * t * s ≤ η / 2) :
    s - η ≤ (1 - t) * (l / 3 - r / 12) - r * (n ^ 2 * y ^ 2 / 6) := by
  have h1t : 0 ≤ 1 - t := by linarith
  have h1 : (1 - t) * ((1 - t) * y / 3 - r / 2) ≤ (1 - t) * (l / 3 - r / 12) :=
    mul_le_mul_of_nonneg_left (by linarith) h1t
  have h2 : (1 - t) * ((1 - t) * ((1 - t) * s)) ≤ (1 - t) * ((1 - t) * (y / 3)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hys h1t) h1t
  have h3 : s - 3 * t * s ≤ (1 - t) * ((1 - t) * ((1 - t) * s)) := by
    have e : (1 - t) * ((1 - t) * ((1 - t) * s)) = s - 3 * t * s + (3 - t) * t ^ 2 * s := by ring
    have h : 0 ≤ (3 - t) * t ^ 2 * s :=
      mul_nonneg (mul_nonneg (by linarith) (sq_nonneg t)) hs0.le
    linarith
  have h4 : (1 - t) * (r / 2) ≤ r := by nlinarith [mul_pos ht0 hr0]
  have h6 : r * K = r * (n ^ 2 * y ^ 2 / 6) + r := by rw [hK]; ring
  have h7 : (1 - t) * ((1 - t) * y / 3 - r / 2)
      = (1 - t) * ((1 - t) * (y / 3)) - (1 - t) * (r / 2) := by ring
  linarith

set_option maxHeartbeats 1000000 in
/-- **Converse half of the low-SNR law**, uniformly in the achievable rate. -/
theorem converse_low_snr {η : ℝ} (hη : 0 < η) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {W : Sig → Ω → ℝ} {P : Measure Ω},
      IsWhiteNoise W P → ∀ {S : ℝ → Set ℝ} {ρ R : ℝ}, 0 < ρ → ρ ≤ ρ₀ → Achievable W P S ρ R →
      R ≤ ρ / 2 - (Real.sqrt (transitionCost / 6) - η) * ρ ^ (3 / 2 : ℝ) := by
  set D := transitionCost with hD
  have hD0 : 0 < D := transitionCost_pos
  set s := Real.sqrt (D / 6) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  set t := min (1 / 2) (η / (6 * (s + 1))) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have ht2 : 3 * t * s ≤ η / 2 := by
    calc 3 * t * s ≤ 3 * (η / (6 * (s + 1))) * (s + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = η / 2 := by field_simp; norm_num
  have htD : t * D < D := by nlinarith
  obtain ⟨A, hA, HR⟩ := rate_le (ε' := t * D) (by positivity) htD
  rw [← hD] at HR
  set D' := D - t * D with hD'
  have hD'0 : 0 < D' := by rw [hD']; linarith
  set y := Real.sqrt (3 * D' / 2) with hy
  have hy0 : 0 < y := Real.sqrt_pos.2 (by positivity)
  have hy2 : y ^ 2 = 3 * D' / 2 := Real.sq_sqrt (by positivity)
  have hys : (1 - t) * s ≤ y / 3 := by
    have h1 : (y / 3) ^ 2 = (1 - t) * s ^ 2 := by
      rw [div_pow, hy2, hs, Real.sq_sqrt (by positivity), hD']; ring
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [h1]; nlinarith [sq_nonneg s]
  set N := ⌈1 / t⌉₊ with hN
  have hN0 : 0 < N := Nat.ceil_pos.2 (by positivity)
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNt : 1 / (N : ℝ) ≤ t := by
    rw [div_le_iff₀ hNp]
    have := Nat.le_ceil (1 / t); rw [div_le_iff₀ ht0] at this; linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  set K := N ^ 2 * y ^ 2 / 6 + 1 with hK
  have hK0 : 0 < K := by positivity
  -- smallness of `r = √ρ`
  set r₀ := min (min ((1 - t) * y) (t / (A * y))) (η / (2 * K)) with hr₀
  have h1t : 0 < 1 - t := by linarith
  have hr₀0 : 0 < r₀ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  refine ⟨r₀ ^ 2, by positivity, ?_⟩
  intro Ω _ W P hW S ρ R hρ hρ₀ hach
  set r := Real.sqrt ρ with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hρ
  have hr2 : r ^ 2 = ρ := Real.sq_sqrt hρ.le
  have hrr : r ≤ r₀ := by
    rw [hr, Real.sqrt_le_left hr₀0.le]; exact hρ₀
  have hra : r ≤ (1 - t) * y := hrr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrb : r * (A * y) ≤ t := by
    have := hrr.trans ((min_le_left _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity)] at this
  have hrc : r * (2 * K) ≤ η := by
    have := hrr.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  set z := (1 - t) * y / r with hz
  have hz1 : 1 ≤ z := by rw [hz, le_div_iff₀ hr0]; linarith
  set L := ⌊z⌋₊ with hL
  have hL0 : 0 < L := Nat.floor_pos.2 hz1
  have hLz : (L : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hzL : z - 1 ≤ L := by have := Nat.lt_floor_add_one z; linarith
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hrL : r * L ≤ (1 - t) * y := by
    calc r * L ≤ r * z := by gcongr
      _ = _ := by rw [hz]; field_simp
  have hrL' : (1 - t) * y - r ≤ r * L := by
    calc _ = r * (z - 1) := by rw [hz]; field_simp
      _ ≤ _ := by gcongr
  have hrLy : r * L ≤ y := hrL.trans (by nlinarith)
  have hcond : ρ * (A * L + 2 * L ^ 2 / (3 * (D - t * D))) ≤ 1 := by
    rw [← hD', ← hr2]
    have h1 : r ^ 2 * (A * L + 2 * L ^ 2 / (3 * D')) = r * (A * (r * L)) + (r * L) ^ 2 / y ^ 2 := by
      rw [hy2]; field_simp
    rw [h1]
    have h2 : r * (A * (r * L)) ≤ t := le_trans (by gcongr) hrb
    have h3 : (r * L) ^ 2 / y ^ 2 ≤ (1 - t) ^ 2 := by
      rw [div_le_iff₀ (by positivity), ← mul_pow]
      gcongr
    nlinarith
  have hmain := HR hW (L := L) (n := N * L) hρ hach hL0 (Nat.le_mul_of_pos_left L hN0) hcond
  have hfrac : ((N * L : ℕ) - (L : ℝ)) / ((N * L : ℕ) : ℝ) = 1 - 1 / N := by
    push_cast; field_simp
  rw [hfrac] at hmain
  have hLL : 4 / 3 * (L : ℝ) - 1 / 3 ≤ 2 * L - (2 * L ^ 2 + 1) / (3 * L) := by
    have h1 : 2 * (L : ℝ) - (2 * L ^ 2 + 1) / (3 * L) = 4 / 3 * L - 1 / (3 * L) := by
      field_simp; ring
    have h2 : 1 / (3 * (L : ℝ)) ≤ 1 / 3 := by
      apply one_div_le_one_div_of_le <;> linarith
    rw [h1]; linarith
  have hLL0 : 0 ≤ 4 / 3 * (L : ℝ) - 1 / 3 := by linarith
  have hprod : (1 - t) * (4 / 3 * (L : ℝ) - 1 / 3)
      ≤ (1 - 1 / N) * (2 * L - (2 * L ^ 2 + 1) / (3 * L)) :=
    mul_le_mul (by linarith) hLL hLL0 (by linarith)
  rw [rpow_three_halves hρ.le, ← hr]
  have hcube : ρ ^ 2 / 4 * ((1 - t) * (4 / 3 * (L : ℝ) - 1 / 3))
      = r ^ 3 * ((1 - t) * (r * L / 3 - r / 12)) := by rw [← hr2]; ring
  have hq : r ^ 3 * ((1 - t) * (r * L / 3 - r / 12))
      ≤ ρ ^ 2 / 4 * ((1 - 1 / N) * (2 * L - (2 * L ^ 2 + 1) / (3 * L))) := by
    rw [← hcube]; gcongr
  have hn2 : ρ ^ 3 * ((N * L : ℕ) : ℝ) ^ 2 / 6 ≤ r ^ 3 * (r * (N ^ 2 * y ^ 2 / 6)) := by
    have h1 : ρ ^ 3 * ((N * L : ℕ) : ℝ) ^ 2 / 6 = r ^ 3 * (r * (N ^ 2 * (r * L) ^ 2 / 6)) := by
      push_cast; rw [← hr2]; ring
    rw [h1]; gcongr
  have hfinal : s - η ≤ (1 - t) * (r * L / 3 - r / 12) - r * (N ^ 2 * y ^ 2 / 6) :=
    final_arith hs0 ht0 ht1 hr0 hys hrL' hK hrc ht2
  have hr3 : 0 ≤ r ^ 3 := by positivity
  have := mul_le_mul_of_nonneg_left hfinal hr3
  nlinarith

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
