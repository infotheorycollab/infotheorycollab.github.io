import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.TSAttain

/-!
# High-SNR gap between broadcast DPC and time-sharing (Proposition `prop:ts`, asymptotics)

For `0 < σ₁² ≤ σ₂²`, `R_BC-DPC - R_TS → ¼ log₂(σ₂/σ₁)` as `P → ∞`.
-/

open Real Set Filter Topology

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

section
variable {P a b : ℝ}

/-- Lower bound `R_TS ≥ ½ L₁L₂/(L₁+L₂)` (nats), from the equalizing time share with
`P₁ = P₂ = P`. -/
theorem Rts_ge_harm (hP : 0 < P) (ha : 0 < a) (hb : 0 < b) :
    1 / 2 * (Real.log (1 + P / a) * Real.log (1 + P / b) /
      (Real.log (1 + P / a) + Real.log (1 + P / b))) ≤ Rts P a b * Real.log 2 := by
  obtain ⟨_, _, _, _, _, _, _, hgreat, hRts, _⟩ := Rts_attained hP ha hb
  set L1 := Real.log (1 + P / a) with hL1
  set L2 := Real.log (1 + P / b) with hL2
  have hPa : 0 < P / a := by positivity
  have hPb : 0 < P / b := by positivity
  have hL1p : 0 < L1 := Real.log_pos (by linarith)
  have hL2p : 0 < L2 := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set l0 := L2 / (L1 + L2) with hl0
  have hl0I : l0 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by rw [hl0, div_lt_one (by positivity)]; linarith⟩
  have hfeas : tsFeasible P l0 P P := ⟨hl0I, hP.le, hP.le, by ring_nf; rfl⟩
  have hmem : tsVal a b l0 P P ∈ tsSet P a b := ⟨l0, P, P, hfeas, rfl⟩
  have hle := hgreat.2 hmem
  rw [← hRts] at hle
  have hv : tsVal a b l0 P P = 1 / 2 * (L1 * L2 / (L1 + L2)) / Real.log 2 := by
    unfold tsVal
    simp only [Real.logb]
    rw [← hL1, ← hL2]
    have e1 : l0 / 2 * (L1 / Real.log 2) = 1 / 2 * (L1 * L2 / (L1 + L2)) / Real.log 2 := by
      rw [hl0]; field_simp
    have e2 : (1 - l0) / 2 * (L2 / Real.log 2) = 1 / 2 * (L1 * L2 / (L1 + L2)) / Real.log 2 := by
      rw [hl0]; field_simp; ring
    rw [e1, e2, min_self]
  rw [hv, div_le_iff₀ hl2] at hle
  exact hle

/-- Upper bound `R_TS ≤ max(1/8, ⅛ ln((P+σ₂²)²/(σ₁²σ₂²)))` (nats), for `σ₁² ≤ σ₂²`. -/
theorem Rts_le_max (hP : 0 < P) (ha : 0 < a) (hab : a ≤ b) :
    Rts P a b * Real.log 2 ≤ max (1 / 8) (1 / 8 * Real.log ((P + b) ^ 2 / (a * b))) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨l, P1, P2, ⟨hl0, hl1⟩, hP1, hP2, ⟨_, _, _, hpow⟩, _, hRts, _⟩ := Rts_attained hP ha hb
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1l : 0 < 1 - l := by linarith
  have key : ∀ x y : ℝ, min (x / Real.log 2) (y / Real.log 2) * Real.log 2 = min x y := by
    intro x y; rw [min_div_div_right hl2.le, div_mul_cancel₀ _ hl2.ne']
  set R := Rts P a b * Real.log 2 with hR
  have hRmin : R = min (l / 2 * Real.log (1 + P1 / a)) ((1 - l) / 2 * Real.log (1 + P2 / b)) := by
    rw [hR, hRts]
    unfold tsVal
    simp only [Real.logb]
    rw [← key (l / 2 * Real.log (1 + P1 / a)) ((1 - l) / 2 * Real.log (1 + P2 / b))]
    congr 2 <;> ring
  set A := 1 + P1 / a with hA
  set B := 1 + P2 / b with hB
  have hApos : 0 < A := by positivity
  have hBpos : 0 < B := by positivity
  rcases lt_or_ge R (1 / 8) with hsmall | hbig
  · exact le_max_of_le_left hsmall.le
  apply le_max_of_le_right
  have hRA : 2 * R / l ≤ Real.log A := by
    rw [div_le_iff₀ hl0]; have := min_le_left (l / 2 * Real.log A) ((1 - l) / 2 * Real.log B)
    rw [← hRmin] at this; linarith
  have hRB : 2 * R / (1 - l) ≤ Real.log B := by
    rw [div_le_iff₀ h1l]; have := min_le_right (l / 2 * Real.log A) ((1 - l) / 2 * Real.log B)
    rw [← hRmin] at this; linarith
  have hexpA : Real.exp (2 * R / l) ≤ A := by
    rw [← Real.exp_log hApos]; exact Real.exp_le_exp.2 hRA
  have hexpB : Real.exp (2 * R / (1 - l)) ≤ B := by
    rw [← Real.exp_log hBpos]; exact Real.exp_le_exp.2 hRB
  set x := l * a * Real.exp (2 * R / l) with hx
  set y := (1 - l) * b * Real.exp (2 * R / (1 - l)) with hy
  have hxpos : 0 < x := by positivity
  have hypos : 0 < y := by positivity
  have hsum : x + y ≤ P + b := by
    have h1 : x ≤ l * a * A := by rw [hx]; exact mul_le_mul_of_nonneg_left hexpA (by positivity)
    have h2 : y ≤ (1 - l) * b * B := by rw [hy]; exact mul_le_mul_of_nonneg_left hexpB (by positivity)
    have e : l * a * A + (1 - l) * b * B = l * a + (1 - l) * b + (l * P1 + (1 - l) * P2) := by
      rw [hA, hB]; field_simp; ring
    nlinarith
  -- `4c·exp(2R/c) ≥ exp(8R)` with `c = λ(1-λ) ≤ 1/4`
  set c := l * (1 - l) with hc
  have hcpos : 0 < c := by positivity
  have hc4 : 4 * c ≤ 1 := by nlinarith [sq_nonneg (2 * l - 1)]
  have hexp_sum : Real.exp (2 * R / l) * Real.exp (2 * R / (1 - l)) = Real.exp (2 * R / c) := by
    rw [← Real.exp_add]; congr 1; rw [hc]; field_simp; ring
  have hkey : Real.exp (8 * R) ≤ 4 * c * Real.exp (2 * R / c) := by
    have hlog : -((4 * c)⁻¹ - 1) ≤ Real.log (4 * c) := by
      have := Real.log_le_sub_one_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < 4 * c))
      rw [Real.log_inv] at this; linarith
    have hineq : 8 * R - 1 ≤ (8 * R - 1) * (4 * c)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      nlinarith
    have : 8 * R ≤ Real.log (4 * c) + 2 * R / c := by
      have e : 2 * R / c = 8 * R * (4 * c)⁻¹ := by field_simp; ring
      rw [e]
      have : (8 * R - 1) * (4 * c)⁻¹ = 8 * R * (4 * c)⁻¹ - (4 * c)⁻¹ := by ring
      linarith
    calc Real.exp (8 * R) ≤ Real.exp (Real.log (4 * c) + 2 * R / c) := Real.exp_le_exp.2 this
      _ = 4 * c * Real.exp (2 * R / c) := by rw [Real.exp_add, Real.exp_log (by positivity)]
  have hxy : a * b * Real.exp (8 * R) ≤ 4 * x * y := by
    have : 4 * x * y = a * b * (4 * c * Real.exp (2 * R / c)) := by
      rw [hx, hy, ← hexp_sum, hc]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hkey (by positivity)
  have hsq : a * b * Real.exp (8 * R) ≤ (P + b) ^ 2 := by
    nlinarith [sq_nonneg (x - y)]
  have : Real.exp (8 * R) ≤ (P + b) ^ 2 / (a * b) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have := (Real.le_log_iff_exp_le (by positivity)).2 this
  linarith

/-- `u* + σ₂² → ∞` as `P → ∞`. -/
lemma uStar_add_tendsto (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun P => uStar P a b + b) atTop atTop := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hlow : ∀ᶠ P in atTop, Real.sqrt (a * (P + b)) ≤ uStar P a b + b := by
    filter_upwards [eventually_gt_atTop 0] with P hP
    have hu := (uStar_mem hP ha hb).1
    have he := uStar_eq hP ha hb
    have : a * (P + b) ≤ (uStar P a b + b) ^ 2 := by nlinarith
    calc Real.sqrt (a * (P + b)) ≤ Real.sqrt ((uStar P a b + b) ^ 2) := Real.sqrt_le_sqrt this
      _ = uStar P a b + b := Real.sqrt_sq (by linarith)
  refine tendsto_atTop_mono' atTop hlow ?_
  refine Real.tendsto_sqrt_atTop.comp ?_
  exact (tendsto_atTop_add_const_right atTop b tendsto_id).const_mul_atTop ha

/-- `(x + c)/(x + d) → 1` along any `g → ∞`. -/
lemma ratio_tendsto_one {α : Type*} {l : Filter α} {g : α → ℝ} (hg : Tendsto g l atTop) (c d : ℝ) :
    Tendsto (fun x => (g x + c) / (g x + d)) l (𝓝 1) := by
  have h1 : Tendsto (fun x => g x + d) l atTop := tendsto_atTop_add_const_right l d hg
  have h2 : Tendsto (fun x => (c - d) / (g x + d)) l (𝓝 0) := tendsto_const_nhds.div_atTop h1
  have e : ∀ᶠ x in l, 1 + (c - d) / (g x + d) = (g x + c) / (g x + d) := by
    filter_upwards [h1.eventually_gt_atTop 0] with x hx
    field_simp; ring
  simpa using (tendsto_const_nhds.add h2).congr' e

/-- Proposition `prop:ts`, high-SNR asymptotics (in nats). -/
theorem gap_tendsto_nats (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun P => Rbcdpc P a b * Real.log 2 - Rts P a b * Real.log 2) atTop
      (𝓝 (1 / 8 * Real.log (b / a))) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu := uStar_add_tendsto ha hab
  have hP := tendsto_id (α := ℝ) (x := atTop)
  -- `Rb` in nats
  have hRb : ∀ P, Rbcdpc P a b * Real.log 2 = 1 / 2 * Real.log (1 + uStar P a b / a) := by
    intro P; unfold Rbcdpc; simp only [Real.logb]; field_simp
  -- the ratio `(u*+a)/(u*+b) → 1`
  have hrat : Tendsto (fun P => (uStar P a b + a) / (uStar P a b + b)) atTop (𝓝 1) := by
    have := ratio_tendsto_one (hu.atTop_add (tendsto_const_nhds (x := -b))) a b
    refine this.congr' (Eventually.of_forall fun P => ?_)
    simp only; ring_nf
  have hratP : Tendsto (fun P : ℝ => (P + b) / (P + a)) atTop (𝓝 1) := ratio_tendsto_one hP b a
  -- lower envelope `f_low = ⅛ log((b/a)·((u+a)/(u+b))²)`
  set flow : ℝ → ℝ := fun P => 1 / 8 * Real.log (b / a * ((uStar P a b + a) / (uStar P a b + b)) ^ 2)
  have hflow : Tendsto flow atTop (𝓝 (1 / 8 * Real.log (b / a))) := by
    have : Tendsto (fun P => b / a * ((uStar P a b + a) / (uStar P a b + b)) ^ 2) atTop
        (𝓝 (b / a * 1 ^ 2)) := (hrat.pow 2).const_mul (b / a)
    simp only [one_pow, mul_one] at this
    exact (this.log (by positivity)).const_mul (1 / 8)
  -- upper envelope
  set fup : ℝ → ℝ := fun P => 1 / 8 * Real.log (b / a * ((uStar P a b + a) / (uStar P a b + b)) ^ 2
      * ((P + b) / (P + a))) + (Real.log (1 + P / a) - Real.log (1 + P / b)) ^ 2 /
      (8 * (Real.log (1 + P / a) + Real.log (1 + P / b))) with hfup_def
  have hfup : Tendsto fup atTop (𝓝 (1 / 8 * Real.log (b / a))) := by
    have t1 : Tendsto (fun P => b / a * ((uStar P a b + a) / (uStar P a b + b)) ^ 2
        * ((P + b) / (P + a))) atTop (𝓝 (b / a * 1 ^ 2 * 1)) :=
      ((hrat.pow 2).const_mul (b / a)).mul hratP
    simp only [one_pow, mul_one] at t1
    have t1' := (t1.log (by positivity)).const_mul (1 / 8)
    -- `L₁ - L₂ → log(b/a)`
    have hdiff : Tendsto (fun P => Real.log (1 + P / a) - Real.log (1 + P / b)) atTop
        (𝓝 (Real.log (b / a))) := by
      have hq : Tendsto (fun P : ℝ => b / a * ((P + a) / (P + b))) atTop (𝓝 (b / a * 1)) :=
        (ratio_tendsto_one hP a b).const_mul (b / a)
      rw [mul_one] at hq
      refine (hq.log (by positivity)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with P hP0
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp; ring
    have hsum : Tendsto (fun P => 8 * (Real.log (1 + P / a) + Real.log (1 + P / b))) atTop atTop := by
      have hL2 : Tendsto (fun P => Real.log (1 + P / b)) atTop atTop := by
        refine Real.tendsto_log_atTop.comp ?_
        refine tendsto_atTop_add_const_left atTop 1 ?_
        exact hP.atTop_div_const hb
      have hL1 : ∀ᶠ P in atTop, 0 ≤ Real.log (1 + P / a) := by
        filter_upwards [eventually_gt_atTop 0] with P hP0
        apply Real.log_nonneg; have : 0 ≤ P / a := by positivity
        linarith
      refine Tendsto.const_mul_atTop (by norm_num) ?_
      refine tendsto_atTop_mono' atTop ?_ hL2
      filter_upwards [hL1] with P hP
      linarith
    have t2 := (hdiff.pow 2).div_atTop hsum
    rw [hfup_def]
    simpa using t1'.add t2
  -- squeeze
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hflow hfup ?_ ?_
  · -- `f_low ≤ gap` for large `P`
    have hbig : ∀ᶠ P in atTop, 1 / 8 ≤ 1 / 8 * Real.log ((P + b) ^ 2 / (a * b)) := by
      filter_upwards [eventually_ge_atTop (max 1 (Real.exp 1 * (a * b)))] with P hP
      have h1 : 1 ≤ P := le_trans (le_max_left _ _) hP
      have h2 : Real.exp 1 * (a * b) ≤ P := le_trans (le_max_right _ _) hP
      have h3 : Real.exp 1 ≤ (P + b) ^ 2 / (a * b) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have := Real.log_le_log (Real.exp_pos 1) h3
      rw [Real.log_exp] at this
      linarith
    filter_upwards [hbig, eventually_gt_atTop 0] with P hbig hP0
    have hup := Rts_le_max hP0 ha hab
    rw [max_eq_right hbig] at hup
    rw [hRb P]
    have hus := (uStar_mem hP0 ha hb).1
    have he := uStar_eq hP0 ha hb
    -- `½ log(1+u/a) - ⅛ log((P+b)²/(ab)) = f_low`
    have hid : 1 / 2 * Real.log (1 + uStar P a b / a) - 1 / 8 * Real.log ((P + b) ^ 2 / (a * b))
        = flow P := by
      simp only [flow]
      have e1 : 1 / 2 * Real.log (1 + uStar P a b / a) =
          1 / 8 * Real.log ((1 + uStar P a b / a) ^ 4) := by
        rw [Real.log_pow]; push_cast; ring
      rw [e1, ← mul_sub, ← Real.log_div (by positivity) (by positivity)]
      congr 2
      have hPb : P + b = (uStar P a b + a) * (uStar P a b + b) / a := by
        rw [he]; field_simp
      rw [hPb]
      field_simp
      ring
    linarith
  · -- `gap ≤ f_up`
    filter_upwards [eventually_gt_atTop 0] with P hP0
    have hlow := Rts_ge_harm hP0 ha hb
    rw [hRb P]
    have hus := (uStar_mem hP0 ha hb).1
    have he := uStar_eq hP0 ha hb
    set L1 := Real.log (1 + P / a) with hL1
    set L2 := Real.log (1 + P / b) with hL2
    have hPa : 0 < P / a := by positivity
    have hPb : 0 < P / b := by positivity
    have hL1p : 0 < L1 := Real.log_pos (by linarith)
    have hL2p : 0 < L2 := Real.log_pos (by linarith)
    have hharm : 1 / 2 * (L1 * L2 / (L1 + L2)) = (L1 + L2) / 8 - (L1 - L2) ^ 2 / (8 * (L1 + L2)) := by
      field_simp; ring
    have hid : 1 / 2 * Real.log (1 + uStar P a b / a) - (L1 + L2) / 8 =
        1 / 8 * Real.log (b / a * ((uStar P a b + a) / (uStar P a b + b)) ^ 2 * ((P + b) / (P + a))) := by
      have e1 : 1 / 2 * Real.log (1 + uStar P a b / a) =
          1 / 8 * Real.log ((1 + uStar P a b / a) ^ 4) := by
        rw [Real.log_pow]; push_cast; ring
      have e2 : L1 + L2 = Real.log ((1 + P / a) * (1 + P / b)) := by
        rw [Real.log_mul (by positivity) (by positivity)]
      rw [e1, e2, show ∀ x y : ℝ, 1 / 8 * x - y / 8 = 1 / 8 * (x - y) by intros; ring,
        ← Real.log_div (by positivity) (by positivity)]
      congr 2
      have hPb : P + b = (uStar P a b + a) * (uStar P a b + b) / a := by
        rw [he]; field_simp
      have hPb' : 1 + P / b = (uStar P a b + a) * (uStar P a b + b) / (a * b) := by
        rw [show 1 + P / b = (P + b) / b by field_simp; ring, hPb]; field_simp
      rw [hPb', hPb]
      field_simp
      ring
    rw [hfup_def]
    beta_reduce
    rw [← hL1, ← hL2]
    linarith [hlow, hharm, hid]

/-- Proposition `prop:ts`, high-SNR asymptotics: `R_BC-DPC - R_TS → ¼ log₂(σ₂/σ₁)`. -/
theorem gap_tendsto (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun P => Rbcdpc P a b - Rts P a b) atTop
      (𝓝 (1 / 4 * logb 2 (Real.sqrt b / Real.sqrt a))) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := (gap_tendsto_nats ha hab).div_const (Real.log 2)
  have e : 1 / 8 * Real.log (b / a) / Real.log 2 = 1 / 4 * logb 2 (Real.sqrt b / Real.sqrt a) := by
    simp only [Real.logb]
    rw [Real.log_div (x := Real.sqrt b) (y := Real.sqrt a) (Real.sqrt_pos.2 hb).ne'
      (Real.sqrt_pos.2 ha).ne', Real.log_sqrt hb.le, Real.log_sqrt ha.le,
      Real.log_div (x := b) (y := a) hb.ne' ha.ne']
    ring
  rw [e] at h
  refine h.congr (fun P => ?_)
  field_simp

end

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
