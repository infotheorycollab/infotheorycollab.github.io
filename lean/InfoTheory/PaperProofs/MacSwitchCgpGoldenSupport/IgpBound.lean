import InfoTheory.PaperProofs.MacSwitchCgpGoldenSupport.SliceIdentity
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Independent-Auxiliary (IGP) Upper Bound

Proves:
- `binEntropy_le_two_mul_log_two_sqrt`: `h_e(t) ≤ 2 (ln 2) √(t(1-t))` for `t ∈ [0, 1]`
- `binaryEntropy_le_two_sqrt`: `h(t) ≤ 2 √(t(1-t))` for `t ∈ [0, 1]`
- `K_div_log_two_le_two_sqrt`: `K(x, y) / ln 2 ≤ 2 √(xy)` for `x, y ≥ 0`
- `slice_fair_condEntS_le_max`: for a fair slice (`σ = 1/2`), `H(S|V₁,V₂,Y) ≤ max_y P(Y=y)`
- `binaryEntropy_add_sub_one_le`: `h(m) + m - 1 ≤ log₂(3/2)` for `m ∈ [0, 1]`
- `slice_fair_igp_le`: for a fair slice (`σ = 1/2`), `H(Y) - 1 + H(S|V₁,V₂,Y) ≤ log₂(3/2)`
-/

open Real InfoTheory

namespace InfoTheory.PaperProofs.MacSwitchCgpGolden

private lemma hasDerivAt_one_sub (t : ℝ) :
    HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
  have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
  simpa [Pi.sub_def] using h

private lemma hasDerivAt_binEntropy {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt Real.binEntropy (Real.log (1 - t) - Real.log t) t := by
  have h1t : 0 < 1 - t := by linarith
  have h_eq : Real.binEntropy = fun x => -x * Real.log x + -(1 - x) * Real.log (1 - x) := by
    ext x; rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; unfold Real.negMulLog; ring
  rw [h_eq]
  have hd1 : HasDerivAt (fun x : ℝ => -x * Real.log x) (-Real.log t - 1) t := by
    have ha : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
    have hb : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have hmul := ha.mul hb
    convert hmul using 1
    field_simp [ht0.ne']
    ring
  have hd2 : HasDerivAt (fun x : ℝ => -(1 - x) * Real.log (1 - x)) (Real.log (1 - t) + 1) t := by
    have hsub := hasDerivAt_one_sub t
    have ha : HasDerivAt (fun x : ℝ => -(1 - x)) 1 t := by
      have h := hsub.neg
      have hfun : (-(fun x : ℝ => 1 - x)) = (fun x : ℝ => -(1 - x)) := rfl
      rw [hfun] at h
      convert h using 1; ring
    have hb : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - t)⁻¹ * (-1)) t :=
      (Real.hasDerivAt_log h1t.ne').comp t hsub
    have hmul := ha.mul hb
    convert hmul using 1
    field_simp [h1t.ne']
  convert hd1.add hd2 using 1
  ring

private lemma hasDerivAt_sqrt_mul_one_sub {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun x : ℝ => √(x * (1 - x))) ((1 - 2 * t) / (2 * √(t * (1 - t)))) t := by
  have hprod : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
  have hf : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * t) t := by
    have hmul := (hasDerivAt_id t).mul (hasDerivAt_one_sub t)
    have hfun : (id * fun x : ℝ => 1 - x) = (fun x : ℝ => x * (1 - x)) := rfl
    rw [hfun] at hmul
    convert hmul using 1
    simp only [id_eq]; ring
  have hsq : HasDerivAt Real.sqrt (1 / (2 * √(t * (1 - t)))) (t * (1 - t)) :=
    Real.hasDerivAt_sqrt hprod.ne'
  have hcomp : HasDerivAt (fun x : ℝ => √(x * (1 - x)))
      (1 / (2 * √(t * (1 - t))) * (1 - 2 * t)) t := hsq.comp t hf
  convert hcomp using 1
  ring

private lemma hasDerivAt_igp_g {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun x : ℝ => 2 * Real.log 2 * √(x * (1 - x)) - Real.binEntropy x)
      (Real.log 2 * (1 - 2 * t) / √(t * (1 - t)) - (Real.log (1 - t) - Real.log t)) t := by
  have h1 := (hasDerivAt_sqrt_mul_one_sub ht0 ht1).const_mul (2 * Real.log 2)
  have h2 := hasDerivAt_binEntropy ht0 ht1
  convert h1.sub h2 using 1
  have hsq : √(t * (1 - t)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos ht0 (by linarith))).ne'
  field_simp [hsq]

private lemma hasDerivAt_igp_g' {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun x : ℝ => Real.log 2 * (1 - 2 * x) / √(x * (1 - x)) - (Real.log (1 - x) - Real.log x))
      ((1 / (t * (1 - t))) * (1 - Real.log 2 / (2 * √(t * (1 - t))))) t := by
  have h1t : 0 < 1 - t := by linarith
  have hprod : 0 < t * (1 - t) := mul_pos ht0 h1t
  have hsq_pos : 0 < √(t * (1 - t)) := Real.sqrt_pos.mpr hprod
  have hnum : HasDerivAt (fun x : ℝ => Real.log 2 * (1 - 2 * x)) (-2 * Real.log 2) t := by
    have h2x : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have h1 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub h2x
      simpa [Pi.sub_def] using h
    convert h1.const_mul (Real.log 2) using 1
    ring
  have hden := hasDerivAt_sqrt_mul_one_sub ht0 ht1
  have hdiv := hnum.div hden hsq_pos.ne'
  have hlog1 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - t)⁻¹ * (-1)) t :=
    (Real.hasDerivAt_log h1t.ne').comp t (hasDerivAt_one_sub t)
  have hlog2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
  have hlogs := hlog1.sub hlog2
  convert hdiv.sub hlogs using 1
  have hsq2 : √(t * (1 - t)) ^ 2 = t * (1 - t) := Real.sq_sqrt hprod.le
  field_simp [hsq_pos.ne', ht0.ne', h1t.ne']
  have hsq3 : √(t * (1 - t)) ^ 3 = t * (1 - t) * √(t * (1 - t)) := by
    calc √(t * (1 - t)) ^ 3 = √(t * (1 - t)) ^ 2 * √(t * (1 - t)) := by ring
      _ = t * (1 - t) * √(t * (1 - t)) := by rw [hsq2]
  rw [hsq3, hsq2]
  ring

/-- `h_e(t) ≤ 2 (ln 2) √(t(1-t))` for `t ∈ [0, 1]`. -/
theorem binEntropy_le_two_mul_log_two_sqrt {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Real.binEntropy t ≤ 2 * Real.log 2 * √(t * (1 - t)) := by
  set g : ℝ → ℝ := fun x => 2 * Real.log 2 * √(x * (1 - x)) - Real.binEntropy x
  set g' : ℝ → ℝ := fun x => Real.log 2 * (1 - 2 * x) / √(x * (1 - x)) - (Real.log (1 - x) - Real.log x)
  have hsym : ∀ x : ℝ, g (1 - x) = g x := fun x => by
    simp only [g, Real.binEntropy_one_sub]
    have : (1 - x) * (1 - (1 - x)) = x * (1 - x) := by ring
    rw [this]
  suffices hhalf : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ g x by
    rcases le_total t (1 / 2) with hle | hge
    · have := hhalf t ⟨ht.1, hle⟩; linarith
    · have := hhalf (1 - t) ⟨by linarith [ht.2], by linarith⟩
      rw [hsym] at this; linarith
  -- Inflection point `t₀ ∈ (0, 1/2)` where `√(t₀(1-t₀)) = (ln 2)/2`
  set c : ℝ := Real.log 2 / 2 with hc_def
  have hc_pos : 0 < c := by positivity
  have hc_lt : c < 1 / 2 := by
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    linarith [hc_def]
  have hdisc_pos : 0 < 1 - 4 * c ^ 2 := by nlinarith
  have hdisc_lt1 : √(1 - 4 * c ^ 2) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  set t₀ : ℝ := (1 - √(1 - 4 * c ^ 2)) / 2 with ht0_def
  have ht0_pos : 0 < t₀ := by linarith [ht0_def, hdisc_lt1]
  have ht0_lt_half : t₀ < 1 / 2 := by
    have : 0 < √(1 - 4 * c ^ 2) := Real.sqrt_pos.mpr hdisc_pos
    linarith [ht0_def]
  have ht0_prod : t₀ * (1 - t₀) = c ^ 2 := by
    have hsq : √(1 - 4 * c ^ 2) ^ 2 = 1 - 4 * c ^ 2 := Real.sq_sqrt hdisc_pos.le
    rw [ht0_def]
    nlinarith [hsq]
  -- Continuity of `g` on `ℝ`
  have hbe_cont : Continuous Real.binEntropy := by
    have h_eq : Real.binEntropy = fun x => Real.negMulLog x + Real.negMulLog (1 - x) := by
      ext x; exact Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub x
    rw [h_eq]
    exact Real.continuous_negMulLog.add
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
  have hg_cont : Continuous g := by
    refine Continuous.sub ?_ hbe_cont
    exact continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_id.mul (continuous_const.sub continuous_id)))
  -- Endpoint values `g 0 = 0`, `g (1/2) = 0`, `g' (1/2) = 0`
  have hg0 : g 0 = 0 := by simp [g]
  have hghalf : g (1 / 2) = 0 := by
    simp only [g]
    have h1 : √((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2 : Real.binEntropy (1 / 2) = Real.log 2 := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      norm_num [Real.negMulLog]
      rw [Real.log_div one_ne_zero (by norm_num), Real.log_one]; ring
    rw [h1, h2]; ring
  have hg'half : g' (1 / 2) = 0 := by
    simp only [g']
    norm_num
  -- Part 1: On `[t₀, 1/2]`, `g'' ≥ 0`, so `g'` is monotone, hence `g' ≤ 0`, so `g` is antitone, hence `g ≥ 0`
  have hg'_mono : MonotoneOn g' (Set.Icc t₀ (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t₀ (1 / 2))
    · intro x hx
      exact (hasDerivAt_igp_g' (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_igp_g' (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_igp_g' (by linarith [hx.1]) (by linarith [hx.2])).deriv]
      have hprod_ge : c ^ 2 ≤ x * (1 - x) := by nlinarith [ht0_prod, hx.1, hx.2]
      have hsqrt_ge : c ≤ √(x * (1 - x)) := by
        rw [← Real.sqrt_sq hc_pos.le]
        exact Real.sqrt_le_sqrt hprod_ge
      have hsqrt_pos : 0 < √(x * (1 - x)) := lt_of_lt_of_le hc_pos hsqrt_ge
      have hprod_pos : 0 < x * (1 - x) := mul_pos (by linarith [hx.1]) (by linarith [hx.2])
      have hbr : 0 ≤ 1 - Real.log 2 / (2 * √(x * (1 - x))) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith [hc_def, hsqrt_ge]
      exact mul_nonneg (by positivity) hbr
  have hg_anti : AntitoneOn g (Set.Icc t₀ (1 / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t₀ (1 / 2))
    · exact hg_cont.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_igp_g (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_igp_g (by linarith [hx.1]) (by linarith [hx.2])).deriv]
      calc g' x ≤ g' (1 / 2) := hg'_mono ⟨hx.1.le, hx.2.le⟩ ⟨ht0_lt_half.le, le_rfl⟩ hx.2.le
        _ = 0 := hg'half
  have hpart1 : ∀ x ∈ Set.Icc t₀ (1 / 2), 0 ≤ g x := fun x hx => by
    calc (0 : ℝ) = g (1 / 2) := hghalf.symm
      _ ≤ g x := hg_anti hx ⟨ht0_lt_half.le, le_rfl⟩ hx.2
  have hgt0 : 0 ≤ g t₀ := hpart1 t₀ ⟨le_rfl, ht0_lt_half.le⟩
  -- Part 2: On `(0, t₀)`, `g'' ≤ 0`, so `g'` is antitone; by MVT, `g ≥ 0` on `[0, t₀]`
  have hg'_anti : AntitoneOn g' (Set.Ioo 0 t₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 t₀)
    · intro x hx
      exact (hasDerivAt_igp_g' hx.1 (by linarith [hx.2])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hasDerivAt_igp_g' hx.1 (by linarith [hx.2])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hasDerivAt_igp_g' hx.1 (by linarith [hx.2])).deriv]
      have hprod_le : x * (1 - x) ≤ c ^ 2 := by nlinarith [ht0_prod, hx.1, hx.2]
      have hsqrt_le : √(x * (1 - x)) ≤ c := by
        rw [← Real.sqrt_sq hc_pos.le]
        exact Real.sqrt_le_sqrt hprod_le
      have hprod_pos : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
      have hsqrt_pos : 0 < √(x * (1 - x)) := Real.sqrt_pos.mpr hprod_pos
      have hbr : 1 - Real.log 2 / (2 * √(x * (1 - x))) ≤ 0 := by
        rw [sub_nonpos, one_le_div (by positivity)]
        linarith [hc_def, hsqrt_le]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hbr
  intro x hx
  rcases le_total t₀ x with hge | hle
  · exact hpart1 x ⟨hge, hx.2⟩
  · rcases hx.1.eq_or_lt with rfl | hx_pos
    · rw [hg0]
    rcases hle.eq_or_lt with rfl | hx_lt
    · exact hgt0
    by_contra hneg
    push Not at hneg
    obtain ⟨c₁, ⟨hc1_0, hc1_x⟩, hc1_eq⟩ := exists_hasDerivAt_eq_slope g g' hx_pos
      hg_cont.continuousOn (fun y hy => hasDerivAt_igp_g hy.1 (by linarith [hy.2]))
    obtain ⟨c₂, ⟨hc2_x, hc2_t0⟩, hc2_eq⟩ := exists_hasDerivAt_eq_slope g g' hx_lt
      hg_cont.continuousOn (fun y hy => hasDerivAt_igp_g (by linarith [hy.1]) (by linarith [hy.2]))
    have h1_neg : g' c₁ < 0 := by
      rw [hc1_eq, hg0, sub_zero, sub_zero]
      exact div_neg_of_neg_of_pos hneg hx_pos
    have h2_pos : 0 < g' c₂ := by
      rw [hc2_eq]
      exact div_pos (by linarith) (by linarith)
    have hle' : g' c₂ ≤ g' c₁ :=
      hg'_anti ⟨hc1_0, by linarith⟩ ⟨by linarith, hc2_t0⟩ (by linarith)
    linarith

/-- Bit-valued form: `h(t) ≤ 2 √(t(1-t))` for `t ∈ [0, 1]`. -/
theorem binaryEntropy_le_two_sqrt {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    binaryEntropy t ≤ 2 * √(t * (1 - t)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := binEntropy_le_two_mul_log_two_sqrt ht
  rw [← binaryEntropy_mul_log_two ht] at h
  have : 2 * Real.log 2 * √(t * (1 - t)) = (2 * √(t * (1 - t))) * Real.log 2 := by ring
  rw [this] at h
  exact le_of_mul_le_mul_right h hlog2

/-- `K(x, y) / ln 2 ≤ 2 √(xy)` for `x, y ≥ 0`. -/
theorem K_div_log_two_le_two_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    K x y / Real.log 2 ≤ 2 * √(x * y) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases (add_nonneg hx hy).eq_or_lt with h0 | hs
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0; simp [K]
  · set t := y / (x + y) with ht_def
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hy hs.le, (div_le_one hs).mpr (by linarith)⟩
    have h1t : 1 - t = x / (x + y) := by
      rw [ht_def]; field_simp [hs.ne']; ring
    have hK_eq : K x y = (x + y) * Real.binEntropy t := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1t, ht_def]
      unfold K Real.negMulLog
      have ht_eq : (x + y) * (-(y / (x + y)) * Real.log (y / (x + y))) =
          -y * Real.log y + y * Real.log (x + y) := by
        rcases hy.eq_or_lt with rfl | hypos
        · simp
        · rw [Real.log_div hypos.ne' hs.ne']
          field_simp [hs.ne']; ring
      have h1t_eq : (x + y) * (-(x / (x + y)) * Real.log (x / (x + y))) =
          -x * Real.log x + x * Real.log (x + y) := by
        rcases hx.eq_or_lt with rfl | hxpos
        · simp
        · rw [Real.log_div hxpos.ne' hs.ne']
          field_simp [hs.ne']; ring
      rw [mul_add, ht_eq, h1t_eq]
      ring
    have hbe := binEntropy_le_two_mul_log_two_sqrt ht
    have hsq : (x + y) * √(t * (1 - t)) = √(x * y) := by
      rw [h1t, ht_def]
      have : y / (x + y) * (x / (x + y)) = (x * y) / (x + y) ^ 2 := by
        field_simp [hs.ne']
      rw [this, Real.sqrt_div (mul_nonneg hx hy), Real.sqrt_sq hs.le]
      field_simp [hs.ne']
    rw [div_le_iff₀ hlog2, hK_eq]
    calc (x + y) * Real.binEntropy t
        ≤ (x + y) * (2 * Real.log 2 * √(t * (1 - t))) :=
          mul_le_mul_of_nonneg_left hbe hs.le
      _ = 2 * ((x + y) * √(t * (1 - t))) * Real.log 2 := by ring
      _ = 2 * √(x * y) * Real.log 2 := by rw [hsq]

/-- AM–GM helper: `√(a * b) ≤ (a + b) / 2` for `a, b ≥ 0`. -/
private lemma sqrt_mul_le_avg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith [sq_nonneg (a - b)]

private lemma two_mul_sqrt_eq {u : ℝ} :
    2 * √u = √(4 * u) := by
  rw [show (4 : ℝ) * u = 2 ^ 2 * u by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

/-- For a fair slice (`σ = 1/2`), `H(S | V₁, V₂, Y) ≤ max (P(Y=0)) (P(Y=1))`. -/
theorem slice_fair_condEntS_le_max (sl : SliceLaw) (hσ : sl.σ = 1 / 2) :
    sl.condEntS ≤ max (1 - ((1 - sl.σ) * sl.α + sl.σ * sl.δ)) ((1 - sl.σ) * sl.α + sl.σ * sl.δ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hα0, hα1⟩ := sl.hα
  obtain ⟨hβ0, hβ1⟩ := sl.hβ
  obtain ⟨hγ0, hγ1⟩ := sl.hγ
  obtain ⟨hδ0, hδ1⟩ := sl.hδ
  have hcond : sl.condEntS =
      K ((1 - sl.σ) * (1 - sl.α) * (1 - sl.β)) (sl.σ * (1 - sl.δ) * (1 - sl.γ)) / Real.log 2 +
      K ((1 - sl.σ) * sl.α * sl.β) (sl.σ * sl.δ * sl.γ) / Real.log 2 := by
    have h := slice_condEntS_mul_log_two sl
    rw [← add_div, eq_div_iff hlog2.ne']
    exact h
  rw [hcond, hσ]
  have h0 := K_div_log_two_le_two_sqrt
    (show 0 ≤ (1 - 1 / 2 : ℝ) * (1 - sl.α) * (1 - sl.β) by nlinarith)
    (show 0 ≤ (1 / 2 : ℝ) * (1 - sl.δ) * (1 - sl.γ) by nlinarith)
  have h1 := K_div_log_two_le_two_sqrt
    (show 0 ≤ (1 - 1 / 2 : ℝ) * sl.α * sl.β by nlinarith)
    (show 0 ≤ (1 / 2 : ℝ) * sl.δ * sl.γ by nlinarith)
  have hprod0 : 2 * √(((1 - 1 / 2 : ℝ) * (1 - sl.α) * (1 - sl.β)) * ((1 / 2 : ℝ) * (1 - sl.δ) * (1 - sl.γ))) =
      √((1 - sl.α) * (1 - sl.δ)) * √((1 - sl.γ) * (1 - sl.β)) := by
    rw [two_mul_sqrt_eq, ← Real.sqrt_mul (by nlinarith : 0 ≤ (1 - sl.α) * (1 - sl.δ))]
    congr 1; ring
  have hprod1 : 2 * √(((1 - 1 / 2 : ℝ) * sl.α * sl.β) * ((1 / 2 : ℝ) * sl.δ * sl.γ)) =
      √(sl.α * sl.δ) * √(sl.γ * sl.β) := by
    rw [two_mul_sqrt_eq, ← Real.sqrt_mul (by nlinarith : 0 ≤ sl.α * sl.δ)]
    congr 1; ring
  have ham0a := sqrt_mul_le_avg (show 0 ≤ 1 - sl.α by linarith) (show 0 ≤ 1 - sl.δ by linarith)
  have ham0b := sqrt_mul_le_avg (show 0 ≤ 1 - sl.γ by linarith) (show 0 ≤ 1 - sl.β by linarith)
  have ham1a := sqrt_mul_le_avg hα0 hδ0
  have ham1b := sqrt_mul_le_avg hγ0 hβ0
  have hmul0 : √((1 - sl.α) * (1 - sl.δ)) * √((1 - sl.γ) * (1 - sl.β)) ≤
      ((1 - sl.α + (1 - sl.δ)) / 2) * ((1 - sl.γ + (1 - sl.β)) / 2) :=
    mul_le_mul ham0a ham0b (Real.sqrt_nonneg _) (by linarith)
  have hmul1 : √(sl.α * sl.δ) * √(sl.γ * sl.β) ≤
      ((sl.α + sl.δ) / 2) * ((sl.γ + sl.β) / 2) :=
    mul_le_mul ham1a ham1b (Real.sqrt_nonneg _) (by linarith)
  set m := max (1 - ((1 - (1 / 2 : ℝ)) * sl.α + 1 / 2 * sl.δ))
      ((1 - (1 / 2 : ℝ)) * sl.α + 1 / 2 * sl.δ)
  have hm0 : (1 - sl.α + (1 - sl.δ)) / 2 ≤ m := by
    have : (1 - sl.α + (1 - sl.δ)) / 2 = 1 - ((1 - (1 / 2 : ℝ)) * sl.α + 1 / 2 * sl.δ) := by ring
    rw [this]; exact le_max_left _ _
  have hm1 : (sl.α + sl.δ) / 2 ≤ m := by
    have : (sl.α + sl.δ) / 2 = (1 - (1 / 2 : ℝ)) * sl.α + 1 / 2 * sl.δ := by ring
    rw [this]; exact le_max_right _ _
  have hsum_idle : (1 - sl.γ + (1 - sl.β)) / 2 + (sl.γ + sl.β) / 2 = 1 := by ring
  nlinarith [h0, h1, hprod0, hprod1, hmul0, hmul1,
    mul_le_mul_of_nonneg_right hm0 (show 0 ≤ (1 - sl.γ + (1 - sl.β)) / 2 by linarith),
    mul_le_mul_of_nonneg_right hm1 (show 0 ≤ (sl.γ + sl.β) / 2 by linarith)]

/-- `h(m) + m - 1 ≤ log₂(3/2)` for all `m ∈ [0, 1]` (attained at `m = 2/3`). -/
theorem binaryEntropy_add_sub_one_le {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    binaryEntropy m + m - 1 ≤ log2 (3 / 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold log2
  rw [le_div_iff₀ hlog2]
  have hbe := binaryEntropy_mul_log_two hm
  have t1 := sub_le_mul_log_sub hm.1 (show (0 : ℝ) < 2 / 3 by norm_num)
  have t2 := sub_le_mul_log_sub (show 0 ≤ 1 - m by linarith [hm.2]) (show (0 : ℝ) < 1 / 3 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at t1 t2
  rw [Real.log_one] at t2
  rw [Real.log_div (by norm_num) (by norm_num)]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] at hbe
  unfold Real.negMulLog at hbe
  nlinarith [hbe, t1, t2]

/-- Fair-slice IGP upper bound: if `σ = 1/2`, then `H(Y) - 1 + H(S | V₁, V₂, Y) ≤ log₂(3/2)`. -/
theorem slice_fair_igp_le (sl : SliceLaw) (hσ : sl.σ = 1 / 2) :
    sl.entY - 1 + sl.condEntS ≤ log2 (3 / 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hα0, hα1⟩ := sl.hα
  obtain ⟨hδ0, hδ1⟩ := sl.hδ
  set p1 := (1 - sl.σ) * sl.α + sl.σ * sl.δ with hp1_def
  have hp1 : p1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hp1_def, hσ]; constructor <;> nlinarith
  set m := max (1 - p1) p1
  have hm : m ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact le_trans hp1.1 (le_max_right _ _)
    · exact max_le (by linarith [hp1.1]) hp1.2
  have hentY : sl.entY = binaryEntropy m := by
    have h1 := slice_entY_mul_log_two sl
    have hbe_m : binaryEntropy m * Real.log 2 = Real.binEntropy m := binaryEntropy_mul_log_two hm
    have hbin_eq : Real.binEntropy p1 = Real.binEntropy m := by
      rcases le_total (1 - p1) p1 with hle | hge
      · rw [show m = p1 from max_eq_right hle]
      · rw [show m = 1 - p1 from max_eq_left hge, Real.binEntropy_one_sub]
    nlinarith [h1, hbe_m, hbin_eq]
  have hcond := slice_fair_condEntS_le_max sl hσ
  have hmax := binaryEntropy_add_sub_one_le hm
  linarith

end InfoTheory.PaperProofs.MacSwitchCgpGolden
