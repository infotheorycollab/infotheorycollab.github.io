import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.Curve

/-! Interpolation of the extension cost along a spectral ray. -/

noncomputable section
namespace InfoTheory.PaperProofs.QubitPrivateQuantumGap
open Matrix InfoTheory.PaperProofs.SuperactivationQubitChannels
open scoped Matrix ComplexOrder ComplexConjugate Kronecker

section
variable {V : Frame} (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1) (q : Tail)

lemma ray_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (i : Fin 4) : 0 ≤ q.ray t i := by
  fin_cases i
  · change 0 ≤ 1 - t; linarith
  · exact mul_nonneg h0 (sq_nonneg _)
  · exact mul_nonneg h0 (sq_nonneg _)
  · exact mul_nonneg h0 (sq_nonneg _)

lemma ray_sum (t : ℝ) : ∑ i, q.ray t i = 1 := by
  rw [Fin.sum_univ_four]
  change (1 - t) + t * q.a^2 + t * q.b^2 + t * q.c^2 = 1
  linear_combination t * q.sum

lemma ray_state (hV : Vᴴ * V = 1) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    IsState (mixJ V (q.ray t)) := mix_state hV (ray_nonneg q h0 h1) (ray_sum q t)

lemma ray_combo (V : Frame) (x a w : ℝ) : mixJ V (q.ray (w * x + (1 - w) * a)) =
    (w:ℂ) • mixJ V (q.ray x) + ((1 - w : ℝ):ℂ) • mixJ V (q.ray a) := by
  rw [← mix_combo]
  congr 1
  funext i
  fin_cases i
  · change 1 - (w * x + (1 - w) * a) = w * (1 - x) + (1 - w) * (1 - a); ring
  · change (w * x + (1 - w) * a) * q.a^2 = w * (x * q.a^2) + (1 - w) * (a * q.a^2); ring
  · change (w * x + (1 - w) * a) * q.b^2 = w * (x * q.b^2) + (1 - w) * (a * q.b^2); ring
  · change (w * x + (1 - w) * a) * q.c^2 = w * (x * q.c^2) + (1 - w) * (a * q.c^2); ring

lemma ray_entropy (hV : Vᴴ * V = 1) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    S (mixJ V (q.ray t)) = hb t + t * q.H := by
  rw [mix_S hV, Fin.sum_univ_four, hb_eq h0 h1]
  change negPLogP (1 - t) + negPLogP (t * q.a^2) + negPLogP (t * q.b^2) + negPLogP (t * q.c^2) = _
  rw [ent_prod h0 (sq_nonneg _), ent_prod h0 (sq_nonneg _), ent_prod h0 (sq_nonneg _), Tail.H]
  linear_combination negPLogP t * q.sum

include hV hV' in
/-- The extendibility functional along the ray. -/
lemma ray_f {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Filter.f (mixJ V (q.ray t)) = (q.y t - 4 * (trL (mixJ V (q.ray t))).det.re) / 2 := by
  have hd : (mixJ V (q.ray t)).det.re = (t^2 * (q.a * q.b * q.c)^2) * (t * (1 - t)) := by
    rw [mix_det hV hV', Fin.prod_univ_four]
    change (1 - t) * (t * q.a^2) * (t * q.b^2) * (t * q.c^2) = _
    ring
  have hr : Real.sqrt ((t^2 * (q.a * q.b * q.c)^2) * (t * (1 - t))) =
      t * (q.a * q.b * q.c) * Real.sqrt (t * (1 - t)) := by
    rw [← mul_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg h0
      (mul_nonneg (mul_nonneg q.ha q.hb) q.hc))]
  have hs : (mixJ V (q.ray t) * mixJ V (q.ray t)).trace.re =
      (1 - t)^2 + t^2 * (q.a^4 + q.b^4 + q.c^4) := by
    rw [mix_sq hV, Fin.sum_univ_four]
    change (1 - t)^2 + (t * q.a^2)^2 + (t * q.b^2)^2 + (t * q.c^2)^2 = _
    ring
  rw [Filter.f, Complex.sub_re, (qubit_entries (ray_state q hV h0 h1).right).2.1, hs, hd, hr,
    Tail.y]
  ring

lemma ray_cont (V : Frame) : Continuous fun t => mixJ V (q.ray t) := by
  have hr : Continuous q.ray := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · change Continuous fun t : ℝ => 1 - t; fun_prop
    · change Continuous fun t : ℝ => t * q.a^2; fun_prop
    · change Continuous fun t : ℝ => t * q.b^2; fun_prop
    · change Continuous fun t : ℝ => t * q.c^2; fun_prop
  unfold mixJ
  refine (continuous_const.matrix_mul (Continuous.matrix_diagonal ?_)).matrix_mul continuous_const
  exact continuous_pi fun i => Complex.continuous_ofReal.comp ((continuous_apply i).comp hr)

include hV hV' in
/-- A boundary point of extendibility exists between a non-extendible parameter and `A`. -/
lemma boundary_point (chen : ChenCriterion) {p : ℝ} (h0 : 0 < p) (hpA : p < q.A)
    (hf : Filter.f (mixJ V (q.ray p)) < 0) :
    ∃ a, p < a ∧ a ≤ q.A ∧ Piece (mixJ V (q.ray a)) 0 ∧
      4 * (trL (mixJ V (q.ray a))).det.re = q.y a := by
  have hA1 : q.A ≤ 1 := q.A_le.trans (by norm_num)
  have hfA : 0 ≤ Filter.f (mixJ V (q.ray q.A)) := by
    rw [ray_f hV hV' q q.A_pos.le hA1, q.y_A]
    have := det_le (ray_state q hV q.A_pos.le hA1).right
    linarith
  have hc : ContinuousOn (fun t => Filter.f (mixJ V (q.ray t))) (Set.Icc p q.A) :=
    (Filter.f_cont.comp (ray_cont q V)).continuousOn
  obtain ⟨a, ha, haz⟩ := intermediate_value_Icc hpA.le hc ⟨hf.le, hfA⟩
  simp only at haz
  have hpa : p < a := by
    refine lt_of_le_of_ne ha.1 ?_
    rintro rfl
    exact hf.ne haz
  have ha0 : 0 ≤ a := h0.le.trans ha.1
  refine ⟨a, hpa, ha.2, piece_of_Ext (chen _ (ray_state q hV ha0 (ha.2.trans hA1)) haz.ge), ?_⟩
  rw [ray_f hV hV' q ha0 (ha.2.trans hA1)] at haz
  linarith

/-- The boundary entropy lies above the chord from `(x, h(x))` to `(A, 1)`. -/
lemma boundary_entropy {x a : ℝ} (hx : 2/25 ≤ x) (hxa : x < a) (haA : a ≤ q.A) :
    1 - (q.A - a) * ((1 - hb x) / (q.A - x)) ≤ phi (q.y a) := by
  have hA := q.A_le
  have hd : 0 < q.A - x := by linarith
  set l := (a - x) / (q.A - x) with hl
  have l0 : 0 ≤ l := div_nonneg (by linarith) hd.le
  have l1 : l ≤ 1 := by rw [hl, div_le_one hd]; linarith
  have ha : (1 - l) * x + l * q.A = a := by rw [hl]; field_simp; ring
  have hy := q.y_concave.2 (x := x) ⟨hx, by linarith⟩ (y := q.A) ⟨by linarith, hA⟩
    (sub_nonneg.mpr l1) l0 (by ring)
  simp only [smul_eq_mul] at hy
  rw [ha, q.y_A] at hy
  have hyx := q.y_ge (t := x) (by linarith)
  have hz0 : 0 ≤ 4 * (x * (1 - x)) := by nlinarith
  have hz1 : 4 * (x * (1 - x)) ≤ 1 := by nlinarith [sq_nonneg (2 * x - 1)]
  have hp := phi_concave.2 (x := 4 * (x * (1 - x))) ⟨hz0, hz1⟩ (y := 1) ⟨zero_le_one, le_rfl⟩
    (sub_nonneg.mpr l1) l0 (by ring)
  simp only [smul_eq_mul] at hp
  rw [phi_param (by linarith), phi_one] at hp
  have hle : (1 - l) * (4 * (x * (1 - x))) + l * 1 ≤ q.y a :=
    le_trans (add_le_add (mul_le_mul_of_nonneg_left hyx (sub_nonneg.mpr l1)) le_rfl) hy
  refine le_trans (le_of_eq ?_) (hp.trans (phi_mono ?_ hle))
  · rw [hl]; field_simp; ring
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr l1) hz0) (by linarith)

include hV in
/-- Basic bound at the state itself. -/
theorem gap_basic (chen : ChenCriterion) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Piece (mixJ V (q.ray p)) (max (conditional (mixJ V (q.ray p))) 0 + min (p * q.H) (1 - hb p)) := by
  have hs := piece_split chen hV (ray_nonneg q h0 h1) (ray_sum q p)
  have h2 : 1 - q.ray p 0 = p := by change 1 - (1 - p) = p; ring
  rw [h2] at hs
  refine hs.mono ?_
  have hS1 : S (trL (mixJ V (q.ray p))) ≤ 1 := by
    rw [S_qubit (ray_state q hV h0 h1).right]; exact phi_le_one _
  rw [conditional, ray_entropy q hV h0 h1]
  have hH : 0 ≤ q.H := by
    have hc := q.sum
    have nn (z : ℝ) (hz : z^2 ≤ 1) : 0 ≤ negPLogP (z^2) := by
      rw [negPLogP_eq (sq_nonneg z)]
      exact div_nonneg (Real.negMulLog_nonneg (sq_nonneg z) hz) log2_pos.le
    exact add_nonneg (add_nonneg (nn _ (by nlinarith [sq_nonneg q.b, sq_nonneg q.c]))
      (nn _ (by nlinarith [sq_nonneg q.a, sq_nonneg q.c])))
      (nn _ (by nlinarith [sq_nonneg q.a, sq_nonneg q.b]))
  have hpH := mul_nonneg h0 hH
  have hb1 := hb_le_one p
  have hm : 0 ≤ min (p * q.H) (1 - hb p) := le_min hpH (by linarith)
  have hmax := le_max_left (S (trL (mixJ V (q.ray p))) - (hb p + p * q.H)) 0
  have hmax0 := le_max_right (S (trL (mixJ V (q.ray p))) - (hb p + p * q.H)) 0
  refine max_le ?_ (add_nonneg hmax0 hm)
  rcases min_cases (p * q.H) (1 - hb p) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

include hV hV' in
/-- Interpolated bound. -/
theorem gap_interp (chen : ChenCriterion) {p x : ℝ} (hx : 2/25 ≤ x) (hxp : x ≤ p)
    (hpA : p < q.A) (hf : Filter.f (mixJ V (q.ray p)) < 0) :
    Piece (mixJ V (q.ray p)) (max (conditional (mixJ V (q.ray p))) 0 +
      max ((q.A - p) * ((1 - hb x) / (q.A - x)) - max (1 - hb p - p * q.H) 0) 0) := by
  have h0 : 0 < p := by linarith
  have hA := q.A_le
  obtain ⟨a, hpa, haA, hPa, hdet⟩ := boundary_point hV hV' q chen h0 hpA hf
  have hx0 : 0 ≤ x := by linarith
  have hx1 : x ≤ 1 := by linarith
  have ha0 : 0 ≤ a := by linarith
  have ha1 : a ≤ 1 := by linarith
  have hd : 0 < a - x := by linarith
  have hD : 0 < q.A - x := by linarith
  set w := (a - p) / (a - x) with hw
  have w0 : 0 ≤ w := div_nonneg (by linarith) hd.le
  have w1 : w ≤ 1 := by rw [hw, div_le_one hd]; linarith
  have hwm : w * (a - x) = a - p := div_mul_cancel₀ _ hd.ne'
  have hpw : w * x + (1 - w) * a = p := by linear_combination -hwm
  have hs := piece_split chen hV (ray_nonneg q hx0 hx1) (ray_sum q x)
  have h2 : 1 - q.ray x 0 = x := by change 1 - (1 - x) = x; ring
  rw [h2] at hs
  have hJ := ray_combo q V x a w
  rw [hpw] at hJ
  have hP := (hs.scale w0).add (hPa.scale (sub_nonneg.mpr w1))
  rw [← hJ, mul_zero, add_zero] at hP
  refine hP.mono ?_
  have hStx := ray_state q hV hx0 hx1
  have hSta := ray_state q hV ha0 ha1
  have hSx : S (trL (mixJ V (q.ray x))) ≤ 1 := by rw [S_qubit hStx.right]; exact phi_le_one _
  have hSa : 1 - (q.A - a) * ((1 - hb x) / (q.A - x)) ≤ S (trL (mixJ V (q.ray a))) := by
    rw [S_qubit hSta.right, hdet]
    exact boundary_entropy q hx (by linarith) haA
  have hSp : w * S (trL (mixJ V (q.ray x))) + (1 - w) * S (trL (mixJ V (q.ray a))) ≤
      S (trL (mixJ V (q.ray p))) := by
    have := S_mix hStx.right hSta.right w0 w1
    have ht : trL (mixJ V (q.ray p)) = (w:ℂ) • trL (mixJ V (q.ray x)) +
        ((1 - w : ℝ):ℂ) • trL (mixJ V (q.ray a)) := by
      rw [hJ]
      ext i j
      simp [trL]; ring
    rw [ht]; exact this
  rw [conditional, ray_entropy q hV h0.le (by linarith)]
  have hbx := hb_le_one x
  set L := (1 - hb x) / (q.A - x) with hL
  have L0 : 0 ≤ L := div_nonneg (by linarith) hD.le
  have hLe : 1 - hb x = L * (q.A - x) := by rw [hL]; field_simp
  generalize S (trL (mixJ V (q.ray x))) = sx at *
  generalize S (trL (mixJ V (q.ray a))) = sa at *
  generalize S (trL (mixJ V (q.ray p))) = sp at *
  have hr1 := le_max_left (sp - (hb p + p * q.H)) 0
  have hr2 := le_max_right (sp - (hb p + p * q.H)) 0
  have hr3 := le_max_left ((q.A - p) * L - max (1 - hb p - p * q.H) 0) 0
  have hr4 := le_max_right ((q.A - p) * L - max (1 - hb p - p * q.H) 0) 0
  rcases le_total sx (hb x) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]; linarith
  rw [max_eq_left (sub_nonneg.mpr h)]
  have hid : w * (q.A - x) + (1 - w) * (q.A - a) = q.A - p := by linear_combination -hpw
  have hB1 : w * (sx - hb x) ≤ (q.A - p) * L := by
    have e1 : w * (sx - hb x) ≤ w * (L * (q.A - x)) := by
      rw [← hLe]; exact mul_le_mul_of_nonneg_left (by linarith) w0
    have e2 : 0 ≤ (1 - w) * (q.A - a) * L :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr w1) (by linarith)) L0
    calc w * (sx - hb x) ≤ w * (L * (q.A - x)) + (1 - w) * (q.A - a) * L := by linarith
      _ = (w * (q.A - x) + (1 - w) * (q.A - a)) * L := by ring
      _ = _ := by rw [hid]
  have hB2 : w * (sx - hb x) - (sp - (hb p + p * q.H)) ≤
      (q.A - p) * L - (1 - hb p - p * q.H) := by
    have e1 := mul_le_mul_of_nonneg_left hSa (sub_nonneg.mpr w1)
    have e2 : w * hb x = w - w * (L * (q.A - x)) := by rw [← hLe]; ring
    have e3 : (w * (q.A - x) + (1 - w) * (q.A - a)) * L = (q.A - p) * L := by rw [hid]
    nlinarith
  rcases le_total (1 - hb p - p * q.H) 0 with hE | hE
  · rw [max_eq_right hE] at hr3 ⊢; linarith
  · rw [max_eq_left hE] at hr3 ⊢; linarith
end

/-- The one-variable inequality that finishes the uniform bound. -/
def ScalarBound (C : ℝ) : Prop := 0 ≤ C ∧ ∀ (q : Tail) (p : ℝ), 0 < p → p < q.A →
  p * q.H ≤ C ∨ 1 - hb p ≤ C ∨ ∃ x, 2/25 ≤ x ∧ x ≤ p ∧
    (q.A - p) * ((1 - hb x) / (q.A - x)) - max (1 - hb p - p * q.H) 0 ≤ C

/-- State-level ceiling. -/
theorem piece_ceiling (chen : ChenCriterion) {C : ℝ} (hC : ScalarBound C) {J : Joint}
    (h : IsState J) : Piece J (max (conditional J) 0 + C) := by
  by_cases hf : 0 ≤ Filter.f J
  · exact (piece_of_Ext (chen J h hf)).mono (add_nonneg (le_max_right _ _) hC.1)
  obtain ⟨V, w, hV, hV', w0, w1, wm, rfl⟩ := exists_mix h
  have hws := w1
  rw [Fin.sum_univ_four] at hws
  set p := 1 - w 0 with hp
  have hp0 : 0 ≤ p := by linarith [w0 1, w0 2, w0 3]
  obtain ⟨q, hq⟩ : ∃ q : Tail, w = q.ray p := by
    rcases hp0.eq_or_lt with hz | hpos
    · refine ⟨⟨1, 0, 0, by norm_num, le_rfl, le_rfl, by norm_num⟩, ?_⟩
      funext i
      have h1 := w0 1; have h2 := w0 2; have h3 := w0 3
      fin_cases i
      · change w 0 = 1 - p; linarith
      · change w 1 = p * _; rw [← hz, zero_mul]; linarith
      · change w 2 = p * _; rw [← hz, zero_mul]; linarith
      · change w 3 = p * _; rw [← hz, zero_mul]; linarith
    · have sq (i) : Real.sqrt (w i / p) ^ 2 = w i / p := Real.sq_sqrt (div_nonneg (w0 i) hp0)
      refine ⟨⟨Real.sqrt (w 1 / p), Real.sqrt (w 2 / p), Real.sqrt (w 3 / p), Real.sqrt_nonneg _,
        Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_⟩, ?_⟩
      · rw [sq, sq, sq, ← add_div, ← add_div, div_eq_one_iff_eq hpos.ne']; linarith
      · funext i
        have hm (i) : p * (w i / p) = w i := mul_div_cancel₀ _ hpos.ne'
        fin_cases i
        · change w 0 = 1 - p; linarith
        · change w 1 = p * Real.sqrt (w 1 / p)^2; rw [sq, hm]
        · change w 2 = p * Real.sqrt (w 2 / p)^2; rw [sq, hm]
        · change w 3 = p * Real.sqrt (w 3 / p)^2; rw [sq, hm]
  have hp1 : p ≤ 1 := by linarith [w0 0]
  have hw0 : w 0 = 1 - p := by rw [hp]; ring
  have hord : ∀ i, q.ray p i ≤ 1 - p := by rw [← hq, ← hw0]; exact wm
  rw [hq] at hf h ⊢
  rw [not_le] at hf
  have hbas := gap_basic hV q chen hp0 hp1
  rcases hp0.eq_or_lt with hz | hpos
  · refine hbas.mono (add_le_add le_rfl ((min_le_left _ _).trans ?_))
    rw [← hz, zero_mul]; exact hC.1
  have hy : q.y p < 1 := by
    rw [ray_f hV hV' q hp0 hp1] at hf
    have := det_le h.right
    linarith
  have hpA := q.lt_A hpos hp1 hy (hord 1) (hord 2) (hord 3)
  rcases hC.2 q p hpos hpA with h1 | h1 | ⟨x, hx, hxp, h1⟩
  · exact hbas.mono (add_le_add le_rfl ((min_le_left _ _).trans h1))
  · exact hbas.mono (add_le_add le_rfl ((min_le_right _ _).trans h1))
  · exact (gap_interp hV hV' q chen hx hxp hpA hf).mono (add_le_add le_rfl (max_le h1 hC.1))

end InfoTheory.PaperProofs.QubitPrivateQuantumGap
