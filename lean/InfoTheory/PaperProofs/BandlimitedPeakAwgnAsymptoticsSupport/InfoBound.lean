import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Info

/-! # Second-order lower bound on the information of a centered block alphabet -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

lemma log_one_add_le' {w : ℝ} (hw : -1 < w) :
    Real.log (1 + w) ≤ w - w ^ 2 / 2 + w ^ 3 / 3 := by
  rcases le_total 0 w with h | h
  · exact log_one_add_le h
  set f : ℝ → ℝ := fun y => y - y ^ 2 / 2 + y ^ 3 / 3 - Real.log (1 + y) with hf
  have hd : ∀ x : ℝ, -1 < x → HasDerivAt f (x ^ 3 / (1 + x)) x := fun x hx => by
    have hp : (1 + x) ≠ 0 := by linarith
    have h1 := ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 3)
    have h2 := ((hasDerivAt_id x).const_add 1).log hp
    refine (h1.sub h2).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hm : AntitoneOn f (Icc w 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc w 0)
      (fun x hx => (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x (by linarith [hx.1])).deriv]
      have h3 : 0 < 1 + x := by linarith [hx.1]
      have h4 : x ^ 3 ≤ 0 := by
        have : x ^ 3 = x * x ^ 2 := by ring
        rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hx.2.le (sq_nonneg x)
      exact div_nonpos_of_nonpos_of_nonneg h4 h3.le
  have h5 := hm (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
  simp only [hf] at h5
  norm_num at h5
  linarith

/-- Polynomial bound for `x log x`, split so that only even moments remain. -/
lemma mul_log_le {q e : ℝ} (hq : 0 < q) (he : 0 < e) :
    q * Real.log q ≤ (q - 1) + (q - 1) ^ 2 / 2 + (e * (q - 1) ^ 2 + (q - 1) ^ 4 / e) / 12
      + (q - 1) ^ 4 / 3 := by
  set w := q - 1 with hw
  have hq' : q = 1 + w := by rw [hw]; ring
  have h1 := log_one_add_le' (w := w) (by linarith)
  have h2 : q * Real.log q ≤ (1 + w) * (w - w ^ 2 / 2 + w ^ 3 / 3) := by
    rw [hq']; exact mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : -(w ^ 3) * 2 ≤ e * w ^ 2 + w ^ 4 / e := by
    have h4 : 0 ≤ (e * w + w ^ 2) ^ 2 / e := by positivity
    have h5 : (e * w + w ^ 2) ^ 2 / e = e * w ^ 2 + 2 * w ^ 3 + w ^ 4 / e := by field_simp; ring
    rw [h5] at h4; linarith
  have h6 : (1 + w) * (w - w ^ 2 / 2 + w ^ 3 / 3) = w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 3 := by ring
  rw [h6] at h2
  linarith

variable {A : Type*} [Fintype A] [Nonempty A] {H : ℕ} {u : A → Fin H → ℝ}

lemma abs_ov_le {E : ℝ} (hE : ∀ a, en u a ≤ E) (a b : A) : |ov u a b| ≤ E := by
  have h1 : ∀ σ : ℝ, σ ^ 2 = 1 → σ * ov u a b ≤ E := fun σ hσ => by
    have h2 : 0 ≤ ∑ k, (u a k - σ * u b k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 : ∑ k, (u a k - σ * u b k) ^ 2 = en u a - 2 * (σ * ov u a b) + σ ^ 2 * en u b := by
      simp only [en, ov, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h3, hσ] at h2
    linarith [hE a, hE b]
  rw [abs_le]
  constructor
  · have := h1 (-1) (by norm_num); linarith
  · have := h1 1 (by norm_num); linarith

lemma sum_dt_eq_zero (hc : ∀ k, ∑ a, u a k = 0) (z : Fin H → ℝ) : ∑ a, dt u a z = 0 := by
  simp only [dt]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun k _ => by rw [← Finset.sum_mul, hc, zero_mul]

lemma sum_ov_eq_zero (hc : ∀ k, ∑ a, u a k = 0) : ∑ a, ∑ b, ov u a b = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [ov]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun k _ => by rw [← Finset.mul_sum, hc, mul_zero]

lemma integrable_dt (a : A) : Integrable (dt u a) (gs H) := by
  unfold dt
  refine integrable_finsetSum _ fun k _ => Integrable.const_mul ?_ _
  exact integrable_comp_coord (μ := fun _ => gaussianReal 0 1) (g := fun x => x) k
    ((memLp_id_gaussianReal' 1 (by norm_num)).integrable le_rfl)

lemma integral_dt (a : A) : ∫ z, dt u a z ∂(gs H) = 0 := by
  unfold dt
  rw [integral_finsetSum _ fun k _ => Integrable.const_mul (integrable_comp_coord
    (μ := fun _ => gaussianReal 0 1) (g := fun x => x) k
    ((memLp_id_gaussianReal' 1 (by norm_num)).integrable le_rfl)) _]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_const_mul, integral_comp_coord (μ := fun _ => gaussianReal 0 1) (g := fun x => x) k
    measurable_id]
  simp

lemma integrable_lr_dt (a : A) : Integrable (fun z => lr u a z * dt u a z) (gs H) := by
  have h2 := integrable_exp_linear (u a) 2
  refine ((h2.add (integrable_const 1))).mono'
    ((continuous_lr a).mul (continuous_dt a)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  set x := dt u a z with hx
  have he := en_nonneg (u := u) a
  have h3 : lr u a z ≤ Real.exp x := Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp x * |x| ≤ Real.exp (2 * x) + 1 := by
    have e2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add]; ring_nf
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, e2]
      have := Real.add_one_le_exp x
      nlinarith [Real.exp_pos x]
    · rw [abs_of_nonpos h]
      have h5 := Real.add_one_le_exp (-x)
      have h6 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos x, Real.exp_pos (2 * x)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (lr_pos a z)]
  calc lr u a z * |x| ≤ Real.exp x * |x| := by gcongr
    _ ≤ _ := h4

lemma integral_lr_dt (a : A) : ∫ z, lr u a z * dt u a z ∂(gs H) = en u a := by
  rw [← shift_eq a (dt u a) (continuous_dt a)]
  have h1 : ∀ z : Fin H → ℝ, dt u a (fun k => u a k + z k) = en u a + dt u a z := fun z => by
    simp only [dt, en, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h1]
  rw [integral_add (integrable_const _) (integrable_dt a), integral_dt]; simp

lemma integrable_mix : Integrable (mix u) (gs H) := by
  unfold mix
  exact (integrable_finsetSum _ fun a _ => integrable_lr a).div_const _

lemma integral_mix : ∫ z, mix u z ∂(gs H) = 1 := by
  unfold mix
  rw [integral_div, integral_finsetSum _ fun a _ => integrable_lr a]
  simp_rw [integral_lr]
  simp [card_pos'.ne']

lemma integrable_lr_mix (a : A) : Integrable (fun z => lr u a z * mix u z) (gs H) := by
  have h : (fun z => lr u a z * mix u z) = fun z => (∑ b, lr u a z * lr u b z) / Fintype.card A := by
    funext z; rw [mix, ← Finset.mul_sum]; ring
  rw [h]
  exact (integrable_finsetSum _ fun b _ => integrable_lr_mul a b).div_const _

lemma integrable_mix_sq : Integrable (fun z => mix u z ^ 2) (gs H) := by
  have h : (fun z => mix u z ^ 2) = fun z => (∑ a, lr u a z * mix u z) / Fintype.card A := by
    funext z; rw [← Finset.sum_mul]; conv_rhs => rw [mul_div_right_comm]
    rw [sq]; rfl
  rw [h]
  exact (integrable_finsetSum _ fun a _ => integrable_lr_mix a).div_const _

lemma integral_mix_sq : ∫ z, mix u z ^ 2 ∂(gs H)
    = (∑ a, ∑ b, Real.exp (ov u a b)) / (Fintype.card A : ℝ) ^ 2 := by
  have h : ∀ z, mix u z ^ 2 = (∑ a, ∑ b, lr u a z * lr u b z) / (Fintype.card A : ℝ) ^ 2 :=
    fun z => by rw [mix, div_pow, sq, Finset.sum_mul_sum]
  simp_rw [h]
  rw [integral_div, integral_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun b _ => integrable_lr_mul a b]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => integrable_lr_mul a b]
  exact Finset.sum_congr rfl fun b _ => integral_lr_mul a b

/-- Lower bound for the mixture (Jensen). -/
lemma log_mix_lower (hc : ∀ k, ∑ a, u a k = 0) {E : ℝ} (hE : ∀ a, en u a ≤ E) (z : Fin H → ℝ) :
    -(E / 2) ≤ Real.log (mix u z) := by
  rw [Real.le_log_iff_exp_le (mix_pos z)]
  have hN := card_pos' (A := A)
  have h1 := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : A => (Fintype.card A : ℝ)⁻¹)
    (p := fun a => dt u a z - en u a / 2) (fun _ _ => by positivity)
    (by simp [hN.ne']) (fun _ _ => mem_univ _)
  simp only [smul_eq_mul] at h1
  have h2 : ∑ a, (Fintype.card A : ℝ)⁻¹ * Real.exp (dt u a z - en u a / 2) = mix u z := by
    rw [← Finset.mul_sum, mix, div_eq_inv_mul]; rfl
  rw [h2] at h1
  refine le_trans (Real.exp_le_exp.2 ?_) h1
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_dt_eq_zero hc, zero_sub, ← Finset.sum_div]
  have h3 : ∑ a, en u a ≤ Fintype.card A * E := by
    calc _ ≤ ∑ _a : A, E := Finset.sum_le_sum fun a _ => hE a
      _ = _ := by simp
  have h4 : (Fintype.card A : ℝ)⁻¹ * (∑ a, en u a) ≤ E := by
    rw [inv_mul_le_iff₀ hN]; exact h3
  linarith

lemma integrable_lr_log (hc : ∀ k, ∑ a, u a k = 0) {E : ℝ} (hE0 : 0 ≤ E) (hE : ∀ a, en u a ≤ E)
    (a : A) : Integrable (fun z => lr u a z * Real.log (mix u z)) (gs H) := by
  refine (((integrable_lr (u := u) a).mul_const (E / 2)).add (integrable_lr_mix (u := u) a)).mono'
    ((continuous_lr a).mul (continuous_mix.log fun y => (mix_pos y).ne')).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  have h1 := log_mix_lower hc hE z
  have h2 := Real.log_le_sub_one_of_pos (mix_pos (u := u) z)
  have h3 := mix_pos (u := u) z
  have h4 : |Real.log (mix u z)| ≤ E / 2 + mix u z := abs_le.2 ⟨by linarith, by linarith⟩
  have h5 := lr_pos (u := u) a z
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos h5]
  simp only [Pi.add_apply]
  nlinarith

/-- Exact decomposition of the block information. -/
lemma blockInfo_eq (hc : ∀ k, ∑ a, u a k = 0) {E : ℝ} (hE0 : 0 ≤ E) (hE : ∀ a, en u a ≤ E) :
    blockInfo u = (∑ a, en u a) / Fintype.card A / 2
      - ∫ z, mix u z * Real.log (mix u z) ∂(gs H) := by
  have hN := card_pos' (A := A)
  have h1 : ∀ a, ∫ z, sc u a (fun k => u a k + z k) ∂(gs H)
      = en u a / 2 - ∫ z, lr u a z * Real.log (mix u z) ∂(gs H) := fun a => by
    rw [shift_eq a (sc u a) (continuous_sc a)]
    have e : ∀ z, lr u a z * sc u a z = lr u a z * dt u a z - lr u a z * (en u a / 2)
        - lr u a z * Real.log (mix u z) := fun z => by unfold sc; ring
    simp_rw [e]
    have i1 := integrable_lr_dt (u := u) a
    have i2 := (integrable_lr (u := u) a).mul_const (en u a / 2)
    have s1 := integral_sub (i1.sub i2) (integrable_lr_log hc hE0 hE a)
    have s2 := integral_sub i1 i2
    simp only [Pi.sub_apply] at s1
    rw [s1, s2, integral_lr_dt, integral_mul_const, integral_lr]; ring
  have h2 : ∫ z, mix u z * Real.log (mix u z) ∂(gs H)
      = (∑ a, ∫ z, lr u a z * Real.log (mix u z) ∂(gs H)) / Fintype.card A := by
    rw [← integral_finsetSum _ fun a _ => integrable_lr_log hc hE0 hE a, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [← Finset.sum_mul, mul_div_right_comm]; rfl
  rw [blockInfo, h2]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, sub_div, ← Finset.sum_div]; ring

lemma exp_cubic {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 / 2 + |x| ^ 3 := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  have h1 := (abs_le.1 h).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  norm_num at h1
  have h2 : 0 ≤ |x| ^ 3 := by positivity
  linarith

/-- Second centered moment of the mixture likelihood ratio. -/
lemma second_moment (hc : ∀ k, ∑ a, u a k = 0) {E : ℝ} (hE1 : E ≤ 1) (hE : ∀ a, en u a ≤ E) :
    ∫ z, (mix u z - 1) ^ 2 ∂(gs H)
      ≤ (∑ a, ∑ b, ov u a b ^ 2) / (Fintype.card A : ℝ) ^ 2 / 2 + E ^ 3 := by
  have hN := card_pos' (A := A)
  have e : ∀ z, (mix u z - 1) ^ 2 = mix u z ^ 2 - 2 * mix u z + 1 := fun z => by ring
  simp_rw [e]
  have s1 := integral_add ((integrable_mix_sq (u := u)).sub ((integrable_mix (u := u)).const_mul 2))
    (integrable_const (1 : ℝ))
  have s2 := integral_sub (integrable_mix_sq (u := u)) ((integrable_mix (u := u)).const_mul 2)
  simp only [Pi.sub_apply] at s1
  rw [s1, s2, integral_const_mul, integral_mix, integral_mix_sq]
  have h1 : ∑ a, ∑ b, Real.exp (ov u a b) ≤ ∑ a, ∑ b, (1 + ov u a b + ov u a b ^ 2 / 2 + E ^ 3) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
      have h2 := abs_ov_le hE a b
      have h3 := exp_cubic (h2.trans hE1)
      have h4 : |ov u a b| ^ 3 ≤ E ^ 3 := by gcongr
      linarith
  have h5 : ∑ a, ∑ b, (1 + ov u a b + ov u a b ^ 2 / 2 + E ^ 3)
      = (Fintype.card A : ℝ) ^ 2 * (1 + E ^ 3) + (∑ a, ∑ b, ov u a b ^ 2) / 2 := by
    simp only [Finset.sum_add_distrib, sum_ov_eq_zero hc, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  rw [h5] at h1
  have h6 : (∑ a, ∑ b, Real.exp (ov u a b)) / (Fintype.card A : ℝ) ^ 2
      ≤ (1 + E ^ 3) + (∑ a, ∑ b, ov u a b ^ 2) / (Fintype.card A : ℝ) ^ 2 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans (le_of_eq ?_)
    field_simp
  simp
  linarith

/-- Fourth centered moment of the mixture likelihood ratio. -/
lemma fourth_moment (hc : ∀ k, ∑ a, u a k = 0) {E : ℝ} (hE1 : E ≤ 1) (hE : ∀ a, en u a ≤ E) :
    Integrable (fun z => (mix u z - 1) ^ 4) (gs H) ∧
      ∫ z, (mix u z - 1) ^ 4 ∂(gs H) ≤ C0 * E ^ 4 := by
  have hN := card_pos' (A := A)
  set ψ : A → (Fin H → ℝ) → ℝ := fun a z => (lr u a z - 1 - dt u a z) ^ 4 with hψ
  have hψm : ∀ a, Integrable (ψ a) (gs H) ∧ ∫ z, ψ a z ∂(gs H) ≤ C0 * E ^ 4 := fun a => by
    obtain ⟨h1, h2⟩ := psi_moment (en_nonneg (u := u) a) ((hE a).trans hE1)
    have hm : Measurable fun z : Fin H → ℝ => ∑ k, u a k * z k := by fun_prop
    have hcont : Continuous fun x : ℝ => (Real.exp (x - en u a / 2) - 1 - x) ^ 4 := by fun_prop
    have hen : en u a = ∑ k, u a k ^ 2 := rfl
    rw [hen, ← map_linear_gs (u a), ← hen] at h1 h2
    rw [integrable_map_measure hcont.aestronglyMeasurable hm.aemeasurable] at h1
    rw [integral_map hm.aemeasurable hcont.aestronglyMeasurable] at h2
    have h0 := en_nonneg (u := u) a
    have hCp := C0_pos
    refine ⟨h1, h2.trans ?_⟩
    have := hE a
    gcongr
  have hpt : ∀ z, (mix u z - 1) ^ 4 ≤ (∑ a, ψ a z) / Fintype.card A := fun z => by
    have h1 := Real.pow_arith_mean_le_arith_mean_pow_of_even Finset.univ
      (fun _ : A => (Fintype.card A : ℝ)⁻¹) (fun a => lr u a z - 1 - dt u a z)
      (fun _ _ => by positivity) (by simp [hN.ne']) (n := 4) (by decide)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
    have h2 : (Fintype.card A : ℝ)⁻¹ * ∑ a, (lr u a z - 1 - dt u a z) = mix u z - 1 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_dt_eq_zero hc, mix]
      simp; field_simp
    rw [h2] at h1
    rw [div_eq_inv_mul]; exact h1
  have hdom : Integrable (fun z => (∑ a, ψ a z) / Fintype.card A) (gs H) :=
    (integrable_finsetSum _ fun a _ => (hψm a).1).div_const _
  have hint : Integrable (fun z => (mix u z - 1) ^ 4) (gs H) :=
    hdom.mono' (by fun_prop : Continuous fun z => (mix u z - 1) ^ 4).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg (by decide) _)]; exact hpt z)
  refine ⟨hint, (integral_mono hint hdom hpt).trans ?_⟩
  rw [integral_div, integral_finsetSum _ fun a _ => (hψm a).1, div_le_iff₀ hN]
  calc _ ≤ ∑ _a : A, C0 * E ^ 4 := Finset.sum_le_sum fun a _ => (hψm a).2
    _ = _ := by simp; ring

/-- **Second-order information bound.** For a centered finite alphabet with letter energies at most
`E ≤ 1`, the information is at least `E|u|²/2 - (mean squared overlap)/4 - O(E³)`. -/
theorem info_lower (hc : ∀ k, ∑ a, u a k = 0) {E : ℝ} (hE0 : 0 < E) (hE1 : E ≤ 1)
    (hE : ∀ a, en u a ≤ E) :
    (∑ a, en u a) / Fintype.card A / 2 - (∑ a, ∑ b, ov u a b ^ 2) / (Fintype.card A : ℝ) ^ 2 / 4
      - (1 + C0) * E ^ 3 ≤ blockInfo u := by
  have hN := card_pos' (A := A)
  have hC := C0_pos
  rw [blockInfo_eq hc hE0.le hE]
  obtain ⟨i4, m4⟩ := fourth_moment hc hE1 hE
  have m2 := second_moment hc hE1 hE
  have i2 : Integrable (fun z => (mix u z - 1) ^ 2) (gs H) := by
    have h := ((integrable_mix_sq (u := u)).sub ((integrable_mix (u := u)).const_mul 2)).add
      (integrable_const (1 : ℝ))
    refine h.congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have i1 : Integrable (fun z => mix u z - 1) (gs H) :=
    (integrable_mix (u := u)).sub (integrable_const _)
  have m1 : ∫ z, (mix u z - 1) ∂(gs H) = 0 := by
    have := integral_sub (integrable_mix (u := u)) (integrable_const (μ := gs H) (1 : ℝ))
    rw [this, integral_mix]; simp
  have ilog : Integrable (fun z => mix u z * Real.log (mix u z)) (gs H) := by
    have h := (integrable_finsetSum Finset.univ fun a _ =>
      integrable_lr_log hc hE0.le hE a).div_const (Fintype.card A : ℝ)
    refine h.congr (Eventually.of_forall fun z => ?_)
    simp only
    rw [← Finset.sum_mul, mul_div_right_comm]; rfl
  have hS : (∑ a, ∑ b, ov u a b ^ 2) / (Fintype.card A : ℝ) ^ 2 ≤ E ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ ∑ _a : A, ∑ _b : A, E ^ 2 := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          rw [← sq_abs]; have := abs_ov_le hE a b; gcongr
      _ = _ := by simp; ring
  set S2 := (∑ a, ∑ b, ov u a b ^ 2) / (Fintype.card A : ℝ) ^ 2 with hS2
  set I2 := ∫ z, (mix u z - 1) ^ 2 ∂(gs H) with hI2
  set I4 := ∫ z, (mix u z - 1) ^ 4 ∂(gs H) with hI4
  have hmain : ∫ z, mix u z * Real.log (mix u z) ∂(gs H)
      ≤ 0 + I2 / 2 + (E * I2 + I4 / E) / 12 + I4 / 3 := by
    have j2 := i2.div_const 2
    have j3 := ((i2.const_mul E).add (i4.div_const E)).div_const 12
    have j4 := i4.div_const 3
    refine (integral_mono ilog (((i1.add j2).add j3).add j4) fun z =>
      mul_log_le (mix_pos z) hE0).trans (le_of_eq ?_)
    have s1 := integral_add ((i1.add j2).add j3) j4
    have s2 := integral_add (i1.add j2) j3
    have s3 := integral_add i1 j2
    have s4 := integral_add (i2.const_mul E) (i4.div_const E)
    simp only [Pi.add_apply] at s1 s2 s3 s4 ⊢
    rw [s1, s2, s3, m1, integral_div, integral_div, integral_div, s4, integral_const_mul,
      integral_div]
  have h2 : I2 ≤ 2 * E ^ 2 := by nlinarith [pow_pos hE0 2, pow_pos hE0 3]
  have h3 : E * I2 ≤ 2 * E ^ 3 := by nlinarith
  have h4 : I4 / E ≤ C0 * E ^ 3 := by
    rw [div_le_iff₀ hE0]; refine m4.trans (le_of_eq ?_); ring
  have h5 : I4 ≤ C0 * E ^ 3 := by
    refine m4.trans ?_
    have : E ^ 4 ≤ E ^ 3 := pow_le_pow_of_le_one hE0.le hE1 (by norm_num)
    gcongr
  have h6 : 0 < E ^ 3 := by positivity
  have h7 : 0 < C0 * E ^ 3 := by positivity
  nlinarith

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
