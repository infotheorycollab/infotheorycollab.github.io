import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.ResidueSum

/-!
# Exponential sums have zeros, and the residue theorem on a rectangle for `g D' / D`
-/

open Filter Topology Metric Set Complex MeasureTheory

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-! ### A zero-free entire function of exponential type has constant logarithmic derivative -/

lemma affine_of_re_le {g : ℂ → ℂ} (hg : Differentiable ℂ g) {C B : ℝ} (hC : 0 < C) (hB : 0 ≤ B)
    (h : ∀ w, (g w).re ≤ C + B * ‖w‖) : ∃ q, ∀ w, deriv g w = q := by
  set K := 2 * C + 3 * ‖g 0‖ with hK
  have hK0 : 0 ≤ K := by positivity
  -- linear growth
  have h1 : ∀ w, ‖g w‖ ≤ K + 4 * B * (1 + ‖w‖) := by
    intro w
    have hR : 0 < 2 * (1 + ‖w‖) := by positivity
    have := Complex.borelCaratheodory (M := C + B * (2 * (1 + ‖w‖))) (R := 2 * (1 + ‖w‖)) (z := w)
      (by positivity) hg.differentiableOn (fun z hz => by
        rw [mem_ball_zero_iff] at hz
        exact (h z).trans (by gcongr)) hR (by
        rw [mem_ball_zero_iff]; linarith [norm_nonneg w])
    refine this.trans ?_
    have hd : 0 < 2 * (1 + ‖w‖) - ‖w‖ := by linarith [norm_nonneg w]
    have hw := norm_nonneg w
    have hg0 := norm_nonneg (g 0)
    rw [← add_div, div_le_iff₀ hd, hK]
    nlinarith [mul_nonneg hC.le hw, mul_nonneg hB hw, mul_nonneg hg0 hw,
      mul_nonneg hB (mul_nonneg hw hw)]
  -- the second derivative vanishes
  have h2 : ∀ c, iteratedDeriv 2 g c = 0 := by
    intro c
    have hb : ∀ᶠ R : ℝ in atTop, ‖iteratedDeriv 2 g c‖ ≤
        2 * (K + 4 * B * (1 + ‖c‖)) * R⁻¹ ^ 2 + 8 * B * R⁻¹ := by
      filter_upwards [eventually_gt_atTop 0] with R hR
      have := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR
        (hg.diffContOnCl (s := ball c R)) (C := K + 4 * B * (1 + (‖c‖ + R))) (fun z hz => by
          refine (h1 z).trans ?_
          have : ‖z‖ ≤ ‖c‖ + R := by
            have := norm_le_norm_add_norm_sub' z c
            rw [mem_sphere, dist_eq_norm] at hz; linarith
          gcongr)
      refine this.trans (le_of_eq ?_)
      simp only [Nat.factorial]; push_cast; field_simp; ring
    have ht : Tendsto (fun R : ℝ => 2 * (K + 4 * B * (1 + ‖c‖)) * R⁻¹ ^ 2 + 8 * B * R⁻¹) atTop
        (𝓝 (2 * (K + 4 * B * (1 + ‖c‖)) * 0 ^ 2 + 8 * B * 0)) :=
      ((tendsto_inv_atTop_zero.pow 2).const_mul _).add (tendsto_inv_atTop_zero.const_mul _)
    have := ge_of_tendsto ht hb
    simpa using this
  refine ⟨deriv g 0, fun w => ?_⟩
  refine is_const_of_deriv_eq_zero (hg.deriv) (fun c => ?_) w 0
  have := h2 c
  rwa [iteratedDeriv_succ, iteratedDeriv_one] at this

/-- Exponential sum with real slopes. -/
noncomputable def ES {ι : Type*} (F : Finset ι) (a lam : ι → ℝ) (w : ℂ) : ℂ :=
  ∑ i ∈ F, (a i : ℂ) * cexp (w * lam i)

lemma ES_hasDerivAt {ι : Type*} (F : Finset ι) (a lam : ι → ℝ) (w : ℂ) :
    HasDerivAt (ES F a lam) (ES F (fun i => a i * lam i) lam w) w := by
  unfold ES
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h := (((hasDerivAt_id w).mul_const (lam i : ℂ)).cexp).const_mul (a i : ℂ)
  refine h.congr_deriv ?_
  simp; ring

lemma ES_differentiable {ι : Type*} (F : Finset ι) (a lam : ι → ℝ) :
    Differentiable ℂ (ES F a lam) := fun w => (ES_hasDerivAt F a lam w).differentiableAt

/-- **Existence of a zero** of an exponential sum with positive weights and two slopes. -/
theorem ES_exists_zero {ι : Type*} {F : Finset ι} {a lam : ι → ℝ} (ha : ∀ i ∈ F, 0 < a i)
    {i₀ i₁ : ι} (h₀ : i₀ ∈ F) (h₁ : i₁ ∈ F) (hne : lam i₀ ≠ lam i₁) : ∃ w, ES F a lam w = 0 := by
  by_contra hcon
  push Not at hcon
  set D := ES F a lam with hD
  have hDd := ES_differentiable F a lam
  have hq : Differentiable ℂ fun w => deriv D w / D w := (hDd.deriv).div hDd hcon
  obtain ⟨g, hg⟩ := hq.isExactOn_univ
  have hg' : ∀ w, HasDerivAt g (deriv D w / D w) w := fun w => hg w (mem_univ w)
  have hgd : Differentiable ℂ g := fun w => (hg' w).differentiableAt
  -- `D = c exp g`
  have hconst : ∀ w, D w * cexp (-g w) = D 0 * cexp (-g 0) := by
    intro w
    refine is_const_of_deriv_eq_zero (f := fun w => D w * cexp (-g w))
      (hDd.mul (hgd.neg.cexp)) (fun c => ?_) w 0
    have h1 := (hDd c).hasDerivAt.mul ((hg' c).neg.cexp)
    refine h1.deriv.trans ?_
    have := hcon c
    simp only [Pi.neg_apply]
    field_simp; ring
  set A := ∑ i ∈ F, a i with hA
  set B := ∑ i ∈ F, |lam i| with hB
  have hApos : 0 < A := (ha i₀ h₀).trans_le
    (Finset.single_le_sum (f := a) (fun i hi => (ha i hi).le) h₀)
  have hB0 : 0 ≤ B := by positivity
  have hDb : ∀ w, ‖D w‖ ≤ A * Real.exp (B * ‖w‖) := by
    intro w
    refine (norm_sum_le _ _).trans ?_
    rw [hA, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha i hi).le, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (ha i hi).le
    calc (w * lam i).re ≤ ‖w * (lam i : ℂ)‖ := Complex.re_le_norm _
      _ = |lam i| * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      _ ≤ B * ‖w‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => |lam i|) (fun i _ => abs_nonneg _) hi) (norm_nonneg _)
  set c := D 0 * cexp (-g 0) with hc
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr (mul_ne_zero (hcon 0) (Complex.exp_ne_zero _))
  have hre : ∀ w, (g w).re ≤ (|Real.log (A / ‖c‖)| + 1) + B * ‖w‖ := by
    intro w
    have h1 : D w = c * cexp (g w) := by
      rw [← hconst w, mul_assoc, ← Complex.exp_add]; simp
    have h2 := hDb w
    rw [h1, norm_mul, Complex.norm_exp] at h2
    have h3 : Real.exp (g w).re ≤ Real.exp (Real.log (A / ‖c‖) + B * ‖w‖) := by
      rw [Real.exp_add, Real.exp_log (by positivity), div_mul_eq_mul_div, le_div_iff₀ hc0]
      linarith
    have h4 := Real.exp_le_exp.mp h3
    linarith [le_abs_self (Real.log (A / ‖c‖))]
  obtain ⟨q, hq'⟩ := affine_of_re_le hgd (by positivity) hB0 hre
  have hDq : ∀ w, ES F (fun i => a i * lam i) lam w = q * D w := by
    intro w
    have h1 : deriv D w / D w = q := (hg' w).deriv.symm.trans (hq' w)
    rw [div_eq_iff (hcon w), (ES_hasDerivAt F a lam w).deriv] at h1
    exact h1
  -- compare values and one more derivative at zero
  have e1 := hDq 0
  have e2 : ES F (fun i => a i * lam i * lam i) lam 0 =
      q * ES F (fun i => a i * lam i) lam 0 := by
    have h1 := (ES_hasDerivAt F (fun i => a i * lam i) lam 0).deriv
    have h2 : deriv (ES F (fun i => a i * lam i) lam) 0 = deriv (fun w => q * D w) 0 := by
      congr 1; funext w; exact hDq w
    rw [h1, deriv_const_mul _ (hDd 0), (ES_hasDerivAt F a lam 0).deriv] at h2
    exact h2
  have key : ∑ i ∈ F, (a i : ℂ) * (lam i - q) ^ 2 = 0 := by
    have hs : ∀ b : ι → ℝ, ES F b lam 0 = ∑ i ∈ F, (b i : ℂ) := fun b => by simp [ES]
    rw [hD, hs, hs] at e1
    rw [hs, hs] at e2
    have : ∑ i ∈ F, (a i : ℂ) * (lam i - q) ^ 2 =
        ∑ i ∈ F, ((a i * lam i * lam i : ℝ) : ℂ) - 2 * q * ∑ i ∈ F, ((a i * lam i : ℝ) : ℂ) +
          q ^ 2 * ∑ i ∈ F, (a i : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    rw [this, e2]
    linear_combination (-q) * e1
  -- `q` is real, being a quotient of real numbers
  have hqr : q = ((∑ i ∈ F, a i * lam i) / A : ℝ) := by
    have hs : ∀ b : ι → ℝ, ES F b lam 0 = ((∑ i ∈ F, b i : ℝ) : ℂ) := fun b => by simp [ES]
    rw [hD, hs, hs] at e1
    have : (A : ℂ) ≠ 0 := by exact_mod_cast hApos.ne'
    rw [Complex.ofReal_div, e1, mul_div_assoc, div_self this, mul_one]
  set ρ := (∑ i ∈ F, a i * lam i) / A
  rw [hqr] at key
  have key' : ∑ i ∈ F, a i * (lam i - ρ) ^ 2 = 0 := by exact_mod_cast key
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i hi => mul_nonneg (ha i hi).le (sq_nonneg _))).mp key'
  have hl : ∀ i ∈ F, lam i = ρ := fun i hi => by
    have := (mul_eq_zero.mp (hz i hi)).resolve_left (ha i hi).ne'
    linarith [pow_eq_zero_iff two_ne_zero |>.mp this]
  exact hne ((hl i₀ h₀).trans (hl i₁ h₁).symm)

/-! ### Factoring out finitely many zeros -/

lemma factor_one {D : ℂ → ℂ} (hD : Differentiable ℂ D) {w₁ : ℂ} (hw₁ : D w₁ ≠ 0) (a : ℂ) :
    ∃ (d : ℕ) (H : ℂ → ℂ), Differentiable ℂ H ∧ H a ≠ 0 ∧ ∀ w, D w = (w - a) ^ d * H w := by
  have han : AnalyticOnNhd ℂ D univ := analyticOnNhd_univ_iff_differentiable.mpr hD
  have hord : analyticOrderAt D a ≠ ⊤ := by
    refine AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected han isPreconnected_univ
      (mem_univ w₁) (mem_univ a) ?_
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hw₁)]; simp
  obtain ⟨g, hg, hga, hev⟩ := (han a (mem_univ a)).analyticOrderAt_ne_top.mp hord
  set d := analyticOrderNatAt D a
  classical
  set H : ℂ → ℂ := fun w => if w = a then g a else D w / (w - a) ^ d with hH
  have hne : ∀ w, w ≠ a → H w = D w / (w - a) ^ d := fun w hw => by simp [hH, hw]
  have heq : H =ᶠ[𝓝 a] g := by
    filter_upwards [hev] with w hw
    by_cases h : w = a
    · simp [hH, h]
    · rw [hne w h, hw, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr h))]
  refine ⟨d, H, fun w => ?_, by simpa [hH] using hga, fun w => ?_⟩
  · by_cases h : w = a
    · rw [h]; exact (hg.congr heq.symm).differentiableAt
    · have h1 : (fun w => D w / (w - a) ^ d) =ᶠ[𝓝 w] H := by
        filter_upwards [isOpen_ne.mem_nhds h] with x hx using (hne x hx).symm
      refine DifferentiableAt.congr_of_eventuallyEq ?_ h1.symm
      exact (hD w).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.mpr h))
  · by_cases h : w = a
    · rw [h]
      have := hev.self_of_nhds
      simpa [hH] using this
    · rw [hne w h, mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr h))]

lemma factor_zeros (Z : Finset ℂ) : ∀ D : ℂ → ℂ, Differentiable ℂ D → ∀ w₁, D w₁ ≠ 0 →
    ∃ (d : ℂ → ℕ) (H : ℂ → ℂ), Differentiable ℂ H ∧ (∀ a ∈ Z, H a ≠ 0) ∧
      (∀ a ∈ Z, D a = 0 → 0 < d a) ∧ (∀ w, D w = (∏ a ∈ Z, (w - a) ^ d a) * H w) := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact fun D hD _ _ => ⟨fun _ => 0, D, hD, by simp, by simp, by simp⟩
  | insert b Z hb ih =>
    intro D hD w₁ hw₁
    obtain ⟨d, H, hH, hHZ, -, hfac⟩ := ih D hD w₁ hw₁
    have hw₂ : H w₁ ≠ 0 := fun h => hw₁ (by rw [hfac, h, mul_zero])
    obtain ⟨e, H', hH', hHb, hfac'⟩ := factor_one hH hw₂ b
    have hne : ∀ a ∈ Z, a ≠ b := fun a ha h => hb (h ▸ ha)
    have hprod : ∀ w, ∏ a ∈ insert b Z, (w - a) ^ (Function.update d b e) a =
        (w - b) ^ e * ∏ a ∈ Z, (w - a) ^ d a := fun w => by
      rw [Finset.prod_insert hb, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun a ha => by rw [Function.update_of_ne (hne a ha)]
    have hfin : ∀ w, D w = (∏ a ∈ insert b Z, (w - a) ^ (Function.update d b e) a) * H' w :=
      fun w => by rw [hprod, hfac, hfac']; ring
    have hHZ' : ∀ a ∈ insert b Z, H' a ≠ 0 := fun a ha => by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hHb
      · intro h; exact hHZ a ha (by rw [hfac', h, mul_zero])
    refine ⟨Function.update d b e, H', hH', hHZ', fun a ha h0 => ?_, hfin⟩
    by_contra hd
    rw [not_lt, Nat.le_zero] at hd
    rw [hfin] at h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · obtain ⟨x, hx, hx0⟩ := Finset.prod_eq_zero_iff.mp h1
      have hxa : x = a := (sub_eq_zero.mp (by by_contra h; exact pow_ne_zero _ h hx0)).symm
      rw [hxa, hd, pow_zero] at hx0
      exact one_ne_zero hx0
    · exact hHZ' a ha h1

/-- Logarithmic derivative of the factored function. -/
lemma logDeriv_factor {Z : Finset ℂ} {d : ℂ → ℕ} {D H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (hfac : ∀ w, D w = (∏ a ∈ Z, (w - a) ^ d a) * H w) {w : ℂ} (hw : D w ≠ 0) :
    deriv D w / D w = (∑ a ∈ Z, (d a : ℂ) / (w - a)) + deriv H w / H w := by
  have hHw : H w ≠ 0 := fun h => hw (by rw [hfac, h, mul_zero])
  have hP : ∏ a ∈ Z, (w - a) ^ d a ≠ 0 := fun h => hw (by rw [hfac, h, zero_mul])
  have e1 : D = fun w => (∏ a ∈ Z, (w - a) ^ d a) * H w := funext hfac
  have h1 : logDeriv D w = logDeriv (fun w => ∏ a ∈ Z, (w - a) ^ d a) w + logDeriv H w := by
    rw [e1]
    exact logDeriv_mul w hP hHw (by fun_prop) (hH w)
  rw [logDeriv_apply, logDeriv_apply] at h1
  rw [h1]
  congr 1
  have hne : ∀ a ∈ Z, (w - a) ^ d a ≠ 0 := Finset.prod_ne_zero_iff.mp hP
  have h3 := logDeriv_prod (s := Z) (f := fun a (w : ℂ) => (w - a) ^ d a) (x := w)
    (fun a ha => hne a ha) (fun a _ => by fun_prop)
  have h4 : (∏ a ∈ Z, fun w : ℂ => (w - a) ^ d a) = fun w => ∏ a ∈ Z, (w - a) ^ d a := by
    funext x; simp
  rw [h4, logDeriv_apply] at h3
  rw [h3]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : HasDerivAt (fun w => (w - a) ^ d a) (d a * (w - a) ^ (d a - 1) * 1) w :=
    ((hasDerivAt_id w).sub_const a).pow (d a)
  rw [logDeriv_apply, h2.deriv]
  rcases Nat.eq_zero_or_pos (d a) with h0 | h0
  · simp [h0]
  · have hwa : w - a ≠ 0 := fun h => by
      have := hne a ‹_›; rw [h, zero_pow h0.ne'] at this; exact this rfl
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    rw [hm]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [pow_succ]; field_simp

end InfoTheory.PaperProofs.PolygonalGaussianSupport
