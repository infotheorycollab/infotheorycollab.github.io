import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorFunction

/-! Exact Mills-ratio asymptotics of `H_TV(s, r) - (1 - r)` as `s ↓ 0`, monotonicity of
`x ↦ H_TV(s_x, r_x)`, and strict monotonicity of the critical TV-floor function `F_n`. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

/-- Lower Mills-ratio bound: `(1/x - 1/x³) φ(x) ≤ 1 - Φ(x)` for all `x > 0`. -/
theorem normalTail_ge_mills {x : ℝ} (hx : 0 < x) :
    (1 / x - 1 / x ^ 3) * stdNormalPDF x ≤ 1 - stdNormalCDF x := by
  let g (t : ℝ) : ℝ := (1 - stdNormalCDF t) - (1 / t - 1 / t ^ 3) * stdNormalPDF t
  have hderiv (t : ℝ) (ht : 0 < t) :
      HasDerivAt g (-(3 / t ^ 4) * stdNormalPDF t) t := by
    have h1 : HasDerivAt (fun u => 1 - stdNormalCDF u) (-stdNormalPDF t) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_stdNormalCDF t)
    have ha : HasDerivAt (fun u : ℝ => 1 / u) (-(1 / t ^ 2)) t := by
      have h := hasDerivAt_inv ht.ne'
      have heq : (fun u : ℝ => 1 / u) = Inv.inv := funext fun u => one_div u
      rw [heq, one_div]
      exact h
    have hb : HasDerivAt (fun u : ℝ => 1 / u ^ 3) (-(3 / t ^ 4)) t := by
      have hpow : HasDerivAt (fun u : ℝ => u ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      have hinv := hpow.inv (pow_ne_zero 3 ht.ne')
      have heq : (fun u : ℝ => 1 / u ^ 3) = (fun u : ℝ => (u ^ 3)⁻¹) := funext fun u => one_div _
      rw [heq]
      have hd : -(3 * t ^ 2) / (t ^ 3) ^ 2 = -(3 / t ^ 4) := by field_simp [ht.ne']
      rwa [hd] at hinv
    have h2 : HasDerivAt (fun u : ℝ => 1 / u - 1 / u ^ 3) (-(1 / t ^ 2) + 3 / t ^ 4) t := by
      have hs := ha.fun_sub hb
      have hd : -(1 / t ^ 2) - -(3 / t ^ 4) = -(1 / t ^ 2) + 3 / t ^ 4 := by ring
      rwa [hd] at hs
    have h3 := h2.fun_mul (hasDerivAt_stdNormalPDF t)
    have h4 := h1.fun_sub h3
    have hd : -stdNormalPDF t -
        ((-(1 / t ^ 2) + 3 / t ^ 4) * stdNormalPDF t + (1 / t - 1 / t ^ 3) * (-t * stdNormalPDF t)) =
        -(3 / t ^ 4) * stdNormalPDF t := by
      field_simp [ht.ne']; ring
    rwa [hd] at h4
  have hanti : AntitoneOn g (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · intro t ht; exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ioi] at ht; exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(hderiv t ht).deriv]
      have : 0 ≤ (3 / t ^ 4) * stdNormalPDF t := by
        have := stdNormalPDF_pos t; positivity
      linarith
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => 1 - stdNormalCDF t) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_stdNormalCDF_atTop
    have h2 : Tendsto (fun t : ℝ => (1 / t - 1 / t ^ 3) * stdNormalPDF t) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t : ℝ => 1 / t + 1 / t ^ 3) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPDF_pos t)]
        calc
          |1 / t - 1 / t ^ 3| * stdNormalPDF t ≤ (|1 / t| + |1 / t ^ 3|) * 1 :=
            mul_le_mul (abs_sub _ _) (stdNormalPDF_le_one t) (stdNormalPDF_pos t).le (by positivity)
          _ = 1 / t + 1 / t ^ 3 := by
            rw [mul_one, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      · have hi1 : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hi3 : Tendsto (fun t : ℝ => 1 / t ^ 3) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
        simpa using hi1.add hi3
    have hsub := h1.sub h2
    simpa [g] using hsub
  have hge' : 0 ≤ g x :=
    le_of_tendsto hlim ((eventually_ge_atTop x).mono fun t ht => hanti hx (hx.trans_le ht) ht)
  unfold g at hge'
  linarith

/-- Upper Mills-ratio bound: `1 - Φ(x) ≤ (1/x - 1/x³ + 3/x⁵) φ(x)` for all `x > 0`. -/
theorem normalTail_le_mills {x : ℝ} (hx : 0 < x) :
    1 - stdNormalCDF x ≤ (1 / x - 1 / x ^ 3 + 3 / x ^ 5) * stdNormalPDF x := by
  let g (t : ℝ) : ℝ := (1 - stdNormalCDF t) - (1 / t - 1 / t ^ 3 + 3 / t ^ 5) * stdNormalPDF t
  have hderiv (t : ℝ) (ht : 0 < t) :
      HasDerivAt g ((15 / t ^ 6) * stdNormalPDF t) t := by
    have h1 : HasDerivAt (fun u => 1 - stdNormalCDF u) (-stdNormalPDF t) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_stdNormalCDF t)
    have ha : HasDerivAt (fun u : ℝ => 1 / u) (-(1 / t ^ 2)) t := by
      have h := hasDerivAt_inv ht.ne'
      have heq : (fun u : ℝ => 1 / u) = Inv.inv := funext fun u => one_div u
      rw [heq, one_div]; exact h
    have hb : HasDerivAt (fun u : ℝ => 1 / u ^ 3) (-(3 / t ^ 4)) t := by
      have hpow : HasDerivAt (fun u : ℝ => u ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      have hinv := hpow.inv (pow_ne_zero 3 ht.ne')
      have heq : (fun u : ℝ => 1 / u ^ 3) = (fun u : ℝ => (u ^ 3)⁻¹) := funext fun u => one_div _
      rw [heq]
      have hd : -(3 * t ^ 2) / (t ^ 3) ^ 2 = -(3 / t ^ 4) := by field_simp [ht.ne']
      rwa [hd] at hinv
    have hc : HasDerivAt (fun u : ℝ => 3 / u ^ 5) (-(15 / t ^ 6)) t := by
      have hpow : HasDerivAt (fun u : ℝ => u ^ 5) (5 * t ^ 4) t := by
        simpa using hasDerivAt_pow 5 t
      have hinv := (hpow.inv (pow_ne_zero 5 ht.ne')).const_mul 3
      have heq : (fun u : ℝ => 3 / u ^ 5) = (fun u : ℝ => 3 * (u ^ 5)⁻¹) :=
        funext fun u => div_eq_mul_inv _ _
      rw [heq]
      have hd : 3 * (-(5 * t ^ 4) / (t ^ 5) ^ 2) = -(15 / t ^ 6) := by field_simp [ht.ne']; ring
      rwa [hd] at hinv
    have h2 : HasDerivAt (fun u : ℝ => 1 / u - 1 / u ^ 3 + 3 / u ^ 5)
        (-(1 / t ^ 2) + 3 / t ^ 4 - 15 / t ^ 6) t := by
      have hs := (ha.fun_sub hb).fun_add hc
      have hd : -(1 / t ^ 2) - -(3 / t ^ 4) + -(15 / t ^ 6) =
          -(1 / t ^ 2) + 3 / t ^ 4 - 15 / t ^ 6 := by ring
      rwa [hd] at hs
    have h3 := h2.fun_mul (hasDerivAt_stdNormalPDF t)
    have h4 := h1.fun_sub h3
    have hd : -stdNormalPDF t -
        ((-(1 / t ^ 2) + 3 / t ^ 4 - 15 / t ^ 6) * stdNormalPDF t +
          (1 / t - 1 / t ^ 3 + 3 / t ^ 5) * (-t * stdNormalPDF t)) =
        (15 / t ^ 6) * stdNormalPDF t := by
      field_simp [ht.ne']; ring
    rwa [hd] at h4
  have hmono : MonotoneOn g (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · intro t ht; exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ioi] at ht; exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(hderiv t ht).deriv]
      have := stdNormalPDF_pos t; positivity
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => 1 - stdNormalCDF t) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_stdNormalCDF_atTop
    have h2 : Tendsto (fun t : ℝ => (1 / t - 1 / t ^ 3 + 3 / t ^ 5) * stdNormalPDF t) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t : ℝ => 1 / t + 1 / t ^ 3 + 3 / t ^ 5) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPDF_pos t)]
        have htri : |1 / t - 1 / t ^ 3 + 3 / t ^ 5| ≤ 1 / t + 1 / t ^ 3 + 3 / t ^ 5 := by
          calc
            |1 / t - 1 / t ^ 3 + 3 / t ^ 5|
                ≤ |1 / t - 1 / t ^ 3| + |3 / t ^ 5| := abs_add_le _ _
            _ ≤ |1 / t| + |1 / t ^ 3| + |3 / t ^ 5| := by linarith [abs_sub (1 / t) (1 / t ^ 3)]
            _ = 1 / t + 1 / t ^ 3 + 3 / t ^ 5 := by
              rw [abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity)]
        exact (mul_le_mul htri (stdNormalPDF_le_one t) (stdNormalPDF_pos t).le (by positivity)).trans_eq
          (mul_one _)
      · have hi1 : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hi3 : Tendsto (fun t : ℝ => 1 / t ^ 3) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
        have hi5 : Tendsto (fun t : ℝ => 3 / t ^ 5) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
        simpa using (hi1.add hi3).add hi5
    have hsub := h1.sub h2
    simpa [g] using hsub
  have hle : g x ≤ 0 :=
    ge_of_tendsto hlim ((eventually_ge_atTop x).mono fun t ht => hmono hx (hx.trans_le ht) ht)
  unfold g at hle
  linarith

/-- Sharp finite-parameter asymptotics of `J(s, r) = H_TV(s, r) - (1 - r)` for small `s > 0`
and `r ∈ (0, 1)` with `s² ≤ -log r`. -/
theorem floorTV_excess_bounds {s r : ℝ} (hs : 0 < s) (hr0 : 0 < r) (hr1 : r < 1)
    (hsmall : s ^ 2 ≤ -Real.log r) :
    let h := -Real.log r
    let lead := (Real.sqrt r * s ^ 3) / (h ^ 2 * Real.sqrt (2 * Real.pi)) *
      Real.exp (-(h ^ 2) / (2 * s ^ 2))
    let err := s ^ 4 / h ^ 2 + 54 * s ^ 2 / h ^ 2 + 96 * s ^ 2 / h ^ 3
    lead * Real.exp (-(s ^ 2 / 8)) * (1 - err) ≤ floorTVH s r - (1 - r) ∧
    floorTVH s r - (1 - r) ≤ lead * (1 + err) := by
  intro h lead err
  have hh : 0 < h := neg_pos.mpr (Real.log_neg hr0 hr1)
  let t := floorTVThresh s r
  let x₁ := t - s
  let x₂ := t
  have hx1_eq : x₁ = h / s - s / 2 := by unfold x₁ t floorTVThresh h; ring
  have hx2_eq : x₂ = h / s + s / 2 := by unfold x₂ t floorTVThresh h; ring
  have hs_le : s / 2 ≤ h / (2 * s) := by
    rw [div_le_div_iff₀ two_pos (by positivity)]
    have : s * (2 * s) = 2 * s ^ 2 := by ring
    linarith [hsmall]
  have hx1_lo : h / (2 * s) ≤ x₁ := by
    rw [hx1_eq]
    have hhalf : h / s - h / (2 * s) = h / (2 * s) := by ring
    linarith [hs_le, hhalf]
  have hx1_pos : 0 < x₁ := (by positivity : 0 < h / (2 * s)).trans_le hx1_lo
  have hx2_pos : 0 < x₂ := by rw [hx2_eq]; positivity
  have hx2_lo : h / s ≤ x₂ := by rw [hx2_eq]; linarith
  have hx_diff : x₂ - x₁ = s := by unfold x₁ x₂; ring
  have hpdf_eq : r * stdNormalPDF x₁ = stdNormalPDF x₂ := floorTV_pdf_eq hs.ne' hr0
  have hphi_eq : stdNormalPDF x₂ =
      (Real.sqrt r / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(h ^ 2) / (2 * s ^ 2)) * Real.exp (-(s ^ 2 / 8)) := by
    rw [stdNormalPDF_eq]
    have hsq : -x₂ ^ 2 / 2 = -(h ^ 2) / (2 * s ^ 2) - h / 2 - s ^ 2 / 8 := by
      rw [hx2_eq]; field_simp [hs.ne']; ring
    have hsqrt : Real.exp (-(h / 2)) = Real.sqrt r := by
      rw [show -(h / 2) = Real.log r / 2 by unfold h; ring,
        ← Real.log_sqrt hr0.le, Real.exp_log (Real.sqrt_pos.mpr hr0)]
    rw [hsq, show -(h ^ 2) / (2 * s ^ 2) - h / 2 - s ^ 2 / 8 =
      (-(h ^ 2) / (2 * s ^ 2) + -(h / 2)) + -(s ^ 2 / 8) by ring,
      Real.exp_add, Real.exp_add, hsqrt]
    ring
  have hphi_lead : stdNormalPDF x₂ * (s ^ 3 / h ^ 2) = lead * Real.exp (-(s ^ 2 / 8)) := by
    rw [hphi_eq]; unfold lead; ring
  have hJ_eq : floorTVH s r - (1 - r) =
      stdNormalPDF x₂ * ((1 - stdNormalCDF x₁) / stdNormalPDF x₁ -
        (1 - stdNormalCDF x₂) / stdNormalPDF x₂) := by
    have h1 : floorTVH s r - (1 - r) = r * (1 - stdNormalCDF x₁) - (1 - stdNormalCDF x₂) := by
      simp only [floorTVH, hs.ne', ↓reduceIte, x₁, x₂, t]
      ring
    rw [h1]
    have h2 : stdNormalPDF x₂ * ((1 - stdNormalCDF x₁) / stdNormalPDF x₁ -
        (1 - stdNormalCDF x₂) / stdNormalPDF x₂) =
        r * (1 - stdNormalCDF x₁) - (1 - stdNormalCDF x₂) := by
      rw [mul_sub, mul_div_cancel₀ _ (stdNormalPDF_pos x₂).ne', ← hpdf_eq,
        mul_assoc, mul_div_cancel₀ _ (stdNormalPDF_pos x₁).ne']
    exact h2.symm
  have hm1_lo : 1 / x₁ - 1 / x₁ ^ 3 ≤ (1 - stdNormalCDF x₁) / stdNormalPDF x₁ :=
    (le_div_iff₀ (stdNormalPDF_pos x₁)).mpr (normalTail_ge_mills hx1_pos)
  have hm1_hi : (1 - stdNormalCDF x₁) / stdNormalPDF x₁ ≤ 1 / x₁ - 1 / x₁ ^ 3 + 3 / x₁ ^ 5 :=
    (div_le_iff₀ (stdNormalPDF_pos x₁)).mpr (normalTail_le_mills hx1_pos)
  have hm2_lo : 1 / x₂ - 1 / x₂ ^ 3 ≤ (1 - stdNormalCDF x₂) / stdNormalPDF x₂ :=
    (le_div_iff₀ (stdNormalPDF_pos x₂)).mpr (normalTail_ge_mills hx2_pos)
  have hm2_hi : (1 - stdNormalCDF x₂) / stdNormalPDF x₂ ≤ 1 / x₂ - 1 / x₂ ^ 3 + 3 / x₂ ^ 5 :=
    (div_le_iff₀ (stdNormalPDF_pos x₂)).mpr (normalTail_le_mills hx2_pos)
  have hinv_diff : 1 / x₁ - 1 / x₂ = s / (x₁ * x₂) := by
    field_simp [hx1_pos.ne', hx2_pos.ne']; linarith [hx_diff]
  have hx1x2 : x₁ * x₂ = h ^ 2 / s ^ 2 - s ^ 2 / 4 := by
    rw [hx1_eq, hx2_eq]; ring
  have hinv_lo : s ^ 3 / h ^ 2 ≤ 1 / x₁ - 1 / x₂ := by
    rw [hinv_diff, div_le_div_iff₀ (by positivity) (mul_pos hx1_pos hx2_pos), hx1x2]
    have hmul : s ^ 3 * (h ^ 2 / s ^ 2 - s ^ 2 / 4) = s * h ^ 2 - s ^ 5 / 4 := by
      field_simp [hs.ne']
    rw [hmul]
    linarith [pow_pos hs 5]
  have hsq4 : s ^ 4 ≤ h ^ 2 := by
    have := mul_le_mul hsmall hsmall (sq_nonneg s) hh.le
    linarith [show s ^ 2 * s ^ 2 = s ^ 4 by ring, show h * h = h ^ 2 by ring]
  have hinv_hi : 1 / x₁ - 1 / x₂ ≤ (s ^ 3 / h ^ 2) * (1 + s ^ 4 / h ^ 2) := by
    rw [hinv_diff, hx1x2]
    have hden_pos : 0 < h ^ 2 / s ^ 2 - s ^ 2 / 4 := by
      have : s ^ 2 / 4 ≤ h ^ 2 / (4 * s ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith [show s ^ 2 * (4 * s ^ 2) = 4 * s ^ 4 by ring]
      have hsplit : h ^ 2 / s ^ 2 - h ^ 2 / (4 * s ^ 2) = 3 * h ^ 2 / (4 * s ^ 2) := by ring
      linarith [show 0 < 3 * h ^ 2 / (4 * s ^ 2) by positivity]
    rw [div_le_iff₀ hden_pos]
    have hprod : s ^ 3 / h ^ 2 * (1 + s ^ 4 / h ^ 2) * (h ^ 2 / s ^ 2 - s ^ 2 / 4) =
        s + (3 / 4) * s ^ 5 / h ^ 2 - s ^ 9 / (4 * h ^ 4) := by
      field_simp [hs.ne', hh.ne']; ring
    rw [hprod]
    have h1 : s ^ 9 / (4 * h ^ 4) ≤ (1 / 4) * s ^ 5 / h ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hm := mul_le_mul_of_nonneg_left hsq4 (show 0 ≤ s ^ 5 * h ^ 2 by positivity)
      linarith [show s ^ 5 * h ^ 2 * s ^ 4 = s ^ 9 * h ^ 2 by ring,
        show s ^ 5 * h ^ 2 * h ^ 2 = 1 / 4 * s ^ 5 * (4 * h ^ 4) by ring]
    have hhalf : 0 ≤ s ^ 5 / h ^ 2 := by positivity
    have hsplit : 3 / 4 * s ^ 5 / h ^ 2 = 1 / 4 * s ^ 5 / h ^ 2 + 1 / 2 * (s ^ 5 / h ^ 2) := by ring
    linarith [h1, hhalf, hsplit]
  have hcube_diff : 1 / x₁ ^ 3 - 1 / x₂ ^ 3 ≤ 54 * s ^ 5 / h ^ 4 := by
    have h1 : 1 / x₁ ^ 3 - 1 / x₂ ^ 3 = s * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) / (x₁ ^ 3 * x₂ ^ 3) := by
      field_simp [hx1_pos.ne', hx2_pos.ne']; rw [← hx_diff]; ring
    rw [h1]
    have hx2_hi : x₂ ≤ 3 * h / (2 * s) := by
      rw [hx2_eq]
      have hadd : h / s + h / (2 * s) = 3 * h / (2 * s) := by ring
      linarith [hs_le, hadd]
    have hx1_hi : x₁ ≤ 3 * h / (2 * s) := by linarith [hx_diff]
    have h1sq : x₁ ^ 2 ≤ (3 * h / (2 * s)) ^ 2 := pow_le_pow_left₀ hx1_pos.le hx1_hi 2
    have h2sq : x₂ ^ 2 ≤ (3 * h / (2 * s)) ^ 2 := pow_le_pow_left₀ hx2_pos.le hx2_hi 2
    have h12 : x₁ * x₂ ≤ (3 * h / (2 * s)) ^ 2 := by
      rw [sq]; exact mul_le_mul hx1_hi hx2_hi hx2_pos.le (by positivity)
    have hnum : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 ≤ 27 * h ^ 2 / (4 * s ^ 2) := by
      have : 3 * (3 * h / (2 * s)) ^ 2 = 27 * h ^ 2 / (4 * s ^ 2) := by ring
      linarith
    have hden : (h / (2 * s)) ^ 3 * (h / s) ^ 3 ≤ x₁ ^ 3 * x₂ ^ 3 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hx1_lo 3)
        (pow_le_pow_left₀ (by positivity) hx2_lo 3) (by positivity) (by positivity)
    have hden_eq : (h / (2 * s)) ^ 3 * (h / s) ^ 3 = h ^ 6 / (8 * s ^ 6) := by ring
    rw [hden_eq] at hden
    calc
      s * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) / (x₁ ^ 3 * x₂ ^ 3)
          ≤ (s * (27 * h ^ 2 / (4 * s ^ 2))) / (h ^ 6 / (8 * s ^ 6)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum hs.le) (by positivity) hden
      _ = 54 * s ^ 5 / h ^ 4 := by field_simp [hs.ne', hh.ne']; ring
  have hx1_5 : 3 / x₁ ^ 5 ≤ 96 * s ^ 5 / h ^ 5 := by
    have h5 : (h / (2 * s)) ^ 5 ≤ x₁ ^ 5 := pow_le_pow_left₀ (by positivity) hx1_lo 5
    calc
      3 / x₁ ^ 5 ≤ 3 / (h / (2 * s)) ^ 5 := div_le_div_of_nonneg_left (by norm_num) (by positivity) h5
      _ = 96 * s ^ 5 / h ^ 5 := by field_simp [hs.ne', hh.ne']; ring
  have hx2_5 : 3 / x₂ ^ 5 ≤ 96 * s ^ 5 / h ^ 5 := by
    have hle : x₁ ≤ x₂ := by linarith [hx_diff]
    exact (div_le_div_of_nonneg_left (by norm_num) (pow_pos hx1_pos 5)
      (pow_le_pow_left₀ hx1_pos.le hle 5)).trans hx1_5
  have hcube_nonneg : 0 ≤ 1 / x₁ ^ 3 - 1 / x₂ ^ 3 := by
    have hle : x₁ ≤ x₂ := by linarith [hx_diff]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (pow_pos hx1_pos 3)
      (pow_le_pow_left₀ hx1_pos.le hle 3))
  constructor
  · rw [hJ_eq, ← hphi_lead, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (stdNormalPDF_pos x₂).le
    have hdiff_lo : (s ^ 3 / h ^ 2) * (1 - err) ≤
        (1 / x₁ - 1 / x₂) - (1 / x₁ ^ 3 - 1 / x₂ ^ 3) - 3 / x₂ ^ 5 := by
      have hmul : (s ^ 3 / h ^ 2) * err =
          s ^ 7 / h ^ 4 + 54 * s ^ 5 / h ^ 4 + 96 * s ^ 5 / h ^ 5 := by
        unfold err; ring
      have hpos7 : 0 ≤ s ^ 7 / h ^ 4 := by positivity
      linarith [hinv_lo, hcube_diff, hx2_5, hmul, hpos7]
    linarith [hm1_lo, hm2_hi, hdiff_lo]
  · rw [hJ_eq]
    have hdiff_hi : (1 - stdNormalCDF x₁) / stdNormalPDF x₁ -
        (1 - stdNormalCDF x₂) / stdNormalPDF x₂ ≤ (s ^ 3 / h ^ 2) * (1 + err) := by
      have hmul : (s ^ 3 / h ^ 2) * err =
          s ^ 7 / h ^ 4 + 54 * s ^ 5 / h ^ 4 + 96 * s ^ 5 / h ^ 5 := by
        unfold err; ring
      have hpos5 : 0 ≤ 54 * s ^ 5 / h ^ 4 := by positivity
      have h1 : (s ^ 3 / h ^ 2) * (1 + s ^ 4 / h ^ 2) = s ^ 3 / h ^ 2 + s ^ 7 / h ^ 4 := by ring
      linarith [hm1_hi, hm2_lo, hinv_hi, hcube_nonneg, hx1_5, hmul, hpos5, h1]
    have hexp_le : Real.exp (-(s ^ 2 / 8)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc
      stdNormalPDF x₂ * ((1 - stdNormalCDF x₁) / stdNormalPDF x₁ -
          (1 - stdNormalCDF x₂) / stdNormalPDF x₂)
          ≤ stdNormalPDF x₂ * ((s ^ 3 / h ^ 2) * (1 + err)) :=
            mul_le_mul_of_nonneg_left hdiff_hi (stdNormalPDF_pos x₂).le
      _ = lead * Real.exp (-(s ^ 2 / 8)) * (1 + err) := by rw [← mul_assoc, hphi_lead]
      _ ≤ lead * 1 * (1 + err) := by
            apply mul_le_mul_of_nonneg_right _ (by unfold err; positivity)
            exact mul_le_mul_of_nonneg_left hexp_le (by unfold lead; positivity)
      _ = lead * (1 + err) := by ring

/-- For `x > exp 2`, `x ↦ floorTVH (x * √χ / √n) (a + c * log x / √x)` is strictly increasing. -/
theorem floorTV_x_strictMono {a c χ : ℝ} {n : ℕ} (ha0 : 0 < a) (hc : 0 < c)
    (hχ : 0 < χ) (hn : 0 < n) :
    StrictMonoOn (fun x => floorTVH (x * Real.sqrt χ / Real.sqrt n) (a + c * Real.log x / Real.sqrt x))
      (Set.Ioi (Real.exp 2)) := by
  have hr_anti : AntitoneOn (fun x => a + c * Real.log x / Real.sqrt x) (Set.Ioi (Real.exp 2)) := by
    have hderiv (x : ℝ) (hx : Real.exp 2 < x) :
        HasDerivAt (fun u => a + c * Real.log u / Real.sqrt u)
          (c * (1 - Real.log x / 2) / (x * Real.sqrt x)) x := by
      have hx0 : 0 < x := (Real.exp_pos 2).trans hx
      have h1 := Real.hasDerivAt_log hx0.ne'
      have h2 := Real.hasDerivAt_sqrt hx0.ne'
      have hdiv := h1.fun_div h2 (Real.sqrt_pos.mpr hx0).ne'
      have hmul := (hdiv.const_mul c).const_add a
      have heq : (fun u => a + c * Real.log u / Real.sqrt u) =
          (fun u => a + c * (Real.log u / Real.sqrt u)) := funext fun u => by ring
      rw [heq]
      have hd : c * ((x⁻¹ * Real.sqrt x - Real.log x * (1 / (2 * Real.sqrt x))) / Real.sqrt x ^ 2) =
          c * (1 - Real.log x / 2) / (x * Real.sqrt x) := by
        rw [Real.sq_sqrt hx0.le]
        field_simp [hx0.ne', (Real.sqrt_pos.mpr hx0).ne']
        rw [Real.sq_sqrt hx0.le]
        ring
      rwa [hd] at hmul
    apply antitoneOn_of_deriv_nonpos (convex_Ioi (Real.exp 2))
    · intro x hx; exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Ioi] at hx; exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have hx0 : 0 < x := (Real.exp_pos 2).trans hx
      have hlog_gt : 2 < Real.log x := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hx
      rw [(hderiv x hx).deriv]
      have hnum : c * (1 - Real.log x / 2) ≤ 0 := by nlinarith
      exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  intro x hx y hy hxy
  have hx0 : 0 < x := (Real.exp_pos 2).trans hx
  have hy0 : 0 < y := (Real.exp_pos 2).trans hy
  have hsx : 0 < x * Real.sqrt χ / Real.sqrt n := by positivity
  have hsy : 0 < y * Real.sqrt χ / Real.sqrt n := by positivity
  have hs_lt : x * Real.sqrt χ / Real.sqrt n < y * Real.sqrt χ / Real.sqrt n :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hxy (Real.sqrt_pos.mpr hχ))
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  have hrx_pos : 0 < a + c * Real.log x / Real.sqrt x := by
    have : 2 < Real.log x := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hx
    positivity
  have hry_pos : 0 < a + c * Real.log y / Real.sqrt y := by
    have : 2 < Real.log y := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hy
    positivity
  have hry_le : a + c * Real.log y / Real.sqrt y ≤ a + c * Real.log x / Real.sqrt x :=
    hr_anti hx hy hxy.le
  have hstep1 : floorTVH (x * Real.sqrt χ / Real.sqrt n) (a + c * Real.log x / Real.sqrt x) ≤
      floorTVH (x * Real.sqrt χ / Real.sqrt n) (a + c * Real.log y / Real.sqrt y) := by
    rcases eq_or_lt_of_le hry_le with heq | hlt
    · rw [heq]
    · exact (floorTVH_strictAnti_r hsx (Set.mem_Ioi.mpr hry_pos) (Set.mem_Ioi.mpr hrx_pos) hlt).le
  have hstep2 : floorTVH (x * Real.sqrt χ / Real.sqrt n) (a + c * Real.log y / Real.sqrt y) <
      floorTVH (y * Real.sqrt χ / Real.sqrt n) (a + c * Real.log y / Real.sqrt y) := by
    have hsm : StrictMonoOn (fun s => floorTVH s (a + c * Real.log y / Real.sqrt y)) (Set.Ioi 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
      · intro s hs; exact (hasDerivAt_floorTVH_s hs hry_pos).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Ioi] at hs
        rw [(hasDerivAt_floorTVH_s hs hry_pos).deriv]
        exact mul_pos hry_pos (stdNormalPDF_pos _)
    exact hsm hsx hsy hs_lt
  exact hstep1.trans_lt hstep2

/-- The critical TV-floor equation function `F_n(u) = h² n / (χ u²) - log u + 5 log log u`. -/
def floorCritF (h χ : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  h ^ 2 * n / (χ * u ^ 2) - Real.log u + 5 * Real.log (Real.log u)

theorem hasDerivAt_floorCritF {h χ : ℝ} {n : ℕ} (hχ : 0 < χ) {u : ℝ} (hu : Real.exp 5 < u) :
    HasDerivAt (floorCritF h χ n)
      (-(2 * h ^ 2 * (n : ℝ) / (χ * u ^ 3)) - (1 - 5 / Real.log u) / u) u := by
  have hu0 : 0 < u := (Real.exp_pos 5).trans hu
  have hlog5 : 5 < Real.log u := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 5) hu
  have hlog0 : 0 < Real.log u := by linarith
  have hd1 : HasDerivAt (fun x : ℝ => h ^ 2 * (n : ℝ) / (χ * x ^ 2))
      (-(2 * h ^ 2 * (n : ℝ) / (χ * u ^ 3))) u := by
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have hinv := (hpow.inv (pow_ne_zero 2 hu0.ne')).const_mul (h ^ 2 * (n : ℝ) / χ)
    have heq : (fun x : ℝ => h ^ 2 * (n : ℝ) / (χ * x ^ 2)) =
        (fun x : ℝ => (h ^ 2 * (n : ℝ) / χ) * (x ^ 2)⁻¹) := funext fun x => by ring
    rw [heq]
    have hd : h ^ 2 * (n : ℝ) / χ * (-(2 * u) / (u ^ 2) ^ 2) =
        -(2 * h ^ 2 * (n : ℝ) / (χ * u ^ 3)) := by field_simp [hu0.ne', hχ.ne']
    rwa [hd] at hinv
  have hd2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu0.ne'
  have hd3 : HasDerivAt (fun x => 5 * Real.log (Real.log x)) (5 / (u * Real.log u)) u := by
    have hc : HasDerivAt (fun x => Real.log (Real.log x)) ((Real.log u)⁻¹ * u⁻¹) u :=
      HasDerivAt.comp u (Real.hasDerivAt_log hlog0.ne') (Real.hasDerivAt_log hu0.ne')
    have hm := hc.const_mul 5
    have hd : 5 * ((Real.log u)⁻¹ * u⁻¹) = 5 / (u * Real.log u) := by
      field_simp [hu0.ne', hlog0.ne']
    rwa [hd] at hm
  unfold floorCritF
  have hcomb := (hd1.fun_sub hd2).fun_add hd3
  have hd : -(2 * h ^ 2 * (n : ℝ) / (χ * u ^ 3)) - u⁻¹ + 5 / (u * Real.log u) =
      -(2 * h ^ 2 * (n : ℝ) / (χ * u ^ 3)) - (1 - 5 / Real.log u) / u := by
    field_simp [hu0.ne', hlog0.ne']; ring
  rwa [hd] at hcomb

theorem floorCritF_strictAnti {h χ : ℝ} {n : ℕ} (hχ : 0 < χ) :
    StrictAntiOn (floorCritF h χ n) (Set.Ioi (Real.exp 5)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi (Real.exp 5))
  · intro u hu; exact (hasDerivAt_floorCritF hχ hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    have hu0 : 0 < u := (Real.exp_pos 5).trans hu
    have hlog5 : 5 < Real.log u := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 5) hu
    have hlog0 : 0 < Real.log u := by linarith
    rw [(hasDerivAt_floorCritF hχ hu).deriv]
    have h1 : 0 ≤ 2 * h ^ 2 * (n : ℝ) / (χ * u ^ 3) := by positivity
    have h2 : 0 < (1 - 5 / Real.log u) / u := by
      apply div_pos _ hu0
      rw [sub_pos, div_lt_one hlog0]
      exact hlog5
    linarith

end

open Lean in
run_cmd do
  for decl in [``normalTail_ge_mills, ``normalTail_le_mills, ``floorTV_excess_bounds,
      ``floorTV_x_strictMono, ``floorCritF, ``hasDerivAt_floorCritF, ``floorCritF_strictAnti] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
