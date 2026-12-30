import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.EdgeSum

/-!
# Raising the tangential contour
-/

open Filter Topology Metric Set Complex MeasureTheory
open scoped Interval

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

lemma exists_prim {U : Set ℂ} (hU : Convex ℝ U) (ho : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) : ∃ F : ℂ → ℂ, ∀ w ∈ U, HasDerivAt F (f w) w := by
  obtain ⟨F, hF⟩ := hU.exists_forall_hasDerivWithinAt hf
  exact ⟨F, fun w hw => (hF w hw).hasDerivAt (ho.mem_nhds hw)⟩

lemma path_int {U : Set ℂ} {F f : ℂ → ℂ} (hF : ∀ w ∈ U, HasDerivAt F (f w) w)
    (hf : ContinuousOn f U) {a b : ℝ} {γ γ' : ℝ → ℂ}
    (hγ : ∀ u ∈ [[a, b]], HasDerivAt γ (γ' u) u) (hm : ∀ u ∈ [[a, b]], γ u ∈ U)
    (hc : ContinuousOn γ' [[a, b]]) :
    ∫ u in a..b, f (γ u) * γ' u = F (γ b) - F (γ a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => F (γ u)) (fun u hu => ?_) ?_
  · have := (hF _ (hm u hu)).scomp u (hγ u hu)
    refine this.congr_deriv ?_
    rw [smul_eq_mul, mul_comm]
  · refine ((hf.comp (fun u hu => (hγ u hu).continuousAt.continuousWithinAt) hm).mul
      hc).intervalIntegrable

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {r : ℝ} {V : Finset (ℝ × ℝ)} {L r₀ : ℝ}

lemma gam_deriv (c : Cut L r₀) (t : ℂ) (u : ℝ) : HasDerivAt (gam c t) (gam' c t u) u := by
  have h1 : HasDerivAt (fun u : ℝ => (c.θ.f u : ℂ)) (c.θ.f' u : ℂ) u := (c.θ.h1 u).ofReal_comp
  have h2 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
  have h3 := h2.add (((h1.const_sub 1).const_mul I).mul_const (t.im : ℂ))
  refine h3.congr_deriv ?_
  unfold gam'; ring

lemma gam_re_im (c : Cut L r₀) (t : ℂ) (u : ℝ) :
    (gam c t u).re = u ∧ (gam c t u).im = (1 - c.θ.f u) * t.im := by
  have : gam c t u = (u : ℂ) + ((1 - c.θ.f u) * t.im : ℝ) * I := by unfold gam; push_cast; ring
  rw [this]; simp

lemma kin_diffAt (hμ : Bdd μ r) (n : ℝ × ℝ) {g : ℝ × ℝ → ℂ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖g x‖ ≤ C) (z t : ℂ) {w : ℂ}
    (hw : MM μ (fr n z w) ≠ 0) : DifferentiableAt ℂ (kin μ n g z t) w := by
  have h1 : DifferentiableAt ℂ (qq μ g) (fr n z w) := (qq_deriv hμ hg hC hw).differentiableAt
  have h2 : DifferentiableAt ℂ (fun w => fr n z w) w := by unfold fr; fun_prop
  have h3 : DifferentiableAt ℂ (fun w => qq μ g (fr n z w)) w := h1.comp w h2
  unfold kin
  exact (by fun_prop : DifferentiableAt ℂ (fun w => cexp (-(w - t) ^ 2 / 2)) w).mul h3

/-- **The tangential contour raised to height `h`.** -/
theorem Jin_split (hμ : Bdd μ r) (T : Tube μ V L r₀) (c : Cut L r₀) {n : ℝ × ℝ}
    (hn : n ∈ edges V) {g : ℝ × ℝ → ℂ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖g x‖ ≤ C) {z t : ℂ} (hz : R2 L r₀ ≤ z.re) {h : ℝ}
    (hh0 : 0 ≤ h) (ht : h ≤ t.im) : Jin μ c n g z t = RI L h (kin μ n g z t) +
      ((∫ x in (-L)..L, kin μ n g z t (x + h * I)) +
        I * (∫ y in h..t.im, kin μ n g z t (L + y * I)) -
        I * ∫ y in h..t.im, kin μ n g z t (-L + y * I)) := by
  have hL := T.Lpos
  set f := kin μ n g z t with hf
  have hd : ∀ w : ℂ, |w.re| ≤ 2 * L → (w.im = 0 ∨ L / 2 ≤ |w.re|) → DifferentiableAt ℂ f w :=
    fun w h1 h2 => kin_diffAt hμ n hg hC z t ((strip_good T hn hz h1 h2).ne hμ)
  set Up : Set ℂ := {w | L / 2 < w.re ∧ w.re < 2 * L} with hUp
  set Um : Set ℂ := {w | -(2 * L) < w.re ∧ w.re < -(L / 2)} with hUm
  have cUp : Convex ℝ Up := (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  have cUm : Convex ℝ Um := (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  have oUp : IsOpen Up := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)
  have oUm : IsOpen Um := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)
  have dUp : DifferentiableOn ℂ f Up := fun w hw => (hd w
    (by rw [abs_of_pos (by linarith [hw.1])]; exact hw.2.le)
    (Or.inr (by rw [abs_of_pos (by linarith [hw.1])]; exact hw.1.le))).differentiableWithinAt
  have dUm : DifferentiableOn ℂ f Um := fun w hw => (hd w
    (by rw [abs_of_neg (by linarith [hw.2])]; linarith [hw.1])
    (Or.inr (by rw [abs_of_neg (by linarith [hw.2])]; linarith [hw.2]))).differentiableWithinAt
  obtain ⟨Fp, hFp⟩ := exists_prim cUp oUp dUp
  obtain ⟨Fm, hFm⟩ := exists_prim cUm oUm dUm
  set u₀ := 9 * L / 16 with hu0
  have hgam : ∀ u : ℝ, |u| ≤ 5 * L / 8 → gam c t u = u := fun u hu => by
    unfold gam; rw [c.θ1 u hu]; simp
  have hgamL : ∀ u : ℝ, 3 * L / 4 ≤ |u| → gam c t u = u + t.im * I := fun u hu => by
    unfold gam; rw [c.θ0 u hu]; push_cast; ring
  have hid : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (u : ℂ)) 1 u := fun u =>
    (hasDerivAt_id u).ofReal_comp
  have hve : ∀ (b : ℂ) (y : ℝ), HasDerivAt (fun y : ℝ => b + y * I) I y := fun b y => by
    simpa using ((hid y).mul_const I).const_add b
  have hcg : ∀ s, ContinuousOn (gam' c t) s := fun s => by
    have := c.θ.c1
    exact (by unfold gam'; fun_prop : Continuous (gam' c t)).continuousOn
  have ht0 : 0 ≤ t.im := hh0.trans ht
  -- right band
  have mp1 : ∀ u ∈ [[u₀, L]], gam c t u ∈ Up := fun u hu => by
    rw [uIcc_of_le (by rw [hu0]; linarith)] at hu
    refine ⟨?_, ?_⟩ <;> rw [(gam_re_im c t u).1] <;> linarith [hu.1, hu.2]
  have mp2 : ∀ u ∈ [[u₀, L]], (u : ℂ) ∈ Up := fun u hu => by
    rw [uIcc_of_le (by rw [hu0]; linarith)] at hu
    refine ⟨?_, ?_⟩ <;> rw [ofReal_re] <;> linarith [hu.1, hu.2]
  have mp3 : ∀ y : ℝ, (L + y * I : ℂ) ∈ Up := fun y => by
    refine ⟨?_, ?_⟩ <;> simp <;> linarith
  have mm1 : ∀ u ∈ [[-L, -u₀]], gam c t u ∈ Um := fun u hu => by
    rw [uIcc_of_le (by rw [hu0]; linarith)] at hu
    refine ⟨?_, ?_⟩ <;> rw [(gam_re_im c t u).1] <;> linarith [hu.1, hu.2]
  have mm2 : ∀ u ∈ [[-L, -u₀]], (u : ℂ) ∈ Um := fun u hu => by
    rw [uIcc_of_le (by rw [hu0]; linarith)] at hu
    refine ⟨?_, ?_⟩ <;> rw [ofReal_re] <;> linarith [hu.1, hu.2]
  have mm3 : ∀ y : ℝ, (-L + y * I : ℂ) ∈ Um := fun y => by
    refine ⟨?_, ?_⟩ <;> simp <;> linarith
  have R1 := path_int hFp dUp.continuousOn (fun u _ => gam_deriv c t u) mp1 (hcg _)
  have R2' := path_int hFp dUp.continuousOn (fun u _ => hid u) mp2 continuousOn_const
  have R3 := path_int hFp dUp.continuousOn (a := 0) (b := t.im) (fun u _ => hve L u)
    (fun y _ => mp3 y) continuousOn_const
  have M1 := path_int hFm dUm.continuousOn (fun u _ => gam_deriv c t u) mm1 (hcg _)
  have M2 := path_int hFm dUm.continuousOn (fun u _ => hid u) mm2 continuousOn_const
  have M3 := path_int hFm dUm.continuousOn (a := 0) (b := t.im) (fun u _ => hve (-L) u)
    (fun y _ => mm3 y) continuousOn_const
  have hau0 : |u₀| ≤ 5 * L / 8 := by rw [abs_of_pos (by positivity)]; rw [hu0]; linarith
  have haL : 3 * L / 4 ≤ |L| := by rw [abs_of_pos hL]; linarith
  rw [hgam u₀ hau0, hgamL L haL] at R1
  rw [hgam (-u₀) (by rw [abs_neg]; exact hau0), hgamL (-L) (by rw [abs_neg]; exact haL)] at M1
  simp only [mul_one, ofReal_zero, zero_mul, add_zero] at R2' R3 M2 M3
  rw [intervalIntegral.integral_mul_const] at R3 M3
  -- splitting the path
  have hcpath : ContinuousOn (fun u => f (gam c t u) * gam' c t u) (Icc (-L) L) := by
    refine ContinuousOn.mul (fun u hu => ?_) (hcg _)
    have hd1 : ContinuousAt f (gam c t u) := (hd _ (by
      rw [(gam_re_im c t u).1]; exact (abs_le.mpr hu).trans (by linarith)) (by
      rw [(gam_re_im c t u).1, (gam_re_im c t u).2]
      by_cases h1 : |u| ≤ 5 * L / 8
      · left; rw [c.θ1 u h1]; ring
      · right; linarith [not_le.mp h1])).continuousAt
    exact (ContinuousAt.comp hd1 (gam_deriv c t u).continuousAt).continuousWithinAt
  have hcreal : ContinuousOn (fun u : ℝ => f u) (Icc (-L) L) := fun u hu =>
    (ContinuousAt.comp (hd _ (by
      rw [ofReal_re]; exact (abs_le.mpr hu).trans (by linarith)) (Or.inl (ofReal_im u))).continuousAt
      (hid u).continuousAt).continuousWithinAt
  have ii : ∀ {φ : ℝ → ℂ}, ContinuousOn φ (Icc (-L) L) → ∀ a b, a ∈ Icc (-L) L →
      b ∈ Icc (-L) L → IntervalIntegrable φ volume a b := fun hφ a b ha hb =>
    (hφ.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have m1 : -L ∈ Icc (-L) L := ⟨le_rfl, by linarith⟩
  have m2 : L ∈ Icc (-L) L := ⟨by linarith, le_rfl⟩
  have m3 : u₀ ∈ Icc (-L) L := ⟨by rw [hu0]; linarith, by rw [hu0]; linarith⟩
  have m4 : -u₀ ∈ Icc (-L) L := ⟨by rw [hu0]; linarith, by rw [hu0]; linarith⟩
  have hJ : Jin μ c n g z t = ∫ u in (-L)..L, f (gam c t u) * gam' c t u := by
    rw [Jin, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have s1 : ∫ u in (-L)..L, f (gam c t u) * gam' c t u =
      (∫ u in (-L)..(-u₀), f (gam c t u) * gam' c t u) +
      (∫ u in (-u₀)..u₀, f (gam c t u) * gam' c t u) + ∫ u in u₀..L, f (gam c t u) * gam' c t u := by
    rw [intervalIntegral.integral_add_adjacent_intervals (ii hcpath _ _ m1 m4)
      (ii hcpath _ _ m4 m3), intervalIntegral.integral_add_adjacent_intervals
      (ii hcpath _ _ m1 m3) (ii hcpath _ _ m3 m2)]
  have s2 : ∫ u in (-L)..L, f u = (∫ u in (-L)..(-u₀), f u) + (∫ u in (-u₀)..u₀, f u) +
      ∫ u in u₀..L, f u := by
    rw [intervalIntegral.integral_add_adjacent_intervals (ii hcreal _ _ m1 m4)
      (ii hcreal _ _ m4 m3), intervalIntegral.integral_add_adjacent_intervals
      (ii hcreal _ _ m1 m3) (ii hcreal _ _ m3 m2)]
  have s3 : ∫ u in (-u₀)..u₀, f (gam c t u) * gam' c t u = ∫ u in (-u₀)..u₀, f u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by rw [hu0]; linarith)] at hu
    have hu' : |u| < 5 * L / 8 := (abs_le.mpr hu).trans_lt (by rw [hu0]; linarith)
    show f (gam c t u) * gam' c t u = f u
    rw [hgam u hu'.le]; unfold gam'; rw [c.dθ1 u hu']; simp
  -- vertical splits
  have vp : ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ => f (L + y * I)) volume a b := fun a b =>
    (dUp.continuousOn.comp (fun y _ => (hve L y).continuousAt.continuousWithinAt)
      fun y _ => mp3 y : ContinuousOn _ [[a, b]]).intervalIntegrable
  have vm : ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ => f (-L + y * I)) volume a b := fun a b =>
    (dUm.continuousOn.comp (fun y _ => (hve (-L) y).continuousAt.continuousWithinAt)
      fun y _ => mm3 y : ContinuousOn _ [[a, b]]).intervalIntegrable
  have v1 := intervalIntegral.integral_add_adjacent_intervals (vp 0 h) (vp h t.im)
  have v2 := intervalIntegral.integral_add_adjacent_intervals (vm 0 h) (vm h t.im)
  rw [hJ, s1, s3, RI]
  have e : (∫ u in (-L)..L, f u) + I * (∫ y in (0:ℝ)..t.im, f (L + y * I)) -
      I * (∫ y in (0:ℝ)..t.im, f (-L + y * I)) =
      (∫ u in (-L)..(-u₀), f (gam c t u) * gam' c t u) + (∫ u in (-u₀)..u₀, f u) +
        ∫ u in u₀..L, f (gam c t u) * gam' c t u := by
    rw [s2, R1, M1]
    push_cast at *
    linear_combination R2' + M2 + R3 - M3
  rw [← e, ← v1, ← v2]; ring

end InfoTheory.PaperProofs.PolygonalGaussianSupport
