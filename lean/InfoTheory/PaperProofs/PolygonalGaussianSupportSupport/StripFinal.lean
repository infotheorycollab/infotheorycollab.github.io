import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.StripInstance
import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.CurveFinal

/-!
# The strip data of the actual channel, and Theorem 2 for hull data
-/

open Filter Topology Metric Set Complex MeasureTheory
open scoped Interval

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {r : ℝ} {V : Finset (ℝ × ℝ)} {L r₀ : ℝ}

/-! ### Conjugation symmetry -/

lemma qq_conj {g : ℝ × ℝ → ℝ} (z : ℂ × ℂ) :
    qq μ (fun x => (g x : ℂ)) (star z) = star (qq μ (fun x => (g x : ℂ)) z) := by
  unfold qq
  rw [mg_one, mg_one, mg_conj, mg_conj (g := fun _ => 1), star_div₀]

lemma fr_star (n : ℝ × ℝ) (z w : ℂ) : fr n (star z) (star w) = star (fr n z w) := by
  simp [fr, Prod.ext_iff]

lemma pn_star (n : ℝ × ℝ) (s : ℂ × ℂ) : pn n (star s) = star (pn n s) := by simp [pn]
lemma tn_star (n : ℝ × ℝ) (s : ℂ × ℂ) : tn n (star s) = star (tn n s) := by simp [tn]

lemma gk_star (w t : ℂ) : gk (star w) (star t) = star (gk w t) := by
  simp only [gk, Complex.star_def, ← Complex.exp_conj]
  rw [map_div₀, map_neg, map_pow, map_sub, map_ofNat (starRingEnd ℂ) 2]

lemma norm_starC (z : ℂ) : ‖star z‖ = ‖z‖ := Complex.norm_conj z
lemma norm_starP (s : ℂ × ℂ) : ‖star s‖ = ‖s‖ := by
  rw [Prod.norm_def, Prod.norm_def, Prod.fst_star, Prod.snd_star, norm_starC, norm_starC]

lemma Jin_conj (c : Cut L r₀) (n : ℝ × ℝ) {g : ℝ × ℝ → ℝ} (z t : ℂ) :
    Jin μ c n (fun x => (g x : ℂ)) (star z) (star t) =
      star (Jin μ c n (fun x => (g x : ℂ)) z t) := by
  unfold Jin
  simp only [Complex.star_def]
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
  have h1 : gam c (star t) u = star (gam c t u) := by simp [gam]
  have h2 : gam' c (star t) u = star (gam' c t u) := by simp [gam']
  simp only [← Complex.star_def]
  rw [h1, h2, kin_eq, kin_eq, fr_star, qq_conj, gk_star, star_mul', star_mul']

lemma JJ_conj (c : Cut L r₀) (n : ℝ × ℝ) {g : ℝ × ℝ → ℝ} (s : ℂ × ℂ) :
    JJ μ c n (fun x => (g x : ℂ)) (star s) = star (JJ μ c n (fun x => (g x : ℂ)) s) := by
  have h1 : (pn n (star s)).re = (pn n s).re := by rw [pn_star]; simp
  have h2 : ∀ v : ℝ, (v + I * (pn n (star s)).im : ℂ) = star (v + I * (pn n s).im : ℂ) :=
    fun v => by rw [pn_star]; simp
  have key : ∀ v : ℝ, (Real.exp (-(v - (pn n (star s)).re) ^ 2 / 2) : ℂ) *
      Jin μ c n (fun x => (g x : ℂ)) (v + I * (pn n (star s)).im) (tn n (star s)) =
      (starRingEnd ℂ) ((Real.exp (-(v - (pn n s).re) ^ 2 / 2) : ℂ) *
        Jin μ c n (fun x => (g x : ℂ)) (v + I * (pn n s).im) (tn n s)) := fun v => by
    rw [h1, h2, tn_star, Jin_conj, map_mul, Complex.conj_ofReal]; rfl
  have e1 : (starRingEnd ℂ) ((2 * Real.pi : ℂ)⁻¹) = (2 * Real.pi : ℂ)⁻¹ := by
    rw [map_inv₀, map_mul, Complex.conj_ofReal, map_ofNat (starRingEnd ℂ) 2]
  rw [JJ, JJ, Complex.star_def, map_mul, e1, ← integral_conj]
  simp only [key]

/-- The zero list used in the lower half-plane. -/
noncomputable def Zm (Z : Finset ℂ) : Finset ℂ := Z.map ⟨fun w => -star w, fun _ _ h =>
  star_injective (neg_injective h)⟩

lemma gk_refl (w t : ℂ) : gk (-star w) (-t) = star (gk w (star t)) := by
  rw [← gk_star, star_star]
  simp only [gk]; congr 1; ring

lemma Bsum_Zm (Z : Finset ℂ) (d : ℂ → ℕ) (t : ℂ) :
    Bsum (Zm Z) (fun w => d (-star w)) (-t) = star (Bsum Z d (star t)) := by
  unfold Bsum Zm
  rw [Finset.sum_map, star_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  show (d (-star (-star w)) : ℂ) * gk (-star w) (-t) = _
  have e : -star (-star w) = w := by simp
  rw [gk_refl, star_mul', e]
  simp

lemma Amax_Zm (Z : Finset ℂ) (t : ℂ) : Amax (Zm Z) (-t) = Amax Z (star t) := by
  have h : ((Zm Z).sup fun w => ‖gk w (-t)‖₊) = Z.sup fun w => ‖gk w (star t)‖₊ := by
    rw [Zm, Finset.sup_map]
    refine Finset.sup_congr rfl fun w _ => ?_
    have e : gk (-star w) (-t) = star (gk w (star t)) := gk_refl w t
    show ‖gk (-star w) (-t)‖₊ = ‖gk w (star t)‖₊
    rw [e]; exact NNReal.eq (norm_starC _)
  rw [Amax, Amax, h]

/-- Transfer of the expansion from the upper to the lower half-plane. -/
lemma lower_half {J J' : ℂ × ℂ} {n : ℝ × ℝ} {s : ℂ × ℂ} {Z : Finset ℂ} {d : ℂ → ℕ} {T₀ k ε S : ℝ}
    (h : T₀ ≤ ‖tn n (star s)‖ → k * ‖star s‖ ≤ (pn n (star s)).re →
      ‖tn n (star s)‖ / 2 ≤ (tn n (star s)).im →
      ‖J' - (I * (S : ℂ) * Bsum Z d (tn n (star s))) • tauC n‖ ≤ ε * Amax Z (tn n (star s)))
    (hJ : J' = star J) (hs : T₀ ≤ ‖tn n s‖) (hp : k * ‖s‖ ≤ (pn n s).re)
    (hi : ‖tn n s‖ / 2 ≤ -(tn n s).im) :
    ‖J - (I * (S : ℂ) * ((-1 : ℝ) : ℂ) * Bsum (Zm Z) (fun w => d (-star w)) (-tn n s)) • tauC n‖ ≤
      ε * Amax (Zm Z) (-tn n s) := by
  rw [tn_star, norm_starC, norm_starP, pn_star] at h
  have h1 := h hs (by simpa using hp) (by simpa using hi)
  rw [Bsum_Zm, Amax_Zm]
  refine le_trans (le_of_eq ?_) h1
  rw [hJ, ← norm_starP]
  refine congrArg _ ?_
  have ht : star (tauC n) = tauC n := by simp [tauC, Prod.ext_iff]
  have hc : star (I * (S : ℂ) * ((-1 : ℝ) : ℂ) * star (Bsum Z d (star (tn n s)))) =
      I * (S : ℂ) * Bsum Z d (star (tn n s)) := by
    simp
  rw [star_sub, star_smul, ht, hc]

/-! ### Assembly -/

lemma coord_lin {n : ℝ × ℝ} (hn : IsUnitV n) (x : ℝ × ℝ) :
    x.1 = n.1 * dot n x + (tr n).1 * dot (tr n) x ∧
      x.2 = n.2 * dot n x + (tr n).2 * dot (tr n) x := by
  unfold IsUnitV at hn
  simp only [dot, tr]
  constructor
  · linear_combination (-x.1) * hn
  · linear_combination (-x.2) * hn

lemma avg_differentiable (hμ : Bdd μ r) {g : ℝ × ℝ → ℂ} (hg : Continuous g) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖g x‖ ≤ C) : Differentiable ℂ (avg μ g) := by
  have hrc : ∀ y : ℝ × ℝ, MM μ (rc y) ≠ 0 := fun y => (good_rc hμ y).ne hμ
  have hc : Continuous fun y : ℝ × ℝ => qq μ g (rc y) :=
    continuousOn_univ.mp ((qq_contOn hμ hg hC).comp continuous_rc.continuousOn fun y _ => hrc y)
  have hok : LapOK volume (fun y : ℝ × ℝ => qq μ g (rc y) * g2 y) := by
    have hc2 := continuous_g2
    refine ⟨(hc.mul (Complex.continuous_ofReal.comp hc2)).aestronglyMeasurable, fun R => ?_⟩
    -- `e^{R|y|} e^{-|y|²/2}` is dominated by a shifted Gaussian bump
    have hi1 : ∀ R : ℝ, Integrable fun x : ℝ => Real.exp (R * |x|) * Real.exp (-x ^ 2 / 2) := by
      intro R
      have h0 : Integrable fun x : ℝ => Real.exp (-(1/4) * x ^ 2) :=
        integrable_exp_neg_mul_sq (by norm_num)
      refine (h0.const_mul (Real.exp (R ^ 2))).mono' (by fun_prop)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [sq_nonneg (|x| / 2 - R), sq_abs x]
    have hp := ((hi1 R).mul_prod (hi1 R)).const_mul (2 * C)
    rw [← Measure.volume_eq_prod] at hp
    have hn := (hc.mul (Complex.continuous_ofReal.comp hc2)).norm
    refine hp.mono' ((hn.mul (by fun_prop : Continuous fun y : ℝ × ℝ =>
      Real.exp (R * (|y.1| + |y.2|)))).aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (g2_pos y).le]
    have hq := qq_le hμ (good_rc hμ y) hC hC0
    have e : g2 y * Real.exp (R * (|y.1| + |y.2|)) = Real.exp (R * |y.1|) *
        Real.exp (-y.1 ^ 2 / 2) * (Real.exp (R * |y.2|) * Real.exp (-y.2 ^ 2 / 2)) := by
      simp only [g2, ← Real.exp_add]; congr 1; ring
    rw [mul_assoc, e]
    exact mul_le_mul_of_nonneg_right hq (by positivity)
  have e : avg μ g = fun s => (2 * Real.pi : ℂ)⁻¹ * (cexp (-(s.1 ^ 2 + s.2 ^ 2) / 2) *
      Lap volume (fun y : ℝ × ℝ => qq μ g (rc y) * g2 y) s) := by
    funext s
    rw [avg, Lap, ← integral_const_mul (cexp (-(s.1 ^ 2 + s.2 ^ 2) / 2))]
    refine congrArg ((2 * Real.pi : ℂ)⁻¹ * ·) (integral_congr_ae (μ := volume)
      (Eventually.of_forall fun y : ℝ × ℝ => ?_))
    simp only [gk2, rc, g2]
    push_cast
    have : cexp (-((↑y.1 - s.1) ^ 2 + (↑y.2 - s.2) ^ 2) / 2) = cexp (-(s.1 ^ 2 + s.2 ^ 2) / 2) *
        (cexp (-(↑y.1 ^ 2 + ↑y.2 ^ 2) / 2) * cexp (s.1 * ↑y.1 + s.2 * ↑y.2)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [this]; ring
  rw [e]
  have := lap_differentiable hok
  fun_prop

lemma GG_differentiable (H : Hull μ V) : Differentiable ℂ (GG μ) := by
  obtain ⟨r, hμ⟩ := H.bdd
  have hr := bdd_nonneg hμ
  have h1 := avg_differentiable hμ (g := fun x => (x.1 : ℂ)) (by fun_prop) hr fun x hx => by
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith [abs_nonneg x.2]
  have h2 := avg_differentiable hμ (g := fun x => (x.2 : ℂ)) (by fun_prop) hr fun x hx => by
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith [abs_nonneg x.1]
  exact h1.prodMk h2

set_option maxHeartbeats 1000000 in
/-- **Lemmas 1 and 2 of the paper**, for the averaged posterior mean of an arbitrary law with
hull data `V`. -/
theorem exists_stripData (H : Hull μ V) : Nonempty (StripData (GG μ)) := by
  classical
  obtain ⟨r, hμ⟩ := H.bdd
  have hr := bdd_nonneg hμ
  -- one zero in the upper half-plane per edge fixes the width
  have hz : ∀ n, ∃ w : ℂ, n ∈ edges V → 0 < w.im ∧ DD μ V n (fun _ => 1) w = 0 := fun n => by
    by_cases hn : n ∈ edges V
    · obtain ⟨w, hw⟩ := DD_exists_zero H hn; exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose w₁ hw₁ using hz
  obtain ⟨L₀, -, hL₀⟩ := finite_bound (edges V) fun n => |(w₁ n).re|
  obtain ⟨L, r₀, hLL, T⟩ := exists_tube H L₀
  obtain ⟨c⟩ := exists_cut T.Lpos T.rpos
  have hL := T.Lpos
  have hceil : ∀ n, ∃ (h : ℝ) (Z : Finset ℂ) (d : ℂ → ℕ) (C₁ : ℝ),
      n ∈ edges V → Ceil μ V L n h Z d C₁ := fun n => by
    by_cases hn : n ∈ edges V
    · obtain ⟨h, Z, d, C₁, Q⟩ := exists_ceil H T hn (hw₁ n hn).2 (hw₁ n hn).1
        (((hL₀ n hn).trans hLL).trans (by linarith))
      exact ⟨h, Z, d, C₁, fun _ => Q⟩
    · exact ⟨0, ∅, fun _ => 0, 0, fun h => absurd h hn⟩
  choose h Z d C₁ hQ using hceil
  have g1c : Continuous fun x : ℝ × ℝ => x.1 := continuous_fst
  have g2c : Continuous fun x : ℝ × ℝ => x.2 := continuous_snd
  have b1 : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → |x.1| ≤ r := fun x hx => by
    linarith [abs_nonneg x.2]
  have b2 : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → |x.2| ≤ r := fun x hx => by
    linarith [abs_nonneg x.1]
  have b1' : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖(x.1 : ℂ)‖ ≤ r := fun x hx => by
    rw [Complex.norm_real]; exact b1 x hx
  have b2' : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖(x.2 : ℂ)‖ ≤ r := fun x hx => by
    rw [Complex.norm_real]; exact b2 x hx
  obtain ⟨K₁, hK₁, hdec⟩ := decomp hμ T c hr (V := V)
  obtain ⟨K₂, hK₂, hrough⟩ := JJ_rough hμ T c hr (V := V)
  set J : ℝ × ℝ → ℂ × ℂ → ℂ × ℂ := fun n s =>
    (JJ μ c n (fun x => (x.1 : ℂ)) s, JJ μ c n (fun x => (x.2 : ℂ)) s) with hJ
  set K := K₁ + K₂ + L with hK
  have hK0 : 0 ≤ K := by positivity
  -- the upper half-plane expansion
  have hup : ∀ n ∈ edges V, ∀ k > 0, ∀ ε > 0, ∃ T₀ : ℝ, ∀ s, T₀ ≤ ‖tn n s‖ →
      k * ‖s‖ ≤ (pn n s).re → ‖tn n s‖ / 2 ≤ (tn n s).im →
      ‖J n s - (I * (√(2 * Real.pi) : ℝ) * Bsum (Z n) (d n) (tn n s)) • tauC n‖ ≤
        ε * Amax (Z n) (tn n s) := by
    intro n hn k hk ε hε
    have hu := (edge_two hn).1
    obtain ⟨T₁, h1⟩ := JJ_limit H hμ T c hn (hQ n hn) g1c hr b1 (fun x => (coord_lin hu x).1) hk hε
    obtain ⟨T₂, h2⟩ := JJ_limit H hμ T c hn (hQ n hn) g2c hr b2 (fun x => (coord_lin hu x).2) hk hε
    refine ⟨max T₁ T₂, fun s hs hp hi => ?_⟩
    have a1 := h1 s ((le_max_left _ _).trans hs) hp hi
    have a2 := h2 s ((le_max_right _ _).trans hs) hp hi
    rw [Prod.norm_def]
    refine max_le (le_trans (le_of_eq ?_) a1) (le_trans (le_of_eq ?_) a2)
    · congr 1
      simp only [hJ, tauC, tr, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      push_cast; ring
    · congr 1
      simp only [hJ, tauC, tr, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
      ring
  refine ⟨{ N := edges V, ne := edges_nonempty H, unit := fun n hn => (edge_two hn).1, J := J,
            K := K, hK := hK0, dec := ?_, rough := ?_,
            Z := fun n σ => if σ = 1 then Z n else Zm (Z n),
            d := fun n σ => if σ = 1 then d n else fun w => d n (-star w),
            Zne := ?_, dpos := ?_, poles := ?_ }⟩
  · intro s
    have h1 := hdec _ (by fun_prop) b1' s
    have h2 := hdec _ (by fun_prop) b2' s
    have hs := norm_nonneg s
    have hle : K₁ + K₁ * (1 + ‖s‖) ^ 2 * Real.exp (E0 s + K₁ * ‖s‖) ≤
        K + K * (1 + ‖s‖) ^ 2 * Real.exp (E0 s + K * ‖s‖) := by
      have : K₁ ≤ K := by rw [hK]; linarith
      gcongr
    rw [Prod.norm_def]
    refine max_le (le_trans (le_of_eq ?_) (h1.trans hle)) (le_trans (le_of_eq ?_) (h2.trans hle))
    · simp only [Prod.fst_sub, Prod.fst_sum, GG, hJ]
    · simp only [Prod.snd_sub, Prod.snd_sum, GG, hJ]
  · intro n hn s
    have h1 := hrough n hn _ b1' s
    have h2 := hrough n hn _ b2' s
    have hle : K₂ * (1 + ‖tn n s‖) * Real.exp (Lexp n s + L * |(tn n s).re|) ≤
        K * (1 + ‖tn n s‖) * Real.exp (Lexp n s + K * |(tn n s).re|) := by
      have : K₂ ≤ K := by rw [hK]; linarith
      have : L ≤ K := by rw [hK]; linarith
      gcongr
    exact max_le (h1.trans hle) (h2.trans hle)
  · rintro n hn σ (rfl | rfl)
    · simpa using (hQ n hn).ne
    · have : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [this, if_false]
      exact (hQ n hn).ne.map
  · rintro n hn σ (rfl | rfl) w hw
    · simp only [if_true] at hw ⊢; exact (hQ n hn).dpos w hw
    · have : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [this, if_false] at hw ⊢
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw
      simpa using (hQ n hn).dpos a ha
  · rintro n hn σ hσ k hk ε hε
    obtain ⟨T₀, hT₀⟩ := hup n hn k hk ε hε
    refine ⟨T₀, fun s hs hp hi => ?_⟩
    rcases hσ with rfl | rfl
    · simp only [if_true, Complex.ofReal_one, one_mul, mul_one] at hi ⊢
      exact hT₀ s hs hp hi
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [hne, if_false]
      have hm : ((-1 : ℝ) : ℂ) * tn n s = -tn n s := by push_cast; ring
      have hJs : J n (star s) = star (J n s) := Prod.ext
        (JJ_conj c n (g := fun x => x.1) s) (JJ_conj c n (g := fun x => x.2) s)
      rw [hm]
      exact lower_half (hT₀ (star s)) hJs hs hp (by linarith)

/-- **Theorem 2 for hull data**: the complex stationary locus has no nonisolated points. -/
theorem stationary_isolated (hdisk : HolomorphicDiskTheorem) (H : Hull μ V) :
    Nonisol (GG μ) = ∅ := by
  obtain ⟨S⟩ := exists_stripData H
  exact nonisol_empty hdisk (GG_differentiable H) S

end InfoTheory.PaperProofs.PolygonalGaussianSupport
