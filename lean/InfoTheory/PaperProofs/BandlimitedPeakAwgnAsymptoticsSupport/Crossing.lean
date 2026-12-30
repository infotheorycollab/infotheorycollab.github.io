import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Blend

/-! # The price of a sign change, localized; and a lower bound on correlations -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory Filter Set
open scoped Topology

section Basic

variable {g : ℝ → ℝ}

lemma deficit_nonneg (hb : ∀ t, |g t| ≤ 1) (t : ℝ) : 0 ≤ 1 - g t ^ 2 := by
  have := (sq_le_one_iff_abs_le_one _).2 (hb t); linarith

lemma continuous_deficit (hg : Continuous g) : Continuous fun t => 1 - g t ^ 2 :=
  continuous_const.sub (hg.pow 2)

lemma integrableOn_deficit (hg : Continuous g) (a b : ℝ) :
    IntegrableOn (fun t => 1 - g t ^ 2) (Icc a b) :=
  (continuous_deficit hg).continuousOn.integrableOn_Icc

lemma deficit_mono (hg : Continuous g) (hb : ∀ t, |g t| ≤ 1) {a b c d : ℝ} (h1 : c ≤ a)
    (h2 : b ≤ d) : ∫ t in Icc a b, (1 - g t ^ 2) ≤ ∫ t in Icc c d, (1 - g t ^ 2) :=
  setIntegral_mono_set (integrableOn_deficit hg c d) (Eventually.of_forall (deficit_nonneg hb))
    (Icc_subset_Icc h1 h2).eventuallySubset

lemma deficit_integral_nonneg (hb : ∀ t, |g t| ≤ 1) (S : Set ℝ) :
    0 ≤ ∫ t in S, (1 - g t ^ 2) := integral_nonneg fun t => deficit_nonneg hb t

/-- Among `n` adjacent windows one has at most the average deficit. -/
lemma exists_window (hg : Continuous g) {c r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n) :
    ∃ a, c + r ≤ a ∧ a + r ≤ c + 2 * n * r ∧
      (∫ t in Icc (a - r) (a + r), (1 - g t ^ 2) : ℝ)
        ≤ (∫ t in Icc c (c + 2 * n * r), (1 - g t ^ 2) : ℝ) / (n : ℝ) := by
  set h : ℝ → ℝ := fun t => 1 - g t ^ 2 with hh
  have hc : Continuous h := continuous_deficit hg
  set p : ℕ → ℝ := fun i => c + 2 * i * r with hp
  have hsum : (∑ i ∈ Finset.range n, (∫ t in p i..p (i + 1), h t)) = ∫ t in p 0..p n, h t :=
    intervalIntegral.sum_integral_adjacent_intervals fun i _ => hc.intervalIntegrable _ _
  have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.2 hn.ne'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨i, hi, hle⟩ := Finset.exists_le_of_sum_le (s := Finset.range n)
    (f := fun i => ∫ t in p i..p (i + 1), h t) (g := fun _ => (∫ t in p 0..p n, h t) / (n : ℝ)) hne
    (by rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp; exact le_rfl)
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have e0 : p 0 = c := by simp [hp]
  have hle1 : p i ≤ p (i + 1) := by simp only [hp]; push_cast; nlinarith
  have hle2 : p 0 ≤ p n := by rw [e0]; simp only [hp]; nlinarith
  replace hle : (∫ t in p i..p (i + 1), h t) ≤ (∫ t in p 0..p n, h t) / (n : ℝ) := hle
  rw [intervalIntegral.integral_of_le hle1, intervalIntegral.integral_of_le hle2,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, e0] at hle
  refine ⟨p i + r, ?_, ?_, ?_⟩
  · simp only [hp]; nlinarith
  · simp only [hp]; nlinarith
  · have e1 : p i + r - r = p i := by ring
    have e2 : p i + r + r = p (i + 1) := by simp only [hp]; push_cast; ring
    rw [e1, e2]; exact hle

/-- Near a zero the deficit is large. -/
lemma zero_cost {L : ℝ} (hL : 0 < L) (hg : Continuous g) (hb : ∀ t, |g t| ≤ 1)
    (hlip : ∀ s t, |g s - g t| ≤ L * |s - t|) {z a b : ℝ} (hz : g z = 0)
    (ha : a ≤ z - 1 / (2 * L)) (hb' : z + 1 / (2 * L) ≤ b) :
    3 / (4 * L) ≤ ∫ t in Icc a b, (1 - g t ^ 2) := by
  have hpos : 0 < 1 / (2 * L) := by positivity
  refine le_trans ?_ (deficit_mono hg hb ha hb')
  have h1 : ∫ _t in Icc (z - 1 / (2 * L)) (z + 1 / (2 * L)), (3 / 4 : ℝ) = 3 / (4 * L) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    field_simp; ring
  rw [← h1]
  refine setIntegral_mono_on continuous_const.integrableOn_Icc (integrableOn_deficit hg _ _)
    measurableSet_Icc fun t ht => ?_
  have h2 := hlip t z
  rw [hz, sub_zero] at h2
  have h3 : |t - z| ≤ 1 / (2 * L) := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h4 : |g t| ≤ 1 / 2 := by
    calc |g t| ≤ L * |t - z| := h2
      _ ≤ L * (1 / (2 * L)) := by gcongr
      _ = 1 / 2 := by field_simp
  have h5 : g t ^ 2 ≤ (1 / 2) ^ 2 := by rw [← sq_abs]; gcongr
  linarith

end Basic

lemma tendsto_tl {β C : ℝ} (hβ : 0 < β) {l : Filter ℝ} {u : ℝ → ℝ}
    (hu : Tendsto (fun t => |u t|) l atTop) : Tendsto (fun t => tl β C (u t)) l (𝓝 0) := by
  unfold tl
  refine Tendsto.div_atTop tendsto_const_nhds ?_
  exact (tendsto_pow_atTop (by norm_num)).comp
    (tendsto_atTop_add_const_left _ 1 (hu.const_mul_atTop hβ))

lemma tendsto_abs_sub_atBot (a : ℝ) : Tendsto (fun t : ℝ => |t - a|) atBot atTop :=
  tendsto_abs_atBot_atTop.comp (tendsto_atBot_add_const_right _ (-a) tendsto_id)

lemma tendsto_abs_sub_atTop (a : ℝ) : Tendsto (fun t : ℝ => |t - a|) atTop atTop :=
  tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ (-a) tendsto_id)

lemma tendsto_of_tail {β C v a : ℝ} (hβ : 0 < β) {l : Filter ℝ} {f : ℝ → ℝ}
    (hl : Tendsto (fun t : ℝ => |t - a|) l atTop)
    (hf : ∀ᶠ t in l, |f t - v| ≤ 4 * tl β C (t - a)) : Tendsto f l (𝓝 v) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (tendsto_tl (C := C) hβ hl).const_mul 4
  rw [mul_zero] at h
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (hf.mono fun t ht => by rwa [Real.dist_eq]) h

/-- The glued function is an admissible competitor (after dilation), with explicit cost. -/
lemma glued_cost {κ β C a b r : ℝ} (hκ : 0 ≤ κ) (hβ : 0 < β) (hC : 0 ≤ C) {g f : ℝ → ℝ}
    (hg : Continuous g) (hfB : IsBernstein ((1 + κ) * Real.pi) f) (hf1 : ∀ t, |f t| ≤ 1)
    (hfL : ∀ t ≤ a, |f t + 1| ≤ 4 * tl β C (t - a))
    (hfR : ∀ t, b ≤ t → |f t - 1| ≤ 4 * tl β C (t - b))
    (hcost : ∀ t, 1 - f t ^ 2 ≤ (Icc (a - r) (b + r)).indicator (fun t => 1 - g t ^ 2) t
          + (Icc (a - r) (a + r)).indicator (fun t => 1 - g t ^ 2) t
          + (Icc (b - r) (b + r)).indicator (fun t => 1 - g t ^ 2) t
          + 9 * (tlOff β C r (t - a) + tlOff β C r (t - b))) :
    Tendsto f atBot (𝓝 (-1)) ∧ Tendsto f atTop (𝓝 1) ∧ Integrable (fun t => 1 - f t ^ 2) ∧
      ∫ t, (1 - f t ^ 2) ≤ (∫ t in Icc (a - r) (b + r), (1 - g t ^ 2))
        + (∫ t in Icc (a - r) (a + r), (1 - g t ^ 2))
        + (∫ t in Icc (b - r) (b + r), (1 - g t ^ 2)) + 18 * ∫ t, tlOff β C r t := by
  have hi : ∀ c d, Integrable ((Icc c d).indicator fun t => 1 - g t ^ 2) := fun c d =>
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_deficit hg c d)
  have ht := integrable_tlOff hβ hC r
  have ht1 := ht.comp_sub_right a
  have ht2 := ht.comp_sub_right b
  have hR := (((hi (a - r) (b + r)).add (hi (a - r) (a + r))).add (hi (b - r) (b + r))).add
    ((ht1.add ht2).const_mul 9)
  have hfc : Continuous fun t => 1 - f t ^ 2 := continuous_deficit hfB.continuous
  have hfi : Integrable fun t => 1 - f t ^ 2 :=
    hR.mono' hfc.aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (deficit_nonneg hf1 t)]; exact hcost t)
  refine ⟨tendsto_of_tail hβ (tendsto_abs_sub_atBot a)
      ((eventually_le_atBot a).mono fun t ht => by simpa using hfL t ht),
    tendsto_of_tail hβ (tendsto_abs_sub_atTop b) ((eventually_ge_atTop b).mono hfR), hfi, ?_⟩
  refine (integral_mono hfi hR hcost).trans (le_of_eq ?_)
  have e1 : ∫ t, tlOff β C r (t - a) = ∫ t, tlOff β C r t := integral_sub_right_eq_self _ a
  have e2 : ∫ t, tlOff β C r (t - b) = ∫ t, tlOff β C r t := integral_sub_right_eq_self _ b
  have s1 := integral_add (((hi (a - r) (b + r)).add (hi (a - r) (a + r))).add
    (hi (b - r) (b + r))) ((ht1.add ht2).const_mul 9)
  have s2 := integral_add ((hi (a - r) (b + r)).add (hi (a - r) (a + r))) (hi (b - r) (b + r))
  have s3 := integral_add (hi (a - r) (b + r)) (hi (a - r) (a + r))
  have s4 := integral_add ht1 ht2
  simp only [Pi.add_apply] at s1 s2 s3 s4 ⊢
  rw [s1, s2, s3, integral_const_mul, s4, e1, e2, integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc]
  ring

lemma transitionCosts_nonneg : ∀ d ∈ transitionCosts, 0 ≤ d := by
  rintro d ⟨f, hf, -, rfl⟩
  exact integral_nonneg fun t => deficit_nonneg hf.bound t

/-- Finite-cost transitions exist. -/
lemma transitionCosts_nonempty : transitionCosts.Nonempty := by
  obtain ⟨β, C, hβ, hC, H⟩ := blend (κ := 1) one_pos
  have h0 : IsBernstein Real.pi fun _ => (0 : ℝ) := (IsBernstein.const 0).mono Real.pi_pos.le
  obtain ⟨f, hfB, hf1, hfL, hfR, hcost⟩ := H (fun _ => 0) 0 0 0 h0 (by simp) le_rfl (by simp)
    (by simp) (by simp)
  obtain ⟨h1, h2, h3, -⟩ := glued_cost zero_le_one hβ hC.le continuous_const hfB hf1 hfL hfR hcost
  have hp := Real.pi_pos
  refine ⟨_, fun t => f ((1 / 2) * t), ⟨?_, fun t => hf1 _, ?_, ?_⟩, ?_, rfl⟩
  · have h := hfB.comp_affine (a := 1 / 2) (by norm_num) 0
    have e : (1 / 2 : ℝ) * ((1 + 1) * Real.pi) = Real.pi := by ring
    rw [e] at h; simpa using h
  · exact h1.comp (tendsto_id.const_mul_atBot (by norm_num))
  · exact h2.comp (tendsto_id.const_mul_atTop (by norm_num))
  · exact h3.comp_mul_left' (by norm_num)

/-- The deficit forced by one zero of a peak-limited bandlimited signal. -/
noncomputable def zeroCost : ℝ := 3 / (4 * Real.exp Real.pi)

lemma zeroCost_pos : 0 < zeroCost := by unfold zeroCost; positivity

lemma half_width_le : 1 / (2 * Real.exp Real.pi) ≤ 1 := by
  have : (1 : ℝ) ≤ Real.exp Real.pi := Real.one_le_exp Real.pi_pos.le
  rw [div_le_one (by positivity)]; linarith

lemma zeroCost_le {g : ℝ → ℝ} (hg : IsBernstein Real.pi g) (hb : ∀ t, |g t| ≤ 1) {z a b : ℝ}
    (hz : g z = 0) (ha : a ≤ z - 1) (hb' : z + 1 ≤ b) :
    zeroCost ≤ ∫ t in Icc a b, (1 - g t ^ 2) :=
  zero_cost (Real.exp_pos _) hg.continuous hb (hg.lipschitz Real.pi_pos.le hb) hz
    (by linarith [half_width_le]) (by linarith [half_width_le])

/-- A sign change has a strictly positive least cost. -/
theorem transitionCost_pos : 0 < transitionCost := by
  refine lt_of_lt_of_le zeroCost_pos (le_csInf transitionCosts_nonempty ?_)
  rintro d ⟨g, hg, hi, rfl⟩
  have hc := hg.bernstein.continuous
  obtain ⟨p, hp⟩ := (hg.atBot.eventually (gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))).exists
  obtain ⟨q, hq⟩ := (hg.atTop.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨p, hp.le⟩ ⟨q, hq.le⟩
  exact (zeroCost_le hg.bernstein hg.bound hz le_rfl le_rfl).trans
    (setIntegral_le_integral hi (Eventually.of_forall (deficit_nonneg hg.bound)))

/-- **Localized price of a sign change.** -/
theorem crossing {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, 0 < R ∧ ∀ (g : ℝ → ℝ) (s t : ℝ),
    IsBernstein Real.pi g → (∀ u, |g u| ≤ 1) → s + R ≤ t - R →
    (∀ u ∈ Icc (s - R) (s + R), g u ≤ 0) → (∀ u ∈ Icc (t - R) (t + R), 0 ≤ g u) →
    transitionCost - ε ≤ ∫ u in Icc (s - R) (t + R), (1 - g u ^ 2) := by
  set D := transitionCost with hD
  have hD0 : 0 < D := transitionCost_pos
  set κ := min 1 (ε / (2 * (D + 1))) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκD : κ * D ≤ ε / 2 := by
    have h1 : κ ≤ ε / (2 * (D + 1)) := min_le_right _ _
    calc κ * D ≤ ε / (2 * (D + 1)) * (D + 1) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  obtain ⟨β, C, hβ, hC, H⟩ := blend hκ0
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ∫ t, tlOff β C r t < ε / 360 :=
    ((eventually_gt_atTop 0).and ((tendsto_integral_tlOff hβ hC.le).eventually
      (gt_mem_nhds (by positivity)))).exists
  obtain ⟨n, hn⟩ := exists_nat_gt (20 * D / ε)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hn0' : 0 < n := by exact_mod_cast hn0
  have hDn : D / n ≤ ε / 20 := by
    rw [div_lt_iff₀ hε] at hn
    rw [div_le_iff₀ hn0]; linarith
  refine ⟨n * r, by positivity, fun g s t hg hb hst hs ht => ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  have hc := hg.continuous
  obtain ⟨a, ha1, ha2, ha3⟩ := exists_window hc (c := s - n * r) hr0.le hn0'
  obtain ⟨b, hb1, hb2, hb3⟩ := exists_window hc (c := t - n * r) hr0.le hn0'
  have ea : s - n * r + 2 * n * r = s + n * r := by ring
  have eb : t - n * r + 2 * n * r = t + n * r := by ring
  rw [ea] at ha2 ha3
  rw [eb] at hb2 hb3
  have hnr : 0 < n * r := by positivity
  obtain ⟨f, hfB, hf1, hfL, hfR, hcost⟩ := H g a b r hg hb hr0.le (by linarith)
    (fun u hu => hs u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (fun u hu => ht u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  obtain ⟨h1, h2, h3, h4⟩ := glued_cost hκ0.le hβ hC.le hc hfB hf1 hfL hfR hcost
  have hmain := transitionCost_le_of_type hκ0.le hfB hf1 h1 h2 h3
  rw [← hD] at hmain
  have k1 : ∫ u in Icc (a - r) (b + r), (1 - g u ^ 2) ≤ D - ε :=
    (deficit_mono hc hb (by linarith) (by linarith)).trans hcon.le
  have k2 : ∫ u in Icc (a - r) (a + r), (1 - g u ^ 2) ≤ ε / 20 := by
    refine ha3.trans (le_trans ?_ hDn)
    gcongr
    exact ((deficit_mono hc hb le_rfl (by linarith)).trans hcon.le).trans (by linarith)
  have k3 : ∫ u in Icc (b - r) (b + r), (1 - g u ^ 2) ≤ ε / 20 := by
    refine hb3.trans (le_trans ?_ hDn)
    gcongr
    exact ((deficit_mono hc hb (by linarith) le_rfl).trans hcon.le).trans (by linarith)
  have k4 : ∫ t, (1 - f t ^ 2) ≤ D - ε + 3 * ε / 20 := by linarith
  have k5 : (1 + κ) * ∫ t, (1 - f t ^ 2) ≤ (1 + κ) * (D - ε + 3 * ε / 20) := by gcongr
  nlinarith

/-- **Correlation inequality.** A peak-limited bandlimited signal can only decorrelate by spending
deficit: either near one of the two instants, or at least (almost) `transitionCost` in between. -/
theorem correlation_lower {ε : ℝ} (hε : 0 < ε) (hεD : ε < transitionCost) :
    ∃ R : ℝ, 0 < R ∧ ∀ (x : ℝ → ℝ) (s u : ℝ), IsBernstein Real.pi x → (∀ t, |x t| ≤ 1) → s ≤ u →
      1 - (1 - x s ^ 2) - (1 - x u ^ 2)
        - 2 / (transitionCost - ε) * (∫ t in Icc (s - R) (u + R), (1 - x t ^ 2))
        - 2 / zeroCost * ((∫ t in Icc (s - R) (s + R), (1 - x t ^ 2))
            + ∫ t in Icc (u - R) (u + R), (1 - x t ^ 2)) ≤ x s * x u := by
  obtain ⟨R, hR, H⟩ := crossing hε
  refine ⟨R + 1, by linarith, fun x s u hx hb hsu => ?_⟩
  have hc := hx.continuous
  have hDε : 0 < transitionCost - ε := by linarith
  have hz := zeroCost_pos
  have hs := deficit_nonneg hb s
  have hu := deficit_nonneg hb u
  have I0 := deficit_integral_nonneg hb (Icc (s - (R + 1)) (u + (R + 1)))
  have I1 := deficit_integral_nonneg hb (Icc (s - (R + 1)) (s + (R + 1)))
  have I2 := deficit_integral_nonneg hb (Icc (u - (R + 1)) (u + (R + 1)))
  have J0 : 0 ≤ 2 / (transitionCost - ε) *
      ∫ t in Icc (s - (R + 1)) (u + (R + 1)), (1 - x t ^ 2) := by positivity
  have J1 : 0 ≤ 2 / zeroCost * ((∫ t in Icc (s - (R + 1)) (s + (R + 1)), (1 - x t ^ 2))
            + ∫ t in Icc (u - (R + 1)) (u + (R + 1)), (1 - x t ^ 2)) := by positivity
  have hbs := abs_le.1 (hb s)
  have hbu := abs_le.1 (hb u)
  have hlow : -1 ≤ x s * x u := by
    have := abs_le.1 (show |x s * x u| ≤ 1 by
      rw [abs_mul]; exact mul_le_one₀ (hb s) (abs_nonneg _) (hb u))
    exact this.1
  rcases le_or_gt 0 (x s * x u) with hpos | hneg
  · have h1 : x s ^ 2 * x u ^ 2 ≤ x s * x u := by
      have h2 : x s * x u ≤ 1 := by
        have := abs_le.1 (show |x s * x u| ≤ 1 by
          rw [abs_mul]; exact mul_le_one₀ (hb s) (abs_nonneg _) (hb u))
        exact this.2
      nlinarith
    nlinarith [mul_nonneg hs hu]
  · by_cases hzero : (∃ z ∈ Icc (s - R) (s + R), x z = 0) ∨ ∃ z ∈ Icc (u - R) (u + R), x z = 0
    · have h2 : zeroCost ≤ (∫ t in Icc (s - (R + 1)) (s + (R + 1)), (1 - x t ^ 2))
            + ∫ t in Icc (u - (R + 1)) (u + (R + 1)), (1 - x t ^ 2) := by
        rcases hzero with ⟨z, hz1, hz2⟩ | ⟨z, hz1, hz2⟩
        · have := zeroCost_le hx hb hz2 (a := s - (R + 1)) (b := s + (R + 1))
            (by linarith [hz1.1]) (by linarith [hz1.2])
          linarith
        · have := zeroCost_le hx hb hz2 (a := u - (R + 1)) (b := u + (R + 1))
            (by linarith [hz1.1]) (by linarith [hz1.2])
          linarith
      have h3 : 2 ≤ 2 / zeroCost * ((∫ t in Icc (s - (R + 1)) (s + (R + 1)), (1 - x t ^ 2))
            + ∫ t in Icc (u - (R + 1)) (u + (R + 1)), (1 - x t ^ 2)) := by
        calc (2 : ℝ) = 2 / zeroCost * zeroCost := by field_simp
          _ ≤ _ := by gcongr
      linarith
    · rw [not_or] at hzero
      obtain ⟨hz1, hz2⟩ := hzero
      -- constant sign on a window without zeros
      have hsign : ∀ (y : ℝ → ℝ) (c : ℝ), Continuous y → (∀ z ∈ Icc (c - R) (c + R), y z ≠ 0) →
          y c < 0 → ∀ v ∈ Icc (c - R) (c + R), y v ≤ 0 := fun y c hy hne hyc v hv => by
        by_contra hpos
        rw [not_le] at hpos
        obtain ⟨z, hzI, hz0⟩ := isPreconnected_Icc.intermediate_value
          (show c ∈ Icc (c - R) (c + R) from ⟨by linarith, by linarith⟩) hv hy.continuousOn
          (show (0 : ℝ) ∈ Icc (y c) (y v) from ⟨hyc.le, hpos.le⟩)
        exact hne z hzI hz0
      have hne1 : ∀ z ∈ Icc (s - R) (s + R), x z ≠ 0 := fun z hz h => hz1 ⟨z, hz, h⟩
      have hne2 : ∀ z ∈ Icc (u - R) (u + R), x z ≠ 0 := fun z hz h => hz2 ⟨z, hz, h⟩
      have hcross : transitionCost - ε ≤ ∫ t in Icc (s - R) (u + R), (1 - x t ^ 2) := by
        have hcase : ∀ y : ℝ → ℝ, IsBernstein Real.pi y → (∀ t, |y t| ≤ 1) →
            (∀ z ∈ Icc (s - R) (s + R), y z ≠ 0) → (∀ z ∈ Icc (u - R) (u + R), y z ≠ 0) →
            y s < 0 → 0 < y u →
            transitionCost - ε ≤ ∫ t in Icc (s - R) (u + R), (1 - y t ^ 2) := by
          intro y hy hyb h1 h2 h3 h4
          have p1 := hsign y s hy.continuous h1 h3
          have p2 : ∀ v ∈ Icc (u - R) (u + R), 0 ≤ y v := fun v hv => by
            have := hsign (fun t => -y t) u hy.continuous.neg
              (fun z hz => neg_ne_zero.2 (h2 z hz)) (by linarith) v hv
            linarith
          have hdisj : s + R ≤ u - R := by
            by_contra hcon
            rw [not_le] at hcon
            have q1 := p1 (u - R) ⟨by linarith, hcon.le⟩
            have q2 := p2 (u - R) ⟨le_rfl, by linarith⟩
            exact h2 (u - R) ⟨le_rfl, by linarith⟩ (le_antisymm q1 q2)
          exact H y s u hy hyb hdisj p1 p2
        rcases mul_neg_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := hcase (fun t => -1 * x t) (hx.const_mul (-1)) (fun t => by simpa using hb t)
            (fun z hz => by simpa using hne1 z hz) (fun z hz => by simpa using hne2 z hz)
            (by linarith) (by linarith)
          simpa using this
        · exact hcase x hx hb hne1 hne2 h1 h2
      have h4 : transitionCost - ε ≤
          ∫ t in Icc (s - (R + 1)) (u + (R + 1)), (1 - x t ^ 2) :=
        hcross.trans (deficit_mono hc hb (by linarith) (by linarith))
      have h5 : 2 ≤ 2 / (transitionCost - ε) *
          ∫ t in Icc (s - (R + 1)) (u + (R + 1)), (1 - x t ^ 2) := by
        calc (2 : ℝ) = 2 / (transitionCost - ε) * (transitionCost - ε) := by field_simp
          _ ≤ _ := by gcongr
      linarith

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
