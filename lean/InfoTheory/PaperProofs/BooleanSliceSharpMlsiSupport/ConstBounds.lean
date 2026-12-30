import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Logistic
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.LogBounds

/-! Lower bounds for the one-bit constant from second derivatives, and its sparse expansion. -/

namespace InfoTheory.PaperProofs.BooleanSliceSharpMlsi

open Set Real

/-- A function with nonnegative second derivative lies above its tangents. -/
theorem tangent_le {J : Set ℝ} (hJ : J.OrdConnected) {f g h : ℝ → ℝ}
    (hf : ∀ x ∈ J, HasDerivAt f (g x) x) (hg : ∀ x ∈ J, HasDerivAt g (h x) x)
    (hh : ∀ x ∈ J, 0 ≤ h x) {c x : ℝ} (hc : c ∈ J) (hx : x ∈ J) :
    f c + g c * (x - c) ≤ f x := by
  have hmono {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) : g a ≤ g b :=
    le_of_interval_deriv_nonneg hab (fun t ht => hg t (hJ.out ha hb ht))
      (fun t ht => hh t (hJ.out ha hb ⟨ht.1.le, ht.2.le⟩))
  have hd (t : ℝ) (ht : t ∈ J) :
      HasDerivAt (fun t => f t - g c * (t - c)) (g t - g c) t := by
    simpa using (hf t ht).fun_sub (((hasDerivAt_id t).sub_const c).const_mul (g c))
  rcases le_total c x with hcx | hxc
  · have := le_of_interval_deriv_nonneg hcx (fun t ht => hd t (hJ.out hc hx ht))
      (fun t ht => sub_nonneg.mpr (hmono hc (hJ.out hc hx ⟨ht.1.le, ht.2.le⟩) ht.1.le))
    simp only [sub_self, mul_zero, sub_zero] at this
    linarith
  · have := le_of_interval_deriv_nonneg (f := fun t => -(f t - g c * (t - c))) hxc
      (fun t ht => (hd t (hJ.out hx hc ht)).neg)
      (fun t ht => by
        have := hmono (hJ.out hx hc ⟨ht.1.le, ht.2.le⟩) hc ht.2.le
        linarith)
    simp only [sub_self, mul_zero, sub_zero] at this
    linarith

/-- A function with nonpositive second derivative is at least the minimum of its end values. -/
theorem min_ends_le {a b : ℝ} {f g h : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (g x) x) (hg : ∀ x ∈ Icc a b, HasDerivAt g (h x) x)
    (hh : ∀ x ∈ Icc a b, h x ≤ 0) {x : ℝ} (hx : x ∈ Icc a b) :
    min (f a) (f b) ≤ f x := by
  have hanti {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) : g t ≤ g s := by
    have := le_of_interval_deriv_nonneg (f := fun t => -g t) hst
      (fun z hz => (hg z ⟨hs.1.trans hz.1, hz.2.trans ht.2⟩).neg)
      (fun z hz => neg_nonneg.mpr (hh z ⟨hs.1.trans hz.1.le, hz.2.le.trans ht.2⟩))
    linarith
  rcases le_total 0 (g x) with h0 | h0
  · refine (min_le_left _ _).trans (le_of_interval_deriv_nonneg hx.1
      (fun t ht => hf t ⟨ht.1, ht.2.trans hx.2⟩) (fun t ht => h0.trans ?_))
    exact hanti ⟨ht.1.le, ht.2.le.trans hx.2⟩ hx ht.2.le
  · refine (min_le_right _ _).trans ?_
    have := le_of_interval_deriv_nonneg (f := fun t => -f t) hx.2
      (fun t ht => (hf t ⟨hx.1.trans ht.1, ht.2⟩).neg)
      (fun t ht => neg_nonneg.mpr ((hanti hx ⟨hx.1.trans ht.1.le, ht.2.le⟩ ht.1.le).trans h0))
    linarith

/-- The comparison function `Φ` whose sign decides whether `c(p) ≥ λ`. -/
noncomputable def comparison (p lam x : ℝ) : ℝ :=
  (x - p) * (logOdds x - logOdds p) - lam * binaryKL x p

noncomputable def comparison' (p lam x : ℝ) : ℝ :=
  (1 - lam) * (logOdds x - logOdds p) + (x - p) * (1 / (x * (1 - x)))

noncomputable def comparison'' (p lam x : ℝ) : ℝ :=
  (lam * x ^ 2 + (1 - lam - 2 * p) * x + p) / (x ^ 2 * (1 - x) ^ 2)

theorem comparison_hasDerivAt {p lam x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (comparison p lam) (comparison' p lam x) x := by
  have h1 := ((hasDerivAt_id x).sub_const p).mul ((logOdds_hasDerivAt hx).sub_const (logOdds p))
  have h2 := (binaryKL_hasDerivAt hx hp).const_mul lam
  exact HasDerivAt.congr_deriv (h1.sub h2) (by simp only [comparison', id]; ring)

theorem comparison'_hasDerivAt {p lam x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (comparison' p lam) (comparison'' p lam x) x := by
  have hx0 := hx.1.ne'
  have hx1 := (sub_pos.mpr hx.2).ne'
  have h1 := ((logOdds_hasDerivAt hx).sub_const (logOdds p)).const_mul (1 - lam)
  have hone : HasDerivAt (fun z : ℝ => 1 - z) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hprod := (hasDerivAt_id x).mul hone
  have h3 := hprod.fun_inv (by simpa using mul_ne_zero hx0 hx1)
  have h2 := ((hasDerivAt_id x).sub_const p).mul h3
  have h := h1.add h2
  refine (HasDerivAt.congr_deriv h ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => ?_)
  · simp only [comparison'', id, Pi.mul_apply]
    field_simp
    ring
  · simp [comparison', one_div]

theorem comparison_self {p lam : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : comparison p lam p = 0 := by
  simp [comparison, binaryKL_self hp]

theorem comparison'_self {p lam : ℝ} : comparison' p lam p = 0 := by simp [comparison']

theorem le_dictatorConstant_of_comparison {p lam : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ comparison p lam x) : lam ≤ dictatorConstant p := by
  refine le_dictatorConstant hp fun x hx hne => ?_
  rw [le_div_iff₀ (binaryKL_pos hx hp hne)]
  have := h x hx
  unfold comparison at this
  linarith

/-- The remark after Proposition 2: `c(p) ≥ 1 + 2 √(p(1-p))`. -/
theorem one_add_two_sqrt_le_dictatorConstant {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    1 + 2 * √(p * (1 - p)) ≤ dictatorConstant p := by
  refine le_dictatorConstant_of_comparison hp fun x hx => ?_
  have hpq : 0 ≤ p * (1 - p) := mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le)
  set r := √(p * (1 - p)) with hr
  have hr2 : r ^ 2 = p * (1 - p) := sq_sqrt hpq
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have h := tangent_le (J := Ioo (0 : ℝ) 1) ordConnected_Ioo
    (fun x hx => comparison_hasDerivAt (lam := 1 + 2 * r) hx hp)
    (fun x hx => comparison'_hasDerivAt hx) (fun x hx => ?_) hp hx
  · rwa [comparison_self hp, comparison'_self, zero_mul, add_zero] at h
  · refine div_nonneg ?_ (by positivity)
    have key : (1 + 2 * r) * ((1 + 2 * r) * x ^ 2 + (1 - (1 + 2 * r) - 2 * p) * x + p) =
        ((1 + 2 * r) * x - (r + p)) ^ 2 := by
      linear_combination (-1 : ℝ) * hr2
    have hpos : 0 < 1 + 2 * r := by linarith
    by_contra hneg
    have := mul_neg_of_pos_of_neg hpos (not_le.mp hneg)
    rw [key] at this
    exact absurd this (not_lt.mpr (sq_nonneg _))

/-- Lemma 2(a): `c(1/2) = 2`. -/
theorem dictatorConstant_half : dictatorConstant (1 / 2) = 2 := by
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  apply le_antisymm (dictatorConstant_le_two hh)
  have h := one_add_two_sqrt_le_dictatorConstant hh
  rwa [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num),
    show (1 : ℝ) + 2 * (1 / 2) = 2 by norm_num] at h

/-- The near-half-filling consequence stated after Proposition 2. -/
theorem two_sub_dictatorConstant_le {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    2 - dictatorConstant p ≤ 4 * (p - 1 / 2) ^ 2 := by
  have h := one_add_two_sqrt_le_dictatorConstant hp
  have hpq : 0 ≤ p * (1 - p) := mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le)
  have h2 : 2 * (p * (1 - p)) ≤ √(p * (1 - p)) := by
    apply le_sqrt_of_sq_le
    nlinarith [sq_nonneg (p - 1 / 2)]
  nlinarith

/-- Step 1 in the proof of Proposition 2: `c(2/5) ≥ 1.985`. -/
theorem dictatorConstant_two_fifths : (1.985 : ℝ) ≤ dictatorConstant (2 / 5) := by
  have hp : (2 / 5 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine le_dictatorConstant_of_comparison hp fun x hx => ?_
  set r := √(0.010225 : ℝ) with hr
  have hr2 : r ^ 2 = 0.010225 := sq_sqrt (by norm_num)
  have hr0 : 0.1 < r := by rw [hr, lt_sqrt (by norm_num)]; norm_num
  have hr1 : r < 0.102 := by rw [hr, sqrt_lt' (by norm_num)]; norm_num
  let a := (1.785 - r) / 3.97
  let b := (1.785 + r) / 3.97
  have hab : a ≤ b := by dsimp [a, b]; gcongr; linarith
  have ha0 : 0.42 < a := by dsimp [a]; rw [lt_div_iff₀ (by norm_num)]; linarith
  have hb1 : b < 0.48 := by dsimp [b]; rw [div_lt_iff₀ (by norm_num)]; linarith
  have hb2 : 0.47 < b := by dsimp [b]; rw [lt_div_iff₀ (by norm_num)]; linarith
  have hQ (y : ℝ) : (1.985 : ℝ) * y ^ 2 + (1 - 1.985 - 2 * (2 / 5)) * y + 2 / 5 =
      1.985 * ((y - a) * (y - b)) := by
    dsimp [a, b]; linear_combination (1 / 7.94 : ℝ) * hr2
  have d1 (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :=
    comparison_hasDerivAt (p := 2 / 5) (lam := 1.985) hx hp
  have d2 (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :=
    comparison'_hasDerivAt (p := 2 / 5) (lam := 1.985) hx
  have left (y : ℝ) (hy : y ∈ Ioc 0 a) : 0 ≤ comparison (2 / 5) 1.985 y := by
    have hsub : Ioc 0 a ⊆ Ioo (0 : ℝ) 1 := fun z hz => ⟨hz.1, by linarith [hz.2]⟩
    have h := tangent_le (J := Ioc 0 a) ordConnected_Ioc (fun x hx => d1 x (hsub hx))
      (fun x hx => d2 x (hsub hx)) (fun z hz => ?_) (c := 2 / 5) ⟨by norm_num, by linarith⟩ hy
    · rwa [comparison_self hp, comparison'_self, zero_mul, add_zero] at h
    · unfold comparison''
      rw [hQ]
      refine div_nonneg ?_ (by positivity)
      have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hz.2) (sub_nonpos.mpr (hz.2.trans hab))
      linarith
  have right (y : ℝ) (hy : y ∈ Ico b 1) : 0 ≤ comparison (2 / 5) 1.985 y := by
    have hsub : Ico b 1 ⊆ Ioo (0 : ℝ) 1 := fun z hz => ⟨by linarith [hz.1], hz.2⟩
    have h := tangent_le (J := Ico b 1) ordConnected_Ico (fun x hx => d1 x (hsub hx))
      (fun x hx => d2 x (hsub hx)) (fun z hz => ?_) (c := 1 / 2) ⟨by linarith, by norm_num⟩ hy
    · have l2 := log_two_bounds
      have l3 := log_three_bounds
      have l5 := log_five_bounds
      have e1 : logOdds (1 / 2) = 0 := by unfold logOdds; norm_num
      have e2 : logOdds (2 / 5) = log 2 - log 3 := by
        unfold logOdds; rw [← log_div (by norm_num) (by norm_num)]; norm_num
      have e3 : binaryKL (1 / 2) (2 / 5) = log 5 - 3 / 2 * log 2 - 1 / 2 * log 3 := by
        unfold binaryKL
        rw [show (1 / 2 : ℝ) / (2 / 5) = 5 / 2 ^ 2 by norm_num,
          show (1 - 1 / 2 : ℝ) / (1 - 2 / 5) = 5 / (2 * 3) by norm_num,
          log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num),
          log_mul (by norm_num) (by norm_num), log_pow]
        push_cast; ring
      have v0 : comparison (2 / 5) 1.985 (1 / 2) =
          1 / 10 * (log 3 - log 2) - 1.985 * (log 5 - 3 / 2 * log 2 - 1 / 2 * log 3) := by
        unfold comparison; rw [e1, e2, e3]; ring
      have v1 : comparison' (2 / 5) 1.985 (1 / 2) = 0.4 - 0.985 * (log 3 - log 2) := by
        unfold comparison'; rw [e1, e2]; norm_num; ring
      have b0 : 3.06e-5 < comparison (2 / 5) 1.985 (1 / 2) := by
        rw [v0]; linarith [l2.1, l2.2, l3.1, l3.2, l5.1, l5.2]
      have b1 : comparison' (2 / 5) 1.985 (1 / 2) < 6.17e-4 := by
        rw [v1]; linarith [l2.1, l2.2, l3.1, l3.2]
      have b2 : 0 < comparison' (2 / 5) 1.985 (1 / 2) := by
        rw [v1]; linarith [l2.1, l2.2, l3.1, l3.2]
      nlinarith [hy.1]
    · unfold comparison''
      rw [hQ]
      refine div_nonneg ?_ (by positivity)
      have := mul_nonneg (sub_nonneg.mpr (hab.trans hz.1)) (sub_nonneg.mpr hz.1)
      linarith
  rcases le_total x a with hxa | hxa
  · exact left x ⟨hx.1, hxa⟩
  rcases le_total b x with hxb | hxb
  · exact right x ⟨hxb, hx.2⟩
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  refine le_trans ?_ (min_ends_le (fun x hx => d1 x (hsub hx)) (fun x hx => d2 x (hsub hx))
    (fun z hz => ?_) (x := x) ⟨hxa, hxb⟩)
  · exact le_min (left a ⟨by linarith, le_rfl⟩) (right b ⟨le_rfl, by linarith⟩)
  · unfold comparison''
    rw [hQ]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz.1) (sub_nonpos.mpr hz.2)
    linarith

/-- The explicit form of the upper bound in Lemma 2(d), for `L = log (1/p) ≥ 4`. -/
theorem dictatorConstant_sparse_upper {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hL : 4 ≤ log (1 / p)) :
    dictatorConstant p ≤ 1 + (1 / log (1 / p) + 1 / log (1 / p) ^ 2) *
      (1 + 3 * (1 + log (log (1 / p))) / log (1 / p)) := by
  set L := log (1 / p) with hLdef
  have hL0 : 0 < L := by linarith
  have hlogp : log p = -L := by rw [hLdef, one_div, log_inv, neg_neg]
  have hx : 1 / L ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one hL0).mpr (by linarith)⟩
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  have hx1 : 0 < 1 - 1 / L := sub_pos.mpr hx.2
  have hpx : p < 1 / L := by
    have h1 : p = exp (-L) := by rw [← hlogp, exp_log hp.1]
    rw [h1, exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt hL0 (by linarith [add_one_le_exp L])
  have hlogx : log (1 / L) = -log L := by rw [one_div, log_inv]
  have hq1 : log (1 - p) < 0 := log_neg hp1 (by linarith [hp.1])
  have hx2 : log (1 - 1 / L) < 0 := log_neg hx1 (by linarith [hx.1])
  -- numerator
  have hnum : binaryKL p (1 / L) ≤ 1 / L + 1 / L ^ 2 := by
    have h1 : p * (log p - log (1 / L)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hp.1.le (sub_nonpos.mpr (log_le_log hp.1 hpx.le))
    have h2 : -log (1 - 1 / L) ≤ 1 / L + 1 / L ^ 2 := by
      have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / L)) :
          HasDerivAt (fun t => t + t ^ 2 + log (1 - t)) (1 + 2 * t + -(1 - t)⁻¹) t := by
        have ht1 : t < 1 := lt_of_le_of_lt ht.2 hx.2
        have := ((hasDerivAt_id t).add ((hasDerivAt_id t).pow 2)).add (log_one_sub_hasDerivAt ht1)
        exact HasDerivAt.congr_deriv this (by simp)
      have := le_of_interval_deriv_nonneg hx.1.le hd (fun t ht => by
        have h14 : 1 / L ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hL
        have ht1 : 0 < 1 - t := by linarith [ht.2]
        have : (1 - t)⁻¹ ≤ 1 + 2 * t := by
          rw [inv_le_iff_one_le_mul₀ ht1]
          nlinarith [ht.1, ht.2]
        linarith)
      norm_num at this
      simp only [one_div]
      linarith
    rw [binaryKL_eq hp hx]
    have h3 : (1 - p) * -log (1 - 1 / L) ≤ -log (1 - 1 / L) :=
      mul_le_of_le_one_left (by linarith) (by linarith [hp.1])
    have h4 : (1 - p) * log (1 - p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp1.le hq1.le
    nlinarith
  -- denominator
  have hden : 1 - (1 + log L) / L ≤ binaryKL (1 / L) p := by
    rw [binaryKL_eq hx hp, hlogx, hlogp]
    have h1 : -(1 / L) ≤ (1 - 1 / L) * log (1 - 1 / L) := by
      have := one_sub_inv_le_log_of_pos hx1
      have h5 := mul_le_mul_of_nonneg_left this hx1.le
      rw [mul_sub, mul_one, mul_inv_cancel₀ hx1.ne'] at h5
      linarith
    have h2 : (1 - 1 / L) * log (1 - p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx1.le hq1.le
    have h3 : 1 / L * (-log L - -L) = 1 - log L / L := by field_simp; ring
    rw [h3, add_div, mul_sub]
    linarith
  have hu : (1 + log L) / L ≤ 2 / 3 := by
    rw [div_le_iff₀ hL0]
    have := log_le_sub_one_of_pos (show 0 < L / 4 by positivity)
    rw [log_div hL0.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow] at this
    have l2 := log_two_bounds
    push_cast at this
    linarith [l2.2]
  have hu0 : 0 ≤ (1 + log L) / L :=
    div_nonneg (by linarith [log_nonneg (show 1 ≤ L by linarith)]) hL0.le
  have hdpos : 0 < binaryKL (1 / L) p := binaryKL_pos hx hp hpx.ne'
  refine (dictatorConstant_le hx hp hpx.ne').trans ?_
  rw [binaryKL_symmetrized hx hp, add_div, div_self hdpos.ne']
  refine add_le_add le_rfl ((div_le_iff₀ hdpos).mpr (hnum.trans ?_))
  set u := (1 + log L) / L
  have hA : 0 ≤ 1 / L + 1 / L ^ 2 := by positivity
  rw [mul_div_assoc, mul_assoc]
  refine le_mul_of_one_le_right hA ?_
  calc 1 ≤ (1 + 3 * u) * (1 - u) := by nlinarith
    _ ≤ (1 + 3 * u) * binaryKL (1 / L) p := mul_le_mul_of_nonneg_left hden (by linarith)

/-- Lemma 2(d): `c(p) = 1 + 1/L + O((log L)/L²)` as `L = log (1/p) → ∞`. -/
theorem dictatorConstant_sparse_expansion :
    ∃ C : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, 4 ≤ log (1 / p) →
      |dictatorConstant p - (1 + 1 / log (1 / p))| ≤
        C * (log (log (1 / p)) / log (1 / p) ^ 2) := by
  refine ⟨12, fun p hp hL => ?_⟩
  have hup := dictatorConstant_sparse_upper hp hL
  have hhalf : p ≤ 1 / 2 := by
    by_contra h
    have h1 : 1 / p ≤ 2 := by
      rw [div_le_iff₀ hp.1]; linarith
    have := log_le_log (by have := hp.1; positivity) h1
    linarith [log_two_bounds.2]
  have hlow := dictatorConstant_lower hp hhalf
  set L := log (1 / p)
  have hL0 : 0 < L := by linarith
  have hl1 : 1 ≤ log L := by
    rw [le_log_iff_exp_le hL0]
    linarith [exp_one_lt_d9]
  have hinv : 0 < 1 / L ^ 2 := by positivity
  rw [abs_le]
  constructor
  · have : 1 / L - 1 / (1 + L) ≤ 1 / L ^ 2 := by
      rw [div_sub_div _ _ hL0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h3 : 1 / L ^ 2 ≤ 12 * (log L / L ^ 2) := by
      rw [← mul_div_assoc]; gcongr; linarith
    linarith
  · have h1 : (1 / L + 1 / L ^ 2) * (1 + 3 * (1 + log L) / L) =
        1 / L + 1 / L ^ 2 * (1 + 3 * (1 + log L) + 3 * (1 + log L) / L) := by
      field_simp; ring
    have h2 : 3 * (1 + log L) / L ≤ 3 * (1 + log L) / 4 := by gcongr
    have h3 : 1 / L ^ 2 * (1 + 3 * (1 + log L) + 3 * (1 + log L) / L) ≤
        1 / L ^ 2 * (12 * log L) := by
      apply mul_le_mul_of_nonneg_left _ hinv.le
      linarith
    have h4 : 1 / L ^ 2 * (12 * log L) = 12 * (log L / L ^ 2) := by ring
    linarith

end InfoTheory.PaperProofs.BooleanSliceSharpMlsi
