import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryCurvature
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.TwoPointFull

/-!
# Stationary binary weight in centered Poisson coordinates

Differentiate the endpoint KKT difference in the binary weight. Its derivative is
the negative binary Gram diagonal, with a lower bound independent of the dark current.
-/

open scoped Topology
open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

private lemma relativeTerm_summable_of_row_le {w Q S : ℕ → ℝ} {c : ℝ}
    (hw : ∀ y, 0 < w y) (hQ : ∀ y, 0 < Q y) (hle : ∀ y, c * w y ≤ Q y)
    (hQle : ∀ y, Q y ≤ S y) (hc : 0 < c)
    (hwSum : Summable w) (hS : Summable S) :
    Summable (fun y => relativeTerm (w y) (Q y)) := by
  refine Summable.of_nonneg_of_le (fun y => relativeTerm_nonneg (hw y).le (hQ y))
    (fun y => ?_) ((hwSum.mul_right (Real.log (1 / c))).add hS)
  have hdiv : w y / Q y ≤ 1 / c := by
    rw [div_le_div_iff₀ (hQ y) hc]
    simpa only [mul_one, mul_comm] using hle y
  have hlog := Real.log_le_log (div_pos (hw y) (hQ y)) hdiv
  rw [Real.log_div (hw y).ne' (hQ y).ne'] at hlog
  unfold relativeTerm
  linarith [mul_le_mul_of_nonneg_left hlog (hw y).le, (hw y).le, hQle y]

/-- The derivative of the Poisson binary endpoint divergence difference in the binary weight. -/
theorem hasDerivAt_poisson_binary_endpoint_difference {lo A p : ℝ}
    (hlo : 0 < lo) (hA : 0 < A) (hp : p ∈ Ioo (1 / 8 : ℝ) (7 / 8)) :
    HasDerivAt
      (fun w => poissonKL (lo + A) (twoPointQ lo A w) - poissonKL lo (twoPointQ lo A w))
      (-(∑' y : ℕ, (poissonPmf (lo + A) y - poissonPmf lo y) ^ 2 / twoPointQ lo A p y)) p := by
  let u := poissonPmf lo
  let v := poissonPmf (lo + A)
  let S := fun y => u y + v y
  let d := fun y => v y - u y
  let Q := twoPointQ lo A
  let r := fun y w => relativeTerm (v y) (Q w y) - relativeTerm (u y) (Q w y)
  have hu (y : ℕ) : 0 < u y := poissonPmf_pos hlo y
  have hv (y : ℕ) : 0 < v y := poissonPmf_pos (add_pos hlo hA) y
  have huSum : Summable u := (poissonPmf_hasSum_one hlo.le).summable
  have hvSum : Summable v := (poissonPmf_hasSum_one (add_nonneg hlo.le hA.le)).summable
  have hS : Summable S := huSum.add hvSum
  have hQlow (w : ℝ) (hw : w ∈ Ioo (1 / 8 : ℝ) (7 / 8)) (y : ℕ) :
      S y / 8 ≤ Q w y := by
    change (u y + v y) / 8 ≤ (1 - w) * u y + w * v y
    nlinarith [mul_nonneg (show 0 ≤ 1 - w - 1 / 8 by linarith [hw.2]) (hu y).le,
      mul_nonneg (show 0 ≤ w - 1 / 8 by linarith [hw.1]) (hv y).le]
  have hQpos (w : ℝ) (hw : w ∈ Ioo (1 / 8 : ℝ) (7 / 8)) (y : ℕ) : 0 < Q w y :=
    (show 0 < S y / 8 by dsimp [S]; linarith [hu y, hv y]).trans_le (hQlow w hw y)
  have hQle (w : ℝ) (hw : w ∈ Ioo (1 / 8 : ℝ) (7 / 8)) (y : ℕ) : Q w y ≤ S y := by
    change (1 - w) * u y + w * v y ≤ u y + v y
    nlinarith [mul_nonneg (show 0 ≤ w by linarith [hw.1]) (hu y).le,
      mul_nonneg (show 0 ≤ 1 - w by linarith [hw.2]) (hv y).le]
  have hru (w : ℝ) (hw : w ∈ Ioo (1 / 8 : ℝ) (7 / 8)) :
      Summable (fun y => relativeTerm (u y) (Q w y)) :=
    relativeTerm_summable_of_row_le hu (hQpos w hw)
      (fun y => by have h := hQlow w hw y; dsimp only [S] at h; linarith [(hv y).le])
      (hQle w hw) (by norm_num : 0 < (1 / 8 : ℝ)) huSum hS
  have hrv (w : ℝ) (hw : w ∈ Ioo (1 / 8 : ℝ) (7 / 8)) :
      Summable (fun y => relativeTerm (v y) (Q w y)) :=
    relativeTerm_summable_of_row_le hv (hQpos w hw)
      (fun y => by have h := hQlow w hw y; dsimp only [S] at h; linarith [(hu y).le])
      (hQle w hw) (by norm_num : 0 < (1 / 8 : ℝ)) hvSum hS
  have hterm (y : ℕ) (w : ℝ) (hw : w ∈ Ioo (1 / 8 : ℝ) (7 / 8)) :
      HasDerivAt (r y) (-(d y ^ 2 / Q w y)) w := by
    have hQ' : HasDerivAt (fun x => Q x y) (d y) w := by
      have h₁ := ((hasDerivAt_id w).const_sub (1 : ℝ)).mul_const (u y)
      have h₂ := (hasDerivAt_id w).mul_const (v y)
      have h := h₁.add h₂
      have hfun : (fun x => Q x y) = (fun x => (1 - x) * u y) + fun x => x * v y := rfl
      rw [hfun, show d y = (-1) * u y + 1 * v y by unfold d; ring]
      exact h
    have hraw := ((hQ'.log (hQpos w hw y).ne').const_mul (-(d y))).add_const
      (v y * Real.log (v y) - u y * Real.log (u y) - d y)
    have hre : r y = fun x => -(d y) * Real.log (Q x y) +
        (v y * Real.log (v y) - u y * Real.log (u y) - d y) := by
      funext x
      unfold r relativeTerm d
      ring
    rw [hre]
    exact hraw.congr_deriv (by ring)
  have hdom (y : ℕ) (w : ℝ) (hw : w ∈ Ioo (1 / 8 : ℝ) (7 / 8)) :
      ‖-(d y ^ 2 / Q w y)‖ ≤ 8 * S y := by
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg _) (hQpos w hw y).le)]
    apply (div_le_iff₀ (hQpos w hw y)).2
    have ha : |d y| ≤ S y := by
      unfold d S
      exact abs_le.mpr ⟨by linarith [(hv y).le], by linarith [(hu y).le]⟩
    calc
      d y ^ 2 = |d y| ^ 2 := (sq_abs _).symm
      _ ≤ S y ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
      _ = (8 * S y) * (S y / 8) := by ring
      _ ≤ 8 * S y * Q w y := mul_le_mul_of_nonneg_left (hQlow w hw y)
        (by dsimp [S]; linarith [(hu y).le, (hv y).le])
  have htsum := hasDerivAt_tsum_of_isPreconnected (hS.mul_left 8) isOpen_Ioo isPreconnected_Ioo
    hterm hdom hp ((hrv p hp).sub (hru p hp)) hp
  have heq : (fun w => ∑' y : ℕ, r y w) =ᶠ[𝓝 p]
      fun w => poissonKL (lo + A) (Q w) - poissonKL lo (Q w) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with w hw
    unfold poissonKL countableRelativeEntropy r
    exact (hrv w hw).tsum_sub (hru w hw)
  rw [tsum_neg] at htsum
  exact htsum.congr_of_eventuallyEq heq.symm

/-- The upper endpoint divergence minus the lower endpoint divergence for the binary prior. -/
noncomputable def centeredPoissonBinaryEndpointDifference (b a w : ℝ) : ℝ :=
  poissonKL ((b + a) ^ 2) (twoPointQ (b ^ 2) (2 * b * a + a ^ 2) w) -
    poissonKL (b ^ 2) (twoPointQ (b ^ 2) (2 * b * a + a ^ 2) w)

private lemma hasDerivAt_centeredPoissonBinaryEndpointDifference {a b w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    HasDerivAt (centeredPoissonBinaryEndpointDifference b a)
      (-(∑' y : ℕ, (poissonPmf ((b + a) ^ 2) y - poissonPmf (b ^ 2) y) ^ 2 /
        twoPointQ (b ^ 2) (2 * b * a + a ^ 2) w y)) w := by
  let A := 2 * b * a + a ^ 2
  have hA : 0 < A := by unfold A; positivity
  have hsum : b ^ 2 + A = (b + a) ^ 2 := by unfold A; ring
  have hmid : w ∈ Ioo (1 / 8 : ℝ) (7 / 8) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have h := hasDerivAt_poisson_binary_endpoint_difference (by positivity : 0 < b ^ 2) hA hmid
  unfold centeredPoissonBinaryEndpointDifference
  rwa [hsum] at h

private lemma centeredPoissonBinaryEndpointDifference_secant {a b x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hxy : x < y) (hx : (1 / 4 : ℝ) ≤ x) (hy : y ≤ 3 / 4) :
    centeredPoissonBinaryEndpointDifference b a y - centeredPoissonBinaryEndpointDifference b a x ≤
      -(2 * (1 - Real.exp (-(a ^ 2) / 2))) * (y - x) := by
  let A := 2 * b * a + a ^ 2
  have hsum : b ^ 2 + A = (b + a) ^ 2 := by unfold A; ring
  let F := centeredPoissonBinaryEndpointDifference b a
  let m := 2 * (1 - Real.exp (-(a ^ 2) / 2))
  have hbound (w : ℝ) (hw : w ∈ Icc (1 / 4 : ℝ) (3 / 4)) : deriv F w ≤ -m := by
    rw [show F = centeredPoissonBinaryEndpointDifference b a from rfl,
      (hasDerivAt_centeredPoissonBinaryEndpointDifference ha hb hw).deriv, neg_le_neg_iff]
    change m ≤ ∑' n : ℕ, (poissonPmf ((b + a) ^ 2) n - poissonPmf (b ^ 2) n) ^ 2 /
      ((1 - w) * poissonPmf (b ^ 2) n + w * poissonPmf (b ^ 2 + A) n)
    rw [hsum]
    exact (centered_poisson_binary_gram_ge ha hb hw.1 hw.2).2
  have hsub : Icc x y ⊆ Icc (1 / 4 : ℝ) (3 / 4) := Icc_subset_Icc hx hy
  obtain ⟨z, hz, heq⟩ := exists_deriv_eq_slope F hxy
    (fun _ hw => (hasDerivAt_centeredPoissonBinaryEndpointDifference ha hb (hsub hw)).continuousAt.continuousWithinAt)
    (fun _ hw => (hasDerivAt_centeredPoissonBinaryEndpointDifference ha hb
      (hsub (Ioo_subset_Icc_self hw))).differentiableAt.differentiableWithinAt)
  exact (div_le_iff₀ (sub_pos.mpr hxy)).mp
    (heq ▸ hbound z (hsub (Ioo_subset_Icc_self hz)))

/-- A small equal-weight endpoint contrast controls the displacement of a stationary binary weight. -/
theorem centered_poisson_binary_stationary_weight_displacement {a b p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : p ∈ Icc (1 / 4 : ℝ) (3 / 4))
    (hp0 : centeredPoissonBinaryEndpointDifference b a p = 0) :
    2 * (1 - Real.exp (-(a ^ 2) / 2)) * |p - 1 / 2| ≤
      |centeredPoissonBinaryEndpointDifference b a (1 / 2)| := by
  let F := centeredPoissonBinaryEndpointDifference b a
  let m := 2 * (1 - Real.exp (-(a ^ 2) / 2))
  have hstep {x y : ℝ} (hxy : x < y) (hx : (1 / 4 : ℝ) ≤ x) (hy : y ≤ 3 / 4) :
      F y - F x ≤ -m * (y - x) :=
    centeredPoissonBinaryEndpointDifference_secant ha hb hxy hx hy
  have hzero : F p = 0 := hp0
  change m * |p - 1 / 2| ≤ |F (1 / 2)|
  rcases lt_trichotomy p (1 / 2 : ℝ) with hp_lt | rfl | hp_gt
  · rw [abs_of_neg (sub_neg.mpr hp_lt)]
    have h := hstep hp_lt hp.1 (by norm_num)
    rw [hzero, sub_zero] at h
    linarith [neg_abs_le (F (1 / 2))]
  · rw [sub_self, abs_zero, mul_zero]
    exact abs_nonneg _
  · rw [abs_of_pos (sub_pos.mpr hp_gt)]
    have h := hstep hp_gt (by norm_num) hp.2
    rw [hzero, zero_sub] at h
    linarith [le_abs_self (F (1 / 2))]

/-- An equal-weight contrast within the curvature margin gives a unique stationary weight in
the middle half of the probability interval. -/
theorem existsUnique_centered_poisson_binary_stationary_weight {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (h₀ : |centeredPoissonBinaryEndpointDifference b a (1 / 2)| ≤
      (2 * (1 - Real.exp (-(a ^ 2) / 2))) / 4) :
    ∃! p : ℝ, p ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ centeredPoissonBinaryEndpointDifference b a p = 0 := by
  let F := centeredPoissonBinaryEndpointDifference b a
  let m := 2 * (1 - Real.exp (-(a ^ 2) / 2))
  have hm : 0 < m := by
    have h := Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos ha)) (by norm_num : (0 : ℝ) < 2))
    unfold m
    linarith
  have hf : ContinuousOn F (Icc (1 / 4 : ℝ) (3 / 4)) := fun _ hw =>
    (hasDerivAt_centeredPoissonBinaryEndpointDifference ha hb hw).continuousAt.continuousWithinAt
  have hleft : 0 ≤ F (1 / 4) := by
    have h : F (1 / 2) - F (1 / 4) ≤ -m * ((1 / 2 : ℝ) - 1 / 4) :=
      centeredPoissonBinaryEndpointDifference_secant ha hb (by norm_num) le_rfl (by norm_num)
    have h₀' : |F (1 / 2)| ≤ m / 4 := h₀
    linarith [neg_abs_le (F (1 / 2))]
  have hright : F (3 / 4) ≤ 0 := by
    have h : F (3 / 4) - F (1 / 2) ≤ -m * ((3 / 4 : ℝ) - 1 / 2) :=
      centeredPoissonBinaryEndpointDifference_secant ha hb (by norm_num) (by norm_num) le_rfl
    have h₀' : |F (1 / 2)| ≤ m / 4 := h₀
    linarith [le_abs_self (F (1 / 2))]
  obtain ⟨p, hp, hp0⟩ := intermediate_value_Icc' (by norm_num) hf
    (show (0 : ℝ) ∈ Icc (F (3 / 4)) (F (1 / 4)) from ⟨hright, hleft⟩)
  have hanti : StrictAntiOn F (Icc (1 / 4 : ℝ) (3 / 4)) := by
    intro x hx y hy hxy
    have h : F y - F x ≤ -m * (y - x) :=
      centeredPoissonBinaryEndpointDifference_secant ha hb hxy hx.1 hy.2
    have hneg := mul_neg_of_neg_of_pos (neg_neg_of_pos hm) (sub_pos.mpr hxy)
    linarith
  exact ⟨p, ⟨hp, hp0⟩, fun q hq => hanti.injOn hq.1 hp (hq.2.trans hp0.symm)⟩

private lemma strictConcaveOn_poisson_binaryMI {lo A : ℝ} (hlo : 0 < lo) (hA : 0 < A) :
    StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (binaryMI lo A) := by
  refine ⟨convex_Icc _ _, fun {p} hp {q} hq hpq {x y} hx hy hxy => ?_⟩
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hmid : x * p + y * q ∈ Icc (0 : ℝ) 1 :=
    convex_Icc (0 : ℝ) 1 hp hq hx.le hy.le hxy
  let term := binaryMITerm lo A
  let Q := twoPointQ lo A
  have hQnn (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) (n : ℕ) : 0 ≤ Q w n := by
    unfold Q twoPointQ
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) (poissonPmf_nonneg hlo.le n))
      (mul_nonneg hw.1 (poissonPmf_nonneg (add_nonneg hlo.le hA.le) n))
  have hQlin (n : ℕ) : Q (x * p + y * q) n = x * Q p n + y * Q q n := by
    unfold Q twoPointQ
    linear_combination -(poissonPmf lo n) * hxy
  have hentropy : entropyTerm = Real.negMulLog := by
    funext t
    unfold entropyTerm Real.negMulLog
    ring
  have halg (n : ℕ) :
      term (x * p + y * q) n - (x * term p n + y * term q n) =
        entropyTerm (Q (x * p + y * q) n) - (x * entropyTerm (Q p n) + y * entropyTerm (Q q n)) := by
    unfold term binaryMITerm Q
    linear_combination (entropyTerm (poissonPmf lo n)) * hxy
  have hle (n : ℕ) : x * term p n + y * term q n ≤ term (x * p + y * q) n := by
    have h := Real.concaveOn_negMulLog.2 (hQnn p hp n) (hQnn q hq n) hx.le hy.le hxy
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← hQlin, ← hentropy] at h
    linarith [halg n]
  have hstrict : x * term p 0 + y * term q 0 < term (x * p + y * q) 0 := by
    have hne : Q p 0 ≠ Q q 0 := by
      intro heq
      have hgap : Real.exp (-(lo + A)) - Real.exp (-lo) ≠ 0 := by
        exact sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by linarith)).ne
      unfold Q twoPointQ at heq
      simp only [poissonPmf, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at heq
      apply hpq
      have hz : (p - q) * (Real.exp (-(lo + A)) - Real.exp (-lo)) = 0 := by
        linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hgap)
    have h := Real.strictConcaveOn_negMulLog.2 (hQnn p hp 0) (hQnn q hq 0) hne hx hy hxy
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← hQlin, ← hentropy] at h
    linarith [halg 0]
  have hsum (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) : Summable (term w) :=
    Summable.of_nonneg_of_le (binaryMITerm_nonneg hlo hA hw.1 hw.2)
      (binaryMITerm_le hlo hA hw.1 hw.2)
      ((poissonPmf_hasSum_one hlo.le).summable.add (poissonPmf_hasSum_one (add_nonneg hlo.le hA.le)).summable)
  rw [binaryMI_eq_tsum hlo hA hp.1 hp.2, binaryMI_eq_tsum hlo hA hq.1 hq.2,
    binaryMI_eq_tsum hlo hA hmid.1 hmid.2, ← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add ((hsum p hp).mul_left x) ((hsum q hq).mul_left y)]
  exact Summable.tsum_lt_tsum hle hstrict
    (((hsum p hp).mul_left x).add ((hsum q hq).mul_left y)) (hsum _ hmid)

/-- An interior stationary binary weight uniquely maximizes binary mutual information. -/
theorem centered_poisson_binary_stationary_isMaxOn {a b p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hp0 : centeredPoissonBinaryEndpointDifference b a p = 0) :
    let f := binaryMI (b ^ 2) (2 * b * a + a ^ 2)
    IsMaxOn f (Icc (0 : ℝ) 1) p ∧
      ∀ q ∈ Icc (0 : ℝ) 1, IsMaxOn f (Icc (0 : ℝ) 1) q → q = p := by
  let A := 2 * b * a + a ^ 2
  let f := binaryMI (b ^ 2) A
  have hA : 0 < A := by unfold A; positivity
  have hsum : b ^ 2 + A = (b + a) ^ 2 := by unfold A; ring
  have hderiv : HasDerivAt f 0 p := by
    have h := hasDerivAt_binaryMI (sq_pos_of_pos hb) hA hp.1 hp.2
    rw [hsum] at h
    change HasDerivAt f (centeredPoissonBinaryEndpointDifference b a p) p at h
    rwa [hp0] at h
  have hconc := strictConcaveOn_poisson_binaryMI (sq_pos_of_pos hb) hA
  have hconv : ConvexOn ℝ (Icc 0 1) (-f) := hconc.concaveOn.neg
  have hneg : HasDerivAt (-f) 0 p := by simpa only [neg_zero] using hderiv.neg
  have hp' : p ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp
  have hmax : IsMaxOn f (Icc 0 1) p := by
    intro q hq
    change f q ≤ f p
    rcases lt_trichotomy q p with hqp | rfl | hpq
    · have h := hconv.slope_le_of_hasDerivAt hq hp' hqp hneg
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hqp)] at h
      simp only [Pi.neg_apply, zero_mul] at h
      linarith
    · exact le_rfl
    · have h := hconv.le_slope_of_hasDerivAt hp' hq hpq hneg
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hpq)] at h
      simpa only [Pi.neg_apply, zero_mul, sub_nonneg, neg_le_neg_iff] using h
  exact ⟨hmax, fun _ hq hqmax => hconc.eq_of_isMaxOn hqmax hmax hq hp'⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.hasDerivAt_poisson_binary_endpoint_difference,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_stationary_weight_displacement,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.existsUnique_centered_poisson_binary_stationary_weight,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_stationary_isMaxOn] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
