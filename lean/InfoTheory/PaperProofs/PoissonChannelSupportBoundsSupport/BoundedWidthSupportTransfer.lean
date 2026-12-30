import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthCm
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Support

/-!
# Transfer of support in the bounded-width Poisson limit

Open neighborhoods of positive atoms retain an atom under weak convergence.
Repeated Rolle bounds the number of atoms after clipping contact neighborhoods
at the two moving feasibility endpoints.
-/

open scoped BigOperators Topology ENNReal Classical
open Filter Set MeasureTheory

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private theorem centeredPrior_apply {b a : ℝ}
    (opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2)) {U : Set ℝ} (hU : MeasurableSet U) :
    (centeredPrior opt : Measure ℝ) U =
      ∑ i : Fin opt.k, if intensityToCentered b a (opt.pts i) ∈ U then
        ENNReal.ofReal (opt.w.pmf i) else 0 := by
  classical
  change (∑ i : Fin opt.k, ENNReal.ofReal (opt.w.pmf i) •
    Measure.dirac (intensityToCentered b a (opt.pts i))) U = _
  have hsum (S : Finset (Fin opt.k)) :
      (∑ i ∈ S, ENNReal.ofReal (opt.w.pmf i) •
          Measure.dirac (intensityToCentered b a (opt.pts i))) U =
        ∑ i ∈ S, if intensityToCentered b a (opt.pts i) ∈ U then
          ENNReal.ofReal (opt.w.pmf i) else 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert hi,
        smul_apply, smul_eq_mul, Measure.dirac_apply' _ hU]
      by_cases hx : intensityToCentered b a (opt.pts i) ∈ U <;> simp [hx]
  exact hsum Finset.univ

/-- Any open neighborhood carrying positive mass under the limit contains a
positive-weight centered Poisson atom eventually. -/
theorem centeredPrior_eventually_has_atom {b a : ℕ → ℝ}
    (opt : ∀ n, ShamaiOptimizer ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2))
    {P : ProbabilityMeasure ℝ}
    (hconv : Tendsto (fun n => centeredPrior (opt n)) atTop (𝓝 P))
    {U : Set ℝ} (hU : IsOpen U) (hpos : 0 < (P : Measure ℝ) U) :
    ∀ᶠ n in atTop, ∃ i : Fin (opt n).k,
      intensityToCentered (b n) (a n) ((opt n).pts i) ∈ U ∧ 0 < (opt n).w.pmf i := by
  classical
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv hU
  have hbound :
      atTop.IsBoundedUnder (· ≥ ·) (fun n => (centeredPrior (opt n) : Measure ℝ) U) :=
    ⟨0, Eventually.of_forall fun _ => bot_le⟩
  filter_upwards [eventually_lt_of_lt_liminf (hpos.trans_le hlim) hbound] with n hn
  by_contra! hmissing
  have hzero : (centeredPrior (opt n) : Measure ℝ) U = 0 := by
    rw [centeredPrior_apply _ hU.measurableSet]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : intensityToCentered (b n) (a n) ((opt n).pts i) ∈ U
    · exact False.elim (not_lt_of_ge (hmissing i hi) ((opt n).w_pos i))
    · simp [hi]
  exact hn.ne' hzero

/-- Right-endpoint version of the repeated Rolle bound. -/
theorem support_transfer_right_endpoint_atom_cap {m : ℕ} (hm : 1 ≤ m) {l u : ℝ} {f : ℝ → ℝ}
    (hcont : ∀ k < m, ContinuousOn (iteratedDeriv k f) (Icc l u))
    (hdiff : ∀ k < m, DifferentiableOn ℝ (iteratedDeriv k f) (Ioo l u))
    (hle : ∀ x ∈ Icc l u, f x ≤ 0)
    (hne : ∀ x ∈ Ioo l u, iteratedDeriv m f x ≠ 0)
    {S : Finset ℝ} (hsub : ∀ x ∈ S, x ∈ Ioc l u) (hz : ∀ x ∈ S, f x = 0) :
    S.card ≤ (m + 1) / 2 := by
  classical
  let T := S.image Neg.neg
  have hneg_inj : Function.Injective (Neg.neg : ℝ → ℝ) := neg_injective
  have hT : T.card = S.card := Finset.card_image_of_injective S hneg_inj
  rw [← hT]
  apply support_transfer_endpoint_atom_cap (a := -u) (b := -l) (f := fun x => f (-x)) hm
  · intro k hk
    have heq : iteratedDeriv k (fun x => f (-x)) =
        fun x => (-1 : ℝ) ^ k * iteratedDeriv k f (-x) := by
      funext x
      rw [iteratedDeriv_comp_neg, smul_eq_mul]
    rw [heq]
    exact continuousOn_const.mul ((hcont k hk).comp continuous_neg.continuousOn
      (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩))
  · intro k hk
    have heq : iteratedDeriv k (fun x => f (-x)) =
        fun x => (-1 : ℝ) ^ k * iteratedDeriv k f (-x) := by
      funext x
      rw [iteratedDeriv_comp_neg, smul_eq_mul]
    rw [heq]
    exact ((hdiff k hk).comp differentiable_neg.differentiableOn
      (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)).const_mul _
  · intro x hx
    exact hle (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · intro x hx
    rw [iteratedDeriv_comp_neg, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (hne (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hy' := hsub y hy
    exact ⟨by linarith [hy'.2], by linarith [hy'.1]⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa using hz y hy

/-- The centered support in an open contact interval. -/
noncomputable def centeredAtomsIn {b a : ℝ}
    (opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2)) (l u : ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ.image (fun i : Fin opt.k => intensityToCentered b a (opt.pts i))).filter
    (fun t => t ∈ Ioo l u)

private theorem mem_centeredAtomsIn_iff {b a : ℝ}
    (opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2)) {l u t : ℝ} :
    t ∈ centeredAtomsIn opt l u ↔
      (∃ i : Fin opt.k, intensityToCentered b a (opt.pts i) = t) ∧ t ∈ Ioo l u := by
  classical
  simp [centeredAtomsIn]

private theorem awgnKKTGap_analytic {A : ℝ} (hA : 0 ≤ A)
    {P : ProbabilityMeasure ℝ} (hPs : (P : Measure ℝ) (Icc (-A) A)ᶜ = 0) :
    AnalyticOnNhd ℝ (awgnKKTGap P) univ := by
  have ⟨hd, hr⟩ := awgnDivC_differentiable_and_real hA hPs
  let g : ℂ → ℂ := fun z => awgnDivC P z - (awgnCap P : ℂ)
  have h_g : AnalyticOnNhd ℂ g univ :=
    (hd.sub (differentiable_const _)).differentiableOn.analyticOnNhd isOpen_univ
  have h_real : awgnKKTGap P = fun t : ℝ => (g (t : ℂ)).re := by
    ext t
    simp [g, awgnKKTGap, hr t]
  rw [h_real]
  exact fun t _ => (h_g (t : ℂ) (mem_univ _)).re_ofReal

private theorem awgnKKTGap_continuous_iteratedDeriv {A : ℝ} (hA : 0 ≤ A)
    {P : ProbabilityMeasure ℝ} (hPs : (P : Measure ℝ) (Icc (-A) A)ᶜ = 0) (m : ℕ) :
    Continuous (iteratedDeriv m (awgnKKTGap P)) :=
  ((awgnKKTGap_analytic hA hPs).contDiff : ContDiff ℝ m (awgnKKTGap P)).continuous_iteratedDeriv' m

private theorem eventual_iteratedDeriv_poisson_ne_zero
    {A : ℝ} (hA : 0 < A)
    {b a : ℕ → ℝ} (hb : ∀ n, 0 < b n) (ha : ∀ n, 0 < a n)
    (hb_tend : Tendsto b atTop atTop) (ha_tend : Tendsto a atTop (𝓝 A))
    (opt : ∀ n, ShamaiOptimizer ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2))
    {P : ProbabilityMeasure ℝ} (hPs : (P : Measure ℝ) (Icc (-A) A)ᶜ = 0)
    (hconv : Tendsto (fun n => centeredPrior (opt n)) atTop (𝓝 P))
    (m : ℕ) {l u : ℝ} (hne : ∀ t ∈ Icc l u, iteratedDeriv m (awgnKKTGap P) t ≠ 0) :
    ∀ᶠ n in atTop,
      (∀ k ≤ m, ContinuousOn (iteratedDeriv k (poissonCenteredKKT (opt n))) (Icc (-(a n)) (a n))) ∧
      (∀ k ≤ m, DifferentiableOn ℝ (iteratedDeriv k (poissonCenteredKKT (opt n))) (Ioo (-(a n)) (a n))) ∧
      ∀ t ∈ Ioo (-(a n)) (a n), t ∈ Icc l u → iteratedDeriv m (poissonCenteredKKT (opt n)) t ≠ 0 := by
  have hex : ∃ c > 0, ∀ x ∈ Icc l u, c ≤ |iteratedDeriv m (awgnKKTGap P) x| := by
    rcases (Icc l u).eq_empty_or_nonempty with h_empty | h_nonempty
    · exact ⟨1, zero_lt_one, fun x hx => by rw [h_empty] at hx; exact hx.elim⟩
    · obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn h_nonempty
        (awgnKKTGap_continuous_iteratedDeriv hA.le hPs m).abs.continuousOn
      exact ⟨_, abs_pos.mpr (hne x hx), fun t ht => hmin ht⟩
  obtain ⟨c, hc, hmin⟩ := hex
  filter_upwards [poissonCenteredKKT_Cm_tendsto hA hb ha hb_tend ha_tend opt hPs hconv m
    (half_pos hc)] with n ⟨hcont, hdiff, hclose⟩
  exact ⟨hcont, hdiff, fun t ht htu hzero => by
    have h := hclose t ht
    rw [hzero, zero_sub, abs_neg] at h
    linarith [hmin t htu]⟩

/-- A neighborhood that misses the opposite Gaussian endpoint has at most
`⌈m/2⌉` Poisson atoms eventually, including the moving feasibility endpoint. -/
theorem centeredAtomsIn_eventually_endpoint_cap {A : ℝ} (hA : 0 < A)
    {b a : ℕ → ℝ} (hb : ∀ n, 0 < b n) (ha : ∀ n, 0 < a n)
    (hb_tend : Tendsto b atTop atTop) (ha_tend : Tendsto a atTop (𝓝 A))
    (opt : ∀ n, ShamaiOptimizer ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2))
    {P : ProbabilityMeasure ℝ} (hPs : (P : Measure ℝ) (Icc (-A) A)ᶜ = 0)
    (hconv : Tendsto (fun n => centeredPrior (opt n)) atTop (𝓝 P))
    {m : ℕ} (hm : 1 ≤ m) {l u : ℝ} (hends : u < A ∨ -A < l)
    (hne : ∀ t ∈ Icc l u, iteratedDeriv m (awgnKKTGap P) t ≠ 0) :
    ∀ᶠ n in atTop, (centeredAtomsIn (opt n) l u).card ≤ (m + 1) / 2 := by
  have hev := eventual_iteratedDeriv_poisson_ne_zero hA hb ha hb_tend ha_tend opt hPs hconv m hne
  have h_atom (n : ℕ) (t : ℝ) (ht : t ∈ centeredAtomsIn (opt n) l u) :
      t ∈ Icc (-(a n)) (a n) ∧ t ∈ Ioo l u ∧ poissonCenteredKKT (opt n) t = 0 := by
    obtain ⟨⟨i, rfl⟩, h⟩ := (mem_centeredAtomsIn_iff _).mp ht
    exact ⟨intensityToCentered_mem (hb n).le (ha n) ((opt n).pts_mem i).1 ((opt n).pts_mem i).2,
      h, poissonCenteredKKT_eq_zero_of_atom (hb n).le (opt n) i⟩
  rcases hends with hu | hl
  · filter_upwards [hev, ha_tend.eventually (Ioi_mem_nhds hu)] with n ⟨hcont, hdiff, hne_n⟩ hu_n
    have h_closed : Icc (max l (-(a n))) u ⊆ Icc (-(a n)) (a n) := fun _ ht =>
      ⟨(le_max_right _ _).trans ht.1, ht.2.trans hu_n.le⟩
    have h_open : Ioo (max l (-(a n))) u ⊆ Ioo (-(a n)) (a n) := fun _ ht =>
      ⟨lt_of_le_of_lt (le_max_right _ _) ht.1, ht.2.trans hu_n⟩
    refine support_transfer_endpoint_atom_cap (a := max l (-(a n))) (b := u) hm
      (fun k hk => (hcont k hk.le).mono h_closed) (fun k hk => (hdiff k hk.le).mono h_open)
      (fun t ht => poissonCenteredKKT_le_zero (hb n).le (ha n) (opt n) (h_closed ht).1 (h_closed ht).2)
      (fun t ht => hne_n t (h_open ht) ⟨(le_max_left _ _).trans ht.1.le, ht.2.le⟩) ?_ ?_
    · intro t ht
      obtain ⟨hfeas, hU, _⟩ := h_atom n t ht
      exact ⟨max_le hU.1.le hfeas.1, hU.2⟩
    · exact fun t ht => (h_atom n t ht).2.2
  · have h_neg : Tendsto (fun n => -(a n)) atTop (𝓝 (-A)) := ha_tend.neg
    filter_upwards [hev, h_neg.eventually (Iio_mem_nhds hl)] with n ⟨hcont, hdiff, hne_n⟩ hl_n
    have h_closed : Icc l (min u (a n)) ⊆ Icc (-(a n)) (a n) := fun _ ht =>
      ⟨hl_n.le.trans ht.1, ht.2.trans (min_le_right _ _)⟩
    have h_open : Ioo l (min u (a n)) ⊆ Ioo (-(a n)) (a n) := fun _ ht =>
      ⟨hl_n.trans ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
    refine support_transfer_right_endpoint_atom_cap (l := l) (u := min u (a n)) hm
      (fun k hk => (hcont k hk.le).mono h_closed) (fun k hk => (hdiff k hk.le).mono h_open)
      (fun t ht => poissonCenteredKKT_le_zero (hb n).le (ha n) (opt n) (h_closed ht).1 (h_closed ht).2)
      (fun t ht => hne_n t (h_open ht) ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩) ?_ ?_
    · intro t ht
      obtain ⟨hfeas, hU, _⟩ := h_atom n t ht
      exact ⟨hU.1, le_min hU.2.le hfeas.2⟩
    · exact fun t ht => (h_atom n t ht).2.2

private theorem centeredPrior_eventually_in_contact_intervals
    {A : ℝ} (hA : 0 < A)
    {b a : ℕ → ℝ} (hb : ∀ n, 0 < b n) (ha : ∀ n, 0 < a n)
    (hb_tend : Tendsto b atTop atTop) (ha_tend : Tendsto a atTop (𝓝 A))
    (opt : ∀ n, ShamaiOptimizer ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2))
    {P : ProbabilityMeasure ℝ} (hPs : (P : Measure ℝ) (Icc (-A) A)ᶜ = 0)
    (hPk : ∀ t ∈ Icc (-A) A, awgnKKTGap P t ≤ 0)
    {r : ℕ} (z l u : Fin r → ℝ) (m : Fin r → ℕ) (hm : ∀ j, 1 ≤ m j)
    (hz : ∀ j, z j ∈ Ioo (l j) (u j))
    (hc : ∀ t ∈ Icc (-A) A, awgnKKTGap P t = 0 ↔ t ∈ range z)
    (hne : ∀ j, ∀ t ∈ Icc (l j) (u j), iteratedDeriv (m j) (awgnKKTGap P) t ≠ 0) :
    ∀ᶠ n in atTop, ∀ i : Fin (opt n).k,
      ∃ j, intensityToCentered (b n) (a n) ((opt n).pts i) ∈ Ioo (l j) (u j) := by
  let l' (j : Fin r) := (l j + z j) / 2
  let u' (j : Fin r) := (u j + z j) / 2
  have h_sub (j : Fin r) : Icc (l' j) (u' j) ⊆ Ioo (l j) (u j) := by
    intro t ht
    have ⟨hlz, hzu⟩ := hz j
    have htl : l' j ≤ t := ht.1
    have htu : t ≤ u' j := ht.2
    dsimp [l', u'] at htl htu
    exact ⟨by linarith, by linarith⟩
  have h_contact (j : Fin r) : z j ∈ Ioo (l' j) (u' j) := by
    have ⟨hlz, hzu⟩ := hz j
    change (l j + z j) / 2 < z j ∧ z j < (u j + z j) / 2
    exact ⟨by linarith, by linarith⟩
  have houtside : ∀ t ∈ Icc (-A) A, (∀ j, t ∉ Ioo (l' j) (u' j)) → awgnKKTGap P t < 0 := by
    intro t ht hnot
    refine lt_of_le_of_ne (hPk t ht) ?_
    intro hzero
    obtain ⟨j, rfl⟩ := (hc t ht).mp hzero
    exact hnot j (h_contact j)
  have hne' : ∀ j, ∀ t ∈ Icc (l' j) (u' j),
      iteratedDeriv (m j) (awgnKKTGap P) t ≠ 0 :=
    fun j t ht => hne j t (Ioo_subset_Icc_self (h_sub j ht))
  filter_upwards [(theorem5_part1_complete hA hb ha hb_tend ha_tend opt hPs hPk
    l' u' m hm houtside hne').2.2.1] with n hn i
  obtain ⟨j, hj⟩ := hn i
  exact ⟨j, h_sub j hj⟩

/-- Eventual support containment and the interior and endpoint bounds for a
finite enumeration of the AWGN contacts. The lower count is one at every
contact carrying positive AWGN mass. -/
theorem theorem5_part1_contact_counts
    {A : ℝ} (hA : 0 < A)
    {b a : ℕ → ℝ} (hb : ∀ n, 0 < b n) (ha : ∀ n, 0 < a n)
    (hb_tend : Tendsto b atTop atTop) (ha_tend : Tendsto a atTop (𝓝 A))
    (opt : ∀ n, ShamaiOptimizer ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2))
    {P : ProbabilityMeasure ℝ} (hPs : (P : Measure ℝ) (Icc (-A) A)ᶜ = 0)
    (hPk : ∀ t ∈ Icc (-A) A, awgnKKTGap P t ≤ 0)
    {r : ℕ} (z l u : Fin r → ℝ) (m : Fin r → ℕ) (hm : ∀ j, 1 ≤ m j)
    (hz : ∀ j, z j ∈ Ioo (l j) (u j))
    (hc : ∀ t ∈ Icc (-A) A, awgnKKTGap P t = 0 ↔ t ∈ range z)
    (hsmall : ∀ j, if z j ∈ Ioo (-A) A then Icc (l j) (u j) ⊆ Ioo (-A) A
      else u j < A ∨ -A < l j)
    (hne : ∀ j, ∀ t ∈ Icc (l j) (u j), iteratedDeriv (m j) (awgnKKTGap P) t ≠ 0) :
    ∀ᶠ n in atTop,
      (∀ i : Fin (opt n).k, ∃ j, intensityToCentered (b n) (a n) ((opt n).pts i) ∈ Ioo (l j) (u j)) ∧
      (∀ j, (centeredAtomsIn (opt n) (l j) (u j)).card ≤
        if z j ∈ Ioo (-A) A then m j / 2 else (m j + 1) / 2) ∧
      ∀ j, 0 < (P : Measure ℝ) {z j} → 0 < (centeredAtomsIn (opt n) (l j) (u j)).card := by
  have hconv := centeredPrior_tendsto_awgn hA hb ha hb_tend ha_tend opt hPs hPk
  have hcover := centeredPrior_eventually_in_contact_intervals hA hb ha hb_tend ha_tend
    opt hPs hPk z l u m hm hz hc hne
  have h_caps : ∀ᶠ n in atTop, ∀ j, (centeredAtomsIn (opt n) (l j) (u j)).card ≤
      if z j ∈ Ioo (-A) A then m j / 2 else (m j + 1) / 2 := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : z j ∈ Ioo (-A) A
    · have h_out : ∀ t ∈ Icc (-A) A, (∀ j, t ∉ Ioo (l j) (u j)) → awgnKKTGap P t < 0 := by
        intro t ht ht_not
        refine lt_of_le_of_ne (hPk t ht) ?_
        intro hzero
        obtain ⟨k, rfl⟩ := (hc t ht).mp hzero
        exact ht_not k (hz k)
      have hsub : Icc (l j) (u j) ⊆ Ioo (-A) A := by simpa [hj] using hsmall j
      have h := (theorem5_part1_complete hA hb ha hb_tend ha_tend opt hPs hPk l u m hm h_out hne).2.2.2 j hsub
      exact h.mono fun n hn => by simpa [hj, centeredAtomsIn] using hn.1
    · have hends : u j < A ∨ -A < l j := by simpa [hj] using hsmall j
      simpa [hj] using centeredAtomsIn_eventually_endpoint_cap hA hb ha hb_tend ha_tend opt hPs hconv
        (hm j) hends (hne j)
  have h_lower : ∀ᶠ n in atTop, ∀ j, 0 < (P : Measure ℝ) {z j} →
      0 < (centeredAtomsIn (opt n) (l j) (u j)).card := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : 0 < (P : Measure ℝ) {z j}
    · have hpos := hj.trans_le (measure_mono (singleton_subset_iff.mpr (hz j)))
      filter_upwards [centeredPrior_eventually_has_atom opt hconv isOpen_Ioo hpos] with n ⟨i, hi, _⟩ h
      exact Finset.card_pos.mpr ⟨_, (mem_centeredAtomsIn_iff _).mpr ⟨⟨i, rfl⟩, hi⟩⟩
    · exact Eventually.of_forall fun n h => (hj h).elim
  filter_upwards [hcover, h_caps, h_lower] with n h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

private theorem awgnKKTGap_ae_zero {A : ℝ} (hA : 0 ≤ A)
    {P : ProbabilityMeasure ℝ} (hPs : (P : Measure ℝ) (Icc (-A) A)ᶜ = 0)
    (hPk : ∀ t ∈ Icc (-A) A, awgnKKTGap P t ≤ 0) :
    ∀ᵐ t ∂(P : Measure ℝ), awgnKKTGap P t = 0 := by
  have hmem : ∀ᵐ t ∂(P : Measure ℝ), t ∈ Icc (-A) A := ae_iff.mpr hPs
  have hcont : Continuous (awgnKKTGap P) := by
    simpa only [iteratedDeriv_zero] using awgnKKTGap_continuous_iteratedDeriv hA hPs 0
  have hneg : Integrable (fun t => -awgnKKTGap P t) (P : Measure ℝ) := by
    have hint := hcont.neg.continuousOn.integrableOn_compact (μ := (P : Measure ℝ))
      (isCompact_Icc (a := -A) (b := A))
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at hint
  have hdiv : Integrable (awgnDiv P) (P : Measure ℝ) := by
    have heq : awgnDiv P = fun t => -(-awgnKKTGap P t) + awgnCap P := by
      ext t; simp [awgnKKTGap]
    rw [heq]
    exact hneg.neg.add (integrable_const _)
  have hI : ∫ t, (-awgnKKTGap P t) ∂(P : Measure ℝ) = 0 := by
    simp only [awgnKKTGap, neg_sub]
    rw [integral_sub (integrable_const _) hdiv, integral_const, probReal_univ,
      smul_eq_mul, one_mul, awgnCap, sub_self]
  have hnon : 0 ≤ᵐ[P.toMeasure] fun t => -awgnKKTGap P t :=
    hmem.mono fun t ht => neg_nonneg.mpr (hPk t ht)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnon hneg).mp hI] with t ht
  simpa using ht

private theorem centered_atom_injective {b a : ℝ} (hb : 0 ≤ b)
    (opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2)) :
    Function.Injective (fun i => intensityToCentered b a (opt.pts i)) := by
  intro i j hij
  apply opt.pts_inj
  calc
    opt.pts i = centeredToIntensity b a (intensityToCentered b a (opt.pts i)) :=
      (centeredToIntensity_intensityToCentered hb (opt.pts_mem i).1).symm
    _ = centeredToIntensity b a (intensityToCentered b a (opt.pts j)) :=
      congrArg (centeredToIntensity b a) hij
    _ = opt.pts j := centeredToIntensity_intensityToCentered hb (opt.pts_mem j).1

/-- At simple endpoint contacts and quadratic interior contacts carrying positive
mass, there is eventually exactly one Poisson atom per contact, and their
locations and weights converge under the same indexing. -/
theorem theorem5_part1_regular_support_convergence
    {A : ℝ} (hA : 0 < A)
    {b a : ℕ → ℝ} (hb : ∀ n, 0 < b n) (ha : ∀ n, 0 < a n)
    (hb_tend : Tendsto b atTop atTop) (ha_tend : Tendsto a atTop (𝓝 A))
    (opt : ∀ n, ShamaiOptimizer ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2))
    {P : ProbabilityMeasure ℝ} (hPs : (P : Measure ℝ) (Icc (-A) A)ᶜ = 0)
    (hPk : ∀ t ∈ Icc (-A) A, awgnKKTGap P t ≤ 0)
    {r : ℕ} (z l u : Fin r → ℝ)
    (hz : ∀ j, z j ∈ Ioo (l j) (u j))
    (hc : ∀ t ∈ Icc (-A) A, awgnKKTGap P t = 0 ↔ t ∈ range z)
    (hsmall : ∀ j, if z j ∈ Ioo (-A) A then Icc (l j) (u j) ⊆ Ioo (-A) A
      else u j < A ∨ -A < l j)
    (hne : ∀ j, ∀ t ∈ Icc (l j) (u j),
      iteratedDeriv (if z j ∈ Ioo (-A) A then 2 else 1) (awgnKKTGap P) t ≠ 0)
    (hdisj : Pairwise fun i j => Disjoint (Ioo (l i) (u i)) (Ioo (l j) (u j)))
    (hpos : ∀ j, 0 < (P : Measure ℝ) {z j}) :
    ∃ idx : ∀ n : ℕ, Fin r → Fin (opt n).k,
      (∀ᶠ n in atTop, Function.Bijective (idx n)) ∧
      ∀ j,
        Tendsto (fun n => intensityToCentered (b n) (a n) ((opt n).pts (idx n j))) atTop (𝓝 (z j)) ∧
        Tendsto (fun n => (opt n).w.pmf (idx n j)) atTop (𝓝 (((P : Measure ℝ) {z j}).toReal)) := by
  classical
  let x (n : ℕ) (i : Fin (opt n).k) := intensityToCentered (b n) (a n) ((opt n).pts i)
  let U (j : Fin r) := Ioo (l j) (u j)
  let m (j : Fin r) := if z j ∈ Ioo (-A) A then (2 : ℕ) else 1
  have hm (j : Fin r) : 1 ≤ m j := by simp only [m]; split <;> decide
  have h_counts := theorem5_part1_contact_counts hA hb ha hb_tend ha_tend opt hPs hPk z l u m hm
    hz hc hsmall hne
  have h_select : ∀ n j, ∃ i : Fin (opt n).k, (∃ k, x n k ∈ U j) → x n i ∈ U j := by
    intro n j
    by_cases h : ∃ i : Fin (opt n).k, x n i ∈ U j
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, fun _ => hi⟩
    · exact ⟨⟨0, (opt n).hk⟩, fun h' => (h h').elim⟩
  choose idx hidx using h_select
  have h_unique :
      ∀ᶠ n in atTop, (∀ j, x n (idx n j) ∈ U j) ∧
        (∀ j i, x n i ∈ U j → i = idx n j) ∧ (∀ i, ∃ j, x n i ∈ U j) := by
    filter_upwards [h_counts] with n ⟨hcover, hcap, hlow⟩
    have hmem (j : Fin r) : x n (idx n j) ∈ U j := by
      obtain ⟨t, ht⟩ := Finset.card_pos.mp (hlow j (hpos j))
      obtain ⟨⟨i, rfl⟩, hi⟩ := (mem_centeredAtomsIn_iff _).mp ht
      exact hidx n j ⟨i, hi⟩
    refine ⟨hmem, ?_, hcover⟩
    intro j i hi
    have hle : (centeredAtomsIn (opt n) (l j) (u j)).card ≤ 1 := by
      by_cases hj : z j ∈ Ioo (-A) A
      · simpa only [m, ite_eq_left hj, Nat.reduceDiv] using hcap j
      · simpa only [m, ite_eq_right hj, Nat.reduceAdd, Nat.reduceDiv] using hcap j
    exact centered_atom_injective (hb n).le (opt n) (Finset.card_le_one_iff.mp hle
      ((mem_centeredAtomsIn_iff _).mpr ⟨⟨i, rfl⟩, hi⟩)
      ((mem_centeredAtomsIn_iff _).mpr ⟨⟨idx n j, rfl⟩, hmem j⟩))
  refine ⟨idx, ?_, ?_⟩
  · filter_upwards [h_unique] with n ⟨hmem, huniq, hcover⟩
    constructor
    · intro i j hij
      by_contra hne'
      apply (Set.disjoint_left.mp (hdisj hne')) (hmem i)
      rw [hij]
      exact hmem j
    · intro i
      obtain ⟨j, hj⟩ := hcover i
      exact ⟨j, (huniq j i hj).symm⟩
  · intro j
    have hconv := centeredPrior_tendsto_awgn hA hb ha hb_tend ha_tend opt hPs hPk
    constructor
    · rw [Metric.tendsto_nhds]
      intro ε hε
      let V := U j ∩ Metric.ball (z j) ε
      have hV_open : IsOpen V := isOpen_Ioo.inter Metric.isOpen_ball
      have hzV : z j ∈ V := ⟨hz j, Metric.mem_ball_self hε⟩
      have hV_pos := (hpos j).trans_le (measure_mono (singleton_subset_iff.mpr hzV))
      filter_upwards [h_unique, centeredPrior_eventually_has_atom opt hconv hV_open hV_pos]
        with n ⟨_, huniq, _⟩ ⟨i, hi, _⟩
      have hi' : x n i ∈ V := hi
      have hieq := huniq j i hi'.1
      rw [← hieq]
      exact hi'.2
    · have hP_range : ∀ᵐ t ∂(P : Measure ℝ), t ∈ range z := by
        have hP_inside : ∀ᵐ t ∂(P : Measure ℝ), t ∈ Icc (-A) A := ae_iff.mpr hPs
        filter_upwards [hP_inside, awgnKKTGap_ae_zero hA.le hPs hPk] with t ht ht0
        exact (hc t ht).mp ht0
      have hU_mass : (P : Measure ℝ) (U j) = (P : Measure ℝ) {z j} := by
        apply measure_congr
        filter_upwards [hP_range] with t ht
        obtain ⟨k, rfl⟩ := ht
        constructor
        · intro h
          by_cases hkj : k = j
          · simp [hkj]
          · exact ((Set.disjoint_left.mp (hdisj hkj)) (hz k) h).elim
        · intro h
          rw [mem_singleton_iff.mp h]
          exact hz j
      have h_frontier : (P : Measure ℝ) (frontier (U j)) = 0 := by
        have hae : ∀ᵐ t ∂(P : Measure ℝ), t ∉ frontier (U j) := by
          filter_upwards [hP_range] with t ht
          obtain ⟨k, rfl⟩ := ht
          intro hk
          by_cases hkj : k = j
          · subst k
            have hz_int : z j ∈ interior (U j) := by rw [isOpen_Ioo.interior_eq]; exact hz j
            exact hk.2 hz_int
          · exact (Set.disjoint_left.mp ((hdisj (Ne.symm hkj)).closure_left isOpen_Ioo))
              hk.1 (hz k)
        simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hae
      have hmass := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hconv h_frontier
      rw [hU_mass] at hmass
      have hmass_real := (ENNReal.tendsto_toReal (measure_ne_top (↑P) {z j})).comp hmass
      apply hmass_real.congr'
      filter_upwards [h_unique] with n ⟨hmem, huniq, _⟩
      change ((centeredPrior (opt n) : Measure ℝ) (U j)).toReal = (opt n).w.pmf (idx n j)
      rw [centeredPrior_apply _ isOpen_Ioo.measurableSet,
        Finset.sum_eq_single (idx n j)]
      · have hi : intensityToCentered (b n) (a n) ((opt n).pts (idx n j)) ∈ Ioo (l j) (u j) := hmem j
        simp [hi, (opt n).w.nonneg (idx n j)]
      · intro i _ hi
        have hi_not : x n i ∉ U j := fun h => hi (huniq j i h)
        exact ite_eq_right hi_not
      · simp

private theorem awgnKKTGap_pos_somewhere {A : ℝ} (hA : 0 ≤ A)
    {P : ProbabilityMeasure ℝ} (hPs : (P : Measure ℝ) (Icc (-A) A)ᶜ = 0) :
    ∃ t : ℝ, 0 < awgnKKTGap P t := by
  have ⟨h_bounds, hM_pos, hM_cont, h_log⟩ := awgnM_props hA hPs
  let t := 4 * (A + |awgnCap P| + 1)
  have ht : 0 < t := by dsimp [t]; linarith [abs_nonneg (awgnCap P)]
  let f (v : ℝ) := A * (1 + v ^ 2 + |t|)
  have h_int : Integrable (fun v : ℝ => gaussPdf v * f v) volume := by
    have hbd (v : ℝ) : |f v| ≤ (A * (1 + |t|) + A) * (1 + v ^ 2) := by
      dsimp [f]
      rw [abs_of_nonneg (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hA (show 0 ≤ 1 + |t| by positivity)) (sq_nonneg v)]
    have hint := integrable_gaussPdf_mul_quad (f := f) 0 _ (by positivity)
      (by dsimp [f]; fun_prop) hbd
    simpa only [sub_zero] using hint
  have h_int_shift : Integrable (fun v : ℝ => gaussPdf (v - t) * f (v - t)) volume := by
    exact (h_int.comp_add_right (-t)).congr (Eventually.of_forall fun v => by
      simp only [sub_eq_add_neg])
  have h_int_log : Integrable (fun v : ℝ => gaussPdf (v - t) * Real.log (awgnM P v)) volume := by
    apply integrable_gaussPdf_mul_quad t (A + A ^ 2 / 2 + 1) (by positivity) hM_cont.measurable.log
    intro v
    have hv : |v| ≤ 1 + v ^ 2 := by nlinarith [sq_nonneg (|v| - 1), sq_abs v]
    have hnon : 0 ≤ A ^ 2 / 2 + 1 := by positivity
    refine (h_log v).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hv hA, mul_nonneg hnon (sq_nonneg v)]
  have h_log_le (v : ℝ) : Real.log (awgnM P v) ≤ f (v - t) := by
    have h₁ : Real.log (awgnM P v) ≤ A * |v| := by
      have := Real.log_le_log (hM_pos v) (h_bounds v).2
      rwa [Real.log_exp] at this
    have h₂ : |v| ≤ |v - t| + |t| := by
      calc |v| = |v - t + t| := by rw [sub_add_cancel]
           _ ≤ |v - t| + |t| := abs_add_le _ _
    have h₃ : |v - t| ≤ 1 + (v - t) ^ 2 := by
      nlinarith [sq_nonneg (|v - t| - 1), sq_abs (v - t)]
    exact h₁.trans (mul_le_mul_of_nonneg_left (by linarith) hA)
  have h_int_le := integral_mono h_int_log h_int_shift fun v =>
    mul_le_mul_of_nonneg_left (h_log_le v) (gaussPdf_pos _).le
  rw [show (∫ v : ℝ, gaussPdf (v - t) * f (v - t)) =
      ∫ v : ℝ, gaussPdf v * f v from integral_sub_right_eq_self (fun v => gaussPdf v * f v) t] at h_int_le
  have h_eval : (∫ v : ℝ, gaussPdf v * f v) = A * (2 + |t|) := by
    have h_g : Integrable gaussPdf volume := by simpa using integrable_gaussPdf_shift 0
    have h_g2 : Integrable (fun v : ℝ => v ^ 2 * gaussPdf v) volume := by
      have hint := integrable_gaussPdf_mul_quad (f := fun u => u ^ 2) 0 1 zero_le_one
        (by fun_prop : Continuous fun u : ℝ => u ^ 2).measurable
        (fun u => by rw [abs_of_nonneg (sq_nonneg u)]; nlinarith)
      simpa [mul_comm] using hint
    have h_split : (fun v : ℝ => gaussPdf v * f v) =
        fun v => (A * (1 + |t|)) * gaussPdf v + A * (v ^ 2 * gaussPdf v) := by
      ext v; dsimp [f]; ring
    rw [h_split, integral_add (h_g.const_mul _) (h_g2.const_mul _),
      integral_const_mul, integral_const_mul, integral_gaussPdf_eq_one,
      integral_sq_mul_gaussPdf_eq_one]
    ring
  rw [h_eval, abs_of_pos ht] at h_int_le
  have hlarge : A * (2 + t) + awgnCap P < t ^ 2 / 2 := by
    dsimp [t]
    nlinarith [le_abs_self (awgnCap P), sq_nonneg A, sq_nonneg |awgnCap P|,
      mul_nonneg hA (abs_nonneg (awgnCap P)), abs_nonneg (awgnCap P)]
  exact ⟨t, by unfold awgnKKTGap awgnDiv; linarith⟩

/-- The actual AWGN KKT contacts form a finite ordered list, with finite positive
vanishing orders. -/
theorem awgnKKTGap_contacts {A : ℝ} (hA : 0 ≤ A)
    {P : ProbabilityMeasure ℝ} (hPs : (P : Measure ℝ) (Icc (-A) A)ᶜ = 0) :
    ∃ (r : ℕ) (z : Fin r → ℝ) (m : Fin r → ℕ),
      StrictMono z ∧ range z = {t ∈ Icc (-A) A | awgnKKTGap P t = 0} ∧
      ∀ j, 1 ≤ m j ∧ (∀ k < m j, iteratedDeriv k (awgnKKTGap P) (z j) = 0) ∧
        iteratedDeriv (m j) (awgnKKTGap P) (z j) ≠ 0 := by
  classical
  let S := {t ∈ Icc (-A) A | awgnKKTGap P t = 0}
  have h_a := awgnKKTGap_analytic hA hPs
  obtain ⟨t, ht⟩ := awgnKKTGap_pos_somewhere hA hPs
  have h_finite : S.Finite := by
    by_contra h
    have hinf : S.Infinite := h
    obtain ⟨x, _, hx⟩ := hinf.exists_accPt_of_subset_isCompact
      isCompact_Icc (fun _ hy => hy.1)
    have h_freq : ∃ᶠ y in 𝓝[≠] x, awgnKKTGap P y = 0 :=
      (accPt_iff_frequently_nhdsNE.mp hx).mono fun _ hy => hy.2
    have hall := h_a.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ x) h_freq
    exact ht.ne' (hall (mem_univ t))
  let s := h_finite.toFinset
  let z := s.orderEmbOfFin (rfl : s.card = s.card)
  have hz : range z = S := by
    rw [Finset.range_orderEmbOfFin, Set.Finite.coe_toFinset]
  have h_f_ne : awgnKKTGap P ≠ 0 := by
    intro h_eq
    exact ht.ne' (congrFun h_eq t)
  have h_orders (j : Fin s.card) :
      ∃ m : ℕ, 1 ≤ m ∧ (∀ k < m, iteratedDeriv k (awgnKKTGap P) (z j) = 0) ∧
        iteratedDeriv m (awgnKKTGap P) (z j) ≠ 0 := by
    have h_mem : z j ∈ S := hz ▸ mem_range_self j
    have h_ne_top : analyticOrderAt (awgnKKTGap P) (z j) ≠ ⊤ := fun hh =>
      h_f_ne ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero _ (fun x => h_a x (mem_univ x))).mp hh)
    set m := (analyticOrderAt (awgnKKTGap P) (z j)).toNat
    have h_eq : analyticOrderAt (awgnKKTGap P) (z j) = m :=
      (ENat.natCast_toNat_eq_self.mpr h_ne_top).symm
    have h_der := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
      (h_a (z j) (mem_univ _))).mp h_eq
    refine ⟨m, ?_, h_der⟩
    by_contra! hm
    have hm0 : m = 0 := by omega
    exact h_der.2 (by simpa only [hm0, iteratedDeriv_zero] using h_mem.2)
  choose m hm using h_orders
  exact ⟨s.card, z, m, z.strictMono, hz, hm⟩

/-- A sufficiently small neighborhood of an AWGN contact has a nonvanishing
highest-order derivative and fits the correct interior or endpoint count. -/
theorem awgnKKTGap_contact_interval {A : ℝ} (hA : 0 < A)
    {P : ProbabilityMeasure ℝ} (hPs : (P : Measure ℝ) (Icc (-A) A)ᶜ = 0)
    {z : ℝ} (hz : z ∈ Icc (-A) A) {m : ℕ} (hm : iteratedDeriv m (awgnKKTGap P) z ≠ 0) :
    ∃ δ > 0, ∀ {l u : ℝ}, z - δ < l → u < z + δ →
      (∀ t ∈ Icc l u, iteratedDeriv m (awgnKKTGap P) t ≠ 0) ∧
      if z ∈ Ioo (-A) A then Icc l u ⊆ Ioo (-A) A else u < A ∨ -A < l := by
  have h₁ : {t | iteratedDeriv m (awgnKKTGap P) t ≠ 0} ∈ 𝓝 z :=
    (isOpen_ne_fun (awgnKKTGap_continuous_iteratedDeriv hA.le hPs m) continuous_const).mem_nhds hm
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp h₁
  have hder {δ l u : ℝ} (hδ : δ ≤ ε) (hl : z - δ < l) (hu : u < z + δ) :
      ∀ t ∈ Icc l u, iteratedDeriv m (awgnKKTGap P) t ≠ 0 := by
    intro t ht
    apply hε_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  by_cases h : z ∈ Ioo (-A) A
  · let δ := min ε (min (z + A) (A - z))
    have hδ : 0 < δ := lt_min hε (lt_min (by linarith [h.1]) (by linarith [h.2]))
    refine ⟨δ, hδ, fun {_ _} hl hu => ⟨hder (min_le_left _ _) hl hu, ?_⟩⟩
    rw [ite_eq_left h]
    have hleft : δ ≤ z + A := (min_le_right _ _).trans (min_le_left _ _)
    have hright : δ ≤ A - z := (min_le_right _ _).trans (min_le_right _ _)
    exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · let δ := min ε A
    refine ⟨δ, lt_min hε hA, fun {_ _} hl hu => ⟨hder (min_le_left _ _) hl hu, ?_⟩⟩
    rw [ite_eq_right h]
    have hb : δ ≤ A := min_le_right _ _
    by_cases hz_left : z = -A
    · left
      linarith
    · right
      have hz_right : z = A := by
        by_contra hz_right
        exact h ⟨lt_of_le_of_ne hz.1 (Ne.symm hz_left), lt_of_le_of_ne hz.2 hz_right⟩
      linarith

/-- The support of the AWGN optimizer is contained in the contact set. -/
theorem awgn_support_subset_contacts {A : ℝ} (hA : 0 ≤ A)
    {P : ProbabilityMeasure ℝ} (hPs : (P : Measure ℝ) (Icc (-A) A)ᶜ = 0)
    (hPk : ∀ t ∈ Icc (-A) A, awgnKKTGap P t ≤ 0)
    {r : ℕ} (z : Fin r → ℝ)
    (hc : ∀ t ∈ Icc (-A) A, awgnKKTGap P t = 0 ↔ t ∈ range z) :
    (P : Measure ℝ).support ⊆ range z := by
  have h_inside : ∀ᵐ t ∂(P : Measure ℝ), t ∈ Icc (-A) A := ae_iff.mpr hPs
  have h_range : ∀ᵐ t ∂(P : Measure ℝ), t ∈ range z := by
    filter_upwards [h_inside, awgnKKTGap_ae_zero hA hPs hPk] with t ht ht0
    exact (hc t ht).mp ht0
  exact Measure.support_subset_of_isClosed (Set.finite_range z).isClosed h_range

/-- If every contact has positive mass, the AWGN support is the contact set. -/
theorem awgn_support_eq_positive_contacts {A : ℝ} (hA : 0 ≤ A)
    {P : ProbabilityMeasure ℝ} (hPs : (P : Measure ℝ) (Icc (-A) A)ᶜ = 0)
    (hPk : ∀ t ∈ Icc (-A) A, awgnKKTGap P t ≤ 0)
    {r : ℕ} (z : Fin r → ℝ)
    (hc : ∀ t ∈ Icc (-A) A, awgnKKTGap P t = 0 ↔ t ∈ range z)
    (hpos : ∀ j, 0 < (P : Measure ℝ) {z j}) :
    (P : Measure ℝ).support = range z := by
  refine subset_antisymm (awgn_support_subset_contacts hA hPs hPk z hc) ?_
  rintro _ ⟨j, rfl⟩
  refine (Measure.mem_support_iff_forall (z j)).mpr fun U hU => ?_
  exact (hpos j).trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))

/-- A finite family of AWGN contacts admits pairwise disjoint intervals satisfying
the local derivative and endpoint conditions used in the transfer theorem. -/
theorem awgnKKTGap_choose_contact_intervals {A : ℝ} (hA : 0 < A)
    {P : ProbabilityMeasure ℝ} (hPs : (P : Measure ℝ) (Icc (-A) A)ᶜ = 0)
    {r : ℕ} (z : Fin r → ℝ) (m : Fin r → ℕ) (hinj : Function.Injective z)
    (hz : ∀ j, z j ∈ Icc (-A) A)
    (hm : ∀ j, iteratedDeriv (m j) (awgnKKTGap P) (z j) ≠ 0) :
    ∃ l u : Fin r → ℝ,
      (∀ j, z j ∈ Ioo (l j) (u j)) ∧
      (Pairwise fun i j => Disjoint (Ioo (l i) (u i)) (Ioo (l j) (u j))) ∧
      (∀ j, if z j ∈ Ioo (-A) A then Icc (l j) (u j) ⊆ Ioo (-A) A else u j < A ∨ -A < l j) ∧
      ∀ j, ∀ t ∈ Icc (l j) (u j), iteratedDeriv (m j) (awgnKKTGap P) t ≠ 0 := by
  obtain ⟨V, hV, hV_disj⟩ := (Set.finite_range z).t2_separation
  have h_ball (j : Fin r) : ∃ ε > 0, Metric.ball (z j) ε ⊆ V (z j) :=
    Metric.mem_nhds_iff.mp ((hV (z j)).2.mem_nhds (hV (z j)).1)
  choose ε hε hε_subset using h_ball
  choose δ hδ hδ_prop using (fun j =>
    awgnKKTGap_contact_interval hA hPs (hz j) (hm j))
  let d (j : Fin r) := min (ε j) (δ j) / 2
  let l (j : Fin r) := z j - d j
  let u (j : Fin r) := z j + d j
  have hd (j : Fin r) : 0 < d j := half_pos (lt_min (hε j) (hδ j))
  have h_local (j : Fin r) :
      (∀ t ∈ Icc (l j) (u j), iteratedDeriv (m j) (awgnKKTGap P) t ≠ 0) ∧
        if z j ∈ Ioo (-A) A then Icc (l j) (u j) ⊆ Ioo (-A) A
        else u j < A ∨ -A < l j :=
    hδ_prop j (by dsimp [l, d]; linarith [min_le_right (ε j) (δ j), hδ j])
      (by dsimp [u, d]; linarith [min_le_right (ε j) (δ j), hδ j])
  have h_sub (j : Fin r) : Ioo (l j) (u j) ⊆ V (z j) := by
    intro t ht
    apply hε_subset j
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h₁ : l j < t := ht.1
    have h₂ : t < u j := ht.2
    dsimp [l, u, d] at h₁ h₂
    have h₃ := min_le_left (ε j) (δ j)
    exact ⟨by linarith [hε j], by linarith [hε j]⟩
  refine ⟨l, u, fun j => ⟨?_, ?_⟩, ?_, fun j => (h_local j).2, fun j => (h_local j).1⟩
  · dsimp [l]; linarith [hd j]
  · dsimp [u]; linarith [hd j]
  · intro i j hij
    exact (hV_disj (mem_range_self i) (mem_range_self j) (fun h => hij (hinj h))).mono (h_sub i) (h_sub j)

/-- The contact-count conclusions also hold for arbitrary sufficiently small
neighborhoods, by sandwiching each between two open intervals. -/
theorem theorem5_part1_neighborhood_counts
    {A : ℝ} (hA : 0 < A)
    {b a : ℕ → ℝ} (hb : ∀ n, 0 < b n) (ha : ∀ n, 0 < a n)
    (hb_tend : Tendsto b atTop atTop) (ha_tend : Tendsto a atTop (𝓝 A))
    (opt : ∀ n, ShamaiOptimizer ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2))
    {P : ProbabilityMeasure ℝ} (hPs : (P : Measure ℝ) (Icc (-A) A)ᶜ = 0)
    (hPk : ∀ t ∈ Icc (-A) A, awgnKKTGap P t ≤ 0)
    {r : ℕ} (z : Fin r → ℝ) (m : Fin r → ℕ)
    (hz : ∀ j, z j ∈ Icc (-A) A)
    (hc : ∀ t ∈ Icc (-A) A, awgnKKTGap P t = 0 ↔ t ∈ range z)
    (hm : ∀ j, 1 ≤ m j)
    (h_deriv : ∀ j, iteratedDeriv (m j) (awgnKKTGap P) (z j) ≠ 0) :
    ∃ δ : Fin r → ℝ, (∀ j, 0 < δ j) ∧
      ∀ (U : Fin r → Set ℝ) (_ : ∀ j, U j ∈ 𝓝 (z j))
        (_ : ∀ j, U j ⊆ Metric.ball (z j) (δ j)),
        ∀ᶠ n in atTop,
          (∀ i : Fin (opt n).k, ∃ j,
            intensityToCentered (b n) (a n) ((opt n).pts i) ∈ U j) ∧
          (∀ j, ((Finset.univ.image
              (fun i : Fin (opt n).k => intensityToCentered (b n) (a n) ((opt n).pts i))).filter
              (fun t => t ∈ U j)).card ≤
              if z j ∈ Ioo (-A) A then m j / 2 else (m j + 1) / 2) ∧
          ∀ j, 0 < (P : Measure ℝ) {z j} → ∃ i : Fin (opt n).k,
            intensityToCentered (b n) (a n) ((opt n).pts i) ∈ U j := by
  classical
  choose ε hε hε_prop using (fun j => awgnKKTGap_contact_interval hA hPs (hz j) (h_deriv j))
  let δ (j : Fin r) := ε j / 2
  let l (j : Fin r) := z j - δ j
  let u (j : Fin r) := z j + δ j
  have hδ (j : Fin r) : 0 < δ j := half_pos (hε j)
  have hl (j : Fin r) : z j - ε j < l j := by dsimp [l, δ]; linarith [hε j]
  have hu (j : Fin r) : u j < z j + ε j := by dsimp [u, δ]; linarith [hε j]
  have hz_outer (j : Fin r) : z j ∈ Ioo (l j) (u j) := by
    exact ⟨by dsimp [l]; linarith [hδ j], by dsimp [u]; linarith [hδ j]⟩
  have hball (j : Fin r) : Metric.ball (z j) (δ j) = Ioo (l j) (u j) := by
    ext t
    rw [Metric.mem_ball, Real.dist_eq, abs_lt, mem_Ioo]
    change (-δ j < t - z j ∧ t - z j < δ j) ↔
      (z j - δ j < t ∧ t < z j + δ j)
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
  have h_outer := theorem5_part1_contact_counts hA hb ha hb_tend ha_tend opt hPs hPk
    z l u m hm hz_outer hc (fun j => (hε_prop j (hl j) (hu j)).2)
    (fun j => (hε_prop j (hl j) (hu j)).1)
  refine ⟨δ, hδ, ?_⟩
  intro U hU hU_sub
  choose η hη hη_sub using (fun j => Metric.mem_nhds_iff.mp (hU j))
  let d (j : Fin r) := min (η j) (δ j) / 2
  let lo (j : Fin r) := z j - d j
  let hi (j : Fin r) := z j + d j
  have hd (j : Fin r) : 0 < d j := half_pos (lt_min (hη j) (hδ j))
  have hz_inner (j : Fin r) : z j ∈ Ioo (lo j) (hi j) :=
    ⟨by dsimp [lo]; linarith [hd j], by dsimp [hi]; linarith [hd j]⟩
  have h_sub (j : Fin r) : Ioo (lo j) (hi j) ⊆ U j := by
    intro t ht
    apply hη_sub j
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h₁ : lo j < t := ht.1
    have h₂ : t < hi j := ht.2
    dsimp [lo, hi, d] at h₁ h₂
    have h₃ := min_le_left (η j) (δ j)
    exact ⟨by linarith [hη j], by linarith [hη j]⟩
  have hne_inner (j : Fin r) : ∀ t ∈ Icc (lo j) (hi j),
      iteratedDeriv (m j) (awgnKKTGap P) t ≠ 0 :=
    (hε_prop j
      (by dsimp [lo, d]; linarith [min_le_right (η j) (δ j), hδ j, show δ j = ε j / 2 from rfl])
      (by dsimp [hi, d]; linarith [min_le_right (η j) (δ j), hδ j, show δ j = ε j / 2 from rfl])).1
  have h_cover := centeredPrior_eventually_in_contact_intervals hA hb ha hb_tend ha_tend
    opt hPs hPk z lo hi m hm hz_inner hc hne_inner
  have hconv := centeredPrior_tendsto_awgn hA hb ha hb_tend ha_tend opt hPs hPk
  have h_lower : ∀ᶠ n in atTop, ∀ j, 0 < (P : Measure ℝ) {z j} →
      ∃ i : Fin (opt n).k, intensityToCentered (b n) (a n) ((opt n).pts i) ∈ U j := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : 0 < (P : Measure ℝ) {z j}
    · have hpos := hj.trans_le (measure_mono (singleton_subset_iff.mpr (hz_inner j)))
      filter_upwards [centeredPrior_eventually_has_atom opt hconv isOpen_Ioo hpos]
        with n ⟨i, hi', _⟩ _
      exact ⟨i, h_sub j hi'⟩
    · exact Eventually.of_forall fun _ h => (hj h).elim
  filter_upwards [h_outer, h_cover, h_lower] with n ⟨_, hcap, _⟩ hcover hlower
  refine ⟨fun i => ?_, fun j => ?_, hlower⟩
  · obtain ⟨j, hj⟩ := hcover i
    exact ⟨j, h_sub j hj⟩
  · refine le_trans (Finset.card_le_card ?_) (hcap j)
    intro t ht
    obtain ⟨ht_f, ht_U⟩ := Finset.mem_filter.mp ht
    have h_mem := hU_sub j ht_U
    rw [hball] at h_mem
    exact (mem_centeredAtomsIn_iff _).mpr
      ⟨by simpa using Finset.mem_image.mp ht_f, h_mem⟩

/-- With positive mass and regular vanishing orders at every contact, the
Gaussian support is exactly the contact set. The Poisson support eventually
has the same cardinality, and the matched atom locations and weights converge. -/
theorem theorem5_part1_regular_contact_limit
    {A : ℝ} (hA : 0 < A)
    {b a : ℕ → ℝ} (hb : ∀ n, 0 < b n) (ha : ∀ n, 0 < a n)
    (hb_tend : Tendsto b atTop atTop) (ha_tend : Tendsto a atTop (𝓝 A))
    (opt : ∀ n, ShamaiOptimizer ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2))
    {P : ProbabilityMeasure ℝ} (hPs : (P : Measure ℝ) (Icc (-A) A)ᶜ = 0)
    (hPk : ∀ t ∈ Icc (-A) A, awgnKKTGap P t ≤ 0)
    {r : ℕ} (z : Fin r → ℝ) (hinj : Function.Injective z)
    (hz : ∀ j, z j ∈ Icc (-A) A)
    (hc : ∀ t ∈ Icc (-A) A, awgnKKTGap P t = 0 ↔ t ∈ range z)
    (hregular : ∀ j, iteratedDeriv (if z j ∈ Ioo (-A) A then 2 else 1)
      (awgnKKTGap P) (z j) ≠ 0)
    (hpos : ∀ j, 0 < (P : Measure ℝ) {z j}) :
    (P : Measure ℝ).support = range z ∧
    ∃ idx : ∀ n : ℕ, Fin r → Fin (opt n).k,
      (∀ᶠ n in atTop, Function.Bijective (idx n) ∧ (opt n).k = r) ∧
      ∀ j,
        Tendsto (fun n => intensityToCentered (b n) (a n) ((opt n).pts (idx n j))) atTop (𝓝 (z j)) ∧
        Tendsto (fun n => (opt n).w.pmf (idx n j)) atTop (𝓝 (((P : Measure ℝ) {z j}).toReal)) := by
  obtain ⟨l, u, h_center, h_disj, h_small, h_deriv⟩ :=
    awgnKKTGap_choose_contact_intervals hA hPs z _ hinj hz hregular
  obtain ⟨idx, h_bij, h_limit⟩ := theorem5_part1_regular_support_convergence
    hA hb ha hb_tend ha_tend opt hPs hPk z l u h_center hc h_small h_deriv h_disj hpos
  refine ⟨awgn_support_eq_positive_contacts hA.le hPs hPk z hc hpos, idx, ?_, h_limit⟩
  filter_upwards [h_bij] with n hn
  exact ⟨hn, by simpa using (Fintype.card_congr (Equiv.ofBijective (idx n) hn)).symm⟩

run_cmd do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  for target in [
    ``centeredPrior_eventually_has_atom,
    ``support_transfer_right_endpoint_atom_cap,
    ``centeredAtomsIn_eventually_endpoint_cap,
    ``theorem5_part1_contact_counts,
    ``theorem5_part1_regular_support_convergence,
    ``awgnKKTGap_contacts,
    ``awgnKKTGap_contact_interval,
    ``awgn_support_subset_contacts,
    ``awgn_support_eq_positive_contacts,
    ``awgnKKTGap_choose_contact_intervals,
    ``theorem5_part1_neighborhood_counts,
    ``theorem5_part1_regular_contact_limit
  ] do
    let extra := (← Lean.collectAxioms target).filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{target} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
