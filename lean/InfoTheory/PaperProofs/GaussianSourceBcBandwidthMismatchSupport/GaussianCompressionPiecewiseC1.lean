import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianSubsolutionSlope
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianGronwallAbsoluteContinuity

/-! Piecewise C¹ subsolutions have the integrating-factor proof's FTC data. -/

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- A finite partition into closed intervals on each of which the
restriction of the same real function is continuously differentiable. -/
inductive CompressionPiecewiseC1 (u : ℝ → ℝ) : ℝ → ℝ → Finset ℝ → Prop
  | single {a b : ℝ} (h : a ≤ b) (hC1 : ContDiffOn ℝ 1 u (Icc a b)) :
      CompressionPiecewiseC1 u a b ∅
  | adjacent {a m b : ℝ} {left right : Finset ℝ} (h₁ : CompressionPiecewiseC1 u a m left)
      (h₂ : CompressionPiecewiseC1 u m b right) :
      CompressionPiecewiseC1 u a b (insert m (left ∪ right))

private theorem lipschitzOnWith_adjacent {u : ℝ → ℝ} {a m b : ℝ} {L R : ℝ≥0}
    (ha : a ≤ m) (hb : m ≤ b) (hL : LipschitzOnWith L u (Icc a m))
    (hR : LipschitzOnWith R u (Icc m b)) : LipschitzOnWith (max L R) u (Icc a b) := by
  have hL' : LipschitzOnWith (max L R) u (Icc a m) := hL.weaken (le_max_left _ _)
  have hR' : LipschitzOnWith (max L R) u (Icc m b) := hR.weaken (le_max_right _ _)
  have hOrdered (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      dist (u x) (u y) ≤ (max L R : ℝ≥0) * dist x y := by
    by_cases hy' : y ≤ m
    · exact hL'.dist_le_mul x ⟨hx.1, hxy.trans hy'⟩ y ⟨hy.1, hy'⟩
    by_cases hx' : m ≤ x
    · exact hR'.dist_le_mul x ⟨hx', hx.2⟩ y ⟨hx'.trans hxy, hy.2⟩
    have hx'm : x ≤ m := (lt_of_not_ge hx').le
    have hym : m ≤ y := (lt_of_not_ge hy').le
    have hDist : dist x m + dist m y = dist x y := by
      simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx'm),
        abs_of_nonpos (sub_nonpos.mpr hym), abs_of_nonpos (sub_nonpos.mpr hxy)]
      ring
    calc
      _ ≤ dist (u x) (u m) + dist (u m) (u y) := dist_triangle _ _ _
      _ ≤ (max L R : ℝ≥0) * dist x m + (max L R : ℝ≥0) * dist m y :=
        add_le_add (hL'.dist_le_mul x ⟨hx.1, hx'm⟩ m ⟨ha, le_rfl⟩)
          (hR'.dist_le_mul m ⟨le_rfl, hb⟩ y ⟨hym, hy.2⟩)
      _ = _ := by rw [← mul_add, hDist]
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact hOrdered x y hx hy hxy
  · simpa only [dist_comm] using hOrdered y x hy hx hyx

theorem CompressionPiecewiseC1.interval_data {u : ℝ → ℝ} {a b : ℝ} {knots : Finset ℝ}
    (h : CompressionPiecewiseC1 u a b knots) :
    a ≤ b ∧ (∃ K, LipschitzOnWith K u (Icc a b)) ∧
    ∀ s ∈ Ioo a b, s ∉ knots → DifferentiableAt ℝ u s := by
  induction h with
  | single hab hC1 =>
      refine ⟨hab, hC1.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc, ?_⟩
      intro s hs _
      exact (hC1.contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt (by norm_num)
  | @adjacent a m b left right _ _ hL hR =>
      obtain ⟨ha, ⟨L, hLlip⟩, hLd⟩ := hL
      obtain ⟨hb, ⟨R, hRlip⟩, hRd⟩ := hR
      refine ⟨ha.trans hb, ⟨max L R, lipschitzOnWith_adjacent ha hb hLlip hRlip⟩, ?_⟩
      intro s hs hknots
      have hsm : s ≠ m := fun h => hknots (Finset.mem_insert.mpr (Or.inl h))
      have hsl : s ∉ left := fun h => hknots (Finset.mem_insert.mpr (Or.inr (Finset.mem_union_left _ h)))
      have hsr : s ∉ right := fun h => hknots (Finset.mem_insert.mpr (Or.inr (Finset.mem_union_right _ h)))
      rcases lt_or_gt_of_ne hsm with hsm | hms
      · exact hLd s ⟨hs.1, hsm⟩ hsl
      · exact hRd s ⟨hms, hs.2⟩ hsr

/-- The literal piecewise-C¹ and one-sided slope hypotheses supply
the admissible path used in the operational compression theorem. -/
theorem exists_admissibleSubsolution_of_piecewiseC1 {b c d1 D1 w slope : ℝ} {u : ℝ → ℝ}
    {knots : Finset ℝ} (hc : c < 1) (hw : 0 < w)
    (hC1 : CompressionPiecewiseC1 u 0 w knots) (h0 : u 0 = 1)
    (hRange : ∀ s ∈ Icc 0 w, u s ≤ 1)
    (hAbove : ∀ s ∈ Ioc 0 w, dFn b c s < u s)
    (hDeriv : HasDerivWithinAt u slope (Icc 0 w) 0) (hSlope : -(b * c) < slope)
    (hSub : ∀ s ∈ Ioo 0 w, s ∉ knots → deriv u s ≤ -(Psi0 b c d1 D1 s (u s) / (1 + s))) :
    ∃ sub : AdmissibleSubsolution b c d1 D1 w, sub.u = u := by
  obtain ⟨_, ⟨K, hL⟩, hDiff⟩ := hC1.interval_data
  have hCont := hL.continuousOn
  have hAc : AbsolutelyContinuousOnInterval u 0 w := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
    simpa only [uIcc_of_le hw.le] using hL
  have hSep := compressionSubsolution_linearlySeparated hc hw hCont h0 hAbove hDeriv hSlope
  refine ⟨{ u := u
            u_cont := hCont
            u_zero := h0
            u_gt_d := hAbove
            u_le_one := hRange
            sep_linear := hSep
            knots := knots
            u_diff := hDiff
            u_subsol := hSub
            u_ftc := ?_
            u_deriv_int := (intervalIntegrable_iff_integrableOn_Ioc_of_le hw.le).mp
              hAc.intervalIntegrable_deriv }, rfl⟩
  intro a b ha hab hb
  have h := (hAc.mono (by
    rw [uIcc_of_le hab, uIcc_of_le hw.le]
    exact Icc_subset_Icc ha hb)).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hab] at h
  exact h.symm

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
