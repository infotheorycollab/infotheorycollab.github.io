import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-! A quarter-net of the unit sphere with at most `9^s` points, and the reduction
of a quadratic form to its values on the net. -/

open MeasureTheory Finset Metric
open scoped ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

variable {ι : Type*} [Fintype ι]

/-- Volume packing: a `1/4`-separated finite subset of the unit sphere has at most `9^s` points. -/
theorem separated_card_le (N : Finset (EuclideanSpace ℝ ι)) (hN : ∀ x ∈ N, ‖x‖ = 1)
    (hs : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → 1/4 < dist x y) : N.card ≤ 9 ^ Fintype.card ι := by
  let μ : Measure (EuclideanSpace ℝ ι) := volume
  have hd : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  have hball (x : EuclideanSpace ℝ ι) (r : ℝ) (hr : 0 < r) :
      μ (ball x r) = ENNReal.ofReal (r ^ Fintype.card ι) * μ (ball 0 1) := by
    have h := Measure.addHaar_ball_mul_of_pos μ x hr 1
    rwa [mul_one, hd] at h
  have h0 : μ (ball (0 : EuclideanSpace ℝ ι) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have ht : μ (ball (0 : EuclideanSpace ℝ ι) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hdisj : (N : Set (EuclideanSpace ℝ ι)).PairwiseDisjoint fun x => ball x (1/8 : ℝ) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    linarith [hs x hx y hy hxy]
  have hsub : (⋃ x ∈ N, ball x (1/8 : ℝ)) ⊆ ball (0 : EuclideanSpace ℝ ι) (9/8) := by
    intro z hz
    simp only [Set.mem_iUnion, exists_prop] at hz
    obtain ⟨x, hx, hzx⟩ := hz
    rw [mem_ball] at hzx ⊢
    have h1 : dist x 0 = 1 := by rw [dist_zero_right]; exact hN x hx
    linarith [dist_triangle z x 0]
  have hle := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdisj fun x _ => measurableSet_ball] at hle
  simp_rw [hball _ (1/8) (by norm_num), hball 0 (9/8) (by norm_num)] at hle
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, ENNReal.mul_le_mul_iff_left h0 ht] at hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have h3 : (N.card : ℝ) * (1/8)^Fintype.card ι ≤ 9^Fintype.card ι * (1/8)^Fintype.card ι := by
    rw [← mul_pow]
    norm_num at hle ⊢
    exact hle
  exact_mod_cast le_of_mul_le_mul_right h3 (by positivity)

/-- A `1/4`-net of the unit sphere of cardinality at most `9^s`. -/
theorem exists_quarter_net (ι : Type*) [Fintype ι] :
    ∃ N : Finset (EuclideanSpace ℝ ι), N.card ≤ 9 ^ Fintype.card ι ∧
      (∀ x ∈ N, ‖x‖ = 1) ∧ ∀ u : EuclideanSpace ℝ ι, ‖u‖ = 1 → ∃ v ∈ N, ‖u - v‖ ≤ 1/4 := by
  classical
  let P : ℕ → Prop := fun m => ∃ N : Finset (EuclideanSpace ℝ ι), N.card = m ∧
    (∀ x ∈ N, ‖x‖ = 1) ∧ ∀ x ∈ N, ∀ y ∈ N, x ≠ y → 1/4 < dist x y
  have hP0 : P 0 := ⟨∅, by simp⟩
  have hbd : ∀ m, P m → m ≤ 9 ^ Fintype.card ι := by
    rintro m ⟨N, rfl, h1, h2⟩
    exact separated_card_le N h1 h2
  obtain ⟨N, hc, h1, h2⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (9 ^ Fintype.card ι)) hP0
  refine ⟨N, separated_card_le N h1 h2, h1, ?_⟩
  intro u hu
  by_contra! hno
  have huN : u ∉ N := fun h => by
    have := hno u h
    norm_num at this
  have hP : P (N.card + 1) := by
    refine ⟨insert u N, card_insert_of_notMem huN, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hu
      · exact h1 x hx
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with hx' | hx' <;> rcases mem_insert.mp hy with hy' | hy'
      · exact (hxy (hx'.trans hy'.symm)).elim
      · rw [hx', dist_eq_norm]; exact hno y hy'
      · rw [hy', dist_comm, dist_eq_norm]; exact hno x hx'
      · exact h2 x hx' y hy' hxy
  have hle := Nat.le_findGreatest (hbd _ hP) hP
  omega

/-- A bounded symmetric bilinear form is controlled by its quadratic values on a quarter-net. -/
theorem bilinear_le_of_net (B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (hB : ∀ u v, B u v = B v u) {N : Finset (EuclideanSpace ℝ ι)}
    (hcov : ∀ u : EuclideanSpace ℝ ι, ‖u‖ = 1 → ∃ v ∈ N, ‖u - v‖ ≤ 1/4)
    (hN : ∀ v ∈ N, ‖v‖ = 1) {τ : ℝ} (hτ : 0 ≤ τ) (h : ∀ v ∈ N, |B v v| ≤ τ) :
    ∀ u v, |B u v| ≤ 2 * τ * ‖u‖ * ‖v‖ := by
  let Q : ℝ := sSup ((fun u => |B u u|) '' Metric.sphere (0 : EuclideanSpace ℝ ι) 1)
  have hbdd : BddAbove ((fun u => |B u u|) '' Metric.sphere (0 : EuclideanSpace ℝ ι) 1) := by
    refine ⟨‖B‖, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hu
    have := B.le_opNorm₂ u u
    simpa [hu] using this
  have hQ (u : EuclideanSpace ℝ ι) (hu : ‖u‖ = 1) : |B u u| ≤ Q :=
    le_csSup hbdd ⟨u, by simpa using hu, rfl⟩
  have hquad (Q' : ℝ) (hQ' : ∀ u : EuclideanSpace ℝ ι, ‖u‖ = 1 → |B u u| ≤ Q')
      (u : EuclideanSpace ℝ ι) : |B u u| ≤ Q' * ‖u‖^2 := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · have hp : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have h1 := hQ' (‖u‖⁻¹ • u) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne'])
      rw [map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖u‖⁻¹ * ‖u‖⁻¹)] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖u‖)
      have h3 : ‖u‖⁻¹ * ‖u‖⁻¹ * |B u u| * ‖u‖^2 = |B u u| := by field_simp
      rwa [h3] at h2
  -- polarization for a symmetric form
  have hpol (Q' : ℝ) (hQ0 : 0 ≤ Q') (hQ' : ∀ u : EuclideanSpace ℝ ι, ‖u‖ = 1 → |B u u| ≤ Q')
      (u v : EuclideanSpace ℝ ι) : |B u v| ≤ Q' * ‖u‖ * ‖v‖ := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hup : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hunit (u v : EuclideanSpace ℝ ι) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : |B u v| ≤ Q' := by
      have e : 4 * B u v = B (u+v) (u+v) - B (u-v) (u-v) := by
        simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
        rw [hB v u]; ring
      have p1 := hquad Q' hQ' (u+v)
      have p2 := hquad Q' hQ' (u-v)
      have p3 : ‖u+v‖^2 + ‖u-v‖^2 = 4 := by
        have := parallelogram_law_with_norm ℝ u v
        rw [hu, hv] at this
        nlinarith
      have p4 : |4 * B u v| ≤ 4 * Q' := by
        rw [e]
        calc _ ≤ |B (u+v) (u+v)| + |B (u-v) (u-v)| := abs_sub _ _
          _ ≤ Q' * ‖u+v‖^2 + Q' * ‖u-v‖^2 := add_le_add p1 p2
          _ = 4 * Q' := by rw [← mul_add, p3]; ring
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)] at p4
      linarith
    have h1 := hunit (‖u‖⁻¹ • u) (‖v‖⁻¹ • v)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hup.ne'])
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvp.ne'])
    rw [map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v‖⁻¹ * ‖u‖⁻¹)] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ‖u‖ * ‖v‖)
    have h3 : ‖v‖⁻¹ * ‖u‖⁻¹ * |B u v| * (‖u‖ * ‖v‖) = |B u v| := by field_simp
    rw [h3, ← mul_assoc] at h2
    exact h2
  have hQ2 : ∀ u : EuclideanSpace ℝ ι, ‖u‖ = 1 → |B u u| ≤ 2 * τ := by
    intro u hu
    have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ u hu)
    have hstep (w : EuclideanSpace ℝ ι) (hw : ‖w‖ = 1) : |B w w| ≤ Q/2 + τ := by
      obtain ⟨v, hv, hd⟩ := hcov w hw
      have e : B w w = B (w-v) (w+v) + B v v := by
        simp only [map_add, map_sub, ContinuousLinearMap.sub_apply]
        rw [hB w v]; ring
      have p1 := hpol Q hQ0 hQ (w-v) (w+v)
      have p2 : ‖w+v‖ ≤ 2 := (norm_add_le _ _).trans (by rw [hw, hN v hv]; norm_num)
      have p3 : Q * ‖w-v‖ * ‖w+v‖ ≤ Q * (1/4) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hd hQ0) p2 (norm_nonneg _) (by positivity)
      rw [e]
      calc _ ≤ |B (w-v) (w+v)| + |B v v| := abs_add_le _ _
        _ ≤ _ := by linarith [h v hv]
    have hQle : Q ≤ Q/2 + τ := by
      have hne : ((fun u => |B u u|) '' Metric.sphere (0 : EuclideanSpace ℝ ι) 1).Nonempty :=
        ⟨|B u u|, u, by simpa using hu, rfl⟩
      apply csSup_le hne
      rintro _ ⟨w, hw, rfl⟩
      exact hstep w (by simpa using hw)
    linarith [hQ u hu]
  exact hpol (2*τ) (by positivity) hQ2

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
