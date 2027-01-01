module

public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- A half-net of the unit sphere with at most `5 ^ dim` points. -/
theorem exists_half_sphere_net (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ s : Finset E, s.card ≤ 5 ^ Module.finrank ℝ E ∧
      (∀ v ∈ s, ‖v‖ = 1) ∧ ∀ u : E, ‖u‖ = 1 → ∃ v ∈ s, ‖u - v‖ ≤ 1 / 2 := by
  classical
  let S := sphere (0 : E) 1
  let r : ℝ≥0 := 1 / 4
  have hr : r ≠ 0 := by norm_num [r]
  obtain ⟨C, _, hC, hcover⟩ := exists_finite_isCover_of_isCompact hr (isCompact_sphere (0 : E) 1)
  have hpack : packingNumber (2 * r) S ≠ ⊤ := by
    have h := (packingNumber_two_mul_le_externalCoveringNumber r S).trans
      hcover.externalCoveringNumber_le_encard
    exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hC) h
  let N := maximalSeparatedSet (2 * r) S
  have hN : N.Finite := Set.encard_ne_top_iff.mp
    (by rw [show N = maximalSeparatedSet (2 * r) S from rfl, encard_maximalSeparatedSet hpack]; exact hpack)
  let s := hN.toFinset
  have hs (x : E) : x ∈ s ↔ x ∈ N := Set.Finite.mem_toFinset _
  have hunit (x : E) (hx : x ∈ s) : ‖x‖ = 1 := by
    simpa [S, mem_sphere, dist_zero_right] using
      (maximalSeparatedSet_subset (ε := 2 * r) (A := S) ((hs x).mp hx))
  refine ⟨s, ?_, hunit, ?_⟩
  · let f : E ↪ E :=
      ⟨fun x => (2 : ℝ) • x, fun x y h => smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0) h⟩
    rw [← Finset.card_map f]
    apply Besicovitch.card_le_of_separated
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
      change ‖(2 : ℝ) • v‖ ≤ 2
      simp [norm_smul, hunit v hv]
    · intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
      have H := isSeparated_maximalSeparatedSet (ε := 2 * r) (A := S)
        ((hs u).mp hu) ((hs v).mp hv) (fun h => hxy (congrArg f h))
      have hdist : (1 : ℝ) / 2 < ‖u - v‖ := by
        have H' := (ENNReal.ofReal_lt_ofReal_iff (show 0 < dist u v from
          dist_pos.mpr (fun h => hxy (congrArg f h)))).mp
          (show ENNReal.ofReal (1 / 2) < ENNReal.ofReal (dist u v) from by
            rw [← edist_dist]
            convert H using 1
            norm_num [r, ENNReal.ofReal_ofNat, ENNReal.ofReal_div_of_pos])
        simpa [dist_eq_norm] using H'
      change 1 ≤ ‖(2 : ℝ) • u - (2 : ℝ) • v‖
      rw [← smul_sub, norm_smul]
      norm_num
      linarith
  · intro u hu
    have huS : u ∈ S := by simpa [S, mem_sphere, dist_zero_right] using hu
    have hball := (isCover_maximalSeparatedSet hpack).subset_iUnion_closedBall huS
    simp only [Set.mem_iUnion, mem_closedBall, dist_eq_norm] at hball
    obtain ⟨v, hv, hdist⟩ := hball
    refine ⟨v, (hs v).mpr hv, ?_⟩
    convert hdist using 1
    norm_num [r]

/-- The operator norm is at most twice the largest image norm on a half-net. -/
theorem opNorm_le_twice_of_half_net {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) {s : Finset E} {t : ℝ} (ht : 0 ≤ t)
    (hnet : ∀ u : E, ‖u‖ = 1 → ∃ v ∈ s, ‖u - v‖ ≤ 1 / 2)
    (hsmall : ∀ v ∈ s, ‖A v‖ ≤ t) : ‖A‖ ≤ 2 * t := by
  have H : ‖A‖ ≤ t + ‖A‖ / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro u hu
    obtain ⟨v, hv, hdist⟩ := hnet u hu
    calc
      ‖A u‖ = ‖A v + A (u - v)‖ := by rw [map_sub, add_comm (A v), sub_add_cancel]
      _ ≤ ‖A v‖ + ‖A (u - v)‖ := norm_add_le _ _
      _ ≤ t + ‖A‖ * ‖u - v‖ := add_le_add (hsmall v hv) (A.le_opNorm _)
      _ ≤ t + ‖A‖ / 2 := by
        rw [div_eq_mul_inv]
        gcongr
        simpa [one_div] using hdist
  linarith

/-- Arithmetic for the half-net union bound at the chi-square threshold `9n`. -/
theorem half_net_chiSq_union_base (n : ℕ) :
    (5 : ℝ) ^ n * Real.exp (-((n : ℝ) / 2) * (8 - Real.log 9)) ≤
      Real.exp (-(6 / 5) * n) := by
  have hlog : Real.log 5 + Real.log 9 / 2 ≤ 14 / 5 := by
    have h15 : (15 : ℝ) ≤ Real.exp (14 / 5) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
      norm_num [Finset.sum_range_succ]
    calc
      Real.log 5 + Real.log 9 / 2 = Real.log 15 := by
        rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow,
          show (15 : ℝ) = 5 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        push_cast
        ring
      _ ≤ 14 / 5 := (Real.log_le_iff_le_exp (by norm_num)).mpr h15
  have h5 : (5 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 5) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h5, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity)
    (sub_nonneg.mpr hlog)]

/-- Turn pointwise chi-square laws into the operator-norm tail using the half-net. -/
theorem opNorm_tail_of_chiSq_directions {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure Ω)
    (A : Ω → E →L[ℝ] F) {d β : ℕ}
    (h_dim : Module.finrank ℝ E = β * d)
    (htail_dir : ∀ v, ‖v‖ = 1 →
      μ {ω | (1 + 8 : ℝ) * (β * d : ℕ) ≤ (β : ℝ) * ‖A ω v‖ ^ 2} ≤
        ENNReal.ofReal (Real.exp (-((β * d : ℕ) / 2 : ℝ) * (8 - Real.log 9)))) :
    μ {ω | 6 * Real.sqrt d < ‖A ω‖} ≤ ENNReal.ofReal (Real.exp (-(6 / 5) * (β * d : ℕ))) := by
  classical
  obtain ⟨s, hs, hunit, hnet⟩ := exists_half_sphere_net E
  let bad : E → Set Ω := fun v => {ω | 3 * Real.sqrt d < ‖A ω v‖}
  have hcover : {ω | 6 * Real.sqrt d < ‖A ω‖} ⊆ ⋃ v ∈ s, bad v := by
    intro ω hω
    by_contra H
    simp only [Set.mem_iUnion, bad, Set.mem_ofPred_eq, not_exists, not_lt] at H
    have hb := opNorm_le_twice_of_half_net (A ω) (by positivity) hnet H
    change 6 * Real.sqrt d < ‖A ω‖ at hω
    linarith
  let c : ℝ := Real.exp (-((β * d : ℕ) / 2 : ℝ) * (8 - Real.log 9))
  have htail (v : E) (hv : v ∈ s) : μ (bad v) ≤ ENNReal.ofReal c := by
    let f := fun ω => (β : ℝ) * ‖A ω v‖ ^ 2
    have hsub : bad v ⊆ f ⁻¹' Ici ((1 + 8 : ℝ) * (β * d : ℕ)) := by
      intro ω hω
      have hsqrt := Real.sq_sqrt (show (0 : ℝ) ≤ d by positivity)
      have hω' : 3 * Real.sqrt d < ‖A ω v‖ := hω
      have hge : 9 * (d : ℝ) ≤ ‖A ω v‖ ^ 2 := by
        have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * Real.sqrt (d : ℝ)) hω'.le 2
        nlinarith
      simp only [f, Set.mem_preimage, Set.mem_Ici, Nat.cast_mul]
      nlinarith [mul_le_mul_of_nonneg_left hge (show (0 : ℝ) ≤ β by positivity)]
    exact (measure_mono hsub).trans (htail_dir v (hunit v hv))
  calc
    _ ≤ ∑ v ∈ s, μ (bad v) := (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ v ∈ s, ENNReal.ofReal c := Finset.sum_le_sum htail
    _ ≤ ENNReal.ofReal ((5 : ℝ) ^ (β * d) * c) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
      gcongr
      rw [h_dim] at hs
      exact_mod_cast hs
    _ ≤ _ := ENNReal.ofReal_le_ofReal (half_net_chiSq_union_base (β * d))

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
