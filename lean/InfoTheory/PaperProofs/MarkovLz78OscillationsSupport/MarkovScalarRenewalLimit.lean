import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovFirstHitLaw
import Mathlib.Analysis.Normed.Group.Tannery
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovReturnRenewalLaw
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FirstReturnMean

import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.PeriodizedReward

/-! Averaging the scalar key renewal theorem over exact positive
first hits gives the Markov renewal limit in both arithmetic regimes. -/

noncomputable section

open Filter
open scoped Topology
open Finset Filter MeasureTheory

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Averaging a scalar renewal limit along first-hit costs preserves the
limit whenever its limiting term has the same shift for each hit. The
constant nonlattice case and the common lattice phase are both instances. -/
theorem renewal_hit_average_tendsto {α : Type*} (W cost : α → ℝ)
    (hW : ∀ w, 0 ≤ W w) (hMass : HasSum W 1) (F H0 H : ℝ → ℝ)
    (hShift : ∀ w x, H0 (x - cost w) = H x)
    (hBound : ∃ C : ℝ, ∀ x, |F x - H0 x| ≤ C)
    (hLimit : Tendsto (fun x => F x - H0 x) atTop (𝓝 0)) :
    Tendsto (fun x => (∑' w, W w * F (x - cost w)) - H x) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hBound
  let G (x : ℝ) (w : α) := W w * (F (x - cost w) - H0 (x - cost w))
  have hDom (x : ℝ) (w : α) : ‖G x w‖ ≤ W w * C := by
    simp only [G, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW w)]
    exact mul_le_mul_of_nonneg_left (hC _) (hW w)
  have hT : Tendsto (fun x => ∑' w, G x w) atTop (𝓝 0) := by
    have hZ (w : α) : Tendsto (fun x => G x w) atTop (𝓝 0) := by
      have hShiftTop := tendsto_atTop_add_const_right atTop (-cost w)
        (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
      have hComp := (tendsto_const_nhds (x := W w)).mul (hLimit.comp hShiftTop)
      simpa only [G, Function.comp_def, id_eq, sub_eq_add_neg, mul_zero] using hComp
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (hMass.summable.mul_right C) hZ (Eventually.of_forall hDom)
  have hEq (x : ℝ) : (∑' w, W w * F (x - cost w)) - H x = ∑' w, G x w := by
    have hG : Summable (G x) := Summable.of_norm_bounded (hMass.summable.mul_right C) (hDom x)
    have hTerm (w : α) : W w * F (x - cost w) = G x w + W w * H x := by
      dsimp only [G]
      rw [hShift]
      ring
    calc
      _ = (∑' w, (G x w + W w * H x)) - H x := congrArg (· - H x) (tsum_congr hTerm)
      _ = _ := by
        rw [hG.tsum_add (hMass.summable.mul_right (H x)), tsum_mul_right,
          hMass.tsum_eq, one_mul, add_sub_cancel_right]
  simpa only [hEq] using hT

/-- The probability weights of the first-hit path have an ordinary real
sum equal to one. -/
theorem positiveHitInteriorWeight_hasSum {s : ℕ} (M : PosMarkov s) (i j : Fin s) :
    HasSum (fun w : ReturnInterior j => transitionPathProduct M i (w.val ++ [j])) 1 := by
  let P := positiveHitInteriorPMF M i j
  have hSum : (∑' w, P w) ≠ ⊤ := by rw [P.tsum_coe]; exact ENNReal.one_ne_top
  have h := ENNReal.hasSum_toReal hSum
  have hTotal : (∑' w, (P w).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, P.tsum_coe, ENNReal.toReal_one]
  rw [hTotal] at h
  simpa only [P, positiveHitInteriorPMF_apply_real] using h

private theorem actualScalarRenewalInput {s : ℕ} (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    (f : Fin s → ℝ → ℝ) (hf : IsExpDecayReward f) (hNonneg : ∀ j x, 0 ≤ f j x) (j : Fin s) :
    let Q := firstReturnCostPMF M j
    let μ := M.entropyRate / M.pi j
    (Dense (scalarRenewalCostGroup Q : Set ℝ) →
      Tendsto (scalarRenewalSeries Q (f j)) atTop (𝓝 ((∫ y, f j y) / μ))) ∧
    (∀ d : ℝ, 0 < d → scalarRenewalCostGroup Q = AddSubgroup.zmultiples d →
      Tendsto (fun x => scalarRenewalSeries Q (f j) x -
        (d / μ) * ∑' k : ℤ, f j (x + (k : ℝ) * d)) atTop (𝓝 0)) := by
  obtain ⟨C, c, hC, hc, hBound⟩ := hf.2
  have hSupport : ∀ y ∈ (firstReturnCostPMF M j).support, 0 < y := by
    intro y hy
    by_contra h
    exact hy (firstReturnCostPMF_apply_eq_zero_of_nonpos M j (le_of_not_gt h))
  exact hJ _ _ (div_pos M.entropyRate_pos (M.pi_pos j))
    (firstReturnCost_mean M j).1 (firstReturnCost_mean M j).2 hSupport (f j) (hf.1 j) (hNonneg j)
    ⟨C, c, hC, hc, fun x => (le_abs_self _).trans (hBound j x)⟩

private theorem expDecayReward_tendsto_zero {s : ℕ} (f : Fin s → ℝ → ℝ)
    (hf : IsExpDecayReward f) (i : Fin s) : Tendsto (f i) atTop (𝓝 0) := by
  obtain ⟨C, c, hC, hc, hBound⟩ := hf.2
  have hExp : Tendsto (fun x => Real.exp (-(c * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  have hExp' : Tendsto (fun x => C * Real.exp (-c * |x|)) atTop (𝓝 0) := by
    have h := hExp.const_mul C
    rw [mul_zero] at h
    refine h.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x hx => ?_)
    change C * Real.exp (-(c * x)) = C * Real.exp (-c * |x|)
    rw [abs_of_nonneg hx, neg_mul]
  exact squeeze_zero_norm' (Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using hBound i x) hExp'

/-- The actual nonlattice Markov renewal limit follows from the scalar
renewal theorem by averaging over the first positive hit of each state. -/
theorem markovRenewal_nonlattice_nonneg_of_scalar {s : ℕ} (M : PosMarkov s)
    (hJ : JansonScalarRenewalInput) (f : Fin s → ℝ → ℝ) (hf : IsExpDecayReward f)
    (hNonneg : ∀ j x, 0 ≤ f j x) (hnl : M.IsNonlattice) (i : Fin s) :
    Tendsto (renewalSeries M f i) atTop (𝓝 (nonlatticeRenewalLimit M f)) := by
  obtain ⟨C, c, hC, hc, hBound⟩ := hf.2
  let L (j : Fin s) := (∫ y, f j y) / (M.entropyRate / M.pi j)
  let T (j : Fin s) (x : ℝ) := ∑' w : ReturnInterior j,
    transitionPathProduct M i (w.val ++ [j]) *
      scalarRenewalSeries (firstReturnCostPMF M j) (f j)
        (x - markovWalkCost M i (w.val ++ [j]))
  have hOne (j : Fin s) : Tendsto (T j) atTop (𝓝 (L j)) := by
    let Q := firstReturnCostPMF M j
    let W (w : ReturnInterior j) := transitionPathProduct M i (w.val ++ [j])
    let cost (w : ReturnInterior j) := markovWalkCost M i (w.val ++ [j])
    let S := scalarRenewalSeries Q (f j)
    have hS : Tendsto S atTop (𝓝 (L j)) :=
      (actualScalarRenewalInput M hJ f hf hNonneg j).1 (firstReturnCostGroup_dense M j hnl)
    obtain ⟨B, hB⟩ := scalarReturnRenewal_uniform_bound M j (f j) (hf.1 j) hC hc (hBound j)
    have hW (w : ReturnInterior j) : 0 ≤ W w := by
      change 0 ≤ transitionPathProduct M i (w.val ++ [j])
      rw [← positiveHitInteriorPMF_apply_real M i j w]
      exact ENNReal.toReal_nonneg
    have hMass := positiveHitInteriorWeight_hasSum M i j
    have hL : Tendsto (fun x => S x - L j) atTop (𝓝 0) := by
      simpa only [sub_self] using hS.sub (tendsto_const_nhds (x := L j))
    have h := renewal_hit_average_tendsto W cost hW hMass S (fun _ => L j) (fun _ => L j)
      (fun _ _ => rfl)
      ⟨B + |L j|, fun x => by
        have hAbs := abs_sub_le (S x) 0 (L j)
        rw [sub_zero, zero_sub, abs_neg] at hAbs
        exact hAbs.trans (add_le_add (hB x) le_rfl)⟩ hL
    have h' := h.add (tendsto_const_nhds (x := L j))
    simpa only [W, cost, T, zero_add, sub_add_cancel] using h'
  have hSum := tendsto_finsetSum (Finset.univ : Finset (Fin s)) (fun j _ => hOne j)
  have hTotal := (expDecayReward_tendsto_zero f hf i).add hSum
  have hRewrite (x : ℝ) : renewalSeries M f i x = f i x + ∑ j, T j x :=
    renewalSeries_eq_firstHit_scalar M f hf i x
  have hL : (∑ j, L j) = nonlatticeRenewalLimit M f := by
    rw [nonlatticeRenewalLimit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [L]
    field_simp [M.entropyRate_pos.ne', (M.pi_pos j).ne']
  simpa only [← hRewrite, zero_add, hL] using hTotal

private def periodizedReturnReward (f : ℝ → ℝ) (d x : ℝ) : ℝ :=
  ∑' k : ℤ, f (x + (k : ℝ) * d)

private theorem periodizedReturnReward_add_int (f : ℝ → ℝ) (d x : ℝ) (l : ℤ) :
    periodizedReturnReward f d (x + (l : ℝ) * d) = periodizedReturnReward f d x := by
  unfold periodizedReturnReward
  rw [← Equiv.tsum_eq (Equiv.addRight l) (fun k : ℤ => f (x + (k : ℝ) * d))]
  refine tsum_congr fun k => congrArg f ?_
  change x + (l : ℝ) * d + (k : ℝ) * d = x + ((k + l : ℤ) : ℝ) * d
  push_cast
  ring

private theorem periodizedReturnReward_continuous (f : ℝ → ℝ) (hf : Continuous f) {C c d : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hd : 0 < d) (hBound : ∀ x, |f x| ≤ C * Real.exp (-c * |x|)) :
    Continuous (periodizedReturnReward f d) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let a := x - d / 2
  let g (u : ℝ) := ∑' k : ℤ, f (u + a + (k : ℝ) * d)
  have hg : ContinuousAt g (d / 2) :=
    (continuousOn_periodization_exp_decay hf hC hc hBound hd a).continuousAt
      (Icc_mem_nhds (show 0 < d / 2 by positivity) (by linarith))
  have hArg : ContinuousAt (fun y : ℝ => y - a) x := continuous_id.continuousAt.sub continuousAt_const
  have hX : x - a = d / 2 := by dsimp [a]; ring
  have hCAt : ContinuousAt (g ∘ fun y : ℝ => y - a) x := by
    have hg' : ContinuousAt g (x - a) := by rw [hX]; exact hg
    exact ContinuousAt.comp (f := fun y : ℝ => y - a) (x := x) hg' hArg
  have hEq : (g ∘ fun y : ℝ => y - a) = periodizedReturnReward f d := by
    funext y
    simp only [Function.comp_def, g, periodizedReturnReward, sub_add_cancel]
  simpa only [hEq] using hCAt

/-- The exact lattice profile is continuous, by local uniform
summability of its periodized rewards. -/
theorem latticeRenewalLimit_continuous_of_decay {s : ℕ} (M : PosMarkov s) (f : Fin s → ℝ → ℝ)
    (hf : IsExpDecayReward f) {d : ℝ} (hd : 0 < d) (i : Fin s) :
    Continuous (latticeRenewalLimit M d f i) := by
  obtain ⟨C, c, hC, hc, hBound⟩ := hf.2
  have hTerm (j : Fin s) : Continuous (fun x : ℝ => M.pi j *
      periodizedReturnReward (f j) d (x + M.potential i - M.potential j)) := by
    have hShift : Continuous (fun x : ℝ => x + M.potential i - M.potential j) :=
      (continuous_id.add continuous_const).sub continuous_const
    exact continuous_const.mul
      ((periodizedReturnReward_continuous (f j) (hf.1 j) hC hc hd (hBound j)).comp hShift)
  have hSum : Continuous (fun x : ℝ => ∑ j, M.pi j *
      periodizedReturnReward (f j) d (x + M.potential i - M.potential j)) :=
    continuous_finsetSum Finset.univ fun j _ => hTerm j
  exact continuous_const.mul hSum

/-- The actual lattice Markov renewal limit follows from the scalar
return process with the lattice shift fixed by the first-hit cost. -/
theorem markovRenewal_lattice_nonneg_of_scalar {s : ℕ} (M : PosMarkov s)
    (hJ : JansonScalarRenewalInput) (f : Fin s → ℝ → ℝ) (hf : IsExpDecayReward f)
    (hNonneg : ∀ j x, 0 ≤ f j x) {d : ℝ} (hLat : M.IsLattice d) (i : Fin s) :
    Tendsto (fun x => renewalSeries M f i x - latticeRenewalLimit M d f i x) atTop (𝓝 0) := by
  obtain ⟨C, c, hC, hc, hBound⟩ := hf.2
  let H0 (j : Fin s) (x : ℝ) :=
    (d / (M.entropyRate / M.pi j)) * periodizedReturnReward (f j) d x
  let H (j : Fin s) (x : ℝ) := H0 j (x + M.potential i - M.potential j)
  let T (j : Fin s) (x : ℝ) := ∑' w : ReturnInterior j,
    transitionPathProduct M i (w.val ++ [j]) *
      scalarRenewalSeries (firstReturnCostPMF M j) (f j)
        (x - markovWalkCost M i (w.val ++ [j]))
  have hOne (j : Fin s) : Tendsto (fun x => T j x - H j x) atTop (𝓝 0) := by
    let Q := firstReturnCostPMF M j
    let W (w : ReturnInterior j) := transitionPathProduct M i (w.val ++ [j])
    let cost (w : ReturnInterior j) := markovWalkCost M i (w.val ++ [j])
    let S := scalarRenewalSeries Q (f j)
    have hS : Tendsto (fun x => S x - H0 j x) atTop (𝓝 0) :=
      (actualScalarRenewalInput M hJ f hf hNonneg j).2 d hLat.1
        (firstReturnCostGroup_eq_lattice M j hLat)
    have hW (w : ReturnInterior j) : 0 ≤ W w := by
      change 0 ≤ transitionPathProduct M i (w.val ++ [j])
      rw [← positiveHitInteriorPMF_apply_real M i j w]
      exact ENNReal.toReal_nonneg
    have hMass := positiveHitInteriorWeight_hasSum M i j
    obtain ⟨B, hB⟩ := scalarReturnRenewal_uniform_bound M j (f j) (hf.1 j) hC hc (hBound j)
    have hH0 (x : ℝ) : |H0 j x| ≤ B := by
      let seq (n : ℕ) := x + (n : ℝ) * d
      have ht : Tendsto seq atTop atTop :=
        tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hLat.1)
      have hLimit := (hS.comp ht).add (tendsto_const_nhds (x := H0 j x))
      rw [zero_add] at hLimit
      have hSeq (n : ℕ) : H0 j (seq n) = H0 j x := by
        have hEq := periodizedReturnReward_add_int (f j) d x (n : ℤ)
        simp only [Int.cast_natCast] at hEq
        simp only [H0, seq, hEq]
      have hSL : Tendsto (fun n => S (seq n)) atTop (𝓝 (H0 j x)) := by
        simpa only [Function.comp_def, Pi.add_apply, hSeq, sub_add_cancel] using hLimit
      exact le_of_tendsto hSL.abs (Eventually.of_forall fun n => hB (seq n))
    have hShift (w : ReturnInterior j) (x : ℝ) : H0 j (x - cost w) = H j x := by
      obtain ⟨l, hl⟩ := markovWalkCost_lattice_potential M hLat i (w.val ++ [j])
      have hEnd : (w.val ++ [j]).getLastD i = j := List.getLastD_concat
      rw [hEnd] at hl
      have hArg : x - cost w = x + M.potential i - M.potential j + ((-l : ℤ) : ℝ) * d := by
        simp only [cost, hl, Int.cast_neg]
        ring
      rw [hArg]
      simp only [H0, H, periodizedReturnReward_add_int]
    have hRemainder : ∃ K : ℝ, ∀ x, |S x - H0 j x| ≤ K := by
      refine ⟨B + B, fun x => ?_⟩
      have hAbs := abs_sub_le (S x) 0 (H0 j x)
      rw [sub_zero, zero_sub, abs_neg] at hAbs
      exact hAbs.trans (add_le_add (hB x) (hH0 x))
    exact renewal_hit_average_tendsto W cost hW hMass S (H0 j) (H j) hShift hRemainder hS
  have hSum := tendsto_finsetSum (Finset.univ : Finset (Fin s)) (fun j _ => hOne j)
  have hTotal := (expDecayReward_tendsto_zero f hf i).add hSum
  simp only [Finset.sum_const_zero, add_zero] at hTotal
  refine hTotal.congr fun x => ?_
  have hH : (∑ j, H j x) = latticeRenewalLimit M d f i x := by
    rw [latticeRenewalLimit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [H, H0, periodizedReturnReward]
    field_simp [M.entropyRate_pos.ne', (M.pi_pos j).ne']
  rw [Finset.sum_sub_distrib, hH, renewalSeries_eq_firstHit_scalar M f hf i x]
  dsimp only [T]
  ring

private theorem markovRenewalSeries_sub {s : ℕ} (M : PosMarkov s)
    (f g : Fin s → ℝ → ℝ) (hf : IsExpDecayReward f) (hg : IsExpDecayReward g) (i : Fin s) (x : ℝ) :
    renewalSeries M (fun j y => f j y - g j y) i x = renewalSeries M f i x - renewalSeries M g i x := by
  have hIter (n : ℕ) (j : Fin s) (y : ℝ) :
      (renewalOp M)^[n] (fun a z => f a z - g a z) j y =
        (renewalOp M)^[n] f j y - (renewalOp M)^[n] g j y := by
    induction n generalizing j y with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply', renewalOp, ih, mul_sub, Finset.sum_sub_distrib]
  obtain ⟨Cf, cf, hCf, hcf, hF⟩ := hf.2
  obtain ⟨Cg, cg, hCg, hcg, hG⟩ := hg.2
  have hfs : Summable (fun n => (renewalOp M)^[n] f i x) := Summable.of_norm
    (by simpa only [Real.norm_eq_abs] using (markovRenewal_abs_series_bound M f i x hCf hcf hF).1)
  have hgs : Summable (fun n => (renewalOp M)^[n] g i x) := Summable.of_norm
    (by simpa only [Real.norm_eq_abs] using (markovRenewal_abs_series_bound M g i x hCg hcg hG).1)
  simp only [renewalSeries, hIter, hfs.tsum_sub hgs]

private theorem summable_periodization_at (f : ℝ → ℝ) {C c d : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hd : 0 < d)
    (hBound : ∀ x, |f x| ≤ C * Real.exp (-c * |x|)) (x : ℝ) :
    Summable (fun k : ℤ => f (x + (k : ℝ) * d)) := by
  let A := C * Real.exp (c * |x|)
  have hcd : -c * d < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hd
  have hGeom : Summable (fun l : ℤ => Real.exp (|((l : ℝ))| * (-c * d))) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine (Real.summable_exp_nat_mul_iff.mpr hcd).congr fun n => ?_
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    · refine (Real.summable_exp_nat_mul_iff.mpr hcd).congr fun n => ?_
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  refine Summable.of_norm_bounded (hGeom.mul_left A) fun k => ?_
  rw [Real.norm_eq_abs]
  refine (hBound _).trans ?_
  dsimp only [A]
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
  have hTri := abs_sub_le (x + (k : ℝ) * d) 0 x
  have hEq : x + (k : ℝ) * d - x = (k : ℝ) * d := by ring
  rw [sub_zero, zero_sub, abs_neg, hEq, abs_mul, abs_of_pos hd] at hTri
  have h := mul_le_mul_of_nonneg_left hTri hc.le
  linarith

private theorem nonlatticeRenewalLimit_sub {s : ℕ} (M : PosMarkov s)
    (f g : Fin s → ℝ → ℝ) (hf : IsExpDecayReward f) (hg : IsExpDecayReward g) :
    nonlatticeRenewalLimit M (fun j x => f j x - g j x) =
      nonlatticeRenewalLimit M f - nonlatticeRenewalLimit M g := by
  obtain ⟨_, _, _, hcf, hF⟩ := hf.2
  obtain ⟨_, _, _, hcg, hG⟩ := hg.2
  simp_rw [nonlatticeRenewalLimit, integral_sub (integrable_exp_decay (hf.1 _) hcf (hF _))
    (integrable_exp_decay (hg.1 _) hcg (hG _)), mul_sub, Finset.sum_sub_distrib]
  rw [mul_sub]

private theorem latticeRenewalLimit_sub {s : ℕ} (M : PosMarkov s)
    (f g : Fin s → ℝ → ℝ) (hf : IsExpDecayReward f) (hg : IsExpDecayReward g)
    {d : ℝ} (hd : 0 < d) (i : Fin s) (x : ℝ) :
    latticeRenewalLimit M d (fun j y => f j y - g j y) i x =
      latticeRenewalLimit M d f i x - latticeRenewalLimit M d g i x := by
  obtain ⟨Cf, cf, hCf, hcf, hF⟩ := hf.2
  obtain ⟨Cg, cg, hCg, hcg, hG⟩ := hg.2
  have hSum (j : Fin s) :
      (∑' k : ℤ, (f j (x + M.potential i - M.potential j + (k : ℝ) * d) -
        g j (x + M.potential i - M.potential j + (k : ℝ) * d))) =
        (∑' k : ℤ, f j (x + M.potential i - M.potential j + (k : ℝ) * d)) -
        (∑' k : ℤ, g j (x + M.potential i - M.potential j + (k : ℝ) * d)) :=
    (summable_periodization_at (f j) hCf hcf hd (hF j) _).tsum_sub
      (summable_periodization_at (g j) hCg hcg hd (hG j) _)
  simp_rw [latticeRenewalLimit, hSum, mul_sub, Finset.sum_sub_distrib]
  rw [mul_sub]

/-- The only cited analytic input needed for the Markov renewal
statement is the scalar key renewal theorem. -/
theorem markovRenewalInput_of_scalar (hJ : JansonScalarRenewalInput) : JansonRenewalInput := by
  intro s M f hf
  let pos (j : Fin s) (x : ℝ) := max (f j x) 0
  let neg (j : Fin s) (x : ℝ) := max (-f j x) 0
  have hDecomp : f = fun j x => pos j x - neg j x := by
    funext j x
    dsimp only [pos, neg]
    by_cases hx : 0 ≤ f j x
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · have h := le_of_not_ge hx
      simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have hPos (j : Fin s) (x : ℝ) : 0 ≤ pos j x := le_max_right _ _
  have hNeg (j : Fin s) (x : ℝ) : 0 ≤ neg j x := le_max_right _ _
  obtain ⟨C, c, hC, hc, hBound⟩ := hf.2
  have hFpos : IsExpDecayReward pos := by
    refine ⟨fun j => (hf.1 j).max continuous_const, C, c, hC, hc, fun j x => ?_⟩
    rw [abs_of_nonneg (hPos j x)]
    exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hBound j x)
  have hFneg : IsExpDecayReward neg := by
    refine ⟨fun j => (hf.1 j).neg.max continuous_const, C, c, hC, hc, fun j x => ?_⟩
    rw [abs_of_nonneg (hNeg j x)]
    exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (hBound j x)
  have hSeries (i : Fin s) (x : ℝ) :
      renewalSeries M f i x = renewalSeries M pos i x - renewalSeries M neg i x := by
    conv_lhs => rw [hDecomp]
    exact markovRenewalSeries_sub M pos neg hFpos hFneg i x
  constructor
  · intro hnl i
    have h := (markovRenewal_nonlattice_nonneg_of_scalar M hJ pos hFpos hPos hnl i).sub
      (markovRenewal_nonlattice_nonneg_of_scalar M hJ neg hFneg hNeg hnl i)
    have hLim : nonlatticeRenewalLimit M f =
        nonlatticeRenewalLimit M pos - nonlatticeRenewalLimit M neg := by
      conv_lhs => rw [hDecomp]
      exact nonlatticeRenewalLimit_sub M pos neg hFpos hFneg
    simpa only [← hLim, ← hSeries] using h
  · intro d hLat
    refine ⟨latticeRenewalLimit_continuous_of_decay M f hf hLat.1, fun i => ?_⟩
    have h := (markovRenewal_lattice_nonneg_of_scalar M hJ pos hFpos hPos hLat i).sub
      (markovRenewal_lattice_nonneg_of_scalar M hJ neg hFneg hNeg hLat i)
    rw [sub_self] at h
    refine h.congr fun x => ?_
    have hLim : latticeRenewalLimit M d f i x =
        latticeRenewalLimit M d pos i x - latticeRenewalLimit M d neg i x := by
      conv_lhs => rw [hDecomp]
      exact latticeRenewalLimit_sub M pos neg hFpos hFneg hLat.1 i x
    rw [hLim, hSeries]
    ring

end InfoTheory.PaperProofs.MarkovLz78Oscillations
