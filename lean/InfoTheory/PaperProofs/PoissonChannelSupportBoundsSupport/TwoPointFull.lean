/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.TwoPointMain

/-!
# Proposition 2 (Complete): Existence, Optimality, Explicit Gap, and Uniqueness

Closes Handover item 2 for Proposition 2 (`prop:two-point`) of
`paper/poisson-channel-support-bounds/main.tex`:

Given `λ₀ > 0`, `A > 0`, `μ ∈ (0, A]`, and `γ = twoPointGamma λ₀ A ≥ 0` (which holds in
particular whenever `A ≤ 2 √λ₀`):
1. `binaryMI_continuousOn`: `p ↦ binaryMI λ₀ A p` is continuous on `[0, 1]`.
2. `hasDerivAt_binaryMI`: for `p ∈ (0, 1)`,
   `d/dp (binaryMI λ₀ A p) = D(p_{λ₀+A} ‖ Q_p) - D(p_{λ₀} ‖ Q_p)`.
3. `exists_binary_kkt_maximizer`: there exists `p_* ∈ (0, 1)` with `p_* ≤ μ / A` maximizing
   `binaryMI λ₀ A` on `[0, μ / A]` and satisfying the KKT stationarity alternative.
4. `poissonKL_twoPointQ_secant_lt`: strict secant inequality on `(0, A)` even when `γ = 0`.
5. `proposition2_two_point_full`: complete statement of Proposition 2 — existence of `p_* ∈ (0, 1)`,
   `dtpcCapNats λ₀ A μ = binaryMI λ₀ A p_*`, explicit capacity loss
   `dtpcMINats λ₀ pts w ≤ dtpcCapNats λ₀ A μ - (γ / 2) ∑ w_i pts_i (A - pts_i)`, and uniqueness
   of the finite capacity-achieving input (every finite optimizer is supported on `{0, A}` with
   total weight `p_*` at `A` and `1 - p_*` at `0`).
-/

open scoped BigOperators Topology Classical
open Filter Real Set Finset

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

/-! ### Part 1: Termwise representation, continuity, and derivative of `binaryMI` -/

/-- Termwise mutual-information summand for the binary input `(1 - p) δ_0 + p δ_A` at count `y`. -/
noncomputable def binaryMITerm (lam₀ A p : ℝ) (y : ℕ) : ℝ :=
  entropyTerm (twoPointQ lam₀ A p y) -
    (1 - p) * entropyTerm (poissonPmf lam₀ y) -
    p * entropyTerm (poissonPmf (lam₀ + A) y)

lemma binaryMITerm_nonneg {lam₀ A p : ℝ} (hlam : 0 < lam₀) (hA : 0 < A)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : ℕ) :
    0 ≤ binaryMITerm lam₀ A p y := by
  have ha : 0 < poissonPmf lam₀ y := poissonPmf_pos hlam y
  have hb : 0 < poissonPmf (lam₀ + A) y := poissonPmf_pos (by linarith) y
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hq : 0 < twoPointQ lam₀ A p y := by
    unfold twoPointQ
    rcases hp0.eq_or_lt with rfl | hp'
    · simpa using ha
    · linarith [mul_nonneg h1p ha.le, mul_pos hp' hb]
  have hrel1 : 0 ≤ (1 - p) * relativeTerm (poissonPmf lam₀ y) (twoPointQ lam₀ A p y) :=
    mul_nonneg h1p (relativeTerm_nonneg ha.le hq)
  have hrel2 : 0 ≤ p * relativeTerm (poissonPmf (lam₀ + A) y) (twoPointQ lam₀ A p y) :=
    mul_nonneg hp0 (relativeTerm_nonneg hb.le hq)
  have hid : (1 - p) * relativeTerm (poissonPmf lam₀ y) (twoPointQ lam₀ A p y) +
      p * relativeTerm (poissonPmf (lam₀ + A) y) (twoPointQ lam₀ A p y) =
      binaryMITerm lam₀ A p y := by
    unfold binaryMITerm relativeTerm entropyTerm
    have hqdef : (1 - p) * poissonPmf lam₀ y + p * poissonPmf (lam₀ + A) y = twoPointQ lam₀ A p y := rfl
    rw [← hqdef]; ring
  rw [← hid]; linarith

lemma binaryMITerm_le {lam₀ A p : ℝ} (hlam : 0 < lam₀) (hA : 0 < A)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : ℕ) :
    binaryMITerm lam₀ A p y ≤ poissonPmf lam₀ y + poissonPmf (lam₀ + A) y := by
  have ha : 0 < poissonPmf lam₀ y := poissonPmf_pos hlam y
  have hb : 0 < poissonPmf (lam₀ + A) y := poissonPmf_pos (by linarith) y
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hq : 0 < twoPointQ lam₀ A p y := by
    unfold twoPointQ
    rcases hp0.eq_or_lt with rfl | hp'
    · simpa using ha
    · linarith [mul_nonneg h1p ha.le, mul_pos hp' hb]
  -- Helper: -t * log t ≤ 1 for all t ∈ [0, 1]
  have hneg_tlogt : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → -t * Real.log t ≤ 1 := by
    intro t ht0 ht1
    rcases ht0.eq_or_lt with rfl | ht'
    · simp
    · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht')
      rw [Real.log_inv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog ht'.le
      have hcalc : t * (t⁻¹ - 1) = 1 - t := by field_simp
      linarith
  have hterm1 : (1 - p) * (poissonPmf lam₀ y * Real.log (poissonPmf lam₀ y / twoPointQ lam₀ A p y)) ≤
      poissonPmf lam₀ y := by
    rcases h1p.eq_or_lt with h0 | h1p'
    · rw [← h0]; linarith
    · have hle : (1 - p) * poissonPmf lam₀ y ≤ twoPointQ lam₀ A p y := by
        unfold twoPointQ; linarith [mul_nonneg hp0 hb.le]
      have hdiv : poissonPmf lam₀ y / twoPointQ lam₀ A p y ≤ (1 - p)⁻¹ := by
        rw [div_le_iff₀ hq]
        have := mul_le_mul_of_nonneg_left hle (inv_pos.mpr h1p').le
        rwa [← mul_assoc, inv_mul_cancel₀ h1p'.ne', one_mul] at this
      have hlog : Real.log (poissonPmf lam₀ y / twoPointQ lam₀ A p y) ≤ -Real.log (1 - p) := by
        calc Real.log (poissonPmf lam₀ y / twoPointQ lam₀ A p y)
            ≤ Real.log ((1 - p)⁻¹) := Real.log_le_log (div_pos ha hq) hdiv
          _ = -Real.log (1 - p) := Real.log_inv _
      calc (1 - p) * (poissonPmf lam₀ y * Real.log (poissonPmf lam₀ y / twoPointQ lam₀ A p y))
          ≤ (1 - p) * (poissonPmf lam₀ y * (-Real.log (1 - p))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog ha.le) h1p'.le
        _ = poissonPmf lam₀ y * (-(1 - p) * Real.log (1 - p)) := by ring
        _ ≤ poissonPmf lam₀ y * 1 := mul_le_mul_of_nonneg_left (hneg_tlogt (1 - p) h1p (by linarith)) ha.le
        _ = poissonPmf lam₀ y := mul_one _
  have hterm2 : p * (poissonPmf (lam₀ + A) y * Real.log (poissonPmf (lam₀ + A) y / twoPointQ lam₀ A p y)) ≤
      poissonPmf (lam₀ + A) y := by
    rcases hp0.eq_or_lt with rfl | hp'
    · linarith
    · have hle : p * poissonPmf (lam₀ + A) y ≤ twoPointQ lam₀ A p y := by
        unfold twoPointQ; linarith [mul_nonneg h1p ha.le]
      have hdiv : poissonPmf (lam₀ + A) y / twoPointQ lam₀ A p y ≤ p⁻¹ := by
        rw [div_le_iff₀ hq]
        have := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hp').le
        rwa [← mul_assoc, inv_mul_cancel₀ hp'.ne', one_mul] at this
      have hlog : Real.log (poissonPmf (lam₀ + A) y / twoPointQ lam₀ A p y) ≤ -Real.log p := by
        calc Real.log (poissonPmf (lam₀ + A) y / twoPointQ lam₀ A p y)
            ≤ Real.log (p⁻¹) := Real.log_le_log (div_pos hb hq) hdiv
          _ = -Real.log p := Real.log_inv _
      calc p * (poissonPmf (lam₀ + A) y * Real.log (poissonPmf (lam₀ + A) y / twoPointQ lam₀ A p y))
          ≤ p * (poissonPmf (lam₀ + A) y * (-Real.log p)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hb.le) hp'.le
        _ = poissonPmf (lam₀ + A) y * (-p * Real.log p) := by ring
        _ ≤ poissonPmf (lam₀ + A) y * 1 := mul_le_mul_of_nonneg_left (hneg_tlogt p hp0 hp1) hb.le
        _ = poissonPmf (lam₀ + A) y := mul_one _
  have hid : binaryMITerm lam₀ A p y =
      (1 - p) * (poissonPmf lam₀ y * Real.log (poissonPmf lam₀ y / twoPointQ lam₀ A p y)) +
      p * (poissonPmf (lam₀ + A) y * Real.log (poissonPmf (lam₀ + A) y / twoPointQ lam₀ A p y)) := by
    unfold binaryMITerm entropyTerm
    rw [Real.log_div ha.ne' hq.ne', Real.log_div hb.ne' hq.ne']
    have hqdef : (1 - p) * poissonPmf lam₀ y + p * poissonPmf (lam₀ + A) y = twoPointQ lam₀ A p y := rfl
    rw [← hqdef]; ring
  linarith

lemma binaryMI_eq_tsum {lam₀ A p : ℝ} (hlam : 0 < lam₀) (hA : 0 < A)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryMI lam₀ A p = ∑' y : ℕ, binaryMITerm lam₀ A p y := by
  unfold binaryMI
  rw [dif_pos ⟨hp0, hp1⟩]
  have hpts : ∀ i : Fin 2, 0 ≤ binaryPts A i := fun i => by fin_cases i <;> simp [binaryPts, hA.le]
  rw [dtpcMINats_eq_countableMI hlam.le (binaryPts A) hpts (binaryProbDist hp0 hp1)]
  unfold countableMI countableEntropy
  let qLaw : CountableLaw := mixLaw (binaryProbDist hp0 hp1)
    (poissonRows (fun i => binaryPts A i + lam₀) (fun i => add_nonneg (hpts i) hlam.le))
  have hq_pmf : ∀ y, qLaw.pmf y = twoPointQ lam₀ A p y := fun y => by
    simp [qLaw, mixLaw, poissonRows, poissonLaw, binaryProbDist, binaryPts, twoPointQ,
      Fin.sum_univ_two, poissonPmf_eq_poissonTrans_zero, add_comm A lam₀]
  have hq_summable : Summable (fun y : ℕ => entropyTerm (twoPointQ lam₀ A p y)) :=
    qLaw.entropySummable.congr fun y => by rw [hq_pmf y]
  have h0_summable : Summable (fun y : ℕ => (1 - p) * entropyTerm (poissonPmf lam₀ y)) :=
    ((poissonLaw lam₀ hlam.le).entropySummable.mul_left (1 - p)).congr fun y => by
      simp [poissonLaw, poissonPmf_eq_poissonTrans_zero]
  have h1_summable : Summable (fun y : ℕ => p * entropyTerm (poissonPmf (lam₀ + A) y)) :=
    ((poissonLaw (lam₀ + A) (by linarith)).entropySummable.mul_left p).congr fun y => by
      simp [poissonLaw, poissonPmf_eq_poissonTrans_zero]
  have hq_tsum : (∑' y : ℕ, entropyTerm (qLaw.pmf y)) = ∑' y : ℕ, entropyTerm (twoPointQ lam₀ A p y) :=
    tsum_congr fun y => by rw [hq_pmf y]
  change (∑' y : ℕ, entropyTerm (qLaw.pmf y)) - _ = _
  rw [hq_tsum, Fin.sum_univ_two]
  have hcond0 : (binaryProbDist hp0 hp1).pmf 0 *
      ∑' y, entropyTerm ((poissonRows (fun i => binaryPts A i + lam₀)
        (fun i => add_nonneg (hpts i) hlam.le) 0).pmf y) =
      ∑' y, (1 - p) * entropyTerm (poissonPmf lam₀ y) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun y => ?_
    simp [binaryProbDist, binaryPts, poissonRows, poissonLaw, poissonPmf_eq_poissonTrans_zero]
  have hcond1 : (binaryProbDist hp0 hp1).pmf 1 *
      ∑' y, entropyTerm ((poissonRows (fun i => binaryPts A i + lam₀)
        (fun i => add_nonneg (hpts i) hlam.le) 1).pmf y) =
      ∑' y, p * entropyTerm (poissonPmf (lam₀ + A) y) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun y => ?_
    simp [binaryProbDist, binaryPts, poissonRows, poissonLaw, poissonPmf_eq_poissonTrans_zero, add_comm A lam₀]
  rw [hcond0, hcond1]
  have hsub1 := hq_summable.tsum_sub h0_summable
  have hsub2 := (hq_summable.sub h0_summable).tsum_sub h1_summable
  have hgoal : (∑' y, entropyTerm (twoPointQ lam₀ A p y)) -
      ((∑' y, (1 - p) * entropyTerm (poissonPmf lam₀ y)) +
        ∑' y, p * entropyTerm (poissonPmf (lam₀ + A) y)) =
      ∑' y, (entropyTerm (twoPointQ lam₀ A p y) -
        (1 - p) * entropyTerm (poissonPmf lam₀ y) -
        p * entropyTerm (poissonPmf (lam₀ + A) y)) := by
    linarith [hsub1, hsub2]
  exact hgoal

/-- `p ↦ binaryMI λ₀ A p` is continuous on `[0, 1]`. -/
theorem binaryMI_continuousOn {lam₀ A : ℝ} (hlam : 0 < lam₀) (hA : 0 < A) :
    ContinuousOn (binaryMI lam₀ A) (Set.Icc 0 1) := by
  have hcongr : Set.EqOn (binaryMI lam₀ A) (fun p => ∑' y : ℕ, binaryMITerm lam₀ A p y) (Set.Icc 0 1) :=
    fun p hp => binaryMI_eq_tsum hlam hA hp.1 hp.2
  rw [continuousOn_congr hcongr]
  have hsum_bound : Summable (fun y : ℕ => poissonPmf lam₀ y + poissonPmf (lam₀ + A) y) :=
    (poissonPmf_hasSum_one hlam.le).summable.add (poissonPmf_hasSum_one (by linarith)).summable
  have hcont_sub : Continuous (fun p : Set.Icc (0 : ℝ) 1 => ∑' y : ℕ, binaryMITerm lam₀ A p.1 y) := by
    refine continuous_tsum (fun y => ?_) hsum_bound (fun y p => ?_)
    · -- Continuous in p ∈ [0, 1]
      have hq_pos : ∀ p : Set.Icc (0 : ℝ) 1, twoPointQ lam₀ A p.1 y ≠ 0 := fun p => by
        have ha : 0 < poissonPmf lam₀ y := poissonPmf_pos hlam y
        have hb : 0 < poissonPmf (lam₀ + A) y := poissonPmf_pos (by linarith) y
        unfold twoPointQ
        rcases p.2.1.eq_or_lt with h0 | hp'
        · rw [← h0]; linarith
        · linarith [mul_nonneg (sub_nonneg.mpr p.2.2) ha.le, mul_pos hp' hb]
      have hq_cont : Continuous (fun p : Set.Icc (0 : ℝ) 1 => twoPointQ lam₀ A p.1 y) := by
        unfold twoPointQ; fun_prop
      have hent : Continuous (fun p : Set.Icc (0 : ℝ) 1 => entropyTerm (twoPointQ lam₀ A p.1 y)) := by
        unfold entropyTerm
        exact (hq_cont.neg).mul (hq_cont.log hq_pos)
      unfold binaryMITerm
      exact (hent.sub (by fun_prop)).sub (by fun_prop)
    · rw [Real.norm_eq_abs, abs_of_nonneg (binaryMITerm_nonneg hlam hA p.2.1 p.2.2 y)]
      exact binaryMITerm_le hlam hA p.2.1 p.2.2 y
  exact continuousOn_iff_continuous_restrict.mpr hcont_sub

/-- Derivative of `binaryMI λ₀ A` at `p ∈ (0, 1)`:
    `d/dp (binaryMI λ₀ A p) = D(p_{λ₀+A} ‖ Q_p) - D(p_{λ₀} ‖ Q_p)`. -/
theorem hasDerivAt_binaryMI {lam₀ A p : ℝ} (hlam : 0 < lam₀) (hA : 0 < A)
    (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (binaryMI lam₀ A)
      (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) - poissonKL lam₀ (twoPointQ lam₀ A p)) p := by
  let δ : ℝ := min (p / 2) ((1 - p) / 2)
  have hδ : 0 < δ := lt_min (half_pos hp0) (half_pos (by linarith))
  have hsub : Set.Ioo (p - δ) (p + δ) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    have h1 : δ ≤ p / 2 := min_le_left _ _
    have h2 : δ ≤ (1 - p) / 2 := min_le_right _ _
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub_pos : ∀ t ∈ Set.Ioo (p - δ) (p + δ), δ ≤ t ∧ δ ≤ 1 - t := by
    intro t ht
    have h1 : δ ≤ p / 2 := min_le_left _ _
    have h2 : δ ≤ (1 - p) / 2 := min_le_right _ _
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let u : ℕ → ℝ := fun y =>
    (poissonPmf lam₀ y + poissonPmf (lam₀ + A) y) * (2 * Real.log (1 / δ) + 4)
  have hu_sum : Summable u :=
    ((poissonPmf_hasSum_one hlam.le).summable.add (poissonPmf_hasSum_one (by linarith)).summable).mul_right _
  have hterm_deriv : ∀ (y : ℕ) (t : ℝ), t ∈ Set.Ioo (p - δ) (p + δ) →
      HasDerivAt (fun s => binaryMITerm lam₀ A s y)
        (relativeTerm (poissonPmf (lam₀ + A) y) (twoPointQ lam₀ A t y) -
          relativeTerm (poissonPmf lam₀ y) (twoPointQ lam₀ A t y)) t := by
    intro y t ht
    have ht_bd := hsub_pos t ht
    have ha : 0 < poissonPmf lam₀ y := poissonPmf_pos hlam y
    have hb : 0 < poissonPmf (lam₀ + A) y := poissonPmf_pos (by linarith) y
    have hq_pos : 0 < twoPointQ lam₀ A t y := by
      unfold twoPointQ; nlinarith [ht_bd.1, ht_bd.2]
    have hq_deriv : HasDerivAt (fun s => twoPointQ lam₀ A s y)
        (poissonPmf (lam₀ + A) y - poissonPmf lam₀ y) t := by
      unfold twoPointQ
      have h1 : HasDerivAt (fun s => (1 - s) * poissonPmf lam₀ y) (-poissonPmf lam₀ y) t := by
        have h := ((hasDerivAt_id t).const_sub (1 : ℝ)).mul_const (poissonPmf lam₀ y)
        simpa using h
      have h2 : HasDerivAt (fun s => s * poissonPmf (lam₀ + A) y) (poissonPmf (lam₀ + A) y) t := by
        simpa using (hasDerivAt_id t).mul_const (poissonPmf (lam₀ + A) y)
      have hadd := h1.add h2
      have hval : -poissonPmf lam₀ y + poissonPmf (lam₀ + A) y = poissonPmf (lam₀ + A) y - poissonPmf lam₀ y := by ring
      rwa [hval] at hadd
    have hent_deriv : HasDerivAt (fun s => entropyTerm (twoPointQ lam₀ A s y))
        (-(poissonPmf (lam₀ + A) y - poissonPmf lam₀ y) * (Real.log (twoPointQ lam₀ A t y) + 1)) t := by
      unfold entropyTerm
      have hmul : HasDerivAt (fun s => -twoPointQ lam₀ A s y * Real.log (twoPointQ lam₀ A s y))
          (-(poissonPmf (lam₀ + A) y - poissonPmf lam₀ y) * Real.log (twoPointQ lam₀ A t y) +
            -twoPointQ lam₀ A t y * ((poissonPmf (lam₀ + A) y - poissonPmf lam₀ y) / twoPointQ lam₀ A t y)) t := by
        have hraw := (hq_deriv.neg).mul (hq_deriv.log hq_pos.ne')
        exact hraw.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [Pi.neg_apply, Pi.mul_apply])
      have hcalc : -(poissonPmf (lam₀ + A) y - poissonPmf lam₀ y) * Real.log (twoPointQ lam₀ A t y) +
          -twoPointQ lam₀ A t y * ((poissonPmf (lam₀ + A) y - poissonPmf lam₀ y) / twoPointQ lam₀ A t y) =
          -(poissonPmf (lam₀ + A) y - poissonPmf lam₀ y) * (Real.log (twoPointQ lam₀ A t y) + 1) := by
        have hne : twoPointQ lam₀ A t y ≠ 0 := hq_pos.ne'
        field_simp; ring
      rwa [hcalc] at hmul
    have hlin1 : HasDerivAt (fun s => (1 - s) * entropyTerm (poissonPmf lam₀ y))
        (-entropyTerm (poissonPmf lam₀ y)) t := by
      simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).mul_const _
    have hlin2 : HasDerivAt (fun s => s * entropyTerm (poissonPmf (lam₀ + A) y))
        (entropyTerm (poissonPmf (lam₀ + A) y)) t := by
      simpa using (hasDerivAt_id t).mul_const _
    have hall := (hent_deriv.sub hlin1).sub hlin2
    have hcalc : -(poissonPmf (lam₀ + A) y - poissonPmf lam₀ y) * (Real.log (twoPointQ lam₀ A t y) + 1) -
        -entropyTerm (poissonPmf lam₀ y) - entropyTerm (poissonPmf (lam₀ + A) y) =
        relativeTerm (poissonPmf (lam₀ + A) y) (twoPointQ lam₀ A t y) -
          relativeTerm (poissonPmf lam₀ y) (twoPointQ lam₀ A t y) := by
      unfold entropyTerm relativeTerm
      ring
    rwa [hcalc] at hall
  have hterm_bound : ∀ (y : ℕ) (t : ℝ), t ∈ Set.Ioo (p - δ) (p + δ) →
      ‖relativeTerm (poissonPmf (lam₀ + A) y) (twoPointQ lam₀ A t y) -
        relativeTerm (poissonPmf lam₀ y) (twoPointQ lam₀ A t y)‖ ≤ u y := by
    intro y t ht
    have ht_bd := hsub_pos t ht
    have ht_icc := hsub ht
    have ha : 0 < poissonPmf lam₀ y := poissonPmf_pos hlam y
    have hb : 0 < poissonPmf (lam₀ + A) y := poissonPmf_pos (by linarith) y
    have hq_pos : 0 < twoPointQ lam₀ A t y := by unfold twoPointQ; nlinarith [ht_bd.1, ht_bd.2]
    have hq_le : twoPointQ lam₀ A t y ≤ poissonPmf lam₀ y + poissonPmf (lam₀ + A) y := by
      unfold twoPointQ; nlinarith [ht_icc.1, ht_icc.2]
    have hq_ge_a : δ * poissonPmf lam₀ y ≤ twoPointQ lam₀ A t y := by
      unfold twoPointQ; nlinarith [ht_bd.2, ht_icc.1]
    have hq_ge_b : δ * poissonPmf (lam₀ + A) y ≤ twoPointQ lam₀ A t y := by
      unfold twoPointQ; nlinarith [ht_bd.1, ht_icc.2]
    have hrel_bound : ∀ {x : ℝ}, 0 < x → δ * x ≤ twoPointQ lam₀ A t y →
        relativeTerm x (twoPointQ lam₀ A t y) ≤
          x * Real.log (1 / δ) + (poissonPmf lam₀ y + poissonPmf (lam₀ + A) y) := by
      intro x hx hdx
      unfold relativeTerm
      have hdiv : x / twoPointQ lam₀ A t y ≤ 1 / δ := by
        rw [div_le_div_iff₀ hq_pos hδ]; linarith
      have hlog : Real.log x - Real.log (twoPointQ lam₀ A t y) ≤ Real.log (1 / δ) := by
        rw [← Real.log_div hx.ne' hq_pos.ne']
        exact Real.log_le_log (div_pos hx hq_pos) hdiv
      have h1 : x * (Real.log x - Real.log (twoPointQ lam₀ A t y)) ≤ x * Real.log (1 / δ) :=
        mul_le_mul_of_nonneg_left hlog hx.le
      linarith
    have hr_b_nn : 0 ≤ relativeTerm (poissonPmf (lam₀ + A) y) (twoPointQ lam₀ A t y) :=
      relativeTerm_nonneg hb.le hq_pos
    have hr_a_nn : 0 ≤ relativeTerm (poissonPmf lam₀ y) (twoPointQ lam₀ A t y) :=
      relativeTerm_nonneg ha.le hq_pos
    have hr_b_le := hrel_bound hb hq_ge_b
    have hr_a_le := hrel_bound ha hq_ge_a
    have hlog_nn : 0 ≤ Real.log (1 / δ) := by
      refine Real.log_nonneg ?_
      rw [one_le_div hδ]
      have : δ ≤ p / 2 := min_le_left _ _
      linarith
    rw [Real.norm_eq_abs, abs_le]
    dsimp only [u]
    constructor
    · nlinarith [hr_a_le, hr_b_nn, ha, hb, hlog_nn]
    · nlinarith [hr_b_le, hr_a_nn, ha, hb, hlog_nn]
  have hp_mem : p ∈ Set.Ioo (p - δ) (p + δ) := ⟨by linarith, by linarith⟩
  have hsum_at_p : Summable (fun y : ℕ => binaryMITerm lam₀ A p y) :=
    Summable.of_nonneg_of_le (fun y => binaryMITerm_nonneg hlam hA hp0.le hp1.le y)
      (fun y => binaryMITerm_le hlam hA hp0.le hp1.le y)
      ((poissonPmf_hasSum_one hlam.le).summable.add (poissonPmf_hasSum_one (by linarith)).summable)
  have hderiv_tsum := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
    hterm_deriv hterm_bound hp_mem hsum_at_p hp_mem
  have hev : binaryMI lam₀ A =ᶠ[𝓝 p] (fun s => ∑' y : ℕ, binaryMITerm lam₀ A s y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp_mem] with s hs
    exact binaryMI_eq_tsum hlam hA (hsub hs).1 (hsub hs).2
  have hsum_rel_b : Summable (fun y : ℕ => relativeTerm (poissonPmf (lam₀ + A) y) (twoPointQ lam₀ A p y)) := by
    have hq_pos : ∀ y, 0 < twoPointQ lam₀ A p y := fun y => by
      unfold twoPointQ; nlinarith [poissonPmf_pos hlam y, poissonPmf_pos (by linarith : 0 < lam₀ + A) y]
    refine Summable.of_nonneg_of_le
      (fun y => relativeTerm_nonneg (poissonPmf_pos (by linarith) y).le (hq_pos y))
      (fun y => ?_)
      ((poissonPmf_hasSum_one (u := lam₀ + A) (by linarith)).summable.mul_right (Real.log (1 / p)) |>.add
        ((poissonPmf_hasSum_one (u := lam₀) hlam.le).summable.add
          (poissonPmf_hasSum_one (u := lam₀ + A) (by linarith)).summable))
    unfold relativeTerm
    have hb := poissonPmf_pos (by linarith : 0 < lam₀ + A) y
    have hq_ge : p * poissonPmf (lam₀ + A) y ≤ twoPointQ lam₀ A p y := by
      unfold twoPointQ; nlinarith [poissonPmf_pos hlam y]
    have hdiv : poissonPmf (lam₀ + A) y / twoPointQ lam₀ A p y ≤ 1 / p := by
      rw [div_le_div_iff₀ (hq_pos y) hp0]; linarith
    have hlog : Real.log (poissonPmf (lam₀ + A) y) - Real.log (twoPointQ lam₀ A p y) ≤ Real.log (1 / p) := by
      rw [← Real.log_div hb.ne' (hq_pos y).ne']
      exact Real.log_le_log (div_pos hb (hq_pos y)) hdiv
    have h1 := mul_le_mul_of_nonneg_left hlog hb.le
    have hq_le : twoPointQ lam₀ A p y ≤ poissonPmf lam₀ y + poissonPmf (lam₀ + A) y := by
      unfold twoPointQ; nlinarith [poissonPmf_pos hlam y, hb]
    linarith
  have hsum_rel_a : Summable (fun y : ℕ => relativeTerm (poissonPmf lam₀ y) (twoPointQ lam₀ A p y)) := by
    have hq_pos : ∀ y, 0 < twoPointQ lam₀ A p y := fun y => by
      unfold twoPointQ; nlinarith [poissonPmf_pos hlam y, poissonPmf_pos (by linarith : 0 < lam₀ + A) y]
    have h1p : 0 < 1 - p := by linarith
    refine Summable.of_nonneg_of_le
      (fun y => relativeTerm_nonneg (poissonPmf_pos hlam y).le (hq_pos y))
      (fun y => ?_)
      ((poissonPmf_hasSum_one (u := lam₀) hlam.le).summable.mul_right (Real.log (1 / (1 - p))) |>.add
        ((poissonPmf_hasSum_one (u := lam₀) hlam.le).summable.add
          (poissonPmf_hasSum_one (u := lam₀ + A) (by linarith)).summable))
    unfold relativeTerm
    have ha := poissonPmf_pos hlam y
    have hq_ge : (1 - p) * poissonPmf lam₀ y ≤ twoPointQ lam₀ A p y := by
      unfold twoPointQ; nlinarith [poissonPmf_pos (by linarith : 0 < lam₀ + A) y]
    have hdiv : poissonPmf lam₀ y / twoPointQ lam₀ A p y ≤ 1 / (1 - p) := by
      rw [div_le_div_iff₀ (hq_pos y) h1p]; linarith
    have hlog : Real.log (poissonPmf lam₀ y) - Real.log (twoPointQ lam₀ A p y) ≤ Real.log (1 / (1 - p)) := by
      rw [← Real.log_div ha.ne' (hq_pos y).ne']
      exact Real.log_le_log (div_pos ha (hq_pos y)) hdiv
    have h1 := mul_le_mul_of_nonneg_left hlog ha.le
    have hq_le : twoPointQ lam₀ A p y ≤ poissonPmf lam₀ y + poissonPmf (lam₀ + A) y := by
      unfold twoPointQ; nlinarith [ha, poissonPmf_pos (by linarith : 0 < lam₀ + A) y]
    linarith
  have htsum_eq : (∑' y : ℕ, (relativeTerm (poissonPmf (lam₀ + A) y) (twoPointQ lam₀ A p y) -
      relativeTerm (poissonPmf lam₀ y) (twoPointQ lam₀ A p y))) =
      poissonKL (lam₀ + A) (twoPointQ lam₀ A p) - poissonKL lam₀ (twoPointQ lam₀ A p) := by
    unfold poissonKL countableRelativeEntropy
    exact hsum_rel_b.tsum_sub hsum_rel_a
  rw [htsum_eq] at hderiv_tsum
  exact hderiv_tsum.congr_of_eventuallyEq hev

/-! ### Part 2: Strict positivity of `binaryMI` on `(0, 1)` and existence of KKT maximizer `p_*` -/

lemma relativeTerm_pos_of_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    0 < relativeTerm a b := by
  unfold relativeTerm
  have hpos : 0 < b / a := div_pos hb ha
  have hne1 : b / a ≠ 1 := fun h => hne ((div_eq_one_iff_eq ha.ne').mp h).symm
  have hlog : Real.log (b / a) < b / a - 1 := Real.log_lt_sub_one_of_pos hpos hne1
  rw [Real.log_div hb.ne' ha.ne'] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog ha
  have hcalc : a * (b / a - 1) = b - a := by field_simp
  linarith

lemma binaryMI_zero {lam₀ A : ℝ} (hlam : 0 < lam₀) (hA : 0 < A) :
    binaryMI lam₀ A 0 = 0 := by
  rw [binaryMI_eq_tsum hlam hA le_rfl zero_le_one]
  have h0 : ∀ y : ℕ, binaryMITerm lam₀ A 0 y = 0 := fun y => by
    unfold binaryMITerm twoPointQ; simp
  simp [h0]

lemma binaryMI_one {lam₀ A : ℝ} (hlam : 0 < lam₀) (hA : 0 < A) :
    binaryMI lam₀ A 1 = 0 := by
  rw [binaryMI_eq_tsum hlam hA zero_le_one le_rfl]
  have h0 : ∀ y : ℕ, binaryMITerm lam₀ A 1 y = 0 := fun y => by
    unfold binaryMITerm twoPointQ; simp
  simp [h0]

lemma binaryMI_pos {lam₀ A p : ℝ} (hlam : 0 < lam₀) (hA : 0 < A)
    (hp0 : 0 < p) (hp1 : p < 1) :
    0 < binaryMI lam₀ A p := by
  rw [binaryMI_eq_tsum hlam hA hp0.le hp1.le]
  have hs : Summable (fun y : ℕ => binaryMITerm lam₀ A p y) :=
    Summable.of_nonneg_of_le (fun y => binaryMITerm_nonneg hlam hA hp0.le hp1.le y)
      (fun y => binaryMITerm_le hlam hA hp0.le hp1.le y)
      ((poissonPmf_hasSum_one hlam.le).summable.add (poissonPmf_hasSum_one (by linarith)).summable)
  have h0_pos : 0 < binaryMITerm lam₀ A p 0 := by
    have ha : 0 < poissonPmf lam₀ 0 := poissonPmf_pos hlam 0
    have hb : 0 < poissonPmf (lam₀ + A) 0 := poissonPmf_pos (by linarith) 0
    have hq : 0 < twoPointQ lam₀ A p 0 := by unfold twoPointQ; nlinarith
    have hid : binaryMITerm lam₀ A p 0 =
        (1 - p) * relativeTerm (poissonPmf lam₀ 0) (twoPointQ lam₀ A p 0) +
        p * relativeTerm (poissonPmf (lam₀ + A) 0) (twoPointQ lam₀ A p 0) := by
      unfold binaryMITerm relativeTerm entropyTerm
      have hqdef : (1 - p) * poissonPmf lam₀ 0 + p * poissonPmf (lam₀ + A) 0 = twoPointQ lam₀ A p 0 := rfl
      rw [← hqdef]; ring
    rw [hid]
    have hne : poissonPmf lam₀ 0 ≠ twoPointQ lam₀ A p 0 := by
      unfold twoPointQ poissonPmf
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      have hlt : Real.exp (-(lam₀ + A)) < Real.exp (-lam₀) := Real.exp_lt_exp.mpr (by linarith)
      nlinarith
    have hpos1 : 0 < (1 - p) * relativeTerm (poissonPmf lam₀ 0) (twoPointQ lam₀ A p 0) :=
      mul_pos (by linarith) (relativeTerm_pos_of_ne ha hq hne)
    have hnn2 : 0 ≤ p * relativeTerm (poissonPmf (lam₀ + A) 0) (twoPointQ lam₀ A p 0) :=
      mul_nonneg hp0.le (relativeTerm_nonneg hb.le hq)
    linarith
  exact lt_of_lt_of_le h0_pos (hs.le_tsum 0 fun y _ => binaryMITerm_nonneg hlam hA hp0.le hp1.le y)

/-- Existence of a binary KKT maximizer `p_* ∈ (0, 1)` with `p_* ≤ μ / A`. -/
theorem exists_binary_kkt_maximizer {lam₀ A mu : ℝ}
    (hlam : 0 < lam₀) (hA : 0 < A) (hmu0 : 0 < mu) (hmuA : mu ≤ A) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ p ≤ mu / A ∧
      (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) = poissonKL lam₀ (twoPointQ lam₀ A p) ∨
        (p = mu / A ∧ poissonKL lam₀ (twoPointQ lam₀ A p) ≤ poissonKL (lam₀ + A) (twoPointQ lam₀ A p))) := by
  have hmu_div_pos : 0 < mu / A := div_pos hmu0 hA
  have hmu_div_le : mu / A ≤ 1 := (div_le_one hA).mpr hmuA
  have hsub : Set.Icc (0 : ℝ) (mu / A) ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc_right hmu_div_le
  have hcont : ContinuousOn (binaryMI lam₀ A) (Set.Icc 0 (mu / A)) :=
    (binaryMI_continuousOn hlam hA).mono hsub
  obtain ⟨p, hp_mem, hp_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hmu_div_pos.le) hcont
  -- Show p > 0 and p < 1 using strict positivity of binaryMI on (0, 1)
  let p_test : ℝ := min (mu / (2 * A)) (1 / 2)
  have hpt0 : 0 < p_test := lt_min (div_pos hmu0 (by linarith)) (by norm_num)
  have hpt1 : p_test < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hpt_mem : p_test ∈ Set.Icc (0 : ℝ) (mu / A) :=
    ⟨hpt0.le, (min_le_left _ _).trans (by
      rw [div_le_div_iff₀ (by linarith) hA]; nlinarith)⟩
  have hI_pos : 0 < binaryMI lam₀ A p :=
    lt_of_lt_of_le (binaryMI_pos hlam hA hpt0 hpt1) (hp_max hpt_mem)
  have hp0 : 0 < p := by
    rcases hp_mem.1.eq_or_lt with rfl | hlt
    · linarith [binaryMI_zero hlam hA]
    · exact hlt
  have hp1 : p < 1 := by
    have hle1 : p ≤ 1 := hp_mem.2.trans hmu_div_le
    rcases hle1.eq_or_lt with rfl | hlt
    · linarith [binaryMI_one hlam hA]
    · exact hlt
  refine ⟨p, hp0, hp1, hp_mem.2, ?_⟩
  have hderiv := hasDerivAt_binaryMI hlam hA hp0 hp1
  rcases hp_mem.2.eq_or_lt with hpeq | hplt
  · -- Boundary maximum p = mu / A: derivative ≥ 0
    right
    refine ⟨hpeq, ?_⟩
    -- If derivative < 0, then for t slightly below p, binaryMI t > binaryMI p, contradiction
    by_contra hlt
    push_neg at hlt
    have hneg : poissonKL (lam₀ + A) (twoPointQ lam₀ A p) - poissonKL lam₀ (twoPointQ lam₀ A p) < 0 := by linarith
    have hslope := hderiv.tendsto_slope_zero_left
    -- As t → 0⁻, (f(p + t) - f(p)) / t → f'(p) < 0
    have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ),
        t⁻¹ • (binaryMI lam₀ A (p + t) - binaryMI lam₀ A p) < 0 :=
      hslope.eventually (gt_mem_nhds hneg)
    have hev2 : ∀ᶠ t in 𝓝[<] (0 : ℝ), -p < t :=
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by linarith))
    have hev3 : ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 := self_mem_nhdsWithin
    obtain ⟨t, ⟨ht_slope, ht_gt⟩, ht_neg⟩ := ((hev.and hev2).and hev3).exists
    have hpt_mem' : p + t ∈ Set.Icc (0 : ℝ) (mu / A) := ⟨by linarith, by linarith⟩
    have hle_max : binaryMI lam₀ A (p + t) ≤ binaryMI lam₀ A p := hp_max hpt_mem'
    rw [smul_eq_mul] at ht_slope
    have hnonneg : 0 ≤ t⁻¹ * (binaryMI lam₀ A (p + t) - binaryMI lam₀ A p) :=
      mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht_neg.le) (sub_nonpos.mpr hle_max)
    linarith
  · -- Interior maximum p ∈ (0, mu / A): derivative = 0
    left
    have hloc : IsLocalMax (binaryMI lam₀ A) p :=
      hp_max.isLocalMax (Icc_mem_nhds hp0 hplt)
    have h0 : poissonKL (lam₀ + A) (twoPointQ lam₀ A p) - poissonKL lam₀ (twoPointQ lam₀ A p) = 0 :=
      hloc.hasDerivAt_eq_zero hderiv
    linarith

/-! ### Part 3: Strict secant inequality on `(0, A)` even when `γ = 0`, and full uniqueness -/

/-- Strict secant inequality on `(0, A)`: for `λ₀ > 0`, `A > 0`, `p ∈ (0, 1)`, and `0 < x < A`,
    `D(p_{λ₀+x} ‖ Q_p) < D(p_{λ₀} ‖ Q_p) + (x/A)(D(p_{λ₀+A} ‖ Q_p) - D(p_{λ₀} ‖ Q_p)) - (γ/2) x (A - x)`.
    Note that strictness holds even when `γ = 0` because `u⁻¹ > (λ₀ + A)⁻¹` on `(λ₀, λ₀ + A)`. -/
theorem poissonKL_twoPointQ_secant_lt {lam₀ A p x : ℝ}
    (hlam : 0 < lam₀) (hA : 0 < A) (hp0 : 0 < p) (hp1 : p < 1)
    (hx0 : 0 < x) (hxA : x < A) :
    let γ := twoPointGamma lam₀ A
    poissonKL (lam₀ + x) (twoPointQ lam₀ A p) <
      poissonKL lam₀ (twoPointQ lam₀ A p) +
        (x / A) * (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) -
          poissonKL lam₀ (twoPointQ lam₀ A p)) -
        (γ / 2) * x * (A - x) := by
  intro γ
  obtain ⟨C, hC_nn, hC⟩ := twoPointPsi_linear_bound hlam hA hp0 hp1
  let D : ℝ → ℝ := fun u => u * Real.log (u / lam₀) - u + lam₀ -
    ∑' y : ℕ, poissonPmf u y * twoPointPsi lam₀ A p y
  let g : ℝ → ℝ := fun u => D u - (γ / 2) * (u - lam₀) ^ 2
  have hD_eq : ∀ u > 0, poissonKL u (twoPointQ lam₀ A p) = D u := fun u hu =>
    poissonKL_twoPointQ_eq hlam hA hp0 hp1 hu
  have hD1 : ∀ u > 0, HasDerivAt D
      (Real.log (u / lam₀) -
        ∑' y : ℕ, poissonPmf u y * (twoPointPsi lam₀ A p (y + 1) - twoPointPsi lam₀ A p y)) u := by
    intro u hu
    have h1 : HasDerivAt (fun t => t * Real.log (t / lam₀) - t + lam₀) (Real.log (u / lam₀)) u := by
      have ha : HasDerivAt (fun t => t * Real.log (t / lam₀)) (Real.log (u / lam₀) + 1) u := by
        have hlog : HasDerivAt (fun t => Real.log (t / lam₀)) (u⁻¹) u := by
          have h := ((hasDerivAt_id' u).div_const lam₀).log (div_pos hu hlam).ne'
          have hval : 1 / lam₀ / (u / lam₀) = u⁻¹ := by field_simp
          rwa [hval] at h
        have hmul := (hasDerivAt_id' u).mul hlog
        have hval : 1 * Real.log (u / lam₀) + u * u⁻¹ = Real.log (u / lam₀) + 1 := by
          rw [one_mul, mul_inv_cancel₀ hu.ne']
        rwa [hval] at hmul
      have hb := (ha.sub (hasDerivAt_id' u)).add_const lam₀
      simpa using hb
    have h2 := hasDerivAt_poissonExpectation hu hC_nn hC
    exact h1.sub h2
  have hΔ1_bound : ∀ y : ℕ, |twoPointPsi lam₀ A p (y + 1) - twoPointPsi lam₀ A p y| ≤
      (4 * C) * (1 + (y : ℝ)) := by
    intro y
    have h0 := hC y
    have h1 := hC (y + 1)
    push_cast at h1
    rw [abs_le] at h0 h1 ⊢
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) y]
  have hD2 : ∀ u > 0, HasDerivAt (fun t => Real.log (t / lam₀) -
        ∑' y : ℕ, poissonPmf t y * (twoPointPsi lam₀ A p (y + 1) - twoPointPsi lam₀ A p y))
      (u⁻¹ - ∑' y : ℕ, poissonPmf u y *
        (twoPointPsi lam₀ A p (y + 2) - 2 * twoPointPsi lam₀ A p (y + 1) + twoPointPsi lam₀ A p y)) u := by
    intro u hu
    have h1 : HasDerivAt (fun t => Real.log (t / lam₀)) (u⁻¹) u := by
      have h := ((hasDerivAt_id' u).div_const lam₀).log (div_pos hu hlam).ne'
      have hval : 1 / lam₀ / (u / lam₀) = u⁻¹ := by field_simp
      rwa [hval] at h
    have h2 := hasDerivAt_poissonExpectation hu (by positivity : 0 ≤ 4 * C) hΔ1_bound
    have hsub := h1.sub h2
    have hval : (∑' y : ℕ, poissonPmf u y *
        ((twoPointPsi lam₀ A p (y + 1 + 1) - twoPointPsi lam₀ A p (y + 1)) -
         (twoPointPsi lam₀ A p (y + 1) - twoPointPsi lam₀ A p y))) =
        ∑' y : ℕ, poissonPmf u y *
          (twoPointPsi lam₀ A p (y + 2) - 2 * twoPointPsi lam₀ A p (y + 1) + twoPointPsi lam₀ A p y) := by
      congr 1; ext y; ring
    rwa [hval] at hsub
  have hg2_at : ∀ u ∈ Set.Ioo lam₀ (lam₀ + A), HasDerivAt (deriv g)
      (u⁻¹ - (∑' y : ℕ, poissonPmf u y *
        (twoPointPsi lam₀ A p (y + 2) - 2 * twoPointPsi lam₀ A p (y + 1) + twoPointPsi lam₀ A p y)) - γ) u := by
    intro u hu_mem
    have hu_pos : 0 < u := by linarith [hu_mem.1]
    have hg1 : ∀ t ∈ Set.Ioo lam₀ (lam₀ + A),
        deriv g t = Real.log (t / lam₀) -
          (∑' y : ℕ, poissonPmf t y * (twoPointPsi lam₀ A p (y + 1) - twoPointPsi lam₀ A p y)) -
          γ * (t - lam₀) := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hq : HasDerivAt (fun s => (γ / 2) * (s - lam₀) ^ 2) (γ * (t - lam₀)) t := by
        have hsub : HasDerivAt (fun s => s - lam₀) 1 t := (hasDerivAt_id' t).sub_const lam₀
        have hpow := (hsub.pow 2).const_mul (γ / 2)
        have hval : γ / 2 * (((2 : ℕ) : ℝ) * (t - lam₀) ^ (2 - 1) * 1) = γ * (t - lam₀) := by
          norm_num; ring
        rwa [hval] at hpow
      exact ((hD1 t ht_pos).sub hq).deriv
    have hg1_ev : deriv g =ᶠ[𝓝 u] fun t => Real.log (t / lam₀) -
          (∑' y : ℕ, poissonPmf t y * (twoPointPsi lam₀ A p (y + 1) - twoPointPsi lam₀ A p y)) -
          γ * (t - lam₀) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu_mem) hg1
    have hlin : HasDerivAt (fun t => γ * (t - lam₀)) γ u := by
      simpa using ((hasDerivAt_id' u).sub_const lam₀).const_mul γ
    exact ((hD2 u hu_pos).sub hlin).congr_of_eventuallyEq hg1_ev
  have hg_sconv : StrictConvexOn ℝ (Set.Icc lam₀ (lam₀ + A)) g := by
    refine strictConvexOn_of_deriv2_pos (convex_Icc lam₀ (lam₀ + A)) ?_ ?_
    · intro u hu
      have hu_pos : 0 < u := by linarith [hu.1]
      have hdD : DifferentiableAt ℝ D u := (hD1 u hu_pos).differentiableAt
      have hdq : DifferentiableAt ℝ (fun t => (γ / 2) * (t - lam₀) ^ 2) u := by fun_prop
      exact (hdD.sub hdq).continuousAt.continuousWithinAt
    · intro u hu
      have hu_mem : u ∈ Set.Ioo lam₀ (lam₀ + A) := by rwa [interior_Icc] at hu
      have hu_pos : 0 < u := by linarith [hu_mem.1]
      change 0 < deriv (deriv g) u
      rw [(hg2_at u hu_mem).deriv]
      have hs_diff : Summable (fun y : ℕ => poissonPmf u y *
          (twoPointPsi lam₀ A p (y + 2) - 2 * twoPointPsi lam₀ A p (y + 1) + twoPointPsi lam₀ A p y)) :=
        summable_poissonPmf_mul_of_linear hu_pos.le (C := 12 * C) fun y => by
          have h0 := hC y; have h1 := hC (y + 1); have h2 := hC (y + 2)
          push_cast at h1 h2
          rw [abs_le] at h0 h1 h2 ⊢
          constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) y]
      have hs_const : HasSum (fun y : ℕ => poissonPmf u y * (2 * Real.log (Real.cosh (twoPointAlpha lam₀ A / 2))))
          (2 * Real.log (Real.cosh (twoPointAlpha lam₀ A / 2))) := by
        simpa [one_mul] using (poissonPmf_hasSum_one hu_pos.le).mul_right _
      have hexp_le : (∑' y : ℕ, poissonPmf u y *
          (twoPointPsi lam₀ A p (y + 2) - 2 * twoPointPsi lam₀ A p (y + 1) + twoPointPsi lam₀ A p y)) ≤
          2 * Real.log (Real.cosh (twoPointAlpha lam₀ A / 2)) := by
        rw [← hs_const.tsum_eq]
        exact hs_diff.tsum_le_tsum (fun y =>
          mul_le_mul_of_nonneg_left (twoPointPsi_second_diff_le hp0 hp1 y) (poissonPmf_nonneg hu_pos.le y))
          hs_const.summable
      have hinv : (lam₀ + A)⁻¹ < u⁻¹ := inv_strictAnti₀ hu_pos hu_mem.2
      dsimp only [γ, twoPointGamma]
      linarith
  have h1 : lam₀ ∈ Set.Icc lam₀ (lam₀ + A) := ⟨le_rfl, by linarith⟩
  have h2 : lam₀ + A ∈ Set.Icc lam₀ (lam₀ + A) := ⟨by linarith, le_rfl⟩
  have hne : lam₀ ≠ lam₀ + A := by linarith
  have ha : 0 < 1 - x / A := by
    have : x / A < 1 := (div_lt_one hA).mpr hxA
    linarith
  have hb : 0 < x / A := div_pos hx0 hA
  have hab : (1 - x / A) + x / A = 1 := by ring
  have hcomb : (1 - x / A) • lam₀ + (x / A) • (lam₀ + A) = lam₀ + x := by
    simp only [smul_eq_mul]; field_simp; ring
  have hsec := hg_sconv.2 h1 h2 hne ha hb hab
  rw [hcomb] at hsec
  simp only [smul_eq_mul, g] at hsec
  rw [hD_eq (lam₀ + x) (by linarith), hD_eq lam₀ hlam, hD_eq (lam₀ + A) (by linarith)]
  have halg : (1 - x / A) * (D lam₀ - γ / 2 * (lam₀ - lam₀) ^ 2) +
      x / A * (D (lam₀ + A) - γ / 2 * (lam₀ + A - lam₀) ^ 2) +
      γ / 2 * (lam₀ + x - lam₀) ^ 2 =
      D lam₀ + x / A * (D (lam₀ + A) - D lam₀) - γ / 2 * x * (A - x) := by
    field_simp; ring
  linarith

/-- Summability of `relativeTerm (outputPmf lam₀ pts w y) (twoPointQ lam₀ A p y)`. -/
lemma summable_relativeTerm_outputPmf_twoPointQ {lam₀ A p : ℝ}
    (hlam : 0 < lam₀) (hA : 0 < A) (hp0 : 0 < p) (hp1 : p < 1)
    {k : ℕ} (pts : Fin k → ℝ) (hpts : ∀ i, 0 ≤ pts i) (w : ProbDist (Fin k)) :
    Summable (fun y : ℕ => relativeTerm (outputPmf lam₀ pts w y) (twoPointQ lam₀ A p y)) := by
  obtain ⟨C, hC⟩ := twoPointQ_log_bound hlam hA hp0 hp1
  have hlog_mix : Summable (fun y : ℕ => outputPmf lam₀ pts w y * Real.log (twoPointQ lam₀ A p y)) := by
    have hrow : ∀ i : Fin k, Summable (fun y : ℕ =>
        w.pmf i * (poissonPmf (pts i + lam₀) y * Real.log (twoPointQ lam₀ A p y))) := fun i =>
      ((poisson_crossEntropy_summable_of_log_bound (add_nonneg (hpts i) hlam.le) hC).congr fun y => by
        rw [poissonPmf_eq_poissonTrans_zero]).mul_left (w.pmf i)
    have hsum := summable_sum (s := (Finset.univ : Finset (Fin k))) fun i _ => hrow i
    exact hsum.congr fun y => by
      unfold outputPmf; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
  let hout_law : CountableLaw := mixLaw w (poissonRows (fun i => pts i + lam₀)
    (fun i => add_nonneg (hpts i) hlam.le))
  have hout_pmf : ∀ y, hout_law.pmf y = outputPmf lam₀ pts w y := fun y => by
    change ∑ i : Fin k, w.pmf i * poissonTrans 0 (pts i + lam₀) y =
      ∑ i : Fin k, w.pmf i * poissonPmf (pts i + lam₀) y
    refine Finset.sum_congr rfl fun i _ => by rw [poissonPmf_eq_poissonTrans_zero]
  let hq_law : CountableLaw := twoPointLaw hlam hA hp0.le hp1.le
  have hq_pmf : ∀ y, hq_law.pmf y = twoPointQ lam₀ A p y := twoPointLaw_pmf hlam hA hp0.le hp1.le
  have hrel_eq : ∀ y : ℕ, relativeTerm (outputPmf lam₀ pts w y) (twoPointQ lam₀ A p y) =
      -entropyTerm (hout_law.pmf y) - outputPmf lam₀ pts w y * Real.log (twoPointQ lam₀ A p y) -
        hout_law.pmf y + hq_law.pmf y := fun y => by
    rw [hout_pmf y, hq_pmf y]; unfold relativeTerm entropyTerm; ring
  simp_rw [hrel_eq]
  exact (((hout_law.entropySummable.neg).sub hlog_mix).sub hout_law.hasSum.summable).add
    hq_law.hasSum.summable

/-- **Proposition 2 (Complete Statement — Existence, Optimality, Explicit Gap, and Uniqueness):**
    For every `λ₀ > 0`, `A > 0`, `μ ∈ (0, A]` with `γ = twoPointGamma λ₀ A ≥ 0` (which holds
    in particular whenever `A ≤ 2 √λ₀`):
    1. There exists `p_* ∈ (0, 1)` with `p_* ≤ μ / A` such that the binary input
       `(1 - p_*) δ_0 + p_* δ_A` achieves `dtpcCapNats λ₀ A μ`.
    2. Every feasible finite input `(pts, w)` on `[0, A]` with mean `≤ μ` satisfies
       `dtpcMINats λ₀ pts w ≤ dtpcCapNats λ₀ A μ - (γ / 2) ∑ w_i pts_i (A - pts_i)`.
    3. Every feasible finite input `(pts, w)` achieving `dtpcCapNats λ₀ A μ` is supported on
       `{0, A}` (i.e., `w.pmf i > 0 → pts i = 0 ∨ pts i = A`) with total weight `p_*` at `A`
       and `1 - p_*` at `0`. -/
theorem proposition2_two_point_full {lam₀ A mu : ℝ}
    (hlam : 0 < lam₀) (hA : 0 < A) (hmu0 : 0 < mu) (hmuA : mu ≤ A)
    (hγ : 0 ≤ twoPointGamma lam₀ A) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ p ≤ mu / A ∧
      dtpcCapNats lam₀ A mu = binaryMI lam₀ A p ∧
      (∀ {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k)),
        (∀ i, 0 ≤ pts i ∧ pts i ≤ A) → (∑ i : Fin k, w.pmf i * pts i) ≤ mu →
        dtpcMINats lam₀ pts w ≤
          dtpcCapNats lam₀ A mu - (twoPointGamma lam₀ A / 2) *
            (∑ i : Fin k, w.pmf i * pts i * (A - pts i))) ∧
      (∀ {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k)),
        (∀ i, 0 ≤ pts i ∧ pts i ≤ A) → (∑ i : Fin k, w.pmf i * pts i) ≤ mu →
        dtpcMINats lam₀ pts w = dtpcCapNats lam₀ A mu →
        (∀ i, 0 < w.pmf i → pts i = 0 ∨ pts i = A) ∧
        (∑ i ∈ Finset.univ.filter (fun i => pts i = A), w.pmf i) = p ∧
        (∑ i ∈ Finset.univ.filter (fun i => pts i = 0), w.pmf i) = 1 - p) := by
  obtain ⟨p, hp0, hp1, hpmu, hkkt⟩ := exists_binary_kkt_maximizer hlam hA hmu0 hmuA
  obtain ⟨hbound, hcap⟩ := twoPoint_optimality_and_gap hlam hA hmu0 hmuA hp0 hp1 hpmu hγ hkkt
  refine ⟨p, hp0, hp1, hpmu, hcap, ?_, ?_⟩
  · intro k pts w hpts hmean
    rw [hcap]; exact hbound pts w hpts hmean
  · intro k pts w hpts hmean hopt
    rw [hcap] at hopt
    have hslope : ((∑ i : Fin k, w.pmf i * pts i) / A - p) *
        (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) - poissonKL lam₀ (twoPointQ lam₀ A p)) ≤ 0 := by
      rcases hkkt with heq | ⟨rfl, hle⟩
      · simp [heq]
      · refine mul_nonpos_of_nonpos_of_nonneg ?_ (sub_nonneg.mpr hle)
        have hdiv : (∑ i : Fin k, w.pmf i * pts i) / A ≤ mu / A :=
          div_le_div_of_nonneg_right hmean hA.le
        linarith
    -- First show every positive-weight atom lies in {0, A} using strict secant inequality
    have hsupp : ∀ i : Fin k, 0 < w.pmf i → pts i = 0 ∨ pts i = A := by
      intro i₀ hi₀
      by_contra hnot
      push_neg at hnot
      have hx0 : 0 < pts i₀ := lt_of_le_of_ne (hpts i₀).1 (Ne.symm hnot.1)
      have hxA : pts i₀ < A := lt_of_le_of_ne (hpts i₀).2 hnot.2
      have hstrict_i0 : w.pmf i₀ * poissonKL (pts i₀ + lam₀) (twoPointQ lam₀ A p) <
          w.pmf i₀ * (poissonKL lam₀ (twoPointQ lam₀ A p) +
            (pts i₀ / A) * (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) -
              poissonKL lam₀ (twoPointQ lam₀ A p)) -
            (twoPointGamma lam₀ A / 2) * pts i₀ * (A - pts i₀)) := by
        rw [add_comm (pts i₀) lam₀]
        exact mul_lt_mul_of_pos_left (poissonKL_twoPointQ_secant_lt hlam hA hp0 hp1 hx0 hxA) hi₀
      have hle_all : ∀ i : Fin k,
          w.pmf i * poissonKL (pts i + lam₀) (twoPointQ lam₀ A p) ≤
          w.pmf i * (poissonKL lam₀ (twoPointQ lam₀ A p) +
            (pts i / A) * (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) -
              poissonKL lam₀ (twoPointQ lam₀ A p)) -
            (twoPointGamma lam₀ A / 2) * pts i * (A - pts i)) := fun i => by
        rw [add_comm (pts i) lam₀]
        exact mul_le_mul_of_nonneg_left
          (poissonKL_twoPointQ_secant_le hlam hA hp0 hp1 (hpts i).1 (hpts i).2) (w.nonneg i)
      have hsum_lt : (∑ i : Fin k, w.pmf i * poissonKL (pts i + lam₀) (twoPointQ lam₀ A p)) <
          ∑ i : Fin k, w.pmf i * (poissonKL lam₀ (twoPointQ lam₀ A p) +
            (pts i / A) * (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) -
              poissonKL lam₀ (twoPointQ lam₀ A p)) -
            (twoPointGamma lam₀ A / 2) * pts i * (A - pts i)) :=
        Finset.sum_lt_sum (fun i _ => hle_all i) ⟨i₀, Finset.mem_univ i₀, hstrict_i0⟩
      have hsum_alg : (∑ i : Fin k, w.pmf i * (poissonKL lam₀ (twoPointQ lam₀ A p) +
            (pts i / A) * (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) -
              poissonKL lam₀ (twoPointQ lam₀ A p)) -
            (twoPointGamma lam₀ A / 2) * pts i * (A - pts i))) =
          poissonKL lam₀ (twoPointQ lam₀ A p) +
            ((∑ i : Fin k, w.pmf i * pts i) / A) *
              (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) - poissonKL lam₀ (twoPointQ lam₀ A p)) -
            (twoPointGamma lam₀ A / 2) * (∑ i : Fin k, w.pmf i * pts i * (A - pts i)) := by
        have h1 : (∑ i : Fin k, w.pmf i * poissonKL lam₀ (twoPointQ lam₀ A p)) =
            poissonKL lam₀ (twoPointQ lam₀ A p) := by
          rw [← Finset.sum_mul, w.sum_one, one_mul]
        have h2 : (∑ i : Fin k, w.pmf i * (pts i / A *
            (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) - poissonKL lam₀ (twoPointQ lam₀ A p)))) =
            (∑ i : Fin k, w.pmf i * pts i) / A *
              (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) - poissonKL lam₀ (twoPointQ lam₀ A p)) := by
          rw [Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
        have h3 : (∑ i : Fin k, w.pmf i * (twoPointGamma lam₀ A / 2 * pts i * (A - pts i))) =
            twoPointGamma lam₀ A / 2 * ∑ i : Fin k, w.pmf i * pts i * (A - pts i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        calc _ = (∑ i : Fin k, w.pmf i * poissonKL lam₀ (twoPointQ lam₀ A p)) +
              (∑ i : Fin k, w.pmf i * (pts i / A * (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) -
                poissonKL lam₀ (twoPointQ lam₀ A p)))) -
              (∑ i : Fin k, w.pmf i * (twoPointGamma lam₀ A / 2 * pts i * (A - pts i))) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = _ := by rw [h1, h2, h3]
      have hgap_nn : 0 ≤ (twoPointGamma lam₀ A / 2) * (∑ i : Fin k, w.pmf i * pts i * (A - pts i)) := by
        refine mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => ?_)
        exact mul_nonneg (mul_nonneg (w.nonneg i) (hpts i).1) (sub_nonneg.mpr (hpts i).2)
      have hkl_nn := countableRelativeEntropy_twoPointQ_nonneg hlam hA hp0 hp1 pts (fun i => (hpts i).1) w
      have hmi := dtpcMINats_eq_avg_poissonKL_sub_twoPointQ hlam hA hp0 hp1 pts (fun i => (hpts i).1) w
      have hbin := binaryMI_eq_avg_KL hlam hA hp0 hp1
      linarith
    -- Next show total weight at A equals p (and at 0 equals 1 - p) via D(Q_w ‖ Q_p) = 0
    let pA : ℝ := ∑ i ∈ Finset.univ.filter (fun i => pts i = A), w.pmf i
    let p0 : ℝ := ∑ i ∈ Finset.univ.filter (fun i => pts i = 0), w.pmf i
    have hp0_add_pA : p0 + pA = 1 := by
      rw [← Finset.sum_union]
      · rw [← w.sum_one]
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro i _ hi
        rcases (w.nonneg i).eq_or_lt with h0 | hpos
        · exact h0.symm
        · exfalso
          apply hi
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          rcases hsupp i hpos with h | h
          · left; exact ⟨Finset.mem_univ i, h⟩
          · right; exact ⟨Finset.mem_univ i, h⟩
      · rw [Finset.disjoint_left]
        intro i h1 h2
        have e1 : pts i = 0 := (Finset.mem_filter.mp h1).2
        have e2 : pts i = A := (Finset.mem_filter.mp h2).2
        linarith
    have hout0 : outputPmf lam₀ pts w 0 = twoPointQ lam₀ A pA 0 := by
      unfold outputPmf twoPointQ
      have hpart : ∑ i : Fin k, w.pmf i * poissonPmf (pts i + lam₀) 0 =
          (∑ i ∈ Finset.univ.filter (fun i => pts i = 0), w.pmf i * poissonPmf (pts i + lam₀) 0) +
          (∑ i ∈ Finset.univ.filter (fun i => pts i = A), w.pmf i * poissonPmf (pts i + lam₀) 0) := by
        rw [← Finset.sum_union]
        · symm
          refine Finset.sum_subset (Finset.subset_univ _) ?_
          intro i _ hi
          rcases (w.nonneg i).eq_or_lt with h0 | hpos
          · simp [← h0]
          · exfalso; apply hi
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            rcases hsupp i hpos with h | h
            · left; exact ⟨Finset.mem_univ i, h⟩
            · right; exact ⟨Finset.mem_univ i, h⟩
        · rw [Finset.disjoint_left]
          intro i h1 h2
          linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      rw [hpart]
      have s0 : ∑ i ∈ Finset.univ.filter (fun i => pts i = 0), w.pmf i * poissonPmf (pts i + lam₀) 0 =
          p0 * poissonPmf lam₀ 0 := by
        dsimp [p0]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, zero_add]
      have sA : ∑ i ∈ Finset.univ.filter (fun i => pts i = A), w.pmf i * poissonPmf (pts i + lam₀) 0 =
          pA * poissonPmf (lam₀ + A) 0 := by
        dsimp [pA]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, add_comm A lam₀]
      rw [s0, sA]
      have : p0 = 1 - pA := by linarith
      rw [this]
    have hkl_zero : countableRelativeEntropy (outputPmf lam₀ pts w) (twoPointQ lam₀ A p) = 0 := by
      have h1 := dtpcMINats_le_binaryMI_sub_gap hlam hA hp0 hp1 pts hpts w hslope
      have h2 := countableRelativeEntropy_twoPointQ_nonneg hlam hA hp0 hp1 pts (fun i => (hpts i).1) w
      have hgap_nn : 0 ≤ (twoPointGamma lam₀ A / 2) * (∑ i : Fin k, w.pmf i * pts i * (A - pts i)) := by
        refine mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => ?_)
        exact mul_nonneg (mul_nonneg (w.nonneg i) (hpts i).1) (sub_nonneg.mpr (hpts i).2)
      linarith
    have hpA_eq : pA = p := by
      by_contra hne
      have hq_pos : 0 < twoPointQ lam₀ A p 0 := by
        unfold twoPointQ; nlinarith [poissonPmf_pos hlam 0, poissonPmf_pos (by linarith : 0 < lam₀ + A) 0]
      have ho_pos : 0 < outputPmf lam₀ pts w 0 := by
        rw [hout0]; unfold twoPointQ
        have hpA0 : 0 ≤ pA := Finset.sum_nonneg fun i _ => w.nonneg i
        have hp00 : 0 ≤ 1 - pA := by
          have : 0 ≤ p0 := Finset.sum_nonneg fun i _ => w.nonneg i
          linarith
        rcases hpA0.eq_or_lt with h0 | hpos
        · rw [← h0]; linarith [poissonPmf_pos hlam 0]
        · nlinarith [poissonPmf_pos hlam 0, poissonPmf_pos (by linarith : 0 < lam₀ + A) 0]
      have ho_ne : outputPmf lam₀ pts w 0 ≠ twoPointQ lam₀ A p 0 := by
        rw [hout0]; unfold twoPointQ poissonPmf
        simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
        intro heq
        have hlt : Real.exp (-(lam₀ + A)) < Real.exp (-lam₀) := Real.exp_lt_exp.mpr (by linarith)
        have : (pA - p) * (Real.exp (-(lam₀ + A)) - Real.exp (-lam₀)) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2
        · exact hne (sub_eq_zero.mp h1)
        · linarith
      have hterm_pos : 0 < relativeTerm (outputPmf lam₀ pts w 0) (twoPointQ lam₀ A p 0) :=
        relativeTerm_pos_of_ne ho_pos hq_pos ho_ne
      -- Show countableRelativeEntropy is ≥ its y = 0 term
      have hsummable := summable_relativeTerm_outputPmf_twoPointQ hlam hA hp0 hp1 pts (fun i => (hpts i).1) w
      have hge := hsummable.le_tsum 0 fun y _ => relativeTerm_nonneg
        (Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (poissonPmf_nonneg (add_nonneg (hpts i).1 hlam.le) y))
        (by unfold twoPointQ; nlinarith [poissonPmf_pos hlam y, poissonPmf_pos (by linarith : 0 < lam₀ + A) y])
      unfold countableRelativeEntropy at hkl_zero
      linarith
    exact ⟨hsupp, hpA_eq, by linarith⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
