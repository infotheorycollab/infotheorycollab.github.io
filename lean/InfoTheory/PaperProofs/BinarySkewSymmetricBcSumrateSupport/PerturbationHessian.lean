import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationStability

/-! # Directional Hessian of an entropy chart at full-support laws -/

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory

private lemma rowMass_affine {n : ℕ} (A p v : Fin n → ℝ) (t : ℝ) :
    (∑ i, A i * (p i + t * v i)) = (∑ i, A i * p i) + (∑ i, A i * v i) * t := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma entropyRowLine_hasDerivAt (a b t : ℝ) (h : 0 < a + b * t) :
    HasDerivAt (fun s : ℝ => negPLogP (a + b * s))
      (-(b * log2 (a + b * t) + b / Real.log 2)) t := by
  have hLin : HasDerivAt (fun s : ℝ => a + b * s) b t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul b).const_add a
  have hDer := (((Real.hasDerivAt_mul_log h.ne').comp t hLin).neg).div_const (Real.log 2)
  have hEq : (fun s : ℝ => -((a + b * s) * Real.log (a + b * s)) / Real.log 2) =ᶠ[𝓝 t]
      (fun s : ℝ => negPLogP (a + b * s)) := by
    have hCont : Continuous (fun s : ℝ => a + b * s) := by fun_prop
    filter_upwards [hCont.continuousAt.eventually_const_lt h] with s hs
    unfold negPLogP log2
    rw [ite_eq_right (not_le.mpr hs)]
    ring
  change HasDerivAt (fun s : ℝ => -((a + b * s) * Real.log (a + b * s)) / Real.log 2)
    (-((Real.log (a + b * t) + 1) * b) / Real.log 2) t at hDer
  convert hDer.congr_of_eventuallyEq hEq.symm using 1
  unfold log2
  ring

/-- On a positive input law a nonnegative output row contributes its usual
quadratic Hessian term. An identically zero row contributes zero. -/
theorem hasDerivAt_deriv_entropyRow_at_fullSupport {n : ℕ}
    (A p v : Fin n → ℝ) (hA : ∀ i, 0 ≤ A i) (hp : ∀ i, 0 < p i) :
    HasDerivAt (deriv (fun t : ℝ => negPLogP (∑ i, A i * (p i + t * v i))))
      (-((∑ i, A i * v i) ^ 2 / (Real.log 2 * ∑ i, A i * p i))) 0 := by
  let a := ∑ i, A i * p i
  let b := ∑ i, A i * v i
  have ha : 0 ≤ a := Finset.sum_nonneg fun i _ => mul_nonneg (hA i) (hp i).le
  simp_rw [rowMass_affine]
  change HasDerivAt (deriv (fun t : ℝ => negPLogP (a + b * t))) (-(b ^ 2 / (Real.log 2 * a))) 0
  rcases ha.eq_or_lt with ha | ha
  · have hz (i : Fin n) : A i = 0 := by
      have hsingle : A i * p i ≤ a :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hA j) (hp j).le) (Finset.mem_univ i)
      exact le_antisymm (nonpos_of_mul_nonpos_left (hsingle.trans_eq ha.symm) (hp i)) (hA i)
    have hb : b = 0 := by simp [b, hz]
    rw [← ha, hb]
    simpa [negPLogP] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  · have haLine : ∀ᶠ t : ℝ in 𝓝 0, 0 < a + b * t := by
      have hCont : Continuous (fun t : ℝ => a + b * t) := by fun_prop
      exact hCont.continuousAt.eventually_const_lt (by simpa only [mul_zero, add_zero] using ha)
    have hEq : (fun t : ℝ => -(b * log2 (a + b * t) + b / Real.log 2)) =ᶠ[𝓝 0]
        deriv (fun t : ℝ => negPLogP (a + b * t)) := by
      filter_upwards [haLine] with t ht using (entropyRowLine_hasDerivAt a b t ht).deriv.symm
    have h := (linear_mul_log2_hasSecondDerivAt (b := b) ha).2.neg.congr_of_eventuallyEq hEq.symm
    convert h using 1
    field_simp [ha.ne', (Real.log_pos one_lt_two).ne'] <;> ring

/-- The entropy Hessian entry varies continuously when the nonnegative row
and full-support input law vary together, including at vanishing rows. -/
theorem continuousAt_entropy_row_hessian {Θ : Type*} [TopologicalSpace Θ] {n : ℕ}
    (A p : Θ → Fin n → ℝ) (i j : Fin n) (z : Θ)
    (hA : ContinuousAt A z) (hp : ContinuousAt p z)
    (hAn : ∀ᶠ t in 𝓝 z, ∀ k, 0 ≤ A t k)
    (hP : ∀ k, 0 < p z k) :
    ContinuousAt (fun t => A t i * A t j / (∑ k, A t k * p t k)) z := by
  by_cases hZero : A z = 0
  · have hBound : ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝 z, ∀ k, c ≤ p t k := by
      have hExists (k : Fin n) : ∃ c : ℝ, 0 < c ∧ c < p z k := exists_between (hP k)
      choose c hc hcp using hExists
      have hne : (Finset.univ.image c).Nonempty :=
        ⟨c i, Finset.mem_image_of_mem c (Finset.mem_univ i)⟩
      let c₀ := (Finset.univ.image c).min' hne
      have hc₀ : 0 < c₀ := by
        have hmem : c₀ ∈ Finset.univ.image c := Finset.min'_mem _ hne
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
        exact hk ▸ hc k
      have hp₀ (k : Fin n) : c₀ < p z k :=
        lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image_of_mem c (Finset.mem_univ k))) (hcp k)
      refine ⟨c₀, hc₀, eventually_all.2 fun k => ?_⟩
      exact (((continuous_apply k).continuousAt.comp hp).eventually_const_lt (hp₀ k)).mono
        fun _ h => h.le
    obtain ⟨c, hc, hpBound⟩ := hBound
    have hATendsto : Tendsto A (𝓝 z) (𝓝 0) := by
      simpa only [ContinuousAt, hZero] using hA
    have hLim := entropy_hessian_row_tendsto_zero hc (𝓝 z) A p i j hATendsto hAn hpBound
    simpa only [ContinuousAt, hZero, Pi.zero_apply, zero_mul, zero_div] using hLim
  · have hAz : ∀ k, 0 ≤ A z k := hAn.self_of_nhds
    have hDen : 0 < ∑ k, A z k * p z k := by
      rcases Function.ne_iff.mp hZero with ⟨k, hk⟩
      have hPos : 0 < A z k := lt_of_le_of_ne (hAz k) (Ne.symm hk)
      exact (mul_pos hPos (hP k)).trans_le
        (Finset.single_le_sum (fun j _ => mul_nonneg (hAz j) (hP j).le) (Finset.mem_univ k))
    have hNum : ContinuousAt (fun t => A t i * A t j) z :=
      ((continuous_apply i).continuousAt.comp hA).mul ((continuous_apply j).continuousAt.comp hA)
    have hD : ContinuousAt (fun t => ∑ k, A t k * p t k) z := by
      exact tendsto_finsetSum _ fun k _ =>
        ((continuous_apply k).continuousAt.comp hA).mul ((continuous_apply k).continuousAt.comp hp)
    exact hNum.div hD hDen.ne'

/-- Along a line in the full-support active face, stationarity at the
product prior and strict negative curvature bound every nearby chart value. -/
theorem active_face_line_le_of_stationary_and_neg_curvature (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc 0 1)) (hStationary : HasDerivAt f 0 0)
    (hCurv : ∀ r ∈ Set.Icc (0 : ℝ) 1, deriv (deriv f) r < 0) :
    f 1 ≤ f 0 := by
  have hC := (strictConcaveOn_of_deriv2_neg' (convex_Icc 0 1) hf hCurv).concaveOn
  have h := hC.slope_le_of_hasDerivAt ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one hStationary
  rw [slope_def_field, sub_zero, div_one] at h
  linarith

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  for declaration in
      [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.hasDerivAt_deriv_entropyRow_at_fullSupport,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.continuousAt_entropy_row_hessian,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.active_face_line_le_of_stationary_and_neg_curvature] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
