import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.TwoUserDelaySlot
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Lean.Util.CollectAxioms

/-! Stationary expectations and a truncation argument for the actual MPR slot. -/

open MeasureTheory Filter
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay.TwoUserParams

noncomputable section

variable (P : TwoUserParams)

private theorem measure_eq_sum_dirac (π : PMF (ℕ × ℕ)) :
    π.toMeasure = Measure.sum (fun x => π x • Measure.dirac x) := by
  ext s hs
  rw [Measure.sum_apply _ hs, PMF.toMeasure_apply_eq_tsum π s]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ s <;> simp [hx, Measure.dirac_apply' _ hs]

private theorem measure_bind_eq_sum (π : PMF (ℕ × ℕ)) :
    (π.bind P.slotLaw).toMeasure = Measure.sum (fun x => π x • (P.slotLaw x).toMeasure) := by
  ext s hs
  rw [PMF.toMeasure_bind_apply _ _ _ hs, Measure.sum_apply _ hs]
  rfl

/-- Invariance of the actual slot preserves integrals of all integrable tests. -/
theorem stationary_slot_integral (π : PMF (ℕ × ℕ)) (hπ : π.bind P.slotLaw = π)
    (f : ℕ × ℕ → ℝ) (hf : Integrable f π.toMeasure) :
    Integrable (P.twoUserP f) π.toMeasure ∧
    (∫ x, P.twoUserP f x ∂π.toMeasure) = ∫ x, f x ∂π.toMeasure := by
  have hf' : Integrable f (Measure.sum (fun x => π x • (P.slotLaw x).toMeasure)) := by
    rw [← P.measure_bind_eq_sum, hπ]
    exact hf
  have hnorm := hf'.summable_integral
  have hP : Integrable (P.twoUserP f) π.toMeasure := by
    rw [measure_eq_sum_dirac π, integrable_sum_dirac_iff π.apply_ne_top]
    apply Summable.of_nonneg_of_le _ _ hnorm
    · exact fun x => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
    · intro x
      rw [integral_smul_measure, smul_eq_mul, ← P.integral_slotLaw]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) ENNReal.toReal_nonneg
  refine ⟨hP, ?_⟩
  calc
    (∫ x, P.twoUserP f x ∂π.toMeasure) =
        ∑' x, (π x).toReal * ∫ y, f y ∂(P.slotLaw x).toMeasure := by
      rw [PMF.integral_eq_tsum _ _ hP]
      simp only [P.integral_slotLaw, smul_eq_mul]
    _ = ∫ y, f y ∂(π.bind P.slotLaw).toMeasure := by
      rw [P.measure_bind_eq_sum, integral_sum_measure hf']
      simp only [integral_smul_measure, smul_eq_mul]
    _ = ∫ x, f x ∂π.toMeasure := by rw [hπ]

/-- The previously proved algebraic master identity now uses actual stationary expectations. -/
def stationaryChain (π : PMF (ℕ × ℕ)) : TwoUserChainData where
  P := P.twoUserP
  E f := ∫ x, f x ∂π.toMeasure
  Integrable f := Integrable f π.toMeasure
  E_linear a b f g hf hg := by
    rw [integral_add (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul]
  E_const c := by simp only [integral_const, probReal_univ, one_smul]
  E_mono f g hf hg h := integral_mono hf hg h
  Integrable_const c := integrable_const c
  Integrable_add _ _ hf hg := hf.add hg
  Integrable_smul c _ hf := hf.const_mul c
  Integrable_of_bound f g hg h := hg.mono' Measurable.of_discrete.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using h x)

theorem stationary_chain_drift (π : PMF (ℕ × ℕ)) (hπ : π.bind P.slotLaw = π)
    (f : ℕ × ℕ → ℝ) (hf : Integrable f π.toMeasure) :
    Integrable (fun x => P.twoUserP f x - f x) π.toMeasure ∧
    (∫ x, P.twoUserP f x - f x ∂π.toMeasure) = 0 := by
  obtain ⟨hP, he⟩ := P.stationary_slot_integral π hπ f hf
  exact ⟨hP.sub hf, by rw [integral_sub hP hf, he, sub_self]⟩

/-- A finite-box Foster bound controls the corresponding moment of any invariant law. -/
theorem stationary_integrable_of_foster (π : PMF (ℕ × ℕ)) (hπ : π.bind P.slotLaw = π)
    (W f : ℕ × ℕ → ℝ) (c : ℝ) (R : ℕ) (hc : 0 < c)
    (hW : ∀ x, 0 ≤ W x) (hf : ∀ x, 0 ≤ f x)
    (hdrift : ∀ i j, R < i ∨ R < j → P.twoUserP W (i, j) - W (i, j) ≤ -c * f (i, j)) :
    Integrable f π.toMeasure := by
  let box := (Finset.range (R + 1)).product (Finset.range (R + 1))
  let err := fun x => P.twoUserP W x - W x + c * f x
  let C := ∑ x ∈ box, |err x|
  have hC : 0 ≤ C := Finset.sum_nonneg fun x _ => abs_nonneg (err x)
  have hglobal (x : ℕ × ℕ) : P.twoUserP W x - W x ≤ C - c * f x := by
    by_cases hx : x ∈ box
    · have he : err x ≤ C := (le_abs_self _).trans
        (Finset.single_le_sum (fun y _ => abs_nonneg (err y)) hx)
      dsimp only [err] at he
      linarith only [he]
    · have hout : R < x.1 ∨ R < x.2 := by
        by_contra! hn
        exact hx (by simp [box, hn.1, hn.2])
      linarith only [hC, hdrift x.1 x.2 hout]
  let F := fun (n : ℕ) x => min (W x) (n : ℝ)
  let G := fun (n : ℕ) x => if W x ≤ (n : ℝ) then min (f x) (n : ℝ) else 0
  have hG₀ (n : ℕ) (x : ℕ × ℕ) : 0 ≤ G n x := by
    dsimp only [G]
    split_ifs
    · exact le_min (hf x) (Nat.cast_nonneg _)
    · exact le_rfl
  have hFint (n : ℕ) : Integrable (F n) π.toMeasure := by
    apply (integrable_const (n : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hW x) (Nat.cast_nonneg _))]
    exact min_le_right _ _
  have hGint (n : ℕ) : Integrable (G n) π.toMeasure := by
    apply (integrable_const (n : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hG₀ n x)]
    dsimp only [G]
    split_ifs
    · exact min_le_right _ _
    · exact Nat.cast_nonneg _
  have hcut (n : ℕ) (x : ℕ × ℕ) : P.twoUserP (F n) x - F n x ≤ C - c * G n x := by
    by_cases hx : W x ≤ (n : ℝ)
    · have hp : P.twoUserP (F n) x ≤ P.twoUserP W x := by
        rw [← P.integral_slotLaw, ← P.integral_slotLaw]
        exact integral_mono (P.integrable_slotLaw _ _) (P.integrable_slotLaw _ _)
          (fun y => min_le_left _ _)
      have hGle : G n x ≤ f x := by
        simp only [G, if_pos hx]
        exact min_le_left _ _
      have hF : F n x = W x := min_eq_left hx
      linarith only [hp, hF, hglobal x, mul_le_mul_of_nonneg_left hGle hc.le]
    · have hp : P.twoUserP (F n) x ≤ (n : ℝ) := by
        rw [← P.integral_slotLaw]
        calc
          _ ≤ ∫ _y, (n : ℝ) ∂(P.slotLaw x).toMeasure :=
            integral_mono (P.integrable_slotLaw _ _) (integrable_const _) (fun y => min_le_right _ _)
          _ = _ := by simp only [integral_const, probReal_univ, one_smul]
      simp only [F, G, if_neg hx, min_eq_right (le_of_not_ge hx), mul_zero, sub_zero]
      linarith only [hC, hp]
  have hbound (n : ℕ) : (∫ x, G n x ∂π.toMeasure) ≤ C / c := by
    obtain ⟨hi, hz⟩ := P.stationary_chain_drift π hπ (F n) (hFint n)
    have h := integral_mono hi ((integrable_const C).sub ((hGint n).const_mul c)) (hcut n)
    change (∫ x, P.twoUserP (F n) x - F n x ∂π.toMeasure) ≤
      ∫ x, C - c * G n x ∂π.toMeasure at h
    rw [hz, integral_sub (integrable_const C) ((hGint n).const_mul c),
      integral_const, probReal_univ, one_smul, integral_const_mul] at h
    exact (le_div_iff₀ hc).2 (by linarith only [h])
  have hmono : Monotone (fun n x => ENNReal.ofReal (G n x)) := by
    intro m n hmn x
    apply ENNReal.ofReal_le_ofReal
    by_cases hx : W x ≤ (m : ℝ)
    · have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      simp only [G, if_pos hx, if_pos (hx.trans hmn')]
      exact min_le_min_left _ hmn'
    · simpa only [G, if_neg hx] using hG₀ n x
  have hsup : (fun x => ENNReal.ofReal (f x)) = fun x => ⨆ n, ENNReal.ofReal (G n x) := by
    funext x
    apply le_antisymm
    · obtain ⟨n, hn⟩ := exists_nat_ge (max (W x) (f x))
      exact le_iSup_of_le n (by simp [G, (le_max_left _ _).trans hn, min_eq_left ((le_max_right _ _).trans hn)])
    · apply iSup_le
      intro n
      apply ENNReal.ofReal_le_ofReal
      dsimp only [G]
      split_ifs
      · exact min_le_left _ _
      · exact hf x
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf), hsup, lintegral_iSup (fun _ => Measurable.of_discrete) hmono]
  have hnonnegativeBound (n : ℕ) :
      (∫⁻ x, ENNReal.ofReal (G n x) ∂π.toMeasure) ≤ ENNReal.ofReal (C / c) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hGint n) (ae_of_all _ (hG₀ n))]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  exact (iSup_le hnonnegativeBound).trans_lt ENNReal.ofReal_lt_top

/-- All drift inputs used by the delay identities follow from actual stationary probability. -/
theorem stationaryFosterInput (π : PMF (ℕ × ℕ)) (hπ : π.bind P.slotLaw = π) :
    FosterLyapunovInput (P.stationaryChain π) where
  foster_integrable := P.stationary_integrable_of_foster π hπ
  stationary_drift_zero := P.stationary_chain_drift π hπ

open Lean Elab Command in
run_cmd do
  for n in [``stationary_slot_integral, ``stationaryChain, ``stationary_chain_drift,
      ``stationary_integrable_of_foster, ``stationaryFosterInput] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay.TwoUserParams
