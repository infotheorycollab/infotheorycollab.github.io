import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Equilibrium
import Mathlib.MeasureTheory.Integral.Prod
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open MeasureTheory Set

/-- The LP restricted to finite cost, with a possible infinite potential
on a singular fibre. Whenever c = x carries an atom or the absolute
integral diverges, the positive part is infinite: the negative part is
bounded by twice the (integrable) cost. -/
structure Admissible (μ : Measure ℝ) : Prop where
  support : ∀ᵐ c ∂μ, c ∈ Ico (0:ℝ) 4
  finite : Integrable expense μ
  feasible : ∀ x ∈ Icc (1:ℝ) 2, (∀ᵐ c ∂μ, c ≠ x) → Integrable (kernel x) μ →
    target x ≤ ∫ c, kernel x c ∂μ

theorem expense_pos {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 4) : 0 < expense c := by
  rw [expense_eq hc.2]
  exact Real.log_pos ((one_lt_div (sub_pos.mpr hc.2)).mpr (by linarith [hc.1]))

theorem expense_nonneg {c : ℝ} (hc : c ∈ Ico (0:ℝ) 4) : 0 ≤ expense c := by
  rw [expense_eq hc.2]
  exact Real.log_nonneg ((one_le_div (sub_pos.mpr hc.2)).mpr (by linarith [hc.1]))

theorem Admissible.sfinite {μ : Measure ℝ} (h : Admissible μ) : SFinite μ := by
  let A (n : ℕ) := {c | 1/((n:ℝ)+1) ≤ ‖expense c‖} ∪ (Ioo (0:ℝ) 4)ᶜ
  haveI : SigmaFinite (μ.restrict ({0} : Set ℝ)ᶜ) := by
    refine ⟨⟨A,fun _ => mem_univ _,fun n => ?_,?_⟩⟩
    · rw [Measure.restrict_apply' (measurableSet_singleton _).compl]
      refine lt_of_le_of_lt (measure_mono_ae ?_)
        (h.finite.measure_norm_ge_lt_top (show (0:ℝ) < 1/(n+1:ℝ) by positivity))
      filter_upwards [h.support] with c hc
      rintro ⟨hl|hl,hn⟩
      · exact hl
      exact (hl ⟨lt_of_le_of_ne hc.1 (Ne.symm hn),hc.2⟩).elim
    refine eq_univ_of_forall fun c => mem_iUnion.mpr ?_
    by_cases hc : c ∈ Ioo (0:ℝ) 4
    · obtain ⟨n,hn⟩ := exists_nat_one_div_lt (expense_pos hc)
      exact ⟨n,Or.inl (hn.le.trans (le_abs_self _))⟩
    exact ⟨0,Or.inr hc⟩
  haveI : SFinite (μ.restrict ({0} : Set ℝ)) := by
    rw [Measure.restrict_singleton]
    infer_instance
  exact (Measure.restrict_add_restrict_compl (μ := μ) (measurableSet_singleton 0)) ▸
    (inferInstance : SFinite (μ.restrict {0} + μ.restrict ({0} : Set ℝ)ᶜ))

theorem neg_control {x c : ℝ} (hx : x ∈ Icc (1:ℝ) 2) (hc : c ∈ Ico (0:ℝ) 4) :
    -2*expense c ≤ kernel x c := by
  have hx' := hx.1
  have hu := hc.2
  have hl := hc.1
  have hp := expense_nonneg hc
  unfold kernel
  rcases le_or_gt |x-c| x with h|h
  · rcases (abs_nonneg (x-c)).eq_or_lt with he|he
    · rw [← he,Real.log_zero]
      linarith [Real.log_nonneg hx']
    linarith [Real.log_le_log he h]
  have he : 2 < c := by
    rw [lt_abs] at h
    rcases h with h|h <;> linarith
  have hg : log 2 ≤ expense c := by
    rw [expense_eq hu]
    exact Real.log_le_log (by norm_num) ((le_div_iff₀ (sub_pos.mpr hu)).mpr (by linarith))
  have hm : |x-c| ≤ 2^2 := by rw [abs_le];constructor <;> linarith [hx.2]
  have hr := Real.log_le_log (zero_lt_one.trans_le (hx'.trans h.le)) hm
  rw [Real.log_pow] at hr
  norm_num only [Nat.cast_ofNat] at hr
  linarith [Real.log_nonneg hx']

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.expense_pos, ``Carleman.expense_nonneg, ``Carleman.Admissible.sfinite, ``Carleman.neg_control] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
