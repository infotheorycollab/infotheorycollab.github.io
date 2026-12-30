import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.TrialLaw

/-! The dephased lag equals the real parity difference of defect counts. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter
noncomputable section

variable {μ : ProbabilityMeasure Paths} (hs : ShiftStationary μ) (hl : LegalPaths μ)
local notation "M" => (μ : Measure Paths)

include hl in
lemma count_parity (k : ℕ) :
    (fromPaths μ hs).r k = hitProb μ Set.univ 0 k Even-hitProb μ Set.univ 0 k Odd := by
  let P := countHit Set.univ 0 k Even
  let Q := countHit Set.univ 0 k Odd
  have hp : MeasurableSet P := history_le _ _ (countHit_meas (a := 0) MeasurableSet.univ k Even)
  have hq : MeasurableSet Q := history_le _ _ (countHit_meas (a := 0) MeasurableSet.univ k Odd)
  have hr : Realizes (fromPaths μ hs) μ := fun a n => (hs a n).trans (windowLaw_measure μ n).symm
  rw [← av_lagSpin _ (Nat.lt_succ_self k),← integral_realized hr 0]
  calc
    _ = ∫ z, (P.indicator (fun _ => (1:ℝ)) z-Q.indicator (fun _ => (1:ℝ)) z) ∂M := by
      apply integral_congr_ae
      filter_upwards [hl] with z hz
      have he := phase_eq (fun j (x : Paths) => x j) z hz k
      have h1 : lagSpin k (readWindow 0 (k+1) z) = phase (fun j (x : Paths) => x j) k z := by
        simp only [lagSpin,bitAt,dif_pos (show k < k+1 by omega),
          dif_pos (show 0 < k+1 by omega),readWindow,zero_add,Nat.cast_zero,phase]
        cases z 0 <;> cases z k <;> simp [spin]
      rw [h1,he]
      have hh : edgeCount 0 k z = defects (fun j (x : Paths) => x j) z k := by
        simp only [edgeCount,zero_add]
      rcases Nat.even_or_odd (edgeCount 0 k z) with h|h
      · have hu : ¬Odd (edgeCount 0 k z) := by simpa using h
        rw [← hh,h.neg_one_pow]
        simp [P,Q,countHit,Set.indicator,h,hu]
      have hu : ¬Even (edgeCount 0 k z) := by simpa using h
      rw [← hh,h.neg_one_pow]
      simp [P,Q,countHit,Set.indicator,h,hu]
    _ = _ := by
      rw [integral_sub ((integrable_const _).indicator hp) ((integrable_const _).indicator hq),
        integral_indicator hp,integral_indicator hq,setIntegral_const,setIntegral_const,
        smul_eq_mul,smul_eq_mul,mul_one,mul_one]
      rfl

include hl in
lemma count_corr_bound {q e : ℝ} (h : PairControl μ q e) (k : ℕ) :
    |(fromPaths μ hs).r k-(1-2*q)^(k/2)| ≤
      2*(4*((k/2:ℕ):ℝ)*e+(fromPaths μ hs).bias) := by
  have ha := count_compare hs hl h (a := 0) MeasurableSet.univ k Even
  have hb := count_compare hs hl h (a := 0) MeasurableSet.univ k Odd
  rw [count_parity hs hl,← trial_parity]
  rw [probReal_univ,one_mul,abs_le] at ha hb
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

end
run_cmd do
  for result in #[``count_parity, ``count_corr_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
