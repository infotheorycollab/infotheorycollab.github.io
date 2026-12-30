import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.QueueRateBalance
import Lean.Util.CollectAxioms

/-! Zero arrival rates in the stationary moment identities. Positive
single-queue service rules out backlog in a zero-rate coordinate. -/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

private theorem empty_from_zero_service (π : PMF (ℕ × ℕ)) (E F : Set (ℕ × ℕ))
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hz : r*π.toMeasure.real E+s*π.toMeasure.real F=0) :
    π.toMeasure (E ∪ F)=0 := by
  have hEr : 0 ≤ π.toMeasure.real E := measureReal_nonneg
  have hFr : 0 ≤ π.toMeasure.real F := measureReal_nonneg
  have hE : π.toMeasure.real E = 0 := by
    by_contra! h
    have hp := mul_pos hr (lt_of_le_of_ne hEr (Ne.symm h))
    linarith only [hz,hp,mul_nonneg hs.le hFr]
  have hF : π.toMeasure.real F = 0 := by
    rw [hE,mul_zero,zero_add,mul_eq_zero] at hz
    exact hz.resolve_left hs.ne'
  have hE' : π.toMeasure E=0 := (measureReal_eq_zero_iff (measure_ne_top π.toMeasure E)).mp hE
  have hF' : π.toMeasure F=0 := (measureReal_eq_zero_iff (measure_ne_top π.toMeasure F)).mp hF
  exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [hE',hF',add_zero])) bot_le

/-- Each zero-mean arrival coordinate is empty almost surely in any
invariant law of the actual independent-access slot model. -/
theorem aloha_zero_mean_stationary_queue (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure) :
    (((∫ n : ℕ, (n : ℝ) ∂A2.toMeasure)=0) → ∀ᵐ q ∂π.toMeasure, q.1=0) ∧
    (((∫ n : ℕ, (n : ℝ) ∂A3.toMeasure)=0) → ∀ᵐ q ∂π.toMeasure, q.2=0) := by
  obtain ⟨hb2,hb3⟩ := aloha_invariant_arrival_departure_balance P π A2 A3 hinv h2 h3
  obtain ⟨hd2,hd3⟩ := aloha_quadrant_departure_means P π
  letI : IsProbabilityMeasure (alohaServiceMeasure P π) :=
    inferInstanceAs (IsProbabilityMeasure (π.toMeasure.prod (alohaAccessBitsLaw P).toMeasure))
  rw [alohaMomentMeasure, integral_fun_fst (alohaDepartureIndicator 1), probReal_univ,
    one_smul, hd2] at hb2
  rw [alohaMomentMeasure, integral_fun_fst (alohaDepartureIndicator 2), probReal_univ,
    one_smul, hd3] at hb3
  constructor
  · intro hz
    apply ae_iff.mpr
    rw [show {q : ℕ × ℕ | ¬ q.1 = 0} = alohaQuadrant10 ∪ alohaQuadrant11 by
      ext q
      simp only [alohaQuadrant10, alohaQuadrant11, mem_setOf_eq, mem_union]
      omega]
    exact empty_from_zero_service π _ _ P.r2_pos P.s2_pos (hb2.trans hz)
  · intro hz
    apply ae_iff.mpr
    rw [show {q : ℕ × ℕ | ¬ q.2 = 0} = alohaQuadrant01 ∪ alohaQuadrant11 by
      ext q
      simp only [alohaQuadrant01, alohaQuadrant11, mem_setOf_eq, mem_union]
      omega]
    exact empty_from_zero_service π _ _ P.r3_pos P.s3_pos (hb3.trans hz)

/-- The exact cross moment extends to either zero-rate axis in the actual
stationary model. Its zero-queue premise follows from rate balance. -/
theorem aloha_cross_moment_on_arrival_axis (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    {lam2 lam3 : ℝ} (hm2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = lam2)
    (hm3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = lam3) (hz : lam2=0 ∨ lam3=0) :
    P.s3 * (∫ q, if 0 < q.2 then (q.1 : ℝ) else 0 ∂π.toMeasure) +
      P.s2 * (∫ q, if 0 < q.1 then (q.2 : ℝ) else 0 ∂π.toMeasure) =
      lam3 * (∫ q, (q.1 : ℝ) ∂π.toMeasure) +
        lam2 * (∫ q, (q.2 : ℝ) ∂π.toMeasure) - lam2 * lam3 := by
  have hq := aloha_zero_mean_stationary_queue P π A2 A3 hinv h2 h3
  let f := fun q : ℕ × ℕ => if 0 < q.2 then (q.1 : ℝ) else 0
  let g := fun q : ℕ × ℕ => if 0 < q.1 then (q.2 : ℝ) else 0
  have hint (f : ℕ × ℕ → ℝ) (hf : ∀ᵐ q ∂π.toMeasure, f q = 0) :
      (∫ q, f q ∂π.toMeasure)=0 :=
    (integral_congr_ae hf).trans (integral_zero _ _)
  rcases hz with hz | hz
  · have hQ := hq.1 (hm2.trans hz)
    have hF : (∫ q, f q ∂π.toMeasure)=0 := hint _ (hQ.mono fun _ h => by simp [f,h])
    have hG : (∫ q, g q ∂π.toMeasure)=0 := hint _ (hQ.mono fun _ h => by simp [g,h])
    have hI : (∫ q : ℕ × ℕ, (q.1 : ℝ) ∂π.toMeasure)=0 :=
      hint _ (hQ.mono fun _ h => by simp [h])
    change P.s3*(∫ q, f q ∂π.toMeasure)+P.s2*(∫ q, g q ∂π.toMeasure)=_
    simp [hF,hG,hI,hz]
  · have hQ := hq.2 (hm3.trans hz)
    have hF : (∫ q, f q ∂π.toMeasure)=0 := hint _ (hQ.mono fun _ h => by simp [f,h])
    have hG : (∫ q, g q ∂π.toMeasure)=0 := hint _ (hQ.mono fun _ h => by simp [g,h])
    have hI : (∫ q : ℕ × ℕ, (q.2 : ℝ) ∂π.toMeasure)=0 :=
      hint _ (hQ.mono fun _ h => by simp [h])
    change P.s3*(∫ q, f q ∂π.toMeasure)+P.s2*(∫ q, g q ∂π.toMeasure)=_
    simp [hF,hG,hI,hz]

/-- At the zero-load point of the homogeneous ray, all the queue and
arrival moments occurring in the boundary formulas are zero. -/
theorem aloha_zero_homogeneous_moments (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hz2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure)=0)
    (hz3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure)=0) :
    (∫ q, if q.2 = 0 then (q.1 : ℝ) else 0 ∂π.toMeasure)=0 ∧
    (∫ q, if q.1 = 0 then (q.2 : ℝ) else 0 ∂π.toMeasure)=0 ∧
    (∫ q : ℕ × ℕ, (q.1 : ℝ) ∂π.toMeasure)=0 ∧
    (∫ n : ℕ, (n : ℝ)^2 ∂A2.toMeasure)=0 ∧
    (∫ n : ℕ, (n : ℝ)^2 ∂A3.toMeasure)=0 := by
  obtain ⟨hQ2,hQ3⟩ := aloha_zero_mean_stationary_queue P π A2 A3 hinv h2 h3
  have ha (A : PMF ℕ) (hi : Integrable (fun n : ℕ => (n : ℝ)) A.toMeasure)
      (hz : (∫ n : ℕ, (n : ℝ) ∂A.toMeasure)=0) :
      (∫ n : ℕ, (n : ℝ)^2 ∂A.toMeasure)=0 := by
    have h := (integral_eq_zero_iff_of_nonneg (fun n => Nat.cast_nonneg n) hi).1 hz
    calc
      _ = ∫ n : ℕ, (0 : ℝ) ∂A.toMeasure := integral_congr_ae (h.mono fun n hn => by
        have hz : (n : ℝ)=0 := hn
        simp [hz])
      _ = 0 := integral_zero _ _
  refine ⟨?_,?_,?_,ha A2 h2 hz2,ha A3 h3 hz3⟩
  · exact (integral_congr_ae ((hQ2 hz2).mono fun q h => by simp [h])).trans (integral_zero _ _)
  · exact (integral_congr_ae ((hQ3 hz3).mono fun q h => by simp [h])).trans (integral_zero _ _)
  · exact (integral_congr_ae ((hQ2 hz2).mono fun q h => by simp [h])).trans (integral_zero _ _)

open Lean Elab Command in
run_cmd do
  for n in [``aloha_zero_mean_stationary_queue, ``aloha_cross_moment_on_arrival_axis,
      ``aloha_zero_homogeneous_moments] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
