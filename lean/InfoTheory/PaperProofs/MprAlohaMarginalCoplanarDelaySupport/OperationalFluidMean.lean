import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalFluidTail
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.FluidScaledBacklogMoment
import Lean.Util.CollectAxioms

/-! Uniform integrability and expected finite-horizon drift for persistent MPR ALOHA. -/

noncomputable section

open MeasureTheory Set Finset Filter
open scoped BigOperators Topology MeasureTheory

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

theorem mpr_potential_nonneg {N : ℕ} [NeZero N] (P : MarginalProfile N)
    (q : Fin N → ℝ) (hq : ∀ i, 0 ≤ q i) : 0 ≤ P.lyapV q := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin N))
  exact (hq i).trans (mpr_lyapV_ge_coordinate P q hq i)

private theorem mpr_potential_over_path {N : ℕ} [NeZero N] (P : MarginalProfile N)
    (C : MprChannel N) (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (q : Fin N → ℕ) (L : ℕ)
    (h : List (MprSlot N)) (hh : h ∈ (mprHistoryLaw C arrivals p hp q L).support) :
    let A := fun k => ∑ i, (mprSlotArrival (mprRecordedSlot L k h) i : ℝ)
    let D := 1 + ∑ i, ∑ j, P.aMat i j
    P.lyapV (fun i => (mprRecordedQueue q L L h i : ℝ)) ≤
      D * (P.lyapV (fun i => (q i : ℝ)) + ∑ k ∈ range L, A k) := by
  let A := fun k => ∑ i, (mprSlotArrival (mprRecordedSlot L k h) i : ℝ)
  let D := 1 + ∑ i, ∑ j, P.aMat i j
  let r := P.lyapV (fun i => (q i : ℝ))
  have hA (k : ℕ) : 0 ≤ A k := sum_nonneg fun i _ => Nat.cast_nonneg _
  have hr : 0 ≤ r := mpr_potential_nonneg P _ fun i => Nat.cast_nonneg _
  have hpoint (i : Fin N) : (mprRecordedQueue q L L h i : ℝ) ≤ r + ∑ k ∈ range L, A k := by
    apply (mprRecordedQueue_le_arrivals C arrivals p hp q L L le_rfl h hh i).trans
    exact add_le_add (mpr_lyapV_ge_coordinate P _ (fun _ => Nat.cast_nonneg _) i)
      (sum_le_sum fun k _ => Finset.single_le_sum (fun j _ => Nat.cast_nonneg _) (mem_univ i))
  unfold MarginalProfile.lyapV
  apply sup'_le
  intro i _
  unfold MarginalProfile.L
  calc
    _ ≤ ∑ j, P.aMat i j * (r + ∑ k ∈ range L, A k) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpoint j) (P.aMat_nonneg i j)
    _ = (∑ j, P.aMat i j) * (r + ∑ k ∈ range L, A k) := by rw [sum_mul]
    _ ≤ D * (r + ∑ k ∈ range L, A k) := by
      have hi : (∑ j, P.aMat i j) ≤ ∑ i, ∑ j, P.aMat i j :=
        Finset.single_le_sum (fun a _ => sum_nonneg fun b _ => P.aMat_nonneg a b) (mem_univ i)
      exact mul_le_mul_of_nonneg_right (by dsimp [D]; linarith only [hi])
        (add_nonneg hr (sum_nonneg fun k _ => hA k))

private def mprTotalArrivals {N : ℕ} (a : Fin N → ℕ) : ℝ :=
  ∑ i, (a i : ℝ)

private def mprRecordedTotalArrivals {N : ℕ} (L k : ℕ) (h : List (MprSlot N)) : ℝ :=
  mprTotalArrivals (mprSlotArrival (mprRecordedSlot L k h))

private theorem mpr_recorded_arrival_preserving {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (q : Fin N → ℕ) (L k : ℕ) (hk : k < L) :
    MeasurePreserving (fun h => mprSlotArrival (mprRecordedSlot L k h))
      (mprHistoryLaw C arrivals p hp q L).toMeasure arrivals.toMeasure := by
  refine ⟨Measurable.of_discrete, ?_⟩
  have he : k + 1 + (L - (k + 1)) = L := by omega
  have hslot := mprHistoryLaw_arrival_marginal C arrivals p hp q k (L - (k + 1))
  simp only [he] at hslot
  rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
  change ((mprHistoryLaw C arrivals p hp q L).map
    (fun h => mprSlotArrival ((h.drop (L - (k + 1))).headD default))).toMeasure = _
  rw [hslot]

private theorem mpr_total_arrival_square_integrable {N : ℕ} (arrivals : PMF (Fin N → ℕ))
    (hArr : ∀ i : Fin N, MemLp (fun a : Fin N → ℕ => (a i : ℝ)) 2 arrivals.toMeasure) :
    Integrable (fun a => mprTotalArrivals a ^ 2) arrivals.toMeasure := by
  let total (a : Fin N → ℕ) : ℝ := ∑ i : Fin N, (a i : ℝ)
  have hs : MemLp total 2 arrivals.toMeasure := by
    simpa only [total, Finset.sum_apply] using memLp_finsetSum univ (fun i _ => hArr i)
  exact hs.integrable_sq

set_option maxHeartbeats 500000 in
private theorem mpr_recorded_total_arrival_second_moment {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (hArr : ∀ i : Fin N, MemLp (fun a : Fin N → ℕ => (a i : ℝ)) 2 arrivals.toMeasure)
    (q : Fin N → ℕ) (L k : ℕ) (hk : k < L) :
    let μ := (mprHistoryLaw C arrivals p hp q L).toMeasure
    Integrable (fun h => mprRecordedTotalArrivals L k h ^ 2) μ ∧
      (∫ h, mprRecordedTotalArrivals L k h ^ 2 ∂μ) =
        ∫ a, mprTotalArrivals a ^ 2 ∂arrivals.toMeasure := by
  let μ := (mprHistoryLaw C arrivals p hp q L).toMeasure
  let pull (h : List (MprSlot N)) := mprSlotArrival (mprRecordedSlot L k h)
  let f (a : Fin N → ℕ) := mprTotalArrivals a ^ 2
  have hpull : MeasurePreserving pull μ arrivals.toMeasure :=
    mpr_recorded_arrival_preserving C arrivals p hp q L k hk
  have hf : Integrable f arrivals.toMeasure := mpr_total_arrival_square_integrable arrivals hArr
  change Integrable (f ∘ pull) μ ∧ (∫ h, f (pull h) ∂μ) = ∫ a, f a ∂arrivals.toMeasure
  refine ⟨hpull.integrable_comp_of_integrable hf, ?_⟩
  have hmap : AEStronglyMeasurable f (μ.map pull) := Measurable.of_discrete.aestronglyMeasurable
  rw [← hpull.map_eq, integral_map hpull.aemeasurable hmap]

set_option maxHeartbeats 800000 in
private theorem mpr_recorded_scaled_backlog_moment {N : ℕ} [NeZero N] (P : MarginalProfile N)
    (C : MprChannel N) (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (hArr : ∀ i : Fin N, MemLp (fun a : Fin N → ℕ => (a i : ℝ)) 2 arrivals.toMeasure)
    (q : Fin N → ℕ) (L : ℕ) (r T : ℝ) (hr : 0 < r) (hT : 0 ≤ T)
    (hVle : P.lyapV (fun i => (q i : ℝ)) ≤ r) (hL : (L : ℝ) / r ≤ T) :
    let μ := (mprHistoryLaw C arrivals p hp q L).toMeasure
    let V (h : List (MprSlot N)) := P.lyapV (fun i => (mprRecordedQueue q L L h i : ℝ))
    let D := 1 + ∑ i, ∑ j, P.aMat i j
    let B := ∫ a, mprTotalArrivals a ^ 2 ∂arrivals.toMeasure
    Integrable (fun h => (V h / r) ^ 2) μ ∧
      (∫ h, (V h / r) ^ 2 ∂μ) ≤ 2 * D ^ 2 * (1 + T ^ 2 * B) := by
  classical
  let law := mprHistoryLaw C arrivals p hp q L
  let μ := law.toMeasure
  let V (h : List (MprSlot N)) := P.lyapV (fun i => (mprRecordedQueue q L L h i : ℝ))
  let V' (h : List (MprSlot N)) := if h ∈ law.support then V h else 0
  let D := 1 + ∑ i, ∑ j, P.aMat i j
  let B := ∫ a, mprTotalArrivals a ^ 2 ∂arrivals.toMeasure
  have hD : 0 ≤ D :=
    add_nonneg zero_le_one (sum_nonneg fun i _ => sum_nonneg fun j _ => P.aMat_nonneg i j)
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have ha (k : ℕ) (h : List (MprSlot N)) : 0 ≤ mprRecordedTotalArrivals L k h := by
    unfold mprRecordedTotalArrivals mprTotalArrivals
    exact sum_nonneg fun i _ => Nat.cast_nonneg _
  have hv (h : List (MprSlot N)) : 0 ≤ V' h := by
    unfold V'
    split
    · exact mpr_potential_nonneg P _ (fun _ => Nat.cast_nonneg _)
    · exact le_rfl
  have hEnv (h : List (MprSlot N)) :
      V' h ≤ D * (r + ∑ k ∈ range L, mprRecordedTotalArrivals L k h) := by
    by_cases hh : h ∈ law.support
    · simpa only [V', if_pos hh, V, mprRecordedTotalArrivals, mprTotalArrivals] using
        (mpr_potential_over_path P C arrivals p hp q L h hh).trans
          (mul_le_mul_of_nonneg_left (add_le_add hVle le_rfl) hD)
    · simp only [V', if_neg hh]
      exact mul_nonneg hD (add_nonneg hr.le (sum_nonneg fun k _ => ha k h))
  have hA (k : ℕ) (hk : k < L) :
      Integrable (fun h => mprRecordedTotalArrivals L k h ^ 2) μ ∧
        (∫ h, mprRecordedTotalArrivals L k h ^ 2 ∂μ) = B :=
    mpr_recorded_total_arrival_second_moment C arrivals p hp hArr q L k hk
  obtain ⟨h₂, hb⟩ := fluid_scaled_backlog_second_moment μ (mprRecordedTotalArrivals L) V' L
    hr hT hD hB hL Measurable.of_discrete.aestronglyMeasurable ha hv hEnv
    (fun k hk => (hA k hk).1) (fun k hk => (hA k hk).2.le)
  have hEq : (fun h => (V' h / r) ^ 2) =ᵐ[μ] (fun h => (V h / r) ^ 2) := by
    filter_upwards [mpr_history_ae_support law] with h hh
    simp only [V', if_pos hh]
  exact ⟨h₂.congr hEq, (integral_congr_ae (Filter.EventuallyEq.symm hEq)).trans_le hb⟩

private theorem mpr_terminal_queue_preserving {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (q : Fin N → ℕ) (L : ℕ) :
    MeasurePreserving (mprRecordedQueue q L L) (mprHistoryLaw C arrivals p hp q L).toMeasure
      (mprQueueLawFrom C arrivals p hp q L).toMeasure := by
  refine ⟨Measurable.of_discrete, ?_⟩
  have he : mprRecordedQueue q L L = mprHistoryQueue q := by
    funext h
    simp [mprRecordedQueue]
  rw [he, PMF.toMeasure_map _ _ Measurable.of_discrete, mprHistoryLaw_map_queue]

/-- On bounded scaled horizons the squared normalized potential has a
uniform integral bound. -/
theorem mpr_persistent_scaled_second_moment {N : ℕ} [NeZero N] (P : MarginalProfile N)
    (C : MprChannel N) (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (hArr : ∀ i : Fin N, MemLp (fun a : Fin N → ℕ => (a i : ℝ)) 2 arrivals.toMeasure)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : Fin N → ℕ) (L : ℕ) (r : ℝ),
      0 < r → P.lyapV (fun i => (q i : ℝ)) ≤ r → (L : ℝ) / r ≤ T →
      let μ := (mprQueueLawFrom C arrivals p hp q L).toMeasure
      let f (Q : Fin N → ℕ) := P.lyapV (fun i => (Q i : ℝ)) / r
      Integrable (fun Q => f Q ^ 2) μ ∧ (∫ Q, f Q ^ 2 ∂μ) ≤ K := by
  let D := 1 + ∑ i, ∑ j, P.aMat i j
  let B := ∫ a, mprTotalArrivals a ^ 2 ∂arrivals.toMeasure
  let K := 2 * D ^ 2 * (1 + T ^ 2 * B)
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  refine ⟨K, by positivity, fun q L r hr hVle hL => ?_⟩
  let μ := (mprHistoryLaw C arrivals p hp q L).toMeasure
  let ν := (mprQueueLawFrom C arrivals p hp q L).toMeasure
  let f (Q : Fin N → ℕ) := (P.lyapV (fun i => (Q i : ℝ)) / r) ^ 2
  let readQueue := mprRecordedQueue q L L
  have hpull : MeasurePreserving readQueue μ ν :=
    mpr_terminal_queue_preserving C arrivals p hp q L
  have hpath : Integrable (f ∘ readQueue) μ ∧ (∫ h, f (readQueue h) ∂μ) ≤ K :=
    mpr_recorded_scaled_backlog_moment P C arrivals p hp hArr q L r T hr hT hVle hL
  have hInt : Integrable f ν :=
    (hpull.integrable_comp Measurable.of_discrete.aestronglyMeasurable).1 hpath.1
  have hi : (∫ Q, f Q ∂ν) = ∫ h, f (readQueue h) ∂μ := by
    rw [← hpull.map_eq]
    exact integral_map hpull.aemeasurable Measurable.of_discrete.aestronglyMeasurable
  exact ⟨hInt, hi.trans_le hpath.2⟩

/-- A fixed finite observation rule yields expected contraction outside a
bounded queue-potential sublevel set. -/
theorem mpr_persistent_expected_contraction {N : ℕ} [NeZero N] (C : MprChannel N)
    (hpos : C.StrictlyPositiveMarginals) (hmono : C.InterferenceMonotone)
    (hA : (MarginalProfile.ofChannel C hpos hmono).CondA)
    (hB : (MarginalProfile.ofChannel C hpos hmono).CondB)
    (arrivals : PMF (Fin N → ℕ)) (hArr : ∀ i : Fin N,
      MemLp (fun a : Fin N → ℕ => (a i : ℝ)) 2 arrivals.toMeasure)
    (hδ : 0 < 1 - (MarginalProfile.ofChannel C hpos hmono).lyapV
      (fun i => ∫ a, (a i : ℝ) ∂arrivals.toMeasure)) :
    let P := MarginalProfile.ofChannel C hpos hmono
    let lam := fun i => ∫ a, (a i : ℝ) ∂arrivals.toMeasure
    let T := 2 / (1 - P.lyapV lam)
    let V := fun Q : Fin N → ℕ => P.lyapV (fun i => (Q i : ℝ))
    let hp : ∀ _i : Fin N, (1 : ℝ) ∈ Set.Icc 0 1 := fun _ => ⟨zero_le_one, le_rfl⟩
    ∃ R : ℝ, 0 < R ∧ ∀ q, R < V q →
      (∫ Q, V Q ∂(mprQueueLawFrom C arrivals (fun _ => 1) hp q ⌊V q * T⌋₊).toMeasure) ≤ V q / 2 := by
  let P := MarginalProfile.ofChannel C hpos hmono
  let lam (i : Fin N) := ∫ a, (a i : ℝ) ∂arrivals.toMeasure
  let T := 2 / (1 - P.lyapV lam)
  let V (Q : Fin N → ℕ) := P.lyapV (fun i => (Q i : ℝ))
  let hp : ∀ _i : Fin N, (1 : ℝ) ∈ Set.Icc 0 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  let μ (q : Fin N → ℕ) := (mprQueueLawFrom C arrivals (fun _ => 1) hp q ⌊V q * T⌋₊).toMeasure
  have hT : 0 < T := div_pos (by norm_num) hδ
  rcases mpr_persistent_scaled_second_moment P C arrivals (fun _ => 1) hp hArr T hT.le with
    ⟨K, hK, hK₂⟩
  apply fluid_mean_contraction V (fun q => ∫ Q, V Q ∂μ q)
  intro qs hdiv
  obtain ⟨j, hj⟩ := eventually_atTop.mp (tendsto_atTop.mp hdiv 1)
  apply (tendsto_add_atTop_iff_nat j).1
  let q (n : ℕ) := qs (n+j)
  have hR (n : ℕ) : 1 ≤ V (q n) := hj (n+j) (by omega)
  have hrAtTop : Tendsto (fun n => V (q n)) atTop atTop :=
    (tendsto_add_atTop_iff_nat j).2 hdiv
  let X (n : ℕ) (Q : Fin N → ℕ) := V Q / V (q n)
  have hS (n : ℕ) :
      Integrable (fun Q => X n Q ^ 2) (μ (q n)) ∧
        (∫ Q, X n Q ^ 2 ∂μ (q n)) ≤ K := by
    apply hK₂ (q n) ⌊V (q n) * T⌋₊ (V (q n)) (zero_lt_one.trans_le (hR n)) le_rfl
    apply (div_le_iff₀ (zero_lt_one.trans_le (hR n))).2
    simpa only [mul_comm T] using Nat.floor_le
      (mul_nonneg (zero_le_one.trans (hR n)) hT.le)
  have htail := mpr_persistent_terminal_tail C hpos hmono hA hB arrivals hArr hδ q hR hrAtTop
  letI : ∀ n, IsProbabilityMeasure (μ (q n)) := fun n =>
    show IsProbabilityMeasure (mprQueueLawFrom C arrivals (fun _ => 1) hp (q n)
      ⌊V (q n) * T⌋₊).toMeasure from inferInstance
  have hmean := tendsto_mean_zero_of_uniform_second_moment (fun n => μ (q n)) X
    (fun _ => Measurable.of_discrete)
    (fun n Q => div_nonneg (mpr_potential_nonneg P _ fun _ => Nat.cast_nonneg _)
      (zero_le_one.trans (hR n))) (fun n => (hS n).1) hK (fun n => (hS n).2) htail
  simpa only [X, integral_div, q] using hmean

open Lean Elab Command in
run_cmd do
  for n in #[``mpr_potential_nonneg, ``mpr_persistent_scaled_second_moment, ``mpr_persistent_expected_contraction] do
    let extra := (← Lean.collectAxioms n).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
