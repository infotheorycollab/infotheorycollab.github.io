import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaPhysicalLimitFlux
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaPhysicalLimitBoundary
import Lean.Util.CollectAxioms

/-! The physical communicating class from empty and its stationary support. -/

open MeasureTheory Filter Finset Set unitInterval
open scoped BigOperators Topology NNReal ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private def ct_phys_edge {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I)
    (q r : AlohaCTState m) : Prop :=
  0 < alohaCTJumpRate (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath 0 p) q r

private theorem ct_dormant_edge {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I)
    (i : Fin m) (hi : rates i = 0) {q r : AlohaCTState m} (hq : q i = 0)
    (hE : ct_phys_edge rates p q r) : r i = 0 := by
  classical
  by_contra hr
  have hZero : alohaCTJumpRate (fun j _ => (rates j : ℝ)) (alohaCTOrdinaryDeath 0 p) q r = 0 := by
    unfold alohaCTJumpRate
    apply Finset.sum_eq_zero
    intro j _
    have hd : alohaCTDeathPoint j q ≠ r := by
      intro he
      apply hr
      rw [← he]
      simp [alohaCTDeathPoint, hq]
    rw [ite_eq_right hd, add_zero]
    split_ifs with hb
    · have hj : j = i := by
        by_contra hn
        apply hr
        rw [← hb]
        simp [alohaCTBirthPoint, hq, Ne.symm hn]
      simp only [hj, hi, NNReal.coe_zero]
    · rfl
  exact (ne_of_gt hE) hZero

private theorem ct_dormant_on_path {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I)
    {q : AlohaCTState m} (h : Relation.ReflTransGen (ct_phys_edge rates p) 0 q) (i : Fin m)
    (hi : rates i = 0) : q i = 0 := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ct_dormant_edge rates p i hi ih hstep

private theorem ct_positive_death_edge {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I)
    (q : AlohaCTState m) (i : Fin m) (hi : 0 < (p i : ℝ)) (hq : 0 < q i)
    (hUnit : ∀ j, j ≠ i → 0 < q j → (p j : ℝ) < 1) :
    ct_phys_edge rates p q (alohaCTDeathPoint i q) := by
  classical
  have hSilence (j : Fin m) (hj : j ≠ i) : 0 < ordinaryAlohaSilence p q j := by
    by_cases hqj : q j = 0
    · simp [ordinaryAlohaSilence, hqj]
    · simpa [ordinaryAlohaSilence, hqj] using sub_pos.mpr (hUnit j hj (Nat.pos_of_ne_zero hqj))
  have hDeath : 0 < alohaCTOrdinaryDeath 0 p i q := by
    unfold alohaCTOrdinaryDeath
    rw [show ((0 : I) : ℝ) = 0 from rfl, sub_zero, one_mul,
      show 1 - ordinaryAlohaSilence p q i = (p i : ℝ) from by simp [ordinaryAlohaSilence, hq.ne']]
    exact mul_pos hi (Finset.prod_pos fun j hj => hSilence j (Finset.mem_erase.mp hj).1)
  let y := alohaCTDeathPoint i q
  let f := fun j => (if alohaCTBirthPoint j q = y then (rates j : ℝ) else 0) +
    (if alohaCTDeathPoint j q = y then alohaCTOrdinaryDeath 0 p j q else 0)
  have hBirth (j : Fin m) : 0 ≤ if alohaCTBirthPoint j q = y then (rates j : ℝ) else 0 :=
    ite_nonneg (rates j).2 le_rfl
  have hf (j : Fin m) : 0 ≤ f j := add_nonneg (hBirth j)
    (ite_nonneg (aloha_ct_physical_death_nonneg p q j) le_rfl)
  have hfi : 0 < f i := by
    unfold f
    rw [ite_eq_left (show alohaCTDeathPoint i q = y from rfl)]
    exact add_pos_of_nonneg_of_pos (hBirth i) hDeath
  exact hfi.trans_le (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i))

private theorem ct_paths_on_active_queues {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I)
    (hAccess : ∀ i, 0 < rates i → 0 < (p i : ℝ))
    (hPair : ∀ i j, i ≠ j → 0 < rates i → 0 < rates j → (p i : ℝ) = 1 → (p j : ℝ) = 1 → False)
    (q : AlohaCTState m) (hq : ∀ i, rates i = 0 → q i = 0) :
    Relation.ReflTransGen (ct_phys_edge rates p) 0 q ∧ Relation.ReflTransGen (ct_phys_edge rates p) q 0 := by
  classical
  have hPath (n : ℕ) : ∀ q : AlohaCTState m, (∑ i, q i) = n → (∀ i, rates i = 0 → q i = 0) →
      Relation.ReflTransGen (ct_phys_edge rates p) 0 q ∧ Relation.ReflTransGen (ct_phys_edge rates p) q 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro q hq hActive
      by_cases hz : q = 0
      · subst q
        exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      · have hBusy : ∃ i, 0 < q i := by
          by_contra! h
          apply hz
          funext i
          exact Nat.eq_zero_of_le_zero (h i)
        have hRate (i : Fin m) (hi : 0 < q i) : 0 < rates i :=
          lt_of_le_of_ne zero_le (fun h => hi.ne' (hActive i h.symm))
        have hChoose : ∃ i, 0 < q i ∧ ∀ j, j ≠ i → 0 < q j → (p j : ℝ) < 1 := by
          by_cases hUnit : ∃ i, 0 < q i ∧ (p i : ℝ) = 1
          · obtain ⟨i, hi, hpi⟩ := hUnit
            exact ⟨i, hi, fun j hji hj => lt_of_le_of_ne (p j).2.2
              (fun hpj => hPair j i hji (hRate j hj) (hRate i hi) hpj hpi)⟩
          · obtain ⟨i, hi⟩ := hBusy
            exact ⟨i, hi, fun j _ hj => lt_of_le_of_ne (p j).2.2 (fun hpj => hUnit ⟨j, hj, hpj⟩)⟩
        obtain ⟨i, hi, hUnit⟩ := hChoose
        let d := alohaCTDeathPoint i q
        have hlt : (∑ j, d j) < n := by
          rw [← hq]
          refine Finset.sum_lt_sum (fun j _ => Nat.sub_le _ _) ⟨i, Finset.mem_univ i, ?_⟩
          simpa [d, alohaCTDeathPoint] using Nat.sub_lt hi Nat.one_pos
        have hdActive (j : Fin m) (hj : rates j = 0) : d j = 0 := by
          simp [d, alohaCTDeathPoint, hActive j hj]
        obtain ⟨hUp, hDown⟩ := ih _ hlt d rfl hdActive
        have hBack : alohaCTBirthPoint i d = q := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [d, alohaCTBirthPoint, alohaCTDeathPoint, Nat.sub_add_cancel hi]
          · simp [d, alohaCTBirthPoint, alohaCTDeathPoint, hj]
        have hb := aloha_ct_physical_positive_birth rates p i d (hRate i hi)
        rw [hBack] at hb
        exact ⟨hUp.tail hb, (Relation.ReflTransGen.single
          (ct_positive_death_edge rates p q i (hAccess i (hRate i hi)) hi hUnit)).trans hDown⟩
  exact hPath _ q rfl hq

private theorem ct_reachable_of_tick_support {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I)
    (n : ℕ) (q : AlohaCTState m) (hq : q ∈ (alohaCTPhysicalTickIterate rates p n).support) :
    Relation.ReflTransGen (ct_phys_edge rates p) 0 q := by
  induction n generalizing q with
  | zero =>
    rw [alohaCTPhysicalTickIterate, PMF.mem_support_pure_iff] at hq
    subst q
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [alohaCTPhysicalTickIterate, PMF.mem_support_bind_iff] at hq
    obtain ⟨r, hr, hrq⟩ := hq
    by_cases h : r = q
    · subst q
      exact ih r hr
    · have hP : 0 < (alohaCTPhysicalTickLaw rates 0 p r q).toReal :=
        ENNReal.toReal_pos hrq ((alohaCTPhysicalTickLaw rates 0 p r).apply_ne_top q)
      rw [aloha_ct_physical_tick_mass, ite_eq_right h, add_zero] at hP
      have hR : 0 < (alohaCTClockRate rates : ℝ) := by unfold alohaCTClockRate; positivity
      exact (ih r hr).tail ((div_pos_iff_of_pos_right hR).mp hP)

/-- Weak convergence from empty gives the actual full stationary
support and communication with empty, including degenerate access rates. -/
theorem aloha_ct_physical_reachable_class_of_weak_limit {m : ℕ} (rates : Fin m → ℝ≥0)
    (p : Fin m → I) (π : ProbabilityMeasure (AlohaCTState m))
    (hWeak : Tendsto (alohaCTEmptyLaw rates 0 p) atTop (𝓝 π)) :
    AlohaCTReachableStationaryClass π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath 0 p) := by
  have hFlux := aloha_ct_physical_flux_of_weak_limit rates p π hWeak
  have hAccess (i : Fin m) (hi : 0 < rates i) : 0 < (p i : ℝ) :=
    aloha_ct_positive_access_of_stationary_flux rates p π hFlux i hi
  have hPair (i j : Fin m) (hij : i ≠ j) (hi : 0 < rates i) (hj : 0 < rates j)
      (hpi : (p i : ℝ) = 1) (hpj : (p j : ℝ) = 1) : False :=
    aloha_ct_no_unit_pair_of_stationary_flux rates p π hFlux hij hi hj hpi hpj
  have hReach (q : AlohaCTState m) (hq : 0 < (π : Measure (AlohaCTState m)).real {q}) :
      Relation.ReflTransGen (ct_phys_edge rates p) 0 q := by
    have hlim := aloha_ct_physical_tick_limit_of_weak_limit rates p π hWeak q
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds hq))
    have hN₀ : 0 < (alohaCTPhysicalTickIterate rates p N q).toReal := hN N le_rfl
    exact ct_reachable_of_tick_support rates p N q (ENNReal.toReal_pos_iff.mp hN₀).1.ne'
  have hDown (q : AlohaCTState m) (hq : Relation.ReflTransGen (ct_phys_edge rates p) 0 q) :
      Relation.ReflTransGen (ct_phys_edge rates p) q 0 :=
    (ct_paths_on_active_queues rates p hAccess hPair q (fun i => ct_dormant_on_path rates p hq i)).2
  have hPos {q r : AlohaCTState m} (h : Relation.ReflTransGen (ct_phys_edge rates p) q r)
      (hq : 0 < (π : Measure (AlohaCTState m)).real {q}) : 0 < (π : Measure (AlohaCTState m)).real {r} := by
    induction h with
    | refl => exact hq
    | tail _ hstep ih => exact aloha_ct_physical_positive_mass_of_edge rates p π hFlux ih hstep
  obtain ⟨q, hq⟩ := aloha_ct_stationary_positive_atom π
  have hZero := hPos (hDown q (hReach q hq)) hq
  exact ⟨fun q => ⟨hReach q, fun h => hPos h hZero⟩, hDown⟩

open Lean Elab Command in
run_cmd do
  let n := ``aloha_ct_physical_reachable_class_of_weak_limit
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
