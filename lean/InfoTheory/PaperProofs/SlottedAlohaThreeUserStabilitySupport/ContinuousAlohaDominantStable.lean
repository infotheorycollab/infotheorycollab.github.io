import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaDominantUniqueness
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaDominantWeakFlux
import Lean.Util.CollectAxioms

/-! Stable dominant queues have a unique associated stationary law. -/

open MeasureTheory Filter Finset unitInterval
open scoped BigOperators Topology NNReal ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem ct_unit_dominant_death_zero {m : ℕ} (p₁ : I) (p : Fin m → I)
    (h₁ : (p₁ : ℝ) = 1) (i : Fin m) (q : AlohaCTState m) : alohaCTOrdinaryDeath p₁ p i q = 0 := by
  simp [alohaCTOrdinaryDeath, h₁]

private theorem ct_unit_dominant_stationary_rates_zero {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (h₁ : (p₁ : ℝ) = 1)
    (π : ProbabilityMeasure (AlohaCTState m))
    (hFlux : AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p)) :
    ∀ i, rates i = 0 := by
  classical
  intro i
  by_contra hi
  let μ := (π : Measure (AlohaCTState m))
  let L := ∑ j, (rates j : ℝ)
  let Q := fun q : AlohaCTState m => ∑ j, q j
  have hRate : 0 < (rates i : ℝ) := lt_of_le_of_ne (rates i).2 (by exact_mod_cast Ne.symm hi)
  have hL : 0 < L := hRate.trans_le (Finset.single_le_sum (fun j _ => (rates j).2) (Finset.mem_univ i))
  have hDeath := ct_unit_dominant_death_zero p₁ p h₁
  have hBirth (q : AlohaCTState m) (j : Fin m) : Q (alohaCTBirthPoint j q) = Q q + 1 := by
    simp [Q, alohaCTBirthPoint, Finset.sum_add_distrib]
  have hZero (n : ℕ) : ∀ q : AlohaCTState m, Q q = n → μ.real {q} = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro q hq
      have hIn (x : AlohaCTState m) :
          μ.real {x} * alohaCTJumpRate (fun j _ => (rates j : ℝ)) (alohaCTOrdinaryDeath p₁ p) x q = 0 := by
        by_cases hx : Q x < n
        · rw [ih _ hx x rfl, zero_mul]
        · have hJ : alohaCTJumpRate (fun j _ => (rates j : ℝ)) (alohaCTOrdinaryDeath p₁ p) x q = 0 := by
            unfold alohaCTJumpRate
            apply Finset.sum_eq_zero
            intro j _
            have hn : alohaCTBirthPoint j x ≠ q := by
              intro he
              have hh := (hBirth x j).symm.trans ((congrArg Q he).trans hq)
              exact hx (by omega)
            simp [hn, hDeath]
          rw [hJ, mul_zero]
      have hS : (∑' x, μ.real {x} * alohaCTJumpRate (fun j _ => (rates j : ℝ))
          (alohaCTOrdinaryDeath p₁ p) x q) = 0 := by
        simp_rw [hIn]
        exact tsum_zero
      have h := hFlux q
      change (∑' x, μ.real {x} * alohaCTJumpRate (fun j _ => (rates j : ℝ))
        (alohaCTOrdinaryDeath p₁ p) x q) = μ.real {q} * ∑ j, ((rates j : ℝ) + alohaCTOrdinaryDeath p₁ p j q) at h
      rw [hS] at h
      simp only [hDeath, add_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_right hL.ne'
  obtain ⟨q, hq⟩ := aloha_ct_stationary_positive_atom π
  exact hq.ne' (hZero (Q q) q rfl)

private theorem ct_dominant_normalized_flux {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (hc : (p₁ : ℝ) < 1)
    (π : ProbabilityMeasure (AlohaCTState m))
    (hFlux : AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p)) :
    let b := fun i : Fin m => (rates i : ℝ) / (1 - (p₁ : ℝ))
    AlohaCTStationaryFlux π (fun i _ => b i) (alohaCTOrdinaryDeath 0 p) := by
  intro b y
  let μ := (π : Measure (AlohaCTState m))
  let c := 1 - (p₁ : ℝ)
  let J₁ := alohaCTJumpRate (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p)
  let J₀ := alohaCTJumpRate (fun i _ => b i) (alohaCTOrdinaryDeath 0 p)
  have hc₀ : 0 < c := sub_pos.mpr hc
  have hB (i : Fin m) : (rates i : ℝ) = c * b i := (mul_div_cancel₀ _ hc₀.ne').symm
  have hD (i : Fin m) (q : AlohaCTState m) :
      alohaCTOrdinaryDeath p₁ p i q = c * alohaCTOrdinaryDeath 0 p i q := by
    unfold c alohaCTOrdinaryDeath
    rw [show ((0 : I) : ℝ) = 0 from rfl, sub_zero, one_mul]
  have hJ (x y : AlohaCTState m) : J₁ x y = c * J₀ x y := by
    unfold J₁ J₀ alohaCTJumpRate
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ((if alohaCTBirthPoint i x = y then (rates i : ℝ) else 0) +
        if alohaCTDeathPoint i x = y then alohaCTOrdinaryDeath p₁ p i x else 0) =
      c * ((if alohaCTBirthPoint i x = y then b i else 0) +
        if alohaCTDeathPoint i x = y then alohaCTOrdinaryDeath 0 p i x else 0)
    rw [hB i, hD i x]
    by_cases hb : alohaCTBirthPoint i x = y <;> by_cases hd : alohaCTDeathPoint i x = y <;>
      simp [hb, hd, mul_add]
  have hSum : (∑ i, ((rates i : ℝ) + alohaCTOrdinaryDeath p₁ p i y)) =
      c * ∑ i, (b i + alohaCTOrdinaryDeath 0 p i y) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hB i, hD i y, mul_add]
  change (∑' x, μ.real {x} * J₀ x y) = μ.real {y} * ∑ i, (b i + alohaCTOrdinaryDeath 0 p i y)
  apply mul_left_cancel₀ hc₀.ne'
  calc
    _ = ∑' x, μ.real {x} * J₁ x y := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro x
      rw [hJ]
      ring
    _ = μ.real {y} * (∑ i, ((rates i : ℝ) + alohaCTOrdinaryDeath p₁ p i y)) := hFlux y
    _ = _ := by rw [hSum]; ring

private theorem ct_dominant_dormant_on_path {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) {q : AlohaCTState m} (hPath : alohaCTReachableFromEmpty rates p₁ p q)
    (i : Fin m) (hi : rates i = 0) : q i = 0 := by
  classical
  induction hPath with
  | refl => rfl
  | @tail x y _ hEdge ih =>
    by_contra hy
    have hZero : alohaCTJumpRate (fun j _ => (rates j : ℝ)) (alohaCTOrdinaryDeath p₁ p) x y = 0 := by
      unfold alohaCTJumpRate
      apply Finset.sum_eq_zero
      intro j _
      have hd : alohaCTDeathPoint j x ≠ y := by
        intro he
        apply hy
        rw [← he]
        simp [alohaCTDeathPoint, ih]
      rw [ite_eq_right hd, add_zero]
      split_ifs with hb
      · have hj : j = i := by
          by_contra hn
          apply hy
          rw [← hb]
          simp [alohaCTBirthPoint, ih, Ne.symm hn]
        simp only [hj, hi, NNReal.coe_zero]
      · rfl
    exact (ne_of_gt hEdge) hZero

private theorem ct_dominant_has_drain_path {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) (h₁ : (p₁ : ℝ) < 1)
    (hAccess : ∀ i, 0 < rates i → 0 < (p i : ℝ))
    (hPair : ∀ i j, i ≠ j → 0 < rates i → 0 < rates j → (p i : ℝ) = 1 → (p j : ℝ) = 1 → False)
    (q : AlohaCTState m) (hq : ∀ i, rates i = 0 → q i = 0) :
    Relation.ReflTransGen (alohaCTPhysicalEdge rates p₁ p) q 0 := by
  classical
  let Q := fun q : AlohaCTState m => ∑ i, q i
  have hPath (n : ℕ) : ∀ q : AlohaCTState m, Q q = n → (∀ i, rates i = 0 → q i = 0) →
      Relation.ReflTransGen (alohaCTPhysicalEdge rates p₁ p) q 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro q hq hActive
      by_cases hz : q = 0
      · subst q
        exact Relation.ReflTransGen.refl
      have hBusy : ∃ i, 0 < q i := by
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
      have hD₀ (j : Fin m) : 0 ≤ alohaCTOrdinaryDeath p₁ p j q := by
        unfold alohaCTOrdinaryDeath
        rw [← aloha_ct_departure_rate]
        exact measureReal_nonneg
      have hd : 0 < alohaCTOrdinaryDeath p₁ p i q := by
        have hs (j : Fin m) (hj : j ≠ i) : 0 < ordinaryAlohaSilence p q j := by
          by_cases hqj : q j = 0
          · simp [ordinaryAlohaSilence, hqj]
          · simpa [ordinaryAlohaSilence, hqj] using sub_pos.mpr (hUnit j hj (Nat.pos_of_ne_zero hqj))
        unfold alohaCTOrdinaryDeath
        rw [show 1 - ordinaryAlohaSilence p q i = (p i : ℝ) from by simp [ordinaryAlohaSilence, hi.ne']]
        exact mul_pos (sub_pos.mpr h₁) (mul_pos (hAccess i (hRate i hi))
          (Finset.prod_pos fun j hj => hs j (Finset.mem_erase.mp hj).1))
      let f := fun j => (if alohaCTBirthPoint j q = d then (rates j : ℝ) else 0) +
        (if alohaCTDeathPoint j q = d then alohaCTOrdinaryDeath p₁ p j q else 0)
      have hF₀ (j : Fin m) : 0 ≤ f j := add_nonneg (ite_nonneg (rates j).2 le_rfl) (ite_nonneg (hD₀ j) le_rfl)
      have hFi : 0 < f i := by
        unfold f
        rw [ite_eq_left (show alohaCTDeathPoint i q = d from rfl)]
        exact add_pos_of_nonneg_of_pos (ite_nonneg (rates i).2 le_rfl) hd
      have hEdge : alohaCTPhysicalEdge rates p₁ p q d := hFi.trans_le
        (Finset.single_le_sum (fun j _ => hF₀ j) (Finset.mem_univ i))
      have hlt : Q d < n := by
        rw [← hq]
        refine Finset.sum_lt_sum (fun j _ => Nat.sub_le _ _) ⟨i, Finset.mem_univ i, ?_⟩
        simpa [d, alohaCTDeathPoint] using Nat.sub_lt hi Nat.one_pos
      have hdActive (j : Fin m) (hj : rates j = 0) : d j = 0 := by
        simp [d, alohaCTDeathPoint, hActive j hj]
      exact (Relation.ReflTransGen.single hEdge).trans (ih _ hlt d rfl hdActive)
  exact hPath _ q rfl hq

/-- A stationary dominant system communicates back to empty from every
state reachable from empty, for every dominant access probability. -/
theorem aloha_ct_dominant_reachable_returns_of_flux {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (π : ProbabilityMeasure (AlohaCTState m))
    (hFlux : AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p))
    (q : AlohaCTState m) (hReach : alohaCTReachableFromEmpty rates p₁ p q) :
    Relation.ReflTransGen (alohaCTPhysicalEdge rates p₁ p) q 0 := by
  by_cases hOne : (p₁ : ℝ) = 1
  · have hRates := ct_unit_dominant_stationary_rates_zero rates p₁ p hOne π hFlux
    have hDeath := ct_unit_dominant_death_zero p₁ p hOne
    induction hReach with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hEdge _ =>
      unfold alohaCTPhysicalEdge alohaCTJumpRate at hEdge
      simp [hRates, hDeath] at hEdge
  · have h₁ : (p₁ : ℝ) < 1 := lt_of_le_of_ne p₁.2.2 hOne
    have hc : 0 < 1 - (p₁ : ℝ) := sub_pos.mpr h₁
    let b := fun i : Fin m => (⟨(rates i : ℝ) / (1 - (p₁ : ℝ)), div_nonneg (rates i).2 hc.le⟩ : ℝ≥0)
    have hNorm : AlohaCTStationaryFlux π (fun i _ => (b i : ℝ)) (alohaCTOrdinaryDeath 0 p) :=
      ct_dominant_normalized_flux rates p₁ p h₁ π hFlux
    have hb (i : Fin m) (hi : 0 < rates i) : 0 < b i := by
      change 0 < (rates i : ℝ) / (1 - (p₁ : ℝ))
      exact div_pos (show 0 < (rates i : ℝ) from hi) hc
    have hAccess (i : Fin m) (hi : 0 < rates i) : 0 < (p i : ℝ) :=
      aloha_ct_positive_access_of_stationary_flux b p π hNorm i (hb i hi)
    have hPair (i j : Fin m) (hij : i ≠ j) (hi : 0 < rates i) (hj : 0 < rates j)
        (hpi : (p i : ℝ) = 1) (hpj : (p j : ℝ) = 1) : False :=
      aloha_ct_no_unit_pair_of_stationary_flux b p π hNorm hij (hb i hi) (hb j hj) hpi hpj
    exact ct_dominant_has_drain_path rates p₁ p h₁ hAccess hPair q (ct_dominant_dormant_on_path rates p₁ p hReach)

/-- Under the actual empty-start stability premise, the physical
dominant system has one stationary law on its reachable class, and
that law is positively associated for all bounded increasing tests. -/
theorem aloha_ct_dominant_stable_unique_associated {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (π : ProbabilityMeasure (AlohaCTState m))
    (hWeak : Tendsto (alohaCTEmptyLaw rates p₁ p) atTop (𝓝 π)) :
    alohaCTStationaryOnReachableClass rates p₁ p π ∧ alohaCTAssociated π ∧
      ∀ ν, alohaCTStationaryOnReachableClass rates p₁ p ν → ν = π := by
  have hFlux := aloha_ct_dominant_flux_of_weak_limit rates p₁ p π hWeak
  have hSupport := aloha_ct_dominant_support_reachable_of_weak_limit rates p₁ p π hWeak
  have hπ : alohaCTStationaryOnReachableClass rates p₁ p π := ⟨hFlux, hSupport⟩
  exact ⟨hπ, aloha_ct_dominant_stationary_association_unique rates p₁ p π hWeak hπ
    (aloha_ct_dominant_reachable_returns_of_flux rates p₁ p π hFlux)⟩

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_dominant_reachable_returns_of_flux, ``aloha_ct_dominant_stable_unique_associated] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
