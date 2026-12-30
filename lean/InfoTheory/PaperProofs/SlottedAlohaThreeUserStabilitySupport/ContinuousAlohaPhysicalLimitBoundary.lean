import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaPhysicalInvariant
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaMarkCouplingLimit
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaBoundary
import Lean.Util.CollectAxioms

/-! Active-boundary obstructions for every physically balanced stationary law. -/

open MeasureTheory Filter Finset Set unitInterval
open scoped BigOperators Topology NNReal ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

local instance {m : ℕ} : MeasurableSpace (AlohaCTMark m) := ⊤

local instance {m : ℕ} : MeasurableSingletonClass (AlohaCTMark m) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private def ct_phys_gen {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I)
    (f : AlohaCTState m → ℝ) (q : AlohaCTState m) : ℝ :=
  ∑ i, ((rates i : ℝ) * (f (alohaCTBirthPoint i q) - f q) +
    alohaCTOrdinaryDeath 0 p i q * (f (alohaCTDeathPoint i q) - f q))

theorem aloha_ct_physical_death_nonneg {m : ℕ} (p : Fin m → I) (q : AlohaCTState m) (i : Fin m) :
    0 ≤ alohaCTOrdinaryDeath 0 p i q := by
  unfold alohaCTOrdinaryDeath
  rw [← aloha_ct_departure_rate]
  exact measureReal_nonneg

theorem aloha_ct_physical_positive_birth {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I)
    (i : Fin m) (q : AlohaCTState m) (hi : 0 < rates i) :
    0 < alohaCTJumpRate (fun j _ => (rates j : ℝ)) (alohaCTOrdinaryDeath 0 p) q (alohaCTBirthPoint i q) := by
  classical
  let y := alohaCTBirthPoint i q
  let f := fun j => (if alohaCTBirthPoint j q = y then (rates j : ℝ) else 0) +
    (if alohaCTDeathPoint j q = y then alohaCTOrdinaryDeath 0 p j q else 0)
  have hD (j : Fin m) : 0 ≤ if alohaCTDeathPoint j q = y then alohaCTOrdinaryDeath 0 p j q else 0 :=
    ite_nonneg (aloha_ct_physical_death_nonneg p q j) le_rfl
  have hf (j : Fin m) : 0 ≤ f j := add_nonneg (ite_nonneg (rates j).2 le_rfl) (hD j)
  have hfi : 0 < f i := by
    unfold f
    rw [ite_eq_left (show alohaCTBirthPoint i q = y from rfl)]
    exact add_pos_of_pos_of_nonneg (show 0 < (rates i : ℝ) from hi) (hD i)
  exact hfi.trans_le (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i))

theorem aloha_ct_stationary_positive_atom {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (π : ProbabilityMeasure X) : ∃ q, 0 < (π : Measure X).real {q} := by
  let P := (π : Measure X).toPMF
  have hEx : ∃ q, 0 < P q := by
    by_contra! h
    have hEq (q : X) : P q = 0 := le_antisymm (h q) zero_le
    have hh := P.tsum_coe
    simp [hEq] at hh
  obtain ⟨q, hq⟩ := hEx
  exact ⟨q, ENNReal.toReal_pos hq.ne' (P.apply_ne_top q)⟩

/-- A positive physical generator edge propagates positive stationary mass. -/
theorem aloha_ct_physical_positive_mass_of_edge {m : ℕ} (rates : Fin m → ℝ≥0)
    (p : Fin m → I) (π : ProbabilityMeasure (AlohaCTState m))
    (hflux : AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath 0 p))
    {q r : AlohaCTState m} (hq : 0 < (π : Measure (AlohaCTState m)).real {q})
    (hE : 0 < alohaCTJumpRate (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath 0 p) q r) :
    0 < (π : Measure (AlohaCTState m)).real {r} := by
  let P := (π : Measure (AlohaCTState m)).toPMF
  let K := alohaCTPhysicalTickLaw rates 0 p
  have hInv : P.bind K = P := aloha_ct_physical_tick_invariant rates 0 p π hflux
  by_cases h : q = r
  · simpa only [h] using hq
  have hP : 0 < P q := (ENNReal.toReal_pos_iff.mp hq).1
  have hk : 0 < (K q r).toReal := by
    change 0 < (alohaCTPhysicalTickLaw rates 0 p q r).toReal
    rw [aloha_ct_physical_tick_mass, ite_eq_right h, add_zero]
    exact div_pos hE (by unfold alohaCTClockRate; positivity)
  have hPos : 0 < P q * K q r := pos_iff_ne_zero.mpr (mul_ne_zero hP.ne' (ENNReal.toReal_pos_iff.mp hk).1.ne')
  have hLe : P q * K q r ≤ (P.bind K) r := by rw [PMF.bind_apply]; exact le_tsum (fun a => P a * K a r) q
  rw [hInv] at hLe
  exact ENNReal.toReal_pos (hPos.trans_le hLe).ne' (P.apply_ne_top r)

private theorem ct_no_positive_stationary_drift {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I)
    (π : ProbabilityMeasure (AlohaCTState m))
    (hflux : AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath 0 p))
    (f : AlohaCTState m → ℝ) {B : ℝ} (hf : ∀ q, |f q| ≤ B)
    (hG : ∀ q, 0 ≤ ct_phys_gen rates p f q) (x : AlohaCTState m)
    (hx : 0 < (π : Measure (AlohaCTState m)).real {x}) (hStrict : 0 < ct_phys_gen rates p f x) : False := by
  let μ := (π : Measure (AlohaCTState m))
  let w := fun z => (alohaCTMarkLaw rates 0 p z).toReal
  let K := harrisMarkStep w alohaCTUpdate
  let G := fun q => K f q - f q
  let R := (alohaCTClockRate rates : ℝ)
  have hR : 0 < R := by unfold R alohaCTClockRate; positivity
  have hEq (q : AlohaCTState m) : R * G q = ct_phys_gen rates p f q :=
    aloha_ct_physical_tick_generator rates 0 p f q
  have hG₀ (q : AlohaCTState m) : 0 ≤ G q := by
    have h := hG q
    rw [← hEq] at h
    exact nonneg_of_mul_nonneg_right h hR
  have hGx : 0 < G x := by
    rw [← hEq] at hStrict
    exact pos_of_mul_pos_right hStrict hR.le
  have hi : Integrable f μ := Integrable.of_bound AEStronglyMeasurable.of_discrete B
    (Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hf q)
  have hK (q : AlohaCTState m) : |K f q| ≤ B := by
    simpa only [Function.iterate_one] using aloha_ct_mark_iterate_abs_bound w alohaCTUpdate
      (fun _ => ENNReal.toReal_nonneg) (aloha_ct_mark_weights_sum rates 0 p) f hf 1 q
  have hKi : Integrable (K f) μ := Integrable.of_bound AEStronglyMeasurable.of_discrete B
    (Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hK q)
  have hInv : (∫ q, K f q ∂μ) = ∫ q, f q ∂μ := aloha_ct_mark_integral_invariant π
    (alohaCTMarkLaw rates 0 p) alohaCTUpdate (aloha_ct_physical_tick_invariant rates 0 p π hflux) f hf
  have hZero : (∫ q, G q ∂μ) = 0 := by unfold G; rw [integral_sub hKi hi, hInv, sub_self]
  have hSub : ({x} : Set (AlohaCTState m)) ⊆ Function.support G := Set.singleton_subset_iff.mpr hGx.ne'
  have hPositive : 0 < ∫ q, G q ∂μ := (integral_pos_iff_support_of_nonneg hG₀ (hKi.sub hi)).mpr
    ((ENNReal.toReal_pos_iff.mp hx).1.trans_le (measure_mono hSub))
  exact hPositive.ne' hZero

/-- A user with positive arrivals must attempt with positive probability. -/
theorem aloha_ct_positive_access_of_stationary_flux {m : ℕ} (rates : Fin m → ℝ≥0)
    (p : Fin m → I) (π : ProbabilityMeasure (AlohaCTState m))
    (hflux : AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath 0 p))
    (i : Fin m) (hi : 0 < rates i) : 0 < (p i : ℝ) := by
  by_contra! hp
  have hp₀ : (p i : ℝ) = 0 := le_antisymm hp (p i).2.1
  obtain ⟨x, hx⟩ := aloha_ct_stationary_positive_atom π
  let k := x i + 1
  let f := fun q : AlohaCTState m => ((min (q i) k : ℕ) : ℝ)
  have hf (q : AlohaCTState m) : |f q| ≤ (k : ℝ) := by
    unfold f
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast min_le_right (q i) k
  have hd (q : AlohaCTState m) (j : Fin m) :
      alohaCTOrdinaryDeath 0 p j q * (f (alohaCTDeathPoint j q) - f q) = 0 := by
    by_cases hj : j = i
    · subst j
      have hs : ordinaryAlohaSilence p q i = 1 := by unfold ordinaryAlohaSilence; split_ifs <;> simp [hp₀]
      simp [alohaCTOrdinaryDeath, hs]
    · simp [f, alohaCTDeathPoint, Ne.symm hj]
  have hB (q : AlohaCTState m) (j : Fin m) : f q ≤ f (alohaCTBirthPoint j q) := by
    unfold f alohaCTBirthPoint
    exact_mod_cast min_le_min_right k (Nat.le_add_right (q i) (if i = j then 1 else 0))
  have hTerm (q : AlohaCTState m) (j : Fin m) : 0 ≤
      (rates j : ℝ) * (f (alohaCTBirthPoint j q) - f q) +
        alohaCTOrdinaryDeath 0 p j q * (f (alohaCTDeathPoint j q) - f q) := by
    rw [hd q j, add_zero]
    exact mul_nonneg (rates j).2 (sub_nonneg.mpr (hB q j))
  have hg (q : AlohaCTState m) : 0 ≤ ct_phys_gen rates p f q := by
    unfold ct_phys_gen
    exact Finset.sum_nonneg fun j _ => hTerm q j
  have hStrict : 0 < ct_phys_gen rates p f x := by
    unfold ct_phys_gen
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun j _ => hTerm x j) (Finset.mem_univ i))
    rw [hd x i, add_zero]
    have hlt : f x < f (alohaCTBirthPoint i x) := by
      simp [f, k, alohaCTBirthPoint, min_eq_left (Nat.le_succ (x i))]
    exact mul_pos (show 0 < (rates i : ℝ) from hi) (sub_pos.mpr hlt)
  exact ct_no_positive_stationary_drift rates p π hflux f hf hg x hx hStrict

/-- Two distinct unit-access queues cannot both have positive arrival
rates under any physical stationary law. -/
theorem aloha_ct_no_unit_pair_of_stationary_flux {m : ℕ} (rates : Fin m → ℝ≥0)
    (p : Fin m → I) (π : ProbabilityMeasure (AlohaCTState m))
    (hflux : AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath 0 p))
    {i j : Fin m} (hij : i ≠ j) (hRi : 0 < rates i) (hRj : 0 < rates j)
    (hpi : (p i : ℝ) = 1) (hpj : (p j : ℝ) = 1) : False := by
  obtain ⟨q, hq⟩ := aloha_ct_stationary_positive_atom π
  let y := alohaCTBirthPoint i q
  let x := alohaCTBirthPoint j y
  have hy := aloha_ct_physical_positive_mass_of_edge rates p π hflux hq
    (aloha_ct_physical_positive_birth rates p i q hRi)
  have hx : 0 < (π : Measure (AlohaCTState m)).real {x} := aloha_ct_physical_positive_mass_of_edge rates p π hflux hy
    (aloha_ct_physical_positive_birth rates p j y hRj)
  have hxi : 0 < x i := (show 0 < y i from by simp [y, alohaCTBirthPoint]).trans_le (Nat.le_add_right _ _)
  have hxj : 0 < x j := by simp [x, alohaCTBirthPoint]
  let k := x i + 1
  let f := fun q : AlohaCTState m => if 0 < q i ∧ 0 < q j then ((min (q i) k : ℕ) : ℝ) else 0
  have hf₀ (q : AlohaCTState m) : 0 ≤ f q := by unfold f; positivity
  have hf (q : AlohaCTState m) : |f q| ≤ (k : ℝ) := by
    rw [abs_of_nonneg (hf₀ q)]
    unfold f
    split_ifs
    · exact_mod_cast min_le_right (q i) k
    · positivity
  have hMono : Monotone f := by
    intro s t hst
    by_cases hs : 0 < s i ∧ 0 < s j
    · have ht : 0 < t i ∧ 0 < t j := ⟨hs.1.trans_le (hst i), hs.2.trans_le (hst j)⟩
      simp only [f, ite_eq_left hs, ite_eq_left ht, Nat.cast_le]
      exact min_le_min_right k (hst i)
    · simpa only [f, ite_eq_right hs] using hf₀ t
  have hd (q : AlohaCTState m) (l : Fin m) :
      alohaCTOrdinaryDeath 0 p l q * (f (alohaCTDeathPoint l q) - f q) = 0 := by
    by_cases hq : 0 < q i ∧ 0 < q j
    · have hD : alohaCTOrdinaryDeath 0 p l q = 0 := by
        unfold alohaCTOrdinaryDeath
        rw [← aloha_ct_departure_rate]
        exact aloha_ct_two_unit_busy_no_departure 0 p q hij hpi hpj hq.1 hq.2 l
      rw [hD, zero_mul]
    · have hF : f q = 0 := ite_eq_right hq
      have hq' : alohaCTDeathPoint l q ≤ q := fun _ => Nat.sub_le _ _
      have hF' : f (alohaCTDeathPoint l q) = 0 := le_antisymm
        ((hMono hq').trans_eq hF) (hf₀ _)
      rw [hF, hF', sub_self, mul_zero]
  have hB (q : AlohaCTState m) (l : Fin m) : f q ≤ f (alohaCTBirthPoint l q) :=
    hMono (fun _ => Nat.le_add_right _ _)
  have hTerm (q : AlohaCTState m) (l : Fin m) : 0 ≤
      (rates l : ℝ) * (f (alohaCTBirthPoint l q) - f q) +
        alohaCTOrdinaryDeath 0 p l q * (f (alohaCTDeathPoint l q) - f q) := by
    rw [hd q l, add_zero]
    exact mul_nonneg (rates l).2 (sub_nonneg.mpr (hB q l))
  have hg (q : AlohaCTState m) : 0 ≤ ct_phys_gen rates p f q := by
    unfold ct_phys_gen
    exact Finset.sum_nonneg fun l _ => hTerm q l
  have hStrict : 0 < ct_phys_gen rates p f x := by
    unfold ct_phys_gen
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun l _ => hTerm x l) (Finset.mem_univ i))
    rw [hd x i, add_zero]
    have hlt : f x < f (alohaCTBirthPoint i x) := by
      have hxb : 0 < alohaCTBirthPoint i x i ∧ 0 < alohaCTBirthPoint i x j :=
        ⟨hxi.trans_le (Nat.le_add_right _ _), hxj.trans_le (Nat.le_add_right _ _)⟩
      simp only [f, ite_eq_left (And.intro hxi hxj), ite_eq_left hxb, k, alohaCTBirthPoint,
        ite_true, min_self, min_eq_left (Nat.le_succ (x i)), Nat.cast_lt] <;> exact Nat.lt_succ_self _
    exact mul_pos (show 0 < (rates i : ℝ) from hRi) (sub_pos.mpr hlt)
  exact ct_no_positive_stationary_drift rates p π hflux f hf hg x hx hStrict

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_physical_death_nonneg, ``aloha_ct_physical_positive_birth,
      ``aloha_ct_stationary_positive_atom, ``aloha_ct_physical_positive_mass_of_edge,
      ``aloha_ct_positive_access_of_stationary_flux, ``aloha_ct_no_unit_pair_of_stationary_flux] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
