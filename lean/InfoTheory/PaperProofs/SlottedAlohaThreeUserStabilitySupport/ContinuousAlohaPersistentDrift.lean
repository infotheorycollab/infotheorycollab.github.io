import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaPhysicalGenerator
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaEmbedding
import Lean.Util.CollectAxioms

/-! Exponential coordinate drift under strict persistent-throughput bounds. -/

open MeasureTheory Filter Finset unitInterval
open scoped BigOperators NNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- A busy queue's actual departure intensity is at least its throughput
with all queues persistently contending. -/
theorem aloha_ct_persistent_departure_lower {m : ℕ} (p : Fin m → I) (i : Fin m)
    (q : AlohaCTState m) (hq : 0 < q i) :
    alohaThroughput (fun j => (p j : ℝ)) i ≤ alohaCTOrdinaryDeath 0 p i q := by
  unfold alohaThroughput alohaCTOrdinaryDeath
  have hi : 1 - ordinaryAlohaSilence p q i = (p i : ℝ) := by simp [ordinaryAlohaSilence, hq.ne']
  rw [hi, show ((0 : I) : ℝ) = 0 from rfl, sub_zero, one_mul]
  apply mul_le_mul_of_nonneg_left _ (p i).2.1
  apply Finset.prod_le_prod₀
  · exact fun j _ => sub_nonneg.mpr (p j).2.2
  · intro j _
    unfold ordinaryAlohaSilence
    split_ifs
    · exact sub_le_self _ (p j).2.1
    · exact le_rfl

/-- A physical tick contracts an exponential coordinate test away from
the empty boundary under a strict persistent-throughput comparison. -/
theorem aloha_ct_exponential_coordinate_drift {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I)
    (i : Fin m) (r : ℝ) (hr : 1 < r)
    (hload : (rates i : ℝ) < alohaThroughput (fun j => (p j : ℝ)) i / r) :
    ∃ c C : ℝ, 0 ≤ c ∧ c < 1 ∧ 0 ≤ C ∧ ∀ q : AlohaCTState m,
      harrisMarkStep (fun z => (alohaCTMarkLaw rates 0 p z).toReal) alohaCTUpdate (fun x => r ^ x i) q ≤
        c * r ^ q i + C := by
  classical
  let R := (alohaCTClockRate rates : ℝ)
  let arrival : ℝ := rates i
  let service := alohaThroughput (fun j => (p j : ℝ)) i
  let F := fun q : AlohaCTState m => r ^ q i
  let K := harrisMarkStep (fun z => (alohaCTMarkLaw rates 0 p z).toReal) alohaCTUpdate
  let d := arrival * (r - 1) + service * (1 / r - 1)
  let θ := 1 + d / R
  let C := 1 + arrival * (r - 1) / R
  have hR : 0 < R := by unfold R alohaCTClockRate; positivity
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hC : 0 ≤ C := by
    unfold C
    exact add_nonneg zero_le_one (div_nonneg (mul_nonneg (rates i).2 (sub_nonneg.mpr hr.le)) hR.le)
  have hθ : θ < 1 := by
    have he : d = (r - 1) * (arrival - service / r) := by
      unfold d
      field_simp [hr₀.ne'] <;> ring
    have hd : d < 0 := by
      rw [he]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hr) (sub_neg.mpr hload)
    have hneg := div_neg_of_neg_of_pos hd hR
    change 1 + d / R < 1
    linarith only [hneg]
  refine ⟨max 0 θ, C, le_max_left _ _, max_lt zero_lt_one hθ, hC, fun q => ?_⟩
  have hGen := aloha_ct_physical_tick_generator rates 0 p F q
  change R * (K F q - F q) = _ at hGen
  rw [Finset.sum_eq_single i ?_ (by simp)] at hGen
  swap
  · intro j _ hj
    simp [F, alohaCTBirthPoint, alohaCTDeathPoint, Ne.symm hj]
  have hBirth : F (alohaCTBirthPoint i q) = r * F q := by
    simp [F, alohaCTBirthPoint, pow_succ, mul_comm]
  rw [hBirth] at hGen
  change K F q ≤ max 0 θ * F q + C
  by_cases hq : q i = 0
  · have hF : F q = 1 := by simp [F, hq]
    have hDeath : alohaCTOrdinaryDeath 0 p i q = 0 := by simp [alohaCTOrdinaryDeath, ordinaryAlohaSilence, hq]
    rw [hF, hDeath, zero_mul, add_zero, mul_one] at hGen
    have hKC : K F q = C := by
      unfold C
      apply mul_left_cancel₀ hR.ne'
      field_simp [hR.ne']
      nlinarith only [hGen]
    rw [hKC, hF, mul_one]
    exact le_add_of_nonneg_left (le_max_left _ _)
  · have hq₀ := Nat.pos_of_ne_zero hq
    have hF : 0 ≤ F q := pow_nonneg hr₀.le _
    have hd : F (alohaCTDeathPoint i q) = F q / r := by
      apply (eq_div_iff hr₀.ne').mpr
      simp only [F, alohaCTDeathPoint, ite_true]
      rw [← pow_succ, Nat.sub_add_cancel hq₀]
    have hs : F (alohaCTDeathPoint i q) - F q ≤ 0 := by
      rw [hd]
      apply sub_nonpos.mpr
      exact (div_le_iff₀ hr₀).mpr (le_mul_of_one_le_right hF hr.le)
    have hD := mul_le_mul_of_nonpos_right (aloha_ct_persistent_departure_lower p i q hq₀) hs
    have hK : K F q ≤ θ * F q := by
      have hDrift : R * (K F q - F q) ≤ d * F q := by
        rw [hGen]
        calc
          _ ≤ arrival * (r * F q - F q) + service * (F (alohaCTDeathPoint i q) - F q) :=
            add_le_add le_rfl hD
          _ = _ := by rw [hd]; unfold d; ring
      have hθR : R * (θ * F q) = R * F q + d * F q := by
        unfold θ
        field_simp [hR.ne'] <;> ring
      apply (mul_le_mul_iff_of_pos_left hR).mp
      rw [hθR]
      linarith only [hDrift]
    exact hK.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hF).trans (le_add_of_nonneg_right hC))

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_persistent_departure_lower, ``aloha_ct_exponential_coordinate_drift] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
