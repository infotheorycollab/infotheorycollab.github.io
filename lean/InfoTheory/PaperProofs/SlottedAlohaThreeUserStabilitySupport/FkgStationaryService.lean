import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.FkgBusyLaw
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.FKGCompletion
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.FkgUnimodality
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.GeneralCollisionIdentity
import Lean.Util.CollectAxioms

/-! Tilted-FKG comparison for the actual stationary dominant-user system. -/

open MeasureTheory Set Finset unitInterval
open scoped BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem silence_from_busy {m : ℕ} (p : Fin m → I) (q : Fin m → ℕ) (j : Fin m) :
    alohaBusySilence (fun k => (p k : ℝ)) (alohaQueueBusy q) j = ordinaryAlohaSilence p q j := by
  by_cases h : q j = 0 <;> simp [alohaBusySilence, alohaQueueBusy, ordinaryAlohaSilence, h, Nat.pos_iff_ne_zero]

private theorem greatest_idle_of_positive_greatest_root {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ}
    (ha : ∀ j, 0 ≤ a j) {P : ℝ} (hroot : IsGreatest {t | 0 < t ∧ alohaLoadFunction a t = 1} P)
    (hregion : a ∈ regionM m) : IsGreatest (alohaFeasibleIdle a) P := by
  by_cases ht : ∃ i j, i ≠ j ∧ 0 < a i ∧ 0 < a j
  · obtain ⟨i, j, hij, hi, hj⟩ := ht
    obtain ⟨t, ⟨ht, hcrit⟩, _⟩ := aloha_load_critical_point ha hij hi hj
    obtain ⟨r, _, _, hrRoot, hrIdle, _⟩ :=
      (aloha_two_positive_region_and_idle ha hij hi hj ht hcrit).2 hregion
    have heq : P = r := le_antisymm (hrRoot.2 hroot.1) (hroot.2 hrRoot.1)
    exact heq.symm ▸ hrIdle
  · have hsingle (i j : Fin m) (hi : 0 < a i) (hj : 0 < a j) : i = j := by
      by_contra hne
      exact ht ⟨i, j, hne, hi, hj⟩
    obtain ⟨haxis, hr, hmax⟩ := aloha_at_most_one_positive_region_and_idle hm ha hsingle
    have hval : P = 1 - ∑ j, a j := by
      have hv := haxis _ hroot.1.1
      linarith only [hv, hroot.1.2]
    exact hval.symm ▸ (hmax (hr.mp hregion)).1

/-- An invariant dominant-user slot law whose log avoidance moments are
supermodular satisfies the independent-queue service comparison. The fitted
attempt probabilities also witness the two region inclusions at every allowed
dominant-user arrival rate. -/
theorem general_aloha_tilted_fkg_service {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p₁ : I) (p : Fin m → I)
    (hp₁pos : 0 < (p₁ : ℝ)) (hp₁lt : (p₁ : ℝ) < 1)
    (Q A : Ω → Fin m → ℕ) (hQ : Measurable Q) (hA : Measurable A)
    (hstat : (generalAlohaSlotMeasure μ p₁ p).map (generalAlohaNextQueues Q A) = μ.map Q)
    (hint : ∀ j, Integrable (fun ω => (A ω j : ℝ)) μ)
    (hpos : 0 < alohaBusyMoment μ Q (fun j => (p j : ℝ)) univ)
    (hsup : let M := alohaBusyMoment μ Q (fun j => (p j : ℝ))
      ∀ S T, Real.log (M S) + Real.log (M T) ≤ Real.log (M (S ∪ T)) + Real.log (M (S ∩ T))) :
    let a₀ := alohaBusyMoment μ Q (fun j => (p j : ℝ)) univ
    let rates := fun j => ∫ ω, (A ω j : ℝ) ∂μ
    let a := fun j => rates j / (1 - (p₁ : ℝ))
    let μ₁ := (generalAlohaSlotMeasure μ p₁ p).real (generalAlohaDominantSuccess Q)
    alohaLoadFunction a a₀ ≤ 1 ∧ a ∈ regionM m ∧
    ∃ P, IsGreatest (alohaFeasibleIdle a) P ∧ μ₁ ≤ (p₁ : ℝ) * P ∧
      (∀ j, a j / (P + a j) ≤ (p j : ℝ)) ∧
      ∀ lambda₁, 0 ≤ lambda₁ → lambda₁ ≤ μ₁ →
        Fin.cons lambda₁ rates ∈ hatLambda (Fin.cons (p₁ : ℝ) (fun j => (p j : ℝ))) ∧
        Fin.cons lambda₁ rates ∈ regionM (m + 1) := by
  intro a₀ rates a μ₁
  let p' : Fin m → ℝ := fun j => (p j : ℝ)
  let M := alohaBusyMoment μ Q p'
  have hp (j : Fin m) : 0 ≤ p' j ∧ p' j ≤ 1 := (p j).2
  have hcollision := general_aloha_collision_identity μ p₁ p hp₁pos hp₁lt Q A hQ hA hstat hint
  have hM (S : Finset (Fin m)) : M S = ∑ b, alohaBusyMass μ Q b * ∏ j ∈ S, alohaBusySilence p' b j :=
    aloha_busy_expectation μ hQ (fun b => ∏ j ∈ S, alohaBusySilence p' b j)
  have ha0finite : a₀ = ∑ b, alohaBusyMass μ Q b * ∏ j, alohaBusySilence p' b j := hM univ
  have hafinite (j : Fin m) : a j = ∑ b, alohaBusyMass μ Q b * ((1 - alohaBusySilence p' b j) *
      ∏ k ∈ univ.erase j, alohaBusySilence p' b k) := by
    let f := fun b => (1 - alohaBusySilence p' b j) * ∏ k ∈ univ.erase j, alohaBusySilence p' b k
    calc
      _ = ∫ ω, (1 - ordinaryAlohaSilence p (Q ω) j) *
          ∏ k ∈ univ.erase j, ordinaryAlohaSilence p (Q ω) k ∂μ := hcollision.1 j
      _ = ∫ ω, f (alohaQueueBusy (Q ω)) ∂μ := by
        simp only [f, p', silence_from_busy]
      _ = _ := aloha_busy_expectation μ hQ f
  have hμ₁ : μ₁ = (p₁ : ℝ) * a₀ := by
    have h : μ₁ / (p₁ : ℝ) = ∫ ω, ∏ j, ordinaryAlohaSilence p (Q ω) j ∂μ := hcollision.2.1
    have h₀ : (∫ ω, ∏ j, ordinaryAlohaSilence p (Q ω) j ∂μ) = a₀ := by
      simp only [a₀, alohaBusyMoment, silence_from_busy]
    rw [h₀] at h
    exact ((div_eq_iff hp₁pos.ne').1 h).trans (mul_comm _ _)
  have hfinite := thm6_avoidance_moments p' hp (alohaBusyMass μ Q)
    (aloha_busy_mass_probability μ hQ).1 (aloha_busy_mass_probability μ hQ).2
  have hmom : a₀ ≤ 1 ∧ M ∅ = 1 ∧ (∀ j, M (univ.erase j) = a₀ + a j) ∧
      (∀ j, 0 ≤ a j) ∧ (∀ j, a j ≤ p' j * (a₀ + a j)) := by
    simp only [hM, ha0finite, hafinite]
    exact hfinite
  obtain ⟨h01, hzero, herase, ha, hap⟩ := hmom
  obtain ⟨hF, P, hPlo, _, hP, hservice, hq, hproduct, hthroughput, hregion⟩ :=
    thm6_tiltedFKG_service hm M hpos h01 hp₁pos.le ha hap hzero rfl herase hsup
  have hPmax := greatest_idle_of_positive_greatest_root hm ha hP hregion
  refine ⟨hF, hregion, P, hPmax, hμ₁.symm ▸ hservice, fun j => (hq j).2.1, ?_⟩
  intro lambda₁ hlam₁ hlamμ
  have htop := (thm6_tiltedFKG_region_witness p₁.2 hp hpos.le hPlo ha
    (fun j => ⟨(hq j).1, (hq j).2.1⟩) hproduct hthroughput).1
  have hl (j : Fin m) : rates j = (1 - (p₁ : ℝ)) * a j := by
    dsimp only [a]
    rw [mul_div_cancel₀ _ (sub_pos.mpr hp₁lt).ne']
  have hvec : (Fin.cons ((p₁ : ℝ) * a₀) (fun j => (1 - (p₁ : ℝ)) * a j) : Fin (m + 1) → ℝ) =
      Fin.cons μ₁ rates := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using hμ₁.symm
    · simpa only [Fin.cons_succ] using (hl j).symm
  rw [hvec] at htop
  obtain ⟨hnonneg, q, hbounds, hrate⟩ := htop
  have hmem : Fin.cons lambda₁ rates ∈ hatLambda (Fin.cons (p₁ : ℝ) p') := by
    refine ⟨fun i => Fin.cases hlam₁ (fun j => by simpa only [Fin.cons_succ] using hnonneg j.succ) i,
      q, hbounds, fun i => Fin.cases ?_ (fun j => ?_) i⟩
    · exact hlamμ.trans (by simpa only [Fin.cons_zero] using hrate 0)
    · simpa only [Fin.cons_succ] using hrate j.succ
  have hp₁ : 0 ≤ (p₁ : ℝ) ∧ (p₁ : ℝ) ≤ 1 := p₁.2
  exact ⟨hmem, hatLambda_subset_regionM (fun i => Fin.cases (by simpa only [Fin.cons_zero] using hp₁)
    (fun j => by simpa only [Fin.cons_succ] using hp j) i) hmem⟩

open Lean Elab Command in
run_cmd do
  let n := ``general_aloha_tilted_fkg_service
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
