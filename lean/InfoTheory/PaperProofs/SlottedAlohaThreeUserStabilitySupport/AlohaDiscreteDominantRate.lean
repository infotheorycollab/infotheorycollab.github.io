import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.GeneralCollisionIdentity
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.Defs
import Lean.Util.CollectAxioms

/-! Rate balance and the zero-rate axes of the physical discrete dominant system. -/

open MeasureTheory Filter Finset unitInterval
open scoped BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

def alohaDiscreteDominantService {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p₁ : I) (p : Fin 2 → I) (Q : Ω → Fin 2 → ℕ) : ℝ :=
  (p₁ : ℝ) * ∫ ω, ordinaryAlohaSilence p (Q ω) 0 * ordinaryAlohaSilence p (Q ω) 1 ∂μ

def alohaDiscreteDominantAccessVector (p₁ : I) (p : Fin 2 → I) : Fin 3 → ℝ :=
  ![(p₁ : ℝ), (p 0 : ℝ), (p 1 : ℝ)]

def alohaDiscreteDominantArrivalVector {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (lam₁ : ℝ) (A : Ω → Fin 2 → ℕ) : Fin 3 → ℝ :=
  ![lam₁, ∫ ω, (A ω 0 : ℝ) ∂μ, ∫ ω, (A ω 1 : ℝ) ∂μ]

/-- The stationary slot bound uses the actual dominant-user success probability. -/
theorem aloha_discrete_dominant_service_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p₁ : I) (p : Fin 2 → I)
    (hp₁ : 0 < (p₁ : ℝ)) (hp₁' : (p₁ : ℝ) < 1) (Q A : Ω → Fin 2 → ℕ)
    (hQ : Measurable Q) (hA : Measurable A)
    (hstat : (generalAlohaSlotMeasure μ p₁ p).map (generalAlohaNextQueues Q A) = μ.map Q)
    (hint : ∀ j, Integrable (fun ω => (A ω j : ℝ)) μ) :
    (generalAlohaSlotMeasure μ p₁ p).real (generalAlohaDominantSuccess Q) =
      alohaDiscreteDominantService μ p₁ p Q := by
  have h := (general_aloha_collision_identity μ p₁ p hp₁ hp₁' Q A hQ hA hstat hint).2.1
  have he := (div_eq_iff hp₁.ne').mp h
  simpa only [alohaDiscreteDominantService, Fin.prod_univ_two, mul_comm] using he

theorem aloha_discrete_dominant_zero_impossible {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p₁ : I) (p : Fin 2 → I) (Q : Ω → Fin 2 → ℕ)
    (hp₁ : (p₁ : ℝ) = 0) {lam₁ : ℝ} (hn : 0 ≤ lam₁)
    (hs : lam₁ < alohaDiscreteDominantService μ p₁ p Q) : False := by
  rw [alohaDiscreteDominantService, hp₁, zero_mul] at hs
  exact hn.not_gt hs

theorem aloha_discrete_dominant_unit_ordinary_rates_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p₁ : I) (p : Fin 2 → I)
    (hp₁ : (p₁ : ℝ) = 1) (Q A : Ω → Fin 2 → ℕ) (hQ : Measurable Q) (hA : Measurable A)
    (hstat : (generalAlohaSlotMeasure μ p₁ p).map (generalAlohaNextQueues Q A) = μ.map Q)
    (hint : ∀ j, Integrable (fun ω => (A ω j : ℝ)) μ) (j : Fin 2) :
    (∫ ω, (A ω j : ℝ) ∂μ) = 0 := by
  simpa only [hp₁, sub_self, zero_mul] using
    general_aloha_stationary_rate_balance μ p₁ p Q A hQ hA hstat j (hint j)

private theorem ct_discrete_silence_bound (p : Fin 2 → I) (q : Fin 2 → ℕ) (j : Fin 2) :
    1 - (p j : ℝ) ≤ ordinaryAlohaSilence p q j ∧ ordinaryAlohaSilence p q j ≤ 1 := by
  unfold ordinaryAlohaSilence
  split_ifs
  · exact ⟨sub_le_self _ (p j).2.1, le_rfl⟩
  · exact ⟨le_rfl, sub_le_self _ (p j).2.1⟩

theorem aloha_discrete_dominant_zero_access_silent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : Fin 2 → I) (Q : Ω → Fin 2 → ℕ) (j : Fin 2) (hp : (p j : ℝ) = 0) :
    ∀ᵐ ω ∂μ, ordinaryAlohaSilence p (Q ω) j = 1 := by
  exact Eventually.of_forall fun ω => by unfold ordinaryAlohaSilence; simp [hp]

theorem aloha_discrete_dominant_zero_access_rate {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p₁ : I) (p : Fin 2 → I)
    (Q A : Ω → Fin 2 → ℕ) (hQ : Measurable Q) (hA : Measurable A)
    (hstat : (generalAlohaSlotMeasure μ p₁ p).map (generalAlohaNextQueues Q A) = μ.map Q)
    (j : Fin 2) (hp : (p j : ℝ) = 0) (hint : Integrable (fun ω => (A ω j : ℝ)) μ) :
    (∫ ω, (A ω j : ℝ) ∂μ) = 0 := by
  have h := general_aloha_stationary_rate_balance μ p₁ p Q A hQ hA hstat j hint
  have hz : (∫ ω, (1 - ordinaryAlohaSilence p (Q ω) j) *
      ∏ i ∈ Finset.univ.erase j, ordinaryAlohaSilence p (Q ω) i ∂μ) = 0 := by
    rw [← integral_zero (μ := μ) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [aloha_discrete_dominant_zero_access_silent μ p Q j hp] with ω hω
    simp [hω]
  rw [hz, mul_zero] at h
  exact h

private theorem ct_discrete_integral_mul_constant_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f g : Ω → ℝ)
    (h : (∃ c : ℝ, ∀ᵐ ω ∂μ, f ω = c) ∨ (∃ c : ℝ, ∀ᵐ ω ∂μ, g ω = c)) :
    (∫ ω, f ω * g ω ∂μ) = (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ) := by
  rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
  · have hc' : (fun ω => f ω * g ω) =ᵐ[μ] (fun ω => c * g ω) := by
      filter_upwards [hc] with ω hω using congrArg (fun x => x * g ω) hω
    have hc'' : f =ᵐ[μ] (fun _ => c) := hc
    rw [integral_congr_ae hc', integral_const_mul, integral_congr_ae hc'']
    simp only [integral_const, probReal_univ, one_smul]
  · have hc' : (fun ω => f ω * g ω) =ᵐ[μ] (fun ω => f ω * c) := by
      filter_upwards [hc] with ω hω using congrArg (fun x => f ω * x) hω
    have hc'' : g =ᵐ[μ] (fun _ => c) := hc
    rw [integral_congr_ae hc', integral_mul_const, integral_congr_ae hc'']
    simp only [integral_const, probReal_univ, one_smul]

/-- Whenever one ordinary transmitter is silent, the actual rate
vector is witnessed by the dominant access and the two marginal attempt
probabilities. No mean queue-length assumption is needed. -/
theorem aloha_discrete_dominant_silent_mem_hatLambda {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p₁ : I) (p : Fin 2 → I)
    (Q A : Ω → Fin 2 → ℕ) (hQ : Measurable Q) (hA : Measurable A)
    (hstat : (generalAlohaSlotMeasure μ p₁ p).map (generalAlohaNextQueues Q A) = μ.map Q)
    (hint : ∀ j, Integrable (fun ω => (A ω j : ℝ)) μ)
    (hsilent : (∀ᵐ ω ∂μ, ordinaryAlohaSilence p (Q ω) 0 = 1) ∨
      (∀ᵐ ω ∂μ, ordinaryAlohaSilence p (Q ω) 1 = 1))
    {lam₁ : ℝ} (hn : 0 ≤ lam₁) (hu : lam₁ ≤ alohaDiscreteDominantService μ p₁ p Q) :
    alohaDiscreteDominantArrivalVector μ lam₁ A ∈ hatLambda (alohaDiscreteDominantAccessVector p₁ p) := by
  let S := fun j ω => ordinaryAlohaSilence p (Q ω) j
  let U := fun j => ∫ ω, S j ω ∂μ
  let θ := fun j => 1 - U j
  have h₀ (j : Fin 2) (ω : Ω) : 0 ≤ S j ω :=
    (sub_nonneg.mpr (p j).2.2).trans (ct_discrete_silence_bound p (Q ω) j).1
  have h₁ (j : Fin 2) (ω : Ω) : S j ω ≤ 1 := (ct_discrete_silence_bound p (Q ω) j).2
  have hi (j : Fin 2) : Integrable (S j) μ := by
    have hm : Measurable (fun q : Fin 2 → ℕ => ordinaryAlohaSilence p q j) := .of_discrete
    apply Integrable.of_bound (hm.comp hQ).aestronglyMeasurable 1
    exact Eventually.of_forall fun ω => by
      change ‖S j ω‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (h₀ j ω)]
      exact h₁ j ω
  have hUb (j : Fin 2) : 1 - (p j : ℝ) ≤ U j ∧ U j ≤ 1 := by
    constructor
    · simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono (integrable_const (1 - (p j : ℝ))) (hi j)
          (fun ω => (ct_discrete_silence_bound p (Q ω) j).1)
    · simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono (hi j) (integrable_const (1 : ℝ)) (h₁ j)
  have hθ (j : Fin 2) : 0 ≤ θ j ∧ θ j ≤ (p j : ℝ) := by
    unfold θ
    exact ⟨sub_nonneg.mpr (hUb j).2, by linarith only [(hUb j).1]⟩
  have hθi (j : Fin 2) : (∫ ω, 1 - S j ω ∂μ) = θ j := by
    rw [integral_sub (integrable_const _) (hi j), integral_const, probReal_univ, one_smul]
  have hMul : (∫ ω, S 0 ω * S 1 ω ∂μ) = U 0 * U 1 :=
    ct_discrete_integral_mul_constant_ae μ _ _ (hsilent.imp (fun h => ⟨1, h⟩) (fun h => ⟨1, h⟩))
  have hRate0 := general_aloha_stationary_rate_balance μ p₁ p Q A hQ hA hstat 0 (hint 0)
  have hRate1 := general_aloha_stationary_rate_balance μ p₁ p Q A hQ hA hstat 1 (hint 1)
  simp only [show (Finset.univ.erase (0 : Fin 2)) = {1} by decide, Finset.prod_singleton] at hRate0
  simp only [show (Finset.univ.erase (1 : Fin 2)) = {0} by decide, Finset.prod_singleton] at hRate1
  have hMul0 : (∫ ω, (1 - S 0 ω) * S 1 ω ∂μ) = θ 0 * U 1 := by
    rw [← hθi]
    apply ct_discrete_integral_mul_constant_ae μ
    rcases hsilent with h | h
    · exact Or.inl ⟨0, h.mono fun ω hω => by change S 0 ω = 1 at hω; rw [hω, sub_self]⟩
    · exact Or.inr ⟨1, h⟩
  have hMul1 : (∫ ω, (1 - S 1 ω) * S 0 ω ∂μ) = θ 1 * U 0 := by
    rw [← hθi]
    apply ct_discrete_integral_mul_constant_ae μ
    rcases hsilent with h | h
    · exact Or.inr ⟨1, h⟩
    · exact Or.inl ⟨0, h.mono fun ω hω => by change S 1 ω = 1 at hω; rw [hω, sub_self]⟩
  have hRate0' : (∫ ω, (A ω 0 : ℝ) ∂μ) = (1 - (p₁ : ℝ)) * (θ 0 * U 1) := hRate0.trans (congrArg _ hMul0)
  have hRate1' : (∫ ω, (A ω 1 : ℝ) ∂μ) = (1 - (p₁ : ℝ)) * (θ 1 * U 0) := hRate1.trans (congrArg _ hMul1)
  have hServ : alohaDiscreteDominantService μ p₁ p Q = (p₁ : ℝ) * (U 0 * U 1) := congrArg _ hMul
  have hQuiet (j : Fin 2) : 1 - θ j = U j := by unfold θ; ring
  refine ⟨?_, ![(p₁ : ℝ), θ 0, θ 1], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hn
    · exact integral_nonneg fun _ => Nat.cast_nonneg _
    · exact integral_nonneg fun _ => Nat.cast_nonneg _
  · intro i
    fin_cases i
    · exact ⟨p₁.2.1, le_rfl⟩
    · exact hθ 0
    · exact hθ 1
  · intro i
    fin_cases i
    · change lam₁ ≤ ![(p₁ : ℝ), θ 0, θ 1] 0 *
        ∏ j ∈ Finset.univ.erase (0 : Fin 3), (1 - ![(p₁ : ℝ), θ 0, θ 1] j)
      rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide, Finset.prod_pair (by decide)]
      simpa [hQuiet, ← hServ] using hu
    · change (∫ ω, (A ω 0 : ℝ) ∂μ) ≤ ![(p₁ : ℝ), θ 0, θ 1] 1 *
        ∏ j ∈ Finset.univ.erase (1 : Fin 3), (1 - ![(p₁ : ℝ), θ 0, θ 1] j)
      rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide, Finset.prod_pair (by decide)]
      simpa [hQuiet, mul_left_comm] using hRate0'.le
    · change (∫ ω, (A ω 1 : ℝ) ∂μ) ≤ ![(p₁ : ℝ), θ 0, θ 1] 2 *
        ∏ j ∈ Finset.univ.erase (2 : Fin 3), (1 - ![(p₁ : ℝ), θ 0, θ 1] j)
      rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide, Finset.prod_pair (by decide)]
      simpa [hQuiet, mul_left_comm] using hRate1'.le

/-- The service cap is bounded by the dominant user's access parameter. -/
theorem aloha_discrete_dominant_service_le_access {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p₁ : I) (p : Fin 2 → I)
    (Q : Ω → Fin 2 → ℕ) (hQ : Measurable Q) :
    alohaDiscreteDominantService μ p₁ p Q ≤ (p₁ : ℝ) := by
  let F : (Fin 2 → ℕ) → ℝ := fun q => ordinaryAlohaSilence p q 0 * ordinaryAlohaSilence p q 1
  have hF (q : Fin 2 → ℕ) : 0 ≤ F q ∧ F q ≤ 1 := by
    have hn (j : Fin 2) : 0 ≤ ordinaryAlohaSilence p q j :=
      (sub_nonneg.mpr (p j).2.2).trans (ct_discrete_silence_bound p q j).1
    exact ⟨mul_nonneg (hn 0) (hn 1),
      calc
        F q ≤ 1 * ordinaryAlohaSilence p q 1 :=
          mul_le_mul_of_nonneg_right (ct_discrete_silence_bound p q 0).2 (hn 1)
        _ ≤ 1 := by simpa only [one_mul] using (ct_discrete_silence_bound p q 1).2⟩
  have hm : Measurable (F ∘ Q) := Measurable.of_discrete.comp hQ
  have hi : Integrable (fun ω => F (Q ω)) μ := Integrable.of_bound hm.aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by
      change ‖F (Q ω)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (hF (Q ω)).1]
      exact (hF (Q ω)).2)
  have hu : (∫ ω, F (Q ω) ∂μ) ≤ 1 := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono hi (integrable_const (1 : ℝ)) (fun ω => (hF (Q ω)).2)
  exact (mul_le_mul_of_nonneg_left hu p₁.2.1).trans_eq (mul_one _)

theorem aloha_discrete_dominant_unit_mem_hatLambda {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p₁ : I) (p : Fin 2 → I)
    (hp₁ : (p₁ : ℝ) = 1) (Q A : Ω → Fin 2 → ℕ) (hQ : Measurable Q) (hA : Measurable A)
    (hstat : (generalAlohaSlotMeasure μ p₁ p).map (generalAlohaNextQueues Q A) = μ.map Q)
    (hint : ∀ j, Integrable (fun ω => (A ω j : ℝ)) μ)
    {lam₁ : ℝ} (hn : 0 ≤ lam₁) (hu : lam₁ ≤ alohaDiscreteDominantService μ p₁ p Q) :
    alohaDiscreteDominantArrivalVector μ lam₁ A ∈ hatLambda (alohaDiscreteDominantAccessVector p₁ p) := by
  have hr := aloha_discrete_dominant_unit_ordinary_rates_zero μ p₁ p hp₁ Q A hQ hA hstat hint
  have hav : alohaDiscreteDominantArrivalVector μ lam₁ A = ![lam₁, 0, 0] := by
    ext i
    fin_cases i
    · rfl
    · exact hr 0
    · exact hr 1
  have hle := hu.trans (aloha_discrete_dominant_service_le_access μ p₁ p Q hQ)
  rw [hp₁] at hle
  rw [hav]
  refine ⟨?_, ![1, 0, 0], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [hn]
  · intro i
    fin_cases i <;> simp [alohaDiscreteDominantAccessVector, hp₁, (p 0).2.1, (p 1).2.1]
  · intro i
    fin_cases i
    · change lam₁ ≤ (1 : ℝ) * ∏ j ∈ Finset.univ.erase (0 : Fin 3), (1 - ![1, 0, 0] j)
      simpa [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide] using hle
    · change (0 : ℝ) ≤ 0 * _
      simp
    · change (0 : ℝ) ≤ 0 * _
      simp

open Lean Elab Command in
run_cmd do
  for n in [``aloha_discrete_dominant_service_probability, ``aloha_discrete_dominant_zero_impossible,
      ``aloha_discrete_dominant_unit_ordinary_rates_zero, ``aloha_discrete_dominant_zero_access_silent,
      ``aloha_discrete_dominant_zero_access_rate, ``aloha_discrete_dominant_silent_mem_hatLambda,
      ``aloha_discrete_dominant_service_le_access, ``aloha_discrete_dominant_unit_mem_hatLambda] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
