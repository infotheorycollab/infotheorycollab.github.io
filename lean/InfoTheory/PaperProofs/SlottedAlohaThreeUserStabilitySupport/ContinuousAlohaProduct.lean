import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaFixedRate
import Lean.Util.CollectAxioms

/-! The three-queue specialization of the stationary avoidance-product
argument, at the actual embedded slot law. -/

open MeasureTheory Finset unitInterval
open scoped BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem three_erase_eq (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    univ.erase i = {j, k} := by
  have huniv : ({i, j, k} : Finset (Fin 3)) = univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hij, hik, hjk]
  rw [← huniv, Finset.erase_insert (by simp [hij, hik])]

private theorem avoidance_eq_silence {m : ℕ} (p : Fin m → I) (q : Fin m → ℕ) (i : Fin m) :
    alohaBusySilence (fun j => (p j : ℝ)) (alohaQueueBusy q) i =
      ordinaryAlohaSilence p q i := by
  by_cases h : q i = 0 <;>
    simp [alohaBusySilence, alohaQueueBusy, ordinaryAlohaSilence, h, Nat.pos_iff_ne_zero]

/-- The two single-coordinate silence tilts and the un-tilted correlation
imply the rate product inequality for the physical three-queue system.
The third queue may have unit access probability. -/
theorem aloha_ct_three_product_of_tilt_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : Fin 3 → I)
    (Q A : Ω → Fin 3 → ℕ) (hQ : Measurable Q) (hA : Measurable A)
    (hstat : (generalAlohaSlotMeasure μ 0 p).map (generalAlohaNextQueues Q A) = μ.map Q)
    (hint : ∀ l, Integrable (fun ω => (A ω l : ℝ)) μ)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hpos : 0 < alohaBusyMoment μ Q (fun l => (p l : ℝ)) univ)
    (htilt : let M := alohaBusyMoment μ Q (fun l => (p l : ℝ))
      M {j, k} * M {i, j} ≤ M univ * M {j} ∧
        M {i, k} * M {i, j} ≤ M univ * M {i} ∧
        M {i} * M {j} ≤ M {i, j}) :
    let x := alohaBusyMoment μ Q (fun l => (p l : ℝ)) univ
    (∏ l, (x + ∫ ω, (A ω l : ℝ) ∂μ)) ≤ x ^ (3 - 1) := by
  let p' : Fin 3 → ℝ := fun l => (p l : ℝ)
  let M := alohaBusyMoment μ Q p'
  let x := M univ
  let a : Fin 3 → ℝ := fun l => ∫ ω, (A ω l : ℝ) ∂μ
  let Y := fun l b => alohaBusySilence p' b l
  let w := alohaBusyMass μ Q
  have hp (l : Fin 3) : 0 ≤ p' l ∧ p' l ≤ 1 := (p l).2
  have hw := aloha_busy_mass_probability μ hQ
  have hY (l : Fin 3) (b : Fin 3 → Bool) : 0 ≤ Y l b ∧ Y l b ≤ 1 := by
    cases h : b l <;> simp [Y, alohaBusySilence, h, (hp l).1, (hp l).2]
  have hM (S : Finset (Fin 3)) : M S = ∑ b, w b * ∏ l ∈ S, Y l b :=
    aloha_busy_expectation μ hQ (fun b => ∏ l ∈ S, Y l b)
  have ha (l : Fin 3) : a l = ∑ b, w b * ((1 - Y l b) * ∏ s ∈ univ.erase l, Y s b) := by
    have hr := general_aloha_stationary_rate_balance μ 0 p Q A hQ hA hstat l (hint l)
    change a l = (1 - (0 : ℝ)) * _ at hr
    simp only [sub_zero, one_mul] at hr
    rw [hr, ← aloha_busy_expectation μ hQ (fun b => (1 - Y l b) * ∏ s ∈ univ.erase l, Y s b)]
    simp only [Y, p', avoidance_eq_silence]
  have hr (l : Fin 3) : M (univ.erase l) = x + a l := by
    unfold x
    rw [hM, hM, ha]
    exact (thm6_avoidance_moments p' hp w hw.1 hw.2).2.2.1 l
  have hnonneg (S : Finset (Fin 3)) : 0 ≤ M S := by
    rw [hM]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (hw.1 b)
      (Finset.prod_nonneg fun l _ => (hY l b).1)
  have hposC : 0 < M {i, j} := by
    refine hpos.trans_le ?_
    rw [← three_erase_eq k i j hik.symm hjk.symm hij, hr k]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => Nat.cast_nonneg _)
  change M {j, k} * M {i, j} ≤ x * M {j} ∧
    M {i, k} * M {i, j} ≤ x * M {i} ∧
    M {i} * M {j} ≤ M {i, j} at htilt
  have hprod := aloha_ct_three_product_from_two_tilts (hnonneg {j, k}) (hnonneg {i, k})
      hposC htilt.1 htilt.2.1 htilt.2.2
  rw [← three_erase_eq i j k hij hik hjk, ← three_erase_eq j i k hij.symm hjk hik,
    ← three_erase_eq k i j hik.symm hjk.symm hij, hr i, hr j, hr k] at hprod
  have hU : ({i, j, k} : Finset (Fin 3)) = univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hij, hik, hjk]
  change (∏ l, (x + a l)) ≤ x ^ 2
  rw [← hU, Finset.prod_insert (by simp [hij, hik]), Finset.prod_pair hjk]
  simpa only [mul_assoc] using hprod

/-- At any stable embedded three-queue law satisfying the cited silence
tilt inequalities, the fixed original access bounds admit a persistent
witness at the exact arrival rates. -/
theorem aloha_ct_three_fixed_rate_of_tilt_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : Fin 3 → I)
    (Q A : Ω → Fin 3 → ℕ) (hQ : Measurable Q) (hA : Measurable A)
    (hstat : (generalAlohaSlotMeasure μ 0 p).map (generalAlohaNextQueues Q A) = μ.map Q)
    (hint : ∀ l, Integrable (fun ω => (A ω l : ℝ)) μ)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hpos : 0 < alohaBusyMoment μ Q (fun l => (p l : ℝ)) univ)
    (htilt : let M := alohaBusyMoment μ Q (fun l => (p l : ℝ))
      M {j, k} * M {i, j} ≤ M univ * M {j} ∧
        M {i, k} * M {i, j} ≤ M univ * M {i} ∧
        M {i} * M {j} ≤ M {i, j}) :
    let rates := fun l => ∫ ω, (A ω l : ℝ) ∂μ
    rates ∈ hatLambda (fun l => (p l : ℝ)) ∧ rates ∈ regionM 3 := by
  intro rates
  have hprod := aloha_ct_three_product_of_tilt_moments μ p Q A hQ hA hstat hint
    i j k hij hik hjk hpos htilt
  obtain ⟨_, _, _, h₁, h₂⟩ :=
    aloha_ct_fixed_rate_of_avoidance_product (by decide) μ p Q A hQ hA hstat hint hpos hprod
  exact ⟨h₁, h₂⟩

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_three_product_of_tilt_moments, ``aloha_ct_three_fixed_rate_of_tilt_moments] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
