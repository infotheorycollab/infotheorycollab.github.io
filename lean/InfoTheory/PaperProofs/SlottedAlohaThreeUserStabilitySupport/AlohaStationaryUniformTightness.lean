import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaQueueMomentFiniteness
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ExactIdentityClosure
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaTightOrderedLimit
import Lean.Util.CollectAxioms

/-! Uniform stationary tightness on the persistent-service rectangle. -/

open MeasureTheory Filter Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem nat_moment_of_cubic {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {μ : Measure S} (X : S → ℕ) {k : ℕ} (hk : k ≤ 3)
    (h : Integrable (fun x => (X x : ℝ)^3) μ) (hk0 : 0 < k) :
    Integrable (fun x => (X x : ℝ)^k) μ := by
  apply h.mono' Measurable.of_discrete.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
    by_cases hx : X x = 0
    · simp [hx, hk0.ne']
    · have hx1 : (1 : ℝ) ≤ X x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
      exact pow_le_pow_right₀ hx1 hk

private theorem nat_integrable_of_square {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {μ : Measure S} (X : S → ℕ) (h : Integrable (fun x => (X x : ℝ)^2) μ) :
    Integrable (fun x => (X x : ℝ)) μ := by
  apply h.mono' Measurable.of_discrete.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) (X x)

private theorem weighted_stationary_service_lower (π : PMF (ℕ × ℕ))
    (X Y : ℕ × ℕ → ℕ) (hX : Integrable (fun q => (X q : ℝ)) π.toMeasure)
    {s r : ℝ} (hrs : s ≤ r) :
    s * (∫ q, (X q : ℝ) ∂π.toMeasure) ≤
      r * (∫ q, if Y q = 0 then (X q : ℝ) else 0 ∂π.toMeasure) +
      s * (∫ q, if 0 < Y q then (X q : ℝ) else 0 ∂π.toMeasure) := by
  let X₀ := fun q => if Y q = 0 then (X q : ℝ) else 0
  let Xbusy := fun q => if 0 < Y q then (X q : ℝ) else 0
  have h₀ : Integrable X₀ π.toMeasure := by
    apply hX.mono' Measurable.of_discrete.aestronglyMeasurable
    exact ae_of_all _ fun q => by
      by_cases hq : Y q = 0 <;> simp [X₀,hq]
  have hbusy : Integrable Xbusy π.toMeasure := by
    apply hX.mono' Measurable.of_discrete.aestronglyMeasurable
    exact ae_of_all _ fun q => by
      by_cases hq : 0 < Y q <;> simp [Xbusy,hq]
  have hparts : (fun q => (X q : ℝ)) = fun q => X₀ q + Xbusy q := by
    funext q
    by_cases hq : Y q = 0
    · simp [X₀,Xbusy,hq]
    · simp [X₀,Xbusy,hq,Nat.pos_of_ne_zero hq]
  change s * (∫ q, (X q : ℝ) ∂π.toMeasure) ≤
    r * (∫ q, X₀ q ∂π.toMeasure) + s * (∫ q, Xbusy q ∂π.toMeasure)
  rw [hparts, integral_add h₀ hbusy, mul_add]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_right hrs
  exact integral_nonneg fun q => by dsimp [X₀]; split_ifs <;> positivity

/-- The two exact slot moment equations bound the mean queue lengths
by the arrival second moments and persistent-service gaps. -/
theorem aloha_stationary_persistent_mean_bound (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (h : AlohaSquareMoments P π A2 A3) :
    2*(P.s2-P.lam2)*(∫ q, (q.1 : ℝ) ∂π.toMeasure) ≤
      (∫ n : ℕ, (n : ℝ)^2 ∂A2.toMeasure) + P.lam2 - 2*P.lam2^2 ∧
    2*(P.s3-P.lam3)*(∫ q, (q.2 : ℝ) ∂π.toMeasure) ≤
      (∫ n : ℕ, (n : ℝ)^2 ∂A3.toMeasure) + P.lam3 - 2*P.lam3^2 := by
  obtain ⟨h2,h3⟩ := aloha_individual_second_moments P π A2 A3 hinv h
  have hf2 := weighted_stationary_service_lower π Prod.fst Prod.snd
    (nat_integrable_of_square Prod.fst h.queue2) (show P.s2 ≤ P.r2 by linarith [P.s2_add_c,P.c_pos])
  have hf3 := weighted_stationary_service_lower π Prod.snd Prod.fst
    (nat_integrable_of_square Prod.snd h.queue3) (show P.s3 ≤ P.r3 by linarith [P.s3_add_c,P.c_pos])
  rw [h2] at hf2
  rw [h3] at hf3
  exact ⟨by linarith only [hf2], by linarith only [hf3]⟩

private theorem queueBox_tail_le_first_moments (π : PMF (ℕ × ℕ)) (k : ℕ)
    (h1 : Integrable (fun q : ℕ × ℕ => (q.1 : ℝ)) π.toMeasure)
    (h2 : Integrable (fun q : ℕ × ℕ => (q.2 : ℝ)) π.toMeasure) :
    (k : ℝ)*π.toMeasure.real (alohaQueueBox k k)ᶜ ≤
      (∫ q, (q.1 : ℝ) ∂π.toMeasure) + (∫ q, (q.2 : ℝ) ∂π.toMeasure) := by
  let B := (alohaQueueBox k k)ᶜ
  have hm : MeasurableSet B := MeasurableSet.of_discrete
  calc
    _ = ∫ q, B.indicator (fun _ => (k : ℝ)) q ∂π.toMeasure := by
      rw [integral_indicator_const _ hm, smul_eq_mul, mul_comm]
    _ ≤ ∫ q : ℕ × ℕ, (q.1 : ℝ)+(q.2 : ℝ) ∂π.toMeasure := by
      apply integral_mono ((integrable_const (k : ℝ)).indicator hm) (h1.add h2)
      intro q
      simp only [Pi.add_apply]
      by_cases hq : q ∈ B
      · rw [indicator_of_mem hq]
        have h : k ≤ q.1 ∨ k ≤ q.2 := by
          simpa only [B, mem_compl_iff, alohaQueueBox, mem_prod, mem_Iio, not_and_or, not_lt] using hq
        exact_mod_cast (show k ≤ q.1+q.2 by omega)
      · rw [indicator_of_notMem hq]
        positivity
    _ = _ := integral_add h1 h2

/-- A uniform lower bound on the two persistent-service gaps and a uniform
upper bound on the arrival second moments control the stationary box tails. -/
theorem aloha_stationary_rectangle_tail (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : Integrable (fun n : ℕ => (n : ℝ)^3) A2.toMeasure)
    (hA3 : Integrable (fun n : ℕ => (n : ℝ)^3) A3.toMeasure)
    (hmean2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hmean3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3)
    {δ M : ℝ} (hδ : 0 < δ) (hg2 : δ ≤ P.s2-P.lam2) (hg3 : δ ≤ P.s3-P.lam3)
    (hM2 : (∫ n : ℕ, (n : ℝ)^2 ∂A2.toMeasure) ≤ M)
    (hM3 : (∫ n : ℕ, (n : ℝ)^2 ∂A3.toMeasure) ≤ M) (k : ℕ) :
    δ*((k : ℝ)*π.toMeasure.real (alohaQueueBox k k)ᶜ) ≤ M+1 := by
  have hstab2 : P.lam2 < P.s2 := by linarith only [hδ,hg2]
  have hstab3 : P.lam3 < P.s3 := by linarith only [hδ,hg3]
  obtain ⟨hQ2,hQ3⟩ := aloha_stationary_square_moments P π A2 A3 hinv hA2 hA3 hmean2 hmean3 hstab2 hstab3
  have ha2 := nat_moment_of_cubic id (by decide : 2 ≤ 3) hA2 (by decide)
  have ha3 := nat_moment_of_cubic id (by decide : 2 ≤ 3) hA3 (by decide)
  obtain ⟨h2,h3⟩ := aloha_stationary_persistent_mean_bound P π A2 A3 hinv
    ⟨hQ2,hQ3,ha2,ha3,hmean2,hmean3⟩
  have hLambda2 : P.lam2 ≤ 1 := by linarith [P.s2_add_s3_lt_one,P.s3_pos]
  have hLambda3 : P.lam3 ≤ 1 := by linarith [P.s2_add_s3_lt_one,P.s2_pos]
  have hQ2₀ : 0 ≤ ∫ q, (q.1 : ℝ) ∂π.toMeasure := integral_nonneg fun _ => Nat.cast_nonneg _
  have hQ3₀ : 0 ≤ ∫ q, (q.2 : ℝ) ∂π.toMeasure := integral_nonneg fun _ => Nat.cast_nonneg _
  have hb2 := mul_le_mul_of_nonneg_right hg2 hQ2₀
  have hb3 := mul_le_mul_of_nonneg_right hg3 hQ3₀
  have htail := mul_le_mul_of_nonneg_left
    (queueBox_tail_le_first_moments π k
      (nat_integrable_of_square Prod.fst hQ2) (nat_integrable_of_square Prod.snd hQ3)) hδ.le
  nlinarith only [hb2,hb3,h2,h3,hLambda2,hLambda3,hM2,hM3,htail,sq_nonneg P.lam2,sq_nonneg P.lam3]

/-- The uniform real box-tail estimate gives tightness for a family of
queue PMFs. -/
theorem aloha_queueBox_tight_of_uniform_tail {ι : Type*} (π : ι → PMF (ℕ × ℕ))
    {δ C : ℝ} (hδ : 0 < δ)
    (h : ∀ (i : ι) (k : ℕ), δ*((k : ℝ)*(π i).toMeasure.real (alohaQueueBox k k)ᶜ) ≤ C) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ k, ∀ i, (π i).toMeasure (alohaQueueBox k k)ᶜ ≤ ε := by
  intro ε hε
  by_cases htop : ε = ∞
  · exact ⟨0,fun _ => by rw [htop]; exact le_top⟩
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  obtain ⟨k,hk⟩ := exists_nat_gt (C/(δ*ε.toReal))
  refine ⟨k,fun i => ?_⟩
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) htop).mp
  change (π i).toMeasure.real (alohaQueueBox k k)ᶜ ≤ ε.toReal
  by_contra! hbad
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbad.le hk0) hδ.le
  have hh := (div_lt_iff₀ (mul_pos hδ hεr)).mp hk
  nlinarith only [h i k, hmul, hh]

open Lean Elab Command in
run_cmd do
  for n in [``aloha_stationary_persistent_mean_bound, ``aloha_stationary_rectangle_tail,
      ``aloha_queueBox_tight_of_uniform_tail] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
