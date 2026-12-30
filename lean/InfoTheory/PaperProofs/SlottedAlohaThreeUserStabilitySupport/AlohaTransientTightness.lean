import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaInteriorSlotMoments
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaTightOrderedLimit
import Lean.Util.CollectAxioms

/-! The strict-branch drift yields uniform transient tightness from empty queues. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem transient_integrated_drift (P : Params3) (A2 A3 : PMF ℕ) (p : PMF (ℕ × ℕ))
    (V W : ℕ × ℕ → ℕ) {C δ : ℝ} (hδ : 0 < δ) (hWV : ∀ q, W q ≤ V q)
    (hV : Integrable (fun q => (V q : ℝ)) p.toMeasure)
    (hstep : ∀ q, Integrable (fun z => (V (alohaSlotUpdate (q,z)) : ℝ)) (alohaSlotNoiseMeasure P A2 A3) ∧
      (∫ z, (V (alohaSlotUpdate (q,z)) : ℝ) ∂alohaSlotNoiseMeasure P A2 A3) - (V q : ℝ) ≤
        C - δ*(W q : ℝ)) :
    Integrable (fun q => (V q : ℝ)) (p.bind (alohaAccessBitSlotLaw P A2 A3)).toMeasure ∧
      (∫ q, (V q : ℝ) ∂(p.bind (alohaAccessBitSlotLaw P A2 A3)).toMeasure) -
        (∫ q, (V q : ℝ) ∂p.toMeasure) ≤ C - δ*(∫ q, (W q : ℝ) ∂p.toMeasure) := by
  let ν := alohaSlotNoiseMeasure P A2 A3
  let f := fun z : (ℕ × ℕ) × AlohaSlotNoise => (V (alohaSlotUpdate z) : ℝ)
  have hf : Integrable f (p.toMeasure.prod ν) := by
    apply (integrable_prod_iff Measurable.of_discrete.aestronglyMeasurable).2
    refine ⟨ae_of_all _ fun q => (hstep q).1, ?_⟩
    apply (hV.add (integrable_const C)).mono' Measurable.of_discrete.aestronglyMeasurable
    refine ae_of_all _ fun q => ?_
    have hnn : 0 ≤ ∫ z, f (q,z) ∂ν := integral_nonneg fun _ => Nat.cast_nonneg _
    simp only [f, ν, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), Pi.add_apply] at hnn ⊢
    rw [abs_of_nonneg hnn]
    have hq := (hstep q).2
    linarith only [hq, mul_nonneg hδ.le (Nat.cast_nonneg (W q) : 0 ≤ (W q : ℝ))]
  have hmap : (p.toMeasure.prod ν).map alohaSlotUpdate = _ :=
    aloha_slot_update_map P p A2 A3
  have hm : Measurable alohaSlotUpdate := Measurable.of_discrete
  have hW : Integrable (fun q => (W q : ℝ)) p.toMeasure := by
    apply hV.mono' Measurable.of_discrete.aestronglyMeasurable
    exact ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hWV q
  rw [← hmap]
  refine ⟨(integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hm.aemeasurable).2 hf, ?_⟩
  rw [integral_map hm.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  change (∫ z, f z ∂p.toMeasure.prod ν) - _ ≤ _
  rw [integral_prod f hf]
  have hVC : Integrable (fun q => (V q : ℝ) + C) p.toMeasure := hV.add (integrable_const C)
  have hR : Integrable (fun q => (V q : ℝ) + C - δ*(W q : ℝ)) p.toMeasure :=
    hVC.sub (hW.const_mul δ)
  have hb := integral_mono (Integrable.integral_prod_left hf) hR (fun q => by
    have hq := (hstep q).2
    change (∫ z, (V (alohaSlotUpdate (q,z)) : ℝ) ∂ν) ≤ _
    linarith only [hq])
  rw [integral_sub hVC (hW.const_mul δ),
    integral_add hV (integrable_const C), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hb
  linarith only [hb]

private theorem box_complement_mono (p : ℕ → PMF (ℕ × ℕ))
    (hord : ∀ n, alohaOrderedCoupling (p n) (p (n+1))) (k : ℕ) :
    Monotone (fun n => (p n).toMeasure.real (alohaQueueBox k k)ᶜ) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := ENNReal.toReal_mono (measure_ne_top _ _)
    (aloha_ordered_coupling_lower _ _ (hord n) (alohaQueueBox k k) (aloha_queueBox_lower k k))
  change (p (n+1)).toMeasure.real (alohaQueueBox k k) ≤
    (p n).toMeasure.real (alohaQueueBox k k) at h
  simp only [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
  exact sub_le_sub_left h 1

private theorem box_tail_le_square_moment (p : PMF (ℕ × ℕ)) (k : ℕ)
    (hW : Integrable (fun q : ℕ × ℕ => (q.1 : ℝ)^2+(q.2 : ℝ)^2) p.toMeasure) :
    (k : ℝ)*p.toMeasure.real (alohaQueueBox k k)ᶜ ≤
      ∫ q : ℕ × ℕ, (q.1 : ℝ)^2+(q.2 : ℝ)^2 ∂p.toMeasure := by
  let B := (alohaQueueBox k k)ᶜ
  have hm : MeasurableSet B := MeasurableSet.of_discrete
  calc
    _ = ∫ q, B.indicator (fun _ => (k : ℝ)) q ∂p.toMeasure := by
      rw [integral_indicator_const _ hm, smul_eq_mul, mul_comm]
    _ ≤ _ := integral_mono ((integrable_const (k : ℝ)).indicator hm) hW (fun q => by
      by_cases hq : q ∈ B
      · rw [indicator_of_mem hq]
        have h : k ≤ q.1 ∨ k ≤ q.2 := by
          simpa only [B, mem_compl_iff, alohaQueueBox, mem_prod, mem_Iio, not_and_or, not_lt] using hq
        have h1 : q.1 ≤ q.1^2 := Nat.le_self_pow (by decide) _
        have h2 : q.2 ≤ q.2^2 := Nat.le_self_pow (by decide) _
        exact_mod_cast (show k ≤ q.1^2+q.2^2 by omega)
      · rw [indicator_of_notMem hq]
        positivity)

/-- A cubic Foster drift with a quadratic coercive term gives an exact
uniform upper bound on the tail of the actual, empty-start Markov law. -/
theorem aloha_empty_start_tail_of_drift (P : Params3) (A2 A3 : PMF ℕ)
    (V : ℕ × ℕ → ℕ) {C δ : ℝ} (hδ : 0 < δ)
    (hWV : ∀ q, q.1^2+q.2^2 ≤ V q)
    (hstep : ∀ q, Integrable (fun z => (V (alohaSlotUpdate (q,z)) : ℝ)) (alohaSlotNoiseMeasure P A2 A3) ∧
      (∫ z, (V (alohaSlotUpdate (q,z)) : ℝ) ∂alohaSlotNoiseMeasure P A2 A3) - (V q : ℝ) ≤
        C - δ*((q.1 : ℝ)^2+(q.2 : ℝ)^2))
    (k n : ℕ) :
    δ*((k : ℝ)*(alohaQueueIterate P A2 A3 (PMF.pure (0,0)) n).toMeasure.real
      (alohaQueueBox k k)ᶜ) ≤ C := by
  let p := alohaQueueIterate P A2 A3 (PMF.pure (0,0))
  let W := fun q : ℕ × ℕ => q.1^2+q.2^2
  let v (n : ℕ) := ∫ q, (V q : ℝ) ∂(p n).toMeasure
  let w (n : ℕ) := ∫ q, (W q : ℝ) ∂(p n).toMeasure
  have hs (q) : Integrable (fun z => (V (alohaSlotUpdate (q,z)) : ℝ)) (alohaSlotNoiseMeasure P A2 A3) ∧
      (∫ z, (V (alohaSlotUpdate (q,z)) : ℝ) ∂alohaSlotNoiseMeasure P A2 A3) - (V q : ℝ) ≤
        C - δ*(W q : ℝ) := by simpa only [W, Nat.cast_add, Nat.cast_pow] using hstep q
  have hi (n : ℕ) : Integrable (fun q => (V q : ℝ)) (p n).toMeasure := by
    induction n with
    | zero =>
      rw [show p 0 = PMF.pure (0,0) by rfl, PMF.toMeasure_pure]
      exact integrable_dirac (by simp)
    | succ m hm => exact (transient_integrated_drift P A2 A3 (p m) V W hδ hWV hm hs).1
  have hd (m : ℕ) : v (m+1) - v m ≤ C - δ*w m :=
    (transient_integrated_drift P A2 A3 (p m) V W hδ hWV (hi m) hs).2
  have hw (m : ℕ) : Integrable (fun q => (W q : ℝ)) (p m).toMeasure := by
    apply (hi m).mono' Measurable.of_discrete.aestronglyMeasurable
    exact ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hWV q
  let a (m : ℕ) := (p m).toMeasure.real (alohaQueueBox k k)ᶜ
  have ha : Monotone a := box_complement_mono p (aloha_empty_iterate_increasing P A2 A3) k
  have htail (m : ℕ) : (k : ℝ)*a m ≤ w m := by
    have h := box_tail_le_square_moment (p m) k (by
      simpa only [W, Nat.cast_add,Nat.cast_pow] using hw m)
    simpa only [a,w,W,Nat.cast_add,Nat.cast_pow] using h
  change δ*((k : ℝ)*a n) ≤ C
  by_contra! hn
  let d := δ*((k : ℝ)*a n) - C
  have hdpos : 0 < d := sub_pos.mpr hn
  have hdrop (j : ℕ) : v (n+j) ≤ v n - j*d := by
    induction j with
    | zero => simp
    | succ j hj =>
      have h₁ := mul_le_mul_of_nonneg_left (ha (Nat.le_add_right n j)) (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
      have h₂ := mul_le_mul_of_nonneg_left (h₁.trans (htail (n+j))) hδ.le
      have hnxt := hd (n+j)
      rw [Nat.cast_succ]
      change v (n+j+1) ≤ v n - ((j : ℝ)+1)*d
      dsimp only [d] at *
      linarith only [hj, h₂, hnxt]
  obtain ⟨j,hj⟩ := exists_nat_gt (v n / d)
  have hneg : v n - j*d < 0 := by
    have h := (div_lt_iff₀ hdpos).mp hj
    linarith only [h]
  have hv0 : 0 ≤ v (n+j) := integral_nonneg fun _ => Nat.cast_nonneg _
  exact (not_lt_of_ge hv0) ((hdrop j).trans_lt hneg)

/-- Empty-start queue laws in the first strict stability branch are tight. -/
theorem aloha_branch_one_empty_start_tight (P : Params3) (A2 A3 : PMF ℕ)
    (hA2 : Integrable (fun n : ℕ => (n : ℝ)^3) A2.toMeasure)
    (hA3 : Integrable (fun n : ℕ => (n : ℝ)^3) A3.toMeasure)
    (hmean2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hmean3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3) (hB : P.Branch1) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ k, ∀ n,
      (alohaQueueIterate P A2 A3 (PMF.pure (0,0)) n).toMeasure (alohaQueueBox k k)ᶜ ≤ ε := by
  obtain ⟨V,C,δ,_,hδ,hWV,hstep⟩ := aloha_branch_one_slot_drift P A2 A3 hA2 hA3 hmean2 hmean3 hB
  intro ε hε
  by_cases htop : ε = ∞
  · exact ⟨0,fun _ => by rw [htop]; exact le_top⟩
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  obtain ⟨k,hk⟩ := exists_nat_gt (C/(δ*ε.toReal))
  refine ⟨k,fun n => ?_⟩
  let μ := (alohaQueueIterate P A2 A3 (PMF.pure (0,0)) n).toMeasure
  let B := (alohaQueueBox k k)ᶜ
  have hmass : δ*((k : ℝ)*μ.real B) ≤ C :=
    aloha_empty_start_tail_of_drift P A2 A3 V hδ hWV hstep k n
  have hh := (div_lt_iff₀ (mul_pos hδ hεr)).mp hk
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ B) htop).mp
  change μ.real B ≤ ε.toReal
  by_contra! hbad
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbad.le hk0) hδ.le
  nlinarith only [hh, hmul, hmass]

open Lean Elab Command in
run_cmd do
  for n in [``aloha_empty_start_tail_of_drift,``aloha_branch_one_empty_start_tight] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
