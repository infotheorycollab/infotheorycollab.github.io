import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.OperationalConverse

/-! A physical Gaussian code using a measurable encoder and a private seed. -/

open MeasureTheory ProbabilityTheory InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity.GaussianWiretapBlockCode

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev Source (n m : ℕ) := Fin (m+1) × V n
private abbrev Space (E : Type) (n m : ℕ) := (E × Source n m) × (V n × V n)

private def sourceLaw (n m : ℕ) (Q : ℝ) : Measure (Source n m) :=
  (toMeasure ProbDist.uniform).prod (heatNoise n Q)

private instance (n m : ℕ) (Q : ℝ) : IsProbabilityMeasure (sourceLaw n m Q) := by
  unfold sourceLaw
  infer_instance

/-- Independent message, state, seed and noise, with a pathwise energy cap. -/
def fromIndependentSeed {E : Type} [MeasurableSpace E] (σ : Measure E)
    [IsProbabilityMeasure σ] {n m : ℕ} {P Q A B : ℝ} (hP : 0 ≤ P)
    (enc : Fin (m+1) × V n × E → V n) (henc : Measurable enc)
    (dec : V n → Fin (m+1)) (hdec : Measurable dec)
    (hpow : ∀ x, (∑ i, enc x i ^ 2) ≤ (n:ℝ)*P) :
    GaussianWiretapBlockCode n P Q A B := by
  let μ := σ.prod (sourceLaw n m Q)
  let ν := (heatNoise n A).prod (heatNoise n B)
  let law := μ.prod ν
  let msg := fun z : Space E n m => z.1.2.1
  let state := fun z : Space E n m => z.1.2.2
  let seed := fun z : Space E n m => z.1.1
  let cost := fun z => ∑ i, (enc (msg z, state z, seed z) i)^2
  have hm : Measurable msg := by unfold msg; fun_prop
  have hs : Measurable state := by unfold state; fun_prop
  have he : Measurable seed := by unfold seed; fun_prop
  have hc : Measurable cost := Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp (henc.comp (hm.prodMk (hs.prodMk he)))).pow_const 2
  have hint : Integrable cost law := (integrable_const ((n:ℝ)*P)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      exact hpow (msg z, state z, seed z))
  have hsource : law.map Prod.fst = μ := measurePreserving_fst.map_eq
  have hnoise : law.map Prod.snd = ν := measurePreserving_snd.map_eq
  have hinput : law.map (Prod.snd ∘ Prod.fst) = sourceLaw n m Q := by
    rw [← Measure.map_map measurable_snd measurable_fst, hsource]
    exact measurePreserving_snd.map_eq
  have hmsg : law.map msg = toMeasure ProbDist.uniform := by
    change law.map (Prod.fst ∘ (Prod.snd ∘ Prod.fst)) = _
    rw [← Measure.map_map measurable_fst (measurable_snd.comp measurable_fst), hinput, sourceLaw]
    exact measurePreserving_fst.map_eq
  have hstate : law.map state = heatNoise n Q := by
    change law.map (Prod.snd ∘ (Prod.snd ∘ Prod.fst)) = _
    rw [← Measure.map_map measurable_snd (measurable_snd.comp measurable_fst), hinput, sourceLaw]
    exact measurePreserving_snd.map_eq
  have hy : law.map (Prod.fst ∘ Prod.snd) = heatNoise n A := by
    rw [← Measure.map_map measurable_fst measurable_snd, hnoise]
    exact measurePreserving_fst.map_eq
  have hz : law.map (Prod.snd ∘ Prod.snd) = heatNoise n B := by
    rw [← Measure.map_map measurable_snd measurable_snd, hnoise]
    exact measurePreserving_snd.map_eq
  refine
    { extraMessages := m
      Sample := Space E n m
      law := ⟨law, inferInstance⟩
      Seed := E
      msg := msg
      state := state
      seed := seed
      noiseY := Prod.fst ∘ Prod.snd
      noiseZ := Prod.snd ∘ Prod.snd
      msg_measurable := hm
      state_measurable := hs
      seed_measurable := he
      noiseY_measurable := measurable_fst.comp measurable_snd
      noiseZ_measurable := measurable_snd.comp measurable_snd
      msg_uniform := hmsg
      state_gaussian := hstate
      noiseY_gaussian := hy
      noiseZ_gaussian := hz
      msg_indep_state := ?_
      seed_indep := ?_
      receiver_indep := ?_
      noise_indep := ?_
      encode := enc
      encode_measurable := henc
      square_integrable := hint
      average_power := ?_
      decode := dec
      decode_measurable := hdec }
  · change IndepFun msg state law
    apply (indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable hs.aemeasurable).2
    change law.map (Prod.snd ∘ Prod.fst) = _
    rw [hinput, hmsg, hstate, sourceLaw]
  · change IndepFun seed (fun z => (msg z, state z)) law
    apply (indepFun_iff_map_prod_eq_prod_map_map he.aemeasurable
      (hm.prodMk hs).aemeasurable).2
    change law.map Prod.fst = (law.map (Prod.fst ∘ Prod.fst)).prod (law.map (Prod.snd ∘ Prod.fst))
    rw [← Measure.map_map measurable_fst measurable_fst, hsource, hinput,
      show μ.map Prod.fst = σ from measurePreserving_fst.map_eq]
  · exact indepFun_prod (μ := μ) (ν := ν)
      (show Measurable (fun z : E × Source n m => (z.2.1,z.2.2,z.1)) by fun_prop)
      measurable_id
  · change IndepFun (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) law
    apply (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp measurable_snd).aemeasurable
      (measurable_snd.comp measurable_snd).aemeasurable).2
    change law.map Prod.snd = (law.map (Prod.fst ∘ Prod.snd)).prod (law.map (Prod.snd ∘ Prod.snd))
    rw [hnoise, hy, hz]
  · by_cases hn : n = 0
    · simpa [hn] using hP
    apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).2
    calc
      ∫ z, cost z ∂law ≤ ∫ _ : Space E n m, (n:ℝ)*P ∂law :=
        integral_mono hint (integrable_const _) fun z => hpow _
      _ = P*n := by simp [mul_comm]

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``fromIndependentSeed
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "fromIndependentSeed depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity.GaussianWiretapBlockCode
