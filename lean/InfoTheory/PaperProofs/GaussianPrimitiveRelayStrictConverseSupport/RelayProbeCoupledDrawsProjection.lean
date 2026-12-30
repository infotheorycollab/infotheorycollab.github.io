import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryCoupledDraws

/-! Appending a Gaussian coupling draw preserves the original input and the old draws. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- Marginalize the kernel output and then map the conditioning state. -/
private theorem map_compProd_state_output {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) [IsProbabilityMeasure μ] (K : Kernel A B) [IsMarkovKernel K]
    (L : Kernel C D) [IsMarkovKernel L] {f : A → C} (hf : Measurable f)
    {g : B → D} (hg : Measurable g) (hK : K.map g = L.comap f hf) :
    (μ ⊗ₘ K).map (Prod.map f g) = (μ.map f) ⊗ₘ L := by
  have hG : Measurable (Prod.map (id : A → A) g) :=
    measurable_fst.prodMk (hg.comp measurable_snd)
  have hF : Measurable (Prod.map f (id : D → D)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  change (μ ⊗ₘ K).map (Prod.map f id ∘ Prod.map id g) = _
  rw [← Measure.map_map hF hG, ← Measure.compProd_map hg, hK]
  exact map_state_compProd_comap μ L hf

/-- Projecting the longer physical history to its tail recovers the entire
shorter experiment, including the input and original relay state. -/
theorem relayProbeHistoryStateJoint_map_tail {F : Type*} [MeasurableSpace F]
    [Countable F] [MeasurableSingletonClass F] {n j : ℕ}
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    (u : ℝ) :
    (relayProbeHistoryStateJoint ρ κ (j + 1) u).map
      (fun p => (p.1, p.2.1, fun i : Fin j => p.2.2 i.succ)) =
      relayProbeHistoryStateJoint ρ κ j u := by
  let A := F × V n × (Fin j → V n)
  let B := F × V n × (Fin (j + 1) → V n)
  let e : (Fin (j + 1) → V n) ≃ᵐ V n × (Fin j → V n) :=
    MeasurableEquiv.piFinSuccAbove (fun _ => V n) 0
  let f (p : B) : A := (p.1, p.2.1, fun i => p.2.2 i.succ)
  let T (p : A × V n) : B :=
    (p.1.1, p.1.2.1, relayProbeHistoryCons (u • p.1.2.1 + p.2) p.1.2.2)
  have hf : Measurable f := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp
      (measurable_snd.comp measurable_snd)))
  have hT : Measurable T := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk (e.symm.measurable.comp
      ((((measurable_const (a := u)).smul (measurable_fst.comp
        (measurable_snd.comp measurable_fst))).add measurable_snd).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
  have hEq : f ∘ T = Prod.fst := by
    funext p
    change (p.1.1, p.1.2.1, fun i => relayProbeGaussianCons
      (p.1.2.2, u • p.1.2.1 + p.2) i.succ) = p.1
    simp only [relayProbeGaussianCons_succ, Prod.eta]
  change (relayProbeHistoryStateJoint ρ κ (j + 1) u).map f = _
  rw [← relayProbeHistoryStateJoint_succ ρ κ u, Measure.map_map hf hT, hEq]
  simp [Measure.map_fst_prod]

/-- The extended physical joint law with the sequential Gaussian draws projects
to the exact earlier joint law when the newest observation and draw are removed. -/
theorem relayProbeCoupledDraws_map_tail {F : Type*} [MeasurableSpace F]
    [Countable F] [MeasurableSingletonClass F] {n : ℕ}
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    (u : ℝ) (m : (j : ℕ) → F × (Fin j → V n) → V n) (hm : ∀ j, Measurable (m j))
    (η : (j : ℕ) → Kernel ((F × (Fin j → V n)) × V n) (V n))
    (hη : ∀ j, IsMarkovKernel (η j)) (j : ℕ) :
    let obs (k : ℕ) (p : F × V n × (Fin k → V n)) := (p.1, p.2.2)
    let hObs (k : ℕ) : Measurable (obs k) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    let P (k : ℕ) := relayProbeHistoryStateJoint ρ κ k u ⊗ₘ
      (relayProbeCoupledDraws u m hm η k).comap (obs k) (hObs k)
    (P (j + 1)).map (fun p => ((p.1.1, p.1.2.1, fun i : Fin j => p.1.2.2 i.succ),
      fun i : Fin j => p.2 i.succ)) = P j := by
  let H (k : ℕ) := Fin k → V n
  let J (k : ℕ) := relayProbeHistoryStateJoint ρ κ k u
  let obs (k : ℕ) (p : F × V n × H k) := (p.1, p.2.2)
  have hObs (k : ℕ) : Measurable (obs k) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  let χ (k : ℕ) := relayProbeCoupledDraws u m hm η k
  let K (k : ℕ) := (χ k).comap (obs k) (hObs k)
  let e := relayProbeStateHistoryCenteredEquiv (hm j) u
  let f (p : F × V n × H (j + 1)) : F × V n × H j :=
    (p.1, p.2.1, fun i => p.2.2 i.succ)
  let g (a : H (j + 1)) : H j := fun i => a i.succ
  have hg : Measurable g := Measurable.of_eval fun i => measurable_pi_apply i.succ
  have hf : Measurable f := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (hg.comp (measurable_snd.comp measurable_snd)))
  haveI (k : ℕ) : IsMarkovKernel (χ k) := relayProbeCoupledDraws_markov u m hm η hη k
  haveI (k : ℕ) : IsMarkovKernel (K k) := by
    dsimp [K]
    infer_instance
  haveI : IsMarkovKernel (η j) := hη j
  haveI : IsProbabilityMeasure (J (j + 1)) := by
    let W (p : (F × V n) × H (j + 1)) :=
      (p.1.1, p.1.2, fun i => u • p.1.2 + p.2 i)
    have hW : Measurable W := (measurable_fst.comp measurable_fst).prodMk
      ((measurable_relayProbeHistoryShift u).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  let B := (χ j).comap Prod.fst measurable_fst ×ₖ η j
  have hCons : g ∘ relayProbeGaussianCons = (Prod.fst : H j × V n → H j) := by
    funext p i
    exact relayProbeGaussianCons_succ p i
  have hMap : (K (j + 1)).map g = (K j).comap f hf := by
    apply Kernel.ext
    intro p
    rw [Kernel.map_apply _ hg]
    change ((B.map relayProbeGaussianCons) (e (obs (j + 1) p))).map g =
      χ j (obs j (f p))
    rw [Kernel.map_apply _ measurable_relayProbeGaussianCons,
      Measure.map_map hg measurable_relayProbeGaussianCons, hCons]
    rw [← Kernel.map_apply _ measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod]
    rfl
  change (J (j + 1) ⊗ₘ K (j + 1)).map (Prod.map f g) = J j ⊗ₘ K j
  rw [map_compProd_state_output (J (j + 1)) (K (j + 1)) (K j) hf hg hMap]
  rw [relayProbeHistoryStateJoint_map_tail ρ κ u]

/-- The head Gaussian in the recursive family has exactly the single-step
kernel on the newest observed history. -/
theorem relayProbeCoupledDraws_map_head {F : Type*} [MeasurableSpace F] {n : ℕ}
    (u : ℝ) (m : (j : ℕ) → F × (Fin j → V n) → V n) (hm : ∀ j, Measurable (m j))
    (η : (j : ℕ) → Kernel ((F × (Fin j → V n)) × V n) (V n))
    (hη : ∀ j, IsMarkovKernel (η j)) (j : ℕ)
    (μ : Measure (F × V n × (Fin (j + 1) → V n))) [IsProbabilityMeasure μ] :
    let obs (p : F × V n × (Fin (j + 1) → V n)) := (p.1, p.2.2)
    let hObs : Measurable obs := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    let e := relayProbeStateHistoryCenteredEquiv (hm j) u
    let K := (relayProbeCoupledDraws u m hm η (j + 1)).comap obs hObs
    (μ ⊗ₘ K).map (fun p => (p.1, p.2 0)) =
      μ ⊗ₘ (η j).comap (e ∘ obs) (e.measurable.comp hObs) := by
  let H := Fin j → V n
  let H' := Fin (j + 1) → V n
  let obs (p : F × V n × H') := (p.1, p.2.2)
  have hObs : Measurable obs := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  let e := relayProbeStateHistoryCenteredEquiv (hm j) u
  let χ (k : ℕ) := relayProbeCoupledDraws u m hm η k
  let K := (χ (j + 1)).comap obs hObs
  let B := (χ j).comap Prod.fst measurable_fst ×ₖ η j
  let L := (η j).comap (e ∘ obs) (e.measurable.comp hObs)
  let g (x : H') := x 0
  have hg : Measurable g := measurable_pi_apply 0
  haveI (k : ℕ) : IsMarkovKernel (χ k) := relayProbeCoupledDraws_markov u m hm η hη k
  haveI : IsMarkovKernel (η j) := hη j
  have hCons : g ∘ relayProbeGaussianCons = (Prod.snd : H × V n → V n) :=
    funext relayProbeGaussianCons_zero
  have hMap : K.map g = L := by
    apply Kernel.ext
    intro p
    rw [Kernel.map_apply _ hg]
    change ((B.map relayProbeGaussianCons) (e (obs p))).map g = η j (e (obs p))
    rw [Kernel.map_apply _ measurable_relayProbeGaussianCons,
      Measure.map_map hg measurable_relayProbeGaussianCons, hCons]
    rw [← Kernel.map_apply _ measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod]
  change (μ ⊗ₘ K).map (Prod.map id g) = μ ⊗ₘ L
  rw [← Measure.compProd_map hg, hMap]

/-- Under the joint physical law, every correlation lower bound established when
its draw is appended persists through later probes and coupling draws. -/
theorem relayProbeCoupledDraws_covariance_family {F : Type*} [MeasurableSpace F]
    [Countable F] [MeasurableSingletonClass F] {n : ℕ}
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    (u : ℝ) (m : (j : ℕ) → F × (Fin j → V n) → V n) (hm : ∀ j, Measurable (m j))
    (η : (j : ℕ) → Kernel ((F × (Fin j → V n)) × V n) (V n))
    (hη : ∀ j, IsMarkovKernel (η j)) (b : ℕ → ℝ)
    (hNewest : ∀ j,
      let obs (p : F × V n × (Fin (j + 1) → V n)) := (p.1, p.2.2)
      let e := relayProbeStateHistoryCenteredEquiv (hm j) u
      let hE : Measurable (e ∘ obs) := e.measurable.comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      b (j + 1) ≤ (1 / (n : ℝ)) * ∫ p, dot p.1.2.1 p.2
        ∂(relayProbeHistoryStateJoint ρ κ (j + 1) u ⊗ₘ (η j).comap (e ∘ obs) hE))
    (j : ℕ) :
    let obs (k : ℕ) (p : F × V n × (Fin k → V n)) := (p.1, p.2.2)
    let hObs (k : ℕ) : Measurable (obs k) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    let P (k : ℕ) := relayProbeHistoryStateJoint ρ κ k u ⊗ₘ
      (relayProbeCoupledDraws u m hm η k).comap (obs k) (hObs k)
    ∀ i : Fin j, b (j - i.1) ≤ (1 / (n : ℝ)) * ∫ p, dot p.1.2.1 (p.2 i) ∂(P j) := by
  let H (k : ℕ) := Fin k → V n
  let Ω (k : ℕ) := F × V n × H k
  let J (k : ℕ) := relayProbeHistoryStateJoint ρ κ k u
  let obs (k : ℕ) (p : Ω k) := (p.1, p.2.2)
  have hObs (k : ℕ) : Measurable (obs k) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  let P (k : ℕ) := J k ⊗ₘ (relayProbeCoupledDraws u m hm η k).comap (obs k) (hObs k)
  haveI (k : ℕ) : IsProbabilityMeasure (J k) := by
    let W (p : (F × V n) × H k) := (p.1.1, p.1.2, fun i => u • p.1.2 + p.2 i)
    have hW : Measurable W := (measurable_fst.comp measurable_fst).prodMk
      ((measurable_relayProbeHistoryShift u).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  change ∀ i : Fin j, b (j - i.1) ≤ (1 / (n : ℝ)) * ∫ p, dot p.1.2.1 (p.2 i) ∂(P j)
  induction j with
  | zero => exact fun i => Fin.elim0 i
  | succ j ih =>
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · let A (p : Ω (j + 1) × H (j + 1)) := (p.1, p.2 0)
      let g (p : Ω (j + 1) × V n) := dot p.1.2.1 p.2
      have hA : Measurable A := measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
      have hg : Measurable g := measurable_dot.comp
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
      have hM := relayProbeCoupledDraws_map_head u m hm η hη j (J (j + 1))
      change (P (j + 1)).map A = _ at hM
      change b (j + 1) ≤ (1 / (n : ℝ)) * ∫ p, g (A p) ∂(P (j + 1))
      rw [← integral_map hA.aemeasurable hg.aestronglyMeasurable, hM]
      exact hNewest j
    · let A (p : Ω (j + 1) × H (j + 1)) : Ω j × H j :=
        ((p.1.1, p.1.2.1, fun l => p.1.2.2 l.succ), fun l => p.2 l.succ)
      let g (p : Ω j × H j) := dot p.1.2.1 (p.2 k)
      have hA : Measurable A := ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
          (Measurable.of_eval fun l => (measurable_pi_apply l.succ).comp
            (measurable_snd.comp (measurable_snd.comp measurable_fst))))).prodMk
        (Measurable.of_eval fun l => (measurable_pi_apply l.succ).comp measurable_snd)
      have hg : Measurable g := measurable_dot.comp
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_pi_apply k).comp measurable_snd))
      have hM : (P (j + 1)).map A = P j :=
        relayProbeCoupledDraws_map_tail ρ κ u m hm η hη j
      change b (j + 1 - (k.1 + 1)) ≤ (1 / (n : ℝ)) * ∫ p, g (A p) ∂(P (j + 1))
      rw [Nat.add_sub_add_right, ← integral_map hA.aemeasurable hg.aestronglyMeasurable, hM]
      exact ih k

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
