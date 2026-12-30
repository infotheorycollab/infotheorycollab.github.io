import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.JointPush
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Transport
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Peeling one letter from a block

`W` and `V` are the spaces of the remaining letters. -/

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

variable {A W V : Type*} [MeasurableSpace A] [MeasurableSpace W] [MeasurableSpace V]

/-- Move the first letter into the history. -/
def peel (J : Measure (A × (ℝ × W))) : Measure ((A × ℝ) × W) :=
  J.map fun p => ((p.1, p.2.1), p.2.2)

theorem measurable_peel : Measurable fun p : A × (ℝ × W) => ((p.1, p.2.1), p.2.2) := by fun_prop

instance (J : Measure (A × (ℝ × W))) [IsProbabilityMeasure J] : IsProbabilityMeasure (peel J) :=
  (Measure.isProbabilityMeasure_map_iff measurable_peel.aemeasurable).mpr
    inferInstance

theorem lintegral_peel (J : Measure (A × (ℝ × W))) {f : (A × ℝ) × W → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂peel J = ∫⁻ p, f ((p.1, p.2.1), p.2.2) ∂J := lintegral_map hf measurable_peel

theorem peel_fst_fst (J : Measure (A × (ℝ × W))) : (peel J).fst.fst = J.fst := by
  simp only [peel, Measure.fst]
  rw [Measure.map_map measurable_fst measurable_peel,
    Measure.map_map measurable_fst (measurable_fst.comp measurable_peel)]
  rfl

theorem peel_fst_snd (J : Measure (A × (ℝ × W))) : (peel J).fst.snd = J.snd.fst := by
  simp only [peel, Measure.fst, Measure.snd]
  rw [Measure.map_map measurable_fst measurable_peel,
    Measure.map_map measurable_snd (measurable_fst.comp measurable_peel),
    Measure.map_map measurable_fst measurable_snd]
  rfl

theorem peel_snd (J : Measure (A × (ℝ × W))) : (peel J).snd = J.snd.snd := by
  simp only [peel, Measure.snd]
  rw [Measure.map_map measurable_snd measurable_peel, Measure.map_map measurable_snd measurable_snd]
  rfl

theorem peel_prod (μ : Measure A) (ν : Measure ℝ) (ρ : Measure W) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    peel (μ.prod (ν.prod ρ)) = (μ.prod ν).prod ρ := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_peel _ hf, lintegral_prod _ (by fun_prop),
    lintegral_prod _ hf.aemeasurable, lintegral_prod _ hf.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun a => ?_
  rw [lintegral_prod _ (by fun_prop)]

/-- Divergence is unchanged by moving a letter into the history. -/
theorem klDiv_peel (J J' : Measure (A × (ℝ × W))) [IsFiniteMeasure J] [IsFiniteMeasure J'] :
    klDiv (peel J) (peel J') = klDiv J J' :=
  klDiv_map_measurableEquiv J J' (MeasurableEquiv.prodAssoc (α := A) (β := ℝ) (γ := W)).symm

/-- Chain rule: the first letter, then the rest given the enlarged history. -/
theorem klDiv_peel_split [StandardBorelSpace W] [Nonempty W] (J : Measure (A × (ℝ × W)))
    [IsProbabilityMeasure J] (ν : Measure ℝ) (ρ : Measure W) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] :
    klDiv J (J.fst.prod (ν.prod ρ)) =
      klDiv (peel J).fst ((peel J).fst.fst.prod ν) + klDiv (peel J) ((peel J).fst.prod ρ) := by
  rw [← klDiv_peel, peel_prod, peel_fst_fst]
  have h := klDiv_compProd_eq_add (peel J).fst (J.fst.prod ν) (peel J).condKernel
    (Kernel.const (A × ℝ) ρ)
  rwa [Measure.disintegrate, Measure.compProd_const, Measure.compProd_const] at h

/-- A passive independent coordinate does not change a conditional divergence. -/
theorem klDiv_passive_le (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure W)
    [IsProbabilityMeasure ρ] (L K : Kernel A ℝ) [IsMarkovKernel L] [IsMarkovKernel K] :
    klDiv ((μ.prod ρ) ⊗ₘ L.comap Prod.fst measurable_fst)
        ((μ.prod ρ) ⊗ₘ K.comap Prod.fst measurable_fst) = klDiv (μ ⊗ₘ L) (μ ⊗ₘ K) := by
  rw [klDiv_common_marginal_eq_lintegral, klDiv_common_marginal_eq_lintegral,
    lintegral_prod _ (measurable_conditional_kl _ _).aemeasurable]
  simp [Kernel.comap_apply]

/-- **First hop, one letter.** -/
theorem hopA_step (J : Measure (A × (ℝ × W))) [IsProbabilityMeasure J] (K : Kernel ℝ ℝ)
    [IsMarkovKernel K] (KW : Kernel W V) [IsMarkovKernel KW] (ν : Measure ℝ) (ρ : Measure V)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] (L : Kernel (A × ℝ) ℝ) [IsMarkovKernel L]
    (hL : ((peel J).fst ⊗ₘ L).map (fun q => (q.1.1, q.2)) = (peel J).fst.fst.prod ν) :
    klDiv (J.fst.prod (ν.prod ρ)) (pushLast (K ∥ₖ KW) J) ≤
      klDiv ((peel J).fst.prod ρ) (pushLast KW (peel J)) +
        klDiv ((peel J).fst ⊗ₘ L) ((peel J).fst ⊗ₘ onLast K) := by
  let J₁ := (peel J).fst
  let f : ((A × ℝ) × V) × ℝ → A × (ℝ × V) := fun q => (q.1.1.1, (q.2, q.1.2))
  have hf : Measurable f := by fun_prop
  have e1 : ((J₁.prod ρ) ⊗ₘ L.comap Prod.fst measurable_fst).map f = J.fst.prod (ν.prod ρ) := by
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have hgf : Measurable fun q => g (f q) := hg.comp hf
    have hG : Measurable fun p : A × ℝ => ∫⁻ v, g (p.1, (p.2, v)) ∂ρ :=
      Measurable.lintegral_prod_right' (f := fun q : (A × ℝ) × V => g (q.1.1, (q.1.2, q.2)))
        (by fun_prop)
    rw [lintegral_map hg hf, Measure.lintegral_compProd hgf,
      lintegral_prod _ (hgf.lintegral_kernel_prod_right').aemeasurable]
    calc ∫⁻ p, ∫⁻ v, ∫⁻ z, g (p.1, (z, v)) ∂L p ∂ρ ∂J₁
        = ∫⁻ p, ∫⁻ z, ∫⁻ v, g (p.1, (z, v)) ∂ρ ∂L p ∂J₁ := by
          refine lintegral_congr fun p => lintegral_lintegral_swap ?_
          exact (show Measurable fun q : V × ℝ => g (p.1, (q.2, q.1)) by fun_prop).aemeasurable
      _ = ∫⁻ q, (∫⁻ v, g (q.1, (q.2, v)) ∂ρ) ∂((J₁ ⊗ₘ L).map fun q => (q.1.1, q.2)) := by
          rw [lintegral_map hG (by fun_prop), Measure.lintegral_compProd (by fun_prop)]
      _ = _ := by
          rw [hL, peel_fst_fst, lintegral_prod _ hG.aemeasurable, lintegral_prod _ hg.aemeasurable]
          refine lintegral_congr fun a => ?_
          rw [lintegral_prod _ (by fun_prop)]
  have e2 : (pushLast KW (peel J) ⊗ₘ (onLast K).comap Prod.fst measurable_fst).map f =
      pushLast (K ∥ₖ KW) J := by
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have hgf : Measurable fun q => g (f q) := hg.comp hf
    have hin := hgf.lintegral_kernel_prod_right'
      (κ := (onLast (A := A) K).comap (Prod.fst : (A × ℝ) × V → A × ℝ) measurable_fst)
    have hK2 : Measurable fun p : (A × ℝ) × W =>
        ∫⁻ v, ∫⁻ z, g (p.1.1, (z, v)) ∂K p.1.2 ∂KW p.2 :=
      Measurable.lintegral_kernel_prod_right'
        (κ := KW.comap (Prod.snd : (A × ℝ) × W → W) measurable_snd)
        (f := fun q : ((A × ℝ) × W) × V => ∫⁻ z, g (q.1.1.1, (z, q.2)) ∂K q.1.1.2)
        (hin.comp (by fun_prop : Measurable fun q : ((A × ℝ) × W) × V => (q.1.1, q.2)))
    rw [lintegral_map hg hf, Measure.lintegral_compProd hgf, lintegral_pushLast _ _ hin,
      lintegral_pushLast _ _ hg]
    refine (lintegral_peel J hK2).trans (lintegral_congr fun p => ?_)
    rw [Kernel.parallelComp_apply, lintegral_prod _ (by fun_prop)]
    refine lintegral_lintegral_swap ?_
    exact (show Measurable fun q : V × ℝ => g (p.1, (q.2, q.1)) by fun_prop).aemeasurable
  rw [← e1, ← e2]
  refine (klDiv_map_le _ _ hf).trans ?_
  rw [klDiv_compProd_eq_add, klDiv_passive_le]

/-- The history after the second hop: the old history, the output and its relay. -/
def outKernel (Ka : Kernel ℝ ℝ) (L : Kernel (A × ℝ) ℝ) : Kernel (A × ℝ) ((A × ℝ) × ℝ) :=
  (Kernel.id ×ₖ L) ∘ₖ (Kernel.id ∥ₖ Ka)

instance (Ka : Kernel ℝ ℝ) [IsMarkovKernel Ka] (L : Kernel (A × ℝ) ℝ) [IsMarkovKernel L] :
    IsMarkovKernel (outKernel Ka L) := by unfold outKernel; infer_instance

theorem lintegral_outKernel (Ka : Kernel ℝ ℝ) [IsMarkovKernel Ka] (L : Kernel (A × ℝ) ℝ)
    [IsMarkovKernel L] (p : A × ℝ) {f : (A × ℝ) × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂outKernel Ka L p = ∫⁻ y, ∫⁻ z, f ((p.1, y), z) ∂L (p.1, y) ∂Ka p.2 := by
  have h1 (q : A × ℝ) : ∫⁻ r, f r ∂(Kernel.id ×ₖ L) q = ∫⁻ z, f (q, z) ∂L q := by
    rw [Kernel.prod_apply, lintegral_prod _ hf.aemeasurable, Kernel.id_apply,
      lintegral_dirac' _ hf.lintegral_prod_right']
  have h2 : Measurable fun q : A × ℝ => ∫⁻ z, f (q, z) ∂L q := hf.lintegral_kernel_prod_right'
  rw [outKernel, Kernel.lintegral_comp _ _ _ hf]
  simp_rw [h1]
  rw [Kernel.parallelComp_apply, lintegral_prod _ h2.aemeasurable, Kernel.id_apply,
    lintegral_dirac' _ h2.lintegral_prod_right']

/-- Replace the history by a degraded one. -/
def degrade {B : Type*} [MeasurableSpace B] (κ : Kernel A B) (J : Measure (A × W)) :
    Measure (B × W) := (κ ∥ₖ Kernel.id) ∘ₘ J

section Degrade

variable {B : Type*} [MeasurableSpace B] (κ : Kernel A B) [IsMarkovKernel κ]

instance (J : Measure (A × W)) [IsProbabilityMeasure J] : IsProbabilityMeasure (degrade κ J) := by
  unfold degrade; infer_instance

theorem lintegral_degrade (J : Measure (A × W)) {f : B × W → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂degrade κ J = ∫⁻ p, ∫⁻ b, f (b, p.2) ∂κ p.1 ∂J := by
  rw [degrade, Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
  refine lintegral_congr fun p => ?_
  rw [Kernel.parallelComp_apply, lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun b => ?_
  rw [Kernel.id_apply, lintegral_dirac' _ (by fun_prop)]

theorem degrade_fst (J : Measure (A × W)) : (degrade κ J).fst = κ ∘ₘ J.fst := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.fst, lintegral_map hf measurable_fst, lintegral_degrade _ _ (by fun_prop),
    Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable, Measure.fst,
    lintegral_map (Measurable.lintegral_kernel hf) measurable_fst]

theorem degrade_snd (J : Measure (A × W)) : (degrade κ J).snd = J.snd := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.snd, lintegral_map hf measurable_snd, lintegral_degrade _ _ (by fun_prop),
    Measure.snd, lintegral_map hf measurable_snd]
  simp

theorem degrade_prod (μ : Measure A) (ρ : Measure W) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] : degrade κ (μ.prod ρ) = (κ ∘ₘ μ).prod ρ :=
  Measure.prod_comp_left.symm

/-- Degrading the history cannot increase the information about the rest. -/
theorem klDiv_degrade_le (J : Measure (A × W)) [IsProbabilityMeasure J] (ρ : Measure W)
    [IsProbabilityMeasure ρ] :
    klDiv (degrade κ J) ((degrade κ J).fst.prod ρ) ≤ klDiv J (J.fst.prod ρ) := by
  rw [degrade_fst, ← degrade_prod]
  exact klDiv_comp_right_le _ _ _

/-- Peeling commutes with degrading the history. -/
theorem peel_degrade (J : Measure (A × (ℝ × W))) :
    peel (degrade κ J) = degrade (κ ∥ₖ Kernel.id) (peel J) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have h1 : Measurable fun p : (A × ℝ) × W => ∫⁻ b, f (b, p.2) ∂(κ ∥ₖ Kernel.id) p.1 :=
    Measurable.lintegral_kernel_prod_right'
      (κ := (κ ∥ₖ Kernel.id).comap (Prod.fst : (A × ℝ) × W → A × ℝ) measurable_fst)
      (f := fun q : ((A × ℝ) × W) × (B × ℝ) => f (q.2, q.1.2)) (by fun_prop)
  rw [lintegral_peel _ hf, lintegral_degrade _ _ (by fun_prop), lintegral_degrade _ _ hf,
    lintegral_peel _ h1]
  refine lintegral_congr fun p => ?_
  rw [Kernel.parallelComp_apply, lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun b => ?_
  rw [Kernel.id_apply, lintegral_dirac' _ (by fun_prop)]

theorem peel_degrade_fst (J : Measure (A × (ℝ × W))) :
    (peel (degrade κ J)).fst = degrade κ (peel J).fst := by
  rw [peel_degrade, degrade_fst]; rfl

end Degrade

/-- Forget the later letters. -/
def dropLast (p : A × (ℝ × V)) : A × ℝ := (p.1, p.2.1)

theorem measurable_dropLast : Measurable (dropLast (A := A) (V := V)) := by
  unfold dropLast; fun_prop

/-- Exchange the first letter and its relay. -/
def swapRelay (q : (A × ℝ) × ℝ) : (A × ℝ) × ℝ := ((q.1.1, q.2), q.1.2)

theorem measurable_swapRelay : Measurable (swapRelay (A := A)) := by
  unfold swapRelay; fun_prop

/-- Move the first letter and its relay into the history. -/
def pushRelay (q : (A × (ℝ × V)) × ℝ) : ((A × ℝ) × ℝ) × V := (((q.1.1, q.2), q.1.2.1), q.1.2.2)

theorem measurable_pushRelay : Measurable (pushRelay (A := A) (V := V)) := by
  unfold pushRelay; fun_prop

section Relay

variable (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (ρ : Measure V) [IsProbabilityMeasure ρ] (κ η : Kernel (A × ℝ) ℝ) [IsMarkovKernel κ]
  [IsMarkovKernel η]

theorem measurable_relayIntegral {f : ((A × ℝ) × ℝ) × V → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun p : (A × ℝ) × V => ∫⁻ y, f (((p.1.1, y), p.1.2), p.2) ∂κ p.1 := by
  have h : Measurable fun q : ((A × ℝ) × V) × ℝ => f (((q.1.1.1, q.2), q.1.1.2), q.1.2) :=
    hf.comp (by fun_prop)
  exact h.lintegral_kernel_prod_right'
    (κ := κ.comap (Prod.fst : (A × ℝ) × V → A × ℝ) measurable_fst)

theorem lintegral_relay_left {f : ((A × ℝ) × ℝ) × V → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂((μ.prod (ν.prod ρ)) ⊗ₘ κ.comap dropLast measurable_dropLast).map pushRelay =
      ∫⁻ p, ∫⁻ y, f (((p.1.1, y), p.1.2), p.2) ∂κ p.1 ∂(μ.prod ν).prod ρ := by
  have h1 := lintegral_map (μ := (μ.prod (ν.prod ρ)) ⊗ₘ κ.comap dropLast measurable_dropLast)
    hf (measurable_pushRelay (A := A) (V := V))
  have hfp : Measurable fun q : (A × (ℝ × V)) × ℝ => f (pushRelay q) :=
    hf.comp measurable_pushRelay
  have h2 := Measure.lintegral_compProd (μ := μ.prod (ν.prod ρ))
    (κ := κ.comap dropLast measurable_dropLast) hfp
  have h3 := lintegral_peel (μ.prod (ν.prod ρ)) (measurable_relayIntegral κ hf)
  rw [peel_prod μ ν ρ] at h3
  rw [h1, h2, h3]
  refine lintegral_congr fun p => ?_
  rw [Kernel.comap_apply]
  rfl

theorem lintegral_relay_right {f : ((A × ℝ) × ℝ) × V → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂(((μ.prod ν) ⊗ₘ κ).map swapRelay).prod ρ =
      ∫⁻ q, ∫⁻ y, ∫⁻ v, f (((q.1, y), q.2), v) ∂ρ ∂κ q ∂μ.prod ν := by
  have m0 : Measurable fun q : (A × ℝ) × ℝ => ∫⁻ v, f (q, v) ∂ρ := hf.lintegral_prod_right'
  have m3 : Measurable fun q : (A × ℝ) × ℝ => ∫⁻ v, f (swapRelay q, v) ∂ρ :=
    m0.comp measurable_swapRelay
  have h1 := lintegral_prod (μ := ((μ.prod ν) ⊗ₘ κ).map swapRelay) (ν := ρ) f hf.aemeasurable
  have h2 := lintegral_map (μ := (μ.prod ν) ⊗ₘ κ) m0 (measurable_swapRelay (A := A))
  have h3 := Measure.lintegral_compProd (μ := μ.prod ν) (κ := κ) m3
  exact h1.trans (h2.trans h3)

/-- A relay drawn from the history and the first letter leaves the later letters independent. -/
theorem map_relay_passive :
    ((μ.prod (ν.prod ρ)) ⊗ₘ κ.comap dropLast measurable_dropLast).map pushRelay =
      (((μ.prod ν) ⊗ₘ κ).map swapRelay).prod ρ := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_relay_left μ ν ρ κ hf, lintegral_relay_right μ ν ρ κ hf,
    lintegral_prod _ (measurable_relayIntegral κ hf).aemeasurable]
  refine lintegral_congr fun q => ?_
  have hs : Measurable fun z : V × ℝ => f (((q.1, z.2), q.2), z.1) := hf.comp (by fun_prop)
  exact lintegral_lintegral_swap (μ := ρ) (ν := κ q) (f := fun v y => f (((q.1, y), q.2), v))
    hs.aemeasurable

/-- The later letters do not contribute to the divergence between two relays. -/
theorem klDiv_relay_passive :
    klDiv ((μ.prod (ν.prod ρ)) ⊗ₘ κ.comap dropLast measurable_dropLast)
        ((μ.prod (ν.prod ρ)) ⊗ₘ η.comap dropLast measurable_dropLast) =
      klDiv ((μ.prod ν) ⊗ₘ κ) ((μ.prod ν) ⊗ₘ η) := by
  have m5 : Measurable fun p : A × ℝ => klDiv (κ p) (η p) := measurable_conditional_kl _ _
  have m6 : Measurable fun p : (A × ℝ) × V => klDiv (κ p.1) (η p.1) := m5.comp measurable_fst
  rw [← klDiv_passive_le (μ.prod ν) ρ κ η, klDiv_common_marginal_eq_lintegral,
    klDiv_common_marginal_eq_lintegral, ← peel_prod μ ν ρ]
  exact (lintegral_peel (μ.prod (ν.prod ρ)) m6).symm

end Relay

set_option maxHeartbeats 1000000 in
-- several iterated kernel integrals over nested products are rearranged in one proof
/-- **Second hop, one letter.** -/
theorem hopB_step (J : Measure (A × (ℝ × W))) [IsProbabilityMeasure J] (Ka K₂ : Kernel ℝ ℝ)
    [IsMarkovKernel Ka] [IsMarkovKernel K₂] {W' : Type*} [MeasurableSpace W']
    (KaW : Kernel W W') (K₂W : Kernel V W') [IsMarkovKernel KaW] [IsMarkovKernel K₂W]
    (ν : Measure ℝ) (ρ : Measure V) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (R : Measure (A × (ℝ × V))) [IsProbabilityMeasure R]
    (L : Kernel (A × ℝ) ℝ) [IsMarkovKernel L]
    (hL : (pushLast Ka (peel J).fst ⊗ₘ L).map (fun q => (q.1.1, q.2)) = (peel J).fst.fst.prod ν)
    {ε : ℝ≥0∞}
    (hrec : ∀ R' : Measure (((A × ℝ) × ℝ) × V), IsProbabilityMeasure R' →
      klDiv (pushLast KaW (degrade (outKernel Ka L) (peel J))) (pushLast K₂W R') ≤
        klDiv ((degrade (outKernel Ka L) (peel J)).fst.prod ρ) R' + ε) :
    klDiv (pushLast (Ka ∥ₖ KaW) J) (pushLast (K₂ ∥ₖ K₂W) R) ≤
      klDiv (J.fst.prod (ν.prod ρ)) R +
        klDiv ((pushLast Ka (peel J).fst ⊗ₘ L).map fun q => ((q.1.1, q.2), q.1.2))
          (((peel J).fst.fst.prod ν) ⊗ₘ onLast K₂) + ε := by
  let J₁ := (peel J).fst
  let D := degrade (outKernel Ka L) (peel J)
  let T := pushLast Ka J₁ ⊗ₘ L
  let R₂ := R ⊗ₘ (K₂.comap (fun p : A × (ℝ × V) => p.2.1) (by fun_prop))
  let h : (A × (ℝ × V)) × ℝ → ((A × ℝ) × ℝ) × V := fun q => (((q.1.1, q.2), q.1.2.1), q.1.2.2)
  have hh : Measurable h := by fun_prop
  let R' := R₂.map h
  have hR' : IsProbabilityMeasure R' := (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).mpr inferInstance
  let g : ((A × ℝ) × ℝ) × W' → A × (ℝ × W') := fun q => (q.1.1.1, (q.1.1.2, q.2))
  have hg : Measurable g := by fun_prop
  -- the peeled null law
  have i1 : (pushLast KaW D).map g = pushLast (Ka ∥ₖ KaW) J := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have m1 : Measurable fun p : ((A × ℝ) × ℝ) × W => ∫⁻ w, f (g (p.1, w)) ∂KaW p.2 :=
      Measurable.lintegral_kernel_prod_right'
        (κ := KaW.comap (Prod.snd : ((A × ℝ) × ℝ) × W → W) measurable_snd)
        (f := fun q : (((A × ℝ) × ℝ) × W) × W' => f (g (q.1.1, q.2))) (by fun_prop)
    have m2 : Measurable fun p : (A × ℝ) × W =>
        ∫⁻ b, ∫⁻ w, f (g (b, w)) ∂KaW p.2 ∂outKernel Ka L p.1 :=
      Measurable.lintegral_kernel_prod_right'
        (κ := (outKernel Ka L).comap (Prod.fst : (A × ℝ) × W → A × ℝ) measurable_fst)
        (f := fun q : ((A × ℝ) × W) × ((A × ℝ) × ℝ) => ∫⁻ w, f (g (q.2, w)) ∂KaW q.1.2)
        (m1.comp (by fun_prop : Measurable fun q : ((A × ℝ) × W) × ((A × ℝ) × ℝ) => (q.2, q.1.2)))
    rw [lintegral_map hf hg,
      lintegral_pushLast _ _ (show Measurable fun q => f (g q) from hf.comp hg),
      lintegral_degrade _ _ m1,
      lintegral_peel _ m2, lintegral_pushLast _ _ hf]
    refine lintegral_congr fun p => ?_
    rw [lintegral_outKernel _ _ _ (show Measurable fun b => ∫⁻ w, f (g (b, w)) ∂KaW p.2.2 from
        m1.comp measurable_prodMk_right), Kernel.parallelComp_apply,
      lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun y => ?_
    simp [g]
  -- the peeled alternative law
  have i2 : (pushLast K₂W R').map g = pushLast (K₂ ∥ₖ K₂W) R := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have m1 : Measurable fun p : ((A × ℝ) × ℝ) × V => ∫⁻ w, f (g (p.1, w)) ∂K₂W p.2 :=
      Measurable.lintegral_kernel_prod_right'
        (κ := K₂W.comap (Prod.snd : ((A × ℝ) × ℝ) × V → V) measurable_snd)
        (f := fun q : (((A × ℝ) × ℝ) × V) × W' => f (g (q.1.1, q.2))) (by fun_prop)
    rw [lintegral_map hf hg,
      lintegral_pushLast _ _ (show Measurable fun q => f (g q) from hf.comp hg),
      lintegral_map m1 hh,
      Measure.lintegral_compProd
        (show Measurable fun q => ∫⁻ w, f (g ((h q).1, w)) ∂K₂W (h q).2 from m1.comp hh),
      lintegral_pushLast _ _ hf]
    refine lintegral_congr fun p => ?_
    rw [Kernel.parallelComp_apply, lintegral_prod _ (by fun_prop)]
    rfl
  -- the enlarged history
  have i3 : D.fst = T := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have m1 : Measurable fun q : A × ℝ => ∫⁻ z, f (q, z) ∂L q := hf.lintegral_kernel_prod_right'
    rw [degrade_fst, Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
      Measure.lintegral_compProd hf, lintegral_pushLast _ _ m1]
    exact lintegral_congr fun p => lintegral_outKernel _ _ _ hf
  -- the cost of the enlarged history
  let sw : (A × ℝ) × ℝ → (A × ℝ) × ℝ := fun q => ((q.1.1, q.2), q.1.2)
  have hsw : Measurable sw := by fun_prop
  let T' := T.map sw
  have hT' : IsProbabilityMeasure T' := (Measure.isProbabilityMeasure_map_iff hsw.aemeasurable).mpr inferInstance
  have hT1 : T'.fst = J₁.fst.prod ν := by
    rw [← hL]
    simp only [T', Measure.fst]
    rw [Measure.map_map measurable_fst hsw]; rfl
  have hTd : T' = (J₁.fst.prod ν) ⊗ₘ T'.condKernel := by
    conv_lhs => rw [← T'.disintegrate T'.condKernel, hT1]
  have hμ : J₁.fst = J.fst := peel_fst_fst J
  have hTd' : T' = (J.fst.prod ν) ⊗ₘ T'.condKernel := hμ ▸ hTd
  have hTT : T = T'.map sw := by
    simp only [T']; rw [Measure.map_map hsw hsw]
    exact Measure.map_id.symm
  have i4 : ((J.fst.prod (ν.prod ρ)) ⊗ₘ T'.condKernel.comap _ measurable_dropLast).map h =
      D.fst.prod ρ := by
    have e := map_relay_passive J.fst ν ρ T'.condKernel
    rw [← hTd'] at e
    rw [i3]
    exact e.trans (congrArg (fun M : Measure ((A × ℝ) × ℝ) => M.prod ρ) hTT.symm)
  have i5 : klDiv (D.fst.prod ρ) R' ≤ klDiv (J.fst.prod (ν.prod ρ)) R +
      klDiv T' ((J₁.fst.prod ν) ⊗ₘ onLast K₂) := by
    have e := klDiv_relay_passive J.fst ν ρ T'.condKernel (onLast K₂)
    rw [← hTd'] at e
    rw [← i4, hμ, ← e]
    refine (klDiv_map_le _ _ hh).trans ?_
    exact (klDiv_compProd_eq_add _ _ _ _).le
  rw [← i1, ← i2]
  exact (klDiv_map_le _ _ hg).trans ((hrec R' hR').trans (add_le_add i5 le_rfl))

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
