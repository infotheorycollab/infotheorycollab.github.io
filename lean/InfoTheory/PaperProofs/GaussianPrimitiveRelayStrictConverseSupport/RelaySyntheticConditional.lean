import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelaySyntheticDensity
import Mathlib.Probability.Independence.Conditional

/-! Passing from a conditional product law to conditional independence. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- A product disintegration of the joint experiment gives conditional
independence of its two outputs. -/
theorem condIndepFun_of_product_disintegration {Ω O E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace E] [MeasurableSpace F]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace F] [Nonempty F]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {obs : Ω → O} (ho : Measurable obs) {X : Ω → E} (hX : Measurable X)
    {Z : Ω → F} (hZ : Measurable Z)
    (κ : Kernel O E) [IsMarkovKernel κ] (η : Kernel O F) [IsMarkovKernel η]
    (hLaw : μ.map (fun p => (obs p, X p, Z p)) = (μ.map obs) ⊗ₘ (κ ×ₖ η)) :
    X ⟂ᵢ[obs, ho; μ] Z := by
  let ρ := μ.map obs
  let W (p : Ω) := (obs p, X p, Z p)
  have hW : Measurable W := ho.prodMk (hX.prodMk hZ)
  have hFst : Measurable (Prod.map (id : O → O) (Prod.fst : E × F → E)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hSnd : Measurable (Prod.map (id : O → O) (Prod.snd : E × F → F)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hJX : μ.map (fun p => (obs p, X p)) = ρ ⊗ₘ κ := by
    change μ.map (Prod.map id Prod.fst ∘ W) = _
    rw [← Measure.map_map hFst hW, hLaw, ← Measure.compProd_map measurable_fst,
      ← Kernel.fst_eq, Kernel.fst_prod]
  have hJZ : μ.map (fun p => (obs p, Z p)) = ρ ⊗ₘ η := by
    change μ.map (Prod.map id Prod.snd ∘ W) = _
    rw [← Measure.map_map hSnd hW, hLaw, ← Measure.compProd_map measurable_snd,
      ← Kernel.snd_eq, Kernel.snd_prod]
  have hx := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := μ) ho hX hJX
  have hz := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := μ) ho hZ hJZ
  have hProd : (condDistrib X obs μ ×ₖ condDistrib Z obs μ) =ᵐ[ρ] (κ ×ₖ η) := by
    filter_upwards [hx, hz] with o hxo hzo
    change (condDistrib X obs μ ×ₖ condDistrib Z obs μ) o = (κ ×ₖ η) o
    rw [Kernel.prod_apply, Kernel.prod_apply, hxo, hzo]
  apply (condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hX hZ ho).2
  rw [← Measure.compProd_eq_comp_prod, Measure.compProd_congr hProd]
  exact hLaw

/-- An observation-dependent factorization of a joint density gives a product
disintegration. Fibres with zero mass can use an arbitrary normalized fallback. -/
theorem factorizedDensity_product_disintegration {O E F : Type*}
    [MeasurableSpace O] [MeasurableSpace E] [MeasurableSpace F]
    (σ : Measure O) [SFinite σ] (μ : Measure E) [IsProbabilityMeasure μ]
    (ν : Measure F) [SFinite ν]
    {u : O → E → ℝ≥0∞} {v : O → F → ℝ≥0∞}
    (hu : Measurable (Function.uncurry u)) (hv : Measurable (Function.uncurry v))
    {v₀ : F → ℝ≥0∞} (hv₀ : Measurable v₀) (hv₀mass : ∫⁻ z, v₀ z ∂ν = 1)
    (hU₀ : ∀ o, (∫⁻ x, u o x ∂μ) ≠ 0)
    (hUFinite : ∀ o, (∫⁻ x, u o x ∂μ) ≠ ⊤)
    (hVFinite : ∀ o, (∫⁻ z, v o z ∂ν) ≠ ⊤) :
    let U o := ∫⁻ x, u o x ∂μ
    let V o := ∫⁻ z, v o z ∂ν
    let ρ := σ.withDensity (U * V)
    let P := (σ.prod (μ.prod ν)).withDensity (fun p => u p.1 p.2.1 * v p.1 p.2.2)
    ∃ (κ : Kernel O E) (η : Kernel O F)
      (_ : IsMarkovKernel κ) (_ : IsMarkovKernel η), P = ρ ⊗ₘ (κ ×ₖ η) := by
  let U o := ∫⁻ x, u o x ∂μ
  let V o := ∫⁻ z, v o z ∂ν
  let a (o : O) (x : E) := u o x / U o
  let b (o : O) (z : F) := if V o = 0 then v₀ z else v o z / V o
  let ρ := σ.withDensity (U * V)
  let p (o : O × E × F) := u o.1 o.2.1 * v o.1 o.2.2
  let κ := (Kernel.const O μ).withDensity a
  let η := (Kernel.const O ν).withDensity b
  have hU : Measurable U := hu.lintegral_prod_right'
  have hV : Measurable V := hv.lintegral_prod_right'
  have ha : Measurable (Function.uncurry a) := hu.div (hU.comp measurable_fst)
  have hb : Measurable (Function.uncurry b) := by
    have hZero : MeasurableSet {p : O × F | V p.1 = 0} :=
      (measurableSet_singleton 0).preimage (hV.comp measurable_fst)
    exact (hv₀.comp measurable_snd).ite hZero (hv.div (hV.comp measurable_fst))
  have hκ : IsMarkovKernel κ := ⟨fun o => ⟨by
    change κ o Set.univ = 1
    rw [show κ = (Kernel.const O μ).withDensity a from rfl,
      Kernel.withDensity_apply _ ha, Kernel.const_apply, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ]
    change (∫⁻ x, u o x / U o ∂μ) = 1
    simp_rw [div_eq_mul_inv]
    have huₒ : Measurable (u o) := hu.comp measurable_prodMk_left
    rw [lintegral_mul_const _ huₒ]
    exact ENNReal.mul_inv_cancel (hU₀ o) (hUFinite o)⟩⟩
  have hη : IsMarkovKernel η := ⟨fun o => ⟨by
    change η o Set.univ = 1
    rw [show η = (Kernel.const O ν).withDensity b from rfl,
      Kernel.withDensity_apply _ hb, Kernel.const_apply, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ]
    by_cases hZero : V o = 0
    · simpa [b, hZero] using hv₀mass
    · simp only [b, hZero, if_false, div_eq_mul_inv]
      have hvₒ : Measurable (v o) := hv.comp measurable_prodMk_left
      rw [lintegral_mul_const _ hvₒ]
      exact ENNReal.mul_inv_cancel hZero (hVFinite o)⟩⟩
  haveI : SFinite ρ := inferInstanceAs (SFinite (σ.withDensity (U * V)))
  have hp : Measurable p :=
    (hu.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hv.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  refine ⟨κ, η, hκ, hη, ?_⟩
  change (σ.prod (μ.prod ν)).withDensity p = ρ ⊗ₘ (κ ×ₖ η)
  refine Measure.ext_of_lintegral _ fun L hL => ?_
  have hK : Measurable (fun o => ∫⁻ q, L (o, q) ∂((κ ×ₖ η) o)) :=
    hL.lintegral_kernel_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul _ hp hL,
    lintegral_prod _ (hp.mul hL).aemeasurable, Measure.lintegral_compProd hL]
  change _ = ∫⁻ o, (∫⁻ q, L (o, q) ∂((κ ×ₖ η) o)) ∂(σ.withDensity (U * V))
  rw [lintegral_withDensity_eq_lintegral_mul _ (hU.mul hV) hK]
  refine lintegral_congr fun o => ?_
  have hAo : Measurable (a o) := ha.comp measurable_prodMk_left
  have hBo : Measurable (b o) := hb.comp measurable_prodMk_left
  have hLo : Measurable (fun q : E × F => L (o, q)) := hL.comp measurable_prodMk_left
  have hAB : Measurable (fun q : E × F => a o q.1 * b o q.2) :=
    (hAo.comp measurable_fst).mul (hBo.comp measurable_snd)
  have hProd : (κ ×ₖ η) o =
      (μ.prod ν).withDensity (fun q => a o q.1 * b o q.2) := by
    rw [Kernel.prod_apply, show κ = (Kernel.const O μ).withDensity a from rfl,
      show η = (Kernel.const O ν).withDensity b from rfl, Kernel.withDensity_apply _ ha,
      Kernel.withDensity_apply _ hb, Kernel.const_apply, Kernel.const_apply,
      prod_withDensity hAo hBo]
  change (∫⁻ q : E × F, (u o q.1 * v o q.2) * L (o, q) ∂(μ.prod ν)) =
    (U o * V o) * ∫⁻ q : E × F, L (o, q) ∂((κ ×ₖ η) o)
  by_cases hZero : V o = 0
  · have hvZero : ∀ᵐ z ∂ν, v o z = 0 :=
      (lintegral_eq_zero_iff' (hv.comp (measurable_prodMk_left (x := o))).aemeasurable).mp hZero
    rw [hZero, mul_zero, zero_mul]
    have hSnd : (μ.prod ν).map (Prod.snd : E × F → F) = ν := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    have hA : ∀ᵐ q ∂(μ.prod ν), v o q.2 = 0 :=
      ae_of_ae_map (measurable_snd : Measurable (Prod.snd : E × F → F)).aemeasurable
        (hSnd.symm ▸ hvZero)
    exact (lintegral_congr_ae (hA.mono fun q h => by simp [p, h])).trans lintegral_zero
  · rw [hProd, lintegral_withDensity_eq_lintegral_mul _ hAB hLo,
      ← lintegral_const_mul _ (hAB.mul hLo)]
    refine lintegral_congr fun q => ?_
    change (u o q.1 * v o q.2) * L (o, q) =
      (U o * V o) * ((a o q.1 * b o q.2) * L (o, q))
    simp only [a, b, hZero, if_false, div_eq_mul_inv]
    calc
      _ = (u o q.1 * v o q.2) * L (o, q) * (U o * (U o)⁻¹) * (V o * (V o)⁻¹) := by
        rw [ENNReal.mul_inv_cancel (hU₀ o) (hUFinite o),
          ENNReal.mul_inv_cancel hZero (hVFinite o), mul_one, mul_one]
      _ = _ := by ac_rfl

namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- The variables available to the synthetic receiver. -/
noncomputable def relaySyntheticObserved (S t w : ℝ) (p : (Fin M × V n × V n) × V n) :
    Fin K × V n × V n := (c.J S p.1, c.relayProbe S t p.1, c.relaySyntheticB S w p)

theorem measurable_relaySyntheticObserved (S t w : ℝ) :
    Measurable (c.relaySyntheticObserved S t w) := by
  have hA : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul (c.measurable_Z S)).add
      (measurable_snd.comp measurable_snd)
  exact ((c.measurable_J S).comp measurable_fst).prodMk
    ((hA.comp measurable_fst).prodMk (c.measurable_relaySyntheticB S w))

/-- The reference measure for the finite relay index and the two real
observations. -/
noncomputable def relaySyntheticObservedReference (n K : ℕ) : Measure (Fin K × V n × V n) :=
  (Measure.count : Measure (Fin K)).prod (volume.prod volume)

instance : SFinite (relaySyntheticObservedReference n K) := by
  unfold relaySyntheticObservedReference
  infer_instance

/-- The codeword and relay-output factors of the synthetic density are measurable
on the observed state and their respective latent variables. -/
theorem relaySynthetic_weight_measurable (S t w : ℝ) :
    let u (o : Fin K × V n × V n) (i : Fin M) :=
      ENNReal.ofReal (c.relaySyntheticCodeWeight S w i o.2.2)
    let v (o : Fin K × V n × V n) (z : V n) :=
      ENNReal.ofReal (c.relaySyntheticRelayWeight t w o.1 z o.2.1 o.2.2)
    Measurable (Function.uncurry u) ∧ Measurable (Function.uncurry v) := by
  let O := Fin K × V n × V n
  let X (p : O × Fin M) := c.x p.2
  let b₁ (p : O × Fin M) := p.1.2.2
  let j (p : O × V n) := p.1.1
  let a (p : O × V n) := p.1.2.1
  let b₂ (p : O × V n) := p.1.2.2
  have hX : Measurable X := (measurable_of_finite c.x).comp measurable_snd
  have hb₁ : Measurable b₁ := measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hj : Measurable j := measurable_fst.comp measurable_fst
  have ha : Measurable a := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hb₂ : Measurable b₂ := measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hCell : MeasurableSet {p : O × V n | c.f p.2 = j p} :=
    measurableSet_eq_fun (c.hf.comp measurable_snd) hj
  have hZd : Measurable (fun p : O × V n => nsq (b₂ p - p.2)) :=
    measurable_nsq.comp (hb₂.sub measurable_snd)
  have hZ : Measurable (fun p : O × V n => nsq p.2) := measurable_nsq.comp measurable_snd
  have hA : Measurable (fun p : O × V n => gd 1 (a p - Real.sqrt t • p.2)) :=
    (measurable_gd 1).comp
      (ha.sub ((measurable_const (a := Real.sqrt t)).smul measurable_snd))
  constructor
  · let v₁ (p : O × Fin M) := -((1 + w) * S / 2) * nsq (X p)
    let v₂ (p : O × Fin M) := Real.sqrt S * dot (b₁ p) (X p)
    have h₁ : Measurable v₁ := measurable_const.mul (measurable_nsq.comp hX)
    have h₂ : Measurable v₂ := measurable_const.mul (measurable_dot.comp (hb₁.prodMk hX))
    exact ((h₁.add h₂).exp).ennreal_ofReal
  · have hExp : Measurable (fun p : O × V n =>
        Real.exp (-nsq p.2 / 2 - nsq (b₂ p - p.2) / (2 * w))) :=
      ((hZ.neg.div measurable_const).sub (hZd.div measurable_const)).exp
    let g (p : O × V n) :=
      (1 / Real.sqrt (2 * Real.pi * 1)) ^ n * (1 / Real.sqrt (2 * Real.pi * w)) ^ n *
        gd 1 (a p - Real.sqrt t • p.2) *
          Real.exp (-nsq p.2 / 2 - nsq (b₂ p - p.2) / (2 * w))
    have hg : Measurable g := (measurable_const.mul hA).mul hExp
    exact (hg.ite hCell measurable_const).ennreal_ofReal

/-- The joint physical law of the receiver variables, message label and relay
output has the product of the two synthetic density factors. -/
theorem relaySynthetic_factorized_jointLaw [NeZero M]
    {S : ℝ} (hS : 0 ≤ S) (t : ℝ) {w : ℝ} (hw : 0 < w)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let σ := relaySyntheticObservedReference n K
    let U (o : Fin K × V n × V n) (i : Fin M) :=
      ENNReal.ofReal (c.relaySyntheticCodeWeight S w i o.2.2)
    let V' (o : Fin K × V n × V n) (z : V n) :=
      ENNReal.ofReal (c.relaySyntheticRelayWeight t w o.1 z o.2.1 o.2.2)
    (relaySyntheticLaw n π).map (fun p => (c.relaySyntheticObserved S t w p, p.1.1, c.Z S p.1)) =
      (σ.prod (π.prod volume)).withDensity (fun p => U p.1 p.2.1 * V' p.1 p.2.2) := by
  let O := Fin K × V n × V n
  let σ := relaySyntheticObservedReference n K
  let U (o : O) (i : Fin M) := ENNReal.ofReal (c.relaySyntheticCodeWeight S w i o.2.2)
  let V' (o : O) (z : V n) :=
    ENNReal.ofReal (c.relaySyntheticRelayWeight t w o.1 z o.2.1 o.2.2)
  let p (q : O × Fin M × V n) := U q.1 q.2.1 * V' q.1 q.2.2
  let T (q : (Fin M × V n × V n) × V n) :=
    (c.relaySyntheticObserved S t w q, q.1.1, c.Z S q.1)
  have hT : Measurable T := (c.measurable_relaySyntheticObserved S t w).prodMk
    ((measurable_fst.comp measurable_fst).prodMk ((c.measurable_Z S).comp measurable_fst))
  have hUV := c.relaySynthetic_weight_measurable S t w
  have hp : Measurable p :=
    (hUV.1.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hUV.2.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  refine Measure.ext_of_lintegral _ fun L hL => ?_
  let g (p : O × Fin M × V n) := U p.1 p.2.1 * V' p.1 p.2.2 * L p
  have hg : Measurable g := hp.mul hL
  rw [lintegral_map hL hT, lintegral_withDensity_eq_lintegral_mul _ hp hL]
  change _ = ∫⁻ p, g p ∂(σ.prod (π.prod volume))
  rw [lintegral_prod _ hg.aemeasurable, lintegral_lintegral_swap hg.aemeasurable]
  let H (q : Fin M × Fin K × V n × V n × V n) := L ((q.2.1, q.2.2.2), q.1, q.2.2.1)
  have hH : Measurable H := hL.comp
    (((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have hEquiv := c.relaySynthetic_factorized_lintegral hS t hw π hH
  change (∫⁻ q, L (T q) ∂(relaySyntheticLaw n π)) =
    ∫⁻ r : Fin M × V n, ∫⁻ o, g (o, r) ∂σ ∂(π.prod volume)
  change (∫⁻ q, L (T q) ∂(relaySyntheticLaw n π)) = _ at hEquiv
  rw [hEquiv]
  have hInner : Measurable (fun r : Fin M × V n => ∫⁻ o, g (o, r) ∂σ) :=
    hg.lintegral_prod_left'
  rw [lintegral_prod _ hInner.aemeasurable]
  refine lintegral_congr fun i => lintegral_congr fun z => ?_
  have hObs : Measurable (fun o : O => g (o, i, z)) := hg.comp measurable_prodMk_right
  change _ = ∫⁻ o : O, g (o, i, z) ∂((Measure.count : Measure (Fin K)).prod (volume.prod volume))
  rw [lintegral_prod _ hObs.aemeasurable, lintegral_count,
    tsum_eq_single (c.f z)]
  · have hAB : Measurable (fun q : V n × V n => g ((c.f z, q), i, z)) :=
      hObs.comp measurable_prodMk_left
    rw [lintegral_prod _ hAB.aemeasurable]
    exact lintegral_congr fun a => lintegral_congr fun b => by
      change L ((c.f z, a, b), i, z) * U (c.f z, a, b) i * V' (c.f z, a, b) z =
        U (c.f z, a, b) i * V' (c.f z, a, b) z * L ((c.f z, a, b), i, z)
      ac_rfl
  · intro j hj
    simp [g, V', relaySyntheticRelayWeight, Ne.symm hj]

instance relaySyntheticLaw_isProbability {M n : ℕ}
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    IsProbabilityMeasure (relaySyntheticLaw n π) :=
  inferInstanceAs (IsProbabilityMeasure ((RelayCode.priorLaw n π).prod (gam n 1)))

set_option maxHeartbeats 600000 in
/-- The physical relay output and the transmitted codeword are conditionally
independent given the synthetic receiver observation. This is Lemma 6(i). -/
theorem relaySynthetic_condIndep_codeword [NeZero M] [NeZero K]
    {S : ℝ} (hS : 0 ≤ S) (t : ℝ) {w : ℝ} (hw : 0 < w)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let P := relaySyntheticLaw n π
    let obs := c.relaySyntheticObserved S t w
    let hObs := c.measurable_relaySyntheticObserved S t w
    (fun p => c.Z S p.1) ⟂ᵢ[obs, hObs; P] (fun p => c.x p.1.1) := by
  let Ω := (Fin M × V n × V n) × V n
  let O := Fin K × V n × V n
  let P := relaySyntheticLaw n π
  let obs := c.relaySyntheticObserved S t w
  let σ := relaySyntheticObservedReference n K
  let X (p : Ω) := p.1.1
  let Z (p : Ω) := c.Z S p.1
  let u (o : O) (i : Fin M) := ENNReal.ofReal (c.relaySyntheticCodeWeight S w i o.2.2)
  let v (o : O) (z : V n) :=
    ENNReal.ofReal (c.relaySyntheticRelayWeight t w o.1 z o.2.1 o.2.2)
  let v₀ (z : V n) := ENNReal.ofReal (gd 1 z)
  haveI : IsProbabilityMeasure P := inferInstanceAs
    (IsProbabilityMeasure ((RelayCode.priorLaw n π).prod (gam n 1)))
  have hObs : Measurable obs := c.measurable_relaySyntheticObserved S t w
  have hX : Measurable X := measurable_fst.comp measurable_fst
  have hZ : Measurable Z := (c.measurable_Z S).comp measurable_fst
  have hUV : Measurable (Function.uncurry u) ∧ Measurable (Function.uncurry v) :=
    c.relaySynthetic_weight_measurable S t w
  obtain ⟨hu, hv⟩ := hUV
  have hv₀ : Measurable v₀ := (measurable_gd 1).ennreal_ofReal
  have hv₀mass : ∫⁻ z, v₀ z = 1 := by
    simpa only [v₀, sub_zero] using lintegral_shifted_gd (n := n) (0 : V n) zero_lt_one
  have hU₀ (o : O) : (∫⁻ i, u o i ∂π) ≠ 0 := by
    have hPos (i : Fin M) : 0 < u o i :=
      ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hSupp : Function.support (u o) = Set.univ :=
      Set.eq_univ_of_forall fun i => (hPos i).ne'
    have hMeas : Measurable (u o) := measurable_of_finite (u o)
    exact ((lintegral_pos_iff_support (μ := π) hMeas).2 (by rw [hSupp, measure_univ]; exact zero_lt_one)).ne'
  have hUFinite (o : O) : (∫⁻ i, u o i ∂π) ≠ ⊤ := by
    rw [lintegral_fintype]
    exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hVFinite (o : O) : (∫⁻ z, v o z) ≠ ⊤ := by
    let C := (1 / Real.sqrt (2 * Real.pi * w)) ^ n * gd (n := n) 1 0
    have hgPos : 0 ≤ gd (n := n) 1 0 := (gd_pos zero_lt_one _).le
    have hC : 0 ≤ C := mul_nonneg (by positivity) hgPos
    have hBound (z : V n) : v o z ≤ ENNReal.ofReal C * v₀ z := by
      by_cases hCell : c.f z = o.1
      · have hMax : gd 1 (o.2.1 - Real.sqrt t • z) ≤ gd (n := n) 1 0 := by
          unfold gd
          rw [nsq_zero]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          have hz := nsq_nonneg (o.2.1 - Real.sqrt t • z)
          linarith
        have hExp : Real.exp (-nsq z / 2 - nsq (o.2.2 - z) / (2 * w)) ≤ Real.exp (-nsq z / 2) :=
          Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (nsq_nonneg _) (by positivity)))
        simp only [v, relaySyntheticRelayWeight, hCell, if_true, v₀, ← ENNReal.ofReal_mul hC]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (1 / Real.sqrt (2 * Real.pi * 1)) ^ n * (1 / Real.sqrt (2 * Real.pi * w)) ^ n *
              gd (n := n) 1 0 * Real.exp (-nsq z / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hMax (by positivity)) hExp
              (Real.exp_nonneg _) (mul_nonneg (by positivity) hgPos)
          _ = C * gd 1 z := by unfold C gd; simp only [mul_one]; ring
      · simp [v, relaySyntheticRelayWeight, hCell]
    have hInt := lintegral_mono (μ := (volume : Measure (V n))) hBound
    rw [lintegral_const_mul _ hv₀, hv₀mass, mul_one] at hInt
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hInt
  have hLaw := c.relaySynthetic_factorized_jointLaw hS t hw π
  let μObs := σ.withDensity ((fun o => ∫⁻ i, u o i ∂π) * fun o => ∫⁻ z, v o z)
  obtain ⟨κ, η, hκ, hη, hProd⟩ :=
    factorizedDensity_product_disintegration σ π (volume : Measure (V n))
      hu hv hv₀ hv₀mass hU₀ hUFinite hVFinite
  letI := hκ
  letI := hη
  let T (p : Ω) := (obs p, X p, Z p)
  have hT : Measurable T := hObs.prodMk (hX.prodMk hZ)
  have hJoint : P.map T = μObs ⊗ₘ (κ ×ₖ η) := hLaw.trans hProd
  have hMarg : P.map obs = μObs := by
    have h := congrArg (fun Q : Measure (O × Fin M × V n) => Q.map Prod.fst) hJoint
    rw [Measure.map_map measurable_fst hT] at h
    change P.map obs = (μObs ⊗ₘ (κ ×ₖ η)).fst at h
    rw [Measure.fst_compProd] at h
    exact h
  have hLabel : X ⟂ᵢ[obs, hObs; P] Z :=
    condIndepFun_of_product_disintegration P hObs hX hZ κ η (hMarg.symm ▸ hJoint)
  exact (hLabel.comp (measurable_of_finite c.x) measurable_id).symm

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
