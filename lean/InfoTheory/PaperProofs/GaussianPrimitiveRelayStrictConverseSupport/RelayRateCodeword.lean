import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayConditionalAwgnMixture
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayCodewordCompression
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.FiniteEntropyChain

/-! The normalized destination information depends on the transmitted vector. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

private theorem condEnt_deterministic_finite {Ω O : Type*} [MeasurableSpace Ω]
    [MeasurableSpace O] {K : ℕ} [NeZero K] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → O} (hY : Measurable Y) {j : O → Fin K} (hj : Measurable j) :
    condEnt μ (j ∘ Y) Y = 0 := by
  classical
  let p (a : Fin K) (y : O) := if a = j y then (1 : ℝ) else 0
  have hp : IsPost μ (j ∘ Y) Y p := by
    refine ⟨fun a => measurable_const.piecewise
      (measurableSet_eq_fun (measurable_const (a := a)) hj) measurable_const,
      fun a y => by dsimp [p]; split_ifs <;> norm_num, fun y => by simp [p], ?_⟩
    intro f hf
    congr 1
    funext z
    change f (j (Y z)) (Y z) = ∑ a, ENNReal.ofReal (p a (Y z)) * f a (Y z)
    have hδ (a : Fin K) : ENNReal.ofReal (p a (Y z)) = if a = j (Y z) then 1 else 0 := by
      dsimp [p]
      split_ifs <;> simp
    simp_rw [hδ, ite_mul, one_mul, zero_mul]
    simp
  rw [condEnt_eq_log_of_isPost (hj.comp hY) hY hp]
  simp [p, Function.comp_apply]

private theorem condEnt_factors_finite_label {Ω B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace B] {M K : ℕ} [NeZero M] [NeZero K] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Ω → Fin M} (hW : Measurable W) {U : Ω → B} (hU : Measurable U)
    (label : Fin M → Fin K) :
    let X := label ∘ W
    condEnt μ W U = condEnt μ X U + condEnt μ W (fun z => (X z, U z)) := by
  let X := label ∘ W
  let S (a : Ω) : Fin M × B := (W a, U a)
  have hX : Measurable X := (measurable_of_finite label).comp hW
  have hS : Measurable S := hW.prodMk hU
  have hChain₁ := condEnt_finite_pair (μ := μ) hX hW hU
  have hChain₂ : condEnt μ (fun a => (W a, X a)) U = condEnt μ W U + condEnt μ X S :=
    condEnt_finite_pair (μ := μ) hW hX hU
  have hSwap : condEnt μ (fun z => (W z, X z)) U = condEnt μ (fun z => (X z, W z)) U :=
    condEnt_equiv_finite (μ := μ) (hX.prodMk hW) hU (Equiv.prodComm (Fin K) (Fin M))
  let j (a : Fin M × B) := label a.1
  have hj : Measurable j := (measurable_of_finite label).comp measurable_fst
  have hZero : condEnt μ (j ∘ S) S = 0 := condEnt_deterministic_finite μ hS hj
  have hXS : j ∘ S = X := rfl
  rw [hXS] at hZero
  rw [hZero, add_zero] at hChain₂
  exact hChain₂.symm.trans (hSwap.trans hChain₁)

set_option maxHeartbeats 650000 in
/-- If channel output is a measurable function of a finite label and independent
noise, observing it reveals no additional information about the original input
inside each label cell. -/
private theorem mi_factors_finite_label {N O : Type*} [MeasurableSpace N]
    [StandardBorelSpace N] [Nonempty N] [MeasurableSpace O]
    {M K : ℕ} [NeZero M] [NeZero K] (π : Measure (Fin M)) [IsProbabilityMeasure π]
    (γ : Measure N) [IsProbabilityMeasure γ] (label : Fin M → Fin K)
    (obs : Fin K → N → O) (hObs : ∀ j, Measurable (obs j)) :
    mi (π.prod γ) Prod.fst (fun p => obs (label p.1) p.2) =
      mi (π.prod γ) (label ∘ Prod.fst) (fun p => obs (label p.1) p.2) := by
  let Ω := Fin M × N
  let μ := π.prod γ
  let W : Ω → Fin M := Prod.fst
  let X := label ∘ W
  let G : Ω → N := Prod.snd
  let Y (p : Ω) := obs (X p) (G p)
  let ρ := μ.map X
  let κ := condDistrib id X μ
  let τ := condDistrib W X μ
  have hW : Measurable W := measurable_fst
  have hX : Measurable X := (measurable_of_finite label).comp hW
  have hG : Measurable G := measurable_snd
  have hY : Measurable Y :=
    (measurable_from_prod_countable_right (f := fun p : Fin K × N => obs p.1 p.2) hObs).comp
      (hX.prodMk hG)
  have hGMap : μ.map G = γ := (measurePreserving_snd (μ := π) (ν := γ)).map_eq
  have hIndep : (fun p => (X p, W p)) ⟂ᵢ[μ] G :=
    indepFun_prod (μ := π) (ν := γ) (X := fun a => (label a, a)) (Y := id)
      (measurable_of_finite _) measurable_id
  have hFibre := condDistrib_fibre_independent_noise μ hX hW hG hIndep
  let T (p : Ω) := (X p, p)
  have hT : Measurable T := hX.prodMk measurable_id
  have hLaw : ρ ⊗ₘ κ = μ.map T :=
    compProd_map_condDistrib hX.aemeasurable measurable_id.aemeasurable
  have hFixed : ∀ᵐ j ∂ρ, ∀ᵐ p ∂(κ j), j = X p := by
    apply Measure.ae_ae_of_ae_compProd (p := fun p : Fin K × Ω => p.1 = X p.2)
    rw [hLaw]
    exact (ae_map_iff hT.aemeasurable
      (measurableSet_eq_fun measurable_fst (hX.comp measurable_snd))).2 (ae_of_all _ fun _ => rfl)
  have hMI : (fun j => mi (κ j) W Y) =ᵐ[ρ] 0 := by
    filter_upwards [hFibre, hFixed] with j hj hSame
    have hId : (fun p : Ω => (W p, G p)) = id := by funext p; cases p; rfl
    have hj' : κ j = (τ j).prod γ := by
      change (κ j).map (fun p => (W p, G p)) = (τ j).prod (μ.map G) at hj
      rwa [hId, Measure.map_id, hGMap] at hj
    let Yj := obs j ∘ G
    have hYj : Measurable Yj := (hObs j).comp hG
    have hIndep' : W ⟂ᵢ[κ j] Yj := by
      rw [hj']
      exact indepFun_prod (μ := τ j) (ν := γ) (X := id) (Y := obs j) measurable_id (hObs j)
    have hYeq : Yj =ᵐ[κ j] Y := hSame.mono fun z hz => congrArg (fun k => obs k (G z)) hz
    have hIndepY : W ⟂ᵢ[κ j] Y := hIndep'.congr Filter.EventuallyEq.rfl hYeq
    have hJoint := hIndepY.symm.map_prod_eq_prod_map_map hY.aemeasurable hW.aemeasurable
    have hKl := (mi_eq_joint_klDiv (κ j) hW hY).2
    change mi (κ j) W Y = 0
    rw [hKl, hJoint, klDiv_self, ENNReal.toReal_zero]
  have hCMI : cmi μ W Y X = 0 := by
    rw [cmi_eq_integral_condDistrib μ hW hX hY, integral_congr_ae hMI]
    simp
  have hUnit : condEnt μ W (fun z => (X z, ())) = condEnt μ W X := by
    let e : Fin K ≃ᵐ Fin K × Unit := (MeasurableEquiv.prodPUnit : Fin K × Unit ≃ᵐ Fin K).symm
    exact condEnt_relabel_observation (μ := μ) hW hX e
  have hXY : condEnt μ W (fun z => (X z, Y z)) = condEnt μ W (fun z => (Y z, X z)) :=
    (condEnt_relabel_observation (μ := μ) hW (hX.prodMk hY) MeasurableEquiv.prodComm).symm
  have hEntUnit : condEnt μ W (fun _ => ()) =
      condEnt μ X (fun _ => ()) + condEnt μ W (fun z => (X z, ())) :=
    condEnt_factors_finite_label μ hW (measurable_const (a := ())) label
  have hEntY : condEnt μ W Y = condEnt μ X Y + condEnt μ W (fun z => (X z, Y z)) :=
    condEnt_factors_finite_label μ hW hY label
  change mi μ W Y = mi μ X Y
  unfold cmi at hCMI
  unfold mi
  rw [hEntUnit, hEntY, hUnit, hXY]
  linarith

namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- The message-index information and the physical codeword information coincide
even when several messages have the same transmitted vector. -/
theorem priorRateMI_eq_actualCodeword [NeZero M] (π : Measure (Fin M))
    [IsProbabilityMeasure π] (S S' : ℝ) :
    c.priorRateMI π S S' = (1 / (n : ℝ)) * mi (priorLaw n π) (c.codewordLabel ∘ Prod.fst)
      (fun p => (c.Y S' p, c.J S p)) := by
  let e := c.compressedCodewordEquiv
  let obs (j : Fin (Fintype.card (Set.range c.x))) (p : V n × V n) :=
    (c.compressed.Y S' (j, p), c.compressed.J S (j, p))
  have hObs (j : Fin (Fintype.card (Set.range c.x))) : Measurable (obs j) :=
    ((c.compressed.measurable_Y S').prodMk (c.compressed.measurable_J S)).comp measurable_prodMk_left
  have hY : (fun p : Fin M × V n × V n => obs (c.compressedLabel p.1) p.2) =
      fun p => (c.Y S' p, c.J S p) := by
    funext p
    exact Prod.ext (c.compressed_Y S' p) (c.compressed_J S p)
  have h := mi_factors_finite_label π ((gam n 1).prod (gam n 1)) c.compressedLabel obs hObs
  rw [hY] at h
  have hX : e ∘ c.compressedLabel ∘ (Prod.fst : Fin M × V n × V n → Fin M) =
      c.codewordLabel ∘ Prod.fst := by
    funext p
    exact congrArg Prod.fst (c.compressed_state_label S p)
  let Y (p : Fin M × V n × V n) := (c.Y S' p, c.J S p)
  have hYM : Measurable Y := (c.measurable_Y S').prodMk (c.measurable_J S)
  have hXM : Measurable (c.compressedLabel ∘ (Prod.fst : Fin M × V n × V n → Fin M)) :=
    (measurable_of_finite c.compressedLabel).comp measurable_fst
  change (1 / (n : ℝ)) * mi (priorLaw n π) Prod.fst Y = _
  apply congrArg ((1 / (n : ℝ)) * ·)
  refine h.trans ?_
  rw [← hX]
  unfold mi
  exact congrArg₂ (fun a b : ℝ => a - b)
    (condEnt_equiv_finite (μ := priorLaw n π) hXM (measurable_const (a := ())) e.toEquiv).symm
    (condEnt_equiv_finite (μ := priorLaw n π) hXM hYM e.toEquiv).symm

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
