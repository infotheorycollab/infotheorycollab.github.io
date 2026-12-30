import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.FiniteEntropyChain
import Mathlib.Probability.Kernel.CompProdEqIff
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeReference
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayRatePinning
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.CouplingAndDeficit
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayCodewordState
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Averaging finite-label conditional information over the relay index. -/

open Filter MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw (llr_withDensity)
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The conditional entropy with a finite additional side observation is the
average of the conditional entropies in its fibres. -/
theorem condEnt_eq_integral_condDistrib {Ω I J O : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [Fintype I] [MeasurableSpace I] [DiscreteMeasurableSpace I] [Nonempty I]
    [Fintype J] [MeasurableSpace J] [DiscreteMeasurableSpace J]
    [MeasurableSpace O] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Ω → I} (hW : Measurable W) {V : Ω → J} (hV : Measurable V)
    {Y : Ω → O} (hY : Measurable Y) :
    condEnt μ W (fun p => (Y p, V p)) =
      ∫ j, condEnt (condDistrib id V μ j) W Y ∂(μ.map V) := by
  let ρ := μ.map V
  let A (p : Ω) := (V p, p)
  let S (p : Ω) := (Y p, V p)
  let κ := condDistrib id V μ
  let q (w : I) (s : O × J) := post (κ s.2) W Y w s.1
  have hA : Measurable A := hV.prodMk measurable_id
  have hS : Measurable S := hY.prodMk hV
  have hJoint : ρ ⊗ₘ κ = μ.map A := compProd_map_condDistrib hV.aemeasurable measurable_id.aemeasurable
  have hFibre : ∀ᵐ j ∂ρ, ∀ᵐ p ∂(κ j), j = V p := by
    apply Measure.ae_ae_of_ae_compProd (p := fun p : J × Ω => p.1 = V p.2)
    rw [hJoint]
    have hEqSet : MeasurableSet {q : J × Ω | q.1 = V q.2} :=
      measurableSet_eq_fun measurable_fst (hV.comp measurable_snd)
    exact (ae_map_iff hA.aemeasurable hEqSet).2 (ae_of_all _ fun _ => rfl)
  have hPost (j : J) := isPost_post (μ := κ j) hW hY
  have hq (w : I) : Measurable (q w) :=
    measurable_from_prod_countable_left (f := q w) (fun j => (hPost j).meas w)
  have expand {L : Ω → ℝ≥0∞} (hL : Measurable L) :
      ∫⁻ p, L p ∂μ = ∫⁻ j, ∫⁻ p, L p ∂(κ j) ∂ρ := by
    have hLS : Measurable (fun p : J × Ω => L p.2) := hL.comp measurable_snd
    calc
      _ = ∫⁻ p, L p.2 ∂(μ.map A) := (lintegral_map hLS hA).symm
      _ = _ := by rw [← hJoint, Measure.lintegral_compProd hLS]
  have hPostS : IsPost μ W S q := by
    refine ⟨hq, fun w y => (hPost y.2).nonneg w y.1,
      fun y => (hPost y.2).sum_one y.1, ?_⟩
    intro g hg
    have hgW : Measurable (fun p => g (W p) (S p)) := by
      have hProd : Measurable (fun p : I × (O × J) => g p.1 p.2) :=
        measurable_from_prod_countable_right (f := fun p : I × (O × J) => g p.1 p.2) hg
      exact hProd.comp (hW.prodMk hS)
    have hSum : Measurable (fun p => ∑ w, ENNReal.ofReal (q w (S p)) * g w (S p)) :=
      Finset.measurable_sum _ fun w _ => ((hq w).comp hS).ennreal_ofReal.mul ((hg w).comp hS)
    rw [expand hgW, expand hSum]
    apply lintegral_congr_ae
    filter_upwards [hFibre] with j hF
    have hgJ (w : I) : Measurable (fun y => g w (y, j)) := (hg w).comp measurable_prodMk_right
    calc
      _ = ∫⁻ p, g (W p) (Y p, j) ∂(κ j) :=
        lintegral_congr_ae (hF.mono fun p hp => congrArg (fun s => g (W p) (Y p, s)) hp.symm)
      _ = ∫⁻ p, ∑ w, ENNReal.ofReal (post (κ j) W Y w (Y p)) * g w (Y p, j) ∂(κ j) :=
        (hPost j).disint (fun w y => g w (y, j)) hgJ
      _ = _ := lintegral_congr_ae (hF.mono fun p hp => by
        change (∑ w, ENNReal.ofReal (q w (Y p, j)) * g w (Y p, j)) =
          ∑ w, ENNReal.ofReal (q w (Y p, V p)) * g w (Y p, V p)
        rw [hp])
  let L (p : Ω) := Real.log (q (W p) (S p))
  have hL : Integrable L μ := hPostS.integrable_log hW hS
  have hLm : Measurable L := (measurable_eval_finite hq hW hS).log
  have hLP : Integrable (fun p : J × Ω => L p.2) (ρ ⊗ₘ κ) := by
    rw [hJoint]
    exact (integrable_map_measure (hLm.comp measurable_snd).aestronglyMeasurable hA.aemeasurable).2 hL
  have hIntegral : (∫ p, L p ∂μ) = ∫ j, ∫ p, L p ∂(κ j) ∂ρ := by
    calc
      _ = ∫ p, L p.2 ∂(μ.map A) :=
        (integral_map hA.aemeasurable (hLm.comp measurable_snd).aestronglyMeasurable).symm
      _ = _ := by rw [← hJoint, Measure.integral_compProd hLP]
  change condEnt μ W S = ∫ j, condEnt (κ j) W Y ∂ρ
  rw [condEnt_eq_log_of_isPost hW hS hPostS]
  change -(∫ p, L p ∂μ) = _
  rw [hIntegral, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hFibre] with j hF
  unfold condEnt
  exact congrArg Neg.neg (integral_congr_ae (hF.mono fun p hp => by
    change Real.log (q (W p) (Y p, V p)) = Real.log (q (W p) (Y p, j))
    rw [hp]))

/-- Finite conditioning expresses conditional mutual information as an average
of mutual information over the conditional sample laws. -/
theorem cmi_eq_integral_condDistrib {Ω I J O : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [Fintype I] [MeasurableSpace I] [DiscreteMeasurableSpace I] [Nonempty I]
    [Fintype J] [MeasurableSpace J] [DiscreteMeasurableSpace J]
    [MeasurableSpace O] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Ω → I} (hW : Measurable W) {V : Ω → J} (hV : Measurable V)
    {Y : Ω → O} (hY : Measurable Y) :
    cmi μ W Y V = ∫ j, mi (condDistrib id V μ j) W Y ∂(μ.map V) := by
  let e : J ≃ᵐ Unit × J := (MeasurableEquiv.punitProd : Unit × J ≃ᵐ J).symm
  let ρ := μ.map V
  let κ := condDistrib id V μ
  let C (j : J) : ℝ := condEnt (κ j) W (fun _ => ())
  let B (j : J) : ℝ := condEnt (κ j) W Y
  have hUnit : condEnt μ W (fun p => ((), V p)) = condEnt μ W V :=
    condEnt_relabel_observation (μ := μ) hW hV e
  have hU : condEnt μ W (fun p => ((), V p)) = ∫ j, C j ∂ρ :=
    condEnt_eq_integral_condDistrib μ hW hV (measurable_const (a := ()))
  have hC : condEnt μ W V = ∫ j, C j ∂ρ := hUnit.symm.trans hU
  have hB : condEnt μ W (fun p => (Y p, V p)) = ∫ j, B j ∂ρ :=
    condEnt_eq_integral_condDistrib μ hW hV hY
  have iC : Integrable C ρ := Integrable.of_finite
  have iB : Integrable B ρ := Integrable.of_finite
  calc
    cmi μ W Y V = condEnt μ W V - condEnt μ W (fun p => (Y p, V p)) := rfl
    _ = (∫ j, C j ∂ρ) - ∫ j, B j ∂ρ := congrArg₂ (fun x y : ℝ => x - y) hC hB
    _ = ∫ j, C j - B j ∂ρ := (integral_sub iC iB).symm
    _ = ∫ j, mi (κ j) W Y ∂ρ := rfl

set_option maxHeartbeats 600000 in
/-- For a finite input label, the conditional-entropy definition of mutual
information equals KL divergence of the observation–input law to the product
of its margins. Labels with zero prior mass require no positive-mass premise. -/
theorem mi_eq_joint_klDiv {Ω I O : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    [Fintype I] [MeasurableSpace I] [DiscreteMeasurableSpace I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {W : Ω → I} (hW : Measurable W)
    {Y : Ω → O} (hY : Measurable Y) :
    let J := μ.map (fun p => (Y p, W p))
    let R := (μ.map Y).prod (μ.map W)
    klDiv J R ≠ ⊤ ∧ mi μ W Y = (klDiv J R).toReal := by
  classical
  let A (p : Ω) := (Y p, W p)
  let P := μ.map Y
  let τ := μ.map W
  let J := μ.map A
  let R := P.prod τ
  let κ := condDistrib W Y μ
  let γ := Kernel.const O τ
  let D (y : O) (i : I) := if τ {i} = 0 then 0 else κ y {i} / τ {i}
  have hA : Measurable A := hY.prodMk hW
  haveI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure τ := (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  have hJoint : P ⊗ₘ κ = J := compProd_map_condDistrib hY.aemeasurable hW.aemeasurable
  have hD : Measurable (Function.uncurry D) := by
    apply measurable_from_prod_countable_left
    intro i
    change Measurable (D · i)
    by_cases hi : τ {i} = 0
    · simpa only [D, hi, if_true] using (measurable_const (a := (0 : ℝ≥0∞)))
    · simp only [D, hi, if_false]
      exact (Kernel.measurable_coe κ (measurableSet_singleton i)).div_const _
  have hDTop (y : O) (i : I) : D y i ≠ ⊤ := by
    by_cases hi : τ {i} = 0
    · simp [D, hi]
    · simp only [D, hi, if_false, div_eq_mul_inv]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.inv_ne_top.mpr hi)
  haveI : IsSFiniteKernel (γ.withDensity D) :=
    Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel γ hDTop
  have hNull (i : I) (hi : τ {i} = 0) : ∀ᵐ y ∂P, κ y {i} = 0 := by
    have hz : (∫⁻ y, κ y {i} ∂P) = 0 := calc
      _ = (P ⊗ₘ κ) (Set.univ ×ˢ {i}) := by
        rw [Measure.compProd_apply_prod MeasurableSet.univ (measurableSet_singleton i), setLIntegral_univ]
      _ = τ {i} := by
        rw [hJoint, Measure.map_apply hA (MeasurableSet.univ.prod (measurableSet_singleton i)),
          Measure.map_apply hW (measurableSet_singleton i)]
        congr 1
        ext p
        simp [A]
      _ = 0 := hi
    exact (lintegral_eq_zero_iff (Kernel.measurable_coe κ (measurableSet_singleton i))).1 hz
  have hDensity : κ =ᵐ[P] γ.withDensity D := by
    have hZero : ∀ᵐ y ∂P, ∀ i, τ {i} = 0 → κ y {i} = 0 := by
      apply eventually_countable_forall.2
      intro i
      by_cases hi : τ {i} = 0
      · exact (hNull i hi).mono fun _ h _ => h
      · exact ae_of_all _ fun _ h => False.elim (hi h)
    filter_upwards [hZero] with y hy
    apply Measure.ext_of_singleton
    intro i
    rw [Kernel.withDensity_apply γ hD y, Kernel.const_apply,
      withDensity_apply _ (measurableSet_singleton i), lintegral_singleton]
    by_cases hi : τ {i} = 0
    · rw [hi, mul_zero, hy i hi]
    · simp only [D, hi, if_false, div_eq_mul_inv]
      rw [mul_assoc, ENNReal.inv_mul_cancel hi (measure_ne_top _ _), mul_one]
  have hJR : J = R.withDensity (Function.uncurry D) := by
    change J = (P.prod τ).withDensity _
    rw [← hJoint, Measure.compProd_congr hDensity, Measure.compProd_withDensity hD,
      Measure.compProd_const]
    rfl
  have hAc : J ≪ R := hJR.symm ▸ withDensity_absolutelyContinuous _ _
  have hLog : llr J R =ᵐ[J] fun p => Real.log (D p.1 p.2).toReal := by
    apply hAc
    rw [hJR]
    exact llr_withDensity R hD
  let C (_ : Ω) : Unit := ()
  have hC : Measurable C := measurable_const
  have hPriorLaw : μ.map (fun p => (C p, W p)) = (μ.map C) ⊗ₘ Kernel.const Unit τ := by
    rw [Measure.compProd_const]
    change μ.map (fun p => ((), W p)) = (μ.map (fun _ => ())).prod τ
    rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_prod,
      Measure.map_map measurable_prodMk_left hW]
    rfl
  have hPrior : ∀ᵐ p ∂μ, condDistrib W C μ (C p) = τ := by
    have h := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := μ) hC hW hPriorLaw
    exact (ae_of_ae_map hC.aemeasurable h).mono fun p hp => by simpa [Kernel.const_apply] using hp
  have h0 := isPost_post (μ := μ) hW hC
  have h1 := isPost_post (μ := μ) hW hY
  have hDiff : (fun p => llr J R (A p)) =ᵐ[μ]
      fun p => Real.log (post μ W Y (W p) (Y p)) - Real.log (post μ W C (W p) (C p)) := by
    filter_upwards [ae_of_ae_map hA.aemeasurable hLog, hPrior, h0.pos_ae hW hC, h1.pos_ae hW hY]
      with p hLogP hPriorP h0P h1P
    have hDeno : τ {W p} ≠ 0 := by
      intro hZero
      change 0 < (condDistrib W C μ (C p)).real {W p} at h0P
      rw [hPriorP, Measure.real, hZero, ENNReal.toReal_zero] at h0P
      exact (lt_irrefl 0) h0P
    change llr J R (A p) = _
    rw [hLogP]
    change Real.log (D (Y p) (W p)).toReal = _
    simp only [D, hDeno, if_false, ENNReal.toReal_div]
    have hPriorMass : post μ W C (W p) (C p) = (τ {W p}).toReal := by
      unfold post
      rw [hPriorP]
      rfl
    change Real.log (post μ W Y (W p) (Y p) / (τ {W p}).toReal) = _
    rw [← hPriorMass, Real.log_div h1P.ne' h0P.ne']
  have i0 := h0.integrable_log hW hC
  have i1 := h1.integrable_log hW hY
  have hI : Integrable (llr J R) J :=
    (integrable_map_measure (measurable_llr J R).aestronglyMeasurable hA.aemeasurable).2
      ((i1.sub i0).congr hDiff.symm)
  change klDiv J R ≠ ⊤ ∧ mi μ W Y = (klDiv J R).toReal
  refine ⟨klDiv_ne_top hAc hI, ?_⟩
  rw [toReal_klDiv_of_measure_eq hAc (by simp),
    integral_map hA.aemeasurable (measurable_llr J R).aestronglyMeasurable,
    integral_congr_ae hDiff, integral_sub i1 i0, mi, condEnt, condEnt]
  ring

/-- A noise vector independent of the input and the conditioning label retains
its independent product law inside almost every conditioning cell. -/
theorem condDistrib_fibre_independent_noise {Ω J I E : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace J] [MeasurableSpace I] [StandardBorelSpace I] [Nonempty I]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {V : Ω → J} (hV : Measurable V)
    {W : Ω → I} (hW : Measurable W) {G : Ω → E} (hG : Measurable G)
    (hIndep : IndepFun (fun p => (V p, W p)) G μ) :
    ∀ᵐ j ∂(μ.map V), (condDistrib id V μ j).map (fun p => (W p, G p)) =
      (condDistrib W V μ j).prod (μ.map G) := by
  let ρ := μ.map V
  let γ := μ.map G
  let κ := condDistrib W V μ
  let T (p : Ω) := ((V p, W p), G p)
  let Q (p : Ω) := (W p, G p)
  let e : (J × I) × E ≃ᵐ J × I × E := MeasurableEquiv.prodAssoc
  have hVW : Measurable (fun p => (V p, W p)) := hV.prodMk hW
  have hT : Measurable T := hVW.prodMk hG
  have hQ : Measurable Q := hW.prodMk hG
  haveI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure γ := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance
  have hVWlaw : μ.map (fun p => (V p, W p)) = ρ ⊗ₘ κ :=
    (compProd_map_condDistrib hV.aemeasurable hW.aemeasurable).symm
  have hTlaw : μ.map T = (ρ ⊗ₘ κ).prod γ := by
    change μ.map (fun p => ((V p, W p), G p)) = _
    rw [hIndep.map_prod_eq_prod_map_map hVW.aemeasurable hG.aemeasurable, hVWlaw]
  have hAssoc : ((ρ ⊗ₘ κ).prod γ).map e = ρ ⊗ₘ (κ ×ₖ Kernel.const J γ) := by
    refine Measure.ext_of_lintegral _ fun L hL => ?_
    have hLE : Measurable (fun p : (J × I) × E => L (e p)) := hL.comp e.measurable
    have hInner : Measurable (fun q : J × I => ∫⁻ z, L (e (q, z)) ∂γ) :=
      hLE.lintegral_prod_right'
    rw [lintegral_map hL e.measurable, lintegral_prod _ hLE.aemeasurable,
      Measure.lintegral_compProd hInner, Measure.lintegral_compProd hL]
    refine lintegral_congr fun j => ?_
    rw [Kernel.prod_apply, Kernel.const_apply]
    exact (lintegral_prod _ (hL.comp measurable_prodMk_left).aemeasurable).symm
  have hJoint : μ.map (fun p => (V p, Q p)) = ρ ⊗ₘ (κ ×ₖ Kernel.const J γ) := by
    change μ.map (e ∘ T) = _
    rw [← Measure.map_map e.measurable hT, hTlaw, hAssoc]
  have hDis := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := μ) hV hQ hJoint
  have hPull := condDistrib_comp hV.aemeasurable (measurable_id.aemeasurable :
    AEMeasurable (id : Ω → Ω) μ) hQ
  filter_upwards [hDis, hPull] with j hj hMap
  change (condDistrib id V μ j).map Q = (κ j).prod γ
  have hMap' : condDistrib Q V μ j = ((condDistrib id V μ).map Q) j := hMap
  rw [← Kernel.map_apply _ hQ, ← hMap', hj, Kernel.prod_apply, Kernel.const_apply]

set_option maxHeartbeats 550000 in
/-- Relabelling a finite collection of distinct vectors as codeword indices
does not change the Gaussian channel mutual information. -/
theorem awgnMI_eq_finite_label {I : Type*} [Fintype I] [Nonempty I]
    [MeasurableSpace I] [DiscreteMeasurableSpace I] {n : ℕ}
    (π : Measure I) [IsProbabilityMeasure π] (x : I → V n) (hx : Function.Injective x) (t : ℝ) :
    mi (π.prod (gam n 1)) Prod.fst (fun p => Real.sqrt t • x p.1 + p.2) =
      awgnMI (π.map x) t := by
  let γ := gam n 1
  let μ := π.prod γ
  let ξ := π.map x
  let U (p : I × V n) := Real.sqrt t • x p.1 + p.2
  let L (p : I × V n) := (U p, p.1)
  let A (p : V n × V n) := (p.1, Real.sqrt t • p.1 + p.2)
  let S := Prod.map x (id : V n → V n)
  let H (p : V n × I) := (x p.2, p.1)
  let J := μ.map L
  let R := (μ.map U).prod (μ.map Prod.fst)
  let Q := awgnJoint ξ t
  have hXM : Measurable x := measurable_of_finite x
  let em : MeasurableEmbedding x :=
    ⟨hx, hXM, fun {_} _ => (Set.toFinite _ |>.image x).measurableSet⟩
  let B (p : V n × V n) := (p.2, em.invFun p.1)
  have hU : Measurable U :=
    ((measurable_const (a := Real.sqrt t)).smul (hXM.comp measurable_fst)).add measurable_snd
  have hL : Measurable L := hU.prodMk measurable_fst
  have hA : Measurable A := measurable_fst.prodMk
    (((measurable_const (a := Real.sqrt t)).smul measurable_fst).add measurable_snd)
  have hS : Measurable S := (hXM.comp measurable_fst).prodMk measurable_snd
  have hH : Measurable H := (hXM.comp measurable_snd).prodMk measurable_fst
  have hB : Measurable B := measurable_snd.prodMk (em.measurable_invFun.comp measurable_fst)
  have hJ : J.map H = Q := by
    change ((π.prod γ).map L).map H = (ξ.prod γ).map A
    rw [Measure.map_map hH hL, show H ∘ L = A ∘ S from rfl,
      ← Measure.map_map hA hS, ← Measure.map_prod_map π γ hXM measurable_id, Measure.map_id]
  have hInput : μ.map Prod.fst = π := by
    change (π.prod γ).map Prod.fst = π
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hOutput : μ.map U = awgnMarg ξ t := by
    have h := congrArg (fun P : Measure (V n × V n) => P.map Prod.snd) hJ
    change (((μ.map L).map H).map Prod.snd) = Q.map Prod.snd at h
    rw [Measure.map_map measurable_snd hH, Measure.map_map (measurable_snd.comp hH) hL] at h
    exact h
  have hR : R.map H = ξ.prod (awgnMarg ξ t) := by
    change ((μ.map U).prod (μ.map Prod.fst)).map H = _
    rw [show H = S ∘ Prod.swap from rfl, ← Measure.map_map hS measurable_swap,
      Measure.prod_swap, hInput, ← Measure.map_prod_map π (μ.map U) hXM measurable_id,
      Measure.map_id, hOutput]
  have hInv : B ∘ H = id := by
    funext p
    exact Prod.ext rfl (em.leftInverse_invFun p.2)
  have hKL : klDiv J R = klDiv (J.map H) (R.map H) := by
    refine le_antisymm ?_ (klDiv_map_le J R hH)
    have h := klDiv_map_le (J.map H) (R.map H) hB
    rwa [Measure.map_map hB hH, Measure.map_map hB hH, hInv, Measure.map_id, Measure.map_id] at h
  have hMI := (mi_eq_joint_klDiv μ measurable_fst hU).2
  change mi μ Prod.fst U = (klDiv J R).toReal at hMI
  change mi μ Prod.fst U = (klDiv Q (ξ.prod (awgnMarg ξ t))).toReal
  rw [hMI, hKL, hJ, hR]

set_option maxHeartbeats 550000 in
/-- A Gaussian observation of a distinct codebook and a finite conditioning label
has the conditional information used by the Gaussian deficit inequality. -/
theorem cmi_eq_condAwgnMI {Ω I J : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [Fintype I] [MeasurableSpace I] [DiscreteMeasurableSpace I] [Nonempty I]
    [Fintype J] [MeasurableSpace J] [DiscreteMeasurableSpace J]
    {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] {Jv : Ω → J} (hV : Measurable Jv)
    {W : Ω → I} (hW : Measurable W) {G : Ω → V n} (hG : Measurable G)
    (hIndep : IndepFun (fun p => (Jv p, W p)) G μ) (hLaw : μ.map G = gam n 1)
    (x : I → V n) (hx : Function.Injective x) (t : ℝ) :
    (1 / (n : ℝ)) * cmi μ W (fun p => Real.sqrt t • x (W p) + G p) Jv =
      condAwgnMI (fun j => (μ.map Jv).real {j})
        (fun j => (condDistrib W Jv μ j).map x) t := by
  let Q (p : Ω) := (W p, G p)
  let U (p : I × V n) := Real.sqrt t • x p.1 + p.2
  let ρ := μ.map Jv
  let κ := condDistrib id Jv μ
  let π := condDistrib W Jv μ
  have hQ : Measurable Q := hW.prodMk hG
  have hU : Measurable U :=
    ((measurable_const (a := Real.sqrt t)).smul ((measurable_of_finite x).comp measurable_fst)).add
      measurable_snd
  have hFibre := condDistrib_fibre_independent_noise μ hV hW hG hIndep
  have hMI : (fun j => mi (κ j) W (U ∘ Q)) =ᵐ[ρ] fun j => awgnMI ((π j).map x) t := by
    filter_upwards [hFibre] with j hJ
    have hJoint : (κ j).map Q = (π j).prod (gam n 1) := by
      rw [← hLaw]
      exact hJ
    have hPull := mi_pullback (μ := κ j) hQ measurable_fst hU
    have hMI_congr {P R : Measure (I × V n)} [IsFiniteMeasure P] [IsFiniteMeasure R]
        (hPR : P = R) : mi P Prod.fst U = mi R Prod.fst U := by
      subst R
      rfl
    exact hPull.trans ((hMI_congr hJoint).trans (awgnMI_eq_finite_label (π j) x hx t))
  change (1 / (n : ℝ)) * cmi μ W (U ∘ Q) Jv = _
  rw [cmi_eq_integral_condDistrib μ hW hV (hU.comp hQ), integral_congr_ae hMI]
  unfold condAwgnMI
  exact congrArg ((1 / (n : ℝ)) * ·)
    ((integral_fintype (Integrable.of_finite (μ := ρ)
      (f := fun j => awgnMI ((π j).map x) t))).trans (by simp only [smul_eq_mul, ρ, π]))

set_option maxHeartbeats 650000 in
/-- The Gaussian deficit comparison applies to two observations with the
same input and conditioning law, even on different probability spaces. -/
theorem conditionalGaussian_deficit_compare {Ω Ω' I J : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω'] [StandardBorelSpace Ω'] [Nonempty Ω']
    [Fintype I] [MeasurableSpace I] [DiscreteMeasurableSpace I] [Nonempty I]
    [Fintype J] [MeasurableSpace J] [DiscreteMeasurableSpace J]
    {n : ℕ} (hIM : VectorIMMSE) (hn : 0 < n)
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    {J₀ : Ω → J} (hJ₀ : Measurable J₀) {J₁ : Ω' → J} (hJ₁ : Measurable J₁)
    {W₀ : Ω → I} (hW₀ : Measurable W₀) {W₁ : Ω' → I} (hW₁ : Measurable W₁)
    {G₀ : Ω → V n} (hG₀ : Measurable G₀) {G₁ : Ω' → V n} (hG₁ : Measurable G₁)
    (hIndep₀ : IndepFun (fun p => (J₀ p, W₀ p)) G₀ P)
    (hIndep₁ : IndepFun (fun p => (J₁ p, W₁ p)) G₁ Q)
    (hLaw₀ : P.map G₀ = gam n 1) (hLaw₁ : Q.map G₁ = gam n 1)
    (hJoint : P.map (fun p => (J₀ p, W₀ p)) = Q.map (fun p => (J₁ p, W₁ p)))
    (x : I → V n) (hx : Function.Injective x) (hPow : ∀ i, nsq (x i) ≤ (n : ℝ))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let U₀ (p : Ω) := Real.sqrt s • x (W₀ p) + G₀ p
    let U₁ (p : Ω') := Real.sqrt t • x (W₁ p) + G₁ p
    (1 / 2 : ℝ) * Real.log (1 + min s t) - (1 / 2 : ℝ) * Real.log (1 + t) +
      (1 / (n : ℝ)) * cmi Q W₁ U₁ J₁ ≤ (1 / (n : ℝ)) * cmi P W₀ U₀ J₀ := by
  let ρ := P.map J₀
  let w (j : J) := ρ.real {j}
  let τ := condDistrib W₀ J₀ P
  let μ (j : J) := (τ j).map x
  have hρ : ρ = Q.map J₁ := by
    have h := congrArg (fun R : Measure (J × I) => R.map Prod.fst) hJoint
    rw [Measure.map_map measurable_fst (hJ₀.prodMk hW₀),
      Measure.map_map measurable_fst (hJ₁.prodMk hW₁)] at h
    exact h
  have hτ : τ = condDistrib W₁ J₁ Q := by
    let K (R : {R : Measure (J × I) // IsFiniteMeasure R}) : Kernel J I :=
      letI := R.2
      R.1.condKernel
    let R₀ : {R : Measure (J × I) // IsFiniteMeasure R} :=
      ⟨P.map (fun p => (J₀ p, W₀ p)), inferInstance⟩
    let R₁ : {R : Measure (J × I) // IsFiniteMeasure R} :=
      ⟨Q.map (fun p => (J₁ p, W₁ p)), inferInstance⟩
    change K R₀ = K R₁
    exact congrArg K (Subtype.ext hJoint)
  haveI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hJ₀.aemeasurable).2 inferInstance
  have hsW : ∑ j, w j = 1 := by
    change ∑ j : J, ρ.real {j} = 1
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hxM : Measurable x := measurable_of_finite x
  haveI (j : J) : IsProbabilityMeasure (μ j) :=
    (Measure.isProbabilityMeasure_map_iff hxM.aemeasurable).2 inferInstance
  have hi (j : J) : Integrable (nsq : V n → ℝ) (μ j) := by
    apply (integrable_map_measure measurable_nsq.aestronglyMeasurable hxM.aemeasurable).2
    exact (integrable_const (n : ℝ)).mono' (measurable_nsq.comp hxM).aestronglyMeasurable
      (ae_of_all _ fun i => by
        change ‖nsq (x i)‖ ≤ (n : ℝ)
        rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
        exact hPow i)
  have hPows (j : J) : (∫ z, nsq z ∂(μ j)) ≤ (n : ℝ) := by
    change (∫ z, nsq z ∂((τ j).map x)) ≤ _
    rw [integral_map hxM.aemeasurable measurable_nsq.aestronglyMeasurable]
    have h := integral_mono (Integrable.of_finite (μ := τ j) (f := fun i => nsq (x i)))
      (integrable_const (n : ℝ)) hPow
    simpa only [integral_const, probReal_univ, one_smul] using h
  have hAvg : (∑ j, w j * ∫ z, nsq z ∂(μ j)) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ j, w j * (n : ℝ) := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hPows j) measureReal_nonneg
      _ = _ := by rw [← Finset.sum_mul, hsW, one_mul]
  have hCmp := (lemma_2 hIM hn w (fun _ => measureReal_nonneg) hsW μ hi hAvg).2.2 s t hs ht
  have h₀ := cmi_eq_condAwgnMI P hJ₀ hW₀ hG₀ hIndep₀ hLaw₀ x hx s
  have h₁ := cmi_eq_condAwgnMI Q hJ₁ hW₁ hG₁ hIndep₁ hLaw₁ x hx t
  change _ = condAwgnMI w μ s at h₀
  have h₁' : (1 / (n : ℝ)) * cmi Q W₁ (fun p => Real.sqrt t • x (W₁ p) + G₁ p) J₁ =
      condAwgnMI w μ t := by
    change _ = condAwgnMI (fun j => ρ.real {j}) (fun j => (τ j).map x) t
    rw [hρ, hτ]
    exact h₁
  dsimp only
  rw [h₀, h₁']
  exact hCmp

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
