import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.MessagePosteriorRisk
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GenieInformation

/-! The finite-block estimator comparison. Weighted Young at the matched
error proportions avoids dividing by an unknown risk. -/
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal ProbabilityTheory
set_option maxHeartbeats 900000

variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M] {n : ℕ}
local notation "V" => Fin n → ℝ

theorem estimator_young (x y : V) (c l : ℝ) (hc : 0 < c) (hl : 0 < l)
    (ha : 0 < 1-c*l) :
    blockPower (x + c • y) ≤ (1-c*l)⁻¹ * blockPower x + (c/l) * blockPower y := by
  simp only [blockPower, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h : 0 ≤ c / (l*(1-c*l)) * (l*x i - (1-c*l)*y i)^2 := by positivity
  have he : (1-c*l)⁻¹ * (x i)^2 + c/l*(y i)^2 - (x i+c*y i)^2 =
      c / (l*(1-c*l)) * (l*x i - (1-c*l)*y i)^2 := by field_simp; ring
  exact sub_nonneg.mp (h.trans_eq he.symm)

theorem estimator_young_integral (P : Measure Ω) (X Y : Ω → V)
    (hX : Measurable X) (hY : Measurable Y)
    (hx : Integrable (fun z => blockPower (X z)) P)
    (hy : Integrable (fun z => blockPower (Y z)) P)
    (c l : ℝ) (hc : 0 < c) (hl : 0 < l) (ha : 0 < 1-c*l) :
    Integrable (fun z => blockPower (X z + c • Y z)) P ∧
    (∫ z, blockPower (X z + c • Y z) ∂P) ≤
      (1-c*l)⁻¹ * (∫ z, blockPower (X z) ∂P) + (c/l) * (∫ z, blockPower (Y z) ∂P) := by
  have hu : Integrable (fun z => (1-c*l)⁻¹ * blockPower (X z) + c/l * blockPower (Y z)) P :=
    (hx.const_mul _).add (hy.const_mul _)
  have h : Integrable (fun z => blockPower (X z + c • Y z)) P := by
    refine hu.mono' (by unfold blockPower; fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ blockPower (X z + c • Y z) from
      Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact estimator_young _ _ c l hc hl ha
  refine ⟨h, (integral_mono h hu (fun z => estimator_young _ _ c l hc hl ha)).trans_eq ?_⟩
  rw [integral_add (hx.const_mul _) (hy.const_mul _), integral_const_mul, integral_const_mul]

/-- A matched estimator of G-cT forces the desired input risk bound for
every predictor f(M,W), with all risks evaluated on the noisy sample law. -/
theorem matched_estimator_forces_risk [Fintype M] [MeasurableSingletonClass M]
    (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → V) (hT : Measurable T) (t : ℝ) (G : Ω → V) (m : Ω → M)
    (hG : Measurable G) (hm : Measurable m)
    (hind : μ.map (fun x => (G x, m x)) = (μ.map G).prod (μ.map m))
    (hstd : μ.map G = Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    (v : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hp : Integrable blockPower (μ.map T))
    (hpow : (∫ x, blockPower x ∂μ.map T) = n*v)
    (c l e : ℝ) (hc : 0 < c) (hl : 0 < l) (ha : 0 < 1-c*l) (he : 0 < e)
    (hF : Real.log (1+t*v)/2 + Real.log e/2 ≤ messageGainRate (μ.map fun x => (m x,T x)) t)
    (g : (V) → (V)) (hg : Measurable g)
    (hx : Integrable (fun z => blockPower (G z.1 - c • T z.1 - g z.2))
      (sampleGainJoint μ T hT t))
    (hmatch : (∫ z, blockPower (G z.1 - c • T z.1 - g z.2) ∂sampleGainJoint μ T hT t) =
      n * (1-c*l)^2 * e)
    (f : M × (V) → V) (hf : Measurable f)
    (hy : Integrable (fun z => blockPower (T z.1 - f (m z.1,z.2)))
      (sampleGainJoint μ T hT t)) :
    l^2 * e ≤ (∫ z, blockPower (T z.1 - f (m z.1,z.2)) ∂sampleGainJoint μ T hT t) / n := by
  let P := sampleGainJoint μ T hT t
  let Q := (stateGainLaw μ T hT t G m).map Prod.swap
  let b := fun z : M × (V) => g z.2 + c • f z
  let a := fun z : Ω × (V) => ((m z.1,z.2), G z.1)
  let X := fun z : Ω × (V) => G z.1 - c • T z.1 - g z.2
  let Y := fun z : Ω × (V) => T z.1 - f (m z.1,z.2)
  have hb : Measurable b := by unfold b; fun_prop
  have hm' : Measurable a := by unfold a; fun_prop
  have hQ : Q = P.map a := by
    unfold Q stateGainLaw
    rw [Measure.map_map measurable_swap (by fun_prop)]
    rfl
  have hL : Measurable (fun z : (M × (V)) × (V) => blockPower (z.2 - b z.1)) :=
    by unfold blockPower; fun_prop
  have hid : (fun z => blockPower ((a z).2 - b (a z).1)) =
      (fun z => blockPower (X z + c • Y z)) := by
    funext z
    unfold X Y a b
    dsimp only
    rw [smul_sub]
    congr 1
    abel
  obtain ⟨hi,hu⟩ := estimator_young_integral P X Y (by unfold X; fun_prop)
    (by unfold Y; fun_prop) hx hy c l hc hl ha
  have hi' : Integrable (fun z => blockPower (z.2 - b z.1)) Q := by
    rw [hQ, integrable_map_measure hL.aestronglyMeasurable hm'.aemeasurable]
    change Integrable (fun z => blockPower ((a z).2 - b (a z).1)) P
    rw [hid]
    exact hi
  obtain ⟨_,hpos,hlo,hmid,hup⟩ := state_estimation_budget hn μ T hT t G m hG hm
    hind hstd v hv ht hp hpow b hb hi'
  have hbound : e ≤ (∫ z, blockPower (z.2 - b z.1) ∂Q) / n := by
    apply (Real.log_le_log_iff he hpos).mp
    linarith only [hlo, hmid, hup, hF]
  rw [hQ, integral_map hm'.aemeasurable hL.aestronglyMeasurable, hid,
    le_div_iff₀ (show 0 < (n : ℝ) by positivity)] at hbound
  change (∫ z, blockPower (X z) ∂P) = _ at hmatch
  rw [hmatch, show (1-c*l)⁻¹ * ((n : ℝ)*(1-c*l)^2*e) = n*(1-c*l)*e by field_simp] at hu
  rw [le_div_iff₀ (by positivity : 0 < (n : ℝ))]
  change l^2 * e * n ≤ ∫ z, blockPower (Y z) ∂P
  apply le_of_mul_le_mul_left _ (div_pos hc hl)
  rw [show c/l*(l^2 * e * n) = c*l*e*n by field_simp]
  linarith only [hbound, hu]

theorem predictor_signal_moments (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T G : Ω → V) (hT : Measurable T) (hG : Measurable G)
    (hstd : μ.map G = Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    (hp : Integrable blockPower (μ.map T)) (v k b : ℝ)
    (hpow : (∫ x, blockPower x ∂μ.map T) = n*v) (hk : corr μ G T = k) :
    let R := fun z => G z - b • T z
    Integrable blockPower (μ.map R) ∧
    (∫ x, blockPower x ∂μ.map R) = n*(1-2*b*k+b^2*v) := by
  intro R
  have hR : Measurable R := by unfold R; fun_prop
  have hm : Measurable (blockPower : (V) → ℝ) := by unfold blockPower; fun_prop
  have hs : Integrable blockPower (μ.map G) ∧
      (∫ x, blockPower x ∂μ.map G) = n := by
    rw [hstd]
    unfold blockPower
    refine ⟨integrable_finsetSum _ (fun i _ => (standardBlockNoise_coordinate i).2.1), ?_⟩
    rw [integral_finsetSum _ (fun i _ => (standardBlockNoise_coordinate i).2.1)]
    simp only [(standardBlockNoise_coordinate _).2.2.2, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_one]
  have hx : Integrable (fun z => blockPower (T z)) μ := hp.comp_measurable hT
  have hy : Integrable (fun z => blockPower (G z)) μ := hs.1.comp_measurable hG
  have hy' := hs.2
  rw [integral_map hG.aemeasurable hm.aestronglyMeasurable] at hy'
  rw [integral_map hT.aemeasurable hm.aestronglyMeasurable] at hpow
  have hc : Integrable (fun z => ∑ i, G z i * T z i) μ := by
    apply integrable_finsetSum
    intro i _
    have h1 : MemLp (fun z => G z i) 2 μ :=
      (memLp_two_iff_integrable_sq (by fun_prop)).mpr
        ((blockPower_coordinate_integrable _ hs.1 i).comp_measurable hG)
    have h2 : MemLp (fun z => T z i) 2 μ :=
      (memLp_two_iff_integrable_sq (by fun_prop)).mpr
        ((blockPower_coordinate_integrable _ hp i).comp_measurable hT)
    exact h1.integrable_mul h2
  have he (z : Ω) : blockPower (R z) =
      blockPower (G z) - 2*b*(∑ i, G z i * T z i) + b^2 * blockPower (T z) := by
    simp only [blockPower, R, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold corr at hk
  rw [div_eq_iff (by positivity : (n : ℝ) ≠ 0)] at hk
  rw [integrable_map_measure hm.aestronglyMeasurable hR.aemeasurable,
    integral_map hR.aemeasurable hm.aestronglyMeasurable]
  change Integrable (fun z => blockPower (R z)) μ ∧ (∫ z, blockPower (R z) ∂μ) = _
  simp_rw [he]
  have hl : Integrable (fun z => blockPower (G z) - 2*b*(∑ i, G z i * T z i)) μ :=
    hy.sub (hc.const_mul (2*b))
  refine ⟨hl.add (hx.const_mul (b^2)), ?_⟩
  rw [integral_add hl (hx.const_mul (b^2)), integral_sub hy (hc.const_mul (2*b)),
    integral_const_mul, integral_const_mul, hk, hpow, hy']
  ring

theorem predictor_noise_moments (ν : Measure (V)) [IsProbabilityMeasure ν] (p a : ℝ)
    (hp : Integrable blockPower ν) (he : (∫ z, blockPower z ∂ν) = n*p) :
    let J := ν.prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)
    Integrable (fun z => blockPower (z.1 - a • z.2)) J ∧
      (∫ z, blockPower (z.1 - a • z.2) ∂J) = n*(p+a^2) := by
  intro J
  obtain ⟨hx,hy,hc,hx',hy',hc'⟩ := blockGaussianProduct_rawMoments ν
    (blockPower_coordinate_integrable ν hp) p he
  have h (z : (V) × (V)) : blockPower (z.1-a • z.2) =
      (∑ i, (z.1 i)^2) - 2*a*(∑ i, z.1 i*z.2 i) + a^2*(∑ i, (z.2 i)^2) := by
    simp only [blockPower, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h]
  have hl : Integrable (fun z => (∑ i, (z.1 i)^2) - 2*a*(∑ i, z.1 i*z.2 i)) J :=
    hx.sub (hc.const_mul (2*a))
  refine ⟨hl.add (hy.const_mul (a^2)), ?_⟩
  unfold J at hl ⊢
  rw [integral_add hl (hy.const_mul (a^2)), integral_sub hx (hc.const_mul (2*a)),
    integral_const_mul, integral_const_mul, hc', hx', hy']
  ring

theorem predictor_error_law (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T G : Ω → V) (hT : Measurable T) (hG : Measurable G) (t c a : ℝ) :
    (sampleGainJoint μ T hT t).map (fun z => G z.1 - c • T z.1 - a • z.2) =
      ((μ.map (fun z => G z - (c + a * Real.sqrt t) • T z)).prod
        (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map (fun z => z.1 - a • z.2) := by
  let L := fun z : Ω × (V) => G z.1 - c • T z.1 - a • z.2
  let R := fun z => G z - (c + a * Real.sqrt t) • T z
  let N := Measure.pi fun _ : Fin n => gaussianReal 0 1
  have hl : Measurable L := by unfold L; fun_prop
  have hr : Measurable R := by unfold R; fun_prop
  have hp := Measure.map_prod_map μ N hr (measurable_id : Measurable (id : (V) → (V)))
  rw [Measure.map_id] at hp
  change (sampleGainJoint μ T hT t).map L = ((μ.map R).prod N).map _
  rw [hp, Measure.map_map (by fun_prop) (hr.prodMap measurable_id)]
  ext s hs
  have hm : Measurable (fun z : Ω × (V) => R z.1 - a • z.2) := by fun_prop
  change _ = ((μ.prod N).map (fun z => R z.1 - a • z.2)) s
  rw [Measure.map_apply hl hs, sampleGainJoint, Measure.compProd_apply (hl hs),
    Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  apply lintegral_congr
  intro x
  rw [Kernel.comap_apply, messageGainKernel_apply,
    Measure.map_apply (by fun_prop) (measurable_prodMk_left (hl hs))]
  unfold N
  congr 1
  ext y
  simp only [Set.mem_preimage, L, R, smul_add, add_smul, smul_smul]
  rw [sub_sub, sub_sub, add_assoc]

/-- The exact matched risk on the actual observation law, including
non-centred non-Gaussian T with arbitrary dependence on the state. -/
theorem predictor_error_moments (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T G : Ω → V) (hT : Measurable T) (hG : Measurable G)
    (hstd : μ.map G = Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    (hp : Integrable blockPower (μ.map T)) (v k t c a : ℝ)
    (hpow : (∫ x, blockPower x ∂μ.map T) = n*v) (hk : corr μ G T = k) :
    let b := c + a * Real.sqrt t
    let J := sampleGainJoint μ T hT t
    Integrable (fun z => blockPower (G z.1 - c • T z.1 - a • z.2)) J ∧
      (∫ z, blockPower (G z.1 - c • T z.1 - a • z.2) ∂J) =
        n*(1-2*b*k+b^2*v+a^2) := by
  intro b J
  let R := fun z => G z - b • T z
  have hR : Measurable R := by unfold R; fun_prop
  have : IsProbabilityMeasure (μ.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  obtain ⟨hi,he⟩ := predictor_signal_moments hn μ T G hT hG hstd hp v k b hpow hk
  obtain ⟨hi',he'⟩ := predictor_noise_moments (μ.map R) _ a hi he
  have hm : Measurable (blockPower : (V) → ℝ) := by unfold blockPower; fun_prop
  have hl : Measurable (fun z : Ω × (V) => G z.1 - c • T z.1 - a • z.2) := by fun_prop
  have hr : Measurable (fun z : (V) × (V) => z.1 - a • z.2) := by fun_prop
  let N := Measure.pi fun _ : Fin n => gaussianReal 0 1
  have h1 : Integrable blockPower (((μ.map R).prod N).map (fun z => z.1 - a • z.2)) :=
    (integrable_map_measure hm.aestronglyMeasurable hr.aemeasurable).mpr hi'
  have h2 : (∫ z, blockPower z ∂((μ.map R).prod N).map (fun z => z.1 - a • z.2)) =
      n*(1-2*b*k+b^2*v+a^2) := (integral_map hr.aemeasurable hm.aestronglyMeasurable).trans he'
  have h3 : J.map (fun z => G z.1 - c • T z.1 - a • z.2) =
      ((μ.map R).prod N).map (fun z => z.1 - a • z.2) := predictor_error_law μ T G hT hG t c a
  rw [← h3] at h1 h2
  exact ⟨h1.comp_measurable hl, (integral_map hl.aemeasurable hm.aestronglyMeasurable).symm.trans h2⟩

/-- Coefficients of the matched estimator after cancellation of the
factor 1+t v. -/
theorem matched_coefficients (v k t l : ℝ) (hr : 0 < v-k^2) (ht : 0 ≤ t)
    (hl : 0 < l) (hk : l*(1+t*(v-k^2)) < k) :
    let r := v-k^2
    let c := (k-l*(1+t*r))/(v-l*k)
    let a := Real.sqrt t * l*r/(v-l*k)
    let e := r/(r+(k-l)^2+t*l^2*r)
    0 < c ∧ 0 < 1-c*l ∧ 0 < e ∧
    1-2*(c+a*Real.sqrt t)*k+(c+a*Real.sqrt t)^2*v+a^2 = (1-c*l)^2*e := by
  intro r c a e
  have hr' : 0 < r := hr
  have hkl : l < k := by nlinarith [mul_nonneg hl.le (mul_nonneg ht hr.le)]
  have hk' : 0 < k := hl.trans hkl
  have hd : 0 < v-l*k := by nlinarith
  have hc : 0 < c := div_pos (sub_pos.mpr hk) hd
  have hu : 0 < r+(k-l)^2+t*l^2*r := by positivity
  have h1 : 1-c*l = (r+(k-l)^2+t*l^2*r)/(v-l*k) := by
    unfold c
    rw [div_mul_eq_mul_div, one_sub_div hd.ne']
    unfold r
    ring
  have h2 : c + a * Real.sqrt t = (k-l)/(v-l*k) := by
    unfold c a
    rw [div_mul_eq_mul_div, ← add_div]
    congr 1
    rw [show Real.sqrt t * l * r * Real.sqrt t = t * l * r by
      calc
        _ = Real.sqrt t ^ 2 * l * r := by ring
        _ = _ := by rw [Real.sq_sqrt ht]]
    ring
  refine ⟨hc, h1.symm ▸ div_pos hu hd, div_pos hr' hu, ?_⟩
  rw [h2,h1]
  unfold e a
  rw [div_pow (Real.sqrt t * l*r), mul_pow (Real.sqrt t * l), mul_pow (Real.sqrt t), Real.sq_sqrt ht]
  have aux (D U : ℝ) (hD : 0 < D) (hU : 0 < U)
      (h : D^2-2*(k-l)*k*D+(k-l)^2*v+t*l^2*r^2 = U*r) :
      1-2*((k-l)/D)*k+((k-l)/D)^2*v+t*l^2*r^2/D^2 = (U/D)^2*(r/U) := by
    field_simp
    linarith only [h]
  apply aux _ _ hd hu
  unfold r
  ring

theorem finite_estimator_forcing [Fintype M] [MeasurableSingletonClass M]
    (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → V) (hT : Measurable T) (t : ℝ) (G : Ω → V) (m : Ω → M)
    (hG : Measurable G) (hm : Measurable m)
    (hind : μ.map (fun x => (G x, m x)) = (μ.map G).prod (μ.map m))
    (hstd : μ.map G = Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    (v k l : ℝ) (hr : 0 < v-k^2) (ht : 0 ≤ t)
    (hl : 0 < l) (hk : l*(1+t*(v-k^2)) < k)
    (hp : Integrable blockPower (μ.map T))
    (hpow : (∫ x, blockPower x ∂μ.map T) = n*v) (hkt : corr μ G T = k)
    (f : M × (V) → V) (hf : Measurable f)
    (hy : Integrable (fun z => blockPower (T z.1 - f (m z.1,z.2)))
      (sampleGainJoint μ T hT t)) :
    let r := v-k^2
    let e := r/(r+(k-l)^2+t*l^2*r)
    Real.log (1+t*v)/2 + Real.log e/2 ≤ messageGainRate (μ.map fun x => (m x,T x)) t →
      l^2 * e ≤ (∫ z, blockPower (T z.1 - f (m z.1,z.2)) ∂sampleGainJoint μ T hT t) / n := by
  intro r e hF
  let c := (k-l*(1+t*r))/(v-l*k)
  let a := Real.sqrt t * l*r/(v-l*k)
  have hv : 0 ≤ v := by nlinarith
  obtain ⟨hc,ha,he,hmatch⟩ := matched_coefficients v k t l hr ht hl hk
  obtain ⟨hi,hval⟩ := predictor_error_moments hn μ T G hT hG hstd hp v k t c a hpow hkt
  have hh : 1-2*(c+a*Real.sqrt t)*k+(c+a*Real.sqrt t)^2*v+a^2 = (1-c*l)^2*e := hmatch
  refine matched_estimator_forces_risk hn μ T hT t G m hG hm hind hstd v hv ht hp hpow
    c l e hc hl ha he hF (fun x => a • x) (by fun_prop) hi ?_ f hf hy
  rw [hval, hh, ← mul_assoc]

/-- Interior derivative comparison at every crossing. The algebraic pivot
is L_t(v) + log(e*)/2; identification with the scalar comparison law is
independent of the arbitrary encoder. -/
theorem message_interior_estimator_comparison [Fintype M] [MeasurableSingletonClass M]
    (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → V) (hT : Measurable T) (t : ℝ) (G : Ω → V) (m : Ω → M)
    (hG : Measurable G) (hm : Measurable m)
    (hind : μ.map (fun x => (G x, m x)) = (μ.map G).prod (μ.map m))
    (hstd : μ.map G = Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    (v k l : ℝ) (hr : 0 < v-k^2) (ht : 0 < t)
    (hl : 0 < l) (hk : l*(1+t*(v-k^2)) < k)
    (hp : Integrable blockPower (μ.map T))
    (hpow : (∫ x, blockPower x ∂μ.map T) = n*v) (hkt : corr μ G T = k) :
    let ν := μ.map fun x => (m x,T x)
    letI : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff (hm.prodMk hT).aemeasurable).mpr inferInstance
    let r := v-k^2
    let e := r/(r+(k-l)^2+t*l^2*r)
    Real.log (1+t*v)/2 + Real.log e/2 ≤ messageGainRate ν t →
      l^2*e ≤ messageGainRisk ν t ∧
      2 * deriv (messageGainRate ν) t ≤ v/(1+t*v) - l^2*e := by
  intro ν
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hm.prodMk hT).aemeasurable).mpr inferInstance
  intro r e hF
  obtain ⟨f,hf,hi,he⟩ := messageGainRisk_attained μ T hT m hm t hp
  have hb := finite_estimator_forcing hn μ T hT t G m hG hm hind hstd
    v k l hr ht.le hl hk hp hpow hkt f hf hi hF
  have hbr : l^2*e ≤ messageGainRisk ν t := hb.trans_eq he
  have hs : ν.snd = μ.map T := by
    unfold ν
    rw [Measure.snd, Measure.map_map measurable_snd (hm.prodMk hT)]
    rfl
  have hp' : Integrable blockPower ν.snd := by rw [hs]; exact hp
  have hpow' : (∫ x, blockPower x ∂ν.snd) = n*v := by rw [hs]; exact hpow
  have hd := (messageGainRate_derivative_bound hI hn ν hp' (by nlinarith : 0 ≤ v) hpow' ht).1
  exact ⟨hbr, hd.trans (sub_le_sub_left hbr _)⟩

open Lean in
run_cmd do
  for decl in #[``message_interior_estimator_comparison, ``finite_estimator_forcing, ``predictor_error_moments, ``estimator_young, ``estimator_young_integral, ``matched_estimator_forces_risk] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
