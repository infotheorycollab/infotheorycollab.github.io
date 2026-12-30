import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.W2Laws
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.Thm1
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.WeightedAlg

/-!
# The weighted-genie converse (Theorem 2(2)–(3))

Two receivers with equal noise variances `N`, state covariance `cov2 Q₁ Q₂ β`. For a weight
`κ > 0`, a revealed-part variance `0 < q ≤ q_m` and a noise correlation `ρ ∈ (-1, 1]`, every
code satisfies (nats)

`I(M; Y₁ⁿ) + I(M; Y₂ⁿ) ≤ n c(s_Δ, v_Δ) + n c(s_E, v_Σ) + [(1+κ)² nP + (κ-1)² n u_D]/(2 v_Σ)`

with `s_Δ = (1+κ)²q + 2N(1-ρ)`, `s_E = (1+κ)² N(1+ρ)/2`, `u_D = N(1-ρ)/2`, `v_Δ = (1+κ)u`,
`v_Σ = κ(1+κ)u`, `u = (1+κ)(T+κq)/(2κ)`; the right side equals `2n ln 2 · weightedRHS`
(`codeW_info_bound`, `weighted_identity`). With Fano's inequality, `R ≤ weightedRHS P N κ q ρ`
(`thm2_rate_le_core`).

Latent space: `Ω' = ((M × Θ) × ((G₀, L) × W)) × (D × E)`, states
`S₁ = a G₀ + L + W`, `S₂ = (1-κa) G₀ - κ(L + W)`, noises `Z₁ = D + E/(1+κ)`, `Z₂ = -D + E/(1+κ)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology InformationTheory
open scoped ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.MimoIcConstantDof (vectorGaussian)
open InfoTheory.PaperProofs.DirtyPaperWiretapCapacity (blockMutualInformation
  blockInformationBits blockError)

variable {n : ℕ}

/-- The latent space. -/
abbrev LatW (c : CCCode 2 n) :=
  ((Fin (c.M + 1) × c.Θ) × (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ))) ×
    ((Fin n → ℝ) × (Fin n → ℝ))

/-- The two states from `((G₀, L), W)`. -/
def SW (a κ : ℝ) (p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)) : Fin 2 → Fin n → ℝ :=
  ![a • p.1.1 + (p.1.2 + p.2), (1 - κ * a) • p.1.1 - κ • (p.1.2 + p.2)]

/-- The noises from `(D, E)`. -/
def ZW (κ : ℝ) (k : Fin 2) (p : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℝ :=
  (![p.1 + (1 / (1 + κ)) • p.2, -p.1 + (1 / (1 + κ)) • p.2] : Fin 2 → Fin n → ℝ) k

/-- The revealed shift of receiver `k`. -/
def shiftW (a κ : ℝ) (k : Fin 2) (g : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℝ :=
  (![a • g.1 + g.2, (1 - κ * a) • g.1 - κ • g.2] : Fin 2 → Fin n → ℝ) k

/-- The channel input. -/
def XW (a κ : ℝ) (c : CCCode 2 n) (ω : LatW c) : Fin n → ℝ :=
  c.enc ω.1.1.1 ω.1.1.2 (SW a κ ω.1.2)

/-- The genie-shifted outputs. -/
def VW (a κ : ℝ) (c : CCCode 2 n) (ω : LatW c) : Fin 2 → Fin n → ℝ :=
  ![XW a κ c ω + ω.1.2.2 + ZW κ 0 ω.2, XW a κ c ω - κ • ω.1.2.2 + ZW κ 1 ω.2]

theorem measurable_SW (a κ : ℝ) : Measurable (SW (n := n) a κ) := by
  refine measurable_pi_iff.mpr (fun j => ?_)
  fin_cases j
  · exact (show Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
      a • p.1.1 + (p.1.2 + p.2)) by fun_prop)
  · exact (show Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
      (1 - κ * a) • p.1.1 - κ • (p.1.2 + p.2)) by fun_prop)

theorem ZW_eq (κ : ℝ) (k : Fin 2) :
    ZW (n := n) κ k = fun p => (![1, -1] : Fin 2 → ℝ) k • p.1 + (1 / (1 + κ)) • p.2 := by
  funext p
  fin_cases k
  · simp [ZW]
  · simp [ZW]

theorem measurable_ZW (κ : ℝ) (k : Fin 2) : Measurable (ZW (n := n) κ k) := by
  rw [ZW_eq]; fun_prop

theorem measurable_shiftW (a κ : ℝ) (k : Fin 2) : Measurable (shiftW (n := n) a κ k) := by
  fin_cases k
  · exact (show Measurable (fun g : (Fin n → ℝ) × (Fin n → ℝ) => a • g.1 + g.2) by fun_prop)
  · exact (show Measurable (fun g : (Fin n → ℝ) × (Fin n → ℝ) =>
      (1 - κ * a) • g.1 - κ • g.2) by fun_prop)

theorem measurable_XW (a κ : ℝ) (c : CCCode 2 n) : Measurable (XW a κ c) :=
  c.enc_meas.comp (measurable_fst.fst.prodMk ((measurable_SW a κ).comp measurable_fst.snd))

theorem measurable_VW (a κ : ℝ) (c : CCCode 2 n) : Measurable (VW a κ c) := by
  have hX := measurable_XW a κ c
  refine measurable_pi_iff.mpr (fun j => ?_)
  fin_cases j
  · exact (hX.add measurable_fst.snd.snd).add ((measurable_ZW κ 0).comp measurable_snd)
  · exact (hX.sub (measurable_fst.snd.snd.const_smul κ)).add
      ((measurable_ZW κ 1).comp measurable_snd)

/-- `Yₖ = X + Sₖ + Zₖ = shiftₖ(G) + Vₖ`. -/
theorem output_splitW (a κ : ℝ) (c : CCCode 2 n) (ω : LatW c) (k : Fin 2) :
    XW a κ c ω + SW a κ ω.1.2 k + ZW κ k ω.2 = shiftW a κ k ω.1.2.1 + VW a κ c ω k := by
  fin_cases k <;> funext i <;> simp [SW, shiftW, VW] <;> ring

/-- The weighted outputs `(κV₁ + V₂, V₁ - V₂)`. -/
theorem Tw_VW {κ : ℝ} (hκ : 0 < κ) (a : ℝ) (c : CCCode 2 n) (ω : LatW c) :
    Tw κ (VW a κ c ω) =
      ((1 + κ) • XW a κ c ω + (κ - 1) • ω.2.1 + ω.2.2, (1 + κ) • ω.1.2.2 + (2 : ℝ) • ω.2.1) := by
  have h1 : (1 + κ) ≠ 0 := by positivity
  refine Prod.ext ?_ ?_ <;> funext i
  · simp [Tw, VW, ZW]
    field_simp
    ring
  · simp [Tw, VW, ZW] <;> ring

private theorem isProbMapW {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance

/-- **Per-code bound (nats).** -/
theorem codeW_info_bound (c : CCCode 2 n) {P Q1 Q2 β a κ : ℝ} (hκ : 0 < κ)
    (hpow : PowerOK c (cov2 Q1 Q2 β) P)
    (N' σ lL q uD sE u : ℝ≥0)
    (h1 : a ^ 2 * σ + (lL + q) = Q1)
    (h12 : a * (1 - κ * a) * σ - κ * (lL + q) = β * Real.sqrt (Q1 * Q2))
    (h2 : (1 - κ * a) ^ 2 * σ + κ ^ 2 * (lL + q) = Q2)
    (hN : (N' : ℝ) = uD + sE * (1 / (1 + κ)) ^ 2)
    (hsΔ : 0 < (1 + κ) ^ 2 * (q : ℝ) + 4 * uD) (hsE : 0 < (sE : ℝ)) (hu : 0 < (u : ℝ)) :
    ∑ k, (blockMutualInformation (errLaw c (cov2 Q1 Q2 β) (fun _ => N') k)).toReal ≤
      n * ((1/2 : ℝ) * (Real.log ((1 + κ) * u / ((1 + κ) ^ 2 * q + 4 * uD)) +
          ((1 + κ) ^ 2 * q + 4 * uD) / ((1 + κ) * u) - 1)) +
        (n * ((1/2 : ℝ) * (Real.log (κ * (1 + κ) * u / sE) + sE / (κ * (1 + κ) * u) - 1)) +
          ((1 + κ) ^ 2 * (n * P) + (κ - 1) ^ 2 * (n * uD)) / (2 * (κ * (1 + κ) * u))) := by
  classical
  set Sm := cov2 Q1 Q2 β
  set μG := (vectorGaussian (0 : Fin n → ℝ) σ).prod (vectorGaussian (0 : Fin n → ℝ) lL)
    with hμG
  set μW := vectorGaussian (0 : Fin n → ℝ) q with hμW
  set μEr := vectorGaussian (0 : Fin n → ℝ) uD with hμEr
  set μE0 := vectorGaussian (0 : Fin n → ℝ) sE with hμE0
  set Pl := latentLaw (msgLaw c.M) c.θlaw μG μW μEr μE0 with hPl
  have hκ1 : (0 : ℝ) < 1 + κ := by linarith
  -- the state law
  have hS : (μG.prod μW).map (SW a κ) = stateBlock n Sm := by
    have hplus : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) => q.1 + q.2) := by fun_prop
    have hadd : (μG.prod μW).map (fun p => (p.1.1, p.1.2 + p.2)) =
        (vectorGaussian (0 : Fin n → ℝ) σ).prod (vectorGaussian (0 : Fin n → ℝ) (lL + q)) := by
      have e : (μG.prod μW).map (fun p => (p.1.1, p.1.2 + p.2)) =
          ((μG.prod μW).map MeasurableEquiv.prodAssoc).map (Prod.map id
            (fun q : (Fin n → ℝ) × (Fin n → ℝ) => q.1 + q.2)) := by
        rw [Measure.map_map (measurable_id.prodMap hplus) (MeasurableEquiv.measurable _)]
        try rfl
      rw [e, hμG, hμW, Measure.prodAssoc_prod,
        ← Measure.map_prod_map _ _ measurable_id hplus, Measure.map_id, vG_add]
    have hh : Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
        (p.1.1, p.1.2 + p.2)) := by fun_prop
    have hf : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        (![a • p.1 + p.2, (1 - κ * a) • p.1 - κ • p.2] : Fin 2 → Fin n → ℝ)) := by
      refine measurable_pi_iff.mpr (fun j => ?_)
      fin_cases j
      · exact (show Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => a • p.1 + p.2) by fun_prop)
      · exact (show Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
          (1 - κ * a) • p.1 - κ • p.2) by fun_prop)
    have e : (μG.prod μW).map (SW a κ) = ((μG.prod μW).map
        (fun p => (p.1.1, p.1.2 + p.2))).map (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
          (![a • p.1 + p.2, (1 - κ * a) • p.1 - κ • p.2] : Fin 2 → Fin n → ℝ)) := by
      rw [Measure.map_map hf hh]
      try rfl
    rw [e, hadd]
    exact state_law2 σ (lL + q) a κ (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith)
  have hZ : ∀ k, (μEr.prod μE0).map (ZW κ k) = vectorGaussian 0 N' := by
    intro k
    rw [ZW_eq, hμEr, hμE0]
    apply lin2_vG
    rw [hN]
    fin_cases k <;> simp
  -- the model laws
  have hmodel : ∀ k, errLaw c Sm (fun _ => N') k =
      Pl.map (fun ω => (ω.1.1.1, shiftW a κ k ω.1.2.1 + VW a κ c ω k)) := by
    intro k
    have hin : (inputLaw c Sm).prod (vectorGaussian 0 N') =
        Pl.map (fun ω => ((ω.1.1, SW a κ ω.1.2), ZW κ k ω.2)) := by
      rw [hPl, latent_map_blocks _ _ _ _ _ _ (measurable_SW a κ) (measurable_ZW κ k), hS,
        hZ k]
      rfl
    have hlm : Measurable (fun ω : LatW c => ((ω.1.1, SW a κ ω.1.2), ZW κ k ω.2)) :=
      (measurable_fst.fst.prodMk ((measurable_SW a κ).comp measurable_fst.snd)).prodMk
        ((measurable_ZW κ k).comp measurable_snd)
    unfold errLaw
    rw [hin, Measure.map_map (measurable_errMap c k) hlm]
    congr 1
    funext ω
    exact Prod.ext rfl (output_splitW a κ c ω k)
  have hmG : Measurable (fun ω : LatW c => (ω.1.1.1, ω.1.2.1)) := by fun_prop
  have hV : Measurable (VW a κ c) := measurable_VW a κ c
  -- references
  set Qr : Fin 2 → Measure (Fin n → ℝ) :=
    ![vectorGaussian (0 : Fin n → ℝ) u, vectorGaussian 0 (κ.toNNReal * u)] with hQr
  have hQrp : ∀ k, IsProbabilityMeasure (Qr k) := by
    intro k; fin_cases k
    · simpa [hQr] using (inferInstance : IsProbabilityMeasure (vectorGaussian (0 : Fin n → ℝ) u))
    · simpa [hQr] using (inferInstance :
        IsProbabilityMeasure (vectorGaussian (0 : Fin n → ℝ) (κ.toNNReal * u)))
  -- Step 1: Fano/genie at each receiver
  have hgen : ∀ k, blockMutualInformation (errLaw c Sm (fun _ => N') k) ≤
      klDiv (Pl.map (fun ω => ((ω.1.1.1, ω.1.2.1), VW a κ c ω k)))
        ((Pl.map (fun ω => (ω.1.1.1, ω.1.2.1))).prod (Qr k)) := by
    intro k
    rw [hmodel k]
    exact genie_information_le Pl (fun ω => ω.1.1.1) (fun ω => ω.1.2.1)
      (fun ω => VW a κ c ω k) (shiftW a κ k) (by fun_prop) (by fun_prop)
      ((measurable_pi_apply k).comp hV) (measurable_shiftW a κ k)
      (latent_indep_mG _ _ _ _ _ _) (Qr k)
  -- Step 2: superadditivity
  set μV := Pl.map (fun ω => ((ω.1.1.1, ω.1.2.1), VW a κ c ω)) with hμV
  have hμVm : Measurable (fun ω : LatW c => ((ω.1.1.1, ω.1.2.1), VW a κ c ω)) :=
    hmG.prodMk hV
  have : IsProbabilityMeasure μV := isProbMapW Pl hμVm
  have hfst : μV.fst = Pl.map (fun ω => (ω.1.1.1, ω.1.2.1)) := by
    rw [Measure.fst, hμV, Measure.map_map measurable_fst hμVm]; rfl
  have hsup := klDiv_cond_superadd μV Qr
  have hmarg : ∀ k, μV.map (fun p => (p.1, p.2 k)) =
      Pl.map (fun ω => ((ω.1.1.1, ω.1.2.1), VW a κ c ω k)) := by
    intro k
    have hk : Measurable (fun p : (Fin (c.M + 1) × ((Fin n → ℝ) × (Fin n → ℝ))) ×
        (Fin 2 → Fin n → ℝ) => (p.1, p.2 k)) := by fun_prop
    rw [hμV, Measure.map_map hk hμVm]
    try rfl
  simp_rw [hmarg, hfst] at hsup
  -- Step 3: the weighted linear map
  set w0 : ℝ≥0 := (κ * (1 + κ)).toNNReal * u with hw0
  set w1 : ℝ≥0 := (1 + κ).toNNReal * u with hw1
  have hTw : Measurable (Tw (n := n) κ) := measurable_Tw κ
  have hTwinv : Measurable (Twinv (n := n) κ) := measurable_Twinv κ
  have hTT := Twinv_Tw (n := n) hκ
  have e1 : μV = (μV.map (Prod.map id (Tw κ))).map (Prod.map id (Twinv κ)) := by
    rw [Measure.map_map (measurable_id.prodMap hTwinv) (measurable_id.prodMap hTw)]
    have : (Prod.map id (Twinv κ) ∘ Prod.map id (Tw κ) :
        ((Fin (c.M + 1) × ((Fin n → ℝ) × (Fin n → ℝ))) × (Fin 2 → Fin n → ℝ)) → _) = id := by
      funext p
      simp only [Function.comp, Prod.map]
      rw [show Twinv κ (Tw κ p.2) = p.2 from congrFun hTT p.2]
      rfl
    rw [this, Measure.map_id]
  have e2 : (Pl.map (fun ω => (ω.1.1.1, ω.1.2.1))).prod (Measure.pi Qr) =
      ((Pl.map (fun ω => (ω.1.1.1, ω.1.2.1))).prod ((vectorGaussian (0 : Fin n → ℝ) w0).prod
        (vectorGaussian (0 : Fin n → ℝ) w1))).map (Prod.map id (Twinv κ)) := by
    have : IsProbabilityMeasure (Pl.map (fun ω : LatW c => (ω.1.1.1, ω.1.2.1))) :=
      isProbMapW Pl hmG
    rw [hQr, ← Measure.map_prod_map _ _ measurable_id hTwinv, Measure.map_id, hw0, hw1,
      ← refW_law hκ u, Measure.map_map hTwinv hTw, hTT, Measure.map_id]
  have hrot := klDiv_map_le (μV.map (Prod.map id (Tw κ)))
    ((Pl.map (fun ω => (ω.1.1.1, ω.1.2.1))).prod ((vectorGaussian (0 : Fin n → ℝ) w0).prod
        (vectorGaussian (0 : Fin n → ℝ) w1))) (measurable_id.prodMap hTwinv)
  rw [← e1, ← e2] at hrot
  -- Step 4: the transformed-output bound
  set vS : ℝ := κ * (1 + κ) * u with hvS
  have hvS0 : 0 < vS := by positivity
  have hw0' : w0 = vS.toNNReal := by
    apply NNReal.eq
    rw [hw0, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hvS0.le]
  have hUm : Measurable (fun ω : LatW c => (ω.1, ω.2.1)) := by fun_prop
  have hxm : Measurable (fun u : ((Fin (c.M + 1) × c.Θ) ×
      (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ))) × (Fin n → ℝ) =>
      (u.1.1.1, u.1.2.1)) := by fun_prop
  have hbm : Measurable (fun u : ((Fin (c.M + 1) × c.Θ) ×
      (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ))) × (Fin n → ℝ) =>
      (1 + κ) • u.1.2.2 + (2 : ℝ) • u.2) := by fun_prop
  have hXm : Measurable (fun u1 : (Fin (c.M + 1) × c.Θ) ×
      (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)) =>
      c.enc u1.1.1 u1.1.2 (SW a κ u1.2)) :=
    c.enc_meas.comp (measurable_fst.prodMk ((measurable_SW a κ).comp measurable_snd))
  have ham : Measurable (fun u : ((Fin (c.M + 1) × c.Θ) ×
      (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ))) × (Fin n → ℝ) =>
      (1 + κ) • c.enc u.1.1.1 u.1.1.2 (SW a κ u.1.2) + (κ - 1) • u.2) :=
    (Measurable.const_smul (hXm.comp measurable_fst) (1 + κ)).add
      (Measurable.const_smul measurable_snd (κ - 1))
  -- the input law and the power constraint on the `U`-marginal
  set A := (msgLaw c.M).prod c.θlaw |>.prod (μG.prod μW) with hA
  have hAin : A.map (fun u1 => (u1.1, SW a κ u1.2)) = inputLaw c Sm := by
    have : (fun u1 : (Fin (c.M + 1) × c.Θ) × (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)) =>
        (u1.1, SW a κ u1.2)) = Prod.map id (SW a κ) := rfl
    rw [this, hA, ← Measure.map_prod_map _ _ measurable_id (measurable_SW a κ), Measure.map_id,
      hS]
    rfl
  have hfm : Measurable (fun p : (Fin (c.M + 1) × c.Θ) × (Fin 2 → Fin n → ℝ) =>
      ∑ i, (c.enc p.1.1 p.1.2 p.2 i) ^ 2) :=
    Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp c.enc_meas).pow_const 2
  have hinm : Measurable (fun u1 : (Fin (c.M + 1) × c.Θ) ×
      (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)) => (u1.1, SW a κ u1.2)) :=
    measurable_fst.prodMk ((measurable_SW a κ).comp measurable_snd)
  have hXint : Integrable (fun u1 => ∑ i, (c.enc u1.1.1 u1.1.2 (SW a κ u1.2) i) ^ 2) A := by
    have h := hpow.1
    rw [← hAin, integrable_map_measure hfm.aestronglyMeasurable hinm.aemeasurable] at h
    exact h
  have hXpow : ∫ u1, ∑ i, (c.enc u1.1.1 u1.1.2 (SW a κ u1.2) i) ^ 2 ∂A ≤ n * P := by
    have h := hpow.2
    rw [← hAin, integral_map hinm.aemeasurable hfm.aestronglyMeasurable] at h
    exact h
  have hFm : Measurable (fun u1 : (Fin (c.M + 1) × c.Θ) ×
      (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)) =>
      (1 + κ) • c.enc u1.1.1 u1.1.2 (SW a κ u1.2)) := Measurable.const_smul hXm (1 + κ)
  have hsqF : ∀ u1 : (Fin (c.M + 1) × c.Θ) × (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)),
      ∑ i, ((1 + κ) • c.enc u1.1.1 u1.1.2 (SW a κ u1.2)) i ^ 2 =
        (1 + κ) ^ 2 * ∑ i, (c.enc u1.1.1 u1.1.2 (SW a κ u1.2) i) ^ 2 := by
    intro u1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  have hFint : Integrable (fun u1 => ∑ i,
      ((1 + κ) • c.enc u1.1.1 u1.1.2 (SW a κ u1.2)) i ^ 2) A := by
    simp_rw [hsqF]; exact hXint.const_mul _
  have hmom := integral_sq_add_gauss A _ hFm hFint (κ - 1) uD
  have hlawU : Pl.map (fun ω => (ω.1, ω.2.1)) = A.prod μEr := by
    rw [hPl, latent_map_U]
  have hgm : Measurable (fun p : ((Fin (c.M + 1) × c.Θ) ×
      (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ))) × (Fin n → ℝ) =>
      ∑ i, (((1 + κ) • c.enc p.1.1.1 p.1.1.2 (SW a κ p.1.2)) i + (κ - 1) * p.2 i) ^ 2) :=
    Finset.measurable_sum _ fun i _ => ((((measurable_pi_apply i).comp
      (hFm.comp measurable_fst)).add (measurable_const.mul
        ((measurable_pi_apply i).comp measurable_snd))).pow_const 2)
  have hsqa : ∀ ω : LatW c,
      ∑ i, (((1 + κ) • c.enc ω.1.1.1 ω.1.1.2 (SW a κ ω.1.2) + (κ - 1) • ω.2.1) i) ^ 2 =
        (fun p : ((Fin (c.M + 1) × c.Θ) ×
          (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ))) × (Fin n → ℝ) =>
          ∑ i, (((1 + κ) • c.enc p.1.1.1 p.1.1.2 (SW a κ p.1.2)) i + (κ - 1) * p.2 i) ^ 2)
          (ω.1, ω.2.1) := by
    intro ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hint : Integrable (fun ω : LatW c =>
      ∑ i, (((1 + κ) • c.enc ω.1.1.1 ω.1.1.2 (SW a κ ω.1.2) + (κ - 1) • ω.2.1) i) ^ 2) Pl := by
    have h := hmom.1
    rw [← hlawU, integrable_map_measure hgm.aestronglyMeasurable hUm.aemeasurable] at h
    exact h.congr (Eventually.of_forall fun ω => (hsqa ω).symm)
  have hIa : ∫ ω, ∑ i, (((1 + κ) • c.enc ω.1.1.1 ω.1.1.2 (SW a κ ω.1.2) +
      (κ - 1) • ω.2.1) i) ^ 2 ∂Pl ≤ (1 + κ) ^ 2 * (n * P) + (κ - 1) ^ 2 * (n * uD) := by
    have hmap := integral_map (μ := Pl) hUm.aemeasurable hgm.aestronglyMeasurable
    rw [hlawU, hmom.2] at hmap
    have hcongr := integral_congr_ae (μ := Pl) (Eventually.of_forall fun ω => (hsqa ω).symm)
    have hF2 : ∫ u1, ∑ i, ((1 + κ) • c.enc u1.1.1 u1.1.2 (SW a κ u1.2)) i ^ 2 ∂A =
        (1 + κ) ^ 2 * ∫ u1, ∑ i, (c.enc u1.1.1 u1.1.2 (SW a κ u1.2) i) ^ 2 ∂A := by
      simp_rw [hsqF]; rw [integral_const_mul]
    have := mul_le_mul_of_nonneg_left hXpow (sq_nonneg (1 + κ))
    have hfin : ∫ ω, ∑ i, (((1 + κ) • c.enc ω.1.1.1 ω.1.1.2 (SW a κ ω.1.2) +
        (κ - 1) • ω.2.1) i) ^ 2 ∂Pl =
        (1 + κ) ^ 2 * ∫ u1, ∑ i, (c.enc u1.1.1 u1.1.2 (SW a κ u1.2) i) ^ 2 ∂A +
          (κ - 1) ^ 2 * (n * uD) := by
      rw [← hF2, hmap]
      exact hcongr.symm
    rw [hfin]
    linarith
  have hElaw : Pl.map (fun ω => ω.2.2) = vectorGaussian 0 (sE : ℝ).toNNReal := by
    rw [Real.toNNReal_coe, hPl, latent_map_E]
  have htrans := genie_transform_bound Pl (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2)
    (fun u => (u.1.1.1, u.1.2.1)) (fun u => (1 + κ) • u.1.2.2 + (2 : ℝ) • u.2)
    (fun u => (1 + κ) • c.enc u.1.1.1 u.1.1.2 (SW a κ u.1.2) + (κ - 1) • u.2)
    hUm (by fun_prop) hxm hbm ham hsE hvS0 (latent_indep_UE _ _ _ _ _ _) hElaw
    (latent_indep_xb _ _ _ _ _ _ (h := fun p => (1 + κ) • p.1 + (2 : ℝ) • p.2) (by fun_prop))
    (vectorGaussian (0 : Fin n → ℝ) w1) hint
  have hTμ : μV.map (Prod.map id (Tw κ)) = Pl.map (fun ω => ((ω.1.1.1, ω.1.2.1),
      ((1 + κ) • c.enc ω.1.1.1 ω.1.1.2 (SW a κ ω.1.2) + (κ - 1) • ω.2.1 + ω.2.2,
        (1 + κ) • ω.1.2.2 + (2 : ℝ) • ω.2.1))) := by
    rw [hμV, Measure.map_map (measurable_id.prodMap hTw) hμVm]
    congr 1
    funext ω
    exact Prod.ext rfl (Tw_VW hκ a c ω)
  rw [← hTμ, ← hw0'] at htrans
  -- Step 5: the difference term
  set sD : ℝ≥0 := ((1 + κ) ^ 2 * (q : ℝ) + 4 * uD).toNNReal with hsD
  have hsD' : (sD : ℝ) = (1 + κ) ^ 2 * q + 4 * uD := Real.coe_toNNReal _ hsΔ.le
  have hBlaw : Pl.map (fun ω => (1 + κ) • ω.1.2.2 + (2 : ℝ) • ω.2.1) =
      vectorGaussian (0 : Fin n → ℝ) sD := by
    have hlin : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
        (1 + κ) • q.1 + (2 : ℝ) • q.2) := by fun_prop
    have e : Pl.map (fun ω => (1 + κ) • ω.1.2.2 + (2 : ℝ) • ω.2.1) =
        (Pl.map (fun ω => (ω.1.2.2, ω.2.1))).map
          (fun q : (Fin n → ℝ) × (Fin n → ℝ) => (1 + κ) • q.1 + (2 : ℝ) • q.2) := by
      rw [Measure.map_map hlin (by fun_prop)]
      try rfl
    rw [e, hPl, latent_map_wer, hμW, hμEr]
    apply lin2_vG
    rw [hsD']; ring
  have hBkl : klDiv (Pl.map (fun ω => (1 + κ) • ω.1.2.2 + (2 : ℝ) • ω.2.1))
      (vectorGaussian (0 : Fin n → ℝ) w1) =
      ENNReal.ofReal (n * ((1/2 : ℝ) * (Real.log ((1 + κ) * u / ((1 + κ) ^ 2 * q + 4 * uD)) +
          ((1 + κ) ^ 2 * q + 4 * uD) / ((1 + κ) * u) - 1))) := by
    have hsDp : 0 < (sD : ℝ) := by rw [hsD']; exact hsΔ
    have hv1 : 0 < (1 + κ) * (u : ℝ) := by positivity
    have h := klDiv_vectorGaussian_toReal (n := n) (0 : Fin n → ℝ) hsDp hv1
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_div, add_zero, Real.toNNReal_coe] at h
    rw [hBlaw, ← hsD', ← h]
    congr 2
    rw [hw1, Real.toNNReal_mul hκ1.le, Real.toNNReal_coe]
  -- combine
  set A1 := n * ((1/2 : ℝ) * (Real.log ((1 + κ) * u / ((1 + κ) ^ 2 * q + 4 * uD)) +
      ((1 + κ) ^ 2 * q + 4 * uD) / ((1 + κ) * u) - 1)) with hA1
  set B1 := n * ((1/2 : ℝ) * (Real.log (vS / sE) + sE / vS - 1)) +
    (∫ ω, ∑ i, (((1 + κ) • c.enc ω.1.1.1 ω.1.1.2 (SW a κ ω.1.2) + (κ - 1) • ω.2.1) i) ^ 2
      ∂Pl) / (2 * vS) with hB1
  have hA0 : 0 ≤ A1 := mul_nonneg (Nat.cast_nonneg _)
    (gaussKLconst_nonneg hsΔ (by positivity))
  have hB0 : 0 ≤ B1 := by
    apply add_nonneg (mul_nonneg (Nat.cast_nonneg _) (gaussKLconst_nonneg hsE hvS0))
    apply div_nonneg _ (by positivity)
    exact integral_nonneg fun ω => Finset.sum_nonneg fun i _ => sq_nonneg _
  have htot : ∑ k, blockMutualInformation (errLaw c Sm (fun _ => N') k) ≤
      ENNReal.ofReal A1 + ENNReal.ofReal B1 := by
    calc ∑ k, blockMutualInformation (errLaw c Sm (fun _ => N') k)
        ≤ ∑ k, klDiv (Pl.map (fun ω => ((ω.1.1.1, ω.1.2.1), VW a κ c ω k)))
            ((Pl.map (fun ω => (ω.1.1.1, ω.1.2.1))).prod (Qr k)) :=
          Finset.sum_le_sum fun k _ => hgen k
      _ ≤ klDiv μV ((Pl.map (fun ω => (ω.1.1.1, ω.1.2.1))).prod (Measure.pi Qr)) := hsup
      _ ≤ klDiv (μV.map (Prod.map id (Tw κ))) ((Pl.map (fun ω => (ω.1.1.1, ω.1.2.1))).prod
            ((vectorGaussian (0 : Fin n → ℝ) w0).prod (vectorGaussian (0 : Fin n → ℝ) w1))) :=
          hrot
      _ ≤ _ := by
          refine htrans.trans ?_
          rw [hBkl]
  have hfin : ENNReal.ofReal A1 + ENNReal.ofReal B1 ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have hreal : ∑ k, (blockMutualInformation (errLaw c Sm (fun _ => N') k)).toReal ≤
      A1 + B1 := by
    rw [← ENNReal.toReal_sum (fun k _ => ne_top_of_le_ne_top hfin
      ((Finset.single_le_sum (fun _ _ => by simp) (Finset.mem_univ k)).trans htot))]
    refine (ENNReal.toReal_mono hfin htot).trans (le_of_eq ?_)
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hA0, ENNReal.toReal_ofReal hB0]
  refine hreal.trans ?_
  have hBle : B1 ≤ n * ((1/2 : ℝ) * (Real.log (κ * (1 + κ) * u / sE) +
      sE / (κ * (1 + κ) * u) - 1)) +
      ((1 + κ) ^ 2 * (n * P) + (κ - 1) ^ 2 * (n * uD)) / (2 * (κ * (1 + κ) * u)) := by
    have := div_le_div_of_nonneg_right hIa (by positivity : (0 : ℝ) ≤ 2 * vS)
    simp only [hB1, hvS] at this ⊢
    linarith
  linarith

/-- The algebra closing the weighted converse: with `u = (1+κ)(T+κq)/(2κ)`, the per-code bound
equals `2n ln 2 · weightedRHS P N κ q ρ`. -/
theorem weighted_identity {P N κ q ρ : ℝ} (hP : 0 < P) (hN : 0 < N) (hκ : 0 < κ) (hq : 0 < q)
    (hρ1 : -1 < ρ) (hρ2 : ρ ≤ 1) (n : ℕ) :
    let u := (1 + κ) * (P + N + κ * q) / (2 * κ)
    let uD := N * (1 - ρ) / 2
    let sE := (1 + κ) ^ 2 * N * (1 + ρ) / 2
    n * ((1/2 : ℝ) * (Real.log ((1 + κ) * u / ((1 + κ) ^ 2 * q + 4 * uD)) +
          ((1 + κ) ^ 2 * q + 4 * uD) / ((1 + κ) * u) - 1)) +
        (n * ((1/2 : ℝ) * (Real.log (κ * (1 + κ) * u / sE) + sE / (κ * (1 + κ) * u) - 1)) +
          ((1 + κ) ^ 2 * (n * P) + (κ - 1) ^ 2 * (n * uD)) / (2 * (κ * (1 + κ) * u))) =
      n * 2 * Real.log 2 * weightedRHS P N κ q ρ := by
  intro u uD sE
  have hκ1 : 0 < 1 + κ := by linarith
  have hT : 0 < P + N + κ * q := by positivity
  have hu : 0 < u := by simp only [u]; positivity
  have hsD : 0 < (1 + κ) ^ 2 * q + 4 * uD := by
    have : 0 ≤ uD := by simp only [uD]; nlinarith
    positivity
  have hsE : 0 < sE := by
    have : 0 < 1 + ρ := by linarith
    simp only [sE]; positivity
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  -- the linear terms cancel
  have hlin : ((1 + κ) ^ 2 * q + 4 * uD) / ((1 + κ) * u) + sE / (κ * (1 + κ) * u) +
      ((1 + κ) ^ 2 * P + (κ - 1) ^ 2 * uD) / (κ * (1 + κ) * u) = 2 := by
    simp only [u, uD, sE]
    field_simp
    ring
  have hD : Dfun N κ q ρ = ((1 + κ) ^ 2 * q + 4 * uD) * (N * (1 + ρ) / 2) := by
    simp only [Dfun, uD]; ring
  have hρ' : 0 < 1 + ρ := by linarith
  have hρ'' : 1 + ρ ≠ 0 := hρ'.ne'
  have hDpos : 0 < Dfun N κ q ρ := by rw [hD]; positivity
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hκ1' : 1 + κ ≠ 0 := hκ1.ne'
  have hT' : P + N + κ * q ≠ 0 := hT.ne' 
  have hlog : Real.log ((1 + κ) * u / ((1 + κ) ^ 2 * q + 4 * uD)) +
      Real.log (κ * (1 + κ) * u / sE) =
      Real.log ((1 + κ) ^ 2 * (P + N + κ * q) ^ 2 / (4 * κ * Dfun N κ q ρ)) := by
    rw [← Real.log_mul (by positivity) (by positivity), hD]
    congr 1
    simp only [u, sE]
    field_simp
    ring
  unfold weightedRHS
  simp only [Real.logb]
  rw [← hlog]
  have hL : n * ((1/2 : ℝ) * (Real.log ((1 + κ) * u / ((1 + κ) ^ 2 * q + 4 * uD)) +
          ((1 + κ) ^ 2 * q + 4 * uD) / ((1 + κ) * u) - 1)) +
        (n * ((1/2 : ℝ) * (Real.log (κ * (1 + κ) * u / sE) + sE / (κ * (1 + κ) * u) - 1)) +
          ((1 + κ) ^ 2 * (n * P) + (κ - 1) ^ 2 * (n * uD)) / (2 * (κ * (1 + κ) * u))) =
      n / 2 * (Real.log ((1 + κ) * u / ((1 + κ) ^ 2 * q + 4 * uD)) +
        Real.log (κ * (1 + κ) * u / sE)) +
      n / 2 * (((1 + κ) ^ 2 * q + 4 * uD) / ((1 + κ) * u) + sE / (κ * (1 + κ) * u) +
        ((1 + κ) ^ 2 * P + (κ - 1) ^ 2 * uD) / (κ * (1 + κ) * u) - 2) := by
    have hu' : u ≠ 0 := hu.ne'
    have hx : ((1 + κ) ^ 2 * (n * P) + (κ - 1) ^ 2 * (n * uD)) / (2 * (κ * (1 + κ) * u)) =
        n / 2 * (((1 + κ) ^ 2 * P + (κ - 1) ^ 2 * uD) / (κ * (1 + κ) * u)) := by
      field_simp
    rw [hx]
    ring
  rw [hL, hlin, sub_self, mul_zero, add_zero]
  field_simp
  ring

/-- **Weighted-genie converse, parametric form.** If `(σ_G², a, q_m)` realize the state
covariance as in equation (state-realization), then every achievable rate is at most
`weightedRHS P N κ q ρ` for all `0 < q ≤ q_m` and `ρ ∈ (-1, 1]`. -/
theorem thm2_rate_le_core {P N Q1 Q2 β a κ σ qm q ρ : ℝ} (hP : 0 < P) (hN : 0 < N)
    (hκ : 0 < κ) (hσ : 0 ≤ σ) (hq : 0 < q) (hqm : q ≤ qm) (hρ1 : -1 < ρ) (hρ2 : ρ ≤ 1)
    (h1 : a ^ 2 * σ + qm = Q1) (h12 : a * (1 - κ * a) * σ - κ * qm = β * Real.sqrt (Q1 * Q2))
    (h2 : (1 - κ * a) ^ 2 * σ + κ ^ 2 * qm = Q2) {R : ℝ}
    (hR : Achievable 2 P (cov2 Q1 Q2 β) (fun _ => N.toNNReal) R) :
    R ≤ weightedRHS P N κ q ρ := by
  obtain ⟨c, hev, herr⟩ := hR
  have hκ1 : 0 < 1 + κ := by linarith
  refine rate_le_of_bounds (by norm_num) c (hev.mono fun n h => h.2) ?_ herr
  filter_upwards [hev] with n hn
  set u := (1 + κ) * (P + N + κ * q) / (2 * κ) with hu
  set uD := N * (1 - ρ) / 2 with huD
  set sE := (1 + κ) ^ 2 * N * (1 + ρ) / 2 with hsE
  have hu0 : 0 < u := by positivity
  have huD0 : 0 ≤ uD := by rw [huD]; nlinarith
  have hsE0 : 0 < sE := by have : 0 < 1 + ρ := by linarith
                           rw [hsE]; positivity
  have hcb := codeW_info_bound (c n) (a := a) hκ hn.1 N.toNNReal σ.toNNReal (qm - q).toNNReal
    q.toNNReal uD.toNNReal sE.toNNReal u.toNNReal
    (by rw [Real.coe_toNNReal _ hσ, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hq.le]
        linarith)
    (by rw [Real.coe_toNNReal _ hσ, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hq.le]
        linarith)
    (by rw [Real.coe_toNNReal _ hσ, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hq.le]
        linarith)
    (by rw [Real.coe_toNNReal _ hN.le, Real.coe_toNNReal _ huD0, Real.coe_toNNReal _ hsE0.le,
          huD, hsE]; field_simp; ring)
    (by rw [Real.coe_toNNReal _ hq.le, Real.coe_toNNReal _ huD0]; positivity)
    (by rw [Real.coe_toNNReal _ hsE0.le]; exact hsE0)
    (by rw [Real.coe_toNNReal _ hu0.le]; exact hu0)
  rw [Real.coe_toNNReal _ hq.le, Real.coe_toNNReal _ huD0, Real.coe_toNNReal _ hsE0.le,
    Real.coe_toNNReal _ hu0.le] at hcb
  have hid := weighted_identity hP hN hκ hq hρ1 hρ2 n
  simp only at hid
  rw [← hu, ← huD, ← hsE] at hid
  rw [hid] at hcb
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold blockInformationBits
  rw [← Finset.sum_div, div_le_iff₀ hl2]
  push_cast
  linarith

/-- `C₀ ≤ F` from a converse for every achievable rate. -/
theorem C0_le_of {K : ℕ} {P : ℝ} (hP : 0 ≤ P) {S : Matrix (Fin K) (Fin K) ℝ}
    {σ2 : Fin K → ℝ≥0} {F : ℝ} (hconv : ∀ R, Achievable K P S σ2 R → R ≤ F) :
    C0 K P S σ2 ≤ F :=
  csSup_le ⟨0, le_rfl, achievable_zero K hP S σ2⟩ fun R hR => hconv R hR.2

/-- **Theorem 2(2), `β ∈ (-1, 1)`:** for every `κ > 0`, `q ∈ (0, q_max(κ)]` and
`ρ ∈ (-1, 1]`, `C₀ ≤ weightedRHS P N κ q ρ`, and hence `C₀ ≤ B(κ, q)`. -/
theorem thm2_weighted {P N Q1 Q2 β κ q : ℝ} (hP : 0 < P) (hN : 0 < N) (h1 : 0 < Q1)
    (h2 : 0 < Q2) (hb1 : -1 < β) (hb2 : β < 1) (hκ : 0 < κ) (hq : 0 < q)
    (hqm : q ≤ qmax Q1 Q2 β κ) :
    (∀ ρ, -1 < ρ → ρ ≤ 1 →
      C0 2 P (cov2 Q1 Q2 β) (fun _ => N.toNNReal) ≤ weightedRHS P N κ q ρ) ∧
    C0 2 P (cov2 Q1 Q2 β) (fun _ => N.toNNReal) ≤ Bfun P N κ q := by
  obtain ⟨hσ, -, i1, i12, i2⟩ := weighted_cov_identities h1 h2 hb1 hb2 hκ
  have hρ : ∀ ρ, -1 < ρ → ρ ≤ 1 →
      C0 2 P (cov2 Q1 Q2 β) (fun _ => N.toNNReal) ≤ weightedRHS P N κ q ρ :=
    fun ρ hρ1 hρ2 => C0_le_of hP.le fun R hR =>
      thm2_rate_le_core hP hN hκ hσ.le hq hqm hρ1 hρ2 i1 i12 i2 hR
  refine ⟨hρ, ?_⟩
  obtain ⟨hr1, hr2⟩ := rhoStar_mem hN hκ hq
  rw [← weightedRHS_rhoStar hP hN hκ hq]
  exact hρ _ (by linarith) hr2

/-- **Theorem 2(2), `β = -1`, `κ = √(Q₂/Q₁)`:** for `q ∈ (0, Q₁]` and `ρ ∈ (-1, 1]`. -/
theorem thm2_weighted_neg_one {P N Q1 Q2 q : ℝ} (hP : 0 < P) (hN : 0 < N) (h1 : 0 < Q1)
    (h2 : 0 < Q2) (hq : 0 < q) (hqm : q ≤ Q1) :
    (∀ ρ, -1 < ρ → ρ ≤ 1 → C0 2 P (cov2 Q1 Q2 (-1)) (fun _ => N.toNNReal) ≤
      weightedRHS P N (kappaStar Q1 Q2) q ρ) ∧
    C0 2 P (cov2 Q1 Q2 (-1)) (fun _ => N.toNNReal) ≤ Bfun P N (kappaStar Q1 Q2) q := by
  have hk := kappaStar_pos h1 h2
  have hk2 : kappaStar Q1 Q2 ^ 2 = Q2 / Q1 := by
    unfold kappaStar; exact Real.sq_sqrt (by positivity)
  have hkQ : kappaStar Q1 Q2 * Q1 = Real.sqrt (Q1 * Q2) := by
    have := kappaStar_qmax_neg_one h1 h2
    rw [this]; unfold gBeta; ring
  have i1 : (0 : ℝ) ^ 2 * 0 + Q1 = Q1 := by ring
  have i12 : 0 * (1 - kappaStar Q1 Q2 * 0) * 0 - kappaStar Q1 Q2 * Q1 =
      (-1) * Real.sqrt (Q1 * Q2) := by rw [hkQ]; ring
  have i2 : (1 - kappaStar Q1 Q2 * 0) ^ 2 * 0 + kappaStar Q1 Q2 ^ 2 * Q1 = Q2 := by
    rw [hk2, div_mul_cancel₀ _ h1.ne']; ring
  have hρ : ∀ ρ, -1 < ρ → ρ ≤ 1 → C0 2 P (cov2 Q1 Q2 (-1)) (fun _ => N.toNNReal) ≤
      weightedRHS P N (kappaStar Q1 Q2) q ρ :=
    fun ρ hρ1 hρ2 => C0_le_of hP.le fun R hR =>
      thm2_rate_le_core hP hN hk le_rfl hq hqm hρ1 hρ2 i1 i12 i2 hR
  refine ⟨hρ, ?_⟩
  obtain ⟨hr1, hr2⟩ := rhoStar_mem hN hk hq
  rw [← weightedRHS_rhoStar hP hN hk hq]
  exact hρ _ (by linarith) hr2

/-- **Theorem 2(3) (geometric-mean bound).** If `g_β ≥ N` then `C₀ ≤ F(g_β)`. -/
theorem thm2_gm {P N Q1 Q2 β : ℝ} (hP : 0 < P) (hN : 0 < N) (h1 : 0 < Q1) (h2 : 0 < Q2)
    (hb1 : -1 ≤ β) (hb2 : β < 1) (hg : N ≤ gBeta Q1 Q2 β) :
    C0 2 P (cov2 Q1 Q2 β) (fun _ => N.toNNReal) ≤ F2 P N (gBeta Q1 Q2 β) := by
  obtain ⟨hq0, hqle, -, hB⟩ := geometric_choice hP hN h1 h2 hb1 hb2 hg
  rw [← hB]
  rcases eq_or_lt_of_le hb1 with hbe | hbl
  · subst hbe
    exact (thm2_weighted_neg_one hP hN h1 h2 hq0 (by linarith)).2
  · have hqm := (kappaStar_qmax h1 h2 hbl hb2).1
    exact (thm2_weighted hP hN h1 h2 hbl hb2 (kappaStar_pos h1 h2) hq0 (by rw [hqm]; exact hqle)).2

open Lean in
run_cmd do
  for decl in #[``codeW_info_bound, ``weighted_identity, ``thm2_rate_le_core, ``C0_le_of,
      ``thm2_weighted, ``thm2_weighted_neg_one, ``thm2_gm] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
