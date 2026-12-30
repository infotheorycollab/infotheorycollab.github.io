import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.Thm1Laws
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.FanoGenie
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.Opt

/-!
# The operational converse of Theorem 1

For every code for the `K`-receiver channel with statistically equivalent states and equal noise
variances, the genie construction of the paper gives (in nats)

`∑ₖ I(M; Yₖⁿ) ≤ (K-1)·n·c(s_B, v) + n·c(s_A, v) + K·nP/(2v)`, with `c(s, v) = ½(ln(v/s) + s/v - 1)`,

`v = T + d_q`, `s_B = q + N(1-ρ)`, `s_A = N(1 + (K-1)ρ)`, and the right side equals
`nK·ln 2·Φ_K(q, ρ)` (`code_info_bound`, `phi_identity`). With Fano's inequality this gives
`R ≤ Φ_K(q, ρ)` for every achievable rate (`rate_le_PhiK`), hence `R ≤ F_K(d_K)`
(`thm1_converse`) by the saddle point of Lemma 2.

The latent space is `Ω' = ((M × Θ) × (G × W)) × (E_r × E_0)`, where the genie
`G = (A, L)` holds the basis coordinate of the state along `𝟙/√K` and the revealed part `L` of the
other coordinates, `W` the hidden part, and `(E_0, E_r)` the noise in the basis coordinates.
-/

open MeasureTheory ProbabilityTheory Filter Topology InformationTheory
open scoped ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.MimoIcConstantDof (vectorGaussian)
open InfoTheory.PaperProofs.DirtyPaperWiretapCapacity (blockMutualInformation
  blockInformationBits blockError)

variable {K' n : ℕ} (b : OrthonormalBasis (Fin (K' + 1)) ℝ (EuclideanSpace ℝ (Fin (K' + 1))))

theorem measurable_cons2 : Measurable (fun p : (Fin n → ℝ) × (Fin K' → Fin n → ℝ) =>
    (Fin.cons p.1 p.2 : Fin (K' + 1) → Fin n → ℝ)) := by
  refine measurable_pi_iff.mpr (fun j => ?_)
  refine Fin.cases ?_ (fun j' => ?_) j
  · simp only [Fin.cons_zero]; exact measurable_fst
  · simp only [Fin.cons_succ]; exact (measurable_pi_apply j').comp measurable_snd

/-- The state built from the genie and the hidden part. -/
def Sfun (p : ((Fin n → ℝ) × (Fin K' → Fin n → ℝ)) × (Fin K' → Fin n → ℝ)) :
    Fin (K' + 1) → Fin n → ℝ :=
  Tinv b (Fin.cons p.1.1 (p.1.2 + p.2))

/-- The noise of receiver `k`. -/
def Zfun (k : Fin (K' + 1)) (p : (Fin K' → Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℝ :=
  Tinv b (Fin.cons p.2 p.1) k

/-- The part of receiver `k`'s output that the genie removes. -/
def shiftF (k : Fin (K' + 1)) (g : (Fin n → ℝ) × (Fin K' → Fin n → ℝ)) : Fin n → ℝ :=
  Tinv b (Fin.cons g.1 g.2) k

/-- The latent space. -/
abbrev LatΩ (c : CCCode (K' + 1) n) :=
  ((Fin (c.M + 1) × c.Θ) × (((Fin n → ℝ) × (Fin K' → Fin n → ℝ)) × (Fin K' → Fin n → ℝ))) ×
    ((Fin K' → Fin n → ℝ) × (Fin n → ℝ))

/-- The channel input. -/
def Xfun (c : CCCode (K' + 1) n) (ω : LatΩ c) : Fin n → ℝ :=
  c.enc ω.1.1.1 ω.1.1.2 (Sfun b ω.1.2)

/-- The genie-shifted outputs `V_k = Yₖ − shift_k(G)`. -/
def Vfun (c : CCCode (K' + 1) n) (ω : LatΩ c) : Fin (K' + 1) → Fin n → ℝ :=
  Tinv b (Fin.cons (Real.sqrt (K' + 1) • Xfun b c ω + ω.2.2) (ω.1.2.2 + ω.2.1))

theorem measurable_Sfun : Measurable (Sfun (n := n) b) :=
  (measurable_Tinv b).comp (measurable_cons2.comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd)))

theorem measurable_Zfun (k : Fin (K' + 1)) : Measurable (Zfun (n := n) b k) :=
  (measurable_pi_apply k).comp ((measurable_Tinv b).comp
    (measurable_cons2.comp (measurable_snd.prodMk measurable_fst)))

theorem measurable_shiftF (k : Fin (K' + 1)) : Measurable (shiftF (n := n) b k) :=
  (measurable_pi_apply k).comp ((measurable_Tinv b).comp measurable_cons2)

theorem measurable_Xfun (c : CCCode (K' + 1) n) : Measurable (Xfun b c) :=
  c.enc_meas.comp (measurable_fst.fst.prodMk ((measurable_Sfun b).comp measurable_fst.snd))

theorem measurable_Vfun (c : CCCode (K' + 1) n) : Measurable (Vfun b c) := by
  have h1 : Measurable (fun ω : LatΩ c => Real.sqrt (K' + 1) • Xfun b c ω + ω.2.2) :=
    (Measurable.const_smul (measurable_Xfun b c) (Real.sqrt ((K' : ℝ) + 1))).add
      measurable_snd.snd
  have h2 : Measurable (fun ω : LatΩ c => ω.1.2.2 + ω.2.1) :=
    measurable_fst.snd.snd.add measurable_snd.fst
  exact (measurable_Tinv b).comp (measurable_cons2.comp (h1.prodMk h2))

/-- `Yₖ = X + Sₖ + Zₖ = shiftₖ(G) + Vₖ`. -/
theorem output_split (hb : b 0 = WithLp.toLp 2 (fun _ => 1 / Real.sqrt (K' + 1)))
    (c : CCCode (K' + 1) n) (ω : LatΩ c) (k : Fin (K' + 1)) :
    Xfun b c ω + Sfun b ω.1.2 k + Zfun b k ω.2 = shiftF b k ω.1.2.1 + Vfun b c ω k := by
  have hs : Real.sqrt (K' + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  funext i
  simp only [Sfun, Zfun, shiftF, Vfun, Pi.add_apply, Tinv_cons, Pi.smul_apply, smul_eq_mul,
    onb_first b hb, add_mul, Finset.sum_add_distrib]
  field_simp
  ring

/-- The rotated outputs. -/
theorem rot_Vfun (c : CCCode (K' + 1) n) (ω : LatΩ c) :
    (Tfwd b (Vfun b c ω) 0, fun j' : Fin K' => Tfwd b (Vfun b c ω) j'.succ) =
      (Real.sqrt (K' + 1) • Xfun b c ω + ω.2.2, ω.1.2.2 + ω.2.1) := by
  simp only [Vfun, Tfwd_Tinv, Fin.cons_zero, Fin.cons_succ]
  try rfl

theorem Tinv_rot (V : Fin (K' + 1) → Fin n → ℝ) :
    Tinv b (Fin.cons (Tfwd b V 0) (fun j' : Fin K' => Tfwd b V j'.succ)) = V := by
  have : (Fin.cons (Tfwd b V 0) (fun j' : Fin K' => Tfwd b V j'.succ) :
      Fin (K' + 1) → Fin n → ℝ) = Tfwd b V := Fin.cons_self_tail _
  rw [this, Tinv_Tfwd]

/-- The rotation to the basis coordinates. -/
def RotF (V : Fin (K' + 1) → Fin n → ℝ) : (Fin n → ℝ) × (Fin K' → Fin n → ℝ) :=
  (Tfwd b V 0, fun j' : Fin K' => Tfwd b V j'.succ)

/-- Its inverse. -/
def RinvF (r : (Fin n → ℝ) × (Fin K' → Fin n → ℝ)) : Fin (K' + 1) → Fin n → ℝ :=
  Tinv b (Fin.cons r.1 r.2)

theorem measurable_RotF : Measurable (RotF (n := n) b) :=
  ((measurable_pi_apply 0).comp (measurable_Tfwd b)).prodMk
    (measurable_pi_iff.mpr fun j' => (measurable_pi_apply _).comp (measurable_Tfwd b))

theorem measurable_RinvF : Measurable (RinvF (n := n) b) :=
  (measurable_Tinv b).comp measurable_cons2

theorem RinvF_RotF : RinvF (n := n) b ∘ RotF b = id := by
  funext V; exact Tinv_rot b V

theorem ref_rotF (v : ℝ≥0) :
    (Measure.pi fun _ : Fin (K' + 1) => vectorGaussian (0 : Fin n → ℝ) v).map (RotF b) =
      (vectorGaussian (0 : Fin n → ℝ) v).prod
        (Measure.pi fun _ : Fin K' => vectorGaussian (0 : Fin n → ℝ) v) :=
  ref_rot b v

private theorem isProb_map'' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance

/-- **Per-code bound (nats).** -/
theorem code_info_bound (hb : b 0 = WithLp.toLp 2 (fun _ => 1 / Real.sqrt (K' + 1)))
    (hK' : 1 ≤ K') (c : CCCode (K' + 1) n) {P Q β : ℝ} (hQ : 0 ≤ Q)
    (hβ1 : -1 / (K' : ℝ) ≤ β) (hβ2 : β ≤ 1) (hpow : PowerOK c (eqCov (K' + 1) Q β) P)
    (N' la ll lw ler le0 : ℝ≥0) (ha : (la : ℝ) = Q * (1 + K' * β))
    (hlw : (ll : ℝ) + lw = Q * (1 - β)) (hN : (N' : ℝ) = (le0 + K' * ler) / (K' + 1))
    (hsB : 0 < (lw : ℝ) + ler) (hsA : 0 < (le0 : ℝ)) {v : ℝ} (hv : 0 < v) :
    ∑ k, (blockMutualInformation (errLaw c (eqCov (K' + 1) Q β) (fun _ => N') k)).toReal ≤
      K' * (n * ((1/2 : ℝ) * (Real.log (v / (lw + ler)) + (lw + ler) / v - 1))) +
        (n * ((1/2 : ℝ) * (Real.log (v / le0) + le0 / v - 1)) + (K' + 1) * (n * P) / (2 * v)) := by
  classical
  set Sm := eqCov (K' + 1) Q β
  set μG := (vectorGaussian (0 : Fin n → ℝ) la).prod
    (Measure.pi fun _ : Fin K' => vectorGaussian (0 : Fin n → ℝ) ll) with hμG
  set μW := Measure.pi fun _ : Fin K' => vectorGaussian (0 : Fin n → ℝ) lw with hμW
  set μEr := Measure.pi fun _ : Fin K' => vectorGaussian (0 : Fin n → ℝ) ler with hμEr
  set μE0 := vectorGaussian (0 : Fin n → ℝ) le0 with hμE0
  set Pl := latentLaw (msgLaw c.M) c.θlaw μG μW μEr μE0 with hPl
  set v' := v.toNNReal
  -- the state law
  have hS : (μG.prod μW).map (Sfun b) = stateBlock n Sm := by
    have hadd : (μG.prod μW).map (fun p => (p.1.1, p.1.2 + p.2)) =
        (vectorGaussian (0 : Fin n → ℝ) la).prod
          (Measure.pi fun _ : Fin K' => vectorGaussian (0 : Fin n → ℝ) (ll + lw)) := by
      have hplus : Measurable (fun q : (Fin K' → Fin n → ℝ) × (Fin K' → Fin n → ℝ) =>
          q.1 + q.2) := by fun_prop
      have e : (μG.prod μW).map (fun p => (p.1.1, p.1.2 + p.2)) =
          ((μG.prod μW).map MeasurableEquiv.prodAssoc).map (Prod.map id
            (fun q : (Fin K' → Fin n → ℝ) × (Fin K' → Fin n → ℝ) => q.1 + q.2)) := by
        rw [Measure.map_map (measurable_id.prodMap hplus) (MeasurableEquiv.measurable _)]
        try rfl
      rw [e, hμG, hμW, Measure.prodAssoc_prod,
        ← Measure.map_prod_map _ _ measurable_id hplus, Measure.map_id, pi_vG_add]
    have hh : Measurable (fun p : ((Fin n → ℝ) × (Fin K' → Fin n → ℝ)) ×
        (Fin K' → Fin n → ℝ) => (p.1.1, p.1.2 + p.2)) := by fun_prop
    have e : (μG.prod μW).map (Sfun b) = ((((μG.prod μW).map
        (fun p => (p.1.1, p.1.2 + p.2))).map (fun p : (Fin n → ℝ) × (Fin K' → Fin n → ℝ) =>
          (Fin.cons p.1 p.2 : Fin (K' + 1) → Fin n → ℝ))).map (Tinv b)) := by
      rw [Measure.map_map (measurable_Tinv b) measurable_cons2,
        Measure.map_map ((measurable_Tinv b).comp measurable_cons2) hh]
      try rfl
    rw [e, hadd, cons_law]
    exact state_law b hb hK' hQ hβ1 hβ2 la (ll + lw) ha (by push_cast; exact hlw)
  have hZ : ∀ k, (μEr.prod μE0).map (Zfun b k) = vectorGaussian 0 N' := fun k =>
    noise_law b hb k le0 ler N' hN
  -- the model laws
  have hmodel : ∀ k, errLaw c Sm (fun _ => N') k =
      Pl.map (fun ω => (ω.1.1.1, shiftF b k ω.1.2.1 + Vfun b c ω k)) := by
    intro k
    have hin : (inputLaw c Sm).prod (vectorGaussian 0 N') =
        Pl.map (fun ω => ((ω.1.1, Sfun b ω.1.2), Zfun b k ω.2)) := by
      rw [hPl, latent_map_blocks _ _ _ _ _ _ (measurable_Sfun b) (measurable_Zfun b k), hS,
        hZ k]
      rfl
    have hlm : Measurable (fun ω : LatΩ c => ((ω.1.1, Sfun b ω.1.2), Zfun b k ω.2)) :=
      (measurable_fst.fst.prodMk ((measurable_Sfun b).comp measurable_fst.snd)).prodMk
        ((measurable_Zfun b k).comp measurable_snd)
    unfold errLaw
    rw [hin, Measure.map_map (measurable_errMap c k) hlm]
    congr 1
    funext ω
    exact Prod.ext rfl (output_split b hb c ω k)
  -- independence and marginals on the latent space
  have hmG : Measurable (fun ω : LatΩ c => (ω.1.1.1, ω.1.2.1)) := by fun_prop
  have hV : Measurable (Vfun b c) := measurable_Vfun b c
  -- Step 1: Fano/genie at each receiver
  have hgen : ∀ k, blockMutualInformation (errLaw c Sm (fun _ => N') k) ≤
      klDiv (Pl.map (fun ω => ((ω.1.1.1, ω.1.2.1), Vfun b c ω k)))
        ((Pl.map (fun ω => (ω.1.1.1, ω.1.2.1))).prod (vectorGaussian 0 v')) := by
    intro k
    rw [hmodel k]
    exact genie_information_le Pl (fun ω => ω.1.1.1) (fun ω => ω.1.2.1) (fun ω => Vfun b c ω k)
      (shiftF b k) (by fun_prop) (by fun_prop) ((measurable_pi_apply k).comp hV)
      (measurable_shiftF b k) (latent_indep_mG _ _ _ _ _ _) (vectorGaussian 0 v')
  -- Step 2: superadditivity
  set μV := Pl.map (fun ω => ((ω.1.1.1, ω.1.2.1), Vfun b c ω)) with hμV
  have hμVm : Measurable (fun ω : LatΩ c => ((ω.1.1.1, ω.1.2.1), Vfun b c ω)) := hmG.prodMk hV
  have : IsProbabilityMeasure μV := isProb_map'' Pl hμVm
  have hfst : μV.fst = Pl.map (fun ω => (ω.1.1.1, ω.1.2.1)) := by
    rw [Measure.fst, hμV, Measure.map_map measurable_fst hμVm]; rfl
  have hsup := klDiv_cond_superadd μV (fun _ : Fin (K' + 1) => vectorGaussian (0 : Fin n → ℝ) v')
  have hmarg : ∀ k, μV.map (fun p => (p.1, p.2 k)) =
      Pl.map (fun ω => ((ω.1.1.1, ω.1.2.1), Vfun b c ω k)) := by
    intro k
    have hk : Measurable (fun p : (Fin (c.M + 1) × ((Fin n → ℝ) × (Fin K' → Fin n → ℝ))) ×
        (Fin (K' + 1) → Fin n → ℝ) => (p.1, p.2 k)) := by fun_prop
    rw [hμV, Measure.map_map hk hμVm]
    try rfl
  simp_rw [hmarg, hfst] at hsup
  -- Step 3: rotation
  have hRot : Measurable (RotF (n := n) b) := measurable_RotF b
  have hRinv : Measurable (RinvF (n := n) b) := measurable_RinvF b
  have hRR := RinvF_RotF (n := n) b
  have e1 : μV = (μV.map (Prod.map id (RotF b))).map (Prod.map id (RinvF b)) := by
    rw [Measure.map_map (measurable_id.prodMap hRinv) (measurable_id.prodMap hRot)]
    have : (Prod.map id (RinvF b) ∘ Prod.map id (RotF b) :
        ((Fin (c.M + 1) × ((Fin n → ℝ) × (Fin K' → Fin n → ℝ))) × (Fin (K' + 1) → Fin n → ℝ)) →
          _) = id := by
      funext p
      simp only [Function.comp, Prod.map]
      rw [show RinvF b (RotF b p.2) = p.2 from congrFun hRR p.2]
      rfl
    rw [this, Measure.map_id]
  have e2 : (Pl.map (fun ω => (ω.1.1.1, ω.1.2.1))).prod (Measure.pi fun _ : Fin (K' + 1) => vectorGaussian (0 : Fin n → ℝ) v') =
      ((Pl.map (fun ω => (ω.1.1.1, ω.1.2.1))).prod ((vectorGaussian (0 : Fin n → ℝ) v').prod
        (Measure.pi fun _ : Fin K' => vectorGaussian (0 : Fin n → ℝ) v'))).map (Prod.map id (RinvF b)) := by
    have : IsProbabilityMeasure (Pl.map (fun ω : LatΩ c => (ω.1.1.1, ω.1.2.1))) :=
      isProb_map'' Pl hmG
    rw [← Measure.map_prod_map _ _ measurable_id hRinv, Measure.map_id, ← ref_rotF b v',
      Measure.map_map hRinv hRot, hRR, Measure.map_id]
  have hrot := klDiv_map_le (μV.map (Prod.map id (RotF b)))
    ((Pl.map (fun ω => (ω.1.1.1, ω.1.2.1))).prod ((vectorGaussian (0 : Fin n → ℝ) v').prod
        (Measure.pi fun _ : Fin K' => vectorGaussian (0 : Fin n → ℝ) v'))) (measurable_id.prodMap hRinv)
  rw [← e1, ← e2] at hrot
  -- Step 4: the transformed-output bound
  have hUm : Measurable (fun ω : LatΩ c => (ω.1, ω.2.1)) := by fun_prop
  have hxm : Measurable (fun u : ((Fin (c.M + 1) × c.Θ) ×
      (((Fin n → ℝ) × (Fin K' → Fin n → ℝ)) × (Fin K' → Fin n → ℝ))) × (Fin K' → Fin n → ℝ) =>
      (u.1.1.1, u.1.2.1)) := by fun_prop
  have hbm : Measurable (fun u : ((Fin (c.M + 1) × c.Θ) ×
      (((Fin n → ℝ) × (Fin K' → Fin n → ℝ)) × (Fin K' → Fin n → ℝ))) × (Fin K' → Fin n → ℝ) =>
      u.1.2.2 + u.2) := by fun_prop
  have ham : Measurable (fun u : ((Fin (c.M + 1) × c.Θ) ×
      (((Fin n → ℝ) × (Fin K' → Fin n → ℝ)) × (Fin K' → Fin n → ℝ))) × (Fin K' → Fin n → ℝ) =>
      Real.sqrt (K' + 1) • c.enc u.1.1.1 u.1.1.2 (Sfun b u.1.2)) :=
    Measurable.const_smul (c.enc_meas.comp (measurable_fst.fst.prodMk ((measurable_Sfun b).comp
      measurable_fst.snd))) (Real.sqrt ((K' : ℝ) + 1))
  -- integrability and the power constraint
  have hinput : Pl.map (fun ω => (ω.1.1, Sfun b ω.1.2)) = inputLaw c Sm := by
    rw [hPl, latent_map_input _ _ _ _ _ _ (measurable_Sfun b), hS]; rfl
  have hfm : Measurable (fun p : (Fin (c.M + 1) × c.Θ) × (Fin (K' + 1) → Fin n → ℝ) =>
      ∑ i, (c.enc p.1.1 p.1.2 p.2 i) ^ 2) :=
    Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp c.enc_meas).pow_const 2
  have hinm : Measurable (fun ω : LatΩ c => (ω.1.1, Sfun b ω.1.2)) :=
    measurable_fst.fst.prodMk ((measurable_Sfun b).comp measurable_fst.snd)
  have hXint : Integrable (fun ω : LatΩ c => ∑ i, (Xfun b c ω i) ^ 2) Pl := by
    have h := hpow.1
    rw [← hinput, integrable_map_measure hfm.aestronglyMeasurable hinm.aemeasurable] at h
    exact h
  have hXpow : ∫ ω, ∑ i, (Xfun b c ω i) ^ 2 ∂Pl ≤ n * P := by
    have h := hpow.2
    rw [← hinput, integral_map hinm.aemeasurable hfm.aestronglyMeasurable] at h
    exact h
  have hsq : ∀ ω : LatΩ c, ∑ i, ((Real.sqrt (K' + 1) • Xfun b c ω) i) ^ 2 =
      (K' + 1) * ∑ i, (Xfun b c ω i) ^ 2 := by
    intro ω
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt (by positivity)]
  have hint : Integrable (fun ω : LatΩ c =>
      ∑ i, ((Real.sqrt (K' + 1) • c.enc ω.1.1.1 ω.1.1.2 (Sfun b ω.1.2)) i) ^ 2) Pl := by
    simp_rw [show ∀ ω : LatΩ c, c.enc ω.1.1.1 ω.1.1.2 (Sfun b ω.1.2) = Xfun b c ω from
      fun _ => rfl, hsq]
    exact hXint.const_mul _
  have hElaw : Pl.map (fun ω => ω.2.2) = vectorGaussian 0 (le0 : ℝ).toNNReal := by
    rw [Real.toNNReal_coe, hPl, latent_map_E]
  have htrans := genie_transform_bound Pl (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2)
    (fun u => (u.1.1.1, u.1.2.1)) (fun u => u.1.2.2 + u.2)
    (fun u => Real.sqrt (K' + 1) • c.enc u.1.1.1 u.1.1.2 (Sfun b u.1.2))
    hUm (by fun_prop) hxm hbm ham hsA hv (latent_indep_UE _ _ _ _ _ _) hElaw
    (latent_indep_xb _ _ _ _ _ _ (h := fun p => p.1 + p.2) (by fun_prop))
    (Measure.pi fun _ : Fin K' => vectorGaussian (0 : Fin n → ℝ) v') hint
  have hRotμ : μV.map (Prod.map id (RotF b)) = Pl.map (fun ω => ((ω.1.1.1, ω.1.2.1),
      (Real.sqrt (K' + 1) • c.enc ω.1.1.1 ω.1.1.2 (Sfun b ω.1.2) + ω.2.2, ω.1.2.2 + ω.2.1))) := by
    rw [hμV, Measure.map_map (measurable_id.prodMap hRot) hμVm]
    congr 1
    funext ω
    exact Prod.ext rfl (rot_Vfun b c ω)
  rw [← hRotμ] at htrans
  -- Step 5: the hidden-part term
  have hBlaw : Pl.map (fun ω => ω.1.2.2 + ω.2.1) =
      Measure.pi fun _ : Fin K' => vectorGaussian (0 : Fin n → ℝ) (lw + ler) := by
    have hplus2 : Measurable (fun q : (Fin K' → Fin n → ℝ) × (Fin K' → Fin n → ℝ) =>
        q.1 + q.2) := by fun_prop
    have e : Pl.map (fun ω => ω.1.2.2 + ω.2.1) = (Pl.map (fun ω => (ω.1.2.2, ω.2.1))).map
        (fun q : (Fin K' → Fin n → ℝ) × (Fin K' → Fin n → ℝ) => q.1 + q.2) := by
      rw [Measure.map_map hplus2 (by fun_prop)]
      try rfl
    rw [e, hPl, latent_map_wer, hμW, hμEr, pi_vG_add]
  have hBkl : klDiv (Pl.map (fun ω => ω.1.2.2 + ω.2.1))
      (Measure.pi fun _ : Fin K' => vectorGaussian (0 : Fin n → ℝ) v') =
      ∑ _j : Fin K', ENNReal.ofReal
        (n * ((1/2 : ℝ) * (Real.log (v / (lw + ler)) + (lw + ler) / v - 1))) := by
    rw [hBlaw, klDiv_pi_pi]
    refine Finset.sum_congr rfl fun _ _ => ?_
    have h := klDiv_vectorGaussian_toReal (n := n) (0 : Fin n → ℝ) hsB hv
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_div, add_zero] at h
    rw [← h]
    congr 2
    push_cast
    rw [← NNReal.coe_add, Real.toNNReal_coe]
  -- combine
  set A := n * ((1/2 : ℝ) * (Real.log (v / (lw + ler)) + (lw + ler) / v - 1))
  set B := n * ((1/2 : ℝ) * (Real.log (v / le0) + le0 / v - 1)) +
    (∫ ω, ∑ i, ((Real.sqrt (K' + 1) • c.enc ω.1.1.1 ω.1.1.2 (Sfun b ω.1.2)) i) ^ 2 ∂Pl) /
      (2 * v)
  have hA0 : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (gaussKLconst_nonneg hsB hv)
  have hB0 : 0 ≤ B := by
    apply add_nonneg (mul_nonneg (Nat.cast_nonneg _) (gaussKLconst_nonneg hsA hv))
    apply div_nonneg _ (by positivity)
    exact integral_nonneg fun ω => Finset.sum_nonneg fun i _ => sq_nonneg _
  have htot : ∑ k, blockMutualInformation (errLaw c Sm (fun _ => N') k) ≤
      ∑ _j : Fin K', ENNReal.ofReal A + ENNReal.ofReal B := by
    calc ∑ k, blockMutualInformation (errLaw c Sm (fun _ => N') k)
        ≤ ∑ k, klDiv (Pl.map (fun ω => ((ω.1.1.1, ω.1.2.1), Vfun b c ω k)))
            ((Pl.map (fun ω => (ω.1.1.1, ω.1.2.1))).prod (vectorGaussian 0 v')) :=
          Finset.sum_le_sum fun k _ => hgen k
      _ ≤ klDiv μV ((Pl.map (fun ω => (ω.1.1.1, ω.1.2.1))).prod
            (Measure.pi fun _ : Fin (K' + 1) => vectorGaussian (0 : Fin n → ℝ) v')) := hsup
      _ ≤ klDiv (μV.map (Prod.map id (RotF b))) ((Pl.map (fun ω => (ω.1.1.1, ω.1.2.1))).prod ((vectorGaussian (0 : Fin n → ℝ) v').prod
        (Measure.pi fun _ : Fin K' => vectorGaussian (0 : Fin n → ℝ) v'))) :=
          hrot
      _ ≤ _ := by
          refine htrans.trans ?_
          rw [hBkl]
  have hfin : ∑ _j : Fin K', ENNReal.ofReal A + ENNReal.ofReal B ≠ ∞ := by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top,
      ENNReal.ofReal_ne_top⟩
  have hreal : ∑ k, (blockMutualInformation (errLaw c Sm (fun _ => N') k)).toReal ≤ K' * A + B := by
    rw [← ENNReal.toReal_sum (fun k _ => ne_top_of_le_ne_top hfin
      ((Finset.single_le_sum (fun _ _ => by simp) (Finset.mem_univ k)).trans htot))]
    refine (ENNReal.toReal_mono hfin htot).trans (le_of_eq ?_)
    rw [ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top,
      ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top), ENNReal.toReal_ofReal hB0]
    simp [ENNReal.toReal_ofReal hA0]
  refine hreal.trans ?_
  have hBle : B ≤ n * ((1/2 : ℝ) * (Real.log (v / le0) + le0 / v - 1)) +
      (K' + 1) * (n * P) / (2 * v) := by
    have hI : ∫ ω, ∑ i, ((Real.sqrt (K' + 1) • c.enc ω.1.1.1 ω.1.1.2 (Sfun b ω.1.2)) i) ^ 2 ∂Pl
        ≤ (K' + 1) * (n * P) := by
      simp_rw [show ∀ ω : LatΩ c, c.enc ω.1.1.1 ω.1.1.2 (Sfun b ω.1.2) = Xfun b c ω from
        fun _ => rfl, hsq]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hXpow (by positivity)
    have := div_le_div_of_nonneg_right hI (by positivity : (0 : ℝ) ≤ 2 * v)
    simp only [B]
    linarith
  linarith

/-- The algebra closing the converse: the per-code bound equals `nK·ln 2·Φ_K(q, ρ)`. -/
theorem phi_identity {K' n : ℕ} {P N q ρ : ℝ} (hK' : 1 ≤ K') (hP : 0 < P) (hN : 0 < N)
    (hq : 0 ≤ q) (hρ : 0 ≤ ρ) (hsB : 0 < q + N * (1 - ρ)) :
    let v := P + N + (((K' + 1 : ℕ) : ℝ) - 1) / ((K' + 1 : ℕ) : ℝ) * q
    K' * (n * ((1/2 : ℝ) * (Real.log (v / (q + N * (1 - ρ))) + (q + N * (1 - ρ)) / v - 1))) +
      (n * ((1/2 : ℝ) * (Real.log (v / (N * (1 + K' * ρ))) + (N * (1 + K' * ρ)) / v - 1)) +
        (K' + 1) * (n * P) / (2 * v)) =
      n * (K' + 1) * Real.log 2 * PhiK (K' + 1) P N q ρ := by
  intro v
  have hK1 : (0 : ℝ) < K' + 1 := by positivity
  have hsA : 0 < N * (1 + K' * ρ) := by positivity
  have hv : 0 < v := by
    have : 0 ≤ (((K' + 1 : ℕ) : ℝ) - 1) / ((K' + 1 : ℕ) : ℝ) * q := by
      push_cast; apply mul_nonneg (div_nonneg (by linarith) hK1.le) hq
    show 0 < P + N + (((K' + 1 : ℕ) : ℝ) - 1) / ((K' + 1 : ℕ) : ℝ) * q
    linarith
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hvdef : v = P + N + K' / (K' + 1) * q := by
    show P + N + (((K' + 1 : ℕ) : ℝ) - 1) / ((K' + 1 : ℕ) : ℝ) * q = _
    push_cast; ring
  have hfrac : K' * ((q + N * (1 - ρ)) / v) + (N * (1 + K' * ρ)) / v + (K' + 1) * P / v =
      K' + 1 := by
    rw [hvdef]; field_simp; ring
  rw [Real.log_div hv.ne' hsB.ne', Real.log_div hv.ne' hsA.ne']
  have hL : K' * (n * ((1/2 : ℝ) * (Real.log v - Real.log (q + N * (1 - ρ)) +
      (q + N * (1 - ρ)) / v - 1))) + (n * ((1/2 : ℝ) * (Real.log v - Real.log (N * (1 + K' * ρ)) +
      (N * (1 + K' * ρ)) / v - 1)) + (K' + 1) * (n * P) / (2 * v)) =
      n / 2 * ((K' + 1) * Real.log v - K' * Real.log (q + N * (1 - ρ)) -
        Real.log (N * (1 + K' * ρ))) +
      n / 2 * (K' * ((q + N * (1 - ρ)) / v) + (N * (1 + K' * ρ)) / v + (K' + 1) * P / v -
        (K' + 1)) := by
    ring
  rw [hL, hfrac, sub_self, mul_zero, add_zero]
  unfold PhiK
  simp only [Real.logb]
  have hv' : P + N + (((K' + 1 : ℕ) : ℝ) - 1) / ((K' + 1 : ℕ) : ℝ) * q = v := rfl
  rw [hv']
  push_cast
  field_simp
  ring

/-- `Φ_K(0, 0) = ½ log₂(1 + P/N)`. -/
theorem PhiK_zero_zero {K : ℕ} {P N : ℝ} (hP : 0 < P) (hN : 0 < N) (hK : 1 ≤ K) :
    PhiK K P N 0 0 = 1 / 2 * Real.logb 2 (1 + P / N) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  unfold PhiK
  simp only [mul_zero, add_zero, sub_zero, mul_one]
  rw [show 1 + P / N = (P + N) / N by field_simp; ring,
    Real.logb_div (by positivity) hN.ne']
  field_simp
  ring

/-- **Rate bound from per-code bounds and Fano.** -/
theorem rate_le_of_bounds {K : ℕ} (hK : 0 < K) {R Φ : ℝ} {S : Matrix (Fin K) (Fin K) ℝ}
    {σ2 : Fin K → ℝ≥0} (c : ∀ n, CCCode K n)
    (hsize : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) * R) ≤ (c n).M + 1)
    (hbound : ∀ᶠ n : ℕ in atTop, ∑ k, blockInformationBits (errLaw (c n) S σ2 k) ≤ n * K * Φ)
    (herr : ∀ k, Tendsto (fun n => errProb (c n) S σ2 k) atTop (𝓝 0)) : R ≤ Φ := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hf : Tendsto (fun n : ℕ => R * ∑ k, (1 - errProb (c n) S σ2 k) - K / (n : ℝ)) atTop
      (𝓝 (R * K - 0)) := by
    have h1 : Tendsto (fun n : ℕ => ∑ k, (1 - errProb (c n) S σ2 k)) atTop
        (𝓝 (∑ _k : Fin K, (1 - 0 : ℝ))) :=
      tendsto_finsetSum _ fun k _ => (herr k).const_sub 1
    simp only [sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h1
    exact (h1.const_mul R).sub (tendsto_const_div_atTop_nhds_zero_nat (K : ℝ))
  have hev : ∀ᶠ n : ℕ in atTop, R * ∑ k, (1 - errProb (c n) S σ2 k) - K / (n : ℝ) ≤ K * Φ := by
    filter_upwards [hsize, hbound, eventually_ge_atTop 1] with n hs hb hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hlog : (n : ℝ) * R ≤ log2 ((c n).M + 1) := by
      unfold log2
      rw [le_div_iff₀ (Real.log_pos one_lt_two)]
      have := Real.log_le_log (by positivity) hs
      rwa [Real.log_rpow two_pos] at this
    have hk : ∀ k, (1 - errProb (c n) S σ2 k) * (n * R) - 1 ≤
        blockInformationBits (errLaw (c n) S σ2 k) := by
      intro k
      have hf := fano_receiver (c n) S σ2 k
      have he : 0 ≤ 1 - errProb (c n) S σ2 k := by
        have := DirtyPaperWiretapCapacity.blockError_le_one (errLaw (c n) S σ2 k) ((c n).dec k)
        unfold errProb; linarith
      have := mul_le_mul_of_nonneg_left hlog he
      linarith
    have hsum := (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k).trans hb
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
    have : R * ∑ k, (1 - errProb (c n) S σ2 k) - K / (n : ℝ) =
        ((∑ k, (1 - errProb (c n) S σ2 k)) * (n * R) - K) / n := by
      field_simp
    rw [this, div_le_iff₀ hn']
    nlinarith
  have := le_of_tendsto hf hev
  rw [sub_zero] at this
  nlinarith

/-- **Theorem 1, operational converse.** For the `K`-receiver channel (`K = K' + 1 ≥ 2`)
with equal noise variances `N` and statistically equivalent states `Q[(1-β)I + βJ]`,
every achievable rate is at most `F_K(d_K)`, `d_K = (K-1)/K · Q(1-β)`. -/
theorem thm1_converse {K' : ℕ} (hK' : 1 ≤ K') {P N Q β : ℝ} (hP : 0 < P) (hN : 0 < N)
    (hQ : 0 < Q) (hβ1 : -1 / (K' : ℝ) ≤ β) (hβ2 : β ≤ 1) {R : ℝ}
    (hR : Achievable (K' + 1) P (eqCov (K' + 1) Q β) (fun _ => N.toNNReal) R) :
    R ≤ FK (K' + 1) P N ((((K' + 1 : ℕ) : ℝ) - 1) / ((K' + 1 : ℕ) : ℝ) * (Q * (1 - β))) := by
  obtain ⟨b, hb⟩ := exists_onb_first K'
  obtain ⟨c, hev, herr⟩ := hR
  have hK2 : 2 ≤ K' + 1 := by omega
  have hKr : (1 : ℝ) ≤ K' := by exact_mod_cast hK'
  have hr0 : 0 ≤ Q * (1 - β) := mul_nonneg hQ.le (by linarith)
  -- the converse for a fixed admissible pair `(q, ρ)`
  have key : ∀ q ρ : ℝ, 0 ≤ q → q ≤ Q * (1 - β) → 0 ≤ ρ → ρ ≤ 1 → 0 < q + N * (1 - ρ) →
      R ≤ PhiK (K' + 1) P N q ρ := by
    intro q ρ hq hqr hρ hρ1 hsB
    refine rate_le_of_bounds (by omega) c (hev.mono fun n h => h.2) ?_ herr
    filter_upwards [hev] with n hn
    set v := P + N + (((K' + 1 : ℕ) : ℝ) - 1) / ((K' + 1 : ℕ) : ℝ) * q with hvdef
    have hv : 0 < v := by
      have : 0 ≤ (((K' + 1 : ℕ) : ℝ) - 1) / ((K' + 1 : ℕ) : ℝ) * q := by
        push_cast; apply mul_nonneg (div_nonneg (by linarith) (by positivity)) hq
      linarith
    have hsA : 0 < N * (1 + K' * ρ) := by positivity
    have hcb := code_info_bound b hb hK' (c n) hQ.le hβ1 hβ2 hn.1 N.toNNReal
      (Q * (1 + K' * β)).toNNReal (Q * (1 - β) - q).toNNReal q.toNNReal
      (N * (1 - ρ)).toNNReal (N * (1 + K' * ρ)).toNNReal
      (by rw [Real.coe_toNNReal]; apply mul_nonneg hQ.le
          · rw [div_le_iff₀ (by linarith)] at hβ1; nlinarith)
      (by rw [Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hq]; ring)
      (by rw [Real.coe_toNNReal _ hN.le, Real.coe_toNNReal _ hsA.le,
            Real.coe_toNNReal _ (mul_nonneg hN.le (by linarith))]; field_simp; ring)
      (by rw [Real.coe_toNNReal _ hq, Real.coe_toNNReal _ (mul_nonneg hN.le (by linarith))]
          exact hsB)
      (by rw [Real.coe_toNNReal _ hsA.le]; exact hsA) hv
    rw [Real.coe_toNNReal _ hq, Real.coe_toNNReal _ (mul_nonneg hN.le (by linarith)),
      Real.coe_toNNReal _ hsA.le] at hcb
    have hid := phi_identity (n := n) hK' hP hN hq hρ hsB
    simp only at hid
    rw [← hvdef] at hid
    rw [hid] at hcb
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    unfold blockInformationBits
    rw [← Finset.sum_div, div_le_iff₀ hl2]
    push_cast
    linarith
  rcases eq_or_lt_of_le hr0 with h0 | hpos
  · -- identical states: `q = 0`, `ρ = 0`
    have h := key 0 0 le_rfl hr0 le_rfl zero_le_one (by simpa using hN)
    rw [PhiK_zero_zero hP hN (by omega)] at h
    rw [← h0, mul_zero, FK_zero hK2 hP hN]
    exact h
  · obtain ⟨⟨hq0, hqr⟩, ⟨hρ0, hρ1⟩, heq⟩ := PhiK_saddle hK2 hP hN hpos
    have h := key _ _ hq0.le hqr hρ0.le hρ1 (by
      have : 0 ≤ N * (1 - min 1 (min (Q * (1 - β)) (((K' + 1 : ℕ) : ℝ) * (P + N)) /
        (((K' + 1 : ℕ) : ℝ) * N))) := mul_nonneg hN.le (by linarith)
      linarith)
    rw [heq] at h
    exact h

/-- **Theorem 1 (capacity), given the cited achievability.** -/
theorem thm1_capacity {K' : ℕ} (hK' : 1 ≤ K') {P N Q β : ℝ} (hP : 0 < P) (hN : 0 < N)
    (hQ : 0 < Q) (hβ1 : -1 / (K' : ℝ) ≤ β) (hβ2 : β ≤ 1)
    (hach : ∀ R, 0 ≤ R →
      R < FK (K' + 1) P N ((((K' + 1 : ℕ) : ℝ) - 1) / ((K' + 1 : ℕ) : ℝ) * (Q * (1 - β))) →
      Achievable (K' + 1) P (eqCov (K' + 1) Q β) (fun _ => N.toNNReal) R) :
    C0 (K' + 1) P (eqCov (K' + 1) Q β) (fun _ => N.toNNReal) =
      FK (K' + 1) P N ((((K' + 1 : ℕ) : ℝ) - 1) / ((K' + 1 : ℕ) : ℝ) * (Q * (1 - β))) :=
  C0_eq_of (thm1_converse hK' hP hN hQ hβ1 hβ2 (achievable_zero _ hP.le _ _))
    (fun _ hR => thm1_converse hK' hP hN hQ hβ1 hβ2 hR) hach

open Lean in
run_cmd do
  for decl in #[``code_info_bound, ``phi_identity, ``rate_le_of_bounds, ``thm1_converse,
      ``thm1_capacity] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
