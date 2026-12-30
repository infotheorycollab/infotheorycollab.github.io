import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.MessageChannelChain
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.OperationalConverse

/-! The state-free finite-block converse. -/
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open MeasureTheory ProbabilityTheory
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw
open scoped Classical ENNReal
set_option maxHeartbeats 700000

variable {n : ℕ} {P A B : ℝ} {M Ω : Type*} [MeasurableSpace M] [MeasurableSpace Ω]
  [Fintype M] [MeasurableSingletonClass M]

/-- Theorem 2 for zero state, allowing any joint law of the finite message
and the randomized input. Only separate receiver independence is needed. -/
theorem stateFree_outputInformation_le (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : Ω → M} {X NY NZ : Ω → Fin n → ℝ}
    (hm : Measurable m) (hX : Measurable X) (hNY : Measurable NY) (hNZ : Measurable NZ)
    (hY : (fun ω => (m ω, X ω)) ⟂ᵢ[μ] NY) (hZ : (fun ω => (m ω, X ω)) ⟂ᵢ[μ] NZ)
    (hAY : μ.map NY = heatNoise n A) (hBZ : μ.map NZ = heatNoise n B)
    (hA : 0 < A) (hAB : A < B) (hp : Integrable (fun ω => blockPower (X ω)) μ)
    (hP : (∫ ω, blockPower (X ω) ∂μ) / n ≤ P) :
    ((blockMutualInformation (μ.map (fun ω => (m ω, X ω + NY ω)))).toReal -
      (blockMutualInformation (μ.map (fun ω => (m ω, X ω + NZ ω)))).toReal) / n ≤
      wiretapRate A B P := by
  let J := μ.map (fun ω => (m ω, X ω))
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (hm.prodMk hX).aemeasurable).mpr inferInstance
  have hJ : J.snd = μ.map X := Measure.snd_map_prodMk hm hX
  have hmeas : Measurable (blockPower (n := n)) := by
    unfold blockPower
    fun_prop
  have hpJ : Integrable blockPower J.snd := by
    rw [hJ]
    exact (integrable_map_measure hmeas.aestronglyMeasurable hX.aemeasurable).mpr hp
  let v := (∫ ω, blockPower (X ω) ∂μ) / n
  have hv : 0 ≤ v := div_nonneg
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hpow : (∫ x, blockPower x ∂J.snd) = n*v := by
    rw [hJ, integral_map hX.aemeasurable hmeas.aestronglyMeasurable]
    exact (mul_div_cancel₀ _ (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne').symm
  rw [← noisyMessageLaw_eq_map μ hm hX hNY hY hAY, ← noisyMessageLaw_eq_map μ hm hX hNZ hZ hBZ,
    sub_div]
  apply le_trans _ (wiretapRate_mono hA hAB hv hP)
  rw [wiretapRate_log hA (hA.trans hAB) hv]
  simpa only [one_div, inv_mul_eq_div] using noisyMessage_baseline_gap hI hn J hpJ hv hpow hA hAB

theorem zeroState_ae (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Ω → Fin n → ℝ}
    (hS : Measurable S) (hLaw : μ.map S = heatNoise n 0) : ∀ᵐ ω ∂μ, S ω = 0 := by
  apply ae_of_ae_map (p := fun x => x = 0) hS.aemeasurable
  rw [hLaw]
  change {(0 : Fin n → ℝ)} ∈ MeasureTheory.ae (heatNoise n 0)
  rw [mem_ae_iff, prob_compl_eq_zero_iff (measurableSet_singleton _)]
  simp [heatNoise, gaussianReal_zero_var, Measure.pi_singleton]

theorem GaussianWiretapBlockCode.stateFree_informationGap
    (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    (c : GaussianWiretapBlockCode n P 0 A B) (hn : 0 < n) (hA : 0 < A) (hAB : A < B) :
    c.informationGap ≤ wiretapRate A B P := by
  have hx : Measurable c.signal :=
    c.encode_measurable.comp (c.msg_measurable.prodMk (c.state_measurable.prodMk c.seed_measurable))
  have hf : Measurable (fun p : Fin (c.extraMessages + 1) × (Fin n → ℝ) × c.Seed =>
      (p.1, c.encode p)) := measurable_fst.prodMk c.encode_measurable
  have hs := zeroState_ae c.law.toMeasure c.state_measurable c.state_gaussian
  have hy : c.bobLaw = c.law.toMeasure.map (fun ω => (c.msg ω, c.signal ω + c.noiseY ω)) := by
    unfold GaussianWiretapBlockCode.bobLaw
    apply Measure.map_congr
    filter_upwards [hs] with ω hω
    simp only [hω, add_zero]
  have hz : c.eveLaw = c.law.toMeasure.map (fun ω => (c.msg ω, c.signal ω + c.noiseZ ω)) := by
    unfold GaussianWiretapBlockCode.eveLaw
    apply Measure.map_congr
    filter_upwards [hs] with ω hω
    simp only [hω, add_zero]
  rw [informationGap, hy, hz]
  exact stateFree_outputInformation_le hI hn c.law.toMeasure c.msg_measurable hx
    c.noiseY_measurable c.noiseZ_measurable (c.receiver_indep.comp hf measurable_fst)
    (c.receiver_indep.comp hf measurable_snd) c.noiseY_gaussian c.noiseZ_gaussian
    hA hAB c.square_integrable c.average_power

open Filter
open scoped Topology

/-- The state-free operational equivocation converse, in bits. -/
theorem stateFree_equivocationRate_le (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    (c : ∀ n, GaussianWiretapBlockCode n P 0 A B)
    (R Re : ℝ) (hA : 0 < A) (hAB : A < B)
    (hRate : Tendsto (fun n => (c n).rate) atTop (𝓝 R))
    (herr : Tendsto (fun n => (c n).error) atTop (𝓝 0))
    (hRe : Re ≤ liminf (fun n => (c n).equivocation) atTop) :
    Re ≤ wiretapRate A B P / Real.log 2 := by
  apply equivocationRate_le_of_informationGap c R Re _ hRate herr hRe
  exact (eventually_gt_atTop 0).mono fun n hn => by
    rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
    exact GaussianWiretapBlockCode.stateFree_informationGap hI (c n) hn hA hAB

open Lean in
run_cmd do
  for decl in #[``stateFree_outputInformation_le, ``zeroState_ae,
      ``GaussianWiretapBlockCode.stateFree_informationGap, ``stateFree_equivocationRate_le] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
