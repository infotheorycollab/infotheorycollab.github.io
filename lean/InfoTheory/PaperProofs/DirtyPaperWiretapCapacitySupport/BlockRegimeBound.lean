import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BlockEndpointCases
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.InteriorEndpoint
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.InfiniteState

/-! The complete scalar finite-block bound across all trade-off regimes. -/

open MeasureTheory ProbabilityTheory Set

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
  [Fintype M] [MeasurableSingletonClass M] [StandardBorelSpace M]
variable {n : ℕ}
local notation "V" => Fin n → ℝ

private theorem phi_zero_of_residual_zero {P Q A B v k : ℝ} (hB : 0 < B)
    (hf : (v,k) ∈ feasible P Q) (hr : v-k^2 = 0) (hw : 0 < tradeoff B (v,k)) :
    phi A B (v,k) = 0 := by
  let w := tradeoff B (v,k)
  have hden : 0 < B-2*w := denominator_pos hB hf
  have hv : 0 ≤ v := hf.1
  have he : v*(B-2*w) - w^2 = (v+B)*(v-k^2) := by
    calc
      _ = v*(B+v) - k^2*(Real.sqrt (v+B))^2 := by unfold w tradeoff; ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]; ring
  have hd : penalty B (v,k) = v := by
    rw [penalty, max_eq_left hw.le]
    apply (div_eq_iff hden.ne').mpr
    change w^2 = v*(B-2*w)
    rw [hr,mul_zero] at he
    linarith
  unfold phi
  split_ifs
  · rw [hd,sub_self]
  · simp [gaussianRate, residual, hr]

/-- The scalar objective optimized over the minimal feasible correlation
bounds the objective for every feasible pair. -/
theorem phi_le_scalarValue {P Q A B : ℝ} (hP : 0 ≤ P) (hQ : 0 < Q)
    (hA : 0 < A) (hAB : A < B) {p : ℝ × ℝ} (hp : p ∈ feasible P Q) :
    phi A B p ≤ scalarValue P Q A B := by
  obtain ⟨v,hv,hm,hfull⟩ := exists_phi_maximizer hP hQ hA hAB
  have he : scalarValue P Q A B = phi A B (v,minCorrelation P Q v) := by
    refine IsGreatest.csSup_eq ⟨⟨v,hv,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm hy
  rw [he]
  exact hfull hp

/-- The exact scalar upper bound on the physical message-information gap
at positive state variance for every finite block and randomized encoder. -/
theorem positiveState_outputInformation_le (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ] {P Q A B : ℝ}
    {m : Ω → M} {S X NY NZ : Ω → V}
    (hm : Measurable m) (hS : Measurable S) (hX : Measurable X)
    (hNY : Measurable NY) (hNZ : Measurable NZ)
    (hGm : S ⟂ᵢ[μ] m)
    (hY : (fun ω => (m ω, X ω + S ω)) ⟂ᵢ[μ] NY)
    (hZ : (fun ω => (m ω, X ω + S ω)) ⟂ᵢ[μ] NZ)
    (hState : μ.map S = RdpFisherWassersteinLaw.heatNoise n Q)
    (hBob : μ.map NY = RdpFisherWassersteinLaw.heatNoise n A)
    (hEve : μ.map NZ = RdpFisherWassersteinLaw.heatNoise n B)
    (hP : 0 ≤ P) (hQ : 0 < Q) (hA : 0 < A) (hAB : A < B)
    (hInt : Integrable (fun ω => blockPower (X ω)) μ)
    (hPower : (∫ ω, blockPower (X ω) ∂μ) / n ≤ P) :
    ((blockMutualInformation (μ.map (fun ω => (m ω, X ω + S ω + NY ω)))).toReal -
      (blockMutualInformation (μ.map (fun ω => (m ω, X ω + S ω + NZ ω)))).toReal) / n ≤
      scalarValue P Q A B := by
  let T := X + S
  let v := (∫ ω, blockPower (T ω) ∂μ) / n
  let D := fun ω i => (Real.sqrt Q)⁻¹ * S ω i
  let k := |corr μ D T|
  let σ : ℝ := if 0 ≤ corr μ D T then 1 else -1
  let G := fun ω i => σ * D ω i
  have hrMom := block_moments (μ := μ) hn hP hQ hS hState hGm hX hInt hPower
  dsimp only at hrMom
  obtain ⟨hi,hG,hInd,hcorr,hsign,hfeas,_,_,_⟩ := hrMom
  change μ.map G = RdpFisherWassersteinLaw.heatNoise n 1 at hG
  change G ⟂ᵢ[μ] m at hInd
  change corr μ G T = σ * corr μ D T at hcorr
  change σ * corr μ D T = k at hsign
  change (v,k) ∈ feasible P Q at hfeas
  have hkt := hcorr.trans hsign
  have hT : Measurable T := hX.add hS
  have hGs : Measurable G := by unfold G D; fun_prop
  have hstd : μ.map G = Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
    simpa [RdpFisherWassersteinLaw.heatNoise] using hG
  have hGM := hInd.map_prod_eq_prod_map_map hGs.aemeasurable hm.aemeasurable
  have hMG := hInd.symm.map_prod_eq_prod_map_map hm.aemeasurable hGs.aemeasurable
  have hpowMeas : Measurable (blockPower (n := n)) := by unfold blockPower; fun_prop
  have hpT : Integrable blockPower (μ.map T) :=
    (integrable_map_measure hpowMeas.aestronglyMeasurable hT.aemeasurable).mpr hi
  have hkT : (∫ x, blockPower x ∂μ.map T) = n*v := by
    rw [integral_map hT.aemeasurable hpowMeas.aestronglyMeasurable]
    dsimp only [v]
    rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']
  let J := μ.map (fun ω => (m ω,T ω))
  have hJ : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (hm.prodMk hT).aemeasurable).mpr inferInstance
  have hJp : J.snd = μ.map T := Measure.snd_map_prodMk hm hT
  have hB := hA.trans hAB
  have hGap : messageGainRate J (1/A) - messageGainRate J (1/B) ≤ phi A B (v,k) := by
    by_cases hw : tradeoff B (v,k) ≤ 0
    · have h := message_endpoint_nonpositive_tradeoff hI hn J (by rw [hJp]; exact hpT)
        hA hAB hfeas.1 (by rw [hJp]; exact hkT) hw
      simpa only [one_div] using h
    · by_cases hge : A ≤ tradeoff B (v,k)
      · have h := message_endpoint_genie_limited hn μ T hT G m hGs hm hMG hstd hpT
          hA hAB hkT hkt hfeas hge
        simpa only [one_div] using h
      · have hr : 0 ≤ v-k^2 := residual_nonneg hfeas
        rcases hr.eq_or_lt with hz | hr'
        · have h := genie_matched_bound hn μ T hT (1/A) G m hGs hm hMG hstd hpT v k hkT hkt
            hr (div_nonneg zero_le_one hA.le)
          have hf : messageGainRate J (1/A) ≤ 0 := by
            simpa only [← hz, mul_zero, add_zero, Real.log_one, zero_div] using h.1.trans h.2
          have hf₀ : 0 ≤ messageGainRate J (1/B) := by unfold messageGainRate; positivity
          rw [phi_zero_of_residual_zero hB hfeas hz.symm (lt_of_not_ge hw)]
          linarith only [hf,hf₀]
        · exact message_interior_endpoint hI hn μ T hT G m hGs hm hGM hstd
            v k hpT hkT hkt hA hAB hfeas hr' (lt_of_not_ge hw) (lt_of_not_ge hge)
  have hY' := noisyMessageLaw_eq_map μ hm hT hNY hY hBob
  have hZ' := noisyMessageLaw_eq_map μ hm hT hNZ hZ hEve
  change ((blockMutualInformation (μ.map (fun ω => (m ω, T ω + NY ω)))).toReal -
    (blockMutualInformation (μ.map (fun ω => (m ω, T ω + NZ ω)))).toReal) / n ≤ _
  rw [← hY', ← hZ', sub_div]
  unfold messageGainRate at hGap
  rw [messageGain_endpoint J hA, messageGain_endpoint J hB] at hGap
  exact hGap.trans (phi_le_scalarValue hP hQ hA hAB hfeas)

open Lean in
run_cmd do
  for result in #[``phi_le_scalarValue, ``positiveState_outputInformation_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
