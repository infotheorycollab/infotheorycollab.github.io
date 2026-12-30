import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.NoisySecrecyCapacity

/-! Finite-block information and equivocation bounds in operational capacity units. -/

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- The finite strong capacity in bits per use equals the real scalar formula. -/
theorem finite_strong_capacity_toReal (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    {P Q A B : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hFinite : 0 < A ∨ B ≤ A ∨ P = 0) :
    (strongSecrecyCapacity P Q A B).toReal = finiteConverseValue P Q A B / log 2 := by
  let code := GaussianWiretapBlockCode.zeroRateCode 1 Q A B hP
  have hE : (blockMutualInformation code.eveLaw).toReal = 0 :=
    (GaussianWiretapBlockCode.zeroRateCode_exact 1 Q A B hP).2.2.1
  have hNonneg : 0 ≤ code.informationGap := by
    simp only [GaussianWiretapBlockCode.informationGap, hE, sub_zero, Nat.cast_one, div_one,
      ENNReal.toReal_nonneg]
  have hC := hNonneg.trans (code.finite_informationGap hI (by decide) hP hQ hB hFinite)
  rw [(finite_secrecy_capacities_eq hI hP hQ hA hB hFinite).2,
    ENNReal.toReal_ofReal (div_nonneg hC (log_nonneg (by norm_num)))]

/-- The rate-equivocation converse with the actual operational capacity. -/
theorem operational_equivocationRate_le (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    {P Q A B : ℝ} (c : ∀ n, GaussianWiretapBlockCode n P Q A B) (R Re : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hFinite : 0 < A ∨ B ≤ A ∨ P = 0)
    (hRate : Tendsto (fun n => (c n).rate) atTop (𝓝 R))
    (herr : Tendsto (fun n => (c n).error) atTop (𝓝 0))
    (hRe : Re ≤ liminf (fun n => (c n).equivocation) atTop) :
    Re ≤ (strongSecrecyCapacity P Q A B).toReal := by
  rw [finite_strong_capacity_toReal hI hP hQ hA hB hFinite]
  exact finite_equivocationRate_le hI c R Re hP hQ hB hFinite hRate herr hRe

/-- The finite-block difference uses the actual operational capacity and
allows every finite message distribution and measurable Gaussian encoder. -/
theorem operational_outputInformation_le (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    {n : ℕ} (hn : 0 < n) {P Q A B : ℝ} {M Ω : Type*}
    [MeasurableSpace M] [MeasurableSpace Ω] [Fintype M] [MeasurableSingletonClass M]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : Ω → M} {S X NY NZ : Ω → Fin n → ℝ}
    (hm : Measurable m) (hS : Measurable S) (hX : Measurable X)
    (hNY : Measurable NY) (hNZ : Measurable NZ) (hInd : m ⟂ᵢ[μ] S)
    (hY : (fun ω => (m ω, X ω + S ω)) ⟂ᵢ[μ] NY)
    (hZ : (fun ω => (m ω, X ω + S ω)) ⟂ᵢ[μ] NZ)
    (hState : μ.map S = RdpFisherWassersteinLaw.heatNoise n Q)
    (hBob : μ.map NY = RdpFisherWassersteinLaw.heatNoise n A)
    (hEve : μ.map NZ = RdpFisherWassersteinLaw.heatNoise n B)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hFinite : 0 < A ∨ B ≤ A ∨ P = 0)
    (hInt : Integrable (fun ω => blockPower (X ω)) μ)
    (hPower : (∫ ω, blockPower (X ω) ∂μ) / n ≤ P) :
    ((blockMutualInformation (μ.map (fun ω => (m ω, X ω+S ω+NY ω)))).toReal -
      (blockMutualInformation (μ.map (fun ω => (m ω, X ω+S ω+NZ ω)))).toReal) / n ≤
        (strongSecrecyCapacity P Q A B).toReal * log 2 := by
  rw [finite_strong_capacity_toReal hI hP hQ hA hB hFinite, div_mul_cancel₀ _ (log_pos (by norm_num)).ne']
  exact finite_outputInformation_le hI hn μ hm hS hX hNY hNZ hInd hY hZ
    hState hBob hEve hP hQ hB hFinite hInt hPower

open Lean in
run_cmd do
  for decl in #[``finite_strong_capacity_toReal, ``operational_outputInformation_le,
      ``operational_equivocationRate_le] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
