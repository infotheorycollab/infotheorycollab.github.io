import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCodeFiniteBounds
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.OperationalConverseCapacity
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AchievableDoF
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EnvelopeHullFlag
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReverseHullFrameExistence
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.FlagReceiveFrames
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCrossPacked
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TwoUserEnvelope

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module Matrix Configuration
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 256

/-- The one unresolved analytic comparison, restricted to genuine flag receive
frames which are jointly orthonormal and to a valid cross-noise scale. -/
def FlagReceiverEntropyComparison (K M N : ℕ) : Prop :=
  ∀ (Hc : CrossArray K M N) (Hd : DirectArray K M N) (L : ℕ)
    (v : ℕ → DimensionPair M N)
    (F : TopFirstEdgeFlag (L := L) (crossMaps Hc) (reverseHullLower L v) (reverseHullUpper L v))
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth (reverseHullLower L v) (reverseHullUpper L v) t.val) → Fin N → ℂ)
    (δ : ℝ),
    0 < K → Layers K L v →
    (∀ j (a b : layerFrameIndex (flagOutputWidth (reverseHullLower L v) (reverseHullUpper L v)) L),
      ∑ z, star (Φ j a.1 a.2 z) * Φ j b.1 b.2 z = if a = b then (1 : ℂ) else 0) →
    (∀ j t a, Φ j t a ∈ (F.lower t).orthogonalReceive (F.upper t) j) →
    0 < δ →
    (∀ j, (0 : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ) ≤
      ((1/2 : ℝ) • 1) - (δ • physicalNoiseMatrix (mimoCrossPackedMap ((splitChannel K M N).symm (Hc,Hd)) j)) *
        (δ • physicalNoiseMatrix (mimoCrossPackedMap ((splitChannel K M N).symm (Hc,Hd)) j))ᵀ) →
    ∃ B : ℝ, ∀ (n : ℕ) (code : ConstantMimoCode K M N n) (j : Fin K),
      triangularOutputEntropy (fun a => flagOutputWidth (reverseHullLower L v) (reverseHullUpper L v) a * 2)
        (physicalCrossOutputLaw (flagInputWidth (reverseHullLower L v) (reverseHullUpper L v))
          (flagOutputWidth (reverseHullLower L v) (reverseHullUpper L v)) (crossMaps Hc) Φ j (δ^2)
          (fun i => codeInputLaw code i (codeUniformMessageLaw code i))).snd ≤
      canonicalDensityEntropy (Measure.pi (fun _ : Fin n => (volume : Measure (Fin (mimoQuadratureCount N) → ℝ))))
        (mimoNoisyInterferenceLaw code ((splitChannel K M N).symm (Hc,Hd)) j) + (n : ℝ)*B

theorem full_psd_of_half {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (δ : ℝ)
    (h : (0 : Matrix (Fin m) (Fin m) ℝ) ≤
      ((1/2 : ℝ) • 1) - (δ • A) * (δ • A)ᵀ) :
    (0 : Matrix (Fin m) (Fin m) ℝ) ≤ 1 - (δ • A) * (δ • A)ᵀ := by
  have hh : (0 : Matrix (Fin m) (Fin m) ℝ) ≤ ((1/2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
    apply Matrix.PosSemidef.nonneg
    exact Matrix.PosSemidef.one.smul (by norm_num)
  have hh' := add_nonneg hh h
  convert hh' using 1 <;> module

/-- Generic cross links obey the operational upper DoF bound, conditional
on the explicitly stated flag receiver entropy comparison. -/
theorem conditional_generic_upper_dof {K M N : ℕ} (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (hAJN : Ajn2022FiniteRealLayer) (hcompare : FlagReceiverEntropyComparison K M N)
    (Hc : CrossArray K M N) (hg : crossMaps Hc ∉ exceptionalCrossLinks K M N)
    (Hd : DirectArray K M N) :
    limsup (fun P : ℝ => mimoSumCapacity ((splitChannel K M N).symm (Hc,Hd)) P / Real.log P) atTop ≤
      K * envelopeDoF K M N := by
  obtain ⟨L,v,C,hL,hAtt,hC,hinc,hends,hW,hfull,hedge⟩ := envelope_layers_and_hull_flag hK hM hg
  have hK0 : 0 < K := by omega
  let F := topFirstEdgeFlag_of_hull_flag hK0 v C hC hinc hW hedge hL.increasing
  have hstart : (v 0).1.val = 0 := by rw [hL.start]; rfl
  have hend : (v L).1.val = M := by rw [hL.finish]; rfl
  have hx : ∀ i < L, (v i).1.val ≤ (v (i+1)).1.val := by
    intro i hi
    exact (hL.increasing i hi).le
  obtain ⟨Ψ,Φ,hΨ,hspan,hΦ,hmΨ,hmΦ⟩ := reverse_hull_frames v F hstart hend hx
  let H := (splitChannel K M N).symm (Hc,Hd)
  obtain ⟨δ,hδ,hdirect,hcross⟩ := mimo_uniform_direct_cross_half H
  have hdirect' : ∀ j, (0 : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ) ≤
      1 - (δ • physicalNoiseMatrix (mimoDirectRealMap H j)) *
        (δ • physicalNoiseMatrix (mimoDirectRealMap H j))ᵀ :=
    fun j => full_psd_of_half _ δ (hdirect j)
  have hglobal := flag_receive_frame_orthonormal F Φ hmΦ hΦ
  obtain ⟨B,hB⟩ := hcompare Hc Hd L v F Φ δ hK0 hL hglobal hmΦ hδ hcross
  obtain ⟨D,hD,hfinite⟩ := physical_code_finite_bounds_of_comparison v F hx hK0 Ψ Φ hΨ hspan hΦ hmΨ hmΦ
    hAJN H δ hδ hdirect' B hB
  exact upper_dof_of_finite_code_bounds H hK hM hN hL D hD hfinite


/-- Theorem 1 conditional on the cited AJN, Hochman and Feng--Hu inputs,
and the separately stated receiver entropy comparison. -/
theorem conditional_main_dof {K M N : ℕ} (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (hAJN : Ajn2022FiniteRealLayer) (hcompare : FlagReceiverEntropyComparison K M N)
    (hoch : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], HochmanAnalytic ↥A)
    (fengS : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], FengHuScalar ↥A)
    (fengV : ∀ (α : Type) [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α], FengHuVector α) :
    ∀ᵐ H : ConstantMimoChannel K M N,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop, symmetricRate H P (envelopeDoF K M N - ε)) ∧
      (K : ℝ)*envelopeDoF K M N ≤ liminf (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop ∧
      Tendsto (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop (𝓝 ((K : ℝ)*envelopeDoF K M N)) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hd : 0 < envelopeDoF K M N :=
    (div_pos (mul_pos hMr hNr) (add_pos hMr hNr)).trans_le
      (envelope_crossing_bounds hK hM hN).2.2.2.1
  apply dof_of_generic_inputs hd (tuple_closedness K M N)
  · intro Hc hg
    exact generic_achievability hK hM hN Hc hg hoch fengS fengV
  · intro Hc hg Hd
    exact conditional_generic_upper_dof hK hM hN hAJN hcompare Hc hg Hd

/-- Operational two-user corollary, with explicit analytic premises. -/
theorem conditional_two_user_dof {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hAJN : Ajn2022FiniteRealLayer) (hcompare : FlagReceiverEntropyComparison 2 M N)
    (hoch : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], HochmanAnalytic ↥A)
    (fengS : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], FengHuScalar ↥A)
    (fengV : ∀ (α : Type) [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α], FengHuVector α) :
    ∀ᵐ H : ConstantMimoChannel 2 M N,
      Tendsto (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop
        (𝓝 (min (2*(M : ℝ)) (min (2*(N : ℝ)) (max (M : ℝ) N)))) := by
  filter_upwards [conditional_main_dof (by omega : 2 ≤ 2) hM hN hAJN hcompare hoch fengS fengV] with H hH
  simpa only [Nat.cast_ofNat, two_user_envelope_sumDoF hM hN] using hH.2.2

open Lean in
run_cmd do
  for decl in #[``full_psd_of_half, ``conditional_generic_upper_dof, ``conditional_main_dof, ``conditional_two_user_dof] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
