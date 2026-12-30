import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.GenieKL
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.FanoConverse

/-!
# Fano's inequality with a genie, and the transformed-output bound

* `genie_information_le`: the message information at a receiver whose observation is
  `shift(G) + V` is at most the conditional divergence `D(P_{(M,G),V} ‖ P_{(M,G)} ⊗ R)` for any
  reference `R`, provided the message is independent of the genie `G`.
* `genie_transform_bound`: for an output written as `(a(U) + E, b(U))` with `E` an
  independent Gaussian vector, the divergence from `P_X ⊗ (N(0,v)ⁿ ⊗ R_B)` is at most
  `D(P_B ‖ R_B) + n·½(ln(v/s) + s/v − 1) + E‖a(U)‖²/(2v)`.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

open InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open InfoTheory.PaperProofs.MimoIcConstantDof (vectorGaussian jointMutualInformation
  jointMutualInformation_le_klDiv_prod)
open InfoTheory.PaperProofs.DirtyPaperWiretapCapacity (blockMutualInformation)

/-- Adding a common independent coordinate does not change relative entropy. -/
theorem klDiv_prod_common_left' {Γ X : Type*} [MeasurableSpace Γ] [MeasurableSpace X]
    (μ : Measure Γ) (ν Q : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure Q] : klDiv (μ.prod ν) (μ.prod Q) = klDiv ν Q := by
  have h1 := klDiv_map_le (μ.prod ν) (μ.prod Q) measurable_swap
  have h2 := klDiv_map_le (ν.prod μ) (Q.prod μ) measurable_swap
  rw [Measure.prod_swap, Measure.prod_swap] at h1 h2
  have hkl : klDiv (ν.prod μ) (Q.prod μ) = klDiv ν Q := by
    rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left]
  exact le_antisymm (h2.trans_eq hkl) (hkl.symm ▸ h1)

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem isProb_map {β : Type*} [MeasurableSpace β] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → β} (hf : Measurable f) : IsProbabilityMeasure (P.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance

/-- **Genie data processing.** If decoder `k` observes `shift(G) + V` and the message is
independent of the genie `G`, then its message information is at most the conditional
divergence of `V` given `(M, G)` from any reference law `R`. -/
theorem genie_information_le (P : Measure Ω) [IsProbabilityMeasure P] {m : ℕ}
    {G : Type*} [MeasurableSpace G] {n : ℕ}
    (msg : Ω → Fin (m + 1)) (g : Ω → G) (V : Ω → Fin n → ℝ) (shift : G → Fin n → ℝ)
    (hmsg : Measurable msg) (hg : Measurable g) (hV : Measurable V) (hshift : Measurable shift)
    (hind : IndepFun msg g P) (R : Measure (Fin n → ℝ)) [IsProbabilityMeasure R] :
    blockMutualInformation (P.map (fun ω => (msg ω, shift (g ω) + V ω))) ≤
      klDiv (P.map (fun ω => ((msg ω, g ω), V ω))) ((P.map (fun ω => (msg ω, g ω))).prod R) := by
  -- data processing from `(M, (G, V))` to `(M, shift G + V)`
  set J := P.map (fun ω => (msg ω, (g ω, V ω))) with hJ
  have hJm : Measurable (fun ω => (msg ω, (g ω, V ω))) := hmsg.prodMk (hg.prodMk hV)
  have : IsProbabilityMeasure J := isProb_map P hJm
  set F : Fin (m + 1) × (G × (Fin n → ℝ)) → Fin (m + 1) × (Fin n → ℝ) :=
    Prod.map id (fun p => shift p.1 + p.2) with hF
  have hf2 : Measurable (fun p : G × (Fin n → ℝ) => shift p.1 + p.2) :=
    (hshift.comp measurable_fst).add measurable_snd
  have hFm : Measurable F := measurable_id.prodMap hf2
  have hlaw : P.map (fun ω => (msg ω, shift (g ω) + V ω)) = J.map F := by
    rw [hJ, Measure.map_map hFm hJm]; rfl
  have hstep1 : blockMutualInformation (J.map F) ≤ jointMutualInformation J := by
    unfold blockMutualInformation jointMutualInformation
    have hfst : (J.map F).fst = J.map Prod.fst := by
      rw [Measure.fst, Measure.map_map measurable_fst hFm]; rfl
    have hsnd : (J.map F).snd = (J.map Prod.snd).map (fun p => shift p.1 + p.2) := by
      rw [Measure.snd, Measure.map_map measurable_snd hFm, Measure.map_map hf2 measurable_snd]; rfl
    rw [hfst, hsnd]
    have : IsProbabilityMeasure (J.map Prod.fst) := isProb_map J measurable_fst
    have : IsProbabilityMeasure (J.map Prod.snd) := isProb_map J measurable_snd
    have href : ((J.map Prod.fst).prod ((J.map Prod.snd).map (fun p => shift p.1 + p.2))) =
        ((J.map Prod.fst).prod (J.map Prod.snd)).map F := by
      rw [hF, ← Measure.map_prod_map _ _ measurable_id hf2, Measure.map_id]
    rw [href]
    exact klDiv_map_le _ _ hFm
  -- golden formula with reference `P_G ⊗ R`
  have : IsProbabilityMeasure (P.map g) := isProb_map P hg
  have hstep2 := jointMutualInformation_le_klDiv_prod J ((P.map g).prod R)
  -- reassociate and use independence of message and genie
  have hJfst : J.map Prod.fst = P.map msg := by
    rw [hJ, Measure.map_map measurable_fst hJm]; rfl
  have hassoc : klDiv J ((P.map msg).prod ((P.map g).prod R)) =
      klDiv (P.map (fun ω => ((msg ω, g ω), V ω))) ((P.map (fun ω => (msg ω, g ω))).prod R) := by
    have : IsProbabilityMeasure (P.map msg) := isProb_map P hmsg
    have hA : P.map (fun ω => ((msg ω, g ω), V ω)) = J.map MeasurableEquiv.prodAssoc.symm := by
      rw [hJ, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable hJm]; rfl
    have hB : (P.map (fun ω => (msg ω, g ω))).prod R =
        ((P.map msg).prod ((P.map g).prod R)).map MeasurableEquiv.prodAssoc.symm := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hmsg.aemeasurable hg.aemeasurable).mp hind,
        ← Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
          MeasurableEquiv.prodAssoc.measurable]
      simp
    have : IsProbabilityMeasure ((P.map msg).prod ((P.map g).prod R)) := inferInstance
    rw [hA, hB, klDiv_map_equiv]
  rw [hlaw]
  calc blockMutualInformation (J.map F) ≤ jointMutualInformation J := hstep1
    _ ≤ klDiv J ((J.map Prod.fst).prod ((P.map g).prod R)) := hstep2
    _ = _ := by rw [hJfst, hassoc]

/-- **Transformed-output bound.** Let `U` be a latent variable, `E` an independent
`N(0, s Iₙ)` vector, and let the (transformed) output be `(a(U) + E, b(U))`, with `x(U)`
independent of `b(U)`. Then the conditional divergence of the output given `x(U)` from the
product reference `N(0, v Iₙ) ⊗ R_B` is at most
`D(P_{b(U)} ‖ R_B) + n·½(ln(v/s) + s/v − 1) + E‖a(U)‖²/(2v)`. -/
theorem genie_transform_bound (P : Measure Ω) [IsProbabilityMeasure P]
    {𝒰 𝒳 𝓑 : Type*} [MeasurableSpace 𝒰] [MeasurableSpace 𝒳] [MeasurableSpace 𝓑]
    [StandardBorelSpace 𝒳] [StandardBorelSpace 𝓑] [Nonempty 𝒳] [Nonempty 𝓑] {n : ℕ}
    (U : Ω → 𝒰) (E : Ω → Fin n → ℝ) (x : 𝒰 → 𝒳) (b : 𝒰 → 𝓑) (a : 𝒰 → Fin n → ℝ)
    (hU : Measurable U) (hE : Measurable E) (hx : Measurable x) (hb : Measurable b)
    (ha : Measurable a) {s v : ℝ} (hs : 0 < s) (hv : 0 < v)
    (hUE : IndepFun U E P) (hElaw : P.map E = vectorGaussian 0 s.toNNReal)
    (hxb : IndepFun (fun ω => x (U ω)) (fun ω => b (U ω)) P)
    (RB : Measure 𝓑) [IsProbabilityMeasure RB]
    (hint : Integrable (fun ω => ∑ i, a (U ω) i ^ 2) P) :
    klDiv (P.map (fun ω => (x (U ω), (a (U ω) + E ω, b (U ω)))))
        ((P.map (fun ω => x (U ω))).prod ((vectorGaussian 0 v.toNNReal).prod RB)) ≤
      klDiv (P.map (fun ω => b (U ω))) RB +
        ENNReal.ofReal (n * ((1/2 : ℝ) * (Real.log (v / s) + s / v - 1)) +
          (∫ ω, ∑ i, a (U ω) i ^ 2 ∂P) / (2 * v)) := by
  classical
  set RA := vectorGaussian (0 : Fin n → ℝ) v.toNNReal
  set PU := P.map U
  have : IsProbabilityMeasure PU := isProb_map P hU
  have : IsProbabilityMeasure (P.map (fun ω => x (U ω))) := isProb_map P (hx.comp hU)
  have : IsProbabilityMeasure (P.map (fun ω => b (U ω))) := isProb_map P (hb.comp hU)
  have hXB : Measurable (fun ω => (x (U ω), b (U ω))) := (hx.comp hU).prodMk (hb.comp hU)
  have : IsProbabilityMeasure (P.map (fun ω => (x (U ω), b (U ω)))) := isProb_map P hXB
  have hAm : Measurable (fun ω => a (U ω) + E ω) := (ha.comp hU).add hE
  -- reorder `(x, (A, B))` as `((x, B), A)`
  let e : 𝒳 × ((Fin n → ℝ) × 𝓑) ≃ᵐ (𝒳 × 𝓑) × (Fin n → ℝ) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl 𝒳) MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm
  have hJ1 : Measurable (fun ω => (x (U ω), (a (U ω) + E ω, b (U ω)))) :=
    (hx.comp hU).prodMk (hAm.prodMk (hb.comp hU))
  have : IsProbabilityMeasure (P.map (fun ω => (x (U ω), (a (U ω) + E ω, b (U ω))))) :=
    isProb_map P hJ1
  have hre1 : (P.map (fun ω => (x (U ω), (a (U ω) + E ω, b (U ω))))).map e =
      P.map (fun ω => ((x (U ω), b (U ω)), a (U ω) + E ω)) := by
    rw [Measure.map_map e.measurable hJ1]; rfl
  have hre2 : ((P.map (fun ω => x (U ω))).prod (RA.prod RB)).map e =
      ((P.map (fun ω => x (U ω))).prod RB).prod RA := by
    have h1 : ((P.map (fun ω => x (U ω))).prod (RA.prod RB)).map
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl 𝒳) MeasurableEquiv.prodComm) =
        (P.map (fun ω => x (U ω))).prod (RB.prod RA) := by
      change ((P.map (fun ω => x (U ω))).prod (RA.prod RB)).map (Prod.map id Prod.swap) = _
      rw [← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id,
        Measure.prod_swap]
    have h2 : ((P.map (fun ω => x (U ω))).prod (RB.prod RA)).map MeasurableEquiv.prodAssoc.symm
        = ((P.map (fun ω => x (U ω))).prod RB).prod RA := by
      rw [← Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        MeasurableEquiv.prodAssoc.measurable]
      simp
    rw [show (e : _ → _) = MeasurableEquiv.prodAssoc.symm ∘
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl 𝒳) MeasurableEquiv.prodComm) from rfl,
      ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl 𝒳) MeasurableEquiv.prodComm).measurable,
      h1, h2]
  rw [← klDiv_map_equiv _ _ e, hre1, hre2]
  -- chain rule
  set J := P.map (fun ω => ((x (U ω), b (U ω)), a (U ω) + E ω))
  have hJm : Measurable (fun ω => ((x (U ω), b (U ω)), a (U ω) + E ω)) := hXB.prodMk hAm
  have : IsProbabilityMeasure J := isProb_map P hJm
  have hJfst : J.fst = P.map (fun ω => (x (U ω), b (U ω))) := by
    rw [Measure.fst, Measure.map_map measurable_fst hJm]; rfl
  rw [klDiv_prod_chain_fst J ((P.map (fun ω => x (U ω))).prod RB) RA, hJfst]
  -- first term: `x(U)` independent of `b(U)`
  have hfirst : klDiv (P.map (fun ω => (x (U ω), b (U ω))))
      ((P.map (fun ω => x (U ω))).prod RB) = klDiv (P.map (fun ω => b (U ω))) RB := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map
      (show Measurable (fun ω => x (U ω)) from hx.comp hU).aemeasurable
      (show Measurable (fun ω => b (U ω)) from hb.comp hU).aemeasurable).mp hxb,
      klDiv_prod_common_left']
  rw [hfirst]
  gcongr
  -- second term: data processing to the latent variable and the Gaussian regression formula
  have hUEm : Measurable (fun ω => (U ω, E ω)) := hU.prodMk hE
  have hlawUE : P.map (fun ω => (U ω, E ω)) = PU.prod (vectorGaussian 0 s.toNNReal) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hE.aemeasurable).mp hUE, hElaw]
  set G : 𝒰 × (Fin n → ℝ) → 𝒰 × (Fin n → ℝ) := fun p => (p.1, a p.1 + p.2)
  have hGm : Measurable G := measurable_fst.prodMk ((ha.comp measurable_fst).add measurable_snd)
  set H : 𝒰 × (Fin n → ℝ) → (𝒳 × 𝓑) × (Fin n → ℝ) := fun p => ((x p.1, b p.1), p.2)
  have hHm : Measurable H := ((hx.comp measurable_fst).prodMk (hb.comp measurable_fst)).prodMk
    measurable_snd
  have hJ' : J = ((PU.prod (vectorGaussian 0 s.toNNReal)).map G).map H := by
    rw [← hlawUE, Measure.map_map hGm hUEm, Measure.map_map hHm (hGm.comp hUEm)]; rfl
  have hR' : (P.map (fun ω => (x (U ω), b (U ω)))).prod RA = (PU.prod RA).map H := by
    rw [show H = Prod.map (fun u => (x u, b u)) id from rfl,
      ← Measure.map_prod_map _ _ ((hx.prodMk hb)) measurable_id, Measure.map_id,
      Measure.map_map (hx.prodMk hb) hU]
    rfl
  have hint' : Integrable (fun u => ∑ i, a u i ^ 2) PU := by
    rw [integrable_map_measure (by fun_prop) hU.aemeasurable]
    exact hint
  have hreg := klDiv_gaussian_regression PU a ha hs hv hint'
  have hEint : (∫ u, ∑ i, a u i ^ 2 ∂PU) = ∫ ω, ∑ i, a (U ω) i ^ 2 ∂P := by
    rw [integral_map hU.aemeasurable (by fun_prop)]
  have : IsProbabilityMeasure ((PU.prod (vectorGaussian 0 s.toNNReal)).map G) :=
    isProb_map _ hGm
  rw [hJ', hR', ← hEint, ← hreg]
  exact klDiv_map_le _ _ hHm

open Lean in
run_cmd do
  for decl in #[``genie_information_le, ``genie_transform_bound] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
