import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.InteriorEndpoint
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.ScalarPhysicalComparison

/-! The interior ODE comparison against the actual scalar Gaussian law. -/

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped Classical ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

open ComparisonLaw

variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
  [Fintype M] [MeasurableSingletonClass M] {n : ℕ}

/-- Lemma 4, with the comparison information and both comparison variances
taken under the independent Gaussian law of Lemma 3. -/
theorem message_physical_interior_comparison (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Tₙ : Ω → Fin n → ℝ) (hT : Measurable Tₙ) (Gₙ : Ω → Fin n → ℝ) (m : Ω → M)
    (hG : Measurable Gₙ) (hm : Measurable m)
    (hind : μ.map (fun x => (Gₙ x, m x)) = (μ.map Gₙ).prod (μ.map m))
    (hstd : μ.map Gₙ = Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    (v k : ℝ) (hp : Integrable blockPower (μ.map Tₙ))
    (hpow : (∫ x, blockPower x ∂μ.map Tₙ) = n*v) (hkt : corr μ Gₙ Tₙ = k)
    {P Q A B : ℝ} (hA : 0 < A) (hAB : A < B) (hfeas : (v,k) ∈ feasible P Q)
    (hr : 0 < v-k^2) (hw : 0 < tradeoff B (v,k)) (hwA : tradeoff B (v,k) < A) :
    let ν := μ.map fun x => (m x,Tₙ x)
    let F := messageGainRate ν
    let ℓ := binningParameter A B (v,k)
    let r := v-k^2
    let X := U k r ℓ
    let Y := W k r
    let g := fun t => (info X (Y t)).toReal - (info X G).toReal
    let d := penalty B (v,k)
    (∀ t ∈ Ioo (1/B) (1/A), g t ≤ F t →
      let J := (stateGainLaw μ Tₙ hT t Gₙ m).map Prod.swap
      let K := messageObservationJoint ν t
      let H := MeasurableSpace.comap (fun z => (X z, Y t z)) inferInstance
      (∀ᵐ z ∂law, condVar H G law z ≤ (∫ y, blockPower (y.2-statePosterior J y) ∂J)/n ∧
        condVar H (T k r) law z ≤ (∫ y, blockPower (y.2-statePosterior K y) ∂K)/n) ∧
      deriv F t ≤ deriv g t) ∧
    F (1/A) - F (1/B) ≤ g (1/A) ∧
    g (1/A) = wiretapRate A B v - wiretapRate A B d ∧ g (1/A) = phi A B (v,k) := by
  intro ν F ℓ r X Y g d
  obtain ⟨_, hℓ, _, _, _, _, hga, hgaΦ, hphysical⟩ :=
    physical_interior hA hAB hfeas hr hw hwA
  refine ⟨?_, ?_, hga, hgaΦ⟩
  · intro t ht hcross J K H
    have hB : 0 < B := hA.trans hAB
    have htpos : 0 < t := (by positivity : 0 < 1/B).trans ht.1
    obtain ⟨hgt, _, _, he, hmStar, _, _⟩ := hphysical t htpos
    have hcompare := message_interior_crossing hI hn μ Tₙ hT Gₙ m hG hm hind hstd
      v k hp hpow hkt hA hAB hfeas hr hw hwA ht (hgt ▸ hcross)
    have heq : g =ᶠ[𝓝 t] interiorComparisonCurve B v k := by
      filter_upwards [lt_mem_nhds htpos] with s hs
      exact (hphysical s hs).1
    refine ⟨?_, hcompare.2.2.trans_eq heq.deriv_eq.symm⟩
    filter_upwards [he, hmStar] with z hzG hzT
    rw [hzG, hzT]
    simpa only [hℓ] using And.intro hcompare.1 hcompare.2.1
  · rw [show g (1/A) = phi A B (v,k) from hgaΦ]
    exact message_interior_endpoint hI hn μ Tₙ hT Gₙ m hG hm hind hstd
      v k hp hpow hkt hA hAB hfeas hr hw hwA

open Lean in
run_cmd do
  let result := ``message_physical_interior_comparison
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
