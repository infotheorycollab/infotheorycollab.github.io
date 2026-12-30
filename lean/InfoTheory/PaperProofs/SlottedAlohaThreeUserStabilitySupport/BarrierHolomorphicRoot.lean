import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.Homotopy.Lifting
import Lean.Util.CollectAxioms

/-! Holomorphic logarithms and square roots on simply connected domains.
A continuous lift through the exponential covering is holomorphic by
the local inverse theorem. -/

open Complex Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

theorem barrier_holomorphic_log {Ω : Set ℂ} (ho : IsOpen Ω) (hs : IsSimplyConnected Ω)
    {a : ℂ} (ha : a ∈ Ω) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hne : ∀ z ∈ Ω, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g Ω ∧ ∀ z ∈ Ω, Complex.exp (g z) = f z := by
  classical
  let : SimplyConnectedSpace Ω := hs.simplyConnectedSpace
  let : LocallyPathConnectedSpace Ω := ho.locallyPathConnectedSpace
  let F : C(Ω, ℂ) := ⟨Ω.domRestrict f, hf.continuousOn.domRestrict⟩
  obtain ⟨G,hG,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts F
    (a₀ := (⟨a,ha⟩ : Ω)) (e₀ := Complex.log (f a)) (Complex.exp_log (hne a ha))
    (fun z => hne z z.property)
  let g := fun z : ℂ => if hz : z ∈ Ω then G ⟨z,hz⟩ else 0
  have hg (z : ℂ) (hz : z ∈ Ω) : Complex.exp (g z) = f z := by
    have he : Complex.exp (G ⟨z,hz⟩) = f z := congrFun hG.2 (⟨z,hz⟩ : Ω)
    simpa only [g,dite_eq_left hz] using he
  have hcont : ContinuousOn g Ω := by
    apply continuousOn_iff_continuous_domRestrict.2
    exact G.continuous.congr (fun z => by simp [g,Set.domRestrict])
  refine ⟨g, ?_, hg⟩
  intro z hz
  have hgz : ContinuousAt g z := (hcont z hz).continuousAt (ho.mem_nhds hz)
  have h := Complex.hasStrictDerivAt_exp (g z)
  let inv := h.localInverse _ _ _ (Complex.exp_ne_zero (g z))
  have hinv : DifferentiableAt ℂ inv (f z) := by
    rw [← hg z hz]
    exact (h.to_localInverse (Complex.exp_ne_zero (g z))).hasDerivAt.differentiableAt
  have heq : (inv ∘ f) =ᶠ[𝓝 z] g := by
    have hl : ∀ᶠ w in 𝓝 (g z), inv (Complex.exp w) = w :=
      h.eventually_left_inverse (Complex.exp_ne_zero (g z))
    filter_upwards [hgz.tendsto.eventually hl, ho.mem_nhds hz] with w hw hwΩ
    exact (congrArg inv (hg w hwΩ)).symm.trans hw
  have hdg := (hinv.comp z (hf.differentiableAt (ho.mem_nhds hz))).congr_of_eventuallyEq heq.symm
  exact hdg.differentiableWithinAt

theorem barrier_holomorphic_square_root {Ω : Set ℂ} (ho : IsOpen Ω) (hs : IsSimplyConnected Ω)
    {a : ℂ} (ha : a ∈ Ω) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hne : ∀ z ∈ Ω, f z ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h Ω ∧ ∀ z ∈ Ω, (h z)^2 = f z := by
  obtain ⟨g,hg,he⟩ := barrier_holomorphic_log ho hs ha hf hne
  refine ⟨fun z => Complex.exp (g z / 2), ?_, ?_⟩
  · exact Complex.differentiable_exp.comp_differentiableOn (hg.div_const 2)
  · intro z hz
    rw [pow_two, ← Complex.exp_add]
    convert he z hz using 2 <;> ring

open Lean Elab Command in
run_cmd do
  for n in [``barrier_holomorphic_log, ``barrier_holomorphic_square_root] do
    let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless axioms.isEmpty do
      throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
