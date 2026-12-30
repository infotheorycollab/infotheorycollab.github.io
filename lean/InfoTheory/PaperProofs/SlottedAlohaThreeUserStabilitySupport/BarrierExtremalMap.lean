import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierNormalFamily
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierInjectiveLimit
import Lean.Util.CollectAxioms

/-! The extremal normalized holomorphic injection into the disk. The
only input beyond connectedness is an initial normalized injection
with a nonzero derivative. -/

open Complex Filter Metric Set
open scoped Topology UniformConvergence

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

private theorem barrier_local_uniform_evaluation {Ω : Set ℂ} (ho : IsOpen Ω)
    {g : ℂ →ᵤ[barrierCompactSubsets Ω] ℂ} {S : Set (ℂ →ᵤ[barrierCompactSubsets Ω] ℂ)} :
    TendstoLocallyUniformlyOn (UniformOnFun.toFun (barrierCompactSubsets Ω))
      (UniformOnFun.toFun (barrierCompactSubsets Ω) g) (𝓝[S] g) Ω := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).2
  intro K hKU hK
  exact (UniformOnFun.tendsto_iff_tendstoUniformlyOn.mp
    (tendsto_id'.mpr nhdsWithin_le_nhds)) K ⟨hKU,hK⟩

theorem barrier_extremal_disk_injection {Ω : Set ℂ} (ho : IsOpen Ω)
    (hc : IsPreconnected Ω) {a : ℂ} (ha : a ∈ Ω)
    (hinit : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Ω ∧ MapsTo f Ω (ball 0 1) ∧
      InjOn f Ω ∧ f a = 0 ∧ deriv f a ≠ 0) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Ω ∧ MapsTo f Ω (ball 0 1) ∧
      InjOn f Ω ∧ f a = 0 ∧ deriv f a ≠ 0 ∧
      ∀ g : ℂ → ℂ, DifferentiableOn ℂ g Ω → MapsTo g Ω (ball 0 1) →
        InjOn g Ω → g a = 0 → ‖deriv g a‖ ≤ ‖deriv f a‖ := by
  let K := barrierCompactSubsets Ω
  let F : (ℂ →ᵤ[K] ℂ) → ℂ → ℂ := UniformOnFun.toFun K
  let S : Set (ℂ →ᵤ[K] ℂ) :=
    {g | DifferentiableOn ℂ (F g) Ω ∧ MapsTo (F g) Ω (ball 0 1) ∧ InjOn (F g) Ω ∧ F g a = 0}
  have hS : S.Nonempty := by
    obtain ⟨g,hD,hM,hI,hZ,_⟩ := hinit
    exact ⟨UniformOnFun.ofFun K g,hD,hM,hI,hZ⟩
  have hC := barrier_bounded_holomorphic_family_compact ho S (fun _ hg => hg.1)
    (fun g hg z hz => (mem_ball_zero_iff.mp (hg.2.1 hz)).le)
  have hclosure (g : ℂ →ᵤ[K] ℂ) (hg : g ∈ closure S) :
      DifferentiableOn ℂ (F g) Ω ∧ MapsTo (F g) Ω (ball 0 1) ∧
      ((∃ b, EqOn (F g) (fun _ => b) Ω) ∨ InjOn (F g) Ω) ∧ F g a = 0 := by
    haveI : (𝓝[S] g).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hg
    have hconv := barrier_local_uniform_evaluation ho (g := g) (S := S)
    have hD := hconv.differentiableOn (eventually_mem_nhdsWithin.mono fun g hg => hg.1) ho
    have hZ : F g a = 0 := tendsto_nhds_unique (hconv.tendsto_at ha)
      (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ hs => hs.2.2.2.symm))
    have hclosed (z : ℂ) (hz : z ∈ Ω) : ‖F g z‖ ≤ 1 :=
      le_of_tendsto (hconv.tendsto_at hz).norm (eventually_mem_nhdsWithin.mono
        fun g hg => (mem_ball_zero_iff.mp (hg.2.1 hz)).le)
    have hM : MapsTo (F g) Ω (ball 0 1) := by
      intro z hz
      apply mem_ball_zero_iff.mpr
      by_contra! hlarge
      have hmax : IsMaxOn (fun w => ‖F g w‖) Ω z := fun w hw => (hclosed w hw).trans hlarge
      have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hc ho hD hz hmax ha
      change F g a = F g z at heq
      rw [← heq, hZ, norm_zero] at hlarge
      linarith only [hlarge]
    refine ⟨hD,hM,?_,hZ⟩
    have hDa : ∀ᶠ j in 𝓝[S] g, DifferentiableOn ℂ (F j) Ω :=
      eventually_mem_nhdsWithin.mono fun _ (hj : _ ∈ S) => hj.1
    have hIa : ∀ᶠ j in 𝓝[S] g, InjOn (F j) Ω :=
      eventually_mem_nhdsWithin.mono fun _ (hj : _ ∈ S) => hj.2.2.1
    exact barrier_injective_or_constant_of_limit ho hc hDa hIa hconv
  have hcont : ContinuousOn (fun g : ℂ →ᵤ[K] ℂ => ‖deriv (F g) a‖) (closure S) := by
    apply ContinuousOn.norm
    intro g hg
    have hconv := barrier_local_uniform_evaluation ho (g := g) (S := closure S)
    have hDa : ∀ᶠ j in 𝓝[closure S] g, DifferentiableOn ℂ (F j) Ω :=
      eventually_mem_nhdsWithin.mono fun j hj => (hclosure j hj).1
    exact (hconv.deriv hDa ho).tendsto_at ha
  obtain ⟨g,hg,hmax⟩ := hC.exists_isMaxOn hS.closure hcont
  have hn : deriv (F g) a ≠ 0 := by
    obtain ⟨f,hd,hm,hi,hz,hn⟩ := hinit
    have hmem : UniformOnFun.ofFun K f ∈ S := ⟨hd,hm,hi,hz⟩
    exact norm_pos_iff.mp ((norm_pos_iff.mpr hn).trans_le (hmax (subset_closure hmem)))
  obtain ⟨hd,hm,hi,hz⟩ := hclosure g hg
  refine ⟨F g,hd,hm,?_,hz,hn,?_⟩
  · apply hi.resolve_left
    rintro ⟨c,hc⟩
    have hΩ : ∀ᶠ z in 𝓝 a, z ∈ Ω := ho.mem_nhds ha
    have he : F g =ᶠ[𝓝 a] fun _ => c := hΩ.mono fun _ hz => hc hz
    exact hn (by rw [he.deriv_eq, deriv_const])
  · intro f hd hm hi hz
    have hmem : UniformOnFun.ofFun K f ∈ S := ⟨hd,hm,hi,hz⟩
    exact hmax (subset_closure hmem)

open Lean Elab Command in
run_cmd do
  let n := ``barrier_extremal_disk_injection
  let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless axioms.isEmpty do
    throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
