import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Order.Compact
import Lean.Util.CollectAxioms

/-! The nonvanishing limit principle used in conformal mapping.
The proof uses the maximum modulus principle for reciprocals. -/

open Complex Filter Metric Set
open scoped Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

private theorem no_isolated_limit_zero {ι : Type*} {L : Filter ι} [L.NeBot]
    {Ω : Set ℂ} {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hfd : DifferentiableOn ℂ f Ω)
    (hF : ∀ᶠ n in L, DifferentiableOn ℂ (F n) Ω)
    (hFn : ∀ᶠ n in L, ∀ z, z ∈ Ω → F n z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F f L Ω)
    {a : ℂ} {r : ℝ} (hr : 0 < r) (hrΩ : closedBall a r ⊆ Ω)
    (hn : ∀ z ∈ sphere a r, f z ≠ 0) : f a ≠ 0 := by
  intro hzero
  have hsp : sphere a r ⊆ Ω := sphere_subset_closedBall.trans hrΩ
  have hC : IsCompact (sphere a r) := isCompact_sphere _ _
  have hNe : (sphere a r).Nonempty := NormedSpace.sphere_nonempty.mpr hr.le
  obtain ⟨z₀,hz₀,hm⟩ := hC.exists_isMinOn hNe (hfd.continuousOn.norm.mono hsp)
  let ε := ‖f z₀‖ / 2
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr (hn _ hz₀)) (by norm_num)
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hC).1 (hconv.mono hsp)
  have hE := (Metric.tendstoUniformlyOn_iff.mp hU) ε hε
  have hlower : ∀ᶠ n in L, ε ≤ ‖F n a‖ := by
    filter_upwards [hE,hF,hFn] with n hnF hdiff hne
    have hFront : ∀ z ∈ frontier (ball a r), ‖(F n z)⁻¹‖ ≤ ε⁻¹ := by
      intro z hz
      rw [frontier_ball _ (ne_of_gt hr)] at hz
      have hmin : ‖f z₀‖ ≤ ‖f z‖ := hm hz
      have he := hnF z hz
      rw [dist_eq_norm] at he
      have htri : ‖f z‖ ≤ ‖f z-F n z‖+‖F n z‖ := by
        simpa only [sub_add_cancel] using norm_add_le (f z-F n z) (F n z)
      have hel : ε ≤ ‖F n z‖ := by dsimp [ε] at *; linarith only [htri,hmin,he]
      rw [norm_inv]
      exact inv_anti₀ hε hel
    have hcl : closure (ball a r) = closedBall a r := closure_ball _ (ne_of_gt hr)
    have hsub : ball a r ⊆ Ω := ball_subset_closedBall.trans hrΩ
    have hinvD : DifferentiableOn ℂ (fun z => (F n z)⁻¹) (ball a r) :=
      (hdiff.mono hsub).inv (fun z hz => hne z (hsub hz))
    have hinvC : ContinuousOn (fun z => (F n z)⁻¹) (closure (ball a r)) := by
      rw [hcl]
      exact (hdiff.continuousOn.mono hrΩ).inv₀ (fun z hz => hne z (hrΩ hz))
    have ha : a ∈ closedBall a r := mem_closedBall_self hr.le
    have hbound := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ⟨hinvD,hinvC⟩ hFront (show a ∈ closure (ball a r) by rwa [hcl])
    rw [norm_inv] at hbound
    exact (inv_le_inv₀ (norm_pos_iff.mpr (hne a (hrΩ ha))) hε).mp hbound
  have haΩ := hrΩ (mem_closedBall_self hr.le)
  have hz := ge_of_tendsto (hconv.tendsto_at haΩ).norm hlower
  rw [hzero,norm_zero] at hz
  exact hε.not_ge hz

/-- A locally uniform limit of nowhere-zero holomorphic functions on a
connected open complex domain is identically zero or nowhere zero. -/
theorem barrier_hurwitz_nonvanishing {ι : Type*} {L : Filter ι} [L.NeBot]
    {Ω : Set ℂ} (ho : IsOpen Ω) (hconn : IsPreconnected Ω)
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ᶠ n in L, DifferentiableOn ℂ (F n) Ω)
    (hFn : ∀ᶠ n in L, ∀ z, z ∈ Ω → F n z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F f L Ω) :
    EqOn f 0 Ω ∨ ∀ z ∈ Ω, f z ≠ 0 := by
  have hf := hconv.differentiableOn hF ho
  by_cases hzero : EqOn f 0 Ω
  · exact Or.inl hzero
  · right
    intro a ha
    have hiso : {z | f z ≠ 0} ∈ 𝓝[≠] a := by
      change ∀ᶠ z in 𝓝[≠] a, f z ≠ 0
      by_contra h
      exact hzero ((hf.analyticOnNhd ho).eqOn_zero_of_preconnected_of_frequently_eq_zero
        hconn ha (by simpa only [Filter.Frequently, not_not] using h))
    obtain ⟨r,hr,hrΩ⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ha)
    obtain ⟨s,hs,hsn⟩ := Metric.mem_nhdsWithin_iff.mp hiso
    let δ := min r s / 2
    have hδ : 0 < δ := div_pos (lt_min hr hs) (by norm_num)
    have hdM : δ < min r s := by dsimp [δ]; linarith only [lt_min hr hs]
    have hdR : δ < r := hdM.trans_le (min_le_left _ _)
    have hdS : δ < s := hdM.trans_le (min_le_right _ _)
    apply no_isolated_limit_zero hf hF hFn hconv hδ ((closedBall_subset_ball hdR).trans hrΩ)
    intro z hz
    apply hsn
    exact ⟨sphere_subset_ball hdS hz, fun hza => by
      have heq := mem_sphere.mp hz
      rw [show z = a from hza, dist_self] at heq
      exact hδ.ne heq⟩

open Lean Elab Command in
run_cmd do
  let n := ``barrier_hurwitz_nonvanishing
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
