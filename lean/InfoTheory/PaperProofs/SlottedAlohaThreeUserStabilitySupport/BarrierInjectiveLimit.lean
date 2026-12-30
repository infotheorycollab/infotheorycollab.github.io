import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierHurwitz
import Lean.Util.CollectAxioms

/-! A locally uniform holomorphic limit of injective functions is
injective, unless it is constant. -/

open Complex Filter Metric Set
open scoped Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

theorem barrier_injective_or_constant_of_limit {ι : Type*} {L : Filter ι} [L.NeBot]
    {Ω : Set ℂ} (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hd : ∀ᶠ i in L, DifferentiableOn ℂ (F i) Ω)
    (hi : ∀ᶠ i in L, InjOn (F i) Ω)
    (hconv : TendstoLocallyUniformlyOn F f L Ω) :
    (∃ c, EqOn f (fun _ => c) Ω) ∨ InjOn f Ω := by
  by_cases hconst : ∃ c, EqOn f (fun _ => c) Ω
  · exact Or.inl hconst
  right
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  let δ := min r (dist y x)
  have hδ : 0 < δ := lt_min hr (dist_pos.mpr (Ne.symm hne))
  have hδsub : ball x δ ⊆ Ω := (ball_subset_ball (min_le_left _ _)).trans hsub
  have hyoutside : y ∉ ball x δ := fun h => (mem_ball.mp h).not_ge (min_le_right _ _)
  let G := fun i z => F i z - F i y
  let g := fun z => f z - f y
  have hG : TendstoLocallyUniformlyOn G g L (ball x δ) := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr
    intro K hK hcomp
    have hKU := hK.trans hδsub
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp hconv K hKU hcomp
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hhalf : 0 < ε/2 := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε/2) hhalf,
      Metric.tendsto_nhds.mp (hconv.tendsto_at hy) (ε/2) hhalf] with i hiK hiy
    intro z hz
    have hiz := hiK z hz
    rw [dist_eq_norm] at hiz hiy ⊢
    have he : g z-G i z = (f z-F i z)+(F i y-f y) := by dsimp [g,G]; ring
    rw [he]
    exact (norm_add_le _ _).trans_lt (by linarith only [hiz,hiy])
  have hD : ∀ᶠ i in L, DifferentiableOn ℂ (G i) (ball x δ) :=
    hd.mono fun i h => (h.mono hδsub).sub_const (F i y)
  have hN : ∀ᶠ i in L, ∀ z, z ∈ ball x δ → G i z ≠ 0 :=
    hi.mono fun i h z hz he => hyoutside ((h (hδsub hz) hy (sub_eq_zero.mp he)) ▸ hz)
  rcases barrier_hurwitz_nonvanishing isOpen_ball (convex_ball x δ).isPreconnected hD hN hG with h | h
  · have ha := (hconv.differentiableOn hd ho).analyticOnNhd ho
    have hball : ∀ᶠ z in 𝓝[≠] x, z ∈ ball x δ := nhdsWithin_le_nhds (ball_mem_nhds x hδ)
    have hloc : ∀ᶠ z in 𝓝[≠] x, f z = f y := hball.mono fun z hz =>
      sub_eq_zero.mp (h hz)
    exact hconst ⟨f y, ha.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hc hx hloc.frequently⟩
  · exact h x (mem_ball_self hδ) (sub_eq_zero.mpr hxy)

open Lean Elab Command in
run_cmd do
  let n := ``barrier_injective_or_constant_of_limit
  let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless axioms.isEmpty do
    throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
