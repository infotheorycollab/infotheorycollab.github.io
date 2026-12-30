import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierHalfDomain
import Mathlib.Analysis.Analytic.IsolatedZeros
import Lean.Util.CollectAxioms

/-! The comparison step for the analytic barriers follows from the
actual domain frontier and the real-axis Cauchy–Riemann equations. -/

open Bornology Complex Filter Metric Set

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-- Imaginary positivity at the upper boundary implies monotonicity
along the real section if the function is real on that section. -/
theorem barrier_compare_on_domain {Ω : Set ℂ} (ho : IsOpen Ω) (hb : IsBounded Ω)
    {a b : ℝ} {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g Ω) (hc : ContinuousOn g (closure Ω))
    (hinside : ∀ x ∈ Ioo a b, (x : ℂ) ∈ Ω) (hclose : ∀ x ∈ Icc a b, (x : ℂ) ∈ closure Ω)
    (hr : ∀ z ∈ closure Ω, z.im = 0 → (g z).im = 0)
    (hboundary : ∀ z ∈ frontier Ω, 0 < z.im → 0 ≤ (g z).im) :
    MonotoneOn (fun t : ℝ => (g t).re) (Icc a b) := by
  let U := Ω ∩ {z | 0 < z.im}
  have hUo : IsOpen U := ho.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hsub : U ⊆ Ω := inter_subset_left
  have hcl : closure U ⊆ closure Ω := closure_mono hsub
  have hup : closure U ⊆ {z | 0 ≤ z.im} := closure_minimal
    (fun z hz => show 0 ≤ z.im from (show 0 < z.im from hz.2).le) (isClosed_le continuous_const Complex.continuous_im)
  have hbd (z : ℂ) (hz : z ∈ frontier U) : 0 ≤ (g z).im := by
    have hzcl := frontier_subset_closure hz
    by_cases hm : 0 < z.im
    · have hno : z ∉ Ω := by
        intro hzΩ
        have hzU : z ∈ U := ⟨hzΩ,hm⟩
        exact hz.2 (by simpa only [hUo.interior_eq] using hzU)
      exact hboundary z ⟨hcl hzcl, fun hzint => hno (interior_subset hzint)⟩ hm
    · exact (hr z (hcl hzcl) (le_antisymm (le_of_not_gt hm) (hup hzcl))).ge
  have hnon := barrier_im_nonneg (hb.subset hsub) (hd.mono hsub) (hc.mono hcl) hbd
  exact barrier_real_trace_monotone ho hd hc hinside hclose
    (fun x hx => hr x (hclose x hx) (by simp))
    (fun z hz him => hnon z (subset_closure (show z ∈ U from ⟨hz,him⟩)))

/-- A strict upper-boundary residual at one point gives a strict
comparison between the real endpoints of a nonempty real section. -/
theorem barrier_strict_compare_on_domain {Ω : Set ℂ} (ho : IsOpen Ω) (hb : IsBounded Ω)
    (hconn : IsPreconnected Ω) {a b : ℝ} (hab : a < b)
    {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g Ω) (hc : ContinuousOn g (closure Ω))
    (hinside : ∀ x ∈ Ioo a b, (x : ℂ) ∈ Ω) (hclose : ∀ x ∈ Icc a b, (x : ℂ) ∈ closure Ω)
    (hr : ∀ z ∈ closure Ω, z.im = 0 → (g z).im = 0)
    (hboundary : ∀ z ∈ frontier Ω, 0 < z.im → 0 ≤ (g z).im)
    (hstrict : ∃ z ∈ frontier Ω, 0 < (g z).im) :
    (g (a : ℂ)).re < (g (b : ℂ)).re := by
  have hmon := barrier_compare_on_domain ho hb hd hc hinside hclose hr hboundary
  have ha : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hB : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
  by_contra! he
  have hseg (x : ℝ) (hx : x ∈ Icc a b) : g (x : ℂ) = g (a : ℂ) := by
    apply Complex.ext
    · exact le_antisymm ((hmon hx hB hx.2).trans he) (hmon ha hx hx.1)
    · exact (hr x (hclose x hx) (by simp)).trans (hr a (hclose a ha) (by simp)).symm
  let mid := (a+b)/2
  have ham : a < mid := by dsimp [mid]; linarith only [hab]
  have hmb : mid < b := by dsimp [mid]; linarith only [hab]
  have hm : (mid : ℂ) ∈ Ω := hinside mid ⟨ham,hmb⟩
  have hsub : Complex.ofReal '' Ioo a mid ⊆ {z | g z = g (a : ℂ)} \ {(mid : ℂ)} := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨hseg x ⟨hx.1.le,(hx.2.trans hmb).le⟩,?_⟩
    intro h
    exact hx.2.ne (Complex.ofReal_injective h)
  have hmr : mid ∈ closure (Ioo a mid) := by rw [closure_Ioo ham.ne]; exact ⟨ham.le,le_rfl⟩
  have hmc := image_closure_subset_closure_image Complex.continuous_ofReal (mem_image_of_mem _ hmr)
  have hconst : AnalyticOnNhd ℂ (fun _ : ℂ => g (a : ℂ)) Ω := analyticOnNhd_const
  have hEq := (hd.analyticOnNhd ho).eqOn_of_preconnected_of_mem_closure hconst hconn hm
    (closure_mono hsub hmc)
  obtain ⟨z,hz,hzpos⟩ := hstrict
  have hzEq := hEq.of_subset_closure hc continuousOn_const subset_closure (fun _ h => h)
    (frontier_subset_closure hz)
  rw [hzEq, hr a (hclose a ha) (by simp)] at hzpos
  exact lt_irrefl _ hzpos

open Lean Elab Command in
run_cmd do
  for n in [``barrier_compare_on_domain, ``barrier_strict_compare_on_domain] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
