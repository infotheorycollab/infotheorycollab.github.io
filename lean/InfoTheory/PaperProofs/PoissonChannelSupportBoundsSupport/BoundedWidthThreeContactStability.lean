import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Stability of a three-contact divergence inequality

Two endpoint slopes and strict interior curvature isolate the three
contacts. Compactness transfers the strict gap away from those contact
neighborhoods.
-/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private theorem eventually_uniform_ball_of_eventually_prod
    {P : ℝ → ℝ → Prop} {a c : ℝ} (h : ∀ᶠ z : ℝ × ℝ in 𝓝 (a, c), P z.1 z.2) :
    ∃ ε > 0, ∀ᶠ u in 𝓝 a, ∀ t ∈ Metric.ball c ε, P u t := by
  rw [nhds_prod_eq, eventually_prod_iff] at h
  obtain ⟨s, hs, t, ht, hst⟩ := h
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hs] with u hu w hw
  exact hst hu (hεt hw)

private theorem ge_of_stationary_of_deriv2_nonpos
    {f : ℝ → ℝ} {s c t : ℝ}
    (hc : c ∈ Icc (t - s) (t + s))
    (hf : ∀ z ∈ Icc (t - s) (t + s), DifferentiableAt ℝ f z)
    (hdf : ∀ z ∈ Icc (t - s) (t + s), DifferentiableAt ℝ (deriv f) z)
    (h2 : ∀ z ∈ Icc (t - s) (t + s), deriv (deriv f) z ≤ 0)
    (h0 : deriv f c = 0) :
    ∀ z ∈ Icc (t - s) (t + s), f z ≤ f c := by
  let B := Icc (t - s) (t + s)
  have hanti : AntitoneOn (deriv f) B := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun z hz => (hdf z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hdf z (interior_subset hz)).differentiableWithinAt)
    (fun z hz => h2 z (interior_subset hz))
  intro z hz
  rcases le_total z c with hzc | hcz
  · have hsub : Icc z c ⊆ B := fun w hw => ⟨hz.1.trans hw.1, hw.2.trans hc.2⟩
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc z c)
      (fun w hw => (hf w (hsub hw)).continuousAt.continuousWithinAt)
      (fun w hw => (hf w (hsub (interior_subset hw))).differentiableWithinAt)
      (fun w hw => by
        have hw' := interior_subset hw
        simpa only [h0] using hanti (hsub hw') hc hw'.2)
    exact hmono ⟨le_rfl, hzc⟩ ⟨hzc, le_rfl⟩ hzc
  · have hsub : Icc c z ⊆ B := fun w hw => ⟨hc.1.trans hw.1, hw.2.trans hz.2⟩
    have hmono := antitoneOn_of_deriv_nonpos (convex_Icc c z)
      (fun w hw => (hf w (hsub hw)).continuousAt.continuousWithinAt)
      (fun w hw => (hf w (hsub (interior_subset hw))).differentiableWithinAt)
      (fun w hw => by
        have hw' := interior_subset hw
        simpa only [h0] using hanti hc (hsub hw') hw'.1)
    exact hmono ⟨le_rfl, hcz⟩ ⟨hcz, le_rfl⟩ hcz

/-- A test curve with the endpoint slope signs, strict central
concavity and the gap between the three contact neighborhoods satisfies
the global divergence inequality. All inputs concern just one curve. -/
theorem threeContact_upperBound
    {f : ℝ → ℝ} {l r c₀ c δ L M R : ℝ}
    (hδL : δ < L) (hδM : δ < M) (hδR : δ < R)
    (hδL' : l ≤ c₀ - δ) (hδR' : c₀ + δ ≤ r)
    (huc : c ∈ Metric.ball c₀ δ)
    (hd : ∀ t ∈ Icc l r, DifferentiableAt ℝ f t)
    (hul : ∀ t ∈ Icc l r, t ∈ Metric.ball l L → deriv f t < 0)
    (hur : ∀ t ∈ Icc l r, t ∈ Metric.ball r R → 0 < deriv f t)
    (hum : ∀ t ∈ Icc l r, t ∈ Metric.ball c₀ M →
      DifferentiableAt ℝ (deriv f) t ∧ deriv (deriv f) t < 0)
    (hu : f c ≤ f l ∧ f r = f l ∧ deriv f c = 0)
    (htK : ∀ t ∈ Icc l r \ (Metric.ball l δ ∪ Metric.ball c₀ δ ∪ Metric.ball r δ), f t ≤ f l) :
    ∀ t ∈ Icc l r, f t ≤ f l := by
  let Bₗ := Metric.ball l δ
  let Bₘ := Metric.ball c₀ δ
  let Bᵣ := Metric.ball r δ
  intro t ht
  by_cases ht' : t ∈ Bₗ ∪ Bₘ ∪ Bᵣ
  · rcases ht' with (htl | htm) | htr
    · have hsub : Icc l t ⊆ Icc l r := fun w hw => ⟨hw.1, hw.2.trans ht.2⟩
      have hh := strictAntiOn_of_deriv_neg (convex_Icc l t)
        (fun w hw => (hd w (hsub hw)).continuousAt.continuousWithinAt)
        (fun w hw => hul w (hsub (interior_subset hw)) (by
          have hw' := interior_subset hw
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hw'.1)]
          have hn := (abs_lt.mp (show |t - l| < δ from htl)).2
          linarith [hw'.2]))
      exact hh.antitoneOn ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    · have hsub : Icc (c₀ - δ) (c₀ + δ) ⊆ Icc l r :=
        fun w hw => ⟨hδL'.trans hw.1, hw.2.trans hδR'⟩
      have hball (w : ℝ) (hw : w ∈ Icc (c₀ - δ) (c₀ + δ)) : w ∈ Metric.ball c₀ M := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
      have hmem (w : ℝ) (hw : w ∈ Bₘ) : w ∈ Icc (c₀ - δ) (c₀ + δ) := by
        have hw' := abs_lt.mp (show |w - c₀| < δ from hw)
        exact ⟨by linarith [hw'.1], by linarith [hw'.2]⟩
      have hh := ge_of_stationary_of_deriv2_nonpos (hmem (c) huc)
        (fun w hw => hd w (hsub hw)) (fun w hw => (hum w (hsub hw) (hball w hw)).1)
        (fun w hw => (hum w (hsub hw) (hball w hw)).2.le) hu.2.2 t (hmem t htm)
      exact hh.trans hu.1
    · have hsub : Icc t r ⊆ Icc l r := fun w hw => ⟨ht.1.trans hw.1, hw.2⟩
      have hh := strictMonoOn_of_deriv_pos (convex_Icc t r)
        (fun w hw => (hd w (hsub hw)).continuousAt.continuousWithinAt)
        (fun w hw => hur w (hsub (interior_subset hw)) (by
          have hw' := interior_subset hw
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hw'.2)]
          have hn := (abs_lt.mp (show |t - r| < δ from htr)).1
          linarith [hw'.1]))
      exact hu.2.1 ▸ hh.monotoneOn ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2
  · exact htK t ⟨ht, ht'⟩

/-- The exact divergence inequality persists on a fixed closed interval
when the middle stationary value stays at or below both endpoint values
and the reference contacts are strict and nondegenerate. -/
theorem threeContact_eventually_upperBound
    {F : ℝ → ℝ → ℝ} {c : ℝ → ℝ} {a l r : ℝ}
    (hl : l < c a) (hr : c a < r) (hc : ContinuousAt c a)
    (hF : ∀ t ∈ Icc l r, ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (a, t))
    (hgap : ∀ t ∈ Icc l r, t ≠ l → t ≠ c a → t ≠ r → F a t < F a l)
    (hdiff : ∀ᶠ u in 𝓝 a, ∀ t ∈ Icc l r, DifferentiableAt ℝ (F u) t)
    (hleft : ∀ᶠ z : ℝ × ℝ in 𝓝 (a, l), deriv (F z.1) z.2 < 0)
    (hright : ∀ᶠ z : ℝ × ℝ in 𝓝 (a, r), 0 < deriv (F z.1) z.2)
    (hmid : ∀ᶠ z : ℝ × ℝ in 𝓝 (a, c a),
      DifferentiableAt ℝ (deriv (F z.1)) z.2 ∧ deriv (deriv (F z.1)) z.2 < 0)
    (hcontacts : ∀ᶠ u in 𝓝 a, F u (c u) ≤ F u l ∧ F u r = F u l ∧ deriv (F u) (c u) = 0) :
    ∀ᶠ u in 𝓝 a, ∀ t ∈ Icc l r, F u t ≤ F u l := by
  obtain ⟨L, hL, hleft⟩ := eventually_uniform_ball_of_eventually_prod
    (P := fun u t => deriv (F u) t < 0) hleft
  obtain ⟨R, hR, hright⟩ := eventually_uniform_ball_of_eventually_prod
    (P := fun u t => 0 < deriv (F u) t) hright
  obtain ⟨M, hM, hmid⟩ := eventually_uniform_ball_of_eventually_prod
    (P := fun u t => DifferentiableAt ℝ (deriv (F u)) t ∧ deriv (deriv (F u)) t < 0) hmid
  let δ := min (min (L / 2) (R / 2)) (min (M / 2) (min ((c a - l) / 2) ((r - c a) / 2)))
  have hδ : 0 < δ := by
    dsimp only [δ]
    simp only [lt_min_iff]
    exact ⟨⟨half_pos hL, half_pos hR⟩, half_pos hM, half_pos (sub_pos.mpr hl), half_pos (sub_pos.mpr hr)⟩
  have hδL : δ < L := by
    have h := (min_le_left _ (min (M / 2) (min ((c a - l) / 2) ((r - c a) / 2)))).trans
      (min_le_left (L / 2) (R / 2))
    linarith
  have hδR : δ < R := by
    have h := (min_le_left _ (min (M / 2) (min ((c a - l) / 2) ((r - c a) / 2)))).trans
      (min_le_right (L / 2) (R / 2))
    linarith
  have hδM : δ < M := by
    have h := (min_le_right (min (L / 2) (R / 2)) _).trans
      (min_le_left (M / 2) (min ((c a - l) / 2) ((r - c a) / 2)))
    linarith
  have hδL' : l ≤ c a - δ := by
    have h := (min_le_right (min (L / 2) (R / 2)) _).trans
      ((min_le_right (M / 2) _).trans (min_le_left ((c a - l) / 2) ((r - c a) / 2)))
    linarith
  have hδR' : c a + δ ≤ r := by
    have h := (min_le_right (min (L / 2) (R / 2)) _).trans
      ((min_le_right (M / 2) _).trans (min_le_right ((c a - l) / 2) ((r - c a) / 2)))
    linarith
  let Bₗ := Metric.ball l δ
  let Bₘ := Metric.ball (c a) δ
  let Bᵣ := Metric.ball r δ
  let K := Icc l r \ (Bₗ ∪ Bₘ ∪ Bᵣ)
  have hK : IsCompact K := isCompact_Icc.diff
    ((Metric.isOpen_ball.union Metric.isOpen_ball).union Metric.isOpen_ball)
  have hstrict : ∀ᶠ u in 𝓝 a, ∀ t ∈ K, F u t < F u l := by
    apply hK.eventually_forall_of_forall_eventually
    intro t ht
    have hne : t ≠ l ∧ t ≠ c a ∧ t ≠ r := by
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> subst t
      · exact ht.2 (Or.inl (Or.inl (Metric.mem_ball_self hδ)))
      · exact ht.2 (Or.inl (Or.inr (Metric.mem_ball_self hδ)))
      · exact ht.2 (Or.inr (Metric.mem_ball_self hδ))
    have hp : ContinuousAt (fun z : ℝ × ℝ => (z.1, l)) (a, t) :=
      continuousAt_fst.prodMk continuousAt_const
    have hfl : ContinuousAt (fun z : ℝ × ℝ => F z.1 l) (a, t) :=
      (hF l ⟨le_rfl, hl.le.trans hr.le⟩).comp_of_eq hp rfl
    exact (hF t ht.1).eventually_lt hfl (hgap t ht.1 hne.1 hne.2.1 hne.2.2)
  have hnear := hc.eventually (Metric.ball_mem_nhds (c a) hδ)
  filter_upwards [hleft, hright, hmid, hcontacts, hstrict, hdiff, hnear]
    with u hul hur hum hu htK hd huc
  exact threeContact_upperBound hδL hδM hδR hδL' hδR' huc hd
    (fun t _ => hul t) (fun t _ => hur t) (fun t _ => hum t) hu
    (fun t ht => (htK t ht).le)

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.threeContact_upperBound,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.threeContact_eventually_upperBound] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
