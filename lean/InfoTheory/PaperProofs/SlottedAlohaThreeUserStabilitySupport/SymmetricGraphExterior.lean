import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricGraphDomain

/-! The frontier of a symmetric positive graph is approached from
outside, and the arc radius bound controls the whole closed lens. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex Filter Metric Set
open scoped Topology

theorem symmetric_graph_frontier_exterior {Y : ℝ → ℝ} (hY : Continuous Y)
    (h0 : Y 0 = 0) (h1 : Y 1 = 0)
    (hp : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < Y x) :
    frontier (symmetricGraphDomain Y) ⊆ closure (closure (symmetricGraphDomain Y))ᶜ := by
  intro z hz
  rw [symmetricGraphDomain_frontier Y hY h0 h1 hp] at hz
  rw [symmetricGraphDomain_closure Y hY h0 h1 hp]
  let ε : ℝ := if 0 ≤ z.im then 1 else -1
  let f : ℝ → ℂ := fun t => z + ((ε * t : ℝ) : ℂ) * I
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hf0 : f 0 = z := by simp [f]
  have ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 z) := hf0 ▸
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
  have ht0 : 0 < t := ht
  have hRe : (f t).re = z.re := by simp [f, mul_re]
  have hIm : (f t).im = z.im + ε*t := by simp [f, mul_im]
  intro h
  have hb := h.2
  rw [hRe, hIm, ← hz.2] at hb
  by_cases hi : 0 ≤ z.im
  · have hh : 0 ≤ z.im + ε*t := by simp [ε, hi]; exact add_nonneg hi ht0.le
    rw [abs_of_nonneg hh, abs_of_nonneg hi] at hb
    simp [ε, hi] at hb
    exact ht0.not_ge hb
  · have hn : z.im < 0 := lt_of_not_ge hi
    have hh : z.im + ε*t ≤ 0 := by simpa [ε, hi] using hn.le.trans ht0.le
    rw [abs_of_nonpos hh, abs_of_nonpos hn.le] at hb
    simp [ε, hi] at hb
    exact ht0.not_ge hb

theorem symmetric_graph_closed_unit_disk {Y : ℝ → ℝ}
    (hp : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < Y x)
    (hcap : ∀ x ∈ Ioo (0 : ℝ) 1, Y x^2 + x^2 < x) :
    symmetricGraphDomain Y ⊆ ball (0 : ℂ) 1 ∧
    closure (symmetricGraphDomain Y) ⊆ closedBall (0 : ℂ) 1 := by
  have h : symmetricGraphDomain Y ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    have hz' : z.re ∈ Ioo (0 : ℝ) 1 ∧ |z.im| < Y z.re := hz
    have hs : z.im^2 < (Y z.re)^2 := by
      have hh := (sq_lt_sq₀ (abs_nonneg z.im) (hp z.re hz'.1).le).2 hz'.2
      simpa only [sq_abs] using hh
    have hn : Complex.normSq z < 1 := by
      rw [Complex.normSq_apply]
      nlinarith only [hs, hcap z.re hz'.1, hz'.1.2]
    rw [Complex.normSq_eq_norm_sq] at hn
    exact mem_ball_zero_iff.mpr (by nlinarith only [hn, norm_nonneg z])
  exact ⟨h, closure_minimal (h.trans ball_subset_closedBall) isClosed_closedBall⟩

open Lean Elab Command in
run_cmd do
  for n in [``symmetric_graph_frontier_exterior, ``symmetric_graph_closed_unit_disk] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
