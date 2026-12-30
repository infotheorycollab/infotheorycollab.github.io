import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricGraphDomain
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricPoissonArcEmbedding

/-! The explicit graph domain enclosed by the symmetric Poisson kernel
curve, with the real-axis endpoints at zero and one. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Metric Set

def symmetricPoissonGraphU (lam s x : ℝ) : ℝ :=
  (Real.exp (2 * lam * (1 - x)) - 1) / (2 * s)

def symmetricPoissonGraphHeight (lam s x : ℝ) : ℝ :=
  let X := max 0 (min 1 x)
  Real.sqrt (X / (1 + symmetricPoissonGraphU lam s X) - X ^ 2)

private theorem poisson_graph_U_interior {lam s x : ℝ} (hl : 0 < lam) (hs : 0 < s)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    symmetricPoissonGraphU lam s x ∈ Ioo 0 (poissonArcEndpoint lam s) := by
  have hd : 0 < 2 * s := by positivity
  constructor
  · apply div_pos _ hd
    apply sub_pos.mpr
    exact Real.one_lt_exp_iff.mpr (mul_pos (mul_pos (by norm_num) hl) (sub_pos.mpr hx.2))
  · unfold symmetricPoissonGraphU poissonArcEndpoint
    rw [div_lt_div_iff_of_pos_right hd, sub_lt_sub_iff_right, Real.exp_lt_exp]
    nlinarith only [mul_pos hl hx.1]

private theorem poisson_graph_X_U {lam s x : ℝ} (hl : 0 < lam) (hs : 0 < s) :
    poissonArcX lam s (symmetricPoissonGraphU lam s x) = x := by
  have he : 1 + 2 * s * symmetricPoissonGraphU lam s x = Real.exp (2 * lam * (1 - x)) := by
    unfold symmetricPoissonGraphU
    field_simp [hs.ne']
    ring
  unfold poissonArcX
  rw [he, Real.log_exp]
  field_simp [hl.ne']
  ring

/-- The actual Poisson kernel arcs enclose an open simply connected
domain with the analytic comparison endpoints on its real boundary. -/
theorem symmetric_poisson_graph_domain {lam s : ℝ} (hl : 0 < lam) (hls : lam < s)
    (hl1 : lam ≤ 1) :
    let Y := symmetricPoissonGraphHeight lam s
    Continuous Y ∧ Y 0 = 0 ∧ Y 1 = 0 ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < Y x) ∧
      IsOpen (symmetricGraphDomain Y) ∧ IsSimplyConnected (symmetricGraphDomain Y) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, (x : ℂ) ∈ symmetricGraphDomain Y) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ closure (symmetricGraphDomain Y)) ∧
      frontier (symmetricGraphDomain Y) = {z | z.re ∈ Icc (0 : ℝ) 1 ∧ |z.im| = Y z.re} ∧
      (∀ x ∈ Ioo 0 1, poissonArcPoint lam s (symmetricPoissonGraphU lam s x) =
        (x : ℂ) + (Y x : ℂ) * I) := by
  let Y := symmetricPoissonGraphHeight lam s
  let X := fun x : ℝ => max 0 (min 1 x)
  have hs := hl.trans hls
  have hX : Continuous X := continuous_const.max (continuous_const.min continuous_id)
  have hXU (x : ℝ) : X x ≤ 1 := max_le zero_le_one (min_le_left ..)
  have hXid (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : X x = x := by
    dsimp only [X]
    rw [min_eq_right hx.2, max_eq_right hx.1]
  have hU (x : ℝ) : 0 ≤ symmetricPoissonGraphU lam s (X x) := by
    unfold symmetricPoissonGraphU
    apply div_nonneg _ (by positivity)
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr
      (by positivity [sub_nonneg.mpr (hXU x)]))
  have hYU : Continuous (fun x => symmetricPoissonGraphU lam s (X x)) := by
    unfold symmetricPoissonGraphU
    fun_prop
  have hY : Continuous Y :=
    Real.continuous_sqrt.comp
      ((hX.div (continuous_const.add hYU) (fun x => by
        change 1 + symmetricPoissonGraphU lam s (X x) ≠ 0
        linarith [hU x])).sub (hX.pow 2))
  have hY0 : Y 0 = 0 := by
    simp [Y, symmetricPoissonGraphHeight]
  have hY1 : Y 1 = 0 := by
    simp [Y, symmetricPoissonGraphHeight, symmetricPoissonGraphU]
  obtain ⟨_, _, _, hq⟩ := symmetric_poisson_arc_coordinates hl hls hl1
  have hYpos (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < Y x := by
    have hu := poisson_graph_U_interior hl hs hx
    obtain ⟨_, _, hrad⟩ := hq _ hu
    rw [poisson_graph_X_U hl hs] at hrad
    change 0 < Real.sqrt (X x / (1 + symmetricPoissonGraphU lam s (X x)) - (X x)^2)
    rw [hXid x ⟨hx.1.le, hx.2.le⟩]
    exact Real.sqrt_pos.mpr hrad
  refine ⟨hY, hY0, hY1, hYpos, symmetricGraphDomain_open Y hY,
    symmetricGraphDomain_simplyConnected Y hY hYpos, ?_, ?_,
    symmetricGraphDomain_frontier Y hY hY0 hY1 hYpos, ?_⟩
  · intro x hx
    simpa only [symmetricGraphDomain, mem_setOf_eq, ofReal_re, ofReal_im, abs_zero] using
      And.intro hx (hYpos x hx)
  · intro x hx
    rw [symmetricGraphDomain_closure Y hY hY0 hY1 hYpos]
    refine ⟨by simpa only [ofReal_re] using hx, ?_⟩
    simp only [ofReal_im, abs_zero, ofReal_re]
    rcases eq_or_lt_of_le hx.1 with heq | hlt
    · rw [← heq, hY0]
    rcases eq_or_lt_of_le hx.2 with heq | hlt'
    · rw [heq, hY1]
    exact (hYpos x ⟨hlt, hlt'⟩).le
  · intro x hx
    unfold poissonArcPoint
    rw [poisson_graph_X_U hl hs]
    change _ = (x : ℂ) + (Real.sqrt (X x / (1 + symmetricPoissonGraphU lam s (X x)) - (X x)^2) : ℂ) * I
    rw [hXid x ⟨hx.1.le, hx.2.le⟩]
    exact (re_add_im _).symm

open Lean Elab Command in
run_cmd do
  let n := ``symmetric_poisson_graph_domain
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
