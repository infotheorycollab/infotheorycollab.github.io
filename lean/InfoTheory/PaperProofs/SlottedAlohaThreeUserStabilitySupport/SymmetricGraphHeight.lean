import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricGraphDomain
import Mathlib.Topology.Order.IntermediateValue

/-! Reparametrize a symmetric kernel arc by its real coordinate and
extend its height continuously to the entire real axis. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Set

theorem symmetric_graph_height_of_decreasing_arc {U : ℝ} (hU : 0 < U) {X Y : ℝ → ℝ}
    (hX : ContinuousOn X (Icc (0 : ℝ) U)) (hXd : StrictAntiOn X (Icc 0 U))
    (hX0 : X 0 = 1) (hXU : X U = 0)
    (hY : ContinuousOn Y (Icc (0 : ℝ) U)) (hY0 : Y 0 = 0) (hYU : Y U = 0)
    (hYp : ∀ u ∈ Ioo 0 U, 0 < Y u) :
    ∃ H : ℝ → ℝ,
      Continuous H ∧ H 0 = 0 ∧ H 1 = 0 ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < H x) ∧
      ∀ u ∈ Icc (0 : ℝ) U, H (X u) = Y u := by
  let I := Icc (0 : ℝ) U
  let J := Icc (0 : ℝ) 1
  have hXI (u : ℝ) (hu : u ∈ I) : X u ∈ J := by
    have h0 := hXd.antitoneOn (left_mem_Icc.mpr hU.le) hu hu.1
    have h1 := hXd.antitoneOn hu (right_mem_Icc.mpr hU.le) hu.2
    rw [hX0] at h0
    rw [hXU] at h1
    exact ⟨h1, h0⟩
  let f : I → J := fun u => ⟨X u, hXI u u.2⟩
  have hf : Continuous f :=
    (continuousOn_iff_continuous_restrict.mp hX).subtype_mk _
  have hfi : Function.Injective f := by
    intro u v he
    apply Subtype.ext
    exact hXd.injOn u.2 v.2 (congrArg Subtype.val he)
  have hfs : Function.Surjective f := by
    intro x
    have hx : (x : ℝ) ∈ X '' Icc 0 U := by
      apply intermediate_value_Icc' hU.le hX
      simpa only [hX0, hXU] using x.2
    obtain ⟨u, hu, hux⟩ := hx
    exact ⟨⟨u, hu⟩, Subtype.ext hux⟩
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : I ≃ₜ J :=
    (Equiv.ofBijective f ⟨hfi, hfs⟩).toHomeomorphOfContinuousClosed hf hf.isClosedMap
  let clamp : ℝ → J := fun x =>
    ⟨max 0 (min 1 x), ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩⟩
  have hc : Continuous clamp :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  let H := fun x => Y (e.symm (clamp x))
  have hH : Continuous H := (continuousOn_iff_continuous_restrict.mp hY).comp
    (e.symm.continuous.comp hc)
  have hEq (u : ℝ) (hu : u ∈ I) : H (X u) = Y u := by
    have he : clamp (X u) = e ⟨u, hu⟩ := by
      apply Subtype.ext
      change max 0 (min 1 (X u)) = X u
      rw [min_eq_right (hXI u hu).2, max_eq_right (hXI u hu).1]
    change Y (e.symm (clamp (X u))) = Y u
    rw [he, e.symm_apply_apply]
  refine ⟨H, hH, ?_, ?_, ?_, hEq⟩
  · simpa only [hXU, hYU] using hEq U (right_mem_Icc.mpr hU.le)
  · simpa only [hX0, hY0] using hEq 0 (left_mem_Icc.mpr hU.le)
  intro x hx
  obtain ⟨u, hu⟩ := hfs ⟨x, ⟨hx.1.le, hx.2.le⟩⟩
  have hux : X (u : ℝ) = x := congrArg Subtype.val hu
  have hu0 : 0 < (u : ℝ) := by
    rcases eq_or_lt_of_le u.2.1 with he | he
    · rw [← he, hX0] at hux
      linarith [hx.2]
    · exact he
  have huU : (u : ℝ) < U := by
    rcases eq_or_lt_of_le u.2.2 with he | he
    · rw [he, hXU] at hux
      linarith [hx.1]
    · exact he
  rw [← hux, hEq _ u.2]
  exact hYp _ ⟨hu0, huU⟩

open Lean Elab Command in
run_cmd do
  let n := ``symmetric_graph_height_of_decreasing_arc
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
