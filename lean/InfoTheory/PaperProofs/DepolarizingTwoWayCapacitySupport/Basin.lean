import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Entry
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Bell
open Filter Topology

/-- The face part of the finite checks in verify_tracking.py. -/
structure FaceData : Prop where
  entry : (step^[10] (werner 0)).Y ≤ 0.008
  boxes : ∀ x : Bell, x.face → x.Y ≤ 0.008 → x.gram ∧ x.f11^2+x.f21^2 ≤ 100

theorem on_face (n : ℕ) : (step^[n] (werner 0)).face := by
  induction n with
  | zero => norm_num [face,werner]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_face ih

theorem geometric (h : FaceData) {x : Bell} (hf : x.face) (hy : x.Y ≤ 0.008) (n : ℕ) :
    (step^[n] x).Y ≤ 0.95^n * 0.008 := by
  induction n generalizing x with
  | zero => simpa using hy
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have ht := ih hf hy
    have h1 := ht.trans (show (0.95:ℝ)^n * 0.008 ≤ 0.008 from
      mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
    have h2 : (step^[n] x).face := by
      clear ih ht h1
      induction n with
      | zero => exact hf
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact step_face ih
    have h3 : (step^[n] x).U = 0 := by rw [U,h2.1,sub_self]
    obtain ⟨hg,hh⟩ := h.boxes _ h2 h1
    have he := contract h2.simplex h3.ge hg hh
    rw [h3] at he
    rw [pow_succ]
    linarith

/-- Exponential convergence in the adapted norm on the face. -/
theorem basin (h : FaceData) :
    ∀ n : ℕ, (step^[n+10] (werner 0)).Y ≤ 0.95^n * 0.008 := by
  intro n
  rw [Function.iterate_add_apply]
  exact geometric h (on_face 10) h.entry n

theorem face_limit (h : FaceData) :
    Tendsto (fun n : ℕ => (step^[n+10] (werner 0)).Y) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 0.95) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n : ℕ => (0.95:ℝ)^n * 0.008) atTop (𝓝 0) by
      simpa using ht.mul_const (0.008:ℝ)) (fun _ => Y_nonneg _) (basin h)

end Bell

open Lean in
run_cmd do
  for n in #[``Bell.on_face, ``Bell.geometric, ``Bell.basin, ``Bell.face_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
