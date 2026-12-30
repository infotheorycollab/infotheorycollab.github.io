import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Slice
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT

/-- Optimizing fidelity minus a quadratic penalty replaces sampling and an
asymptotic typicality argument by one finite induction. -/
theorem select_slice (p q r w : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) (n : ℕ) (c : ℕ → ℝ) (z : ℝ) :
    ∃ e ≤ n, expect (n-e) ((slice q)^[e] c) p - w*(z+e-n*r)^2 ≥
      expect n c ((1-r)*p+r*q) - w*(z^2+n*r*(1-r)) := by
  induction n generalizing c z with
  | zero =>
    exact ⟨0,le_rfl,by simp [expect]⟩
  | succ n ih =>
    let P := (1-r)*p+r*q
    let A := expect n (slice p c) P - w*((z-r)^2+n*r*(1-r))
    let B := expect n (slice q c) P - w*((z+1-r)^2+n*r*(1-r))
    have he : expect (n+1) c ((1-r)*p+r*q) - w*(z^2+(↑(n+1):ℝ)*r*(1-r)) =
        (1-r)*A+r*B := by
      rw [mixture]
      unfold A B P
      push_cast
      ring
    rw [he]
    rcases le_total B A with h|h
    · obtain ⟨e,hne,he'⟩ := ih (slice p c) (z-r)
      refine ⟨e,by omega,?_⟩
      rw [slice_iterate,slice_expect] at he'
      rw [show n+1-e = n-e+1 by omega,Nat.cast_add,Nat.cast_one,
        show z+e-((n:ℝ)+1)*r = z-r+e-n*r by ring]
      apply le_trans _ he'
      change (1-r)*A+r*B ≤ A
      nlinarith [mul_nonneg hr (sub_nonneg.mpr h)]
    obtain ⟨e,hne,he'⟩ := ih (slice q c) (z+1-r)
    refine ⟨e+1,by omega,?_⟩
    rw [Function.iterate_succ_apply,Nat.succ_sub_succ,Nat.cast_add,Nat.cast_add,Nat.cast_one,
      show z+((e:ℝ)+1)-((n:ℝ)+1)*r = z+1-r+e-n*r by ring]
    apply le_trans _ he'
    change (1-r)*A+r*B ≤ B
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]

/-- Deterministic concentration with a simultaneous fidelity guarantee. -/
theorem slice_choice (p q r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) (n : ℕ) (c : ℕ → ℝ)
    (hc : ∀ e ≤ n, expect (n-e) ((slice q)^[e] c) p ≤ 1) :
    ∃ e ≤ n, let E := expect (n-e) ((slice q)^[e] c) p
             let d := 1-expect n c ((1-r)*p+r*q)+1/n
             1-d ≤ E ∧ ((e:ℝ)-n*r)^2 ≤ n^2*d := by
  rcases n.eq_zero_or_pos with h|h
  · refine ⟨0,by omega,?_⟩
    subst n
    simp [expect]
  have hn : 0 < (n:ℝ) := by exact_mod_cast h
  obtain ⟨e,he,ht⟩ := select_slice p q r (1/(n:ℝ)^2) hr hu n c 0
  refine ⟨e,he,?_⟩
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at ht
  have hh : (1/(n:ℝ)^2)*(n*r*(1-r)) ≤ 1/n := by
    field_simp
    nlinarith
  constructor
  · linarith [mul_nonneg (by positivity : (0:ℝ) ≤ 1/(n:ℝ)^2)
        (sq_nonneg ((e:ℝ)-n*r))]
  rw [← div_le_iff₀' (by positivity : (0:ℝ) < (n:ℝ)^2)]
  linarith [hc e he,show (1/(n:ℝ)^2)*((e:ℝ)-n*r)^2 = ((e:ℝ)-n*r)^2/n^2 by ring]

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.select_slice, ``PPT.slice_choice] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
