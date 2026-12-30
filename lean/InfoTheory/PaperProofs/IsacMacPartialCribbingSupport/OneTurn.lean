import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.ClosedBound
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set
namespace Process
variable {L : Type} [Fintype L] {t : ℕ} (P : Process L t)

theorem one_turn (P : Process L 1) {x : Point} (hx : P.fits x) :
    1/4 ≤ distortion x := by
  rw [← P.cross 1 le_rfl]
  apply le_trans _ hx.2
  apply P.mono
  intro l _
  have h := P.turn 0 (by decide) l
  rw [P.p0,P.q0] at h
  have hk := loss_nn (P.rangeP 1 l) (P.rangeQ 1 l)
  have hj := loss_nn (P.rangeQ 1 l) (P.rangeP 1 l)
  unfold err
  rcases h with h|h
  · rw [h]
    rw [h] at hk
    rw [show loss (P.q 1 l) (1/2) = P.q 1 l * (1/2) by norm_num [loss]]
    linarith only [hk]
  rw [h]
  rw [h] at hj
  rw [show loss (P.p 1 l) (1/2) = P.p 1 l * (1/2) by norm_num [loss]]
  linarith only [hj]

end Process

def paths (t : ℕ) : Set Point := {x | ∃ (n : ℕ) (P : Process (Fin n) t), P.fits x}

theorem no_single {x : Point} (h : x ∈ closure (paths 1)) : 1/4 ≤ distortion x := by
  have hs : paths 1 ⊆ {p | 1/4 ≤ distortion p} := by
    rintro _ ⟨_,P,hP⟩
    exact P.one_turn hP
  exact closure_minimal hs (isClosed_le continuous_const (by unfold distortion; fun_prop)) h

theorem finite_gap {t : ℕ} (ht : 0 < t) {r s : ℝ} (h : (r,s,0,0) ∈ closure (paths t)) :
    r+s ≤ starRate - 9/(256*(t:ℝ)^2*log 2) := by
  have hs : paths t ⊆ relaxed (coeff/(t:ℝ)^2) := by
    rintro _ ⟨n,P,hP⟩
    exact ⟨t,n,P,hP,P.drop ht⟩
  have hh := closed_bound (div_nonneg coeff_pos.le (sq_nonneg _)) (closure_mono hs h)
  rw [le_sub_iff_add_le,show 9/(256*(t:ℝ)^2*log 2) = coeff/(t:ℝ)^2/32 by unfold coeff; ring]
  exact hh

theorem any_length {r s : ℝ} (h : (r,s,0,0) ∈ closure (⋃ t, paths t)) :
    r+s ≤ starRate := by
  have hs : (⋃ t, paths t) ⊆ relaxed 0 := by
    intro x hx
    obtain ⟨t,n,P,hP⟩ := mem_iUnion.mp hx
    exact ⟨t,n,P,hP,by simpa [Process.priced] using P.uniform_bound⟩
  simpa using closed_bound le_rfl (closure_mono hs h)

open Lean in
run_cmd do
  for n in #[``Process.one_turn, ``no_single, ``finite_gap, ``any_length] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
