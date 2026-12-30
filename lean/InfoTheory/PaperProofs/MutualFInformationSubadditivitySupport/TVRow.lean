import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.TV

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


theorem tv_row (p : Law X) (A v : X → ℝ) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1/3)
    (hp : 0 < 1+t*cross p A v) (hn : 0 < 1+(-t)*cross p A v)
    (h : ∀ x, A x = 1 ∨ |A x*v x-cross p A v| ≤ 3*|A x-1|) :
    row tv p A v t + row tv p A v (-t) - 2*row tv p A v 0 =
      p.E (fun x => if A x = 1 then t*|v x-cross p A v| else 0) := by
  unfold row
  rw [← p.add,← p.mul,← p.sub]
  exact p.congr fun x _ => tv_scalar _ _ _ _ ht hu hp hn (h x)

namespace Corner

theorem lo_tv {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/3) :
    row tv prior lo pulse t + row tv prior lo pulse (-t) - 2*row tv prior lo pulse 0 =
      33/500 * t := by
  rw [tv_row _ _ _ _ ht hu (by rw [cross_lo];linarith) (by rw [cross_lo];linarith) (by
    intro i
    rw [cross_lo]
    fin_cases i <;> norm_num [lo,pulse,abs_of_pos,abs_of_neg])]
  rw [cross_lo]
  norm_num [Law.E,lo,pulse,prior,Fin.sum_univ_four,abs_of_pos,abs_of_neg]
  ring

theorem hi_tv {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/3) :
    row tv prior hi pulse t + row tv prior hi pulse (-t) - 2*row tv prior hi pulse 0 =
      13/375 * t := by
  rw [tv_row _ _ _ _ ht hu (by rw [cross_hi];linarith) (by rw [cross_hi];linarith) (by
    intro i
    rw [cross_hi]
    fin_cases i <;> norm_num [hi,pulse,abs_of_pos,abs_of_neg])]
  rw [cross_hi]
  norm_num [Law.E,hi,pulse,prior,Fin.sum_univ_four,abs_of_pos,abs_of_neg]
  ring

theorem one_tv {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/3) :
    row tv prior (fun _ => 1) pulse t + row tv prior (fun _ => 1) pulse (-t) = t/25 := by
  have h := tv_row prior (fun _ => 1) pulse t ht hu
    (by simp [cross,mean]) (by simp [cross,mean]) (fun _ => Or.inl rfl)
  have hz : row tv prior (fun _ => 1) pulse 0 = 0 := by simp [row,tv,perspective]
  rw [hz,mul_zero,sub_zero] at h
  rw [h]
  simp [cross,mean,prior.mul,abs_mean]
  ring
end Corner

open Lean in
run_cmd do
  for n in #[``tv_row, ``Corner.lo_tv, ``Corner.hi_tv, ``Corner.one_tv] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
