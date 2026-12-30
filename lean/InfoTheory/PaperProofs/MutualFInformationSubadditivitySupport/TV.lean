import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Witness

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


def tv (x : ℝ) := |x-1|/2

theorem tv_perspective (a v m u : ℝ) (h : 0 < 1+u*m) :
    perspective tv a v m u = |(a-1) + u*(a*v-m)|/2 := by
  rw [perspective,tv,← mul_div_assoc]
  congr 1
  calc
    _ = |(1+u*m)*(a*(1+u*v)/(1+u*m)-1)| := by rw [abs_mul,abs_of_pos h]
    _ = _ := by rw [mul_sub,mul_div_cancel₀ _ h.ne']; congr 1; ring

theorem tv_scalar (a v m t : ℝ) (ht : 0 < t) (hu : t ≤ 1/3)
    (hp : 0 < 1+t*m) (hn : 0 < 1+(-t)*m)
    (h : a = 1 ∨ |a*v-m| ≤ 3*|a-1|) :
    perspective tv a v m t + perspective tv a v m (-t) - 2*perspective tv a v m 0 =
      if a = 1 then t*|v-m| else 0 := by
  rw [tv_perspective _ _ _ _ hp,tv_perspective _ _ _ _ hn,tv_perspective _ _ _ _ (by simp)]
  rcases eq_or_ne a 1 with ha|ha
  · subst a
    simp [abs_mul,abs_of_pos ht]
  rw [if_neg ha]
  have hle : |t*(a*v-m)| ≤ |a-1| := by
    rw [abs_mul,abs_of_pos ht]
    calc
      _ ≤ (1/3) * (3*|a-1|) := mul_le_mul hu (h.resolve_left ha) (abs_nonneg _) (by norm_num)
      _ = _ := by ring

  simp only [neg_mul,zero_mul,add_zero]
  rcases le_total 0 (a-1) with e|e
  · rw [abs_of_nonneg e,abs_le] at hle
    rw [abs_of_nonneg e,abs_of_nonneg (by linarith : 0 ≤ a-1+t*(a*v-m)),
      abs_of_nonneg (by linarith : 0 ≤ a-1+ -(t*(a*v-m)))]
    ring
  · rw [abs_of_nonpos e,abs_le] at hle
    rw [abs_of_nonpos e,abs_of_nonpos (by linarith : a-1+t*(a*v-m) ≤ 0),
      abs_of_nonpos (by linarith : a-1+ -(t*(a*v-m)) ≤ 0)]
    ring

open Lean in
run_cmd do
  for n in #[``tv, ``tv_perspective, ``tv_scalar] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
