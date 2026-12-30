import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Channel
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.DensityEntropy
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RowAffinity

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Walsh
open Real InfoTheory Quadratic
variable {n : ℕ} {ρ : ℝ} (P : ProbDist (Word n)) (hr : ρ ∈ Interior)

def negate (n : ℕ) : Equiv.Perm (Word n) :=
  ⟨fun w i => !(w i),fun w i => !(w i),
    by intro w; funext i; simp, by intro w; funext i; simp⟩

def Symmetric := ∀ w, P.pmf (negate n w) = P.pmf w

theorem unbiased (hs : Symmetric P) : Unbiased P := by
  intro i
  have he := Equiv.sum_comp (negate n) (fun w => P.pmf w * sign (w i))
  have hn (w : Word n) : sign (negate n w i) = -sign (w i) := by
    cases h : w i <;> simp [negate,h,sign]
  unfold Symmetric at hs
  simp only [hs,hn,mul_neg,Finset.sum_neg_distrib] at he
  simp only [base,tilted,one_mul]
  linarith

noncomputable def output : ProbDist (Word n) :=
  (((symm ρ ⟨hr.1.le,hr.2.le⟩).power n).joint P).snd

theorem reference (y : Word n) :
    ProbDist.uniform.pmf y = weight (zeroBias (Fin n)) y := by
  simp [ProbDist.uniform,Word,Fintype.card_fun,weight,zeroBias,div_pow]

theorem letter (w y : Bool) : (symm ρ ⟨hr.1.le,hr.2.le⟩).trans w y =
    1/2 * (1+ρ*sign w*sign y) := by
  cases w <;> cases y <;> simp [symm,bsc,zeroBias,sign] <;> ring

theorem factorization (y : Word n) :
    (output P hr).pmf y = ProbDist.uniform.pmf y * mix P ρ Finset.univ (fun _ => 1) y := by
  rw [reference]
  simp only [output,DMC.joint,ProbDist.snd,DMC.power,letter hr,Finset.prod_mul_distrib,
    mix,mul_one,weight,zeroBias,zero_mul,add_zero,Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => mul_left_comm _ _ _

theorem ref_pos (y : Word n) : 0 < ProbDist.uniform.pmf y := by
  simp only [ProbDist.uniform]
  positivity

theorem divergence_eq :
    Translation.cost (output P hr) ProbDist.uniform =
      let d := mix P ρ Finset.univ (fun _ => 1)
      mean (fun y => d y * log (d y)) := by
  dsimp only [Translation.cost,mean,avg]
  apply Finset.sum_congr rfl
  intro y _
  rw [factorization,mul_div_cancel_left₀ _ (ref_pos y).ne',reference,mul_assoc]

/-- Appendix A, equation (walsh). A uniform cubic error constant works
    for the BSC output of every globally sign-symmetric law. -/
theorem symmetric_word (hs : Symmetric P) (hn : (n:ℝ)*ρ^2 ≤ 1) :
    |Translation.cost (output P hr) ProbDist.uniform -
      ρ^4*pairSum P Finset.univ/2| ≤ K*(n*ρ^2)^3 := by
  have hp (y : Word n) : 0 ≤ mix P ρ Finset.univ (fun _ => 1) y := by
    have hh := (output P hr).nonneg y
    rw [factorization] at hh
    exact nonneg_of_mul_nonneg_right hh (ref_pos y)
  rw [divergence_eq]
  simpa only [Finset.card_univ,Fintype.card_fin] using
    short_density P ρ (unbiased P hs) Finset.univ (by simpa using hn) hp

run_cmd do
  for result in #[``unbiased, ``reference, ``letter, ``factorization, ``ref_pos, ``divergence_eq, ``symmetric_word] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Walsh
