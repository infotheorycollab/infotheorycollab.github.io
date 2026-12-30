import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.CropRows
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.OutputTest
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameWeight
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory Real
variable {α : Type} [Fintype α] {n m h : ℕ} {ρ q μ : ℝ}
noncomputable section

structure Guess (α : Type) (m : ℕ) where
  law : α → ProbDist (Word m)
  pos : ∀ i y, 0 < (law i).pmf y

def Guess.mean (Q : Guess α m) (P : ProbDist α) : ProbDist (Word m) where
  pmf y := ∑ i, P.pmf i * (Q.law i).pmf y
  nonneg _ := Finset.sum_nonneg fun i _ => mul_nonneg (P.nonneg i) (Q.pos _ _).le
  sum_one := by rw [Finset.sum_comm]; simp only [← Finset.mul_sum,ProbDist.sum_one,mul_one]

theorem Guess.mean_pos (Q : Guess α m) (P : ProbDist α) (y : Word m) :
    0 < (Q.mean P).pmf y := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < P.pmf i := by
    by_contra! h
    have := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    rw [P.sum_one] at this
    norm_num at this
  exact (mul_pos hi (Q.pos i y)).trans_le (Finset.single_le_sum (s := Finset.univ)
    (fun j _ => mul_nonneg (P.nonneg j) (Q.pos j y).le) (Finset.mem_univ _))

def matched (P : ProbDist α) (Q : ∀ j, Guess α (h*j-h)) (hμ : 0 < μ) (c : ℕ) :
    BlockTest P n h where
  eval j i l := prefixWeight μ c j *
    (((Q j).law i).pmf (parse _ l) / ((Q j).mean P).pmf (parse _ l))
  pos j i l := mul_pos (prefixWeight_pos hμ _ _) (div_pos ((Q j).pos i _) ((Q j).mean_pos _ _))
  total g := by
    refine le_trans (le_of_eq ?_) (prefixWeight_sum hμ (n+h) c)
    apply Finset.sum_congr rfl
    intro j _
    simp only [mul_left_comm (P.pmf _) (prefixWeight _ _ _),← Finset.mul_sum,
      ← mul_div_assoc,← Finset.sum_div]
    rw [show ∑ i, P.pmf i * ((Q j).law i).pmf (parse _ (g j)) =
      ((Q j).mean P).pmf (parse _ (g j)) by rfl,
      mul_div_cancel_right₀ _ ((Q j).mean_pos _ _).ne']

def ratio (Q : Guess α m) (P : ProbDist α) (y : Word m) :=
  log ((Q.mean P).pmf y / ProbDist.uniform.pmf y)

theorem ratio_test (Q : Guess α m) (P : ProbDist α) {a : ℕ} (ha : m = 0 ∨ a+m ≤ n)
    (p : ProbDist (Word n)) (hp : ∀ y, 0 < p.pmf y) :
    (∑ y, p.pmf y * ratio Q P (segment a m y)) ≤ cost p ProbDist.uniform := by
  have hs : ∑ y : Word n, ProbDist.uniform.pmf y * exp (ratio Q P (segment a m y)) = 1 := by
    rw [segment_uniform ha (fun z => exp (ratio Q P z))]
    simp only [ratio,exp_log (div_pos (Q.mean_pos P _) (uniform_pos _)),
      mul_div_cancel₀ _ (uniform_pos _).ne',ProbDist.sum_one]
  have hv := variational_score p hp (fun y => ratio Q P (segment a m y))
  simpa only [normScore,hs,add_sub_cancel_right] using hv

theorem matched_identity (hr : ρ ∈ Interior) (x : Word m) (P : ProbDist α)
    (Q : Guess α m) (i : α) {w : ℝ} (hw : 0 < w) :
    ∑ y, (row hr x).pmf y * log (w*((Q.law i).pmf y/(Q.mean P).pmf y)) =
      log w + m*revealed ρ - cost (row hr x) (Q.law i) -
        ∑ y, (row hr x).pmf y * ratio Q P y := by
  have he (y) : log (w*((Q.law i).pmf y/(Q.mean P).pmf y)) =
      log w + log ((Q.law i).pmf y/ProbDist.uniform.pmf y) - ratio Q P y := by
    have hp := Q.pos i y
    have hm := Q.mean_pos P y
    have hu := uniform_pos y
    rw [log_mul hw.ne' (div_pos hp hm).ne',log_div hp.ne' hm.ne',log_div hp.ne' hu.ne',
      ratio,log_div hm.ne' hu.ne']
    ring
  simp only [he,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.sum_mul,ProbDist.sum_one,one_mul]
  rw [radial hr x (Q.law i) (Q.pos i)]
  ring

end

run_cmd do
  for result in #[``Guess.mean_pos, ``matched, ``ratio_test, ``matched_identity] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
