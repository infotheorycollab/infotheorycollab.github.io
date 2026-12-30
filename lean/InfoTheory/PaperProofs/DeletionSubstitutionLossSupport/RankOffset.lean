import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RankPrefix
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RankResidual
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {n j L : ℕ} {q w : ℝ}
noncomputable section

theorem prefix_ones (u : Word n) (q : ℝ) (hj : j ≤ n) :
    prefixNoise q (fun _ => 1) j u = rank u j - j*q := by
  rw [rank_as_sum u hj]
  simp [prefixNoise,indicatorOf,Finset.sum_sub_distrib,initial_card hj]

theorem prefix_weighted (u x : Word n) (q : ℝ) (hj : j ≤ n) :
    prefixNoise q (indicatorOf x) j u = tally (extract u x) (rank u j) - rank x j * q := by
  rw [tally_rank x u hj,rank_as_sum x hj]
  simp only [prefixNoise,indicatorOf,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]

theorem prefix_diff (u v : Word n) (q t : ℝ) (hw : w ≠ 0) (h : count u = count v) :
    prefixNoise q (fun _ => 1) ⌊t*n⌋₊ u - prefixNoise q (fun _ => 1) ⌊t*n⌋₊ v =
    w * (rounded u t w - rounded v t w) := by
  simp only [prefixNoise,one_mul,rounded,deviation,indicatorOf,prefixSet,h,Finset.sum_sub_distrib]
  rw [← sub_div,mul_div_cancel₀ _ hw]
  ring

def offset (q : ℝ) (t : ℝ) (x u : Word n) (j : ℕ) (y : ℕ) (b : Bool) :=
  prefixNoise q (indicatorOf x) j u - residual (extract u x) (rank u j) y b +
    (prefixNoise q (fun _ => 1) ⌊t*n⌋₊ u - prefixNoise q (fun _ => 1) j u) *
    (if b then 1 else 0)

theorem offset_difference (x u v : Word n) (q t : ℝ) (hw : w ≠ 0)
    (h : count u = count v) (hj : j ≤ n) (y : ℕ) (b : Bool) :
    offset q t x u j y b - offset q t x v j y b =
    tally (extract u x) y - tally (extract v x) y +
      w*(rounded u t w - rounded v t w)*(if b then 1 else 0) := by
  rw [← prefix_diff u v q t hw h]
  simp only [offset,residual,prefix_weighted _ _ q hj,prefix_ones _ q hj]
  ring

def boundaryCharge (q t : ℝ) (x u : Word n) (j y : ℕ) (b : Bool) :=
  |residual (extract u x) (rank u j) y b| +
    |prefixNoise q (fun _ => 1) ⌊t*n⌋₊ u - prefixNoise q (fun _ => 1) j u|

end

run_cmd do
  for result in #[``prefix_ones, ``prefix_weighted, ``prefix_diff, ``offset_difference] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
