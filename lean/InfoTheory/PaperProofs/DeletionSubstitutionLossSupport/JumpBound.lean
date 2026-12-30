import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RankOffset
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {n j k L : ℕ} {q w : ℝ}
noncomputable section

def amount (q t : ℝ) (x u : Word n) (j k y L : ℕ) (b c : Bool) :=
  boundaryCharge q t x u j y b + |residual (extract u x) (rank u k) (y+L) c| +
    |prefixNoise q (fun _ => 1) k u - prefixNoise q (fun _ => 1) j u| +
    |prefixNoise q (indicatorOf x) k u - prefixNoise q (indicatorOf x) j u|

theorem amount_bound (q t : ℝ) (x u : Word n) (j k y L : ℕ) (b c : Bool) :
    |offset q t x u k (y+L) c - offset q t x u j y b| ≤ amount q t x u j k y L b c := by
  have he : offset q t x u k (y+L) c - offset q t x u j y b =
      (residual (extract u x) (rank u j) y b +
        (prefixNoise q (fun _ => 1) ⌊t*n⌋₊ u - prefixNoise q (fun _ => 1) j u) *
          ((if c then 1 else 0)-(if b then 1 else 0)) -
      residual (extract u x) (rank u k) (y+L) c) -
      (prefixNoise q (fun _ => 1) k u - prefixNoise q (fun _ => 1) j u) *
        (if c then 1 else 0) +
      (prefixNoise q (indicatorOf x) k u - prefixNoise q (indicatorOf x) j u) := by
    unfold offset
    ring
  rw [he]
  unfold amount boundaryCharge
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (by cases b <;> cases c <;> norm_num)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (by cases c <;> norm_num)

theorem jump_bound (x u v : Word n) (q t : ℝ) (hw : 0 < w)
    (h : count u = count v) (hj : j ≤ n) (hk : k ≤ n) (y L : ℕ) (b c : Bool) :
    w*|rounded u t w - rounded v t w| *gap b c ≤
      |increments (extract u x) L y - increments (extract v x) L y| +
      amount q t x u j k y L b c + amount q t x v j k y L b c := by
  have he : gap b c = |(if c then (1:ℝ) else 0)-(if b then 1 else 0)| := by
    cases b <;> cases c <;> norm_num [gap]
  rw [he,show w*|rounded u t w - rounded v t w| = |w*(rounded u t w - rounded v t w)| by rw [abs_mul,abs_of_pos hw],← abs_mul]
  have ht := offset_difference x u v q t hw.ne' h hk (y+L) c
  have hl := offset_difference x u v q t hw.ne' h hj y b
  have hh : w*(rounded u t w - rounded v t w)*((if c then (1:ℝ) else 0)-(if b then 1 else 0)) =
      -(increments (extract u x) L y - increments (extract v x) L y) +
        (offset q t x u k (y+L) c - offset q t x u j y b) -
        (offset q t x v k (y+L) c - offset q t x v j y b) := by
    unfold increments
    linarith only [ht,hl]
  rw [hh]
  refine (abs_sub _ _).trans (add_le_add ?_ (amount_bound q t x v j k y L b c))
  refine (abs_add_le _ _).trans (add_le_add ?_ (amount_bound q t x u j k y L b c))
  rw [abs_neg]

end

run_cmd do
  for result in #[``amount_bound, ``jump_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
