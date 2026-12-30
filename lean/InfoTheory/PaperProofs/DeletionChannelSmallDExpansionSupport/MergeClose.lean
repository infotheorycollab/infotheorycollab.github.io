import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RawClose
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.OutputRatio

/-! On a finite range of lengths the triangular merging recurrence is stable whenever the empty-run probability times the cutoff is small. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {T : ℂ → ℂ} {z : ℂ} {k i : ℕ} {C : ℝ}

def normRun (T : ℂ → ℂ) (z : ℂ) (i : ℕ) := rawRatio center (T z) z i
def emptyRun (T : ℂ → ℂ) (z : ℂ) := rawC center (T z) z 0
def mergeCost (T : ℂ → ℂ) (z : ℂ) (i : ℕ) :=
  ∑ j : Fin i, normRun T z (i-j.val-1) * ratio T j.val z

theorem merge_rec (T : ℂ → ℂ) (z : ℂ) (i : ℕ) :
    ratio T i z = (normRun T z i + emptyRun T z * mergeCost T z i)/(1-emptyRun T z^2) := by
  have hh : (∑ j : Fin i, rawC center (T z) z (i-j.val) * outputC center (T z) z j.val) *
      (2:ℂ)^(i+1) = mergeCost T z i := by
    rw [sum_mul,mergeCost]
    apply sum_congr rfl
    intro j _
    have hj := j.isLt
    rw [normRun,rawRatio,ratio,show i-j.val-1+1 = i-j.val by omega,
      show i+1 = i-j.val+(j.val+1) by omega,pow_add]
    ring
  rw [ratio,outputC,div_mul_eq_mul_div,add_mul,mul_assoc,hh]
  rfl

structure MergeControl (T : ℂ → ℂ) (z : ℂ) (k : ℕ) (C : ℝ) : Prop where
  pos : 0 ≤ C
  cap : ∀ i < k, ‖normRun T z i‖ ≤ C
  empty : ‖emptyRun T z‖ ≤ 1/2
  small : k*‖emptyRun T z‖*C ≤ 1/4

theorem MergeControl.denom (h : MergeControl T z k C) :
    3/4 ≤ ‖1-emptyRun T z^2‖ := by
  refine le_trans ?_ (norm_sub_norm_le (1:ℂ) _)
  rw [norm_one,norm_pow]
  nlinarith [h.empty,norm_nonneg (emptyRun T z)]

theorem MergeControl.cost (h : MergeControl T z k C) (hi : i < k)
    (ih : ∀ j < i, ‖ratio T j z‖ ≤ 2*C) : ‖mergeCost T z i‖ ≤ k*(C*(2*C)) := by
  have := h.pos
  unfold mergeCost
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin i, C*(2*C) := by
      apply sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (h.cap _ (by omega)) (ih _ j.isLt) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) (by positivity)

theorem MergeControl.bound (h : MergeControl T z k C) (hi : i < k) :
    ‖ratio T i z‖ ≤ 2*C := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hc := h.pos
    have hd := h.denom
    rw [merge_rec,norm_div,div_le_iff₀ (by linarith : 0 < ‖1-emptyRun T z^2‖)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add (h.cap i hi) (mul_le_mul_of_nonneg_left
      (h.cost hi (fun j hj => ih j hj (hj.trans hi))) (norm_nonneg _))).trans ?_
    linarith [mul_le_mul_of_nonneg_right h.small hc,mul_le_mul_of_nonneg_right hd hc]

theorem MergeControl.error (h : MergeControl T z k C) (hi : i < k) :
    ‖ratio T i z - normRun T z i‖ ≤ (2*C*(C+1))*(k*‖emptyRun T z‖) := by
  have hc := h.pos
  have hd := h.denom
  have he := (eq_div_iff (norm_pos_iff.mp (by linarith : 0 < ‖1-emptyRun T z^2‖))).mp
    (merge_rec T z i)
  rw [show ratio T i z - normRun T z i =
      emptyRun T z * mergeCost T z i + ratio T i z * emptyRun T z^2 by linear_combination he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_pow]
  have hk : ‖emptyRun T z‖ ≤ k := by
    have : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    linarith [h.empty]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (h.cost hi (fun j hj => h.bound (hj.trans hi))) (norm_nonneg _))
      (mul_le_mul (h.bound hi) (show ‖emptyRun T z‖^2 ≤ k*‖emptyRun T z‖ by rw [sq]; exact mul_le_mul_of_nonneg_right hk (norm_nonneg _))
        (by positivity) (by positivity))).trans_eq ?_
  ring

open Lean in
run_cmd do
  for nm in #[``merge_rec,``MergeControl.denom,``MergeControl.cost,``MergeControl.bound,``MergeControl.error] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
