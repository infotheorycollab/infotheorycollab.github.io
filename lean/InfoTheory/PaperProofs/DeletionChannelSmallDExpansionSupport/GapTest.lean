import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TestShift
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GapOffset

/-! Truncated geometric gap averages of the insertion functional are stationary on the sampled coordinates. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

variable {m M : ℕ}

def truncated (t : ℂ) (M L : ℕ) : ((Fin M → ℕ) → ℂ) →ₗ[ℂ] ℂ where
  toFun F := truncateGaps t F L
  map_add' F G := by
    simp only [truncate_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    split <;> simp [gapTerm,mul_add]
  map_smul' c F := by
    simp only [truncate_sum,RingHom.id_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro k _
    split
    · simp only [gapTerm,Pi.smul_apply,smul_eq_mul]
      ring
    · simp

def subwindow (k : Fin M → ℕ) (x : Word n) (a m : ℕ) : Word m :=
  fun i => padded x (offset k (a+i.val))

def sampleTest (v : Word n → ℂ) (t : ℂ) (M L : ℕ) (f : Word m → ℂ) (a : ℕ) :=
  truncated t M L (fun k => test v (fun x => f (subwindow k x a m)))

theorem sample_stationary {v : Word n → ℂ} {L : ℕ} (hv : energy (defect v) ≤ (1/32:ℝ)^2)
    (t : ℂ) (h : M+1+L ≤ n) (f : Word m → ℂ) (hm : m ≤ M) :
    sampleTest v t M L f 1 = sampleTest v t M L f 0 := by
  let G := fun k : Fin M → ℕ => test v (fun x => f (subwindow k x 0 m))
  change truncateGaps t _ L = truncateGaps t G L
  rw [← truncate_perm t G L (finRotate M),truncate_sum,truncate_sum]
  apply sum_congr rfl
  intro k _
  split
  · rename_i hk
    unfold gapTerm
    apply congrArg (fun b : ℂ => (1-t)^M * t^(∑ i, k i) * b)
    let e := fun i : Fin m => offset (k ∘ finRotate M) i.val
    have he (i : Fin m) : offset k 1 + e i = offset k (1+i.val) :=
      (offset_next _ _ (by omega)).symm
    have hs (i : Fin m) : offset k 1 + e i < n := by
      rw [he]
      have := offset_upper k (1+i.val)
      omega
    have hl (x : Word n) : f (subwindow k x 1 m) = observe f e (offset k 1) x := by
      apply congrArg f
      funext i
      simp only [subwindow,he]
    simp only [hl,test_shift hv f e _ hs]
    unfold G
    apply congrArg (test v)
    funext x
    apply congrArg f
    funext i
    simp [subwindow,e]
  · rfl

open Lean in
run_cmd do
  for nm in #[``truncated,``sample_stationary] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
