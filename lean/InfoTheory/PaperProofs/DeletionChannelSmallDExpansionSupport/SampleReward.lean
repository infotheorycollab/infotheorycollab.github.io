import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SampleIncrement

/-! On a common gap space, the tested polynomial reward is the slope of the log count curve. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

open Mask
variable {M L r : ℕ} {v : Word n → ℂ}

theorem offset_prefix (h : r ≤ M) (k : Fin M → ℕ) (i : ℕ) (hi : i ≤ r) :
    offset (k ∘ Fin.castLE h) i = offset k i := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold offset
  rw [Fin.sum_univ_add (fun j : Fin (r+q) => if j.val < i then k j else 0)]
  have hs (j : Fin q) : ¬ (Fin.natAdd r j).val < i := by simp; omega
  simp only [hs,ite_false,sum_const_zero,add_zero]
  rfl

def localTest (v : Word n → ℂ) (z : ℂ) (L : ℕ) (k : Fin (6*L-1) → ℕ) :=
  test v (fun x => sampledReward L (padded x) z k)

theorem extended_reward (h : 6*r-1 ≤ M) (v : Word n → ℂ) (z : ℂ) (k : Fin M → ℕ) :
    localTest v z r (k ∘ Fin.castLE h) =
      (test v (fun x => average z (subwindow k x 0 (6*r))) -
       test v (fun x => average z (subwindow k x 0 (3*r)))) / ((3*r : ℕ) : ℂ) := by
  have hs (x : Word n) : sampled r (padded x) (k ∘ Fin.castLE h) =
      subwindow k x 0 (6*r) := by
    funext i
    change padded x (offset (k ∘ Fin.castLE h) i.val) = padded x (offset k (0+i.val))
    rw [offset_prefix h k i.val (by omega),zero_add]
  let F := fun j (x : Word n) => average z (subwindow k x 0 j)
  have hh : (fun x : Word n => sampledReward r (padded x) z (k ∘ Fin.castLE h)) =
      (((3*r : ℕ):ℂ)⁻¹) • (F (6*r) - F (3*r)) := by
    funext x
    rw [sampledReward,hs]
    change rawReward _ (places (6*r) (3*r)) z / ((3*r:ℕ):ℂ) = _
    rw [reward_average z _ (3*r) (by omega : 3*r ≤ 6*r),
      slice_subwindow _ _ (show 0+3*r ≤ 6*r by omega),div_eq_inv_mul]
    rfl
  rw [localTest,hh,map_smul,map_sub,smul_eq_mul,div_eq_inv_mul]

theorem truncated_reward (h : 6*r-1 ≤ M) (v : Word n → ℂ) (t z : ℂ) (L : ℕ) :
    truncateGaps t (fun k : Fin M → ℕ => localTest v z r (k ∘ Fin.castLE h)) L =
      intervalSlope (curve v t z M L) (3*r) := by
  let F := fun j (k : Fin M → ℕ) => test v (fun x => average z (subwindow k x 0 j))
  have hh : (fun k : Fin M → ℕ => localTest v z r (k ∘ Fin.castLE h)) =
      (((3*r : ℕ):ℂ)⁻¹) • (F (6*r) - F (3*r)) := by
    funext k
    rw [extended_reward,div_eq_inv_mul]
    rfl
  change truncated t M L _ = _
  rw [hh,map_smul,map_sub,smul_eq_mul,intervalSlope,show 3*r+3*r=6*r by omega,div_eq_inv_mul]
  rfl

open Lean in
run_cmd do
  for nm in #[``offset_prefix,``extended_reward,``truncated_reward] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
