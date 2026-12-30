import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TaperGap
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RotateGap
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.IdealIntegral
import Mathlib.Algebra.Order.Chebyshev
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory
open Quadratic (sign signs idealStat Bins)
open Profile (plainSignal)
variable {b m k R L : ℕ} [NeZero R] {δ s : ℝ}
noncomputable section

def residue (L : ℕ) (z : Word k) (i j : ℕ) (p : Fin L × Fin R) :=
  sign (excerpt R z i p.2) * sign (excerpt R z i (p.2 + Profile.rank R L j)) -
    signs z (i*R+p.2.val) (j*L+p.1.val)

theorem residue_sq (z : Word k) (i j : ℕ) (p : Fin L × Fin R) :
    residue L z i j p ^ 2 =
      4 * gap (excerpt R z i (p.2 + Profile.rank R L j))
        (bit z (i*R+p.2.val+j*L+(p.1.val+1))) := by
  have h (x y z : Bool) : (sign x * sign y - sign x * sign z)^2 = 4*gap y z := by
    cases x <;> cases y <;> cases z <;> norm_num [sign,gap]
  unfold residue signs
  rw [show i*R+p.2.val+(j*L+p.1.val)+1 = i*R+p.2.val+j*L+(p.1.val+1) by omega]
  exact h _ _ _

theorem residue_eq (z : Word k) (hL : 0 < L) (u : Bins b m) :
    (plainSignal δ s (micro b m R L z) - idealStat (b := b) (m := m) δ s R L z) u =
      √(δ*s)/(R*(L:ℝ)) * ∑ p : Fin L × Fin R, residue L z u.1.val u.2.val p := by
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (NeZero.pos R)
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  simp only [PiLp.sub_apply,plainSignal,micro,Profile.cyclic_pair,
    idealStat,Fintype.sum_prod_type,residue,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin L))
    (t := Finset.univ (α := Fin R))]
  field_simp
  rw [mul_comm _ (L : ℝ)] <;> rfl

theorem ideal_error (z : Word k) (hd : 0 < δ) (hs : 0 < s)
    (hL : 0 < L) (u : Bins b m) :
    ((plainSignal δ s (micro b m R L z)-idealStat (b := b) (m := m) δ s R L z) u)^2 ≤
      (4*δ*s/(R*(L:ℝ))) * ∑ d : Fin L, rotateGap R L u.2.val (d.val+1) z u.1.val := by
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (NeZero.pos R)
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  rw [residue_eq (R := R) z hL,mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun p : Fin L × Fin R => residue L z u.1.val u.2.val p)) (sq_nonneg _)) ?_
  rw [div_pow,sq_sqrt (mul_nonneg hd.le hs.le),Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin,Fintype.sum_prod_type]
  simp only [residue_sq,← Finset.mul_sum,rotateGap]
  push_cast
  exact le_of_eq (by field_simp)

end

run_cmd do
  for result in #[``residue_sq, ``residue_eq, ``ideal_error] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
