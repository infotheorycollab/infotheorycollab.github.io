import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.CropDistance
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PrefixMean
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Translation (rank frameWord disp disp_crop segment)
variable {b m n k h : ℕ} [NeZero h]
noncomputable section

open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Translation (prefixNoise prefix_ones rank_as_sum prefix_abs)
variable {q w T t δ : ℝ} [NeZero b]


def residual (q t : ℝ) (u : Word n) (x : Fin n) :=
  prefixNoise q (fun _ => 1) (x.val+1) u - prefixNoise q (fun _ => 1) ⌊t*n⌋₊ u

def drift (r : Fin h) (u : Word n) (t : ℝ) := r.val + (count u:ℝ)*t

theorem drift_bound (r s : Fin h) (u v : Word n) (he : disp r (count u) = disp s (count v))
    (ht : t ∈ Set.Icc (0:ℝ) 1) : |drift r u t - drift s v t| ≤ h := by
  have ha := Translation.disp_end r (count u)
  have hb := Translation.disp_end s (count v)
  rw [he] at ha
  have hr := (r+⟨count u%h,Nat.mod_lt _ (NeZero.pos h)⟩ : Fin h).isLt
  have hs := (s+⟨count v%h,Nat.mod_lt _ (NeZero.pos h)⟩ : Fin h).isLt
  have h₁ : |(r.val:ℝ)-s.val| ≤ h := by
    rw [abs_sub_le_iff]
    constructor <;> rw [sub_le_iff_le_add] <;> norm_cast <;> omega
  have ha' : (h:ℝ)*disp s (count v) +
      ((r+⟨count u%h,Nat.mod_lt _ (NeZero.pos h)⟩ : Fin h).val:ℝ) = r.val + count u := by
    exact_mod_cast ha
  have hb' : (h:ℝ)*disp s (count v) +
      ((s+⟨count v%h,Nat.mod_lt _ (NeZero.pos h)⟩ : Fin h).val:ℝ) = s.val + count v := by
    exact_mod_cast hb
  have hr' : (_ : ℝ) < (h:ℝ) := Nat.cast_lt.mpr hr
  have hs' : (_ : ℝ) < (h:ℝ) := Nat.cast_lt.mpr hs
  have h₂ : |((r.val:ℝ)+count u)-(s.val+count v)| ≤ h := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [show 0 ≤
      ((r+⟨count u%h,Nat.mod_lt _ (NeZero.pos h)⟩ : Fin h).val:ℝ) by positivity,
      show 0 ≤ ((s+⟨count v%h,Nat.mod_lt _ (NeZero.pos h)⟩ : Fin h).val:ℝ) by positivity]
  rw [show drift r u t - drift s v t =
      (1-t)*(r.val-s.val:ℝ)+t*((r.val+count u:ℝ)-(s.val+count v:ℝ)) by unfold drift; ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left h₂ ht.1)).trans_eq (by ring)

theorem cut_identity (r : Fin h) (u : Word n) (x : Fin n) (q : ℝ) (hw : 0 < w)
    (ht : ⌊t*n⌋₊ ≤ n) :
    (cut r u x:ℝ) = drift r u (⌊t*n⌋₊/n) + w*Bridge.rounded u t w +
      residual q t u x + ((x.val+1:ℝ)-⌊t*n⌋₊)*q := by
  rw [cut,drift,residual,prefix_ones u q x.isLt,prefix_ones u q ht,rank_as_sum u ht,
    Bridge.rounded,deviation,mul_div_cancel₀ _ hw.ne',prefixSet,initial_card ht]
  push_cast
  ring

theorem cut_bound (r s : Fin h) (u v : Word n) (he : disp r (count u) = disp s (count v))
    (x : Fin n) (q : ℝ) (hw : 0 < w) (ht : ⌊t*n⌋₊ ≤ n) :
    |(cut r u x:ℝ)-cut s v x| ≤ h + w*|Bridge.rounded u t w-Bridge.rounded v t w| +
      |residual q t u x| + |residual q t v x| := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt x.isLt)
  have ha : (⌊t*n⌋₊:ℝ)/n ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hn).mpr (Nat.cast_le.mpr ht)⟩
  have hd := drift_bound r s u v he ha
  have heq : (cut r u x:ℝ) - cut s v x =
      (drift r u (⌊t*n⌋₊/n) - drift s v (⌊t*n⌋₊/n) +
      w*(Bridge.rounded u t w-Bridge.rounded v t w)) + (residual q t u x-residual q t v x) := by
    rw [cut_identity r u x q hw ht,cut_identity s v x q hw ht]
    ring
  rw [heq]
  apply le_trans (abs_add_le _ _)
  have hi := add_le_add ((abs_add_le _ _).trans (add_le_add_left hd
    |w*(Bridge.rounded u t w-Bridge.rounded v t w)|)) (abs_sub (residual q t u x) (residual q t v x))
  rw [abs_mul,abs_of_pos hw,← add_assoc] at hi
  exact hi

end

run_cmd do
  for result in #[``drift_bound, ``cut_identity, ``cut_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
