import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.IdealError
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory
open Quadratic (idealStat Bins)
open Profile (plainSignal signal taperMap)
variable {b m k R L : ℕ} [NeZero R] {δ s : ℝ}
noncomputable section

def discrepancy (b m L : ℕ) (z : Word k) :=
  (variation L z:ℝ) + L + b*((m+1)*(L:ℝ))

theorem discrepancy_bound (z : Word k) (j : ℕ) (hj : j ≤ m+1) :
    (variation L z:ℝ) + L + b*((j:ℝ)*L) ≤ discrepancy b m L z := by
  unfold discrepancy
  gcongr
  exact_mod_cast hj

def gridCharge (δ s : ℝ) (b m R L : ℕ) (z : Word k) :=
  (4*δ*s*((m:ℝ)+1)/R) * discrepancy b m L z

theorem plain_charge (z : Word k) (hd : 0 < δ) (hs : 0 < s) (hL : 0 < L) :
    ‖plainSignal δ s (micro b m R L z)-idealStat (b := b) (m := m) δ s R L z‖^2 ≤
      gridCharge δ s b m R L z := by
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (NeZero.pos R)
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  rw [EuclideanSpace.real_norm_sq_eq]
  refine le_trans (Finset.sum_le_sum fun u _ => ideal_error z hd hs hL u) ?_
  rw [← Finset.mul_sum,Fintype.sum_prod_type,Finset.sum_comm]
  let A := discrepancy b m L z
  have he (j : Fin (m+1)) : (∑ i : Fin b, ∑ d : Fin L, rotateGap R L j.val (d.val+1) z i.val)
      ≤ L*A := by
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun d _ =>
      (rotate_sum (b := b) (R := R) z j.val (show d.val+1 ≤ L from d.isLt)).trans
        (discrepancy_bound z _ j.isLt.le)) ?_
    simp [A]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => he j)
    (by positivity)) ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
  unfold gridCharge A
  exact le_of_eq (by field_simp <;> ring)

theorem taper_charge (z : Word k) (hd : 0 < δ) (hs : 0 < s) (hm : 1 ≤ m) :
    ‖signal δ s (micro b m R L z)-taperMap (plainSignal δ s (micro b m R L z))‖^2 ≤
      gridCharge δ s b m R L z := by
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (NeZero.pos R)
  refine (Profile.taper_error hd.le hs.le _).trans ?_
  have he (i : Fin b) : δ*s*(2*(1-Profile.corr (micro b m R L z i) 1)) =
      (4*δ*s/R) * Profile.changes L (excerpt R z i.val) := by
    rw [← Profile.cyclic_intensity L _ hm hs]
    unfold Profile.corr micro Profile.intensity
    field_simp
    ring
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_succ,← Finset.mul_sum]
  have hv := changes_total (b := b) (R := R) (L := L) z
  have hv' : (∑ i : Fin b, Profile.changes L (excerpt R z i.val)) ≤ discrepancy b m L z := by
    apply hv.trans
    simpa using discrepancy_bound (b := b) (L := L) z 1 (show 1 ≤ m+1 by omega)
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv' (by positivity)) (by positivity)) ?_
  unfold gridCharge
  exact le_of_eq (by ring)

end

run_cmd do
  for result in #[``discrepancy_bound, ``plain_charge, ``taper_charge] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
