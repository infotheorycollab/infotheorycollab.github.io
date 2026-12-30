import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PathCharge
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Translation (rank frameWord disp disp_crop segment)
variable {b m n k h : ℕ} [NeZero h]
noncomputable section


def cut (r : Fin h) (u : Word n) (i : Fin n) := r.val + rank u (i.val+1)
def crop (r : Fin h) (u x : Word n) (k : ℕ) := segment (h-r.val) k (extract u x)

theorem crop_site (r : Fin h) (u x : Word n) (hk : k = h*disp r (count u)-h)
    (y : Fin k) :
    ∃ i : Fin n, crop r u x k y = x i ∧ ∀ j, i ≤ j ↔ h+y.val < cut r u j := by
  have hy := y.isLt
  have hs : h-r.val+y.val < count u := by
    rcases (disp_crop r (count u)).1 with ha|ha <;> omega
  let l : Fin (count u) := ⟨_,hs⟩
  refine ⟨siteAt u l,?_,?_⟩
  · unfold crop Translation.segment Translation.bit
    rw [dif_pos hs,extract_site]
  intro j
  have hj := site_lt u l (j.val+1)
  change (siteAt u l).val < j.val + 1 ↔ h-r.val+y.val < rank u (j.val+1) at hj
  rw [Fin.le_def,← Nat.lt_succ_iff,hj,cut]
  omega

theorem crop_distance (r s : Fin h) (u v x : Word n) (hk : k = h*disp r (count u)-h)
    (hl : k = h*disp s (count v)-h) :
    (hammingDistVec (crop r u x k) (crop s v x k):ℝ) ≤
      ∑ i, changeAt x i * |(cut r u i:ℝ) - cut s v i| := by
  let a := crop r u x k
  let b := crop s v x k
  have hu (y : Fin k) : Translation.gap (a y) (b y) ≤
      ∑ i, changeAt x i * (if apart (cut r u i) (cut s v i) (h+y.val) then (1:ℝ) else 0) := by
    obtain ⟨i,hi,ha⟩ := crop_site r u x hk y
    obtain ⟨j,hj,hb⟩ := crop_site s v x hl y
    unfold a b
    rw [hi,hj]
    exact path_charge x i j _ _ _ ha hb
  have he : (hammingDistVec a b:ℝ) = ∑ y, Translation.gap (a y) (b y) := by
    rw [← Translation.gap_sum,← Fin.sum_univ_eq_sum_range]
    simp [Translation.bit]
  rw [he]
  apply le_trans (Finset.sum_le_sum fun y _ => hu y)
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (apart_sum _ _ _ _) (change_range _ _).1

end

run_cmd do
  for result in #[``crop_site, ``crop_distance] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
