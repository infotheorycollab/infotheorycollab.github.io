import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LossSplit
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {n k : ℕ} {ρ q : ℝ} (hr : ρ ∈ Interior) (hq : q ∈ Interior)

theorem masks_pos (u : Word n) : 0 < (masks hq n).pmf u := by
  simp only [masks,InfoTheory.Bridge.iidDist,ProbDist.bernoulli]
  apply Finset.prod_pos
  intro i _
  split
  · exact hq.1
  · exact sub_pos.mpr hq.2

theorem masks_log (n : ℕ) :
    ∑ u, (masks hq n).pmf u * (-log ((masks hq n).pmf u)) = n * binEntropy (1-q) := by
  induction n with
  | zero => simp [masks,InfoTheory.Bridge.iidDist]
  | succ n ih =>
    have h1 : (masks hq 1).pmf (bit true) = q := by
      simp [masks,InfoTheory.Bridge.iidDist,ProbDist.bernoulli,bit]
    have h0 : (masks hq 1).pmf (bit false) = 1-q := by
      simp [masks,InfoTheory.Bridge.iidDist,ProbDist.bernoulli,bit]
    rw [mask_expectation]
    have h (v : Word n) :
        (1-q)* -log ((masks hq (n+1)).pmf (Fin.append v (bit false))) +
         q* -log ((masks hq (n+1)).pmf (Fin.append v (bit true))) =
          -log ((masks hq n).pmf v) + binEntropy (1-q) := by
      rw [append_masks,append_masks,h0,h1,log_mul (masks_pos hq _).ne' (sub_pos.mpr hq.2).ne',
        log_mul (masks_pos hq _).ne' hq.1.ne',binEntropy,log_inv,log_inv,sub_sub_cancel]
      ring
    simp only [h,mul_add,Finset.sum_add_distrib,ih,← Finset.sum_mul,ProbDist.sum_one,Nat.cast_succ]
    ring

theorem given_lower (x u : Word n) (y : Word (count u)) :
    (masks hq n).pmf u * (row hr (extract u x)).pmf y ≤
    (givenLength hr hq x (count u)).pmf y := by
  let f (z : Output n) : ℝ := if z = emit n y then 1 else 0
  have h := masks_first hr hq x f
  have hl : ∑ z, (channel hr hq n).trans x z * f z =
      (channel hr hq n).trans x (emit n y) := by simp [f]
  rw [hl,density hr hq x (count_le u)] at h
  have hs : sliceMass hq n (count u) ≤ 1 := by
    refine le_trans (b := ∑ v, (masks hq n).pmf v) ?_ (masks hq n).sum_one.le
    apply Finset.sum_le_sum
    intro v _
    split
    · exact le_rfl
    exact (masks hq n).nonneg _
  refine le_trans ?_ (mul_le_of_le_one_left (given_pos hr hq x _ y).le hs)
  rw [h]
  have hu : flipped hr (extract u x) (fun z => f (padded n z)) = (row hr (extract u x)).pmf y := by
    change ∑ z, (row hr (extract u x)).pmf z * f (emit n z) = _
    simp [f,(emit_inj (count_le u)).eq_iff]
  rw [← hu]
  apply Finset.single_le_sum _ (Finset.mem_univ u)
  intro v _
  apply mul_nonneg (masks_pos hq v).le
  apply Finset.sum_nonneg
  intro z _
  apply mul_nonneg (row_pos hr _ _).le
  simp only [f]; split <;> norm_num

theorem alignment_mask (x : Word n) : alignment hr hq x ≤ n * binEntropy (1-q) := by
  rw [← masks_log hq,alignment]
  apply Finset.sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _ (masks_pos hq _).le
  let r := row hr (extract u x)
  refine le_trans (b := ∑ y, r.pmf y * -log ((masks hq n).pmf u)) ?_
    (by rw [← Finset.sum_mul,r.sum_one,one_mul])
  apply Finset.sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left _ (row_pos hr _ _).le
  have e := Real.log_le_log (mul_pos (masks_pos hq u) (row_pos hr _ y)) (given_lower hr hq x u y)
  rw [log_mul (masks_pos hq _).ne' (row_pos hr _ _).ne'] at e
  rw [log_div (row_pos hr _ _).ne' (given_pos hr hq _ _ _).ne']
  linarith

run_cmd do
  for result in #[``masks_pos, ``masks_log, ``given_lower, ``alignment_mask] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
