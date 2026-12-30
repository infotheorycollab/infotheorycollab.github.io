import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TapeChanges
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ArrayVariance
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Profile (Cell Space knot knot_bound knot_left knot_end prob pair pair_lag interpolate intensity)
open Quadratic (sign)
variable {b m k n R L : ℕ}
noncomputable section

open Translation (row cost energyAt avgEnergy retained coupled mix_energy)
open InfoTheory.Bridge (sum_pmf_mul_comp)
variable [NeZero b] [NeZero L] [NeZero R] {ρ q : ℝ}


open Translation (gap_bound)

def rate (s : ℝ) (P : Cell m) := intensity s P + 1/(2*((m+1:ℝ)*s))
def volumeCell (n b : ℕ) : ℝ := (n:ℝ)/b+1
def allowance (n b R : ℕ) (s : ℝ) (P : Cell m) := volumeCell n b * (rate s P*s/R)

variable {s : ℝ}

theorem rate_nonneg (hs : 0 < s) (P : Cell m) : 0 ≤ rate s P :=
  add_nonneg (Profile.intensity_range hs P).1 (by positivity)

theorem tape_mean (hs : 0 < s) (hm : 1 ≤ m) (P : Cell m) (x : Fin n) :
    expectation (tapeLaw n R P) (fun t => changeAt (tapeAt t) x) ≤ rate s P*s/R := by
  have hp := rate_nonneg hs P
  by_cases hx : x.val+1<n
  · have he : x.val+1 = (afterSite x).val := by rw [afterSite,dif_pos hx]
    have h (u : Word n) : changeAt u x = (1-rawSigns x (afterSite x) u)/2 := by
      unfold changeAt rawSigns
      cases u x <;> cases u (afterSite x) <;> norm_num [Translation.gap,sign]
    simp only [expectation,h,rawSigns,← mul_div_assoc,← Finset.sum_div,mul_sub,mul_one,
      Finset.sum_sub_distrib,ProbDist.sum_one,tape_pair P x _ he,corr_one P hm hs]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg R)
    apply mul_le_mul_of_nonneg_right _ hs.le
    unfold rate
    exact add_le_add_left (mul_le_of_le_one_left (Profile.intensity_range hs P).1
      (sub_le_self _ (by positivity))) _
  have he : afterSite x = x := by rw [afterSite,dif_neg hx]
  simp [expectation,changeAt,he,Translation.gap]
  positivity

def localCount (a : Fin L) (i : Fin b) (l : Label n b L) (t : Tape n m R) :=
  ∑ x ∈ fiber (cellAt b) i with label b a x = l, changeAt (tapeAt t) x

theorem local_range (a : Fin L) (i : Fin b) (l : Label n b L) (t : Tape n m R) :
    localCount a i l t ∈ Set.Icc (0:ℝ) ((L:ℝ)/R+1) := by
  refine ⟨Finset.sum_nonneg fun _ _ => (change_range _ _).1,?_⟩
  apply le_trans _ (tape_changes a l t)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
  exact fun _ _ _ => (change_range _ _).1

def localMean (R : ℕ) [NeZero R] (P : Space b m) (a : Fin L) (i : Fin b) (n : ℕ) :=
  ∑ l : Label n b L, expectation (tapeLaw n R (P l.1)) (localCount a i l)

theorem local_mean (hs : 0 < s) (hm : 1 ≤ m) (P : Space b m) (a : Fin L) (i : Fin b) :
    localMean R P a i n ≤ allowance n b R s (P i) := by
  let g (x : Fin n) := expectation (tapeLaw n R (P i)) (fun t => changeAt (tapeAt t) x)
  have h : localMean R P a i n = ∑ x ∈ fiber (cellAt b) i, g x := by
    rw [localMean,← Finset.sum_fiberwise _ (label b a) g]
    apply Finset.sum_congr rfl
    intro l _
    unfold expectation localCount
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hx
    have hl : l.1 = i := by rw [← hv]; exact (Finset.mem_filter.mp hu).2
    rw [hl]
    rfl
  rw [h]
  have hp := rate_nonneg hs (P i)
  apply le_trans (Finset.sum_le_sum fun x _ => tape_mean (R := R) hs hm (P i) x)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (cell_length n i) (by positivity)

end

run_cmd do
  for result in #[``rate_nonneg, ``tape_mean, ``local_range, ``local_mean] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
