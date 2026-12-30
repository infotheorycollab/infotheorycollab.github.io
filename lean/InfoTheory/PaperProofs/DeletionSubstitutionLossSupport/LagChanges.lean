import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ProfileKnots
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open Real InfoTheory
open Quadratic (sign)
variable {m b : ℕ}

noncomputable def corr (P : Cell m) (j : ℕ) := pair P 0 ⟨min j m,by omega⟩

theorem corr_eq (P : Cell m) {j : ℕ} (hj : j ≤ m) :
    corr P j = pair P 0 ⟨j,by omega⟩ := by
  unfold corr
  congr 1
  exact Fin.ext (min_eq_left hj)

theorem corr_zero (P : Cell m) : corr P 0 = 1 := pair_self P 0

theorem corr_bound (P : Cell m) (j : ℕ) : |corr P j| ≤ 1 := pair_bound _ _ _

theorem corr_lag (P : Cell m) (i j : ℕ) (h : i ≤ j) (hj : j ≤ m) :
    pair P ⟨i,by omega⟩ ⟨j,by omega⟩ = corr P (j-i) := by
  have e := pair_lag P i (j-i) (by omega)
  rw [corr_eq P (show j-i ≤ m by omega)]
  exact (congrArg (pair P ⟨i,by omega⟩) (Fin.ext (show j = i+(j-i) by omega))).trans e

theorem pair_triangle (P : Cell m) (i j k : Fin (m+1)) :
    pair P i j + pair P j k ≤ 1 + pair P i k := by
  rw [← (prob P).sum_one]
  unfold pair
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have h : sign (x i)*sign (x j) + sign (x j)*sign (x k) ≤ 1 + sign (x i)*sign (x k) := by
    cases x i <;> cases x j <;> cases x k <;> norm_num [sign]
  change _ ≤ P.val x + _
  simpa only [prob,mul_one,mul_add] using mul_le_mul_of_nonneg_left h ((prob P).nonneg x)

theorem corr_linear (P : Cell m) {s : ℝ} (hs : 0 < s) {j : ℕ} (hj : j ≤ m) :
    1 - 2*intensity s P * ((j:ℝ)*s) ≤ corr P j := by
  induction j with
  | zero => simp [corr_zero]
  | succ j ih =>
    have e := pair_triangle P 0 ⟨j,by omega⟩ ⟨j+1,by omega⟩
    rw [corr_lag P j (j+1) (by omega) hj,← corr_eq P (show j ≤ m by omega),
      ← corr_eq P hj,show j+1-j = 1 by omega] at e
    have h : 2*intensity s P*s = 1-corr P 1 := by
      unfold intensity corr
      field_simp
    rw [Nat.cast_succ]
    linarith [ih (by omega)]

theorem taper_bound (P : Cell m) (j : Fin (m+2)) :
    corr P j.val - (j.val:ℝ)/(m+1) ≤ knot P j := by
  change _ ≤ (1-(j.val:ℝ)/(m+1))*corr P j.val
  linarith [mul_le_of_le_one_right (show 0 ≤ (j.val:ℝ)/(m+1) by positivity)
    (abs_le.mp (corr_bound P j.val)).2]

run_cmd do
  for result in #[``corr_eq, ``corr_zero, ``corr_bound, ``corr_lag, ``pair_triangle, ``corr_linear, ``taper_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
