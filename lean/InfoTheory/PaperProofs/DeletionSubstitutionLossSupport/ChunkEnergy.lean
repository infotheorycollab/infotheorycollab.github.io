import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.SymmetricWord
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.EffectiveWord
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Penalty
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory InfoTheory.Bridge Real Filter Topology
variable {α β : Type} [Fintype α] [Fintype β]
variable {n m h : ℕ} {ρ q : ℝ}
noncomputable section
open Observation (bitInfo effective effective_pos)
variable (hr : ρ ∈ Interior) (hq : q ∈ Interior)

theorem bitInfo_split (P : ProbDist α) (x : α → Word n) :
    bitInfo hr P x = n*revealed ρ - cost (effective hr P x) ProbDist.uniform := by
  let g y := log ((effective hr P x).pmf y / ProbDist.uniform.pmf y)
  have he : (∑ i, P.pmf i * ∑ y, (row hr (x i)).pmf y * g y) =
      cost (effective hr P x) ProbDist.uniform := by
    unfold cost
    simp only [effective,Finset.mul_sum,Finset.sum_mul,mul_assoc,g]
    rw [Finset.sum_comm]
  unfold bitInfo
  simp_rw [fun i => radial hr (x i) (effective hr P x) (effective_pos hr P x),
    mul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_mul,P.sum_one,one_mul,← he]

theorem bitInfo_nonneg (P : ProbDist α) (x : α → Word n) : 0 ≤ bitInfo hr P x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (P.nonneg _)
    ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans
      (sq_cost _ _ (row_pos hr (x i)) (effective_pos hr P x)))

include hr in
theorem revealed_two (hl : ρ ≤ 1/2) : revealed ρ ≤ 2*ρ^2 := by
  have h : ρ^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ hr.1.le hl 2
  nlinarith [(abs_le.mp (revealed_taylor hr.1.le hl)).2,mul_le_mul_of_nonneg_left h (sq_nonneg ρ)]

theorem word_energy (hl : ρ ≤ 1/2) (P : ProbDist (Word n)) (hs : Walsh.Symmetric P) :
    cost (Walsh.output P hr) ProbDist.uniform ≤
    ρ^4*Walsh.pairSum P Finset.univ/2 + (Walsh.K+2)*(n*ρ^2)^3 := by
  by_cases h : (n:ℝ)*ρ^2 ≤ 1
  · have he := (abs_le.mp (Walsh.symmetric_word P hr hs h)).2
    linarith [show 0 ≤ ((n:ℝ)*ρ^2)^3 by positivity]
  have hu : cost (Walsh.output P hr) ProbDist.uniform ≤ (n:ℝ)*revealed ρ := by
    have hv := bitInfo_nonneg hr P id
    rw [bitInfo_split] at hv
    exact sub_nonneg.mp hv
  have hP : 0 ≤ Walsh.pairSum P Finset.univ := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    unfold Walsh.ordered
    split <;> positivity
  have hK : 0 ≤ Walsh.K := by unfold Walsh.K; positivity
  have hb := le_self_pow₀ (le_of_not_ge h) (show 3 ≠ (0:ℕ) by decide)
  linarith [mul_le_mul_of_nonneg_left (revealed_two hr hl) (Nat.cast_nonneg n),
    mul_nonneg (show 0 ≤ ρ^4 by positivity) hP,
    mul_nonneg hK (show 0 ≤ ((n:ℝ)*ρ^2)^3 by positivity)]

theorem count_raw_second (n : ℕ) :
    ∑ u, (masks hq n).pmf u * (count u:ℝ)^2 =
      n*q*(1-q)+(n*q)^2 := by
  have h := Bridge.count_variance hq n
  have he (u : Word n) : (masks hq n).pmf u * ((count u:ℝ)-n*q)^2 =
      (masks hq n).pmf u * (count u:ℝ)^2 -
      ((masks hq n).pmf u * (count u:ℝ))*(2*(n*q)) + (masks hq n).pmf u * (n*q)^2 := by ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    count_mean,ProbDist.sum_one] at h
  linarith

theorem count_cube (n : ℕ) :
    ∑ u, (masks hq n).pmf u * (count u:ℝ)^3 ≤ (n*q)^3+3*(n*q)^2+n*q := by
  induction n with
  | zero =>
    have h0 (u : Word 0) : count u = 0 := Nat.eq_zero_of_le_zero (count_le u)
    simp [h0]
  | succ n ih =>
    rw [mask_expectation]
    have h0 : count (bit false) = 0 := rfl
    have h1 : count (bit true) = 1 := rfl
    simp only [count_append,h0,h1,Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
    have he (u : Word n) : (masks hq n).pmf u *
        ((1-q)*(count u:ℝ)^3+q*((count u:ℝ)+1)^3) =
      (masks hq n).pmf u * (count u:ℝ)^3 + (masks hq n).pmf u * (count u:ℝ)^2*(3*q) +
        (masks hq n).pmf u * (count u:ℝ)*(3*q) + (masks hq n).pmf u*q := by ring
    simp only [he,Finset.sum_add_distrib,← Finset.sum_mul,ProbDist.sum_one,
      count_raw_second,count_mean]
    have hp := hq.1
    linarith [sq_nonneg q,show 0 ≤ q^3 by positivity,show 0 ≤ (n:ℝ)*q^3 by positivity]

end

run_cmd do
  for result in #[``bitInfo_split, ``bitInfo_nonneg, ``revealed_two, ``word_energy, ``count_raw_second, ``count_cube] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
