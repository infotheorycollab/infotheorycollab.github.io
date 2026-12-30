import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.WordOverlap

/-! A signed distance inequality on every output sphere. Lists are over
message indices, allowing repetitions in the codebook. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section
namespace Spectrum

variable {M n r : ℕ}

def sphere (C : Fin M → Word n) (y : Word n) (r : ℕ) :=
  Finset.univ.filter fun i => wordDistance (C i) y = r

def mark (x y : Word n) (k : Fin n) : ℝ := if x k = y k then 0 else 1

def radiusCost (n r : ℕ) (b : ℝ) := 2*(n*b^2+(1-2*b)*r)

theorem mark_count (x y : Word n) : ∑ k, mark x y k = (wordDistance x y : ℝ) := by
  simp [mark,wordDistance]

theorem mark_pair (x z y : Word n) (k : Fin n) (b : ℝ) :
    mark x z k - ((1-2*b)*(mark x y k+mark z y k)+2*b^2) =
      -2*((mark x y k-b)*(mark z y k-b)) := by
  cases h : x k <;> cases g : y k <;> cases f : z k <;> simp [mark,h,g,f] <;> ring

theorem centered_pair (x z y : Word n) (b : ℝ)
    (hx : wordDistance x y = r) (hz : wordDistance z y = r) :
    (wordDistance x z : ℝ)-radiusCost n r b =
      -2*∑ k, (mark x y k-b)*(mark z y k-b) := by
  have h := Finset.sum_congr (s₁:=Finset.univ) rfl fun k _ => mark_pair x z y k b
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    mark_count,hx,hz,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  unfold radiusCost
  linarith only [h]

theorem sphere_variance (C : Fin M → Word n) (y : Word n) (r : ℕ) (b : ℝ) :
    let S := sphere C y r
    (∑ i ∈ S, ∑ j ∈ S, ((wordDistance (C i) (C j) : ℝ)-radiusCost n r b)) =
      -2*∑ k, (∑ i ∈ S, (mark (C i) y k-b))^2 := by
  intro S
  have he (i : Fin M) (hi : i ∈ S) : wordDistance (C i) y = r := (Finset.mem_filter.mp hi).2
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, -2*∑ k, (mark (C i) y k-b)*(mark (C j) y k-b) :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
        centered_pair _ _ _ _ (he i hi) (he j hj)
    _ = _ := by
      simp only [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_comm (s:=S) (t:=Finset.univ)]
      simp only [sq,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def signedPairs (C : Fin M → Word n) (S : Finset (Fin M)) (D : ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S, if i = j then 0 else (wordDistance (C i) (C j) : ℝ)-D

theorem pairs_bound (C : Fin M → Word n) (y : Word n) (r : ℕ) (b : ℝ) :
    signedPairs C (sphere C y r) (radiusCost n r b) ≤ (sphere C y r).card * radiusCost n r b := by
  let D := radiusCost n r b
  let S := sphere C y r
  have he (i j : Fin M) :
      (if i = j then 0 else (wordDistance (C i) (C j) : ℝ)-D) =
        ((wordDistance (C i) (C j) : ℝ)-D)+(if i = j then D else 0) := by
    by_cases h : i=j
    · simp [h,wordDistance]
    simp [h]
  have hi (i) (h : i ∈ S) : (∑ j ∈ S, if i=j then D else 0) = D := by simp [h]
  change signedPairs C S D ≤ S.card * D
  unfold signedPairs
  simp only [he,Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl hi,Finset.sum_const,nsmul_eq_mul]
  apply add_le_of_nonpos_left
  rw [show D = radiusCost n r b from rfl]
  exact (sphere_variance C y r b).trans_le
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem pairs_wrong (C : Fin M → Word n) (y : Word n) (r : ℕ) (b : ℝ)
    (hD : 0 ≤ radiusCost n r b) (u : Fin M) :
    signedPairs C (sphere C y r) (radiusCost n r b) ≤
      2*radiusCost n r b*((sphere C y r).erase u).card := by
  let S := sphere C y r
  by_cases h : S.card ≤ 1
  · have he : signedPairs C S (radiusCost n r b) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      rw [ite_eq_left (Finset.card_le_one.mp h i hi j hj)]
    change signedPairs C S _ ≤ _
    rw [he]
    positivity
  · refine (pairs_bound C y r b).trans ?_
    have hc : S.card ≤ 2*(S.erase u).card := by
      by_cases hu : u ∈ S
      · rw [Finset.card_erase_of_mem hu]; omega
      rw [Finset.erase_eq_of_notMem hu]; omega
    have hh : (S.card:ℝ) ≤ 2*((S.erase u).card:ℝ) := by exact_mod_cast hc
    change (S.card:ℝ)*_ ≤ 2*_*(S.erase u).card
    linarith only [mul_le_mul_of_nonneg_right hh hD]

end Spectrum
end
open Lean Elab Command Spectrum in
run_cmd do
  for result in #[``mark_count,``mark_pair,``centered_pair,``sphere_variance,
      ``pairs_bound,``pairs_wrong] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
