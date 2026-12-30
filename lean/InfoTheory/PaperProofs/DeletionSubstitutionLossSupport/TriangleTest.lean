import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TriangleClip
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LagSignal
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open Real InfoTheory
open Quadratic (sign)
variable {m b : ℕ}
open InnerProductSpace
open scoped RealInnerProductSpace
variable {k : ℕ} {δ s : ℝ}

theorem sum_cut (hk : k ≤ m) (f : ℕ → ℝ) :
    (∑ j : Fin m, if j.val < k then f j.val else 0) = ∑ j ∈ Finset.range k, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then f j else 0),← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

theorem odd_squares (k : ℕ) :
    (∑ j ∈ Finset.range k, (2*((k:ℝ)-j)-1)^2) = k*(4*(k:ℝ)^2-1)/3 := by
  have he (n : ℕ) :
      (∑ j ∈ Finset.range n, (2*(j:ℝ)+1)^2) = n*(4*(n:ℝ)^2-1)/3 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring
  rw [← he k,← Finset.sum_range_reflect (fun j => (2*(j:ℝ)+1)^2)]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  ring

noncomputable def triangle (b m k : ℕ) (δ s : ℝ) : Plane b m :=
  WithLp.toLp 2 fun a => if a.2.1.val < k then
    if a.2.2 then √(δ*s)*(2*((k:ℝ)-a.2.1.val)-1)/(2*k) else 0 else 0

theorem triangle_sq (hδ : 0 ≤ δ) (hs : 0 < s) (hk : k ≤ m) (ha : (k:ℝ)*s = a₀) :
    ‖triangle b m k δ s‖^2 ≤ b*δ*(a₀/3) := by
  have hp : 0 < (k:ℝ) := by
    have h' : k ≠ 0 := by intro e; norm_num [e,a₀] at ha
    positivity
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  have he (i : Fin b) :
      (∑ p, (triangle b m k δ s (i,p))^2) ≤ δ*(a₀/3) := by
    rw [Fintype.sum_prod_type]
    let f (j : ℕ) := δ*s/(2*k)^2 * (2*((k:ℝ)-j)-1)^2
    refine le_trans (b := ∑ j : Fin (m+1), if j.val < k then f j.val else 0) ?_ ?_
    · apply Finset.sum_le_sum
      intro j _
      rw [Fintype.sum_bool]
      by_cases hj : j.val < k
      · simp [triangle,hj,f,div_pow,mul_pow,sq_sqrt (mul_nonneg hδ hs.le)]
        exact le_of_eq (by ring)
      simp [triangle,hj]
    rw [sum_cut (by omega)]
    unfold f
    rw [← Finset.mul_sum,odd_squares,← ha]
    field_simp
    nlinarith
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) fun i _ => he i) ?_
  simp [mul_assoc]

set_option maxHeartbeats 520000 in
theorem triangle_pair (hδ : 0 ≤ δ) (hs : 0 < s) (hk : k ≤ m) (P : Space b m) :
    ⟪triangle b m k δ s,signal δ s P⟫ =
      ∑ i, δ*(s/(4*k)*triangular k (knotSeq (P i))) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type,triangular,Finset.mul_sum,Finset.mul_sum,
    ← sum_cut (show k ≤ m+1 by omega)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  by_cases hj : j.val < k
  · have h1 : knotSeq (P i) j.val = knot (P i) j.castSucc := knotSeq_apply (P i) j.castSucc
    have h2 : knotSeq (P i) (j.val+1) = knot (P i) j.succ := knotSeq_apply (P i) j.succ
    simp only [triangle,signal,WithLp.ofLp_toLp,if_pos hj,h1,h2,coeff,if_true,Bool.false_eq_true,
      if_false,mul_zero,zero_mul,add_zero,zero_add]
    have he := sq_sqrt (mul_nonneg hδ hs.le)
    ring_nf
    rw [he]
  simp [triangle,hj]

run_cmd do
  for result in #[``sum_cut, ``odd_squares, ``triangle_sq, ``triangle_pair] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
