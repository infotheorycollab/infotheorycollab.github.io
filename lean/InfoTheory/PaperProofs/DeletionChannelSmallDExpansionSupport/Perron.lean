import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Subeigen
import Mathlib.Tactic.Linarith

/-! A primitive nonnegative matrix has a strictly positive eigenpair.
One positive power transports strict slack at any coordinate to strict
slack everywhere, contradicting minimality of the subeigenvalue. -/
noncomputable section
open Finset Matrix
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

omit [Nonempty ι] [DecidableEq ι] in
theorem positive_rows {W : Matrix ι ι ℝ} (hp : ∀ i j, 0 < W i j)
    {x : ι → ℝ} (hx : 0 ≤ x) (j : ι) (hj : 0 < x j) (i : ι) :
    0 < (W *ᵥ x) i := by
  exact sum_pos' (fun k _ => mul_nonneg (hp i k).le (hx k))
    ⟨j, mem_univ j, mul_pos (hp i j) hj⟩

omit [Nonempty ι] in
theorem iterate_eigen {W : Matrix ι ι ℝ} {x : ι → ℝ} {t : ℝ}
    (h : W *ᵥ x = t • x) (k : ℕ) :
    W^k *ᵥ x = (t^k) • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']

theorem perron_positive (W : Matrix ι ι ℝ) (hw : ∀ i j, 0 ≤ W i j)
    (k : ℕ) (hk : 0 < k) (hp : ∀ i j, 0 < (W^k) i j) :
    ∃ (t : ℝ) (x : ι → ℝ), 0 < t ∧ (∀ i, 0 < x i) ∧ W *ᵥ x = t • x := by
  obtain ⟨t,x,ht,hx,⟨j,hj⟩,he,hmin⟩ := min_subeigen W hw
  let y := W^k *ᵥ x
  have hy : ∀ i, 0 < y i := positive_rows hp hx j (by rw [hj]; norm_num)
  have heq : W *ᵥ x = t • x := by
    by_contra hne
    obtain ⟨l,hl⟩ := Function.ne_iff.mp hne
    have hslack : 0 ≤ t • x - W *ᵥ x := fun i => sub_nonneg.mpr (he i)
    have hl' : 0 < (t • x - W *ᵥ x) l := sub_pos.mpr (lt_of_le_of_ne (he l) hl)
    have hstrict (i : ι) : (W *ᵥ y) i / y i < t := by
      have hh := positive_rows hp hslack l hl' i
      rw [mulVec_sub, mulVec_smul, mulVec_mulVec, ← pow_succ, pow_succ' W,
        ← mulVec_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh
      exact (div_lt_iff₀ (hy i)).mpr (sub_pos.mp hh)
    obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun i => (W *ᵥ y) i / y i) univ_nonempty
    refine (hstrict i).not_ge (hmin _ y (div_nonneg ?_ (hy i).le) hy (fun m => ?_))
    · exact sum_nonneg fun l _ => mul_nonneg (hw i l) (hy l).le
    · exact (div_le_iff₀ (hy m)).mp (hi m (mem_univ _))
  have he' : y = (t^k) • x := iterate_eigen heq k
  have ht' : 0 < t := by
    rcases ht.eq_or_lt with h|h
    · have hh := hy j
      rw [he', ← h, zero_pow hk.ne', zero_smul, Pi.zero_apply] at hh
      exact False.elim (lt_irrefl _ hh)
    exact h
  refine ⟨t,x,ht',fun i => ?_,heq⟩
  have hh := hy i
  rw [he', Pi.smul_apply, smul_eq_mul] at hh
  exact pos_of_mul_pos_right hh (pow_nonneg ht k)

open Lean in
run_cmd do
  for nm in #[``positive_rows, ``iterate_eigen, ``perron_positive] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
