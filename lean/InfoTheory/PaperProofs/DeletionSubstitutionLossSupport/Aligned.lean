import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Marginal

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {n k : ℕ} {ρ q : ℝ} (hr : ρ ∈ Interior) (hq : q ∈ Interior)

theorem fixed_info (P : ProbDist (Word n)) (x : Word n) (u : Word n) :
    let W := channel hr hq n
    let r := row hr (extract u x)
    (∑ y, r.pmf y * (log (W.trans x (emit n y)) - log ((W.joint P).snd.pmf (emit n y)))) =
      cost r (marginal hr hq P (count u)) - cost r (givenLength hr hq x (count u)) := by
  dsimp only
  rw [cost,cost,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  have hs := (slice_positive hq (count_le u)).ne'
  have hp := (given_pos hr hq x (count u) y).ne'
  have hy := (marginal_pos hr hq P (count u) y).ne'
  have hx := (row_pos hr (extract u x) y).ne'
  rw [density hr hq x (count_le u),marginal_emit hr hq P (count_le u),
    log_mul hs hp,log_mul hs hy,log_div hx hy,log_div hx hp]
  ring

noncomputable def alignment (x : Word n) := ∑ u, (masks hq n).pmf u *
  cost (row hr (extract u x)) (givenLength hr hq x (count u))

theorem alignment_nonneg (x : Word n) : 0 ≤ alignment hr hq x := by
  unfold alignment
  apply Finset.sum_nonneg
  intro u _
  apply mul_nonneg ((masks hq _).nonneg _)
  exact le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (sq_cost _ _ (row_pos hr _) (given_pos hr hq x _))

theorem aligned_info (P : ProbDist (Word n)) :
    (channel hr hq n).mutualInfo P * log 2 =
      (∑ x, P.pmf x * ∑ u, (masks hq n).pmf u *
        cost (row hr (extract u x)) (marginal hr hq P (count u))) -
      ∑ x, P.pmf x * alignment hr hq x := by
  rw [info_nats,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_sub,masks_first,alignment,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [← mul_sub,← fixed_info hr hq P x u]
  rfl

noncomputable def testLength (g : ∀ k, Word k → ℝ) (k : ℕ) (z : Output n) :=
  ∑ y : Word k, if emit n y = z then g k y else 0

theorem length_test (g : ∀ k, Word k → ℝ) (hk : k ≤ n) {m : ℕ} (hm : m ≤ n) (v : Word m) :
    testLength g k (emit n v) = if m = k then g m v else 0 := by
  by_cases h : m = k
  · subst m
    simp [testLength,(emit_inj hk).eq_iff]
  have hn (y : Word k) : emit n y ≠ emit n v := fun he => h (emit_length hk hm y v he).symm
  simp [testLength,h,hn]

theorem fixed_average (P : ProbDist (Word n)) (g : ∀ k, Word k → ℝ) (hk : k ≤ n) :
    (∑ x, P.pmf x * ∑ u, (if count u = k then (masks hq n).pmf u else 0) *
      ∑ y, (row hr (extract u x)).pmf y * g (count u) y) =
    sliceMass hq n k * ∑ y, (marginal hr hq P k).pmf y * g k y := by
  apply Eq.trans _ ((marginal_test (channel hr hq n) P (testLength g k)).trans ?_)
  · apply Finset.sum_congr rfl
    intro x _
    rw [masks_first]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    change _ = (masks hq n).pmf u * ∑ v, (row hr (extract u x)).pmf v * testLength g k (emit n v)
    simp only [length_test g hk (count_le u)]
    by_cases h : count u = k
    · simp only [if_pos h]
    · simp only [if_neg h,zero_mul,mul_zero,Finset.sum_const_zero]
  · simp only [testLength,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    simp [marginal_emit hr hq P hk,mul_assoc]

run_cmd do
  for result in #[``fixed_info, ``alignment_nonneg, ``aligned_info, ``length_test, ``fixed_average] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
