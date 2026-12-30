import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Bounded

/-! Cancellation of a signed geometric skip against a first-order
difference on the left. Skips themselves are defined by right extension. -/
noncomputable section
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

variable {f g : Law} {t : ℝ}

def Difference (t : ℝ) (f g : Law) :=
  ∀ v, (1-t) * f v = g v - t * (g (false::v) + g (true::v))

theorem skip_difference (h : Difference t f g) (k : ℕ) (v : List Bool) :
    (1-t) * skip k f v =
      skip k g v - t * (skip k g (false::v) + skip k g (true::v)) := by
  induction k generalizing v with
  | zero => exact h v
  | succ k ih =>
    simp only [skip, List.cons_append]
    rw [mul_add, ih, ih]
    ring

theorem avg_cancel (ht : 2 * |t| < 1) (hg : Bdd g) (h : Difference t f g) :
    avg t f [] = g [] := by
  obtain ⟨C,hc⟩ := hg
  let a := fun k : ℕ => t^k * skip k g []
  have ha : Summable a := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun k => norm_nonneg _) ?_
      ((summable_geometric_of_lt_one (by positivity) ht).mul_right C))
    intro k
    unfold a
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
    exact (mul_le_mul_of_nonneg_left (skip_abs hc k []) (pow_nonneg (abs_nonneg t) k)).trans_eq
      (by ring)
  have he (k : ℕ) : ((1-t)*t^k)*skip k f [] = a k - a (k+1) := by
    unfold a
    rw [pow_succ, skip, mul_comm (1-t), mul_assoc, skip_difference h]
    simp only [List.nil_append]
    ring
  unfold avg
  simp_rw [he]
  rw [ha.tsum_sub ((summable_nat_add_iff 1).mpr ha)]
  have hh := ha.tsum_eq_zero_add
  rw [hh]
  simp [a, skip]

open Lean in
run_cmd do
  for nm in #[``skip_difference, ``avg_cancel] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
