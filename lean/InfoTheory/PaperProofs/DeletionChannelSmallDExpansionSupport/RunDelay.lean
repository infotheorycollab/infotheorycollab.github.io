import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunMean

/-! An exponential tail on the input bounds the first moment of its residual-run masses. This gives a linear estimate at the endpoint of the tail transform. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

def Exponential (p : RunLaw) :=
  ∃ C r : ℝ, 0 < C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ k : ℕ, p.tail k ≤ C*r^k

variable {p : RunLaw} {μ t : ℝ}

theorem Exponential.delay (h : Exponential p) : Summable (fun k : ℕ => k*p.tail k) := by
  obtain ⟨C,r,hC,hr,hu,hh⟩ := h
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖r‖ < 1 by rwa [norm_of_nonneg hr])).mul_left C
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (Nat.cast_nonneg _) (p.tail_unit k).1) ?_ hs
  intro k
  rw [pow_one,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hh k) (Nat.cast_nonneg _)

theorem drop_pow (ht : 0 ≤ t) (hu : t < 1) (k : ℕ) :
    1-t^k ≤ k*(1-t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    have hh : t^k ≤ 1 := pow_le_one₀ ht hu.le
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr hu.le) hh]

theorem drop_bound (h : Exponential p) (hm : HasSum p.moment μ)
    (ht : 0 ≤ t) (hu : t < 1) :
    μ - transform t p.tail ≤ (∑' k : ℕ, k*p.tail k)*(1-t) := by
  have he := (p.tail_sum hm).sub (p.tail_unit.series ht hu)
  refine hasSum_le ?_ he (h.delay.hasSum.mul_right (1-t))
  intro k
  change p.tail k - t^k*p.tail k ≤ (k:ℝ)*p.tail k*(1-t)
  linarith [mul_le_mul_of_nonneg_right (drop_pow ht hu k) (p.tail_unit k).1]

theorem tail_le_mean (hm : HasSum p.moment μ) (ht : 0 ≤ t) (hu : t < 1) :
    transform t p.tail ≤ μ :=
  hasSum_le (fun k => mul_le_of_le_one_left (p.tail_unit k).1 (pow_le_one₀ ht hu.le))
    (p.tail_unit.series ht hu) (p.tail_sum hm)

open Lean in
run_cmd do
  for nm in #[``Exponential.delay,``drop_pow,``drop_bound,``tail_le_mean] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
