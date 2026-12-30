import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunPower

/-! Solve a one-step discounted recurrence and identify the transforms of run tails and mass. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

open Filter
open scoped Topology
variable {s : ℝ} {f g : ℕ → ℝ}

theorem resolve {A B : ℝ} (hf : ∀ k, 0 ≤ f k ∧ f k ≤ B)
    (hg : UnitSeq g) (hs : 0 ≤ s) (hu : s < 1)
    (he : ∀ k, f k = s * f (k+1) + g k * A) : f 0 = transform s g * A := by
  have h₁ := (hg.series hs hu).tendsto_sum_nat.mul_const A
  have h₂ : Tendsto (fun n => s^n * f n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n : ℕ => s^n * B)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs hu).mul_const B
    · intro n
      exact mul_nonneg (pow_nonneg hs _) (hf n).1
    · intro n
      exact mul_le_mul_of_nonneg_left (hf n).2 (pow_nonneg hs _)
  have ht (n : ℕ) : (∑ k ∈ range n, s^k * g k) * A + s^n * f n = f 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      linarith [congrArg (fun x => s^n*x) (he n)]
  have hh := h₁.add h₂
  simp only [ht,add_zero] at hh
  exact tendsto_nhds_unique tendsto_const_nhds hh

theorem RunLaw.mass_unit (p : RunLaw) : UnitSeq p.mass :=
  fun n => ⟨p.nonneg n, (p.total.summable.le_tsum n (fun i _ => p.nonneg i)).trans_eq
    p.total.tsum_eq⟩

theorem RunLaw.tail_unit (p : RunLaw) : UnitSeq p.tail := by
  intro k
  refine ⟨sub_nonneg.mpr ?_,sub_le_self _ (sum_nonneg fun i _ => p.nonneg i)⟩
  exact (p.total.summable.sum_le_tsum _ (fun i _ => p.nonneg i)).trans_eq p.total.tsum_eq

theorem RunLaw.mass_transform (p : RunLaw) : s * transform s p.mass = p.pgf s := by
  rw [transform,← tsum_mul_left,pgf]
  apply tsum_congr
  intro k
  rw [pow_succ]
  ring

theorem RunLaw.tail_transform (p : RunLaw) (hs : 0 ≤ s) (hu : s < 1) :
    (1-s) * transform s p.tail = 1-p.pgf s := by
  have he := p.tail_unit.restart hs hu
  rw [p.tail_zero] at he
  have ht := UnitSeq.linear (v := p.tail) (a := 1) (b := 1)
    p.mass_unit p.tail_unit.shift (fun k => by simpa using p.tail_step k) hs hu
  rw [← p.mass_transform]
  linarith [congrArg (fun x => s*x) ht]

open Lean in
run_cmd do
  for nm in #[``resolve,``RunLaw.mass_unit,``RunLaw.tail_unit,``RunLaw.mass_transform,``RunLaw.tail_transform] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
