import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunKernel

/-! Construction of the stationary alternating renewal law from any finite-mean positive integer-valued distribution. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

namespace RunLaw
variable (p : RunLaw) {μ : ℝ}

def cylinder (μ : ℝ) : Law
  | [] => 1
  | a::w => p.delayed a 0 w / (2*μ)

theorem delayed_shift (a : Bool) (k n : ℕ) (w : List Bool) :
    p.delayed a k (List.replicate n a ++ w) = p.delayed a (k+n) w := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,delayed,ite_eq_left rfl,ih]
    congr 1
    omega

theorem stationary (hm : HasSum p.moment μ) (hp : 0 < μ) :
    Consistent (p.cylinder μ) := by
  have hh : p.delayed false 0 [] = μ ∧ p.delayed true 0 [] = μ := by
    simp [delayed,more,(p.tail_sum hm).tsum_eq]
  refine ⟨rfl,?_⟩
  intro w
  cases w with
  | nil =>
    simp only [List.nil_append,cylinder,hh.1,hh.2]
    constructor <;> field_simp <;> ring
  | cons a w =>
    constructor
    · simp only [cylinder,← add_div,delayed]
      have he := p.difference hm a 0 w
      cases a <;> simp [p.tail_zero] <;> rw [he]; ring
    · simp only [List.cons_append,cylinder,← add_div,p.delayed_total hm]

theorem realize (hm : HasSum p.moment μ) (hp : 0 < μ) :
    ∃ X : StationaryLaw, Residual X p μ := by
  let X : StationaryLaw := ⟨p.cylinder μ,p.stationary hm hp,by
    intro w
    cases w with
    | nil => exact zero_le_one
    | cons a w => exact div_nonneg (p.delayed_nonneg a 0 w) (by positivity)⟩
  refine ⟨X,hp,hm,fun a => p.full a 0,fun _ => p.tail_zero,?_⟩
  intro a k w
  dsimp only [X]
  rw [runPrefix,List.replicate_succ,List.cons_append,cylinder,p.delayed_shift,Nat.zero_add,
    delayed,← mul_div_assoc]
  cases a <;> simp

end RunLaw

open Lean in
run_cmd do
  for nm in #[``RunLaw.delayed_shift,``RunLaw.stationary,``RunLaw.realize] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
