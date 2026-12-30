import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunLaw
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RateStep

/-! Cylinder description of a stationary alternating renewal process. The tail law of the first run multiplies a continuation law independent of that run's length. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

open Filter
open scoped Topology

def RunLaw.tail (p : RunLaw) (n : ℕ) := 1 - ∑ k ∈ range n, p.mass k

theorem RunLaw.tail_zero (p : RunLaw) : p.tail 0 = 1 := by simp [tail]

theorem RunLaw.tail_step (p : RunLaw) (n : ℕ) : p.tail n = p.mass n + p.tail (n+1) := by
  rw [tail,tail,sum_range_succ]
  ring

theorem RunLaw.tail_limit (p : RunLaw) : Tendsto p.tail atTop (𝓝 0) := by
  unfold RunLaw.tail; simpa using p.total.tendsto_sum_nat.const_sub 1

def runPrefix (a : Bool) (k : ℕ) := List.replicate (k+1) a

theorem runPrefix_step (a : Bool) (k : ℕ) : runPrefix a (k+1) = a :: runPrefix a k :=
  List.replicate_succ

structure Residual (X : StationaryLaw) (p : RunLaw) (μ : ℝ) : Prop where
  pos : 0 < μ
  mean : HasSum (fun n : ℕ => (n+1:ℝ)*p.mass n) μ
  factor : ∃ f : Bool → Law, (∀ a, f a [] = 1) ∧
    ∀ a k w, X.prob (runPrefix a k ++ ((!a)::w)) = p.tail k * (f (!a) w / (2*μ))

variable {X : StationaryLaw} {p : RunLaw} {μ : ℝ}

theorem Residual.first (h : Residual X p μ) (a : Bool) (k : ℕ) :
    X.prob (runPrefix a k ++ [!a]) = p.tail k / (2*μ) := by
  obtain ⟨f,hf,he⟩ := h.factor
  rw [he,hf,← mul_div_assoc,mul_one]

theorem Residual.split (h : Residual X p μ) (a : Bool) (k : ℕ) (w : List Bool) :
    ∃ r : ℝ, X.prob (runPrefix a k ++ ((!a)::w)) = p.tail k*r ∧
      X.prob (a::(runPrefix a k ++ ((!a)::w))) = p.tail (k+1)*r ∧
      X.prob ((!a)::(runPrefix a k ++ ((!a)::w))) = p.mass k*r := by
  obtain ⟨f,hf,he⟩ := h.factor
  have ht := he a (k+1) w
  rw [runPrefix_step,List.cons_append] at ht
  refine ⟨_,he a k w,ht,?_⟩
  have hl := (X.consistent.2 (runPrefix a k ++ ((!a)::w))).1
  rw [he a k w,p.tail_step k,add_mul] at hl
  cases a <;> simp only [Bool.not_false,Bool.not_true] at * <;> linarith

open Lean in
run_cmd do
  for nm in #[``RunLaw.tail_zero,``RunLaw.tail_step,``RunLaw.tail_limit,``runPrefix_step,``Residual.first,``Residual.split] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
