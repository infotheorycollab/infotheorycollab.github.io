import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RawRecurrence
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RawComplex

/-! Triangular continuation of the actual merged run law. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

def outputC (a : ℝ) (t z : ℂ) (n : ℕ) : ℂ :=
  let r := rawC a t z
  (r (n+1)+r 0 * ∑ k : Fin n, r (n-k.val) * outputC a t z k.val) / (1-r 0^2)
termination_by n

variable {X : StationaryLaw} {p q : RunLaw} {a t μ ν d : ℝ}

theorem convolution_split (p q : RunLaw) (d : ℝ) (n : ℕ) :
    convolution p q d n =
      (∑ k : Fin n, raw p d (n-k.val)*q.mass k.val) + raw p d 0*q.mass n := by
  rw [Fin.sum_univ_eq_sum_range (fun k => raw p d (n-k)*q.mass k),convolution,
    ← sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  rw [sum_range_succ,Nat.sub_self,Nat.sub_zero]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [Nat.sub_sub_self (mem_range.mp hk).le]

theorem output_real (hm : Matches (affine a) t p) (h : Residual X p μ)
    (hd : 0 ≤ d) (hu : d < 1) (hq : Residual (X.thinned hd hu) q ν) (n : ℕ) :
    outputC a t d n = (q.mass n:ℂ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [outputC]
    have hh := recurrence h hd hu hq n
    rw [convolution_split,raw_zero p hd hu] at hh
    have hg := p.pgf_bound hd hu.le
    have hn : 1 - p.pgf d ^ 2 ≠ 0 := by nlinarith
    have he : raw p d (n+1) + p.pgf d * (∑ k : Fin n, raw p d (n-k.val)*q.mass k.val) =
        q.mass n * (1-p.pgf d^2) := by linarith
    have hi (k : Fin n) := ih k.val k.isLt
    simp_rw [hi,raw_real hm,raw_zero p hd hu]
    apply (div_eq_iff (by exact_mod_cast hn : 1-(p.pgf d:ℂ)^2 ≠ 0)).mpr
    exact_mod_cast he

open Lean in
run_cmd do
  for nm in #[``convolution_split,``output_real] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
