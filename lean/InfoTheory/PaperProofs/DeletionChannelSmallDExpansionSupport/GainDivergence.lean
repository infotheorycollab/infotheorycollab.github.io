import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainSummation

/-! The entropy divergence has an explicit cubic coefficient and an explicit quartic difference for every admissible direction. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Singular (rightCoeff)

def baseDir : Direction := ⟨fun _ => 0,PolynomialGrowth.const 0⟩

theorem base_admissible : Admissible baseDir.val :=
  ⟨baseDir.property,⟨0,fun _ => le_rfl⟩,avg_const 0⟩

def score := centered center

def mix (f : ℕ → ℝ) (n : ℕ) :=
  (n+2:ℝ)/2*f (n+1)-(n+1:ℝ)*f n+n/2*f 0+∑ i ∈ range n, f i

def cubic (h : ℕ → ℝ) (n : ℕ) :=
  score n*(h n+mix score n)-(score n)^3/6

def quarticChange (h : ℕ → ℝ) (n : ℕ) :=
  score n*mix h n+h n*(mix score n-(score n)^2/2)+(h n)^2/2

theorem mix_complex (f : ℕ → ℝ) (n : ℕ) :
    B (fun i => (f i:ℂ)) n = (mix f n:ℂ) := by
  unfold B forward partialSum mix
  rw [Fin.sum_univ_eq_sum_range (fun i => (f i:ℂ))]
  push_cast
  rfl

theorem adjusted_cubic (a : Direction) (n : ℕ) :
    adjusted (ratio a n) 3 = (cubic a.val n:ℂ) := by
  rw [(adjusted_ratio a n).2.2.1,show Z = (fun i => (score i:ℂ)) from rfl,mix_complex]
  unfold cubic H
  push_cast
  rfl

theorem adjusted_quartic (a : Direction) (n : ℕ) :
    adjusted (ratio a n) 4 - adjusted (ratio baseDir n) 4 = (quarticChange a.val n:ℂ) := by
  have he : Δ a baseDir = (fun i => (a.val i:ℂ)) := by
    ext i : 1
    simp [Δ,H,baseDir]
  rw [adjusted_difference,he,show Z = (fun i => (score i:ℂ)) from rfl,
    mix_complex,mix_complex]
  simp [quarticChange,H,baseDir]

variable {a : Direction}

theorem divergence_first (ha : Admissible a.val) : rightCoeff (divergence a) 1 = 0 := by
  rw [← (adjusted_sum ha 0).tsum_eq]
  simp [(fun n => (adjusted_ratio a n).1)]

theorem divergence_second (ha : Admissible a.val) :
    rightCoeff (divergence a) 2 = avg (fun n => (score n)^2)/2 := by
  rw [← (adjusted_sum ha 1).tsum_eq,avg,← tsum_div_const]
  refine tsum_congr (fun n => ?_)
  have hh : adjusted (ratio a n) 2 = (((score n)^2/2:ℝ):ℂ) := by
    rw [(adjusted_ratio a n).2.1]
    push_cast
    rfl
  rw [hh,Complex.ofReal_re,mul_div_assoc]

theorem divergence_third (ha : Admissible a.val) :
    HasSum (fun n => fairRun.mass n*cubic a.val n) (rightCoeff (divergence a) 3) := by
  refine (adjusted_sum ha 2).congr_fun (fun n => ?_)
  rw [adjusted_cubic,Complex.ofReal_re]

theorem divergence_fourth (ha : Admissible a.val) :
    HasSum (fun n => fairRun.mass n*quarticChange a.val n)
      (rightCoeff (divergence a) 4-rightCoeff (divergence baseDir) 4) := by
  refine ((adjusted_sum ha 3).sub (adjusted_sum base_admissible 3)).congr_fun (fun n => ?_)
  rw [← mul_sub,← Complex.sub_re,adjusted_quartic,Complex.ofReal_re]

open Lean in
run_cmd do
  for nm in #[``base_admissible,``mix_complex,``adjusted_cubic,``adjusted_quartic,``divergence_first,``divergence_second,``divergence_third,``divergence_fourth] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
