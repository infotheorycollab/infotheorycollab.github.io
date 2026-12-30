import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainUniform

/-! Continue the merged output law by the triangular recurrence and control the denominator. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Singular (recurrence convolution_split raw_zero raw)
def outputC (a : Direction) (t z : ℂ) (n : ℕ) : ℂ :=
  let r := rawC a t z
  (r (n+1)+r 0 * ∑ k : Fin n, r (n-k.val) * outputC a t z k.val) / (1-r 0^2)
termination_by n

variable {X : StationaryLaw} {p q : RunLaw} {a : Direction} {t μ ν d : ℝ}


theorem output_real (hm : Matches (tiltScore a.val) t p) (h : Residual X p μ)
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


def size (a : Direction) (b : ℝ) := ∑' n, rowMajor a b n

structure SafePath (a : Direction) (T : ℂ → ℂ) (δ R b : ℝ) : Prop extends DiskPath T δ R b where
  atom : ∀ z ∈ region δ, ‖rawC a (T z) z 0‖ ≤ 1/2
  cost : ∀ z ∈ region δ, ‖rawC a (T z) z 0‖ * size a b ≤ 1/4

variable {a : Direction} {T : ℂ → ℂ} {δ R b : ℝ}

theorem SafePath.denominator (h : SafePath a T δ R b) (z : ℂ) (hz : z ∈ region δ) :
    3/4 ≤ ‖1 - rawC a (T z) z 0 ^ 2‖ := by
  refine le_trans ?_ (norm_sub_norm_le (1:ℂ) _)
  rw [norm_one,norm_pow]
  nlinarith [h.atom z hz,norm_nonneg (rawC a (T z) z 0)]

theorem SafePath.analytic_output (h : SafePath a T δ R b) (n : ℕ) :
    DifferentiableOn ℂ (fun z => outputC a (T z) z n) (region δ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    conv => pattern (fun z => outputC a (T z) z n); ext z; rw [outputC]
    have hs : DifferentiableOn ℂ (fun z =>
        ∑ k : Fin n, rawC a (T z) z (n-k.val)*outputC a (T z) z k.val) (region δ) := by
      apply DifferentiableOn.fun_sum
      intro k _
      exact (h.raw_diff a (n-k.val)).mul (ih k.val k.isLt)
    have hd : DifferentiableOn ℂ (fun z => 1-rawC a (T z) z 0 ^ 2) (region δ) :=
      (differentiableOn_const (c := (1:ℂ))).sub ((h.raw_diff a 0).pow 2)
    refine ((h.raw_diff a (n+1)).add ((h.raw_diff a 0).mul hs)).div hd ?_
    intro z hz
    exact norm_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le (h.denominator z hz))



open Lean in
run_cmd do
  for nm in #[``output_real,``SafePath.denominator,``SafePath.analytic_output] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
