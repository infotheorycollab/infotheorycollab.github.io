import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RawConvolution

/-! Recover each coefficient of the output law without exchanging complex integrals or infinite sums under an unproved analytic continuation. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

variable {X : StationaryLaw} {p q : RunLaw} {μ ν d s : ℝ}

theorem recurrence_transform (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (hq : Residual (X.thinned hd hu) q ν) (hs : 0 < s) (hv : s < 1) :
    transform s q.mass = transform s (fun k => raw p d (k+1)) +
      p.pgf d * transform s (convolution p q d) := by
  have ht := p.pgf_bound (by nlinarith : 0 ≤ d+(1-d)*s) (by nlinarith)
  have hg := p.pgf_bound hd hu.le
  have hh : 0 < 1 - p.pgf d*p.pgf (d+(1-d)*s) := by nlinarith
  have he := (eq_div_iff hh.ne').mp (h.output_pgf hd hu hq hs.le hv.le)
  rw [← q.mass_transform,← raw_transform p hd hu hs.le hv.le] at he
  have hf := (raw_unit p hd hu).restart hs.le hv
  rw [raw_zero p hd hu] at hf
  rw [convolution_transform p q hd hu hs.le hv]
  apply mul_left_cancel₀ hs.ne'
  linarith

theorem recurrence (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (hq : Residual (X.thinned hd hu) q ν) (n : ℕ) :
    q.mass n = raw p d (n+1) + p.pgf d * convolution p q d n := by
  let r := fun k => raw p d (k+1)
  let c := convolution p q d
  let f := fun k => (1/2:ℝ)*r k + (p.pgf d/2)*c k
  have hr : UnitSeq r := (raw_unit p hd hu).shift
  have hc : UnitSeq c := convolution_unit p q hd hu
  have hg := p.pgf_bound hd hu.le
  have hf : UnitSeq f := by
    intro k
    unfold f
    constructor <;> nlinarith [(hr k).1,(hr k).2,(hc k).1,(hc k).2]
  have hh (s : ℝ) (hs : 0 < s) (hv : s < 1) :
      1 * transform s q.mass = 2 * transform s f := by
    rw [recurrence_transform h hd hu hq hs hv,
      UnitSeq.linear (v := f) (a := 1/2) (b := p.pgf d/2) hr hc (fun _ => rfl) hs.le hv]
    unfold c r
    ring
  have ht := unit_unique q.mass_unit hf zero_le_one (by norm_num : (0:ℝ) ≤ 2) hh n
  unfold f r c at ht
  linarith

open Lean in
run_cmd do
  for nm in #[``recurrence_transform,``recurrence] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
