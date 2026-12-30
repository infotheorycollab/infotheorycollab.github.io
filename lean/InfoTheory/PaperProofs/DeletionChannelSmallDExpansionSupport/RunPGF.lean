import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunOutput

/-! Identify the output run law by its probability generating function on the closed unit interval. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

variable {X : StationaryLaw} {p q : RunLaw} {μ ν d s : ℝ}

theorem Residual.transform_tail (h : Residual X p μ) :
    transform s (changed X false []) = transform s p.tail / (2*μ) := by
  have he (k) : changed X false [] k = p.tail k / (2*μ) := h.first false k
  simp_rw [transform,he,← mul_div_assoc,tsum_div_const]

theorem Residual.output_pgf (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (hq : Residual (X.thinned hd hu) q ν) (hs : 0 ≤ s) (hv : s ≤ 1) :
    q.pgf s = (p.pgf (d+(1-d)*s) - p.pgf d) / (1-p.pgf d*p.pgf (d+(1-d)*s)) := by
  have h₁ := p.pgf_bound hd hu.le
  rcases hv.eq_or_lt with he|hv
  · subst s
    rw [mul_one,show d+(1-d)=1 by ring,p.at_one,q.at_one,mul_one,
      div_self (show 1-p.pgf d ≠ 0 by linarith)]
  have h₂ := p.pgf_bound (by nlinarith : 0 ≤ d+(1-d)*s) (by nlinarith)
  have hp : 0 < 1-p.pgf d*p.pgf (d+(1-d)*s) := by nlinarith
  have hn := hq.pos
  have ht := h.ratio hd hu hs hv false []
  rw [hq.transform_tail,show changed (X.thinned hd hu) false [] 0 =
    q.tail 0 / (2*ν) from hq.first false 0,q.tail_zero,← mul_div_assoc,mul_one] at ht
  have he : transform s q.tail = tailRatio p d s := by
    field_simp at ht
    exact ht
  have hh := q.tail_transform hs hv
  rw [he,tailRatio,← mul_div_assoc,div_eq_iff (mul_pos (sub_pos.mpr hv) hp).ne'] at hh
  apply (eq_div_iff hp.ne').mpr
  apply mul_left_cancel₀ (sub_pos.mpr hv).ne'
  linarith

open Lean in
run_cmd do
  for nm in #[``Residual.transform_tail,``Residual.output_pgf] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
