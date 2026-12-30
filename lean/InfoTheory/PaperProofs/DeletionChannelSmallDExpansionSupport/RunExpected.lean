import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunDelay
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunLinear
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunTotal

/-! Finite expected waiting time for the initial change of the thinned process, using the tail transform at the boundary. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

variable {X : StationaryLaw} {p : RunLaw} {μ d : ℝ}

theorem Residual.endpoint (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    {s : ℝ} (hs : 0 ≤ s) (hv : s < 1) (a : Bool) :
    let t := d+(1-d)*s
    let u := p.pgf d
    let R := transform s (changed (X.thinned hd hu) a [])
    (2*μ)*(1-u*p.pgf t)*R = (1-u)*transform t p.tail := by
  have hh := h.merge hd hu hs hv a []
  dsimp only at hh ⊢
  rw [h.changed_transform hd hu hs hv]
  have ha := (eq_div_iff (show 2*μ ≠ 0 by have := h.pos; positivity)).mp
    (h.observe_first hd hu (!a))
  linarith [congrArg (fun x => (2*μ)*transform (d+(1-d)*s) p.tail*x) hh,
    congrArg (fun x => (1-p.pgf d)*transform (d+(1-d)*s) p.tail*x) ha]

theorem Residual.delay (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (hp : Exponential p) (a : Bool) :
    Summable (fun k : ℕ => (k+1:ℝ)*changed (X.thinned hd hu) a [] k) := by
  let r := changed (X.thinned hd hu) a []
  let D := ∑' k : ℕ, k*p.tail k
  let u := p.pgf d
  have hm := h.pos
  have hD : 0 ≤ D := tsum_nonneg fun k => mul_nonneg (Nat.cast_nonneg k) (p.tail_unit k).1
  have h₀ : 0 ≤ u := (p.pgf_bound hd hu.le).1
  have h₁ : 0 < 1-u := sub_pos.mpr ((p.pgf_bound hd hu.le).2.trans_lt hu)
  have hh : HasSum r (1/2:ℝ) := h.changed_sum hd hu a
  suffices ht : Summable (fun k : ℕ => k*r k) by
    simpa only [add_mul,one_mul,r] using ht.add hh.summable
  apply moment_of_linear (changed_unit _ _ _) hh
    (C := ((1-u)*D+μ*u*μ) / (2*μ*(1-u)))
  intro s hs hv
  let t := d+(1-d)*s
  have ht : 0 ≤ t := by unfold t; nlinarith
  have hv' : t < 1 := by unfold t; nlinarith
  have hm' : 1-t ≤ 1-s := by unfold t; nlinarith
  have hk : μ-transform t p.tail ≤ D*(1-s) :=
    (drop_bound hp h.mean ht hv').trans (mul_le_mul_of_nonneg_left hm' hD)
  have he : 1-p.pgf t ≤ μ*(1-s) := by
    rw [← p.tail_transform ht hv',mul_comm]
    exact mul_le_mul (tail_le_mean h.mean ht hv') hm' (by linarith) hm.le
  have hz : 0 ≤ 1/2-transform s r := sub_nonneg.mpr
    (hasSum_le (fun k => mul_le_of_le_one_left ((changed_unit _ _ _) k).1
      (pow_le_one₀ hs hv.le)) ((changed_unit _ _ _).series hs hv) hh)
  have hw : 1-u ≤ 1-u*p.pgf t := by
    have := (p.pgf_bound ht hv'.le).2
    nlinarith
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have ha : 2*μ*(1-u*p.pgf t)*transform s r = (1-u)*transform t p.tail :=
    h.endpoint hd hu hs hv a
  linarith [mul_le_mul_of_nonneg_left hk h₁.le,
    mul_le_mul_of_nonneg_left he (mul_nonneg hm.le h₀),
    mul_le_mul_of_nonneg_left hw (mul_nonneg (by positivity : 0 ≤ 2*μ) hz)]

open Lean in
run_cmd do
  for nm in #[``Residual.endpoint,``Residual.delay] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
