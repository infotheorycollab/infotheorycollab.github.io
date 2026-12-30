import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunMerge

/-! Transform of the output cylinders ending the initial residual run. The continuation factor is kept separate from the scalar ratio. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

variable {X : StationaryLaw} {p : RunLaw} {μ d s : ℝ}

def changed (Y : StationaryLaw) (a : Bool) (w : List Bool) (k : ℕ) :=
  Y.prob (runPrefix a k ++ ((!a)::w))

theorem changed_unit (Y : StationaryLaw) (a : Bool) (w : List Bool) :
    UnitSeq (changed Y a w) := fun _ => ⟨Y.nonneg _,Y.atom_le _⟩

theorem Residual.changed_transform (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (hs : 0 ≤ s) (hv : s < 1) (a : Bool) (w : List Bool) :
    transform s (changed (X.thinned hd hu) a w) =
      transform (d+(1-d)*s) p.tail * transform s (curve a w (observe X d (!a))) := by
  have he : changed (X.thinned hd hu) a w = curve a w (follow X d (runPrefix a) 0) := by
    funext k
    simp only [changed,curve,marked,StationaryLaw.thinned,runPrefix,
      List.replicate_succ,List.cons_append,thin,follow]
    rfl
  rw [he]
  exact (h.first_segment a d).transfer hd hu hs hv w

theorem Residual.changed_zero (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (a : Bool) (w : List Bool) :
    changed (X.thinned hd hu) a w 0 =
      transform d p.tail * observe X d (!a) ((!a)::w) := by
  have hh := h.changed_transform hd hu (s := 0) le_rfl zero_lt_one a w
  rw [(changed_unit _ _ _).restart le_rfl zero_lt_one,
    ((observe_bound X hd hu _).curve_unit _ _).restart le_rfl zero_lt_one,
    zero_mul,add_zero,zero_mul,add_zero,mul_zero,add_zero] at hh
  exact hh

def tailRatio (p : RunLaw) (d s : ℝ) :=
  (1+p.pgf d)*(1-p.pgf (d+(1-d)*s)) / ((1-s)*(1-p.pgf d * p.pgf (d+(1-d)*s)))

theorem Residual.ratio (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (hs : 0 ≤ s) (hv : s < 1) (a : Bool) (w : List Bool) :
    transform s (changed (X.thinned hd hu) a w) =
      tailRatio p d s * changed (X.thinned hd hu) a w 0 := by
  let t := d+(1-d)*s
  have ht : 0 ≤ t := by unfold t; nlinarith
  have hv' : t < 1 := by unfold t; nlinarith
  have hr := p.pgf_bound hd hu.le
  have hg := p.pgf_bound ht hv'.le
  have hp : 0 < 1 - p.pgf d * p.pgf t := by nlinarith
  have hz := h.merge hd hu hs hv a w
  dsimp only at hz
  rw [h.changed_transform hd hu hs hv,h.changed_zero hd hu,tailRatio,div_mul_eq_mul_div]
  apply (eq_div_iff (mul_pos (sub_pos.mpr hv) hp).ne').mpr
  rw [← p.tail_transform ht hv']
  have ha := p.tail_transform hd hu
  have hb : (1 - p.pgf d ^ 2) = (1+p.pgf d) * ((1-d)*transform d p.tail) := by
    rw [ha]
    ring
  rw [hb] at hz
  unfold t
  linarith [congrArg (fun x => transform (d+(1-d)*s) p.tail * (1-s) * x) hz]

open Lean in
run_cmd do
  for nm in #[``Residual.changed_transform,``Residual.changed_zero,``Residual.ratio] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
