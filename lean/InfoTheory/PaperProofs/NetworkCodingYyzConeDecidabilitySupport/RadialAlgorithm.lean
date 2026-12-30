import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RadialCode
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability Finset Metric
namespace Radial
variable {n : ℕ} {B : ℝ}

theorem prim_stretch :
    Primrec₂ (fun (p : ℕ × ℕ × ℕ) v => stretch p.1 p.2.1 p.2.2 v) := by
  let X := (ℕ × ℕ × ℕ) × Point
  have ha : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hm : Primrec (fun x : X => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hj : Primrec (fun x : X => x.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hv : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  change Primrec (fun x : X => stretch x.1.1 x.1.2.1 x.1.2.2 x.2)
  unfold stretch
  refine Primrec.pair (IneqCode.prim_table (α:=X) ha ?_)
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp hm
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))) (Primrec.const 1))
  exact (SignedCode.prim_scale.comp (hj.comp Primrec.fst)
    (IneqCode.prim_atMask.comp (hv.comp Primrec.fst) Primrec.snd)).to₂

theorem prim_render :
    Primrec₂ (fun (p : ℕ × ℕ × ℕ) xs => render p.1 p.2.1 p.2.2 xs) := by
  let X := (ℕ × ℕ × ℕ) × List Point
  have ha : Primrec (fun x : X × Point => x.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have h : Primrec (fun x : X × Point => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  change Primrec (fun x : X => render x.1.1 x.1.2.1 x.1.2.2 x.2)
  exact Primrec.list_flatMap Primrec.snd
    (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp h)))
      (prim_stretch.comp ((ha.comp Primrec.fst).pair
        (((Primrec.fst.comp h).comp Primrec.fst).pair Primrec.snd))
        (Primrec.snd.comp Primrec.fst)).to₂).to₂

def base (p k : ℕ) := (p+1)*(k+1)
def scale (p q k : ℕ) := (q+1)*base p k

def compute (out : ℕ × ℕ → List Point) (x : Request) :=
  let a := x.1
  let p := x.2.1
  let q := x.2.2.1
  let k := x.2.2.2
  render a (scale p q k) (p*base p k) (out (a,scale p q k))

set_option maxHeartbeats 1400000 in
lemma computable_grid {out : ℕ × ℕ → List Point} (ho : Computable out) :
    Computable (compute out) := by
  have ha : Computable (fun x : Request => x.1) := Computable.fst
  have hp : Computable (fun x : Request => x.2.1) := Computable.fst.comp Computable.snd
  have h : Computable (fun x : Request => x.2.2) := Computable.snd.comp Computable.snd
  have hb := Primrec.nat_mul.to_comp.comp (Computable.succ.comp hp)
    (Computable.succ.comp (Computable.snd.comp h))
  have hm := Primrec.nat_mul.to_comp.comp (Computable.succ.comp (Computable.fst.comp h)) hb
  have hc := prim_render.to_comp.comp (ha.pair (hm.pair (Primrec.nat_mul.to_comp.comp hp hb)))
    (ho.comp (ha.pair hm))
  exact hc.of_eq (fun x => rfl)

end Radial

open Lean in
run_cmd do
  for n in #[``Radial.prim_stretch, ``Radial.prim_render, ``Radial.computable_grid] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
