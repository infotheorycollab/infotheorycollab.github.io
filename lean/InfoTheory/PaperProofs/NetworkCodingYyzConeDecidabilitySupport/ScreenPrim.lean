import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenArcs
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α] (g : Graph)

theorem prSum {n : α → ℕ} {f : α → ℕ → ℕ} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun a => ∑ i ∈ range (n a), f a i :=
  prim_range hn (fun a k => ∑ i ∈ range k, f a i) (z:=0) Primrec.nat_add hf
    (by simp) (fun _ _ => sum_range_succ _ _)

lemma prim_live {g : α → Graph} {u v : α → ℕ}
    (hg : Primrec g) (hu : Primrec u) (hv : Primrec v) :
    PrimrecPred fun x => live (g x) (u x) (v x) :=
  (Primrec.nat_lt.comp hu hv).and (prim_edge.comp (hg.pair (hu.pair hv)))

lemma prim_tally {g : α → Graph} {P : α → ℕ → ℕ → Prop}
    (hg : Primrec g) (hp : PR P) :
    Primrec fun x => tally (g x) (P x) := by
  unfold tally
  apply prSum (prim_vertices.comp hg)
  unfold Primrec₂
  apply prSum ((prim_vertices.comp hg).comp Primrec.fst)
  exact (Primrec.ite (prim_live ((hg.comp Primrec.fst).comp Primrec.fst)
    (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (Primrec.ite hp (Primrec.const 1) (Primrec.const 0)) (Primrec.const 0)).to₂

theorem prim_count : Primrec count := by
  exact prim_tally (P:=fun _ _ _ => True) Primrec.id
    ((Primrec.eq.comp (Primrec.const 0) (Primrec.const 0)).of_eq (by simp))

theorem prim_slot {g : α → Graph} {u v : α → ℕ}
    (hg : Primrec g) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun x => slot (g x) (u x) (v x) := by
  have ha : Primrec (fun z : (α × ℕ) × ℕ => z.1.2) := Primrec.snd.comp Primrec.fst
  have hb : Primrec (fun z : (α × ℕ) × ℕ => u z.1.1) :=
    hu.comp (Primrec.fst.comp Primrec.fst)
  exact Primrec.nat_add.comp (prim_sources.comp hg)
    (prim_tally (P:=fun x a b => a < u x ∨ a = u x ∧ b < v x) hg
      ((Primrec.nat_lt.comp ha hb).or ((Primrec.eq.comp ha hb).and
        (Primrec.nat_lt.comp Primrec.snd (hv.comp (Primrec.fst.comp Primrec.fst))))))

end Screening

open Lean in
run_cmd do
  for n in #[``Screening.prSum, ``Screening.prim_live, ``Screening.prim_count, ``Screening.prim_slot] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
