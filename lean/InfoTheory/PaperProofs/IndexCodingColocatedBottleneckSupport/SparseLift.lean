import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.SpineRender
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open CertGadget CertGadget.Enum Render
open scoped Classical
namespace Sparse
variable {n g : ℕ} {G : IndexCodingInstance n}

theorem p_tap : Primrec₂ tap :=
  (Primrec.succ.comp (Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 2))
    (Primrec.succ.comp Primrec.snd))).to₂

theorem p_width : Primrec₂ width :=
  (Primrec.succ.comp (p_tap.comp Primrec.fst Primrec.snd)).to₂

theorem p_size : Primrec size :=
  Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
    (p_width.comp Primrec.fst (Primrec.fst.comp Primrec.snd))

theorem p_edge : PrimrecPred (fun z : Task × ℕ × ℕ => edgeTest z.1 z.2) := by
  let Z := Task × ℕ × ℕ
  have hg : Primrec (fun z : Z => z.1.1) := Primrec.fst.comp Primrec.fst
  have hn : Primrec (fun z : Z => z.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hw := p_width.comp hg hn
  have hx : Primrec (fun z : Z => z.2.1) := Primrec.fst.comp Primrec.snd
  have hy : Primrec (fun z : Z => z.2.2) := Primrec.snd.comp Primrec.snd
  have hi := Primrec.nat_div.comp hx hw
  have hj := Primrec.nat_div.comp hy hw
  have hb := Primrec.nat_mod.comp hx hw
  have hc := Primrec.nat_mod.comp hy hw
  have he := Primrec.eq.comp hi hj
  exact (he.and (Primrec.eq.comp hb (Primrec.succ.comp hc))).or
    ((Primrec.eq.comp hb (Primrec.const 0)).and
      ((Primrec.eq.comp hc (p_tap.comp hg hi)).and
        (he.not.and (CertRec.member.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (hi.pair hj)))))

theorem p_edges : Primrec edges :=
  prim_filter (p := edgeTest) (prim_cross (Primrec.list_range.comp p_size)
    ((Primrec.list_range.comp p_size).comp Primrec.fst).to₂) p_edge

theorem sparse_lift (G : IndexCodingInstance n) (g : ℕ) :
    Primrec (fun d => (size d,edges d)) ∧
    (∀ l, names l G → names (edges (g,n,l)) (graph G g)) ∧
    (∀ x y, (graph G g).sideInfo x y → depth x % 2 ≠ depth y % 2 ∧
      ¬(graph G g).sideInfo y x) ∧
    (∀ x, (univ.filter (fun y => (graph G g).sideInfo y x)).card ≤ 2) ∧
    (∀ S, Two G (g:=g) S → S.Nonempty → g ≤ S.card) ∧
    n ≤ n*width g n ∧ (∀ t, alpha (graph G g) t = alpha G t) ∧
    indexCodingBroadcastRate (graph G g) =
      indexCodingBroadcastRate G + (↑(n*width g n-n):ℝ) :=
  ⟨p_size.pair p_edges,fun _ => Sparse.render g,fun _ _ h => ⟨bipartite h,oriented h⟩,
    indegree G,fun _ => girth,rate_shift G g⟩

end Sparse

open Lean in
run_cmd do
  for n in #[``Sparse.p_tap, ``Sparse.p_width, ``Sparse.p_size, ``Sparse.p_edge, ``Sparse.p_edges, ``Sparse.sparse_lift] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
