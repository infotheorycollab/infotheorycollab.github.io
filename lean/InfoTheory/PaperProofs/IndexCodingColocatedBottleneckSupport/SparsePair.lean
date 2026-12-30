import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.SparseLift
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.GapSearch
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open Render
namespace UpperCut

variable {n : ℕ}

def thin (g : ℕ) (G : IndexCodingInstance n) : Prop :=
  (∃ color : Fin n → ℕ, (∀ i, color i < 2) ∧
    ∀ i j, G.sideInfo i j → color i ≠ color j ∧ ¬G.sideInfo j i) ∧
  (∀ x, (univ.filter (fun y => G.sideInfo y x)).card ≤ 2) ∧
  ∀ S : Finset (Fin n), (∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧
    (G.sideInfo x y ∨ G.sideInfo y x) ∧ (G.sideInfo x z ∨ G.sideInfo z x)) →
    S.Nonempty → g ≤ S.card

def restricted (g : ℕ) (x : Pair) :=
  thin g (inst x.1) ∧ 1 ≤ x.2 ∧ (x.2:ℝ) ≤ rate x.1

def liftPair (g : ℕ) (x : Pair) : Pair :=
  let d : Sparse.Task := (g,Render.count x.1,x.1.2)
  ((Sparse.size d - 1,Sparse.edges d),x.2 + (Sparse.size d - Render.count x.1))

theorem p_liftPair (g : ℕ) : Primrec (liftPair g) := by
  have hn : Primrec (fun x : Pair => Render.count x.1) :=
    Primrec.succ.comp (Primrec.fst.comp Primrec.fst)
  have hd := (Primrec.const g).pair (hn.pair (Primrec.snd.comp Primrec.fst))
  have hs := Sparse.p_size.comp hd
  exact ((Primrec.nat_sub.comp hs (Primrec.const 1)).pair (Sparse.p_edges.comp hd)).pair
    (Primrec.nat_add.comp Primrec.snd (Primrec.nat_sub.comp hs hn))

theorem of_names {d : Digraph} (G : IndexCodingInstance n) (hn : Render.count d = n)
    (hl : Sparse.names d.2 G) (g : ℕ) :
    rate d = indexCodingBroadcastRate G ∧ (thin g (inst d) ↔ thin g G) := by
  subst n
  have he : inst d = G := by
    cases G with
    | mk edge irr =>
      have h : edge = (inst d).sideInfo := funext fun i => funext fun j => propext (hl i j)
      subst edge
      rfl
  rw [rate,he]
  exact ⟨rfl,Iff.rfl⟩

theorem shift (g : ℕ) (x : Pair) (hk : 1 ≤ x.2) (hr : (x.2:ℝ) ≤ rate x.1) :
    restricted g (liftPair g x) ∧ (equal (liftPair g x) ↔ equal x) := by
  obtain ⟨_,hn,hc,hi,ht,hs,_,he⟩ := Sparse.sparse_lift (inst x.1) g
  let d : Sparse.Task := (g,Render.count x.1,x.1.2)
  have hz : Render.count x.1 ≤ Sparse.size d := hs
  have hk' : 0 < Sparse.size d := lt_of_lt_of_le (Nat.succ_pos _) hz
  have hu : Render.count (liftPair g x).1 = Sparse.size d := Nat.sub_add_cancel hk'
  obtain ⟨hb,hf⟩ := of_names (d := (liftPair g x).1) (Sparse.graph (inst x.1) g)
    hu (hn x.1.2 (fun _ _ => Iff.rfl)) g
  have ha : thin g (inst (liftPair g x).1) :=
    hf.mpr ⟨⟨fun i => Sparse.depth i % 2,fun i => Nat.mod_lt _ (by decide),hc⟩,hi,ht⟩
  have hl : (liftPair g x).2 = x.2 + (Sparse.size d - Render.count x.1) := rfl
  rw [he] at hb
  unfold restricted equal
  have hsz : Sparse.size d = count x.1 * Sparse.width g (count x.1) := rfl
  rw [hb,hl,Nat.cast_add,hsz]
  exact ⟨⟨ha,hk.trans (Nat.le_add_right _ _),add_le_add_left hr _⟩,add_left_inj _⟩

end UpperCut

open Lean in
run_cmd do
  for n in #[``UpperCut.p_liftPair, ``UpperCut.of_names, ``UpperCut.shift] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
