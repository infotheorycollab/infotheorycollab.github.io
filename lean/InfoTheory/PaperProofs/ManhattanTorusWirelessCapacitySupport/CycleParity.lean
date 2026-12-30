import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-! The collision obstruction on cycles of length two modulo four. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

/-- A half-duplex schedule pairs each transmitter with exactly one receiver
using a graph edge. Vertices outside both sets are idle. -/
structure OrientedMatching {V : Type*} [DecidableEq V] (G : SimpleGraph V) where
  senders : Finset V
  receivers : Finset V
  disjoint : Disjoint senders receivers
  partner : {v // v ∈ senders} ≃ {v // v ∈ receivers}
  adjacent (s : {v // v ∈ senders}) : G.Adj s.val (partner s).val

namespace OrientedMatching

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Each scheduled receiver hears only its intended transmitter. Edges
joining two senders, two receivers, or involving idle vertices are allowed. -/
def CollisionFree (S : OrientedMatching G) : Prop :=
  ∀ (s : {v // v ∈ S.senders}) (r : {v // v ∈ S.receivers}),
    G.Adj s.val r.val → S.partner s = r

theorem card_receivers (S : OrientedMatching G) : S.senders.card = S.receivers.card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr S.partner

theorem twice_card_le [Fintype V] (S : OrientedMatching G) :
    2 * S.senders.card ≤ Fintype.card V := by
  have h := (S.senders ∪ S.receivers).card_le_univ
  rw [Finset.card_union_of_disjoint S.disjoint, ← S.card_receivers] at h
  omega

end OrientedMatching

/-- On a cycle of length two modulo four, a fully occupied collision-free
schedule would have equal numbers of boundaries in either direction, forcing
an even number of transmitters. -/
theorem cycle_collision_free_card_le {k : ℕ} (hk : 1 ≤ k)
    (S : OrientedMatching (SimpleGraph.cycleGraph (4*k+2))) (hS : S.CollisionFree) :
    S.senders.card ≤ 2*k := by
  by_contra! hlarge
  have hbound := S.twice_card_le
  rw [Fintype.card_fin] at hbound
  have hcard : S.senders.card = 2*k+1 := by omega
  have hcover : S.senders ∪ S.receivers = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint S.disjoint, ← S.card_receivers, Fintype.card_fin]
    omega
  have hreceive (i : Fin (4*k+2)) (hi : i ∉ S.senders) : i ∈ S.receivers := by
    have h : i ∈ S.senders ∪ S.receivers := by simp [hcover]
    exact (Finset.mem_union.mp h).resolve_left hi
  let next : Equiv.Perm (Fin (4*k+2)) := Equiv.addRight 1
  have hadj (i j : Fin (4*k+2)) :
      (SimpleGraph.cycleGraph (4*k+2)).Adj i j ↔ i = next j ∨ j = next i := by
    change _ ↔ i = j + 1 ∨ j = i + 1
    rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add']
  have hstep (i : Fin (4*k+2)) : (SimpleGraph.cycleGraph (4*k+2)).Adj i (next i) :=
    (hadj i (next i)).mpr (Or.inr rfl)
  have hstep_two (i : Fin (4*k+2)) : next (next i) ≠ i := by
    intro h
    change i + 1 + 1 = i at h
    have h' : i + ((1 : Fin (4*k+2)) + 1) = i + 0 := by
      simpa only [add_assoc, add_zero] using h
    have hval := congrArg Fin.val (add_left_cancel h')
    have hn : 2 < 4*k+2 := by omega
    change 2 % (4*k+2) = 0 at hval
    rw [Nat.mod_eq_of_lt hn] at hval
    omega
  -- The preimage of the transmitters under the cyclic successor has the
  -- same cardinality. Their two set differences are the two directions
  -- in which a boundary edge can cross between transmitter and receiver.
  let pre := S.senders.map next.symm.toEmbedding
  let forwards := S.senders \ pre
  let backwards := pre \ S.senders
  have hpre (i) : i ∈ pre ↔ next i ∈ S.senders := by
    simp [pre, Finset.mem_map_equiv]
  have hboundary : forwards.card = backwards.card := by
    calc
      forwards.card = S.senders.card - (pre ∩ S.senders).card := Finset.card_sdiff
      _ = pre.card - (S.senders ∩ pre).card := by rw [Finset.inter_comm]; simp [pre]
      _ = backwards.card := Finset.card_sdiff.symm
  have hpartition : S.senders = forwards ∪ backwards.map next.toEmbedding := by
    ext i
    rw [Finset.mem_union]
    constructor
    · intro hi
      let r := S.partner ⟨i, hi⟩
      have hr : r.val ∉ S.senders := fun h => Finset.disjoint_left.mp S.disjoint h r.property
      rcases (hadj i r.val).mp (S.adjacent ⟨i, hi⟩) with h | h
      · right
        refine Finset.mem_map.mpr ⟨r.val, Finset.mem_sdiff.mpr ⟨?_, hr⟩, h.symm⟩
        exact (hpre r.val).mpr (by rwa [← h])
      · left
        refine Finset.mem_sdiff.mpr ⟨hi, fun hp => hr ?_⟩
        exact h.symm ▸ (hpre i).mp hp
    · rintro (hi | hi)
      · exact (Finset.mem_sdiff.mp hi).1
      · obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hi
        have hji' : next j = i := hji
        exact hji' ▸ (hpre j).mp (Finset.mem_sdiff.mp hj).1
  have hseparate : Disjoint forwards (backwards.map next.toEmbedding) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hj
    have hji' : next j = i := hji
    have hiT := (Finset.mem_sdiff.mp hi).1
    have hnR := hreceive (next i) (fun hn => (Finset.mem_sdiff.mp hi).2 ((hpre i).mpr hn))
    have hjR := hreceive j (Finset.mem_sdiff.mp hj).2
    have hij : (SimpleGraph.cycleGraph (4*k+2)).Adj i j := (hadj i j).mpr (Or.inl hji'.symm)
    have hn := hS ⟨i, hiT⟩ ⟨next i, hnR⟩ (hstep i)
    have hj' := hS ⟨i, hiT⟩ ⟨j, hjR⟩ hij
    have he : next i = j := congrArg Subtype.val (hn.symm.trans hj')
    exact hstep_two i ((congrArg next he).trans hji')
  have heven := congrArg Finset.card hpartition
  rw [Finset.card_union_of_disjoint hseparate, Finset.card_map, ← hboundary] at heven
  omega

/-- Two parallel links on the six-cycle. -/
def c6Matching : OrientedMatching (SimpleGraph.cycleGraph 6) where
  senders := {0, 4}
  receivers := {1, 3}
  disjoint := by decide
  partner :=
    { toFun := fun i => ⟨if i.val = 0 then 1 else 3, by split <;> decide⟩
      invFun := fun i => ⟨if i.val = 1 then 0 else 4, by split <;> decide⟩
      left_inv := by decide
      right_inv := by decide }
  adjacent := by decide

theorem c6Matching_collision_free : c6Matching.CollisionFree := by
  unfold OrientedMatching.CollisionFree
  decide

theorem c6Matching_card : c6Matching.senders.card = 2 := by decide

private noncomputable def indexedFinsetEquiv {I V : Type*} [Fintype I]
    (f : I ↪ V) : I ≃ {v // v ∈ Finset.univ.map f} :=
  Equiv.ofBijective (fun i => ⟨f i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) <| by
    constructor
    · intro i j h
      exact f.injective (congrArg Subtype.val h)
    · rintro ⟨v, hv⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hv
      exact ⟨i, Subtype.ext hi⟩

private def evenVertex (k : ℕ) : Fin (2*k+1) ↪ Fin (4*k+2) where
  toFun i := ⟨2*i.val, by have := i.isLt; omega⟩
  inj' := by
    intro i j h
    have hv := congrArg Fin.val h
    change 2*i.val = 2*j.val at hv
    exact Fin.ext (by omega)

private def oddVertex (k : ℕ) : Fin (2*k+1) ↪ Fin (4*k+2) where
  toFun i := ⟨2*i.val+1, by have := i.isLt; omega⟩
  inj' := by
    intro i j h
    have hv := congrArg Fin.val h
    change 2*i.val+1 = 2*j.val+1 at hv
    exact Fin.ext (by omega)

/-- Pairing each even vertex with its following odd vertex attains the
ordinary matching bound. -/
theorem cycle_perfect_matching (k : ℕ) :
    ∃ S : OrientedMatching (SimpleGraph.cycleGraph (4*k+2)), S.senders.card = 2*k+1 := by
  let evenIndex := indexedFinsetEquiv (evenVertex k)
  let oddIndex := indexedFinsetEquiv (oddVertex k)
  refine ⟨{
    senders := Finset.univ.map (evenVertex k)
    receivers := Finset.univ.map (oddVertex k)
    disjoint := ?_
    partner := evenIndex.symm.trans oddIndex
    adjacent := ?_ }, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hE hO
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hE
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hO
    have hv := congrArg Fin.val (hi.trans hj.symm)
    change 2*i.val = 2*j.val+1 at hv
    omega
  · intro v
    obtain ⟨i, rfl⟩ := evenIndex.surjective v
    change (SimpleGraph.cycleGraph (4*k+2)).Adj ((evenIndex i).val)
      ((oddIndex (evenIndex.symm (evenIndex i))).val)
    rw [Equiv.symm_apply_apply]
    change (SimpleGraph.cycleGraph (4*k+2)).Adj (evenVertex k i) (oddVertex k i)
    apply SimpleGraph.cycleGraph_adj.mpr
    right
    apply sub_eq_iff_eq_add'.mpr
    apply Fin.ext
    have hi := i.isLt
    change 2*i.val+1 = (2*i.val + 1 % (4*k+2)) % (4*k+2)
    rw [Nat.mod_eq_of_lt (by omega : 1 < 4*k+2),
      Nat.mod_eq_of_lt (by omega : 2*i.val+1 < 4*k+2)]
  · simp

open Lean Elab Command in
run_cmd do
  for n in [``OrientedMatching.card_receivers, ``OrientedMatching.twice_card_le,
      ``cycle_collision_free_card_le, ``c6Matching_collision_free, ``c6Matching_card,
      ``cycle_perfect_matching] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
