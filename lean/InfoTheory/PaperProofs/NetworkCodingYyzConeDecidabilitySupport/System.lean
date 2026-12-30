import InfoTheory.Known.EntropyRegion
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset

/-- Positions label all sources and edges. The dependency set of an edge
contains its tail's local sources and incoming edges. Each pair in demands
records a demanded source and the full local view of the requesting vertex. -/
structure System (n : ℕ) where
  src : Finset (Fin n)
  prev : Fin n → Finset (Fin n)
  order : ∀ e ∉ src, ∀ i ∈ prev e, i ∉ src → i < e
  demands : Finset (Fin n × Finset (Fin n))
  source : ∀ p ∈ demands, p.1 ∈ src

namespace System
variable {n : ℕ} (D : System n)

def edges := D.srcᶜ

def independent (h : Finset (Fin n) → ℝ) :=
  h D.src = ∑ i ∈ D.src, h {i}

def deterministic (h : Finset (Fin n) → ℝ) :=
  ∀ e ∈ D.edges, h (insert e (D.prev e)) = h (D.prev e)

def decoded (h : Finset (Fin n) → ℝ) :=
  ∀ p ∈ D.demands, h (insert p.1 p.2) = h p.2

def nonlocal (i : Fin n) := ∃ p ∈ D.demands, p.1 = i ∧ i ∉ p.2

def positiveRank (h : Finset (Fin n) → ℝ) (t : ℝ) :=
  D.decoded h ∧ 0 ≤ t ∧ (∀ i ∈ D.src, t ≤ h {i}) ∧ (∀ e ∈ D.edges, h {e} ≤ 1)

def capped (h : Finset (Fin n) → ℝ) := ∀ i ∈ D.src, h {i} ≤ D.edges.card

end System

variable {n : ℕ} {h : Finset (Fin n) → ℝ}

lemma bounded_union (hp : IsPolymatroid n h) (A B : Finset (Fin n)) :
    h (A ∪ B) ≤ h A + ∑ i ∈ B, h {i} := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    have hm : 0 ≤ h ((A ∪ B) ∩ {i}) := hp.1 ▸ hp.2.1 _ _ (empty_subset _)
    have hs := hp.2.2 (A ∪ B) {i}
    rw [show A ∪ insert i B = A ∪ B ∪ {i} by ext; simp,sum_insert hi]
    linarith only [hs,hm,ih]

lemma sum_bound (hp : IsPolymatroid n h) (A : Finset (Fin n)) :
    h A ≤ ∑ i ∈ A, h {i} := by simpa [hp.1] using bounded_union hp ∅ A

lemma enlarge (hp : IsPolymatroid n h) {A B : Finset (Fin n)} {i : Fin n}
    (hAB : A ⊆ B) (he : h (insert i A) = h A) : h (insert i B) = h B := by
  have hu : insert i A ∪ B = insert i B := by rw [insert_union,union_eq_right.mpr hAB]
  have hi : A ⊆ insert i A ∩ B := subset_inter (subset_insert ..) hAB
  have hs := hp.2.2 (insert i A) B
  rw [hu,he] at hs
  exact le_antisymm (by linarith only [hs,hp.2.1 _ _ hi]) (hp.2.1 _ _ (subset_insert ..))

lemma source_sum {D : System n} (hp : IsPolymatroid n h) (hi : D.independent h)
    {A : Finset (Fin n)} (hA : A ⊆ D.src) : h A = ∑ i ∈ A, h {i} := by
  unfold System.independent at hi
  have hs := bounded_union hp A (D.src \ A)
  rw [union_sdiff_of_subset hA,hi] at hs
  have k := sum_sdiff hA (f:=fun i => h {i})
  exact le_antisymm (sum_bound hp A) (by linarith only [hs,k])

open Lean in
run_cmd do
  for n in #[``System.edges, ``System.independent, ``System.deterministic, ``System.decoded, ``System.nonlocal, ``System.positiveRank, ``System.capped, ``bounded_union, ``sum_bound, ``enlarge, ``source_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
