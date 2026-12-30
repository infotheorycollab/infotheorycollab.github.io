import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Capacity
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenSearch
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenCut
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α] (g : Graph)

open Metric StrictLinearIipUndecidability

abbrev D := Dag.system (net g)
abbrev Family := (g : Graph) → Set (Space (width g))

def value (K : Family) (g : Graph) :=
  if Cert.Nonlocal (net g) then (D g).optimum (K g) else 0

def centers (out : Graph × ℕ → List Point) (g : Graph) (k : ℕ) :=
  point (width g) '' {p | p ∈ out (g,k)}

structure DataFor (K A : Family) (out : Graph × ℕ → List Point) (g : Graph) : Prop where
  cone : ClosedCone (K g)
  sub : K g ⊆ (D g).outer
  stable : Stable (D g) (K g)
  compact : IsCompact (A g)
  almost : A g ⊆ {x | InAlmostEntropicCone (width g) x}
  contains : ∀ x ∈ K g, x univ ≤ (D g).sizeBound → x ∈ A g
  restrict : A g ∩ (D g).admissible ⊆ K g
  samples : ∀ k, (centers out g k).Nonempty ∧
    hausdorffDist (A g) (centers out g k) < System.mesh k

theorem upper {K A : Family} {out : Graph × ℕ → List Point} (hc : Computable out)
    (ho : ∀ g, Cert.Nonlocal (net g) → DataFor K A out g) :
    Algorithm.Upper (value K) := by
  apply (search hc).of_eq
  rintro ⟨g,p,q⟩
  change (∃ k, reject out ((g,p,q),k)) ↔ value K g < threshold (g,p,q)
  have ht : 0 < threshold (g,p,q) := by unfold threshold; dsimp; positivity
  by_cases hd : Cert.Nonlocal (net g)
  · have h := ho g hd
    rw [value,if_pos hd,(D g).screen_cut h.cone h.sub h.stable
      (Dag.nonlocal_system hd) h.compact h.almost h.contains h.restrict
      (centers out g) (fun k => (out (g,k)).finite_toSet.image _)
      (fun k => (h.samples k).1) (fun k => (h.samples k).2) ht.le]
    simp only [reject,hd,not_true_eq_false,false_or,centers,Set.forall_mem_image,
      Set.mem_setOf_eq,fails,flat_iff,D,slack,(Dag.counts (net g)).1]
  · exact iff_of_true ⟨0,.inl hd⟩ (by simpa only [value,if_neg hd] using ht)

end Screening

open Lean in
run_cmd do
  for n in #[``Screening.upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
