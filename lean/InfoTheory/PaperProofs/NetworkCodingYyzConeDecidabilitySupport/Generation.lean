import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.SharedBits
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Bounds
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
variable {n : ℕ} {D : System n} {h : Finset (Fin n) → ℝ}

open StrictLinearIipUndecidability
abbrev Space (n : ℕ) := Finset (Fin n) → ℝ

structure ClosedCone (K : Set (Space n)) : Prop where
  closed : IsClosed K
  zero : 0 ∈ K
  add : ∀ ⦃x y⦄, x ∈ K → y ∈ K → x+y ∈ K
  scale : ∀ ⦃a : ℝ⦄, 0 ≤ a → ∀ ⦃x⦄, x ∈ K → a • x ∈ K

def generated (S : Set (Space n)) :=
  {h | ∀ K, ClosedCone K → S ⊆ K → h ∈ K}

lemma subset_generated (S : Set (Space n)) : S ⊆ generated S :=
  fun _ hx _ _ hk => hk hx

theorem generated_closed (S : Set (Space n)) : ClosedCone (generated S) where
  closed := by
    have e : generated S = ⋂ K : {K : Set (Space n) // ClosedCone K ∧ S ⊆ K}, K.val := by
      ext x
      rw [Set.mem_iInter]
      exact ⟨fun h K => h _ K.2.1 K.2.2, fun h K hK hS => h ⟨K,hK,hS⟩⟩
    rw [e]
    exact isClosed_iInter (fun K => K.2.1.closed)
  zero := fun _ hk _ => hk.zero
  add _ _ hx hy K hk hS := hk.add (hx K hk hS) (hy K hk hS)
  scale _ ha _ hx K hk hS := hk.scale ha (hx K hk hS)

lemma ClosedCone.inter {K L : Set (Space n)} (hk : ClosedCone K) (hl : ClosedCone L) :
    ClosedCone (K ∩ L) where
  closed := hk.closed.inter hl.closed
  zero := ⟨hk.zero,hl.zero⟩
  add _ _ hx hy := ⟨hk.add hx.1 hy.1,hl.add hx.2 hy.2⟩
  scale _ ha _ hx := ⟨hk.scale ha hx.1,hl.scale ha hx.2⟩

lemma generated_map {S : Set (Space n)} (T : Space n →L[ℝ] Space n)
    (ht : ∀ x ∈ S, T x ∈ generated S) {x : Space n} (hx : x ∈ generated S) :
    T x ∈ generated S := by
  have k := generated_closed S
  have hk : ClosedCone (T ⁻¹' generated S) := by
    refine ⟨k.closed.preimage T.continuous,?_,?_,?_⟩
    · change T 0 ∈ generated S
      rw [map_zero]
      exact k.zero
    · intro a b ha hb
      change T (a+b) ∈ generated S
      rw [map_add]
      exact k.add ha hb
    · intro a ha b hb
      change T (a • b) ∈ generated S
      rw [map_smul]
      exact k.scale ha hb
  exact hx _ hk (fun _ h => ht _ h)

theorem almost_cone (n : ℕ) : ClosedCone {x | InAlmostEntropicCone n x} where
  closed := by
    have e : {x | InAlmostEntropicCone n x} = closure {x | IsEntropicVector n x} :=
      Set.ext fun _ => almostEntropic_iff_mem_closure
    rw [e]
    exact isClosed_closure
  zero := almostEntropic_zero n
  add _ _ ha hb := almostEntropic_add ha hb
  scale _ ha _ hx := almostEntropic_smul hx ha

theorem generated_entropy (n : ℕ) :
    generated {x | IsEntropicVector n x} = {x | InAlmostEntropicCone n x} := by
  ext x
  constructor
  · exact fun h => h _ (almost_cone n) (fun _ hx => entropic_almostEntropic hx)
  · intro hx
    exact closure_minimal (subset_generated _) (generated_closed _).closed
      (almostEntropic_iff_mem_closure.mp hx)

open Lean in
run_cmd do
  for n in #[``ClosedCone, ``generated, ``subset_generated, ``generated_closed, ``ClosedCone.inter, ``generated_map, ``almost_cone, ``generated_entropy] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
