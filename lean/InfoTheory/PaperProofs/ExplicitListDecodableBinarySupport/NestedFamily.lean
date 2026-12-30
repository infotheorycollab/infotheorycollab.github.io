import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedPass
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedGreedy

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators

open InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed


variable {a m J : ℕ} {K : Type} [Fintype K] (P : K → Pass a m)

abbrev Nonzero (a : ℕ) := {x : BitVector a // x ≠ 0}

def kernelEvent (v : Nonzero a) : Event a m where
  degree := 1
  x _ := v.1
  indep := linearIndependent_unique_iff.mpr v.2
  y _ := 0

abbrev Index (J : ℕ) := Nonzero a ⊕ (Σ k, Config (P k) J)

def family (J : ℕ) : Index P J → Event a m :=
  Sum.elim kernelEvent (fun z => badEvent (P z.1) z.2)

def budget (J : ℕ) :=
  (Fintype.card (Nonzero a):ℝ) * prob m 1 +
  ∑ k, (Fintype.card (Config (P k) J):ℝ) * prob m J

lemma budget_eq (J : ℕ) : ∑ i, prob m (family P J i).degree = budget P J := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  simp [family,kernelEvent,badEvent,budget]

def good (J : ℕ) (G : BitVector a →ₗ[ZMod 2] BitVector m) :=
  Function.Injective G ∧ ∀ k y, (localSet G (P k).V (P k).t y).card ≤ 2^(J-1)

lemma avoiding_good (r : Fin m → BitVector a)
    (h : ∀ i, ¬ (family P J i).matches r) : good P J (encoder r) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply le_bot_iff.mp
    intro x hx
    by_contra he
    have hne : x ≠ 0 := he
    exact h (.inl ⟨x,hne⟩) (fun _ => hx)
  · exact fun k => list_limit (P k) r (fun z => h (.inr ⟨k,z⟩))

def construct (J : ℕ) (rows : List (BitVector a)) :=
  encoder (sweep (system (family P J)) 0 rows m)

theorem construct_good (rows : List (BitVector a)) (hl : ∀ v, v ∈ rows)
    (hb : budget P J < 1) : good P J (construct P J rows) := by
  rw [← budget_eq] at hb
  apply avoiding_good
  intro i h
  exact avoid _ _ _ hl (below_one _ hb) i ((hit_iff _ i _).mpr h)


open Lean in
run_cmd do
  for n in #[``budget_eq, ``avoiding_good, ``construct_good] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
end
