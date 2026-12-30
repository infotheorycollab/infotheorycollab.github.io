import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedProduct

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


/-- Uniform bound over all centers, in units of single-bit Hamming weight. -/
def distance {m N : ℕ} (x y : Fin N → BitVector m) : ℝ :=
  ∑ i, (bitWeight (x i - y i):ℝ)

def listBound {V : Type} {m N : ℕ} (C : Finset V) (E : V → Fin N → BitVector m)
    (p : ℝ) (L : ℕ) :=
  ∀ y, (C.filter (fun x => distance (E x) y ≤ N*(p*m))).card ≤ L

def rate (m N M : ℕ) := log (M:ℝ) / (N*(m*log 2))

lemma count_hits {V Y : Type} {m N : ℕ} {C : Finset V} {E : V → Fin N → BitVector m}
    {p : ℝ} {L H : ℕ} (hl : listBound C E p L)
    (D : Finset Y) (f : Y → Fin N → BitVector m)
    (hh : ∀ x ∈ C, H ≤ (D.filter (fun y => distance (E x) (f y) ≤ N*(p*m))).card) :
    (C.card:ℝ) * H ≤ (D.card:ℝ) * L := by
  suffices C.card * H ≤ D.card * L by exact_mod_cast this
  calc
    _ = ∑ _x ∈ C, H := by simp
    _ ≤ ∑ x ∈ C, (D.filter (fun y => distance (E x) (f y) ≤ N*(p*m))).card :=
      Finset.sum_le_sum hh
    _ = ∑ y ∈ D, (C.filter (fun x => distance (E x) (f y) ≤ N*(p*m))).card := by
      simp_rw [Finset.card_eq_sum_ones,Finset.sum_filter]
      exact Finset.sum_comm
    _ ≤ ∑ _y ∈ D, L := Finset.sum_le_sum (fun y _ => hl (f y))
    _ = _ := by simp

lemma inject_hits {X Y : Type} {S : Finset X} {T : Finset Y}
    (f : X → Y) (hi : Function.Injective f) (h : ∀ x ∈ S, f x ∈ T) :
    S.card ≤ T.card := Finset.card_le_card_of_injOn f h hi.injOn


open Lean in
run_cmd do
  for n in #[``count_hits, ``inject_hits] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
