import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupModel

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

/-- A coset table. The finite alphabet of each coordinate carries a
cyclic labeling for shifts, unrelated to the multiplication on G.
Left multiplication respects the equality of any single coordinate. -/
structure Cosets (n : ℕ) where
  G : Type
  [fg : Fintype G]
  [grp : Group G]
  X : Fin n → Type
  [fx : ∀ i, Fintype (X i)]
  [add : ∀ i, AddCommGroup (X i)]
  val : ∀ i, G → X i
  onto : ∀ i, Function.Surjective (val i)
  stable : ∀ i a g h, val i (a*g) = val i (a*h) ↔ val i g = val i h

attribute [instance] Cosets.fg Cosets.grp Cosets.fx Cosets.add

def bits (X : Type) [Fintype X] := log2 (Fintype.card X)

lemma bits_prod (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    bits (X × Y) = bits X + bits Y := by
  unfold bits log2
  rw [Fintype.card_prod,Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div]

lemma bits_pi {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → Type)
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] :
    bits (∀ i, X i) = ∑ i, bits (X i) := by
  unfold bits log2
  rw [Fintype.card_pi,Nat.cast_prod, Real.log_prod (fun i _ => by positivity),sum_div]

lemma card_transfer {G X Y : Type} [Fintype X] [Fintype Y] (a : G → X) (b : G → Y)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (h : ∀ g k, a g = a k ↔ b g = b k) : Fintype.card X = Fintype.card Y := by
  choose rep hr using ha
  have hi : Function.Injective (b ∘ rep) := by
    intro x y e
    have t := (h _ _).mpr (show b (rep x) = b (rep y) from e)
    rwa [hr,hr] at t
  have hs : Function.Surjective (b ∘ rep) := by
    intro y
    obtain ⟨g,rfl⟩ := hb y
    exact ⟨a g,(h _ _).mp (hr _)⟩
  exact Fintype.card_congr (Equiv.ofBijective _ ⟨hi,hs⟩)

namespace Cosets
variable {n : ℕ} (T : Cosets n)

def read (A : Finset (Fin n)) (g : T.G) : ∀ i : A, T.X i := fun i => T.val i g
abbrev View (A : Finset (Fin n)) := Set.range (T.read A)
def view (A : Finset (Fin n)) (g : T.G) : T.View A := ⟨_,Set.mem_range_self g⟩
instance view_nonempty (A : Finset (Fin n)) : Nonempty (T.View A) := ⟨T.view A 1⟩

def rank (A : Finset (Fin n)) := bits (T.View A)
lemma view_onto (A : Finset (Fin n)) : Function.Surjective (T.view A) := by
  rintro ⟨_,g,rfl⟩
  exact ⟨g,rfl⟩

lemma view_eq {A : Finset (Fin n)} {g h : T.G} :
    T.view A g = T.view A h ↔ ∀ i ∈ A, T.val i g = T.val i h := by
  rw [Subtype.ext_iff]
  change T.read A g = T.read A h ↔ _
  simp [read,funext_iff]

lemma view_left {A : Finset (Fin n)} (a g h : T.G) :
    T.view A (a*g) = T.view A (a*h) ↔ T.view A g = T.view A h := by
  simp only [view_eq,T.stable]

lemma singleton (i : Fin n) : T.rank {i} = bits (T.X i) := by
  unfold rank bits
  rw [card_transfer (T.view {i}) (T.val i) (T.view_onto _) (T.onto i)
    (by intros; simp [view_eq])]

variable (A : Finset (Fin n)) (i : Fin n)

def rep (v : T.View A) := Classical.choose (T.view_onto A v)
lemma rep_view (v : T.View A) : T.view A (T.rep A v) = v :=
  Classical.choose_spec (T.view_onto A v)

/-- A label in the common conditional alphabet over the identity coset. -/
abbrev Label := {x : T.X i // ∃ g, T.view A g = T.view A 1 ∧ T.val i g = x}

instance label_nonempty : Nonempty (T.Label A i) := ⟨⟨T.val i 1,1,rfl,rfl⟩⟩

def tag (g : T.G) : T.Label A i :=
  ⟨_, (T.rep A (T.view A g))⁻¹ * g, by
    let r := T.rep A (T.view A g)
    have e : T.view A g = T.view A r := (T.rep_view _ _).symm
    simpa [r] using (T.view_left (A:=A) r⁻¹ g r).mpr e, rfl⟩

lemma tag_eq {g h : T.G} (hv : T.view A g = T.view A h) :
    T.tag A i g = T.tag A i h ↔ T.val i g = T.val i h := by
  rw [Subtype.ext_iff]
  change T.val i ((T.rep A (T.view A g))⁻¹ * g) =
    T.val i ((T.rep A (T.view A h))⁻¹ * h) ↔ _
  rw [hv,T.stable]

lemma pair_onto : Function.Surjective (fun g => (T.view A g,T.tag A i g)) := by
  rintro ⟨v,⟨_,g,hg,rfl⟩⟩
  let r := T.rep A v
  have he : T.view A (r*g) = v := by
    simpa [r,T.rep_view] using (T.view_left (A:=A) r g 1).mpr hg
  refine ⟨r*g,Prod.ext he (Subtype.ext ?_)⟩
  change T.val i ((T.rep A (T.view A (r*g)))⁻¹ * (r*g)) = T.val i g
  rw [he]
  simp [r]

lemma tag_bits : bits (T.Label A i) = T.rank (insert i A) - T.rank A := by
  have e := card_transfer (T.view (insert i A)) (fun g => (T.view A g,T.tag A i g))
    (T.view_onto _) (T.pair_onto _ _) (by
      intro g h
      rw [Prod.mk.injEq]
      by_cases hv : T.view A g = T.view A h
      · rw [T.tag_eq A i hv,view_eq,view_eq]
        simp [and_comm]
      simp only [hv,false_and,iff_false]
      exact fun e => hv (T.view_eq.mpr (fun j hj => T.view_eq.mp e j (mem_insert_of_mem hj))))
  have eq : T.rank (insert i A) = bits (T.View A × T.Label A i) := by
    unfold rank bits
    rw [e]
  rw [eq,bits_prod]
  unfold rank
  ring

end Cosets

open Lean in
run_cmd do
  for n in #[``bits_pi, ``Cosets.tag_bits, ``Cosets.singleton] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
