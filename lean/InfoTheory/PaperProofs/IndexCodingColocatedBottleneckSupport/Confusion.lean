import InfoTheory.Known.Certificates.IndexCodingSingleLetter
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
variable {n t u m : ℕ} {G : IndexCodingInstance n} {A B : Type}

abbrev Word (t : ℕ) := Fin t → Bool
abbrev TupleOf (n t : ℕ) := Fin n → Word t

def Side (G : IndexCodingInstance n) (i : Fin n) (x y : Fin n → A) :=
  ∀ j, G.sideInfo i j → x j = y j

def Stable (G : IndexCodingInstance n) (S : Finset (Fin n → A)) :=
  ∀ i, ∀ x ∈ S, ∀ y ∈ S, Side G i x y → x i = y i

theorem maximum_exists (G : IndexCodingInstance n) (A : Type) [Fintype A] :
    ∃ S : Finset (Fin n → A), Stable G S ∧ ∀ T : Finset (Fin n → A), Stable G T → T.card ≤ S.card := by
  let allSets := univ.filter (Stable (A := A) G)
  have he : (∅ : Finset (Fin n → A)) ∈ allSets := by simp [allSets,Stable]
  obtain ⟨S,hS,hs⟩ := exists_max_image allSets card ⟨_,he⟩
  exact ⟨S,(mem_filter.mp hS).2,fun T hT => hs T (mem_filter.mpr ⟨mem_univ _,hT⟩)⟩

def maximumSet (G : IndexCodingInstance n) (A : Type) [Fintype A] :=
  (maximum_exists G A).choose

def independence (G : IndexCodingInstance n) (A : Type) [Fintype A] :=
  (maximumSet G A).card

abbrev alpha (G : IndexCodingInstance n) (t : ℕ) := independence G (Word t)

theorem maximum_stable (G : IndexCodingInstance n) (A : Type) [Fintype A] :
    Stable G (maximumSet G A) := (maximum_exists G A).choose_spec.1

theorem Stable.bound [Fintype A] {S : Finset (Fin n → A)} (h : Stable G S) :
    S.card ≤ independence G A := (maximum_exists G A).choose_spec.2 S h

theorem independence_pos (G : IndexCodingInstance n) (A : Type) [Fintype A] [Nonempty A] :
    0 < independence G A := by
  let x : Fin n → A := fun _ => Classical.arbitrary A
  have h : Stable G {x} := by simp [Stable]
  have hh := h.bound
  rw [card_singleton] at hh
  omega

theorem tuple_card (n t : ℕ) : Fintype.card (TupleOf n t) = 2^(n*t) := by
  simp [TupleOf,Word,← pow_mul,mul_comm]

open Lean in
run_cmd do
  for n in #[``Side, ``Stable, ``maximum_exists, ``maximumSet, ``independence, ``alpha, ``maximum_stable, ``Stable.bound, ``independence_pos, ``tuple_card] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
