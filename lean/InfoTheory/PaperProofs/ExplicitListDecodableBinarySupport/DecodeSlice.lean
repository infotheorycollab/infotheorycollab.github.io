import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedPrefix
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.MeshCover

/-! Insert and extract each outer symbol in its own consecutive slice. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
open InfoTheory.PaperProofs.CssStabilizerGvBarriers Nested

variable {a b w : ℕ}

def put (a b : ℕ) (v : BitVector w) : BitVector a :=
  fun i => if h : b ≤ i.val ∧ i.val < b+w then v ⟨i.val-b,by omega⟩ else 0

def get (b w : ℕ) (v : BitVector a) : BitVector w :=
  fun i => if h : b+i.val < a then v ⟨b+i.val,h⟩ else 0

theorem put_mem (v : BitVector w) : put a b v ∈ initial a (b+w) := by
  refine ⟨put (b+w) b v,?_⟩
  funext i
  by_cases hi : i.val < b+w
  · simp [extend,put,hi]
  · simp [extend,put,hi]

theorem get_put (ha : b+w ≤ a) (v : BitVector w) {u : BitVector a} (hu : u ∈ initial a b) :
    get b w (put a b v+u) = v := by
  obtain ⟨x,rfl⟩ := hu
  funext i
  have ht : b+i.val < a := by omega
  have hi : b+i.val < b+w := by omega
  simp [get,put,extend,ht,hi]

theorem sum_mem (v : BitVector w) {u : BitVector a} (hu : u ∈ initial a b) :
    put a b v+u ∈ initial a (b+w) :=
  (initial a (b+w)).add_mem (put_mem v) (prefix_mono (Nat.le_add_right b w) hu)

def pack {A : Type} (E : A ≃ BitVector w) (b : ℕ) (x : A) (u : BitVector a) :=
  put a b (E x)+u

theorem unpack {A : Type} (E : A ≃ BitVector w) (ha : b+w ≤ a) (x : A)
    {u : BitVector a} (hu : u ∈ initial a b) : E.symm (get b w (pack E b x u)) = x := by
  rw [pack,get_put ha _ hu,E.symm_apply_apply]

open Lean in
run_cmd do
  for n in #[``put, ``get, ``put_mem, ``get_put, ``sum_mem,
      ``pack, ``unpack] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
end
