import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Weyl
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TwoBranch
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {n d : ℕ}
abbrev Width (n d : ℕ) := n*n*d
abbrev Slots (n d : ℕ) := Width n d + Width n d
abbrev Twin (d : ℕ) := Fin d × Fin d

def addr (k : Key n) (i : Fin d) : Fin (Width n d) :=
  finProdFinEquiv (finProdFinEquiv k,i)

def lo (k : Key n) (i : Fin d) : Fin (Slots n d) := Fin.castAdd _ (addr k i)
def hi (k : Key n) (i : Fin d) : Fin (Slots n d) := Fin.natAdd _ (addr k i)

lemma addr_eq {k l : Key n} {i j : Fin d} : addr k i = addr l j ↔ k = l ∧ i = j := by
  simp [addr]

lemma lo_eq {k l : Key n} {i j : Fin d} : lo k i = lo l j ↔ k = l ∧ i = j := by
  simp [lo,addr_eq]

lemma hi_eq {k l : Key n} {i j : Fin d} : hi k i = hi l j ↔ k = l ∧ i = j := by
  unfold hi
  rw [← addr_eq]
  simp [Fin.ext_iff]

lemma lo_lt_hi (k l : Key n) (i j : Fin d) : lo k i < hi l j := by
  change (addr k i).val < Width n d + (addr l j).val
  exact lt_of_lt_of_le (addr k i).isLt (Nat.le_add_right _ _)

def pack (k : Key n) (p : Twin d) : Pair (Slots n d) :=
  ⟨(lo k p.1, hi k p.2),lo_lt_hi k k _ _⟩

lemma pack_eq {k l : Key n} {p q : Twin d} :
    pack k p = pack l q ↔ k = l ∧ p = q := by
  simp [pack,lo_eq,hi_eq,Prod.ext_iff]
  tauto

def face (k : Key n) (s : Bool) (i : Fin d) := if s then hi k i else lo k i

lemma face_eq {k l : Key n} {s t : Bool} {i j : Fin d} :
    face k s i = face l t j ↔ k = l ∧ s = t ∧ i = j := by
  cases s <;> cases t <;> simp [face,hi_eq,lo_eq,(lo_lt_hi k l i j).ne,
    (lo_lt_hi l k j i).ne.symm]

def twinSide (d : ℕ) : Matrix (Twin d) (Twin d) ℂ := 1
def reversedSide (d : ℕ) : Matrix (Twin d) (Twin d) ℂ := basisMap Prod.swap

def component (k : Key n) (t : Bool) (d : ℕ) :=
  (basisMap (face k t) ⊗ₖ basisMap (face k (!t))) *
    (if t then reversedSide d else twinSide d)

lemma face_iso (k : Key n) (t : Bool) (d : ℕ) :
    (basisMap (face k t (d:=d)))ᴴ * basisMap (face k t (d:=d)) = 1 :=
  basisMap_iso (fun i j h => (face_eq.mp h).2.2)

lemma component_eq (k : Key n) (t : Bool) (d : ℕ) :
    component k t d = basisMap (fun p => if t then (pack k p).val.swap else (pack k p).val) := by
  ext ⟨x,y⟩ p
  cases t
  · simp [component,twinSide,basisMap,face,pack]
    split_ifs <;> grind
  · rw [component,ite_eq_left rfl,reversedSide,basisMap_right]
    simp [basisMap,face,pack]
    split_ifs <;> grind

lemma component_apart {k l : Key n} {s t : Bool} (h : (k,s) ≠ (l,t)) (d : ℕ) :
    Apart (component k s d) (component l t d) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ p q hp hq
  rw [component_eq] at hp hq
  have h₁ := (lo_lt_hi k l p.1 q.2).ne
  have h₂ := (lo_lt_hi l k q.1 p.2).ne.symm
  cases s <;> cases t <;>
    simp [basisMap,pack] at hp hq <;>
    simp [← hp.1,← hp.2,← hq.1,← hq.2,lo_eq,hi_eq] <;>
    grind

lemma split_pack (k : Key n) (d : ℕ) :
    (split (Slots n d)).V * basisMap (pack k) =
    halfAmp • (component k false d + component k true d) := by
  ext i j
  rw [basisMap_right,split_entry,component_eq,component_eq]
  simp [basisMap,mul_add,mul_ite]


open Lean in
run_cmd do
  for n in #[``Width, ``Slots, ``Twin, ``addr, ``lo, ``hi, ``addr_eq, ``lo_eq, ``hi_eq, ``lo_lt_hi, ``pack, ``pack_eq, ``face, ``face_eq, ``twinSide, ``reversedSide, ``component, ``face_iso, ``component_eq, ``component_apart, ``split_pack] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
