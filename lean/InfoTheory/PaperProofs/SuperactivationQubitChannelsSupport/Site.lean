import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.CutAmplitude
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

variable {m n : ℕ}

def color (k : Label) : ℕ := k.1.val + 2 * k.2.val

lemma color_lt (k : Label) : color k < 4 := by unfold color; omega

lemma color_eq (k t : Label) : color k = color t ↔ k = t := by
  constructor
  · intro h; unfold color at h; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  rintro rfl; rfl

def before (k : Keys m) (i : Fin (m+1)) : ℕ :=
  Fin.cases 0 (fun j => color (k j)) i

def afterKey (k : Keys m) (i : Fin (m+1)) : ℕ :=
  Fin.lastCases 0 (fun j => color (k j)) i

lemma before_valid (k : Keys m) (i : Fin (m+1)) :
    before k i < 4 ∧ (i.val = 0 → before k i = 0) := by
  induction i using Fin.cases with
  | zero => simp [before]
  | succ j => simp [before,color_lt]

lemma after_valid (k : Keys m) (i : Fin (m+1)) :
    afterKey k i < 4 ∧ (i.val = m → afterKey k i = 0) := by
  induction i using Fin.lastCases with
  | last => simp [afterKey]
  | cast j => simp [afterKey,color_lt,ne_of_lt j.isLt]

def address (i : Fin (m+1)) (x : Bit) (k : Keys m) :=
  if i.val = 0 then x.val + 2 * afterKey k i
  else 32*i.val - 24 + x.val + 2 * before k i + 8 * afterKey k i

lemma address_lt (hm : m > 0) (i : Fin (m+1)) (x : Bit) (k : Keys m) :
    address i x k < 32*(m+1)-48 := by
  have hu := before_valid k i
  have hv := after_valid k i
  have hx : x.val < 2 := x.isLt
  unfold address; split <;> omega

lemma address_mono {i j : Fin (m+1)} (h : i < j) (x y : Bit) (k t : Keys m) :
    address i x k < address j y t := by
  have hu := before_valid k i
  have hv := after_valid k i
  have hx : x.val < 2 := x.isLt
  unfold address; split_ifs <;> omega

lemma address_eq (i : Fin (m+1)) (x y : Bit) (k t : Keys m) :
    address i x k = address i y t ↔
      x = y ∧ before k i = before t i ∧ afterKey k i = afterKey t i := by
  have hu := before_valid k i
  have hv := after_valid k i
  have hs := before_valid t i
  have ht := after_valid t i
  have hx : x.val < 2 := x.isLt
  have hy : y.val < 2 := y.isLt
  simp only [Fin.ext_iff]
  unfold address; split <;> omega


open Lean in
run_cmd do
  for n in #[``color, ``color_lt, ``color_eq, ``before, ``afterKey, ``before_valid, ``after_valid, ``address, ``address_lt, ``address_mono, ``address_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
