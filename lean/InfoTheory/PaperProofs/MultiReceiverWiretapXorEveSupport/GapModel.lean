import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Span
import Mathlib.Data.Sym.Card
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
open InfoTheory.Bridge Filter Topology
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


open scoped Classical
abbrev Pair (X : Type) := {z : Sym2 X // ¬ z.IsDiag}

def two (x y : X) (h : x ≠ y) : Pair X := ⟨s(x,y), mt Sym2.mk_isDiag_iff.mp h⟩

variable [DecidableEq X]
lemma pair_count (x : X) :
    Fintype.card {z : Pair X // x ∈ z.val} = Fintype.card X - 1 := by
  let f : {y : X // y ≠ x} → {z : Pair X // x ∈ z.val} :=
    fun y => ⟨two x y.1 (Ne.symm y.2),by simp [two]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b e
      have he : s(x,a.val) = s(x,b.val) := congrArg (fun z => z.val.val) e
      rcases Sym2.eq_iff.mp he with h|h
      · exact Subtype.ext h.2
      · exact False.elim (a.2 h.2)
    · rintro ⟨⟨z,hz⟩,hx⟩
      change x ∈ z at hx
      obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
      have h : y ≠ x := Ne.symm (mt Sym2.mk_isDiag_iff.mpr hz)
      exact ⟨⟨y,h⟩,rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f hf)]
  simpa using Fintype.card_subtype_compl (fun y => y = x)

def pairChan (h : 2 ≤ Fintype.card X) : DMC X (Pair X) where
  trans x z := if x ∈ z.val then 1 / ((Fintype.card X:ℝ)-1) else 0
  nonneg x z := by
    have hh : 1 < (Fintype.card X:ℝ) := by exact_mod_cast (show 1 < Fintype.card X from h)
    split <;> have := sub_pos.mpr hh <;> positivity
  sum_one x := by
    have hh : 1 < (Fintype.card X:ℝ) := by exact_mod_cast (show 1 < Fintype.card X from h)
    rw [← Finset.sum_filter,Finset.sum_const, nsmul_eq_mul,← Fintype.card_subtype,
      pair_count,Nat.cast_sub (by omega),Nat.cast_one,mul_one_div,div_self (sub_pos.mpr hh).ne']

def tags (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (W : DMC X Y) (V : DMC X Z) :
    DMC X (Y ⊕ Z) where
  trans x := Sum.elim (fun y => (1-r)*W.trans x y) (fun z => r*V.trans x z)
  nonneg x y := by
    cases y
    · exact mul_nonneg (sub_nonneg.mpr hr.2) (W.nonneg _ _)
    · exact mul_nonneg hr.1 (V.nonneg _ _)
  sum_one x := by
    rw [Fintype.sum_sum_type]
    simp [← Finset.mul_sum,W.sum_one,V.sum_one]

def reveal (f : X → Y) : DMC X Y where
  trans x y := if f x = y then 1 else 0
  nonneg x y := by split <;> norm_num
  sum_one x := by simp

abbrev Letter (q : ℕ) := Fin q × Fin q
abbrev Alphabet (q : ℕ) := (Fin q ⊕ Fin q) ⊕ (Letter q ⊕ Pair (Letter q))
variable {q : ℕ}
lemma size (hq : 2 ≤ q) : 2 ≤ Fintype.card (Letter q) := by
  simp [Letter];nlinarith

def eve (hq : 2 ≤ q) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) : DMC (Letter q) (Alphabet q) :=
  tags r hr (tags (1/2) (by constructor <;> norm_num) (reveal Prod.fst) (reveal Prod.snd))
    (tags (1/6) (by constructor <;> norm_num) (reveal id) (pairChan (size hq)))

open Lean in
run_cmd do
  for n in #[``pair_count, ``size] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
end
