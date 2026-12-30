import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Sites
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Attach
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Observation
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {Y X B E : Type} [Fintype Y] [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq X] [DecidableEq Y] [DecidableEq B] [DecidableEq E]

variable (N : Chan X B E) (M : Matrix (X × Y) Bit ℂ)
variable {m n : ℕ} (hm : m > 0) (hn : 32*(m+1)-48 ≤ n) (D : Y → Word (m+1))

def leftRead (B E : Type) (s : Cut (m+1)) (u : (B × E) × Y) :=
  (u.1.1,selectData D s u.2)
def rightRead (B E : Type) (s : Cut (m+1)) (u : (B × E) × Y) :=
  (u.1.2,selectData D (revCut s) u.2)

lemma read_inj (B E : Type) (hi : Function.Injective D) (s : Cut (m+1)) :
    Function.Injective fun u => (leftRead D B E s u,rightRead D B E s u) := by
  intro u v he
  simp only [leftRead,rightRead,Prod.mk.injEq,selectData_eq] at he
  refine Prod.ext (Prod.ext he.1.1 he.2.1) (hi (funext fun i => ?_))
  cases h : s i
  · exact he.2.2 i (by simp [revCut,h])
  exact he.1.2 i h

lemma cut_value (s : Cut (m+1)) :
    coh (post N (cutKet (sites hm hn D) s) (expand M m)) =
      value (attach N M) (leftRead D B E s) (rightRead D B E s)
        (crossKey s) (crossKey (revCut s)) := by
  rw [cutKet,post_route,attach_expand,expand,route_index,value]
  apply route_coh
  · rintro ⟨⟨⟨u,v⟩,y⟩,k⟩ ⟨⟨⟨w,x⟩,z⟩,t⟩
    simp only [Function.comp_apply,Equiv.prodAssoc_apply,seen_eq,Prod.mk.injEq,sites_eq,leftRead]
    tauto
  rintro ⟨⟨⟨u,v⟩,y⟩,k⟩ ⟨⟨⟨w,x⟩,z⟩,t⟩
  simp only [Function.comp_apply,Equiv.prodAssoc_apply,seen_eq,Prod.mk.injEq,sites_eq,rightRead]
  tauto

def cutBase (s : Cut (m+1)) :=
  coh (route (attach N M) (leftRead D B E s) (rightRead D B E s))

lemma path_sum (hp : Pure M) (hi : Function.Injective D) :
    (∑ s, coh (post N (cutKet (sites hm hn D) s) (expand M m))) =
      cutBase N M D (oddCut _) + cutBase N M D (revCut (oddCut _)) := by
  apply cuts_sum
  intro s
  rw [cut_value,cut_value,rev_rev]
  rw [value_pair _ _ _ _ _ (attach_pure N M hp) (read_inj D _ _ hi s)
    (read_inj D _ _ hi (revCut s)) (crossKey_or s)]
  split
  next h =>
    change cutBase N M D s + cutBase N M D (revCut s) = _
    rcases (crossing s).mp h with rfl|rfl
    · rfl
    rw [rev_rev,add_comm]
  rfl


open Lean in
run_cmd do
  for n in #[``leftRead, ``rightRead, ``read_inj, ``cut_value, ``cutBase, ``path_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
