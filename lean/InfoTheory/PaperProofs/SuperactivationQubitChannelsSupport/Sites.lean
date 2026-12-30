import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Site
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

variable {m n : ℕ} {Y : Type} (hm : m > 0) (hn : 32*(m+1)-48 ≤ n) (D : Y → Word (m+1))

def sites (x : Y × Keys m) (i : Fin (m+1)) : Fin n :=
  ⟨address i (D x.1 i) x.2,lt_of_lt_of_le (address_lt hm _ _ _) hn⟩

lemma separate_sites : Separate (sites hm hn D) := by
  intro x y i j e
  have he := congrArg Fin.val e
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((address_mono h _ _ _ _).ne he)
  · exact h
  exact False.elim ((address_mono h _ _ _ _).ne he.symm)

def selectData (s : Cut (m+1)) (x : Y) : Word (m+1) :=
  fun i => if s i then D x i else 0

lemma selectData_eq (s : Cut (m+1)) (x y : Y) :
    selectData D s x = selectData D s y ↔ ∀ i, s i = true → D x i = D y i := by
  simp only [selectData,funext_iff]
  exact forall_congr' fun i => by cases h : s i <;> simp

lemma sites_keys (s : Cut (m+1)) (k t : Keys m) :
    (∀ i, s i = true → before k i = before t i ∧ afterKey k i = afterKey t i) ↔
      ∀ i, crossKey s i = true → k i = t i := by
  constructor
  · intro h i hi
    rw [crossKey,Bool.or_eq_true] at hi
    rcases hi with h₁|h₂
    · simpa [afterKey,color_eq] using (h i.castSucc h₁).2
    simpa [before,color_eq] using (h i.succ h₂).1
  intro h i hi
  constructor
  · induction i using Fin.cases with
    | zero => rfl
    | succ j => simp [before,h j (by simp [crossKey,hi])]
  induction i using Fin.lastCases with
  | last => simp [afterKey]
  | cast j => simp [afterKey,h j (by simp [crossKey,hi])]

lemma sites_eq (s : Cut (m+1)) (x y : Y × Keys m) :
    occupied (sites hm hn D x) s = occupied (sites hm hn D y) s ↔
      selectData D s x.1 = selectData D s y.1 ∧
        ∀ j, crossKey s j = true → x.2 j = y.2 j := by
  rw [occupied_eq _ (separate_sites hm hn D x y),selectData_eq,← sites_keys]
  simp only [true_and,sites,Fin.mk.injEq,address_eq,imp_and,forall_and]

lemma sites_inj (hi : Function.Injective D) :
    Function.Injective fun x => onSites (sites hm hn D x) := by
  intro x y h
  have he := (sites_eq hm hn D (fun _ => true) x y).mp h
  rw [selectData_eq] at he
  exact Prod.ext (hi (funext fun i => he.1 i rfl)) (funext fun i => he.2 i rfl)


open Lean in
run_cmd do
  for n in #[``sites, ``separate_sites, ``selectData, ``selectData_eq, ``sites_keys, ``sites_eq, ``sites_inj] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
