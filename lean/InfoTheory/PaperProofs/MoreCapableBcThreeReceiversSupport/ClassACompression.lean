import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.ClassASparse
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
open Set Filter Topology
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

abbrev Table (I : Type) [Fintype I] := ↥(stdSimplex ℝ I)
abbrev Pack (K : ℕ) (T : Type) :=
  Σ n : Fin (K+1), Table (Fin n.val) × (Fin n.val → T)
abbrev SmallLayer (X : Type) [Fintype X] := Pack (Fintype.card X + 2) (Table X)
abbrev SmallTower (X : Type) [Fintype X] := Pack (Fintype.card X + 4) (SmallLayer X)

def law (x : Table X) : ProbDist X := ⟨x.val,x.property.1,x.property.2⟩
def table (P : ProbDist X) : Table X := ⟨P.pmf,P.nonneg,P.sum_one⟩

def layer (p : SmallLayer X) : Layer X where
  U := Fin p.1.val
  weight := law p.2.1
  row i := law (p.2.2 i)

def tower (p : SmallTower X) : Tower X where
  U := Fin p.1.val
  weight := law p.2.1
  inner i := layer (p.2.2 i)

theorem bounds (p : SmallTower X) :
    Fintype.card (tower p).U ≤ Fintype.card X + 4 ∧
    (∀ i, Fintype.card ((tower p).inner i).U ≤ Fintype.card X + 2) ∧
    Fintype.card (Σ i, ((tower p).inner i).U) ≤
      (Fintype.card X + 4) * (Fintype.card X + 2) := by
  have h₁ : Fintype.card (tower p).U ≤ Fintype.card X + 4 := by
    change Fintype.card (Fin p.1.val) ≤ _
    rw [Fintype.card_fin]
    exact Nat.le_of_lt_succ p.1.isLt
  have h₂ : ∀ i, Fintype.card ((tower p).inner i).U ≤ Fintype.card X + 2 := by
    intro i
    change Fintype.card (Fin (p.2.2 i).1.val) ≤ _
    rw [Fintype.card_fin]
    exact Nat.le_of_lt_succ (p.2.2 i).1.isLt
  refine ⟨h₁,h₂,?_⟩
  rw [Fintype.card_sigma]
  refine (Finset.sum_le_sum (fun i _ => h₂ i)).trans ?_
  simpa using Nat.mul_le_mul_right (Fintype.card X + 2) h₁

variable (A : DMC X Y) (B : DMC X Z) (C : DMC X T)

theorem compress_layer (l : Layer X) :
    ∃ s : SmallLayer X, (layer s).mix = l.mix ∧ (layer s).avg A = l.avg A ∧
      (layer s).avg B = l.avg B := by
  obtain ⟨n,hn,w,z,hm,ha⟩ := compress l.weight l.row
    (fun i => ![A.mutualInfo (l.row i),B.mutualInfo (l.row i)])
  refine ⟨⟨⟨n,Nat.lt_succ_of_le hn⟩,table w,fun i => table (l.row (z i))⟩,hm,?_,?_⟩
  · exact ha 0
  · exact ha 1

theorem compress_tower (l : Tower X) :
    ∃ p : SmallTower X, (tower p).outer.mix = l.outer.mix ∧
      (tower p).outer.avg A = l.outer.avg A ∧ (tower p).outer.info C = l.outer.info C ∧
      (tower p).avg A = l.avg A ∧ (tower p).middle B = l.middle B := by
  choose s hm ha hb using fun i => compress_layer A B (l.inner i)
  let r := fun i => (l.inner i).mix
  obtain ⟨n,hn,w,z,he,h⟩ := compress l.weight r
    (fun i => ![A.mutualInfo (r i),C.mutualInfo (r i),(l.inner i).avg A,(l.inner i).info B])
  let p : SmallTower X := ⟨⟨n,Nat.lt_succ_of_le hn⟩,table w,fun i => s (z i)⟩
  have ho : (tower p).outer = Layer.mk (Fin n) w (r ∘ z) := by
    simp [Tower.outer,tower,p,law,table,hm,r,Function.comp_def]
    rfl
  have he' : (tower p).outer.mix = l.outer.mix := by rw [ho]; exact he
  refine ⟨p,he',?_,?_,?_,?_⟩
  · rw [ho]; exact h 0
  · rw [Layer.info,Layer.info,he',ho]
    exact congrArg (fun x => C.mutualInfo l.outer.mix - x) (h 1)
  · change ∑ i, w.pmf i * (layer (s (z i))).avg A = _
    simp_rw [ha]
    exact h 2
  · rw [Tower.middle,Tower.middle,ho]
    change (∑ i, w.pmf i * B.mutualInfo (r (z i))) -
      (∑ i, w.pmf i * (layer (s (z i))).avg B) =
      (∑ i, l.weight.pmf i * B.mutualInfo (r i)) - (∑ i, l.weight.pmf i * (l.inner i).avg B)
    simp_rw [hb,← Finset.sum_sub_distrib,← mul_sub]
    exact h 3

theorem cardinality (r : Rate) (hr : r ∈ supMC A B C) :
    ∃ l : Tower X, Fintype.card l.U ≤ Fintype.card X + 4 ∧
      (∀ i, Fintype.card (l.inner i).U ≤ Fintype.card X + 2) ∧
      Fintype.card (Σ i, (l.inner i).U) ≤ (Fintype.card X + 4)*(Fintype.card X + 2) ∧
      r.2.2 ≤ l.outer.info C ∧ r.2.1 ≤ l.middle B ∧ r.1 ≤ l.avg A ∧
      r.1 + r.2.1 ≤ l.outer.avg A ∧ r.1 + r.2.1 + r.2.2 ≤ A.mutualInfo l.outer.mix := by
  obtain ⟨_,l,h₃,h₂,h₁,h₁₂,ht⟩ := hr
  obtain ⟨p,e,a,c,b,d⟩ := compress_tower A B C l
  obtain ⟨h,k,g⟩ := bounds p
  refine ⟨tower p,h,k,g,?_⟩
  rw [a,c,b,d,e]
  exact ⟨h₃,h₂,h₁,h₁₂,ht⟩

open Lean in
run_cmd do
  for n in #[``law, ``table, ``layer, ``tower, ``bounds, ``compress_layer, ``compress_tower, ``cardinality] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
end
