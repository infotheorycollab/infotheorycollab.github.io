import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.ClassACoupling
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.ClassAShare
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.ClassALimit
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.ClassAInner
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
open Set Filter Topology
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open RateTransfer

variable {A : DMC X Y} {B : DMC X Z} {C : DMC X T} {W : DMC X V}

lemma chain_ln (hb : Degrades B W) (hc : LN W C) : LN B C :=
  fun l => (hc l).trans (degrades_ln hb l)

open InfoTheory.Problems.MoreCapableBcThreeReceivers

/-- The product realization satisfies the channel order in the operational model. -/
theorem plus_chain (hAB : MC A B) (hB : Degrades B W) (hC : LN W C) :
    IsMoreCapableChain3 (product A B C) := by
  obtain ⟨ha,hb,hc⟩ := product_eq A B C
  intro P
  rw [ha,hb,hc]
  exact ⟨hAB P,ln_mc (chain_ln hB hC) P⟩

theorem joint_outer (s : Bool) (hAB : MC A B) (hB : Degrades B W)
    (hC : LN W C) (hA : s = true → LN A W)
    (hf : Fano A B C) (sAB : Scaled B A) (sBC : Scaled C B)
    {r : Rate} (hr : r ∈ capacity A B C) :
    Positive r ∧ ∃ l : Tower X, ∀ i, demand r i ≤ profile A B C s l i := by
  obtain ⟨hp,h⟩ := hf r hr
  refine ⟨hp,profile_limit A B C s r ?_⟩
  intro ε hε
  obtain ⟨n,hn,P,hP⟩ := h (ε/3) (by positivity)
  have hab := lift_mc hAB sAB n
  have hbc := lift_mc (ln_mc (chain_ln hB hC)) sBC n
  have ht := ordered_sum hP hab hbc
  obtain ⟨l,he,ha,hb,hc,hm⟩ := hP.same hab
  rw [← he] at ht
  obtain ⟨u,hu⟩ := single_letter s hB hC hA n hn l
  refine ⟨u,fun i => ?_⟩
  have hn' : 0 < (n:ℝ) := by positivity
  have he' : 0 < n*ε := by positivity
  have hd : (n:ℝ)*(demand r i - ε) ≤
      profile (A.power n) (B.power n) (C.power n) s l i := by
    cases s <;> fin_cases i <;> simp [demand,profile] <;> linarith
  exact sub_le_iff_le_add.mp (le_of_mul_le_mul_left (hd.trans (hu i)) hn')

/-- Proposition 2, inclusion in the common-auxiliary outer bound. -/
theorem outer_le (hAB : MC A B) (hBC : LN B C)
    (hf : Fano A B C) (sAB : Scaled B A) (sBC : Scaled C B) :
    capacity A B C ⊆ outerA A B C := by
  have hid : Degrades B B := by
    let Q : DMC Z Z := {
      trans := fun z t => if z = t then 1 else 0
      nonneg := fun z t => by split <;> norm_num
      sum_one := fun z => by simp }
    exact ⟨Q,fun x z => by simp [Q]⟩
  intro r hr
  obtain ⟨hp,l,hl⟩ := joint_outer false hAB hid hBC (by simp) hf sAB sBC hr
  exact ⟨hp,l,hl 0,hl 1,hl 2,hl 4⟩

/-- Theorem 1, converse with one joint witness for the two sum constraints. -/
theorem plus_outer (hAB : MC A B) (hB : Degrades B W) (hC : LN W C) (hA : LN A W)
    (hf : Fano A B C) (sAB : Scaled B A) (sBC : Scaled C B) :
    capacity A B C ⊆ supMC A B C := by
  intro r hr
  obtain ⟨hp,l,hl⟩ := joint_outer true hAB hB hC (fun _ => hA) hf sAB sBC hr
  exact theta A B C r l hp (hl 0) (hl 1) (hl 2) (hl 3) (hl 4)

/-- Combine the converse with the cited Nair–Xia inner bound. -/
theorem plus (hAB : MC A B) (hB : Degrades B W) (hC : LN W C) (hA : LN A W)
    (hf : Fano A B C) (sAB : Scaled B A) (sBC : Scaled C B)
    (nx : nairXia A B C ⊆ capacity A B C) :
    capacity A B C = supMC A B C :=
  Subset.antisymm (plus_outer hAB hB hC hA hf sAB sBC) (inner A B C (chain_ln hB hC) nx)

open Lean in
run_cmd do
  for n in #[``chain_ln, ``plus_chain, ``joint_outer, ``outer_le, ``plus_outer, ``plus] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
end
