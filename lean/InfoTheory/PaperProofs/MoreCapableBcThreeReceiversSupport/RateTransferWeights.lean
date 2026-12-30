import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferSupport
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferFlatten
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open Split InfoTheory.Bridge


variable [Nonempty X] (A : DMC X Y) (B : DMC X Z) (C : DMC X T)

lemma dominant (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ u) :
    pairValue A B u v = u*A.capacity := by
  have hp : ∃ P, A.mutualInfo P = A.capacity := by
    haveI : Nonempty (ClassA.Table X) := ⟨ClassA.table ProbDist.uniform⟩
    obtain ⟨s,_,hs⟩ := isCompact_univ.exists_isMaxOn
      (univ_nonempty : (univ : Set (ClassA.Table X)).Nonempty)
      (ClassA.mi_cont A ClassA.law ClassA.table_cont).continuousOn
    refine ⟨ClassA.law s,(capacity_eq_of_le_of_eq A (c:=A.mutualInfo (ClassA.law s))
      ?_ (ClassA.law s) rfl).symm⟩
    intro P
    have h := hs (mem_univ (ClassA.table P))
    change A.mutualInfo (ClassA.law (ClassA.table P)) ≤ A.mutualInfo (ClassA.law s) at h
    rw [show ClassA.law (ClassA.table P) = P from rfl] at h
    exact h
  have h (p) (hp : p ∈ pairRegion A B) : pairScore u v p ≤ u*A.capacity := by
    unfold pairScore
    linarith only [mul_le_mul_of_nonneg_left (pair_sum A B hp) hu,
      mul_le_mul_of_nonneg_right hv hp.2.1]
  obtain ⟨P,hP⟩ := hp
  have ht : u*A.capacity ∈ pairScore u v '' pairRegion A B :=
    ⟨_,axis A B P,by simp [pairScore,hP]⟩
  have k : u*A.capacity ∈ upperBounds (pairScore u v '' pairRegion A B) := by
    rintro _ ⟨q,hq,rfl⟩
    exact h q hq
  exact le_antisymm (csSup_le ⟨_,ht⟩ k) (le_csSup ⟨_,k⟩ ht)

theorem weights13 (hAB : MC A B) (hBC : MC B C) (eg : Embeddings A B C)
    {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : b ≤ a) :
    value A B C (a,b,c) = pairValue A C a c := by
  have k := compare_values A B C A C (a,b,c) (d:=0) ha hc
    (fun p hp => ⟨_,eg.ac p hp,by simp [score,pairScore]⟩)
    (fun r hr => ⟨_,merge13 A B C hAB hBC hr,by
      simp only [score,pairScore]
      linarith only [mul_le_mul_of_nonneg_right h (cap_positive A B C hr).2.1]⟩)
  exact le_antisymm (by simpa using k.2) k.1

theorem weights12 (hAB : MC A B) (hBC : MC B C) (eg : Embeddings A B C)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : c ≤ a) :
    value A B C (a,b,c) = pairValue A B a b := by
  have k := compare_values A B C A B (a,b,c) (d:=0) ha hb
    (fun p hp => ⟨_,eg.ab p hp,by simp [score,pairScore]⟩)
    (fun r hr => ⟨_,merge12 A B C hAB hBC hr,by
      simp only [score,pairScore]
      linarith only [mul_le_mul_of_nonneg_right h (cap_positive A B C hr).2.2]⟩)
  exact le_antisymm (by simpa using k.2) k.1

theorem weights23 (hBC : MC B C) (eg : Embeddings A B C)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    value A B C (0,b,c) = pairValue B C b c := by
  have k := compare_values A B C B C (0,b,c) (d:=0) hb hc
    (fun p hp => ⟨_,eg.bc p hp,by simp [score,pairScore]⟩)
    (fun r hr => ⟨_,project23 A B C hBC hr,by simp [score,pairScore]⟩)
  exact le_antisymm (by simpa using k.2) k.1

theorem weights1 (hAB : MC A B) (hBC : MC B C) (eg : Embeddings A B C)
    {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : b ≤ a) (k : c ≤ a) :
    value A B C (a,b,c) = a*A.capacity :=
  (weights13 A B C hAB hBC eg ha hc h).trans (dominant A C a c ha k)

theorem weightsA (hAB : MC A B) (hBC : LN B C) (eg : Embeddings A B C)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : c ≤ b) :
    value A B C (a,b,c) = pairValue A B a b := by
  have k := compare_values A B C A B (a,b,c) (d:=0) ha hb
    (fun p hp => ⟨_,eg.ab p hp,by simp [score,pairScore]⟩)
    (fun r hr => ⟨_,classA_merge A B C hAB hBC hr,by
      simp only [score,pairScore]
      linarith only [mul_le_mul_of_nonneg_right h (cap_positive A B C hr).2.2]⟩)
  exact le_antisymm (by simpa using k.2) k.1

open Lean in
run_cmd do
  for n in #[``dominant, ``weights13, ``weights12, ``weights23, ``weights1, ``weightsA] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
