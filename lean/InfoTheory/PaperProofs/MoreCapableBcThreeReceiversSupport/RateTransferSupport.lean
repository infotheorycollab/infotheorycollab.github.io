import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferMerge
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open Split InfoTheory.Bridge


def score (w r : Rate) := w.1*r.1 + w.2.1*r.2.1 + w.2.2*r.2.2
def pairScore (u v : ℝ) (p : ℝ × ℝ) := u*p.1 + v*p.2

variable (A : DMC X Y) (B : DMC X Z) (C : DMC X T)
def value (w : Rate) := sSup (score w '' capacity A B C)
def pairValue (u v : ℝ) := sSup (pairScore u v '' pairRegion A B)

/-- The support function in the manuscript uses the operational capacity definition. -/
theorem value_eq (w : Rate) : value A B C w =
    InfoTheory.Problems.MoreCapableBcThreeReceivers.bc3WeightedSumCapacity
      (product A B C) w.1 w.2.1 w.2.2 := by
  unfold value InfoTheory.Problems.MoreCapableBcThreeReceivers.bc3WeightedSumCapacity
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨r,hr,rfl⟩
  · rintro ⟨r,hr,rfl⟩
    exact ⟨r,hr,rfl⟩

/-- The three two-receiver coding applications with the remaining message set to a singleton. -/
structure Embeddings : Prop where
  ab : ∀ p ∈ pairRegion A B, (p.1,p.2,0) ∈ capacity A B C
  ac : ∀ p ∈ pairRegion A C, (p.1,0,p.2) ∈ capacity A B C
  bc : ∀ p ∈ pairRegion B C, (0,p.1,p.2) ∈ capacity A B C

lemma pair_sum {p : ℝ × ℝ} (hp : p ∈ pairRegion A B) :
    p.1+p.2 ≤ A.capacity := by
  obtain ⟨_,_,l,_,_,hs⟩ := hp
  exact hs.trans (mutualInfo_le_capacity _ _)

theorem sums [Nonempty X] (hAB : MC A B) (hBC : MC B C)
    {r : Rate} (hr : r ∈ capacity A B C) :
    r.1+r.2.1+r.2.2 ≤ A.capacity ∧ r.2.1+r.2.2 ≤ B.capacity :=
  ⟨pair_sum A C (merge13 A B C hAB hBC hr),pair_sum B C (project23 A B C hBC hr)⟩

lemma axis (P : ProbDist X) : (A.mutualInfo P,0) ∈ pairRegion A B := by
  refine ⟨dmc_mutualInfo_nonneg ..,le_rfl,fixed P,?_,?_,?_⟩ <;> simp [Layer.info]

lemma pair_nonempty [Nonempty X] : (pairRegion A B).Nonempty :=
  ⟨_,axis A B ProbDist.uniform⟩

lemma pair_upper {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {p : ℝ × ℝ} (hp : p ∈ pairRegion A B) :
    pairScore u v p ≤ pairValue A B u v := by
  apply le_csSup _ (mem_image_of_mem _ hp)
  refine ⟨u*A.capacity+v*A.capacity,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  have h := pair_sum A B hq
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [h,hq.2.1]) hu)
    (mul_le_mul_of_nonneg_left (by linarith only [h,hq.1]) hv)

theorem compare_values [Nonempty X] {D : Type} [Fintype D] {E : Type} [Fintype E]
    (R : DMC X D) (S : DMC X E) (w : Rate) {u v d : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hlo : ∀ p ∈ pairRegion R S, ∃ r ∈ capacity A B C, score w r = pairScore u v p)
    (hhi : ∀ r ∈ capacity A B C, ∃ p ∈ pairRegion R S, score w r ≤ pairScore u v p + d) :
    pairValue R S u v ≤ value A B C w ∧ value A B C w ≤ pairValue R S u v + d := by
  have h : pairValue R S u v + d ∈ upperBounds (score w '' capacity A B C) := by
    rintro _ ⟨r,hr,rfl⟩
    obtain ⟨p,hp,he⟩ := hhi r hr
    exact he.trans (add_le_add (pair_upper R S hu hv hp) le_rfl)
  constructor
  · apply csSup_le ((pair_nonempty R S).image _)
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨r,hr,he⟩ := hlo p hp
    exact le_csSup ⟨_,h⟩ ⟨r,hr,he⟩
  · obtain ⟨p,hp⟩ := pair_nonempty R S
    obtain ⟨r,hr,_⟩ := hlo p hp
    exact csSup_le ⟨_,r,hr,rfl⟩ h

open Lean in
run_cmd do
  for n in #[``score, ``pairScore, ``value, ``pairValue, ``value_eq, ``sums, ``Embeddings, ``pair_sum, ``axis, ``pair_nonempty, ``pair_upper, ``compare_values] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
