import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.TighteningDistance
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Extraction
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
variable {n : ℕ} {D : System n} {h : Finset (Fin n) → ℝ}

lemma accumulated {u g : Finset (Fin n) → ℝ} {L : ℝ}
    (hs : ∀ i, u {i} ≤ g {i})
    (hstep : ∀ A : Finset (Fin n), A.Nonempty → ∀ i ∉ A,
      u (insert i A) - g (insert i A) ≤ u A - g A + L)
    (A : Finset (Fin n)) (ha : A.Nonempty) :
    u A - g A ≤ ((A.card:ℝ)-1)*L := by
  induction A using Finset.induction_on with
  | empty => simp at ha
  | @insert i A hi ih =>
    rcases A.eq_empty_or_nonempty with rfl|hne
    · simpa using sub_nonpos.mpr (hs i)
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    linarith only [hstep A hne i hi,ih hne]

theorem extraction_distance (hn : 2 ≤ n) {u g : Finset (Fin n) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hu : InAlmostEntropicCone n u) (hg : g ∅ = 0)
    (hs : ∀ i, u {i} ≤ g {i}) (hl : ∀ A : Finset (Fin n), A.Nonempty → g A - L ≤ u A)
    (hstep : ∀ A : Finset (Fin n), A.Nonempty → ∀ i ∉ A,
      u (insert i A) - g (insert i A) ≤ u A - g A + L) :
    coneDist g ≤ ((n:ℝ)-1)*L := by
  have h1 : 1 ≤ (n:ℝ)-1 := by linarith [show (2:ℝ) ≤ n by exact_mod_cast hn]
  have h2 := le_mul_of_one_le_left hL h1
  apply (Metric.infDist_le_dist_of_mem (x:=g) (s:={v | InAlmostEntropicCone n v})
    (y:=u) hu).trans
  apply (dist_pi_le_iff (hL.trans h2)).mpr
  intro A
  rw [Real.dist_eq]
  rcases A.eq_empty_or_nonempty with rfl|ha
  · rw [hg,(Known.almostEntropic_isPolymatroid hu).1,sub_zero,abs_zero]
    exact hL.trans h2
  have hc : (A.card:ℝ) ≤ n := by exact_mod_cast (card_le_univ A).trans_eq (Fintype.card_fin n)
  have hh := (accumulated hs hstep A ha).trans
    (mul_le_mul_of_nonneg_right (show (A.card:ℝ)-1 ≤ (n:ℝ)-1 by linarith only [hc]) hL)
  exact abs_le.mpr ⟨by linarith only [hh],by linarith only [hl A ha,h2]⟩

open Lean in
run_cmd do
  for n in #[``accumulated, ``extraction_distance] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
