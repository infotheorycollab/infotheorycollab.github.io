import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Confusion
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

/-- All capacities between the two operational bounds share the saturation
threshold. Only the side-information cardinality affects the refined deficit. -/
structure RangeBound (β n m p q c : ℝ) : Prop where
  beta_pos : 0 < β
  beta_le : β ≤ n
  side_nonneg : 0 ≤ m
  side_le : m ≤ n
  pos : 0 < q
  lower : min q (p/β) ≤ c
  upper : c ≤ min q ((p+m*q)/(β+m))

namespace RangeBound
variable {β n m p q c : ℝ} (h : RangeBound β n m p q c)
include h

theorem cap : c ≤ q := (le_min_iff.mp h.upper).1

theorem cross : (β+m)*c ≤ p+m*q := by
  rw [mul_comm]
  exact (le_div_iff₀ (add_pos_of_pos_of_nonneg h.beta_pos h.side_nonneg)).mp
    (le_min_iff.mp h.upper).2

theorem relaxed : min q ((p+m*q)/(β+m)) ≤ min q ((p+n*q)/(β+n)) := by
  have hb := h.beta_pos
  have hm := h.side_nonneg
  have hn := h.side_le
  refine le_min (min_le_left _ _) ((le_div_iff₀ (by linarith : 0 < β+n)).mpr ?_)
  let x := min q ((p+m*q)/(β+m))
  have hx : x ≤ q := min_le_left _ _
  have he : x*(β+m) ≤ p+m*q :=
    (le_div_iff₀ (by linarith : 0 < β+m)).mp (min_le_right _ _)
  change x*(β+n) ≤ _
  linarith [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hn)]

theorem saturation : c = q ↔ β ≤ p/q := by
  rw [le_div_iff₀ h.pos]
  constructor
  · intro e
    have hh := h.cross
    rw [e] at hh
    linarith
  intro a
  have hq : q ≤ p/β := (le_div_iff₀ h.beta_pos).mpr (by rwa [mul_comm])
  exact le_antisymm h.cap ((le_min le_rfl hq).trans h.lower)

theorem deficit (hg : p/q < β) :
    (q*β-p)/(2*n) ≤ (q*β-p)/(β+m) ∧ (q*β-p)/(β+m) ≤ q-c := by
  have hb := h.beta_pos
  have hd := h.beta_le
  have hm := h.side_nonneg
  have hn := h.side_le
  have hp := (div_lt_iff₀ h.pos).mp hg
  have ha : 0 < β+m := by linarith
  exact ⟨div_le_div_of_nonneg_left (by linarith) ha (by linarith),
    (div_le_iff₀ ha).mpr (by linarith [h.cross])⟩

theorem empty (he : m = 0) : c = min q (p/β) :=
  le_antisymm (by simpa [he] using h.upper) h.lower

end RangeBound

open Lean in
run_cmd do
  for n in #[``RangeBound, ``RangeBound.cap, ``RangeBound.cross, ``RangeBound.relaxed, ``RangeBound.saturation, ``RangeBound.deficit, ``RangeBound.empty] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
