import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Cutoffs
import Mathlib.Topology.Order.IntermediateValue

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

open Real

lemma below_chord {f : ℝ → ℝ} {S : Set ℝ} {x y z u : ℝ}
    (hc : ConvexOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ Ioo x y)
    (hl : f x ≤ u) (hr : f y < u) : f z < u := by
  have h : z ∈ openSegment ℝ x y := by
    rw [openSegment_eq_Ioo (hz.1.trans hz.2)]; exact hz
  exact lt_of_not_ge fun he ↦ (hc.lt_left_of_right_lt hx hy h (hr.trans_le he)).not_ge
    (hl.trans he)

def Crossing (f : ℝ → ℝ) (a b u : ℝ) : Prop :=
  ∃ r ∈ Ioo a b, f r = u ∧ ∀ x ∈ Icc a b, (u < f x ↔ x < r) ∧ (f x = u ↔ x = r)

lemma crossing_of_ends {f : ℝ → ℝ} {S : Set ℝ} {a b u : ℝ}
    (hc : ConvexOn ℝ S f) (hf : Continuous f) (hs : Icc a b ⊆ S)
    (hab : a < b) (ha : u < f a) (hb : f b < u) : Crossing f a b u := by
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' hab.le hf.continuousOn ⟨hb.le,ha.le⟩
  have har := lt_of_le_of_ne hr.1 (by rintro rfl; exact ha.ne he.symm)
  have hrb := lt_of_le_of_ne hr.2 (by rintro rfl; exact hb.ne he)
  have hb' := hs (right_mem_Icc.mpr hab.le)
  refine ⟨r,⟨har,hrb⟩,he,fun x hx ↦ ?_⟩
  rcases lt_trichotomy x r with h|h|h
  · have hseg : r ∈ openSegment ℝ x b := by
      rw [openSegment_eq_Ioo (h.trans hrb)]; exact ⟨h,hrb⟩
    have hh := hc.lt_left_of_right_lt (hs hx) hb' hseg (hb.trans_eq he.symm)
    rw [he] at hh
    simp [h,h.ne,hh,hh.ne']
  · subst x; simp [he]
  · have hl : f x < u := by
      rcases hx.2.eq_or_lt with h'|h'
      · exact h'.symm ▸ hb
      exact below_chord hc (hs hr) hb' ⟨h,h'⟩ he.le hb
    simp [h.not_gt,h.ne',hl.ne,hl.not_gt]

variable {q : ℕ} (hq : 3 ≤ q)
include hq

lemma domain_zero : 0 ∈ domain q :=
  (domain_iff (by omega : 2 ≤ q)).mpr (by norm_num)

lemma high_positive (hu : 11 ≤ q) : Crossing (H q) 0 1 (2*log q) := by
  have hq2 : 2 ≤ q := by omega
  refine crossing_of_ends (H_strict hq2).convexOn (H_continuous hq2)
    (Icc_subset_Icc (domain_zero hq).1 le_rfl) zero_lt_one ?_ ?_
  · rw [H_zero]; exact high_assortative hu
  · rw [H_one hq2]; linarith [log_pos (q_gt hq2)]

theorem positive_iff : (∃ x ∈ Ioo (0:ℝ) 1, 2*log q < H q x) ↔ 11 ≤ q := by
  have hq2 : 2 ≤ q := by omega
  constructor
  · rintro ⟨x,hx,h⟩
    by_contra! hu
    have hl : H q 0 ≤ 2*log q := by rw [H_zero]; exact (low_assortative hq (by omega)).le
    have hr : H q 1 < 2*log q := by rw [H_one hq2]; linarith [log_pos (q_gt hq2)]
    exact h.not_ge (below_chord (H_strict hq2).convexOn (domain_zero hq)
      ⟨(domain_zero hq).1.trans zero_le_one,le_rfl⟩ hx hl hr).le
  · intro hu
    obtain ⟨r,hr,_,h⟩ := high_positive hq hu
    obtain ⟨x,hx,hl⟩ := exists_between hr.1
    have he := hl.trans hr.2
    exact ⟨x,⟨hx,he⟩,(h x ⟨hx.le,he.le⟩).1.mpr hl⟩

theorem negative_iff : (∃ x ∈ Ico (-1/((q:ℝ)-1)) 0, 2*log q < H q x) ↔ 5 ≤ q := by
  have hq2 : 2 ≤ q := by omega
  have hl : -1/((q:ℝ)-1) < 0 := div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr (q_gt hq2))
  constructor
  · rintro ⟨x,hx,h⟩
    by_contra! hu
    have ha : H q (-1/((q:ℝ)-1)) < 2*log q := by
      rw [H_left hq2]; exact low_disassortative hq (by omega)
    have hb : H q 0 < 2*log q := by rw [H_zero]; exact low_assortative hq (by omega)
    rcases hx.1.eq_or_lt with e|e
    · subst x; exact h.not_ge ha.le
    exact h.not_ge (below_chord (H_strict hq2).convexOn ⟨le_rfl,hl.le.trans zero_le_one⟩
      (domain_zero hq) ⟨e,hx.2⟩ ha.le hb).le
  · intro hu
    exact ⟨_,⟨le_rfl,hl⟩,by rw [H_left hq2]; exact high_disassortative hu⟩

theorem high_negative (h : 5 ≤ q) (hu : q ≤ 10) :
    Crossing (H q) (-1/((q:ℝ)-1)) 0 (2*log q) := by
  have hq2 : 2 ≤ q := by omega
  refine crossing_of_ends (H_strict hq2).convexOn (H_continuous hq2)
    (Icc_subset_Icc le_rfl zero_le_one)
    (div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr (q_gt hq2))) ?_ ?_
  · rw [H_left hq2]; exact high_disassortative h
  · rw [H_zero]; exact low_assortative hq hu

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
