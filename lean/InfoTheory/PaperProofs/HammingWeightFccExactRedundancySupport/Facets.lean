import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.IntegerDual
import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Wheels
import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Odd

/-! # The seven facets and the first departure from the odd-clique envelope -/
noncomputable section
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
open Wheels

variable {α : ℝ}

def Exact (α q : ℝ) := curve .full α = q ∧ curve .sep α = q

theorem segment {x y z p q : ℝ} (hx : 0 < x) (hy : x < y)
    (hz : x ≤ z) (hz' : z ≤ y) (h1 : curve .sep x ≤ p) (h2 : curve .sep y ≤ q) :
    (y-x)*curve .sep z ≤ (y-z)*p + (z-x)*q := by
  have hd := sub_pos.mpr hy
  have he : (y-z)/(y-x)+(z-x)/(y-x) = 1 := by field_simp; ring
  have hh := (curve_convex .sep).2 (show x ∈ Set.Ioi 0 from hx) (show y ∈ Set.Ioi 0 from hx.trans hy)
    (div_nonneg (sub_nonneg.mpr hz') hd.le) (div_nonneg (sub_nonneg.mpr hz) hd.le) he
  simp only [smul_eq_mul] at hh
  rw [show (y-z)/(y-x)*x + (z-x)/(y-x)*y = z by field_simp; ring] at hh
  field_simp at hh
  linarith only [hh, mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hz'),
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hz)]

theorem squeeze_exact {q : ℝ} (ha : 0 < α) (hl : q ≤ curve .full α) (hu : curve .sep α ≤ q) :
    Exact α q :=
  ⟨le_antisymm ((transfer ha).1.trans hu) hl,le_antisymm hu (hl.trans (transfer ha).1)⟩

theorem facet1 (ha : 1/4 ≤ α) (hb : α ≤ 1) :
    Exact α (3-α) := by
  have hp : 0 < α := by linarith
  apply squeeze_exact hp
  · have h := line_lower hp (k := 1) (by decide)
    norm_num [line] at h
    linarith
  · have h := segment (x := 1/4) (y := 1) (by norm_num) (by norm_num)
      ha hb upper1  (by simpa using upper0 : curve .sep 1 ≤ 2)
    linarith

theorem facet2 (ha : 1/8 ≤ α) (hb : α ≤ 1/4) :
    Exact α (10/3-7/3*α) := by
  have hp : 0 < α := by linarith
  apply squeeze_exact hp
  · have h := line_lower hp (k := 2) (by decide)
    norm_num [line] at h
    linarith
  · have h := segment (x := 1/8) (y := 1/4) (by norm_num) (by norm_num)
      ha hb upper2 upper1
    linarith

theorem facet3 (ha : 3/40 ≤ α) (hb : α ≤ 1/8) :
    Exact α (7/2-11/3*α) := by
  have hp : 0 < α := by linarith
  apply squeeze_exact hp
  · have h := line_lower hp (k := 3) (by decide)
    norm_num [line] at h
    linarith
  · have h := segment (x := 3/40) (y := 1/8) (by norm_num) (by norm_num)
      ha hb upper3 upper2
    linarith

theorem facet4 (ha : 1/20 ≤ α) (hb : α ≤ 3/40) :
    Exact α (18/5-5*α) := by
  have hp : 0 < α := by linarith
  apply squeeze_exact hp
  · have h := line_lower hp (k := 4) (by decide)
    norm_num [line] at h
    linarith
  · have h := segment (x := 1/20) (y := 3/40) (by norm_num) (by norm_num)
      ha hb upper4 upper3
    linarith

theorem facet5 (ha : 1694/42211 ≤ α) (hb : α ≤ 1/20) :
    Exact α (11/3-19/3*α) := by
  have hp : 0 < α := by linarith
  apply squeeze_exact hp
  · have h := line_lower hp (k := 5) (by decide)
    norm_num [line] at h
    linarith
  · have h := segment (x := 1694/42211) (y := 1/20) (by norm_num) (by norm_num)
      ha hb upper5 upper4
    linarith

theorem facet6 (ha : 451205/11380207 ≤ α) (hb : α ≤ 1694/42211) :
    Exact α (880429/239193-1599311/239193*α) := by
  have hp : 0 < α := by linarith
  apply squeeze_exact hp
  · exact Shift.lower6 hp
  · have h := segment (x := 451205/11380207) (y := 1694/42211) (by norm_num) (by norm_num)
      ha hb upper6 upper5
    linarith

theorem facet7 (ha : 6075017/153609736 ≤ α) (hb : α ≤ 451205/11380207) :
    Exact α (2088931/567387-3805697/567387*α) := by
  have hp : 0 < α := by linarith
  apply squeeze_exact hp
  · exact Shift.lower7 hp
  · have h := segment (x := 6075017/153609736) (y := 451205/11380207) (by norm_num) (by norm_num)
      ha hb upper7 upper6
    linarith

def table (α : ℝ) :=
  if 1/4 ≤ α then 3-α else
  if 1/8 ≤ α then 10/3-7/3*α else
  if 3/40 ≤ α then 7/2-11/3*α else
  if 1/20 ≤ α then 18/5-5*α else
  if 1694/42211 ≤ α then 11/3-19/3*α else
  if 451205/11380207 ≤ α then 880429/239193-1599311/239193*α else
  2088931/567387-3805697/567387*α

theorem seven (ha : 6075017/153609736 ≤ α) (hb : α ≤ 1) : Exact α (table α) := by
  unfold table
  split
  · exact facet1 (by assumption) (by linarith)
  split
  · exact facet2 (by assumption) (by linarith)
  split
  · exact facet3 (by assumption) (by linarith)
  split
  · exact facet4 (by assumption) (by linarith)
  split
  · exact facet5 (by assumption) (by linarith)
  split
  · exact facet6 (by assumption) (by linarith)
  exact facet7 ha (by linarith)

def extra := {α : ℝ | 0 < α ∧ α ≤ 1 ∧ sSup (lines α) < curve .full α}

theorem clique_exact (ha : 1694/42211 ≤ α) (hb : α ≤ 1) :
    sSup (lines α) = curve .full α := by
  have hp : 0 < α := by linarith
  have hl (k : ℕ) (hk : 0 < k) (h : curve .full α = line k α) :
      sSup (lines α) = curve .full α := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨k,hk,h⟩,?_⟩
    rintro _ ⟨j,hj,rfl⟩
    exact line_lower hp hj
  by_cases h1 : 1/4 ≤ α
  · apply hl 1 (by decide)
    rw [(facet1 h1 (by linarith)).1]
    norm_num [line]
  by_cases h2 : 1/8 ≤ α
  · apply hl 2 (by decide)
    rw [(facet2 h2 (by linarith)).1]
    norm_num [line]
  by_cases h3 : 3/40 ≤ α
  · apply hl 3 (by decide)
    rw [(facet3 h3 (by linarith)).1]
    norm_num [line]
  by_cases h4 : 1/20 ≤ α
  · apply hl 4 (by decide)
    rw [(facet4 h4 (by linarith)).1]
    norm_num [line]
  apply hl 5 (by decide)
  rw [(facet5 ha (by linarith)).1]
  norm_num [line]

theorem extra_left (ha : 451205/11380207 ≤ α) (hb : α < 1694/42211) :
    α ∈ extra := by
  refine ⟨by linarith,by linarith,?_⟩
  rw [line_max (k := 5) (by decide) (by norm_num [knot]; linarith)
    (by norm_num [knot]; linarith), (facet6 ha hb.le).1]
  norm_num [line]
  linarith

theorem alpha_star : sSup extra = 1694/42211 := by
  have ne : extra.Nonempty := ⟨451205/11380207,extra_left le_rfl (by norm_num)⟩
  have up : 1694/42211 ∈ upperBounds extra := by
    rintro α ⟨_,hb,hh⟩
    by_contra! ha
    exact hh.ne (clique_exact ha.le hb)
  refine le_antisymm (csSup_le ne up) ?_
  by_contra! h
  let b := max (sSup extra) (451205/11380207)
  have hb : b < 1694/42211 := max_lt h (by norm_num)
  have hl : 451205/11380207 ≤ b := le_max_right _ _
  have he := extra_left (α := (b+1694/42211)/2) (by linarith) (by linarith)
  have := le_csSup (show BddAbove extra from ⟨_,up⟩) he
  linarith [show sSup extra ≤ b from le_max_left _ _]

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
end
