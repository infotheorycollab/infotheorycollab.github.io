module
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Columns

/-! Exact arcs, envelopes and first breakpoints, including even inheritance. -/
@[expose] public section
noncomputable section

/-! ## Arcs -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.LP
open Finset
open scoped Classical
open InfoTheory.PaperProofs.SymbolPairFCC (bit lag lag_nonneg shift_sum)
variable {q : ℕ} [NeZero q]

variable {d : Mode} {x y b m α : ℝ}

theorem on_interval (hq : 2 ≤ q) (hx : 0 < x) (hxy : x < y)
    (hl : curve q d x ≤ b-m*x) (hr : curve q d y ≤ b-m*y)
    (ha : x ≤ α) (ha' : α ≤ y) (hc : b-m*α ≤ curve q d α) :
    curve q d α = b-m*α := le_antisymm (between hq hx hxy hl hr ha ha') hc

theorem wt_7_3_8 : curve 7 .wt (3/8) ≤ 3/4 := by
  have h := ray_bound (q := 7) [(12,1,5),(11,2,0),(16,3,0),(3,3,1)] 21 56 6
    (by decide) (by decide) (by decide)
  norm_num [rayCost] at h ⊢
  exact h

theorem wt_7_1_3 : curve 7 .wt (1/3) ≤ 10/13 := by
  have h := ray_bound (q := 7) [(60,1,5),(55,2,0),(66,3,0),(15,3,1),(14,3,5)] 91 273 6
    (by decide) (by decide) (by decide)
  norm_num [rayCost] at h ⊢
  exact h

theorem wt_5_1_2 : curve 5 .wt (1/2) ≤ 1 := by
  have h := coupled_peak (q := 5) (by decide) (by decide)
  norm_num [half] at h
  exact h

theorem wt_7_2_3 : curve 7 .wt (2/3) ≤ 2/3 := by
  have h := coupled_peak (q := 7) (by decide) (by decide)
  norm_num [half] at h
  exact h

theorem sep_5_2_3 : curve 5 .sep (2/3) ≤ 1 := by
  have h := sep_peak (q := 5) (by decide) (by decide)
  norm_num [half] at h
  exact h

theorem sep_7_4_5 : curve 7 .sep (4/5) ≤ 2/3 := by
  have h := sep_peak (q := 7) (by decide) (by decide)
  norm_num [half] at h
  exact h

theorem arc_wt_3_2_11 (hx : 2/11 ≤ α) (hy : α ≤ 1/3) :
    curve 3 .wt α = 12/5-6/5*α := by
  refine on_interval (by decide) (by norm_num) (by norm_num) ?_ ?_ hx hy ?_
  · exact wt_3_2_11.trans (by norm_num)
  · exact wt_3_1_3.trans (by norm_num)
  · apply le_trans _ (lower (by decide : 2 ≤ 3) (by decide : 2 ≤ 4) (by linarith : 0 < α))
    norm_num [L,pairs,spans,splitSize,optimumSum,delta,half]
    linarith

theorem arc_wt_3_1_8 (hx : 1/8 ≤ α) (hy : α ≤ 2/11) :
    curve 3 .wt α = 5/2-7/4*α := by
  refine on_interval (by decide) (by norm_num) (by norm_num) ?_ ?_ hx hy ?_
  · exact wt_3_1_8.trans (by norm_num)
  · exact wt_3_2_11.trans (by norm_num)
  · apply le_trans _ (lower (by decide : 2 ≤ 3) (by decide : 2 ≤ 5) (by linarith : 0 < α))
    norm_num [L,pairs,spans,splitSize,optimumSum,delta,half]
    linarith

theorem arc_wt_5_1_6 (hx : 1/6 ≤ α) (hy : α ≤ 1/2) :
    curve 5 .wt α = 4/3-2/3*α := by
  refine on_interval (by decide) (by norm_num) (by norm_num) ?_ ?_ hx hy ?_
  · exact wt_5_1_6.trans (by norm_num)
  · exact wt_5_1_2.trans (by norm_num)
  · apply le_trans _ (lower (by decide : 2 ≤ 5) (by decide : 2 ≤ 4) (by linarith : 0 < α))
    norm_num [L,pairs,spans,splitSize,optimumSum,delta,half]
    linarith

theorem arc_wt_5_1_8 (hx : 1/8 ≤ α) (hy : α ≤ 1/6) :
    curve 5 .wt α = 10/7-26/21*α := by
  refine on_interval (by decide) (by norm_num) (by norm_num) ?_ ?_ hx hy ?_
  · exact wt_5_1_8.trans (by norm_num)
  · exact wt_5_1_6.trans (by norm_num)
  · apply le_trans _ (lower (by decide : 2 ≤ 5) (by decide : 2 ≤ 6) (by linarith : 0 < α))
    norm_num [L,pairs,spans,splitSize,optimumSum,delta,half]
    linarith

theorem arc_wt_7_3_8 (hx : 3/8 ≤ α) (hy : α ≤ 2/3) :
    curve 7 .wt α = 6/7-2/7*α := by
  refine on_interval (by decide) (by norm_num) (by norm_num) ?_ ?_ hx hy ?_
  · exact wt_7_3_8.trans (by norm_num)
  · exact wt_7_2_3.trans (by norm_num)
  · apply le_trans _ (lower (by decide : 2 ≤ 7) (by decide : 2 ≤ 3) (by linarith : 0 < α))
    norm_num [L,pairs,spans,splitSize,optimumSum,delta,half]
    linarith

theorem arc_wt_7_1_3 (hx : 1/3 ≤ α) (hy : α ≤ 3/8) :
    curve 7 .wt α = 12/13-6/13*α := by
  refine on_interval (by decide) (by norm_num) (by norm_num) ?_ ?_ hx hy ?_
  · exact wt_7_1_3.trans (by norm_num)
  · exact wt_7_3_8.trans (by norm_num)
  · apply le_trans _ (lower (by decide : 2 ≤ 7) (by decide : 2 ≤ 4) (by linarith : 0 < α))
    norm_num [L,pairs,spans,splitSize,optimumSum,delta,half]
    linarith

theorem arc_sep_3_1_5 (hx : 1/5 ≤ α) (hy : α ≤ 2/5) :
    curve 3 .sep α = 12/5-1*α := by
  refine on_interval (by decide) (by norm_num) (by norm_num) ?_ ?_ hx hy ?_
  · exact sep_3_1_5.trans (by norm_num)
  · exact sep_3_2_5.trans (by norm_num)
  · apply le_trans _ (lower_sep (by decide : 2 ≤ 3) (by decide : 2 ≤ 4) (by linarith : 0 < α))
    norm_num [Lsep,pairs,spans,splitSize,optimumSum,delta,half]

theorem arc_sep_3_1_8 (hx : 1/8 ≤ α) (hy : α ≤ 1/5) :
    curve 3 .sep α = 5/2-3/2*α := by
  refine on_interval (by decide) (by norm_num) (by norm_num) ?_ ?_ hx hy ?_
  · exact sep_3_1_8.trans (by norm_num)
  · exact sep_3_1_5.trans (by norm_num)
  · apply le_trans _ (lower_sep (by decide : 2 ≤ 3) (by decide : 2 ≤ 5) (by linarith : 0 < α))
    norm_num [Lsep,pairs,spans,splitSize,optimumSum,delta,half]

theorem arc_sep_3_1_12 (hx : 1/12 ≤ α) (hy : α ≤ 1/8) :
    curve 3 .sep α = 21/8-5/2*α := by
  refine on_interval (by decide) (by norm_num) (by norm_num) ?_ ?_ hx hy ?_
  · exact sep_3_1_12.trans (by norm_num)
  · exact sep_3_1_8.trans (by norm_num)
  · apply le_trans _ (lower_sep (by decide : 2 ≤ 3) (by decide : 2 ≤ 7) (by linarith : 0 < α))
    norm_num [Lsep,pairs,spans,splitSize,optimumSum,delta,half]

theorem arc_sep_3_5609_92541 (hx : 5609/92541 ≤ α) (hy : α ≤ 1/12) :
    curve 3 .sep α = 8/3-3*α := by
  refine on_interval (by decide) (by norm_num) (by norm_num) ?_ ?_ hx hy ?_
  · exact sep_3_5609_92541.trans (by norm_num)
  · exact sep_3_1_12.trans (by norm_num)
  · apply le_trans _ (lower_sep (by decide : 2 ≤ 3) (by decide : 2 ≤ 8) (by linarith : 0 < α))
    norm_num [Lsep,pairs,spans,splitSize,optimumSum,delta,half]

theorem arc_sep_3_29024_478951 (h : SevenPotentials) (hx : 29024/478951 ≤ α) (hy : α ≤ 5609/92541) :
    curve 3 .sep α = 284366/105235-377399/105235*α := by
  refine on_interval (by decide) (by norm_num) (by norm_num) ?_ ?_ hx hy ?_
  · exact sep_3_29024_478951.trans (by norm_num)
  · exact sep_3_5609_92541.trans (by norm_num)
  · exact Priced.bound (by decide) (by linarith) (h.1)

theorem arc_sep_5_3_7 (hx : 3/7 ≤ α) (hy : α ≤ 2/3) :
    curve 5 .sep α = 6/5-3/10*α := by
  refine on_interval (by decide) (by norm_num) (by norm_num) ?_ ?_ hx hy ?_
  · exact sep_5_3_7.trans (by norm_num)
  · exact sep_5_2_3.trans (by norm_num)
  · apply le_trans _ (lower_sep (by decide : 2 ≤ 5) (by decide : 2 ≤ 3) (by linarith : 0 < α))
    norm_num [Lsep,pairs,spans,splitSize,optimumSum,delta,half]

theorem arc_sep_5_6_35 (hx : 6/35 ≤ α) (hy : α ≤ 3/7) :
    curve 5 .sep α = 4/3-11/18*α := by
  refine on_interval (by decide) (by norm_num) (by norm_num) ?_ ?_ hx hy ?_
  · exact sep_5_6_35.trans (by norm_num)
  · exact sep_5_3_7.trans (by norm_num)
  · apply le_trans _ (lower_sep (by decide : 2 ≤ 5) (by decide : 2 ≤ 4) (by linarith : 0 < α))
    norm_num [Lsep,pairs,spans,splitSize,optimumSum,delta,half]

theorem arc_sep_5_702396_7369607 (hx : 702396/7369607 ≤ α) (hy : α ≤ 6/35) :
    curve 5 .sep α = 10/7-7/6*α := by
  refine on_interval (by decide) (by norm_num) (by norm_num) ?_ ?_ hx hy ?_
  · exact sep_5_702396_7369607.trans (by norm_num)
  · exact sep_5_6_35.trans (by norm_num)
  · apply le_trans _ (lower_sep (by decide : 2 ≤ 5) (by decide : 2 ≤ 6) (by linarith : 0 < α))
    norm_num [Lsep,pairs,spans,splitSize,optimumSum,delta,half]

theorem arc_sep_5_2_21 (h : SevenPotentials) (hx : 2/21 ≤ α) (hy : α ≤ 702396/7369607) :
    curve 5 .sep α = 2491642/1697323-5364155/3394646*α := by
  refine on_interval (by decide) (by norm_num) (by norm_num) ?_ ?_ hx hy ?_
  · exact sep_5_2_21.trans (by norm_num)
  · exact sep_5_702396_7369607.trans (by norm_num)
  · exact Priced.bound (by decide) (by linarith) (h.2.1)

theorem arc_sep_7_1_3 (hx : 1/3 ≤ α) (hy : α ≤ 4/5) :
    curve 7 .sep α = 6/7-5/21*α := by
  refine on_interval (by decide) (by norm_num) (by norm_num) ?_ ?_ hx hy ?_
  · exact sep_7_1_3.trans (by norm_num)
  · exact sep_7_4_5.trans (by norm_num)
  · apply le_trans _ (lower_sep (by decide : 2 ≤ 7) (by decide : 2 ≤ 3) (by linarith : 0 < α))
    norm_num [Lsep,pairs,spans,splitSize,optimumSum,delta,half]

theorem arc_sep_7_15_71 (hx : 15/71 ≤ α) (hy : α ≤ 1/3) :
    curve 7 .sep α = 12/13-17/39*α := by
  refine on_interval (by decide) (by norm_num) (by norm_num) ?_ ?_ hx hy ?_
  · exact sep_7_15_71.trans (by norm_num)
  · exact sep_7_1_3.trans (by norm_num)
  · apply le_trans _ (lower_sep (by decide : 2 ≤ 7) (by decide : 2 ≤ 4) (by linarith : 0 < α))
    norm_num [Lsep,pairs,spans,splitSize,optimumSum,delta,half]

theorem arc_sep_7_45_238 (h : SevenPotentials) (hx : 45/238 ≤ α) (hy : α ≤ 75/374) :
    curve 7 .sep α = 33/34-2/3*α := by
  refine on_interval (by decide) (by norm_num) (by norm_num) ?_ ?_ hx hy ?_
  · exact sep_7_45_238.trans (by norm_num)
  · exact sep_7_75_374.trans (by norm_num)
  · exact Priced.bound (by decide) (by linarith) (h.2.2.2.2.2.1)

theorem arc_sep_7_6_35 (h : SevenPotentials) (hx : 6/35 ≤ α) (hy : α ≤ 45/238) :
    curve 7 .sep α = 48/49-5/7*α := by
  refine on_interval (by decide) (by norm_num) (by norm_num) ?_ ?_ hx hy ?_
  · exact sep_7_6_35.trans (by norm_num)
  · exact sep_7_45_238.trans (by norm_num)
  · exact Priced.bound (by decide) (by linarith) (h.2.2.2.2.2.2)

theorem arc_sep_7_1_6 (hx : 1/6 ≤ α) (hy : α ≤ 6/35) :
    curve 7 .sep α = 1-5/6*α := by
  refine on_interval (by decide) (by norm_num) (by norm_num) ?_ ?_ hx hy ?_
  · exact sep_7_1_6.trans (by norm_num)
  · exact sep_7_6_35.trans (by norm_num)
  · apply le_trans _ (lower_sep (by decide : 2 ≤ 7) (by decide : 2 ≤ 6) (by linarith : 0 < α))
    norm_num [Lsep,pairs,spans,splitSize,optimumSum,delta,half]

theorem extra_five (h : SevenPotentials) :
    93/70+4132/972997 ≤ curve 5 .sep (3/35) :=
  le_trans (by norm_num) (Priced.bound (by decide) (by norm_num) h.2.2.1)

theorem sliver (h : SevenPotentials) (ha : 0 < α) :
    max (46/49-25/49*α) (206/213-415/639*α) ≤ curve 7 .sep α :=
  max_le (Priced.bound (by decide) ha h.2.2.2.1) (Priced.bound (by decide) ha h.2.2.2.2.1)

theorem ternary_thresholds :
    (thresholdSet 3 .wt = Set.Ici (1/3) ∧ sInf (thresholdSet 3 .wt) = 1/3) ∧
    (thresholdSet 3 .sep = Set.Ici (2/5) ∧ sInf (thresholdSet 3 .sep) = 2/5) := by
  constructor
  · refine plateau_spec (by decide) (by norm_num) (by norm_num : (0:ℝ)<6/5)
      (b := 12/5) (by norm_num [half]) ?_ (by simpa [half] using wt_3_1_3)
    intro a ha
    apply le_trans _ (lower (by decide : 2 ≤ 3) (by decide : 2 ≤ 4) ha)
    norm_num [L,pairs,spans,splitSize,optimumSum,delta,half]
    linarith
  · refine plateau_spec (by decide) (by norm_num) (by norm_num : (0:ℝ)<1)
      (b := 12/5) (by norm_num [half]) ?_ (by simpa [half] using sep_3_2_5)
    intro a ha
    apply le_trans _ (lower_sep (by decide : 2 ≤ 3) (by decide : 2 ≤ 4) ha)
    norm_num [Lsep,pairs,spans,splitSize,optimumSum,delta,half]

end InfoTheory.PaperProofs.LeeWeightFCLC.LP

/-! ## Envelope -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.LP
open Finset
open scoped Classical
open InfoTheory.PaperProofs.SymbolPairFCC (bit lag lag_nonneg shift_sum)
variable {q : ℕ} [NeZero q]

/- The admitted Sturmian envelope and its breakaway threshold. -/
def values (q : ℕ) (α : ℝ) :=
  {v : ℝ | ∃ M : ℕ, 2 ≤ M ∧ (M-2:ℝ)*α ≤ 2 ∧ Lsep q M α = v}
def surface (q : ℕ) (α : ℝ) := sSup (values q α)
def breakAt (q : ℕ) [NeZero q] :=
  sSup {α : ℝ | 0 < α ∧ surface q α < curve q .sep α}

variable {M n : ℕ} {α : ℝ}

theorem ceiling (hq : 2 ≤ q) (ha : 0 < α) :
    curve q .sep α ∈ upperBounds (values q α) := by
  rintro _ ⟨M,hm,_,rfl⟩
  exact lower_sep hq hm ha

theorem candidate (hq : 2 ≤ q) (ha : 0 < α) (hM : 2 ≤ M)
    (hm : (M-2:ℝ)*α ≤ 2) : Lsep q M α ≤ surface q α :=
  le_csSup ⟨_,ceiling hq ha⟩ ⟨M,hM,hm,rfl⟩

theorem contact (hq : 2 ≤ q) (ha : 0 < α) (hM : 2 ≤ M)
    (hm : (M-2:ℝ)*α ≤ 2) (hc : curve q .sep α = Lsep q M α) :
    curve q .sep α ≤ surface q α := hc.le.trans (candidate hq ha hM hm)

def rationalLine (q M : ℕ) (x : ℚ) :=
  let v := M*half q%q
  let A := (M:ℚ)^2*(half q*(1-half q/(q:ℚ)))/2-v*((q:ℚ)-v)/(2*q)
  (M:ℚ)*(M-1)/A - (M*(M^2-1:ℚ)/6/A-1/half q)*x

theorem cast_line (q M : ℕ) (x : ℚ) : (rationalLine q M x:ℝ) = Lsep q M x := by
  unfold rationalLine Lsep pairs spans optimumSum delta
  push_cast
  ring

theorem affine_le {b c u v x y : ℝ} (hx : b-u*x ≤ c-v*x) (hy : b-u*y ≤ c-v*y)
    (hl : x ≤ α) (hr : α ≤ y) : b-u*α ≤ c-v*α := by
  rcases le_total v u with h|h
  · linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl)]
  · linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr)]

theorem surface_check (hq : 2 ≤ q) (hM : 2 ≤ M) (x y : ℚ)
    (hx : 0 < x) (hy : (M-2:ℚ)*y ≤ 2) (hn : 2 < (n-2:ℚ)*x)
    (h : ∀ i : Fin n, 2 ≤ i.val →
      rationalLine q i.val x ≤ rationalLine q M x ∧
      rationalLine q i.val y ≤ rationalLine q M y)
    (hl : (x:ℝ) ≤ α) (hr : α ≤ y) : surface q α = Lsep q M α := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hy' : (M-2:ℝ)*y ≤ 2 := by exact_mod_cast hy
  have hn' : 2 < (n-2:ℝ)*x := by exact_mod_cast hn
  have hpos : (2:ℝ) ≤ M := by exact_mod_cast hM
  have ha : 0 < α := hx'.trans_le hl
  have hm : (M-2:ℝ)*α ≤ 2 := le_trans (mul_le_mul_of_nonneg_left hr (by linarith)) hy'
  apply le_antisymm _ (candidate hq ha hM hm)
  apply csSup_le (show (values q α).Nonempty from ⟨_,M,hM,hm,rfl⟩)
  rintro _ ⟨m,hm',ht,rfl⟩
  have hmn : m < n := by
    by_contra! h'
    have he : (n:ℝ) ≤ m := by exact_mod_cast h'
    have hp : (2:ℝ) ≤ m := by exact_mod_cast hm'
    linarith [mul_le_mul_of_nonneg_right he hx'.le,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hl)]
  obtain ⟨h1,h2⟩ := h ⟨m,hmn⟩ hm'
  have hv (z : ℚ) (h : rationalLine q m z ≤ rationalLine q M z) :
      Lsep q m z ≤ Lsep q M z := by rw [← cast_line,← cast_line];exact_mod_cast h
  exact affine_le (hv x h1) (hv y h2) hl hr

theorem break_spec (q : ℕ) [NeZero q] {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hb : ∀ α : ℝ, y ≤ α → curve q .sep α ≤ surface q α)
    (hs : ∀ α : ℝ, x < α → α < y → surface q α < curve q .sep α) :
    breakAt q = y := by
  apply IsLUB.csSup_eq
  constructor
  · exact fun α ha => le_of_not_gt fun h => ha.2.not_ge (hb α h.le)
  · intro z hz
    by_contra! h
    obtain ⟨w,hw,hy⟩ := exists_between (max_lt hxy h)

    have hl := (max_lt_iff.mp hw).1
    exact (max_lt_iff.mp hw).2.not_ge (hz (show w ∈ {α : ℝ | 0 < α ∧ surface q α < curve q .sep α}
      from ⟨hx.trans hl,hs w hl hy⟩))
  obtain ⟨w,h₁,h₂⟩ := exists_between hxy
  exact ⟨w,hx.trans h₁,hs w h₁ h₂⟩

theorem env_3_10 (hl : 29024/478951 ≤ α) (hr : α ≤ 2/33) :
    surface 3 α = 30/11-4*α := by
  have h := surface_check (q := 3) (M := 10) (n := 36) (by decide) (by decide)
    (29024/478951) (2/33) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (α := α)
  push_cast at h
  rw [h hl hr]
  norm_num [Lsep,pairs,spans,optimumSum,half,delta]

theorem env_3_8 (hl : 2/33 ≤ α) (hr : α ≤ 5609/92541) :
    surface 3 α = 8/3-3*α := by
  have h := surface_check (q := 3) (M := 8) (n := 36) (by decide) (by decide)
    (2/33) (5609/92541) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (α := α)
  push_cast at h
  rw [h hl hr]
  norm_num [Lsep,pairs,spans,optimumSum,half,delta]

theorem env_5_6 (hl : 3/35 ≤ α) (hr : α ≤ 702396/7369607) :
    surface 5 α = 10/7-7/6*α := by
  have h := surface_check (q := 5) (M := 6) (n := 36) (by decide) (by decide)
    (3/35) (702396/7369607) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (α := α)
  push_cast at h
  rw [h hl hr]
  norm_num [Lsep,pairs,spans,optimumSum,half,delta]

theorem env_7_6 (hl : 6/35 ≤ α) (hr : α ≤ 6/31) :
    surface 7 α = 1-5/6*α := by
  have h := surface_check (q := 7) (M := 6) (n := 36) (by decide) (by decide)
    (6/35) (6/31) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (α := α)
  push_cast at h
  rw [h hl hr]
  norm_num [Lsep,pairs,spans,optimumSum,half,delta]

theorem env_7_4 (hl : 6/31 ≤ α) (hr : α ≤ 15/71) :
    surface 7 α = 12/13-17/39*α := by
  have h := surface_check (q := 7) (M := 4) (n := 36) (by decide) (by decide)
    (6/31) (15/71) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (α := α)
  push_cast at h
  rw [h hl hr]
  norm_num [Lsep,pairs,spans,optimumSum,half,delta]

end InfoTheory.PaperProofs.LeeWeightFCLC.LP

/-! ## Breaks -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.LP
open Finset
open scoped Classical
open InfoTheory.PaperProofs.SymbolPairFCC (bit lag lag_nonneg shift_sum)
variable {q : ℕ} [NeZero q]

variable {α : ℝ}

theorem above_3 (ha : 5609/92541 ≤ α) : curve 3 .sep α ≤ surface 3 α := by
  by_cases h8 : α ≤ 1/12
  · refine contact (by decide) (by linarith) (by decide : 2 ≤ 8) (by norm_num; linarith) ?_
    rw [arc_sep_3_5609_92541 (by linarith) h8]
    norm_num [Lsep,pairs,spans,optimumSum,delta,half]
  by_cases h7 : α ≤ 1/8
  · refine contact (by decide) (by linarith) (by decide : 2 ≤ 7) (by norm_num; linarith) ?_
    rw [arc_sep_3_1_12 (by linarith) h7]
    norm_num [Lsep,pairs,spans,optimumSum,delta,half]
  by_cases h5 : α ≤ 1/5
  · refine contact (by decide) (by linarith) (by decide : 2 ≤ 5) (by norm_num; linarith) ?_
    rw [arc_sep_3_1_8 (by linarith) h5]
    norm_num [Lsep,pairs,spans,optimumSum,delta,half]
  by_cases h4 : α ≤ 2/5
  · refine contact (by decide) (by linarith) (by decide : 2 ≤ 4) (by norm_num; linarith) ?_
    rw [arc_sep_3_1_5 (by linarith) h4]
    norm_num [Lsep,pairs,spans,optimumSum,delta,half]
  refine contact (by decide) (by linarith) (by decide : 2 ≤ 2) (by norm_num) ?_
  have h : α ∈ thresholdSet 3 .sep := by
    rw [ternary_thresholds.2.1]
    norm_num [sepThreshold,half];linarith
  rw [h.2]
  norm_num [Lsep,pairs,spans,optimumSum,delta,half]

theorem above_5 (ha : 702396/7369607 ≤ α) : curve 5 .sep α ≤ surface 5 α := by
  by_cases h6 : α ≤ 6/35
  · refine contact (by decide) (by linarith) (by decide : 2 ≤ 6) (by norm_num; linarith) ?_
    rw [arc_sep_5_702396_7369607 (by linarith) h6]
    norm_num [Lsep,pairs,spans,optimumSum,delta,half]
  by_cases h4 : α ≤ 3/7
  · refine contact (by decide) (by linarith) (by decide : 2 ≤ 4) (by norm_num; linarith) ?_
    rw [arc_sep_5_6_35 (by linarith) h4]
    norm_num [Lsep,pairs,spans,optimumSum,delta,half]
  by_cases h3 : α ≤ 2/3
  · refine contact (by decide) (by linarith) (by decide : 2 ≤ 3) (by norm_num; linarith) ?_
    rw [arc_sep_5_3_7 (by linarith) h3]
    norm_num [Lsep,pairs,spans,optimumSum,delta,half]
  refine contact (by decide) (by linarith) (by decide : 2 ≤ 2) (by norm_num) ?_
  have h : α ∈ thresholdSet 5 .sep := by
    rw [(odd_thresholds (by decide : 5 ≤ 5) (by decide)).2.2.2.2.1]
    norm_num [sepThreshold,half];linarith
  rw [h.2]
  norm_num [Lsep,pairs,spans,optimumSum,delta,half]

theorem above_7 (ha : 15/71 ≤ α) : curve 7 .sep α ≤ surface 7 α := by
  by_cases h4 : α ≤ 1/3
  · refine contact (by decide) (by linarith) (by decide : 2 ≤ 4) (by norm_num; linarith) ?_
    rw [arc_sep_7_15_71 (by linarith) h4]
    norm_num [Lsep,pairs,spans,optimumSum,delta,half]
  by_cases h3 : α ≤ 4/5
  · refine contact (by decide) (by linarith) (by decide : 2 ≤ 3) (by norm_num; linarith) ?_
    rw [arc_sep_7_1_3 (by linarith) h3]
    norm_num [Lsep,pairs,spans,optimumSum,delta,half]
  refine contact (by decide) (by linarith) (by decide : 2 ≤ 2) (by norm_num) ?_
  have h : α ∈ thresholdSet 7 .sep := by
    rw [(odd_thresholds (by decide : 5 ≤ 7) (by decide)).2.2.2.2.1]
    norm_num [sepThreshold,half];linarith
  rw [h.2]
  norm_num [Lsep,pairs,spans,optimumSum,delta,half]

theorem bridge_3 (h : SevenPotentials) (hl : 29024/478951 < α) (hr : α < 5609/92541) :
    surface 3 α < curve 3 .sep α ∧ curve 3 .sep α - surface 3 α ≤ 2/694551 := by
  rw [arc_sep_3_29024_478951 h hl.le hr.le]
  rcases le_total α (2/33) with hx|hx
  · rw [env_3_10 hl.le hx]; constructor <;> linarith
  · rw [env_3_8 hx hr.le]; constructor <;> linarith

theorem bridge_5 (h : SevenPotentials) (hl : 2/21 ≤ α) (hr : α < 702396/7369607) :
    surface 5 α < curve 5 .sep α := by
  rw [arc_sep_5_2_21 h hl hr.le,env_5_6 (by linarith) hr.le]
  linarith

theorem bridge_7 (h : SevenPotentials) (hl : 6/35 < α) (hr : α < 15/71) :
    surface 7 α < curve 7 .sep α ∧ curve 7 .sep α - surface 7 α ≤ 3/1054 := by
  by_cases h₁ : α ≤ 45/238
  · rw [arc_sep_7_6_35 h hl.le h₁,env_7_6 hl.le (by linarith)]
    constructor <;> linarith
  by_cases h₂ : α ≤ 75/374
  · rw [arc_sep_7_45_238 h (by linarith) h₂]
    rcases le_total α (6/31) with hx|hx
    · rw [env_7_6 hl.le hx];constructor <;> linarith
    · rw [env_7_4 hx hr.le];constructor <;> linarith
  rw [env_7_4 (by linarith) hr.le]
  constructor
  · apply lt_of_lt_of_le _ (sliver h (by linarith))
    exact lt_max_of_lt_left (by linarith)
  · rw [sub_le_iff_le_add]
    apply le_trans _ (show (12/13+3/1054:ℝ) - 17/39*α ≤ _ by linarith)
    apply between (by decide) (by norm_num : (0:ℝ)<75/374)
      (by norm_num : (75:ℝ)/374<15/71) _ _ (by linarith) hr.le
    · exact sep_7_75_374.trans (by norm_num)
    · exact sep_7_15_71.trans (by norm_num)

theorem breakaways (h : SevenPotentials) :
    breakAt 3 = 5609/92541 ∧ breakAt 5 = 702396/7369607 ∧ breakAt 7 = 15/71 :=
  ⟨break_spec 3 (by norm_num : (0:ℝ)<29024/478951) (by norm_num)
    (fun _ => above_3) (fun _ hl hr => (bridge_3 h hl hr).1),
   break_spec 5 (by norm_num : (0:ℝ)<2/21) (by norm_num)
    (fun _ => above_5) (fun _ hl hr => bridge_5 h hl.le hr),
   break_spec 7 (by norm_num : (0:ℝ)<6/35) (by norm_num)
    (fun _ => above_7) (fun _ hl hr => (bridge_7 h hl hr).1)⟩

theorem excesses (h : SevenPotentials) :
    curve 3 .sep (2/33) - surface 3 (2/33) = 2/694551 ∧
    curve 5 .sep (2/21) - surface 5 (2/21) = 3172/106931349 ∧
    4132/972997 ≤ curve 5 .sep (3/35) - surface 5 (3/35) ∧
    curve 7 .sep (6/31) - surface 7 (6/31) = 3/1054 := by
  rw [arc_sep_3_29024_478951 h (by norm_num) (by norm_num),
    env_3_10 (by norm_num) le_rfl,
    arc_sep_5_2_21 h le_rfl (by norm_num),env_5_6 (by norm_num) (by norm_num),
    env_5_6 le_rfl (by norm_num),arc_sep_7_45_238 h (by norm_num) (by norm_num),
    env_7_4 le_rfl (by norm_num)]
  norm_num
  linarith [extra_five h]

theorem rejoins (h : SevenPotentials) :
    curve 3 .sep (29024/478951) = Lsep 3 10 (29024/478951) ∧
    curve 7 .sep (6/35) = Lsep 7 6 (6/35) := by
  rw [arc_sep_3_29024_478951 h le_rfl (by norm_num),arc_sep_7_6_35 h le_rfl (by norm_num)]
  norm_num [Lsep,pairs,spans,optimumSum,delta,half]

def gap3 (α : ℝ) := curve 3 .sep α - curve 3 .wt α

theorem ternary_shape :
    (∀ α : ℝ, 1/8 ≤ α → α ≤ 2/11 → gap3 α = α/4) ∧
    (∀ α : ℝ, 2/11 ≤ α → α ≤ 1/5 → gap3 α = 1/10-3/10*α) ∧
    (∀ α : ℝ, 1/5 ≤ α → α ≤ 1/3 → gap3 α = α/5) ∧
    (∀ α : ℝ, 1/3 ≤ α → α ≤ 2/5 → gap3 α = 2/5-α) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro a hl hr <;> unfold gap3
  · rw [arc_sep_3_1_8 hl (by linarith),arc_wt_3_1_8 hl hr];ring
  · rw [arc_sep_3_1_8 (by linarith) hr,arc_wt_3_2_11 hl (by linarith)];ring
  · rw [arc_sep_3_1_5 hl (by linarith),arc_wt_3_2_11 (by linarith) hr];ring
  · have hx : a ∈ thresholdSet 3 .wt := by rw [ternary_thresholds.1.1];exact hl
    rw [arc_sep_3_1_5 (by linarith) hr,hx.2];norm_num [half];ring

theorem ternary_extrema :
    gap3 (2/11) = 1/22 ∧ gap3 (1/5) = 1/25 ∧ gap3 (1/3) = 1/15 := by
  rw [ternary_shape.1 _ (by norm_num) le_rfl,ternary_shape.2.1 _ (by norm_num) le_rfl,
    ternary_shape.2.2.1 _ (by norm_num) le_rfl];norm_num

end InfoTheory.PaperProofs.LeeWeightFCLC.LP

/-! ## Binary -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.LP
open Finset
open scoped Classical
open InfoTheory.PaperProofs.SymbolPairFCC (bit lag lag_nonneg shift_sum)
variable {q : ℕ} [NeZero q]

variable {H K : ℕ} {a b x y : ℝ}

def shifted (w : Windows 2 K) (i j : ℕ) (a b : Bool) :=
  disagreement (w ⟨min i K, by omega⟩ a) (w ⟨min (i+j) K, by omega⟩ b)

theorem shifted_price {m : Flow 2 K} (hm : FeasibleLP x m)
    {i j : ℕ} (hj : 1 ≤ j) (hk : i+j ≤ K) (u v : Bool) :
    2-x*lag j u v ≤ value m (fun w => shifted w i j u v) := by
  induction i with
  | zero =>
    simp only [shifted,zero_add,Nat.zero_min]
    exact hm.2 j hj (by omega) u v
  | succ i ih =>
    let f (w : Fin K → Letter 2) := disagreement (w ⟨i,by omega⟩ u) (w ⟨i+j,by omega⟩ v)
    have he := hm.1.2 f
    simp only [Function.comp_def,f,src,dst,Fin.castSucc_mk,Fin.succ_mk] at he
    simp only [shifted,Nat.min_eq_left (show i+j+1 ≤ K by omega),Nat.min_eq_left (show i+1 ≤ K by omega),
      show i+1+j=i+j+1 by omega]
    have hi := ih (by omega)
    simp only [shifted,Nat.min_eq_left (show i+j ≤ K by omega),
      Nat.min_eq_left (show i ≤ K by omega)] at hi
    exact hi.trans_eq he

/-- A finite Bellman potential may couple different endpoints at distinct shifts. -/
def Charged (H : ℕ) (a b : ℝ) :=
  ∃ R : ℕ, ∃ i j : Fin R → ℕ, ∃ u v : Fin R → Bool, ∃ y : Fin R → ℝ,
    ∃ π : (Fin H → Letter 2) → ℝ,
      (∀ r, 1 ≤ j r ∧ i r+j r ≤ H ∧ 0 ≤ y r) ∧
      a = 2*∑ r, y r ∧ b = ∑ r, y r*lag (j r) (u r) (v r) ∧
      ∀ w : Windows 2 H, (∑ r, y r*shifted w (i r) (j r) (u r) (v r)) ≤
        1 + π (src w)-π (dst w)

theorem Charged.bound (h : Charged H a b) (hx : 0 < x) :
    a-b*x ≤ curve 2 .wt x := by
  obtain ⟨R,i,j,u,v,y,π,hr,rfl,rfl,hπ⟩ := h
  let K := H+⌈2/x⌉₊+1
  have hK : H ≤ K := by unfold K;omega
  have hk : 2/x < K := by unfold K; push_cast;linarith [Nat.le_ceil (2/x)]
  rw [curve_eq (by decide) .wt hx hk]
  obtain ⟨m,⟨hm,_⟩,he⟩ := cost_attained (q := 2) (by decide) .wt K hx.le
  let P (z : Fin K → Letter 2) := π (fun j => z ⟨j.val,by omega⟩)
  let f (w : Windows 2 K) (r : Fin R) := shifted w (i r) (j r) (u r) (v r)
  have hu (w : Windows 2 K) :
      m w * (∑ r, y r*f w r) ≤ m w * (1 + P (src w)-P (dst w)) := by
    let z : Windows 2 H := fun j => w ⟨j.val,by omega⟩
    have hh (r : Fin R) : f w r = shifted z (i r) (j r) (u r) (v r) := by
      have := (hr r).2.1
      simp only [f,shifted,Nat.min_eq_left this,
        Nat.min_eq_left (show i r+j r ≤ K by omega),Nat.min_eq_left (show i r ≤ H by omega),
        Nat.min_eq_left (show i r ≤ K by omega)]
      rfl
    simp only [hh]
    exact mul_le_mul_of_nonneg_left (hπ z) (hm.1.1 w)
  have hl (r : Fin R) : y r*(2-x*lag (j r) (u r) (v r)) ≤ y r * value m (fun w => f w r) :=
    mul_le_mul_of_nonneg_left (shifted_price hm (hr r).1 ((hr r).2.1.trans hK) _ _) (hr r).2.2
  have h₁ := sum_le_sum (s := univ) (fun r _ => hl r)
  have h₂ := sum_le_sum (s := univ) (fun w _ => hu w)
  have heq : (∑ r, y r * value m (fun w => f w r)) =
      ∑ w, m w * (∑ r, y r*f w r) := by
    simp only [value,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun w _ => sum_congr rfl (fun r _ => mul_left_comm _ _ _))
  rw [heq] at h₁
  have h₃ := hm.1.2 P
  have h₄ := h₁.trans h₂
  simp only [value,Function.comp_apply,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,
    mul_one] at h₄ h₃ he
  rw [h₃,he] at h₄
  rw [mul_sum,sum_mul]
  linarith only [h₄,show (∑ r, y r*(x*lag (j r) (u r) (v r))) =
    ∑ r, y r*lag (j r) (u r) (v r)*x by apply sum_congr rfl;intros;ring,
    show (∑ r, y r*2) = ∑ r, 2*y r by simp [mul_comm]]

def BinaryKnot (x y : ℝ) :=
  ∃ l : List Column, ∃ A B H : ℕ, 0 < B ∧ 2*B ≤ A*H ∧
    (∀ c ∈ l, c.x=c.y) ∧
    (∀ j : Fin H, 2*B ≤ A*(j.val+1)+score 2 l (j.val+1) false false) ∧
    x=(A:ℝ)/B ∧ y=x+tally l/(B:ℝ)

theorem BinaryKnot.bound (h : BinaryKnot x y) : curve 2 .sep x ≤ y := by
  obtain ⟨l,A,B,H,hB,hH,hd,hp,rfl,rfl⟩ := h
  simpa [half] using sep_check (q := 2) l A B H (by decide) hB hH hd hp
structure BinaryCertificates : Prop where
  sixth : Charged 13 (880429/239193) (1599311/239193)
  seventh : Charged 14 (2088931/567387) (3805697/567387)
  k1 : BinaryKnot (1/4) (11/4)
  k2 : BinaryKnot (1/8) (73/24)
  k3 : BinaryKnot (3/40) (129/40)
  k4 : BinaryKnot (1/20) (67/20)
  k5 : BinaryKnot (1694/42211) (11/3-19/3*(1694/42211))
  k6 : BinaryKnot (451205/11380207) (880429/239193-1599311/239193*(451205/11380207))
  k7 : BinaryKnot (6075017/153609736) (2088931/567387-3805697/567387*(6075017/153609736))

theorem binary_one : curve 2 .sep 1 ≤ 2 := by
  have h := sep_check (q := 2) [⟨1,2,1,1⟩] 2 2 2 (by decide) (by decide)
    (by decide) (by simp) (by decide)
  norm_num [tally,half] at h
  exact h

theorem binary_plateau (d : Mode) (hd : d=.wt ∨ d=.sep) :
    thresholdSet 2 d = Set.Ici 1 ∧ sInf (thresholdSet 2 d) = 1 := by
  apply plateau_spec (by decide) one_pos (m := 1) (b := 3) one_pos (by norm_num [half])
  · intro α ha
    have hh := (lower (q := 2) (M := 3) (by decide) (by decide) ha)
    norm_num [L,pairs,spans,splitSize,optimumSum,delta,half] at hh ⊢
    rcases hd with rfl|rfl
    · linarith
    · linarith [(transfer (q := 2) (by decide) ha).1]
  · norm_num [half]
    rcases hd with rfl|rfl
    · exact (transfer (q := 2) (by decide) one_pos).1.trans binary_one
    · exact binary_one

theorem even_plateau (hq : 2 ≤ q) (he : 2 ∣ q) (d : Mode) (hd : d=.wt ∨ d=.sep) :
    thresholdSet q d = Set.Ici 1 ∧ sInf (thresholdSet q d) = 1 := by
  have hh : 0 < half q := by unfold half;omega
  have hx : thresholdSet q d = thresholdSet 2 d := by
    ext α
    change (0 < α ∧ _ = _) ↔ (0 < α ∧ _ = _)
    apply and_congr_right
    intro ha
    rw [even_curve hq he d ha]
    norm_num [show half 2=1 by decide,div_left_inj₀ (by positivity : (half q:ℝ) ≠ 0)]
  rw [hx]
  exact binary_plateau d hd

theorem gap_two (hq : 2 ≤ q) (α : ℝ) : Lsep q 2 α = L q 2 α := by
  have h : optimumSum q 2 = half q := by
    have h₁ : 2*half q ≤ q := by unfold half;omega
    have h₂ := NeZero.pos q
    have hp : (0:ℝ)<q := by positivity
    rcases h₁.eq_or_lt with he|he
    · rw [even_sum (show 2 ∣ q from ⟨half q,he.symm⟩)]
      norm_num
    · unfold optimumSum delta
      rw [Nat.mod_eq_of_lt he]
      push_cast
      field_simp
      ring
  rw [← sub_eq_zero,gap_identity hq (by decide),h]
  norm_num [splitSize]

theorem binary_arc (x y b m α : ℝ) (hx : 0 < x) (hxy : x < y)
    (hl : curve 2 .sep x ≤ b-m*x) (hu : curve 2 .sep y ≤ b-m*y)
    (hd : b-m*α ≤ curve 2 .wt α) (ha : x ≤ α) (hb : α ≤ y) :
    curve 2 .wt α = b-m*α ∧ curve 2 .sep α = b-m*α := by
  have h₁ := between (q := 2) (by decide) hx hxy hl hu ha hb
  have h₂ := (transfer (q := 2) (by decide) (hx.trans_le ha)).1
  exact ⟨le_antisymm (h₂.trans h₁) hd,le_antisymm h₁ (hd.trans h₂)⟩

variable (cert : BinaryCertificates) {α : ℝ}
include cert

theorem binary1 (hl : 1/4 ≤ α) (hu : α ≤ 1) :
    curve 2 .wt α = 3-1*α ∧ curve 2 .sep α = 3-1*α := by
  refine binary_arc _ _ _ _ _ (by norm_num) (by norm_num) ?_ ?_ ?_ hl hu
  · exact cert.k1.bound.trans (by norm_num)
  · exact binary_one.trans (by norm_num)
  · have hh := lower (q := 2) (M := 3) (by decide) (by decide) (show 0 < α by linarith)
    norm_num [L,pairs,spans,splitSize,optimumSum,delta,half] at hh
    linarith

theorem binary2 (hl : 1/8 ≤ α) (hu : α ≤ 1/4) :
    curve 2 .wt α = 10/3-7/3*α ∧ curve 2 .sep α = 10/3-7/3*α := by
  refine binary_arc _ _ _ _ _ (by norm_num) (by norm_num) ?_ ?_ ?_ hl hu
  · exact cert.k2.bound.trans (by norm_num)
  · exact cert.k1.bound.trans (by norm_num)
  · have hh := lower (q := 2) (M := 5) (by decide) (by decide) (show 0 < α by linarith)
    norm_num [L,pairs,spans,splitSize,optimumSum,delta,half] at hh
    linarith

theorem binary3 (hl : 3/40 ≤ α) (hu : α ≤ 1/8) :
    curve 2 .wt α = 7/2-11/3*α ∧ curve 2 .sep α = 7/2-11/3*α := by
  refine binary_arc _ _ _ _ _ (by norm_num) (by norm_num) ?_ ?_ ?_ hl hu
  · exact cert.k3.bound.trans (by norm_num)
  · exact cert.k2.bound.trans (by norm_num)
  · have hh := lower (q := 2) (M := 7) (by decide) (by decide) (show 0 < α by linarith)
    norm_num [L,pairs,spans,splitSize,optimumSum,delta,half] at hh
    linarith

theorem binary4 (hl : 1/20 ≤ α) (hu : α ≤ 3/40) :
    curve 2 .wt α = 18/5-5*α ∧ curve 2 .sep α = 18/5-5*α := by
  refine binary_arc _ _ _ _ _ (by norm_num) (by norm_num) ?_ ?_ ?_ hl hu
  · exact cert.k4.bound.trans (by norm_num)
  · exact cert.k3.bound.trans (by norm_num)
  · have hh := lower (q := 2) (M := 9) (by decide) (by decide) (show 0 < α by linarith)
    norm_num [L,pairs,spans,splitSize,optimumSum,delta,half] at hh
    linarith

theorem binary5 (hl : 1694/42211 ≤ α) (hu : α ≤ 1/20) :
    curve 2 .wt α = 11/3-19/3*α ∧ curve 2 .sep α = 11/3-19/3*α := by
  refine binary_arc _ _ _ _ _ (by norm_num) (by norm_num) ?_ ?_ ?_ hl hu
  · exact cert.k5.bound.trans (by norm_num)
  · exact cert.k4.bound.trans (by norm_num)
  · have hh := lower (q := 2) (M := 11) (by decide) (by decide) (show 0 < α by linarith)
    norm_num [L,pairs,spans,splitSize,optimumSum,delta,half] at hh
    linarith

theorem binary6 (hl : 451205/11380207 ≤ α) (hu : α ≤ 1694/42211) :
    curve 2 .wt α = 880429/239193-1599311/239193*α ∧ curve 2 .sep α = 880429/239193-1599311/239193*α := by
  refine binary_arc _ _ _ _ _ (by norm_num) (by norm_num) ?_ ?_ ?_ hl hu
  · exact cert.k6.bound.trans (by norm_num)
  · exact cert.k5.bound.trans (by norm_num)
  · exact cert.sixth.bound (by linarith)

theorem binary7 (hl : 6075017/153609736 ≤ α) (hu : α ≤ 451205/11380207) :
    curve 2 .wt α = 2088931/567387-3805697/567387*α ∧ curve 2 .sep α = 2088931/567387-3805697/567387*α := by
  refine binary_arc _ _ _ _ _ (by norm_num) (by norm_num) ?_ ?_ ?_ hl hu
  · exact cert.k7.bound.trans (by norm_num)
  · exact cert.k6.bound.trans (by norm_num)
  · exact cert.seventh.bound (by linarith)

def seven (α : ℝ) :=
  if 1 ≤ α then 2-0*α else
  if 1/4 ≤ α then 3-1*α else
  if 1/8 ≤ α then 10/3-7/3*α else
  if 3/40 ≤ α then 7/2-11/3*α else
  if 1/20 ≤ α then 18/5-5*α else
  if 1694/42211 ≤ α then 11/3-19/3*α else
  if 451205/11380207 ≤ α then 880429/239193-1599311/239193*α else
  2088931/567387-3805697/567387*α

theorem binary_seven (ha : 6075017/153609736 ≤ α) :
    curve 2 .wt α = seven α ∧ curve 2 .sep α = seven α := by
  unfold seven
  split
  · have h (d : Mode) (hd : d=.wt ∨ d=.sep) : curve 2 d α = 2 := by
      have ht : α ∈ thresholdSet 2 d := by rwa [(binary_plateau d hd).1]
      simpa [half] using ht.2
    norm_num [h .wt (Or.inl rfl),h .sep (Or.inr rfl)]
  split
  · exact binary1 cert (by linarith) (by linarith)
  split
  · exact binary2 cert (by linarith) (by linarith)
  split
  · exact binary3 cert (by linarith) (by linarith)
  split
  · exact binary4 cert (by linarith) (by linarith)
  split
  · exact binary5 cert (by linarith) (by linarith)
  split
  · exact binary6 cert (by linarith) (by linarith)
  exact binary7 cert ha (by linarith)

theorem even_seven (hq : 2 ≤ q) (he : 2 ∣ q) (ha : 6075017/153609736 ≤ α) :
    curve q .wt α = seven α / half q ∧ curve q .sep α = seven α / half q := by
  rw [even_curve hq he .wt (by linarith),even_curve hq he .sep (by linarith),
    (binary_seven cert ha).1,(binary_seven cert ha).2]
  exact ⟨rfl,rfl⟩

theorem binary_above (ha : 1694/42211 ≤ α) : curve 2 .sep α ≤ surface 2 α := by
  by_cases h5 : α ≤ 1/20
  · refine contact (by decide) (by linarith) (by decide : 2 ≤ 11) (by norm_num; linarith) ?_
    rw [(binary5 cert (by linarith) h5).2]
    norm_num [Lsep,pairs,spans,optimumSum,delta,half]
  by_cases h4 : α ≤ 3/40
  · refine contact (by decide) (by linarith) (by decide : 2 ≤ 9) (by norm_num; linarith) ?_
    rw [(binary4 cert (by linarith) h4).2]
    norm_num [Lsep,pairs,spans,optimumSum,delta,half]
  by_cases h3 : α ≤ 1/8
  · refine contact (by decide) (by linarith) (by decide : 2 ≤ 7) (by norm_num; linarith) ?_
    rw [(binary3 cert (by linarith) h3).2]
    norm_num [Lsep,pairs,spans,optimumSum,delta,half]
  by_cases h2 : α ≤ 1/4
  · refine contact (by decide) (by linarith) (by decide : 2 ≤ 5) (by norm_num; linarith) ?_
    rw [(binary2 cert (by linarith) h2).2]
    norm_num [Lsep,pairs,spans,optimumSum,delta,half]
  by_cases h1 : α ≤ 1
  · refine contact (by decide) (by linarith) (by decide : 2 ≤ 3) (by norm_num; linarith) ?_
    rw [(binary1 cert (by linarith) h1).2]
    norm_num [Lsep,pairs,spans,optimumSum,delta,half]
  refine contact (by decide) (by linarith) (by decide : 2 ≤ 2) (by norm_num) ?_
  have h : α ∈ thresholdSet 2 .sep := by
    rw [(binary_plateau .sep (Or.inr rfl)).1]
    exact show (1:ℝ) ≤ α by linarith
  rw [h.2]
  norm_num [Lsep,pairs,spans,optimumSum,delta,half]
omit cert in
theorem even_line (hq : 2 ≤ q) (he : 2 ∣ q) (M : ℕ) (α : ℝ) :
    Lsep q M α = Lsep 2 M α / half q := by
  unfold Lsep
  rw [even_sum he,even_sum (q := 2) (by decide)]
  have hp : (half q:ℝ) ≠ 0 := by exact_mod_cast (show half q≠0 by unfold half;omega)
  norm_num [show half 2=1 by decide,div_eq_mul_inv,mul_inv_rev]
  ring

omit cert in
theorem even_surface (hq : 2 ≤ q) (he : 2 ∣ q) (ha : 0 < α) :
    surface q α = surface 2 α / half q := by
  have hh : (0:ℝ) < half q := by exact_mod_cast (show 0 < half q by unfold half;omega)
  apply le_antisymm
  · apply csSup_le (show (values q α).Nonempty from ⟨_,2,le_rfl,by norm_num,rfl⟩)
    rintro _ ⟨M,hM,hm,rfl⟩
    rw [even_line hq he]
    exact div_le_div_of_nonneg_right (candidate (by decide) ha hM hm) hh.le
  rw [div_le_iff₀ hh]
  apply csSup_le (show (values 2 α).Nonempty from ⟨_,2,le_rfl,by norm_num,rfl⟩)
  rintro _ ⟨M,hM,hm,rfl⟩
  have h := candidate hq ha hM hm
  rwa [even_line hq he,div_le_iff₀ hh] at h

set_option maxRecDepth 4096 in
theorem binary_below (hl : 1/25 < α) (hu : α < 1694/42211) :
    surface 2 α < curve 2 .sep α := by
  have h := surface_check (q := 2) (M := 11) (n := 53) (by decide) (by decide)
    (1/25) (1694/42211) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (α := α)
  push_cast at h
  rw [h hl.le hu.le,(binary6 cert (by linarith) hu.le).2]
  norm_num [Lsep,pairs,spans,optimumSum,delta,half]
  linarith

def coupledBreak (q : ℕ) [NeZero q] :=
  sSup {α : ℝ | 0 < α ∧ sSup {v : ℝ | ∃ M : ℕ, 2 ≤ M ∧
    (M-2:ℝ)*α ≤ 2 ∧ L q M α = v} < curve q .wt α}

theorem even_breaks (hq : 2 ≤ q) (he : 2 ∣ q) :
    breakAt q = 1694/42211 ∧ coupledBreak q = 1694/42211 := by
  have h₁ : breakAt 2 = 1694/42211 :=
    break_spec 2 (x := 1/25) (by norm_num) (by norm_num)
      (fun _ => binary_above cert) (fun _ => binary_below cert)
  have h₂ : breakAt q = breakAt 2 := by
    unfold breakAt
    congr 1
    ext α
    apply and_congr_right
    intro ha
    rw [even_curve hq he .sep ha,even_surface hq he ha,
      div_lt_div_iff_of_pos_right (by exact_mod_cast (show 0 < half q by unfold half;omega))]
  refine ⟨h₂.trans h₁,?_⟩
  have h₃ (α : ℝ) : {v : ℝ | ∃ M : ℕ, 2 ≤ M ∧ (M-2:ℝ)*α ≤ 2 ∧ L q M α = v} =
      values q α := by
    ext v
    constructor <;> rintro ⟨M,hm,h,rfl⟩ <;> exact ⟨M,hm,h,by rw [gap_even hq hm he]⟩
  unfold coupledBreak
  simp only [h₃]
  change sSup {α : ℝ | 0 < α ∧ surface q α < curve q .wt α} = 1694/42211
  have hx : (6075017/153609736:ℝ) < 1694/42211 := by norm_num
  have hu : ∀ α ≥ 6075017/153609736, curve q .wt α = curve q .sep α := by
    intro α ha
    exact (even_seven cert hq he ha).1.trans (even_seven cert hq he ha).2.symm
  have hl (α : ℝ) (h : 1/25 < α) (h' : α < 1694/42211) :
      surface q α < curve q .wt α := by
    rw [hu α (by linarith),even_surface hq he (by linarith),
      even_curve hq he .sep (by linarith)]
    exact div_lt_div_of_pos_right (binary_below cert h h')
      (by exact_mod_cast (show 0 < half q by unfold half;omega))
  apply IsLUB.csSup_eq
  constructor
  · rintro α ⟨ha,hα⟩
    by_contra! h
    rw [hu α (by linarith),even_surface hq he ha,even_curve hq he .sep ha] at hα
    exact hα.not_ge (div_le_div_of_nonneg_right (binary_above cert h.le) (by positivity))
  · intro z hz
    by_contra! h
    obtain ⟨w,hw,hy⟩ := exists_between (max_lt (show (1:ℝ)/25<1694/42211 by norm_num) h)
    obtain ⟨hw',hw''⟩ := max_lt_iff.mp hw
    exact hw''.not_ge (hz (show w ∈ {α : ℝ | 0 < α ∧ surface q α < curve q .wt α}
      from ⟨by linarith,hl w hw' hy⟩))
  exact ⟨1/25+1/100000,by norm_num,hl _ (by norm_num) (by norm_num)⟩


end InfoTheory.PaperProofs.LeeWeightFCLC.LP
