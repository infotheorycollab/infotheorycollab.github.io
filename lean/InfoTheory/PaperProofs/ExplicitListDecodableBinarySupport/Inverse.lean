import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.LevelBounds

/-! Inverting the multipass radius. The strict gap below capacity requires
attainment at an interior crossing, not merely the pointwise upper bound. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set MeasureTheory

def RP (p : ℝ) := sSup {r | r ∈ Ioo (0:ℝ) 1 ∧ p < P r}

variable {p r x : ℝ}

theorem P_crossing (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    ∃ r ∈ Ioo (0:ℝ) (c p), P r = p := by
  obtain ⟨t,hpt,ht⟩ := exists_between hp.2
  have h₀ := hp.1.trans hpt
  have ht' : t ∈ Ioo (0:ℝ) (1/2) := ⟨h₀,ht⟩
  have hx := c_maps ht'
  have ha := c_strict (Ioo_subset_Icc_self hp) (Ioo_subset_Icc_self ht') hpt
  let r := c t * (1-p/t)
  have hr : 0 < r := mul_pos hx.1 (sub_pos.mpr ((div_lt_one h₀).mpr hpt))
  have hrt : r < c t := by
    unfold r
    exact mul_lt_of_lt_one_right hx.1 (sub_lt_self _ (div_pos hp.1 h₀))
  have hl := P_slice ⟨hr,hrt.trans hx.2⟩ ⟨hrt,hx.2⟩
  have he : u (c t) * (1-r/c t) = p := by
    rw [u_c (Ioo_subset_Icc_self ht')]
    unfold r
    field_simp [hx.1.ne']
    ring
  rw [he] at hl
  have hu := P_lt (c_maps hp)
  rw [u_c (Ioo_subset_Icc_self hp)] at hu
  have hrc := hrt.trans ha
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc' hrc.le
    (P_cont.mono (Icc_subset_Ioo hr (c_maps hp).2)) ⟨hu.le,hl.le⟩
  exact ⟨s,⟨hr.trans_le hs.1,hs.2.lt_of_ne (by rintro rfl; exact hu.ne hs')⟩,hs'⟩

theorem RP_spec (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    RP p ∈ Ioo (0:ℝ) (c p) ∧ P (RP p) = p := by
  obtain ⟨s,hs,he⟩ := P_crossing hp
  have hu : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1,hs.2.trans (c_maps hp).2⟩
  have ha : {r | r ∈ Ioo (0:ℝ) 1 ∧ p < P r} = Ioo 0 s := by
    ext r
    constructor
    · rintro ⟨hr,h⟩
      refine ⟨hr.1,lt_of_not_ge fun hr' => ?_⟩
      exact h.not_ge ((P_strict.antitoneOn hu hr hr').trans_eq he)
    · intro hr
      have h : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1,hr.2.trans hu.2⟩
      exact ⟨h,he ▸ P_strict h hu hr.2⟩
  rw [RP,ha,csSup_Ioo hs.1]
  exact ⟨hs,he⟩

lemma RP_mem (hp : p ∈ Ioo (0:ℝ) (1/2)) : RP p ∈ Ioo (0:ℝ) 1 :=
  ⟨(RP_spec hp).1.1,(RP_spec hp).1.2.trans (c_maps hp).2⟩

theorem lt_RP (hp : p ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    r < RP p ↔ p < P r := by
  have h := RP_mem hp
  have he := (RP_spec hp).2
  constructor
  · intro ht
    exact he.symm.trans_lt (P_strict hr h ht)
  · exact fun ht => lt_of_not_ge fun hl => ht.not_ge ((P_strict.antitoneOn h hr hl).trans_eq he)

theorem RP_strict : StrictAntiOn RP (Ioo 0 (1/2)) := by
  intro p hp q hq hpq
  rw [lt_RP hp (RP_mem hq),(RP_spec hq).2]
  exact hpq

theorem zyablov_max (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ x ∈ Ioo r 1, IsGreatest ((fun y => u y*(1-r/y)) '' Ioo r 1) (u x*(1-r/x)) ∧
      u x*(1-r/x) < P r := by
  let g (y : ℝ) := u y*(1-r/y)
  have hc : ContinuousOn g (Icc r 1) :=
    (u_cont.mono (Icc_subset_Icc hr.1.le le_rfl)).mul (continuousOn_const.sub
      (continuousOn_const.div continuousOn_id fun _ h => (hr.1.trans_le h.1).ne'))
  obtain ⟨x,hx,hh⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr.2.le) hc
  obtain ⟨y,hy,hy'⟩ := exists_between hr.2
  have hy₀ := hr.1.trans hy
  have h₀ : 0 < g y :=
    mul_pos (u_pos ⟨hy₀.le,hy'⟩) (sub_pos.mpr ((div_lt_one hy₀).mpr hy))
  have h₁ := h₀.trans_le (hh (show y ∈ Icc r 1 from ⟨hy.le,hy'.le⟩))
  have hi : x ∈ Ioo r 1 := by
    refine ⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩
    · intro e
      rw [← e] at h₁
      simp [g,hr.1.ne'] at h₁
    · intro e
      rw [e] at h₁
      simp [g] at h₁
  refine ⟨x,hi,⟨⟨x,hi,rfl⟩,?_⟩,P_slice hr hi⟩
  rintro _ ⟨t,ht,rfl⟩
  exact hh (Ioo_subset_Icc_self ht)

open Lean in
run_cmd do
  for n in #[``RP, ``P_crossing, ``RP_spec, ``RP_mem, ``lt_RP,
      ``RP_strict, ``zyablov_max] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
