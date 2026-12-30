import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Entropy

/-! Inverse capacity and fixed-depth profile. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set

def u := Function.invFunOn c (Icc 0 (1/2))
def f (p x : ℝ) := 1-p/u x

theorem c_surj : SurjOn c (Icc 0 (1/2)) (Icc 0 1) := by
  have H := intermediate_value_Icc' (show (0:ℝ) ≤ 1/2 by norm_num) c_cont.continuousOn
  rw [c_zero,c_half] at H
  exact H

lemma u_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : u x ∈ Icc (0:ℝ) (1/2) :=
  c_surj.mapsTo_invFunOn hx

theorem c_u {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : c (u x) = x :=
  c_surj.rightInvOn_invFunOn hx

theorem u_c {p : ℝ} (hp : p ∈ Icc (0:ℝ) (1/2)) : u (c p) = p :=
  c_strict.injOn.leftInvOn_invFunOn hp

@[simp] lemma u_zero : u 0 = 1/2 := by
  simpa only [c_half] using u_c (show (1/2:ℝ) ∈ Icc 0 (1/2) by constructor <;> norm_num)

@[simp] lemma u_one : u 1 = 0 := by
  simpa only [c_zero] using u_c (show (0:ℝ) ∈ Icc 0 (1/2) by constructor <;> norm_num)

theorem u_strict : StrictAntiOn u (Icc 0 1) := by
  intro x hx y hy hxy
  by_contra! h
  have := c_strict.antitoneOn (u_mem hx) (u_mem hy) h
  rw [c_u hx,c_u hy] at this
  exact not_le.mpr hxy this

theorem u_cont : ContinuousOn u (Icc 0 1) := by
  rw [continuousOn_iff_isClosed]
  intro a ha
  refine ⟨c '' (Icc 0 (1/2) ∩ a),((isCompact_Icc.inter_right ha).image c_cont).isClosed,?_⟩
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨⟨u x,⟨u_mem hy,hx⟩,c_u hy⟩,hy⟩
  · rintro ⟨⟨t,⟨ht,ha⟩,rfl⟩,hy⟩
    exact ⟨show u (c t) ∈ a by rwa [u_c ht],hy⟩

theorem c_maps : MapsTo c (Ioo 0 (1/2)) (Ioo 0 1) := by
  intro p hp
  have h₀ := c_strict (Ioo_subset_Icc_self hp) (right_mem_Icc.mpr (by norm_num)) hp.2
  have h₁ := c_strict (left_mem_Icc.mpr (by norm_num)) (Ioo_subset_Icc_self hp) hp.1
  rw [c_zero] at h₁
  rw [c_half] at h₀
  exact ⟨h₀,h₁⟩

theorem u_pos {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : 0 < u x := by
  have h := u_strict (Ico_subset_Icc_self hx) (right_mem_Icc.mpr zero_le_one) hx.2
  rwa [u_one] at h

theorem u_maps : MapsTo u (Ioo 0 1) (Ioo 0 (1/2)) := by
  intro x hx
  have h := u_strict (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hx) hx.1
  rw [u_zero] at h
  exact ⟨u_pos ⟨hx.1.le,hx.2⟩,h⟩

def slope (t : ℝ) := (log (1-t) - log t)/log 2

theorem slope_pos {p : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) : 0 < slope p :=
  div_pos (sub_pos.mpr (log_lt_log hp.1 (by linarith [hp.2]))) ln2

theorem c_der {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt c (-slope t) t :=
  ((hasDerivAt_binEntropy ht.1.ne' ht.2.ne).div_const (log 2)).const_sub 1

theorem u_der {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt u (-slope (u x))⁻¹ x := by
  have hu := u_maps hx
  have hn := Icc_mem_nhds hx.1 hx.2
  apply HasDerivAt.of_local_left_inverse (f := c) (u_cont.continuousAt hn)
  · exact c_der ⟨hu.1,by linarith [hu.2]⟩
  · exact neg_ne_zero.mpr (slope_pos hu).ne'
  · filter_upwards [hn] with t ht using c_u ht

theorem f_cont {p : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    ContinuousOn (f p) (Icc 0 (c p)) := by
  have hc := c_maps hp
  apply continuousOn_const.sub
  apply continuousOn_const.div (u_cont.mono (Icc_subset_Icc le_rfl hc.2.le))
  exact fun x hx => (u_pos ⟨hx.1,hx.2.trans_lt hc.2⟩).ne'

theorem f_strict {p : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    StrictAntiOn (f p) (Icc 0 (c p)) := by
  intro x hx y hy hxy
  have hc := c_maps hp
  have hi := Icc_subset_Icc (le_refl (0:ℝ)) hc.2.le
  exact sub_lt_sub_left (div_lt_div_of_pos_left hp.1 (u_pos ⟨hy.1,hy.2.trans_lt hc.2⟩)
    (u_strict (hi hx) (hi hy) hxy)) 1

lemma f_zero (p : ℝ) : f p 0 = 1-2*p := by rw [f,u_zero]; ring
lemma f_end {p : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) : f p (c p) = 0 := by
  rw [f,u_c (Ioo_subset_Icc_self hp),div_self hp.1.ne',sub_self]

open Lean in
run_cmd do
  for n in #[``u, ``f, ``c_surj, ``u_mem, ``c_u, ``u_c, ``u_zero, ``u_one, ``u_strict, ``u_cont,
      ``c_maps, ``u_pos, ``u_maps, ``slope, ``slope_pos, ``c_der, ``u_der, ``f_cont,
      ``f_strict, ``f_zero, ``f_end] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
