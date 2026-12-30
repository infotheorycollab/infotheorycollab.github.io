import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Depth

/-! Rational parameter selection for fixed-depth recovery. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
open Real Set

structure Step (p : ℝ) where
  b : ℚ
  e : ℚ
  r : ℚ
  t : ℚ
  nonneg : (0:ℝ) ≤ b
  width : (b:ℝ) < e
  stop : (e:ℝ) < c p
  ball : (t:ℝ) ∈ Ioo p (u e)
  rate : (r:ℝ) ∈ Ioo (0:ℝ) (1-p/t)

inductive Chain (p : ℝ) : List (Step p) → ℚ → ℝ → Prop
  | nil : Chain p [] 0 0
  | cons {L b z} (h : Chain p L b z) (D : Step p) (hb : D.b = b) :
      Chain p (D::L) D.e (z+((D.e:ℝ)-D.b)*D.r)

variable {p e b T : ℝ}

lemma ball (hp : p ∈ Ioo (0:ℝ) (1/2)) (he : e ∈ Ioo (0:ℝ) (c p)) (ht : T < f p e) :
    ∃ r t : ℚ, T < (r:ℝ) ∧ (t:ℝ) ∈ Ioo p (u e) ∧ (r:ℝ) ∈ Ioo (0:ℝ) (1-p/t) := by
  have hu := u_maps (show e ∈ Ioo (0:ℝ) 1 from ⟨he.1,he.2.trans (c_maps hp).2⟩)
  have hs := f_strict hp (Ioo_subset_Icc_self he) (right_mem_Icc.mpr (c_maps hp).1.le) he.2
  rw [f_end hp] at hs
  obtain ⟨r,hr,h⟩ := exists_rat_btwn (max_lt ht hs)
  have hr0 := (le_max_right _ _).trans_lt hr
  have hr1 : 0 < 1-(r:ℝ) := by unfold f at h;linarith [div_pos hp.1 hu.1]
  have ha : p/(1-(r:ℝ)) < u e := by
    rw [div_lt_iff₀ hr1,mul_comm]
    exact (div_lt_iff₀ hu.1).mp (show p/u e < 1-(r:ℝ) by unfold f at h;linarith)
  obtain ⟨t,h₁,h₂⟩ := exists_rat_btwn ha
  have hb := (div_lt_iff₀ hr1).mp h₁
  have ht0 := (div_pos hp.1 hr1).trans h₁
  have hh := (div_lt_iff₀ ht0).mpr (show p < (1-(r:ℝ))*t by linarith)
  exact ⟨r,t,(le_max_left _ _).trans_lt hr,⟨by nlinarith,h₂⟩,hr0,by linarith⟩

lemma positive_piece (hp : p ∈ Ioo (0:ℝ) (1/2)) (hb : 0 ≤ b) (he : e ≤ c p)
    (ht : 0 ≤ T) (h : T < (e-b)*f p e) (ho : b ≤ e) :
    ∃ a ∈ Ioc b e, ∃ x r t : ℚ, (x:ℝ) ∈ Ioo a e ∧
      T < ((x:ℝ)-a)*r ∧ (t:ℝ) ∈ Ioo p (u x) ∧ (r:ℝ) ∈ Ioo (0:ℝ) (1-p/t) := by
  have hw := pos_of_mul_pos_right (ht.trans_lt h) (sub_nonneg.mpr ho)
  have hy := pos_of_mul_pos_left (ht.trans_lt h) hw.le
  obtain ⟨v,hv,hv'⟩ := exists_between (show b+T/f p e < e by
    rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ hw];exact h)
  have hv0 := lt_of_le_of_lt (le_add_of_nonneg_right (div_nonneg ht hw.le)) hv
  obtain ⟨x,hx,hx'⟩ := exists_rat_btwn hv'
  let a := b+(x-v)
  have ha : b < a := lt_add_of_pos_right _ (sub_pos.mpr hx)
  have ha' : a < x := by unfold a;linarith
  have hf : T/((x:ℝ)-a) < f p x := by
    refine lt_of_lt_of_le ?_ (f_strict hp |>.antitoneOn
      ⟨hb.trans (hv0.le.trans hx.le),hx'.le.trans he⟩ ⟨hb.trans ho,he⟩ hx'.le)
    rw [div_lt_iff₀ (sub_pos.mpr ha'),mul_comm]
    have hh := (div_lt_iff₀ hw).mp (show T/f p e < v-b by linarith)
    unfold a;linarith
  obtain ⟨r,t,hr,h₁,h₂⟩ := ball hp ⟨hb.trans_lt (hv0.trans hx),hx'.trans_le he⟩ hf
  exact ⟨a,⟨ha,ha'.le.trans hx'.le⟩,x,r,t,⟨ha',hx'⟩,
    (by rw [mul_comm];exact (div_lt_iff₀ (sub_pos.mpr ha')).mp hr),h₁,h₂⟩

open Lean in
run_cmd do
  for n in #[``Step, ``Chain, ``ball, ``positive_piece] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
end
