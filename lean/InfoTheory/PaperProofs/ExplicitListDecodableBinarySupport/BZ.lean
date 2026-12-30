import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Parabola
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Blokh–Zyablov integral in the entropy coordinate and its derivative. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set MeasureTheory

def reciprocal (x : ℝ) := 1/u x
def cost (a : ℝ) := ∫ x in (0:ℝ)..a, reciprocal x

variable {a p t : ℝ}

lemma reciprocal_cont : ContinuousOn reciprocal (Ico 0 1) :=
  continuousOn_const.div (u_cont.mono Ico_subset_Icc_self) (fun _ hx => (u_pos hx).ne')

lemma cost_der (ha : a ∈ Ioo (0:ℝ) 1) : HasDerivAt cost (reciprocal a) a := by
  have hi : Icc 0 a ⊆ Ico (0:ℝ) 1 := fun _ hx => ⟨hx.1,hx.2.trans_lt ha.2⟩
  have hc := reciprocal_cont.mono Ioo_subset_Ico_self
  exact intervalIntegral.integral_hasDerivAt_right
    ((reciprocal_cont.mono hi).intervalIntegrable_of_Icc ha.1.le)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo a ha) (hc.continuousAt (isOpen_Ioo.mem_nhds ha))

theorem BZ_eq (hp : p ∈ Ioo (0:ℝ) (1/2)) : BZ p = c p - p*cost (c p) := by
  have ha := c_maps hp
  have hi : Icc 0 (c p) ⊆ Ico (0:ℝ) 1 := fun _ hx => ⟨hx.1,hx.2.trans_lt ha.2⟩
  have hr : IntervalIntegrable reciprocal volume 0 (c p) :=
    (reciprocal_cont.mono hi).intervalIntegrable_of_Icc ha.1.le
  unfold BZ
  have he : f p = fun x => 1-p*reciprocal x := by ext x;rw [f,reciprocal,mul_one_div]
  rw [he,intervalIntegral.integral_sub intervalIntegrable_const (hr.const_mul p),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,sub_zero,smul_eq_mul,mul_one]
  rfl

theorem BZ_der (hp : p ∈ Ioo (0:ℝ) (1/2)) : HasDerivAt BZ (-cost (c p)) p := by
  have hd := c_der (show p ∈ Ioo (0:ℝ) 1 from ⟨hp.1,by linarith [hp.2]⟩)
  have h := hd.sub ((hasDerivAt_id' p).mul ((cost_der (c_maps hp)).comp p hd))
  simp only [Pi.div_apply,Function.comp_apply,reciprocal,u_c (Ioo_subset_Icc_self hp)] at h
  have he : -slope p - (1*cost (c p)+p*(1/p * -slope p)) = -cost (c p) := by
    field_simp [hp.1.ne']
    ring
  rw [he] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hp] with x hx using BZ_eq hx

lemma cost_pos (ha : a ∈ Ioo (0:ℝ) 1) : 0 < cost a := by
  have hi : Icc 0 a ⊆ Ico (0:ℝ) 1 := fun _ hx => ⟨hx.1,hx.2.trans_lt ha.2⟩
  have hc := reciprocal_cont.mono hi
  have hn (x) (hx : x ∈ Icc 0 a) : 0 < reciprocal x := one_div_pos.mpr (u_pos (hi hx))
  simpa only [cost,intervalIntegral.integral_zero] using
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ha.1
      (continuousOn_const (c:=(0:ℝ))) hc (fun x hx => (hn x (Ioc_subset_Icc_self hx)).le)
        ⟨a,right_mem_Icc.mpr ha.1.le,hn _ (right_mem_Icc.mpr ha.1.le)⟩

theorem BZ_strict : StrictAntiOn BZ (Ioo 0 (1/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact fun x hx => (BZ_der hx).continuousAt.continuousWithinAt
  rw [isOpen_Ioo.interior_eq]
  intro x hx
  rw [(BZ_der hx).deriv]
  exact neg_neg_of_pos (cost_pos (c_maps hx))

lemma slope_cont (hp : p ∈ Ioo (0:ℝ) (1/2)) : ContinuousOn slope (Icc p (1/2)) := by
  have ht : ∀ t ∈ Icc p (1/2), t ≠ 0 := fun _ h => (hp.1.trans_le h.1).ne'
  have hu : ∀ t ∈ Icc p (1/2), 1-t ≠ 0 := fun _ h => by linarith [h.2]
  exact (((continuousOn_const.sub continuousOn_id).log hu).sub
    (continuousOn_id.log ht)).div_const _

lemma c_substitution (hp : p ∈ Ioo (0:ℝ) (1/2)) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 (c p))) :
    (∫ x in (0:ℝ)..c p, g x) = ∫ t in p..(1/2), g (c t)*slope t := by
  have hp' := Ioo_subset_Icc_self hp
  have hd (t) (ht : t ∈ uIcc p (1/2)) : HasDerivAt c (-slope t) t := by
    rw [uIcc_of_le hp.2.le] at ht
    exact c_der ⟨hp.1.trans_le ht.1,by linarith [ht.2]⟩
  have hn : ContinuousOn (fun t => -slope t) (uIcc p (1/2)) := by
    rw [uIcc_of_le hp.2.le]
    exact (slope_cont hp).neg
  have hm : c '' uIcc p (1/2) ⊆ Icc 0 (c p) := by
    rw [uIcc_of_le hp.2.le]
    rintro _ ⟨x,hx,rfl⟩
    have ht : x ∈ Icc (0:ℝ) (1/2) := ⟨hp'.1.trans hx.1,hx.2⟩
    exact ⟨c_half ▸ c_strict.antitoneOn ht (right_mem_Icc.mpr (by norm_num)) hx.2,
       c_strict.antitoneOn hp' ht hx.1⟩
  have he := intervalIntegral.integral_comp_mul_deriv' hd hn (hg.mono hm)
  simp only [Function.comp_apply,mul_neg,intervalIntegral.integral_neg,c_half] at he
  rw [intervalIntegral.integral_symm,← he,neg_neg]

theorem BZ_substitution (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    BZ p = ∫ t in p..(1/2), (1-p/t)*slope t := by
  rw [BZ,c_substitution hp (f_cont hp)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hp.2.le]
  intro x hx
  simp only [f,u_c (show x ∈ Icc (0:ℝ) (1/2) from ⟨hp.1.le.trans hx.1,hx.2⟩)]

open Lean in
run_cmd do
  for n in #[``reciprocal, ``cost, ``reciprocal_cont, ``cost_der, ``BZ_eq,
      ``BZ_der, ``cost_pos, ``BZ_strict, ``slope_cont, ``c_substitution,
      ``BZ_substitution] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
