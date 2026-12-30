import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Radius

/-! Evaluation of a level integral. A primitive in the threshold variable
avoids differentiating the inverse at either endpoint. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set MeasureTheory

def kernel (b x : ℝ) := u (b+x)/x^2
def area (b R z : ℝ) := ∫ x in R..z, kernel b x
def potential (b R t : ℝ) :=
  t * (1-R/(c t-b)) - R * area b R (c t-b)

variable {b e R x z : ℝ}

lemma kernel_cont (hb : 0 ≤ b) : ContinuousOn (kernel b) (Ioc 0 (1-b)) := by
  have hm : MapsTo (fun x => b+x) (Ioc 0 (1-b)) (Icc 0 1) := by
    intro x hx
    change b+x ∈ Icc (0:ℝ) 1
    constructor <;> linarith [hx.1,hx.2]
  exact (u_cont.comp (continuousOn_const.add continuousOn_id) hm).div
    (continuousOn_id.pow 2) (fun _ hx => pow_ne_zero _ hx.1.ne')

lemma kernel_int (hb : 0 ≤ b) (hr : 0 < R) (hz : z ≤ 1-b) (h : R ≤ z) :
    IntervalIntegrable (kernel b) volume R z :=
  ((kernel_cont hb).mono (fun _ hx => ⟨hr.trans_le hx.1,hx.2.trans hz⟩ :
    Icc R z ⊆ Ioc 0 (1-b))).intervalIntegrable_of_Icc h

lemma area_cont (hb : 0 ≤ b) (hr : 0 < R) (hz : z ≤ 1-b) (h : R ≤ z) :
    ContinuousOn (area b R) (Icc R z) := by
  have ht := intervalIntegral.continuousOn_primitive_interval'
    (kernel_int hb hr hz h) left_mem_uIcc
  rw [uIcc_of_le h] at ht
  exact ht

lemma area_der (hb : 0 ≤ b) (hr : 0 < R) (hx : x ∈ Ioo R (1-b)) :
    HasDerivAt (area b R) (kernel b x) x := by
  have hc := (kernel_cont hb).mono Ioo_subset_Ioc_self
  have hx' : x ∈ Ioo 0 (1-b) := ⟨hr.trans hx.1,hx.2⟩
  exact intervalIntegral.integral_hasDerivAt_right (kernel_int hb hr hx.2.le hx.1.le)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx')
    (hc.continuousAt (isOpen_Ioo.mem_nhds hx'))

lemma potential_der (hb : 0 ≤ b) (hr : 0 < R) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) (1/2))
    (hc : b+R < c t) :
    HasDerivAt (potential b R) (1-R/(c t-b)) t := by
  have hu := c_maps ht
  have hx : c t-b ∈ Ioo R (1-b) := ⟨by linarith,by linarith [hu.2]⟩
  have hn := (hr.trans hx.1).ne'
  have hd := (c_der (show t ∈ Ioo (0:ℝ) 1 from ⟨ht.1,by linarith [ht.2]⟩)).sub_const b
  have hs := (area_der hb hr hx).comp t hd
  convert (((hasDerivAt_id' t).mul (((hasDerivAt_const t R).div hd hn).const_sub 1)).sub
    (hs.const_mul R)) using 1
  · rfl
  simp only [Pi.div_apply]
  rw [kernel,show b+(c t-b) = c t by ring,u_c (Ioo_subset_Icc_self ht)]
  ring

open Lean in
run_cmd do
  for n in #[``kernel, ``area, ``potential, ``kernel_cont, ``kernel_int,
      ``area_cont, ``area_der, ``potential_der] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
