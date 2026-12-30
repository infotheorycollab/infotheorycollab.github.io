import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Depth

/-! Integrability at the singular endpoint follows from the sign of the derivative. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set MeasureTheory Filter Topology

def weight (p x : ℝ) := p/(u x ^ 2 * slope (u x))
def density (p x : ℝ) := √(weight p x)
def mass (p b : ℝ) := ∫ t in (0:ℝ)..b, density p t
def primitive (p b : ℝ) := ∫ t in (0:ℝ)..b, f p t
def depthLoss (p : ℝ) := mass p (c p)^2/2

variable {p x : ℝ}

lemma weight_pos (hp : p ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ioc 0 (c p)) :
    0 < weight p x := by
  have hu := u_maps (show x ∈ Ioo (0:ℝ) 1 from ⟨hx.1,hx.2.trans_lt (c_maps hp).2⟩)
  exact div_pos hp.1 (mul_pos (sq_pos_of_pos hu.1) (slope_pos hu))

theorem f_neg_der (hp : p ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ioc 0 (c p)) :
    HasDerivAt (fun y => -f p y) (weight p x) x := by
  have hc : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans_lt (c_maps hp).2⟩
  have hu := (u_maps hc).1
  have hd := ((hasDerivAt_const x p).div (u_der hc) hu.ne').const_sub 1
  convert hd.neg using 1
  · rfl
  · unfold weight
    ring

theorem f_der (hp : p ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ioc 0 (c p)) :
    HasDerivAt (f p) (-weight p x) x := by
  have h : HasDerivAt (-(f p)) (weight p x) x := f_neg_der hp hx
  simpa only [neg_neg] using h.neg

lemma weight_int (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    IntegrableOn (weight p) (Ioc 0 (c p)) :=
  intervalIntegral.integrableOn_deriv_of_nonneg (f_cont hp).neg
    (fun _ hx => f_neg_der hp (Ioo_subset_Ioc_self hx))
    (fun _ hx => (weight_pos hp (Ioo_subset_Ioc_self hx)).le)

theorem density_int (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    IntervalIntegrable (density p) volume 0 (c p) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (c_maps hp).1.le]
  have hi := weight_int hp
  have hc : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 (c p)) :=
    integrableOn_const (measure_Ioc_lt_top.ne)
  refine (hi.add hc).mono' hi.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hw := weight_pos hp hx
  rw [density,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),Pi.add_apply]
  exact sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (weight p x)]⟩

lemma density_cont (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    ContinuousOn (density p) (Ioc 0 (c p)) := by
  have hc (x) (hx : x ∈ Ioc 0 (c p)) : x ∈ Ioo (0:ℝ) 1 :=
    ⟨hx.1,hx.2.trans_lt (c_maps hp).2⟩
  have hu := u_cont.mono (show Ioc 0 (c p) ⊆ Icc (0:ℝ) 1 from
    fun _ hx => Ioo_subset_Icc_self (hc _ hx))
  have hs : ContinuousOn (fun x => slope (u x)) (Ioc 0 (c p)) := by
    have hn (x) (hx : x ∈ Ioc 0 (c p)) := u_maps (hc x hx)
    exact (((continuousOn_const.sub hu).log (fun x hx =>
      (by linarith [(hn x hx).2] : 1-u x ≠ 0))).sub
      (hu.log fun x hx => (hn x hx).1.ne')).div_const _
  exact (continuousOn_const.div ((hu.pow 2).mul hs) (fun x hx =>
    (mul_pos (sq_pos_of_pos (u_maps (hc x hx)).1) (slope_pos (u_maps (hc x hx)))).ne')).sqrt

open Lean in
run_cmd do
  for n in #[``weight, ``density, ``mass, ``primitive, ``depthLoss,
      ``weight_pos, ``f_neg_der, ``f_der, ``weight_int, ``density_int,
      ``density_cont] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
