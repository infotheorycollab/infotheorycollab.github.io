import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Weight
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Exact cell errors and primitive identities for monotone quadrature. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set MeasureTheory Filter Topology

def err (p l r : ℝ) := primitive p r-primitive p l-(r-l)*f p r

structure Cell (p l r : ℝ) : Prop where
  pos : 0 ≤ l
  ord : l ≤ r
  cap : r ≤ c p

variable {p l r : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) (h : Cell p l r)

lemma Cell.left (h : Cell p l r) : l ∈ Icc 0 (c p) := ⟨h.pos,h.ord.trans h.cap⟩
lemma Cell.right (h : Cell p l r) : r ∈ Icc 0 (c p) := ⟨h.pos.trans h.ord,h.cap⟩
lemma Cell.width (h : Cell p l r) : 0 ≤ r-l := sub_nonneg.mpr h.ord
lemma Cell.sub (h : Cell p l r) : Icc l r ⊆ Icc 0 (c p) := Icc_subset_Icc h.pos h.cap

include hp h
lemma Cell.f_int : IntervalIntegrable (f p) volume l r :=
  ((f_cont hp).mono h.sub).intervalIntegrable_of_Icc h.ord

lemma Cell.d_int : IntervalIntegrable (density p) volume l r :=
  (density_int hp).mono_set (by
    rw [uIcc_of_le h.ord,uIcc_of_le (c_maps hp).1.le]
    exact h.sub)

lemma Cell.mass_eq : mass p r-mass p l = ∫ t in l..r, density p t := by
  have hi := Cell.d_int hp (show Cell p 0 l from ⟨le_rfl,h.pos,h.left.2⟩)
  unfold mass
  rw [sub_eq_iff_eq_add,add_comm,intervalIntegral.integral_add_adjacent_intervals hi (h.d_int hp)]

lemma Cell.mass_nonneg : 0 ≤ mass p r-mass p l := by
  rw [h.mass_eq hp]
  exact intervalIntegral.integral_nonneg_of_forall h.ord fun _ => sqrt_nonneg _

lemma Cell.prim_eq : primitive p r-primitive p l = ∫ t in l..r, f p t := by
  have hi := Cell.f_int hp (show Cell p 0 l from ⟨le_rfl,h.pos,h.left.2⟩)
  unfold primitive
  rw [sub_eq_iff_eq_add,add_comm,intervalIntegral.integral_add_adjacent_intervals hi (h.f_int hp)]

lemma Cell.err_eq : err p l r = ∫ x in l..r, f p x-f p r := by
  rw [err,h.prim_eq hp,intervalIntegral.integral_sub (h.f_int hp) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul]

lemma Cell.err_nonneg : 0 ≤ err p l r := by
  rw [h.err_eq hp]
  exact intervalIntegral.integral_nonneg h.ord fun x hx =>
    sub_nonneg.mpr ((f_strict hp).antitoneOn (h.sub hx) h.right hx.2)

lemma Cell.err_upper : err p l r ≤ (r-l)*(f p l-f p r) := by
  rw [err,h.prim_eq hp,mul_sub]
  exact sub_le_sub_right (prefix_piece hp h.pos ⟨h.ord,h.cap⟩) _

lemma Cell.err_mono {b : ℝ} (hb : b ∈ Icc l r) : err p b r ≤ err p l r := by
  have ha : Cell p b r := ⟨h.pos.trans hb.1,hb.2,h.cap⟩
  have hf := (f_strict hp).antitoneOn (h.sub hb) h.right hb.2
  have hi := Cell.err_nonneg hp (show Cell p l b from ⟨h.pos,hb.1,hb.2.trans h.cap⟩)
  unfold err at *
  linarith only [hi,mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hb.1)]

lemma Cell.secant {x : ℝ} (hx : x ∈ Icc l r) (hxr : x < r) :
    ∃ t ∈ Icc l r, f p x-f p r = weight p t*(r-x) := by
  have hc := (f_cont hp).mono (Icc_subset_Icc (h.pos.trans hx.1) h.cap)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (f p) (fun y => -weight p y) hxr hc
    (fun y hy => f_der hp ⟨(h.pos.trans hx.1).trans_lt hy.1,hy.2.le.trans h.cap⟩)
  have hi := (eq_div_iff (sub_pos.mpr hxr).ne').mp he
  exact ⟨t,⟨hx.1.trans ht.1.le,ht.2.le⟩,by linarith only [hi]⟩

open Lean in
run_cmd do
  for n in #[``err, ``Cell, ``Cell.left, ``Cell.right, ``Cell.width,
      ``Cell.sub, ``Cell.f_int, ``Cell.d_int, ``Cell.mass_eq, ``Cell.mass_nonneg,
      ``Cell.prim_eq, ``Cell.err_eq, ``Cell.err_nonneg, ``Cell.err_upper, ``Cell.err_mono,
      ``Cell.secant] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
