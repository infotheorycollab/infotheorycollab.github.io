import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.PoissonLaw
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Parameters
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open MeasureTheory Metric
open scoped ComplexConjugate

def coord (a : ℝ) (z : ℂ) := 1+(a^2-1)*(1+z.re)/2
def pole (v : ℝ) := (1-v)/(1+v)
def pot (a x : ℝ) (z : ℂ) := log |x-coord a z|
variable {a v x : ℝ} {z w : ℂ}

theorem pole_lt (hv : 0 < v) : |pole v| < 1 := by
  unfold pole
  rw [abs_lt,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith

theorem coord_mem (ha : 1 < a) (hz : ‖z‖ = 1) : coord a z ∈ Set.Icc (1:ℝ) (a^2) := by
  have h := Complex.abs_re_le_norm z
  rw [hz,abs_le] at h
  have he : 0 ≤ a^2-1 := by nlinarith
  unfold coord
  constructor
  · linarith [mul_nonneg he (by linarith [h.1] : 0 ≤ 1+z.re)]
  linarith [mul_le_mul_of_nonneg_left h.2 he]

theorem coord_preimage (ha : 1 < a) (hx : x ∈ Set.Icc (1:ℝ) (a^2)) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ coord a w = x := by
  let t := 2*(x-1)/(a^2-1)-1
  have he : 0 < a^2-1 := by nlinarith
  have ht : t ∈ Set.Icc (-1:ℝ) 1 := by
    unfold t
    constructor
    · linarith [div_nonneg (by linarith [hx.1] : 0 ≤ 2*(x-1)) he.le]
    linarith [(div_le_iff₀ he).mpr (by linarith [hx.2] : 2*(x-1) ≤ 2*(a^2-1))]
  have hs : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
  refine ⟨⟨t,√(1-t^2)⟩,?_,?_⟩
  · rw [Complex.norm_def,Complex.normSq_apply]
    change √(t*t + √(1-t^2)*√(1-t^2)) = 1
    rw [Real.mul_self_sqrt hs]
    ring_nf
    <;> simp
  change 1+(a^2-1)*(1+t)/2 = x
  unfold t
  field_simp
  <;> ring

theorem norm_parts (hz : ‖z‖ = 1) : z.re^2+z.im^2 = 1 := by
  rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm,hz,one_pow]

theorem projected_distance (ha : 1 < a) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    |coord a w-coord a z| = (a^2-1)/4 * ‖z-w‖ * ‖z-conj w‖ := by
  have he : 0 ≤ a^2-1 := by nlinarith
  apply (pow_left_inj₀ (abs_nonneg _) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  rw [sq_abs,mul_pow,mul_pow,Complex.sq_norm,Complex.sq_norm]
  simp only [coord,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.conj_re,Complex.conj_im]
  have h₁ := norm_parts hz
  have h₂ := norm_parts hw
  grind

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.pole_lt, ``Carleman.coord_mem, ``Carleman.coord_preimage, ``Carleman.norm_parts, ``Carleman.projected_distance] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
