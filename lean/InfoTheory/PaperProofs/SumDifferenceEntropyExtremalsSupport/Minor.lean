import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Sphere
import Mathlib.Data.Int.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals

open scoped Classical
variable {ι : Type} [Fintype ι]

def minor (x y z : ι → ℤ) (i j : ι) :=
  (y i - x i)*(z j - x j) - (y j - x j)*(z i - x i)

theorem sphere_minor {x y z : ι → ℤ}
    (hy : energy x = energy y) (hz : energy x = energy z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ i j, minor x y z i j ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  have hb : (y-x) i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
  refine ⟨i,?_⟩
  by_contra h
  have he (j : ι) : (y-x) i * (z-x) j = (z-x) i * (y-x) j := by
    rw [mul_comm ((z-x) i)]
    exact sub_eq_zero.mp (not_not.mp (fun hn => h ⟨j,hn⟩) : minor x y z i j = 0)
  rcases sphere_line (radial hy) (radial hz) (energy_pos hb) hb he with e|e
  · exact hxz (sub_eq_zero.mp e).symm
  exact hyz (sub_left_inj.mp e).symm

def Box (D : ℤ) (x : ι → ℤ) := ∀ i, 0 ≤ x i ∧ x i ≤ D

theorem box_diff {D : ℤ} {x y : ι → ℤ} (hx : Box D x) (hy : Box D y) (i : ι) :
    |y i-x i| ≤ D := by
  exact abs_le.mpr ⟨by linarith [(hx i).2,(hy i).1],by linarith [(hx i).1,(hy i).2]⟩

theorem minor_bound {D : ℤ} {x y z : ι → ℤ} (hx : Box D x) (hy : Box D y)
    (hz : Box D z) (i j : ι) : |minor x y z i j| ≤ 2*D^2 := by
  have hd := (hx i).1.trans (hx i).2
  unfold minor
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,two_mul,sq]
  exact add_le_add (mul_le_mul (box_diff hx hy i) (box_diff hx hz j) (abs_nonneg _) hd)
    (mul_le_mul (box_diff hx hy j) (box_diff hx hz i) (abs_nonneg _) hd)

open Lean in
run_cmd do
  for n in #[``minor, ``sphere_minor, ``Box, ``box_diff, ``minor_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
