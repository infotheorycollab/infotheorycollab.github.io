import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.First
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Pair

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


def perspective (f : ℝ → ℝ) (a v m t : ℝ) := (1+t*m)*f (a*(1+t*v)/(1+t*m))

def jump (f : ℝ → ℝ) (a : ℝ) :=
  derivWithin f (Ioi a) a - derivWithin f (Iio a) a

def row (f : ℝ → ℝ) (p : Law X) (A v : X → ℝ) (u : ℝ) :=
  p.E fun x => perspective f (A x) (v x) (cross p A v) u

def rowJump (f : ℝ → ℝ) (p : Law X) (A v : X → ℝ) :=
  p.E fun x => |A x*(v x-cross p A v)| * jump f (A x)

def H (f : ℝ → ℝ) (p : Law X) (q : Law Y) (U : Y → X → ℝ) (v : X → ℝ) (u : ℝ) :=
  q.E fun y => row f p (U y) v u

def Hjump (f : ℝ → ℝ) (p : Law X) (q : Law Y) (U : Y → X → ℝ) (v : X → ℝ) :=
  q.E fun y => rowJump f p (U y) v

theorem J_eq_row (f : ℝ → ℝ) (ha : p.E A = 1) (v : X → ℝ) (u : ℝ) :
    J f p A (path v u) = row f p A v u := by
  rw [J,path_cross ha,row,← p.mul]
  rfl

theorem jump_nonneg {s : Set ℝ} (hc : ConvexOn ℝ s f) {a : ℝ} (ha : s ∈ 𝓝 a) :
    0 ≤ jump f a := sub_nonneg.mpr (hc.leftDeriv_le_rightDeriv_of_mem_interior
      (mem_interior_iff_mem_nhds.mpr ha))

theorem Generator.jump_nonneg (hg : Generator f) {a : ℝ} (ha : 0 < a) : 0 ≤ jump f a :=
  MutualFInformationSubadditivity.jump_nonneg hg.1 (Ioi_mem_nhds ha)

theorem Generator.smooth_at (hg : Generator f) {a : ℝ} (ha : 0 < a)
    (hj : jump f a = 0) : DifferentiableAt ℝ f a := by
  have hi : a ∈ interior (Ioi (0:ℝ)) := mem_interior_iff_mem_nhds.mpr (Ioi_mem_nhds ha)
  have l := hg.1.hasDerivWithinAt_leftDeriv_of_mem_interior hi
  have r := hg.1.hasDerivWithinAt_rightDeriv_of_mem_interior hi
  rw [jump,sub_eq_zero] at hj
  rw [hj] at r
  exact (hasDerivAt_iff_tendsto_slope_left_right.mpr
    ⟨(hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp l,
     (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp r⟩).differentiableAt

theorem jump_zero {a : ℝ} (ha : DifferentiableAt ℝ f a) : jump f a = 0 := by
  rw [jump, ha.derivWithin (uniqueDiffWithinAt_Ioi a),
    ha.derivWithin (uniqueDiffWithinAt_Iio a),sub_self]

open Lean in
run_cmd do
  for n in #[``perspective, ``jump, ``row, ``rowJump, ``H, ``Hjump, ``J_eq_row, ``jump_nonneg, ``Generator.jump_nonneg, ``Generator.smooth_at, ``jump_zero] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
