import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Pers

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


theorem perspective_jensen (hg : Generator f) {a v m s t α β : ℝ} (ha : 0 < a)
    (hs : 0 < 1+s*m) (ht : 0 < 1+t*m) (hs' : 0 < 1+s*v) (ht' : 0 < 1+t*v)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hu : α+β = 1) :
    perspective f a v m (α*s+β*t) ≤
      α*perspective f a v m s + β*perspective f a v m t := by
  have he (z : ℝ) : 1+(α*s+β*t)*z = α*(1+s*z) + β*(1+t*z) := by linear_combination -hu
  let r := 1+(α*s+β*t)*m
  have hr : 0 < r := by
    unfold r; rw [he m]
    rcases hα.eq_or_lt with h|h
    · have h' : β = 1 := by linarith
      simpa [← h,h'] using ht
    · exact add_pos_of_pos_of_nonneg (mul_pos h hs) (mul_nonneg hβ ht.le)
  have h := hg.1.2
    (show a*(1+s*v)/(1+s*m) ∈ Ioi (0:ℝ) from div_pos (mul_pos ha hs') hs)
    (show a*(1+t*v)/(1+t*m) ∈ Ioi (0:ℝ) from div_pos (mul_pos ha ht') ht)
    (show 0 ≤ α*(1+s*m)/r by positivity)
    (show 0 ≤ β*(1+t*m)/r by positivity)
    (by rw [← add_div,← he,div_self hr.ne'])
  simp only [smul_eq_mul] at h
  have e : α*(1+s*m)/r * (a*(1+s*v)/(1+s*m)) +
      β*(1+t*m)/r * (a*(1+t*v)/(1+t*m)) = a*(1+(α*s+β*t)*v)/r := by
    have aux (x y z : ℝ) (hz : 0 < z) : x*z/r*(y/z)=x*y/r := by field_simp
    rw [aux _ _ _ hs,aux _ _ _ ht,he v]
    ring
  rw [e] at h
  unfold perspective
  change r * f (a * _ / r) ≤ _
  convert mul_le_mul_of_nonneg_left h hr.le using 1
  field_simp

theorem Law.convex (q : Law Y) (g : Y → ℝ → ℝ) {s : Set ℝ}
    (hs : Convex ℝ s) (hg : ∀ y, ConvexOn ℝ s (g y)) :
    ConvexOn ℝ s (fun u => q.E fun y => g y u) := by
  refine ⟨hs,?_⟩
  intro x hx z hz α β hα hβ h
  simp only [smul_eq_mul]
  rw [← q.mul,← q.mul,← q.add]
  exact q.mono fun y => (hg y).2 hx hz hα hβ h

theorem H_convex (hg : Generator f) {U : Y → X → ℝ} (hu : Columns p q U) (v : X → ℝ) :
    ∃ s ∈ 𝓝 (0:ℝ), ConvexOn ℝ s (H f p q U v) := by
  have he := (path_pos v).and (path_pos (fun y => cross p (U y) v))
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp he
  let s := Metric.ball (0:ℝ) ε
  have hs : Convex ℝ s := convex_ball _ _
  refine ⟨s,Metric.ball_mem_nhds _ hε,?_⟩
  apply q.convex (fun y => row f p (U y) v) hs
  intro y
  apply p.convex (fun x => perspective f (U y x) (v x) (cross p (U y) v)) hs
  intro x
  refine ⟨hs,?_⟩
  intro t ht w hw α β hα hβ hab
  exact perspective_jensen hg ((hu.col y).1 x) ((h ht).2 y) ((h hw).2 y) ((h ht).1 x)
    ((h hw).1 x) hα hβ hab

open Lean in
run_cmd do
  for n in #[``perspective_jensen, ``Law.convex, ``H_convex] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
