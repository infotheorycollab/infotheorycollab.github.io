module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Azimuth

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

def bracketFrame (t : ℝ) := frame (tiltAngle (tiltX (bracketG t) upperQ)
  (tiltZ (bracketG t) upperP upperR))
def bracketPhi (t : ℝ) := axialDifference (bracketMass t) (bracketSpectra t)

theorem bracket_levels {t : ℝ} (h : slopeDen t ≠ 0) (hg : 0 < bracketG t) (i : Bool) :
    (bracketFrame t)ᴴ * sandwich (axial (√(bracketG t))) (bracketFamily t i) *
      bracketFrame t = diagR (bracketSpectra t i) := by
  have he : bracketG t * slopeDen t = upperQ * lowerP t + lowerQ t * upperP :=
    div_mul_cancel₀ _ h
  have hx := axis_levels (p := upperP) (r := upperR) (a := lowerP t)
    (b := lowerQ t) (c := lowerR t) upperQ_pos hg he i
  unfold upperP upperQ upperR lowerP lowerQ lowerR at hx
  rw [ray_pair,ray_neg] at hx
  exact hx

theorem bracket_continuity (hd : ∀ t ∈ purityWindow, slopeDen t ≠ 0)
    (hg : ∀ t ∈ purityWindow, bracketG t ∈ Set.Ioc (0:ℝ) 1) :
    (∀ i j, ContinuousOn (fun t => bracketSpectra t i j) purityWindow) ∧
    (∀ j, ContinuousOn (fun t => bracketMass t j) purityWindow) := by
  have hc : ContinuousOn bracketG purityWindow := by
    unfold bracketG
    have he : ContinuousOn slopeDen purityWindow := by
      unfold slopeDen lowerQ lowerR rayQ rayR
      fun_prop
    exact ContinuousOn.div (by unfold lowerP lowerQ rayP rayQ; fun_prop) he hd
  have hx : ContinuousOn (fun t => tiltX (bracketG t) upperQ) purityWindow := by
    unfold tiltX; fun_prop
  have hz : ContinuousOn (fun t => tiltZ (bracketG t) upperP upperR) purityWindow := by
    unfold tiltZ; fun_prop
  have hr : ContinuousOn (fun t => tiltRadius (tiltX (bracketG t) upperQ)
      (tiltZ (bracketG t) upperP upperR)) purityWindow := by unfold tiltRadius; fun_prop
  have hu := hz.div hr (by
    intro t ht
    have hh := (hg t ht).1
    have hp := upperQ_pos
    unfold tiltRadius tiltX
    positivity)
  constructor
  · intro i j
    cases i <;> fin_cases j <;>
      simp [bracketSpectra,axisLevels,pairValues,tiltCenter,lowerP,lowerR,lowerQ,
        rayP,rayR,rayQ] <;> fun_prop
  · intro j
    fin_cases j
    · exact (continuousOn_const.add hu).div_const _
    · exact (continuousOn_const.sub hu).div_const _

/-- The asymmetric example at 75 and 115 degrees. Numerical data consist
only of scalar bounds on the contraction and signs at the two endpoints. -/
theorem asymmetric_root (hd : ∀ t ∈ purityWindow, slopeDen t ≠ 0)
    (hg : ∀ t ∈ purityWindow, bracketG t ∈ Set.Ioc (0:ℝ) 1)
    (hleft : 0 < bracketPhi lowerPurity) (hright : bracketPhi upperPurity < 0) :
    ∃ t ∈ Set.Ioo lowerPurity upperPurity, bracketPhi t = 0 ∧
      ∀ w ∈ Set.Ioc (0:ℝ) 1, ∀ p : Bool → ℝ, (∀ x, p x ∈ Set.Ioc (0:ℝ) 1) →
        Tendsto (rate (optimal north (bracketFamily t) w p)) atTop
          (𝓝 (exponentInf (harmonic north (bracketFamily t)))) := by
  have hs t (ht : t ∈ purityWindow) : √(bracketG t) ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨sqrt_pos_of_pos (hg t ht).1, by simpa using sqrt_le_sqrt (hg t ht).2⟩
  have hu t : (bracketFrame t)ᴴ * bracketFrame t = 1 := by rw [bracketFrame,frame_adj,frame_invol]
  have hh (t : ℝ) (ht : t ∈ purityWindow) (i : Bool) := spectrum_interval (bracket_states ht i).1 (bracket_states ht i).2
    (axial_props (hs t ht)).1 (axial_props (hs t ht)).2.1 (hu t)
    (bracket_levels (hd t ht) (hg t ht).1 i)
  obtain ⟨hf,hp⟩ := bracket_continuity hd hg
  refine equalizing_root north_unit bracketFamily bracketSpectra bracketMass hf hp
    (fun t ht i j => (hh t ht i j).1) (fun t ht i j => (hh t ht i j).2)
    (fun _ ht i => (bracket_states ht i).1)
    (fun _ ht i => state_contraction (bracket_states ht i).1.posSemidef (bracket_states ht i).2)
    ?_ hleft hright
  intro t ht
  obtain ⟨hD,h₁,h₂⟩ := axial_props (hs t ht)
  refine ⟨_,bracketFrame t,hD,h₁,h₂,hu t,by rw [bracketFrame,frame_adj,frame_invol],
    tilt_weights ?_ _,bracket_levels (hd t ht) (hg t ht).1⟩
  exact mul_pos (hs t ht).1 upperQ_pos

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
