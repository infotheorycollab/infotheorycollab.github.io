import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Geometry

namespace InfoTheory.PaperProofs.Dmbc
noncomputable section
variable {I : Type*} [Fintype I]

def T (a : ℝ × (I → ℝ)) := (∑ i, a.2 i) - a.1

def wyner (A : Set (ℝ × (I → ℝ))) (t : ℝ) :=
  sInf (Prod.fst '' {a ∈ A | T a = t})

def relaxed (A : Set (ℝ × (I → ℝ))) (t c : ℝ) :=
  sInf ((fun a ↦ t - T a) '' {a ∈ A | a.1 ≤ c})

end
end InfoTheory.PaperProofs.Dmbc
