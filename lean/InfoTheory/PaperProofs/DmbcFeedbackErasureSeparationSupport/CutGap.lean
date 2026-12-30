import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardWitnessWyner

/-! The two-receiver cut set can strictly overestimate the region even after
intersecting with the individual cuts. The two scalar premises are certified
by rational intervals for c = 1 - h₂(1/4). -/
namespace InfoTheory.PaperProofs.Dmbc.Witness
open Bridge
open scoped Classical
noncomputable section
variable {Z : Type} [Fintype Z] (p : ProbDist Z)

theorem cut_gap {c : ℝ} (hJ : 0 ≤ 1 - binaryEntropy (3/8))
    (hl : 1 - binaryEntropy (3/8) ≤ c) (hu : c < cost) :
    let J := 1 - binaryEntropy (3/8)
    let R := fun i : Bool ↦ if i then J else c
    R ∈ Pair.cuts 0 c J ∧
    sumCap (region 0 c (tuples (Y := fun _ => Bool) (p.prod D38) proj)) < R false + R true := by
  intro J R
  have hc := hJ.trans hl
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro i; cases i <;> simp [R,J,hJ,hc]
    · intro i; cases i <;> simp [R,J,hl]
    · simp [R]
  · have hb : ∀ i : Bool, 0 ≤ (0 : Bool → ℝ) i := fun _ ↦ le_rfl
    have h := Pair.gain_upper (Y := fun _ => Bool) (p.prod D38) proj 0 c recover hb hc
    obtain ⟨a,⟨ha,hr⟩,he⟩ :=
      (Pair.gain_opt (Y := fun _ => Bool) (p.prod D38) proj 0 c recover hb hc).1
    have ht := h.trans (min_le_right _ _)
    have hs := lt_of_le_of_ne ht (fun e ↦ hu.not_ge ((price_lower p ha (he.trans e)).trans hr))
    rw [dsbs_J] at hs
    simp only [Pair.gain,Pi.zero_apply,zero_add] at hs
    change _ < c + (1 - binaryEntropy (3/8))
    linarith

end
end InfoTheory.PaperProofs.Dmbc.Witness
