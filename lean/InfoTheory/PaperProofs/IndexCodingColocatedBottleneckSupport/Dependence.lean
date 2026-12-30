import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.UniformRank
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ChainLogic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
namespace Chain
variable {n : ℕ} {h : Finset (Fin n) → ℝ} {A B C D : Finset (Fin n)}
open Known Known.MapEntropy
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
variable {t : ℕ} (I : Finset (TupleOf n t)) [Nonempty I]

/-- Functional-dependence rules on unit fragment vertices. -/
inductive Derive (G : IndexCodingInstance n) : Block n → Block n → Prop
  | subset {A B : Block n} (h : B ⊆ A) : Derive G A B
  | localEdge {A B : Block n} (h : ∀ i ∈ B, ∀ j, G.sideInfo i j → j ∈ A) : Derive G A B
  | trans {A B C : Block n} : Derive G A B → Derive G B C → Derive G A C
  | pair {A B C : Block n} : Derive G A B → Derive G A C → Derive G A (B ∪ C)

def normalized (D : ℕ) (A : Block n) := rank I A / (t*D:ℝ)

theorem norm_poly (D : ℕ) : IsPolymatroid n (normalized I D) := by
  have hp := poly I
  unfold normalized
  refine ⟨by simp [hp.1],fun A B h =>
    div_le_div_of_nonneg_right (hp.2.1 _ _ h) (by positivity),?_⟩
  intro A B
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (hp.2.2 _ _) (by positivity)

theorem norm_cap (D : ℕ) (ht : 0 < t) (A : Block n) :
    normalized I D A ≤ (A.card:ℝ)/D := by
  rw [normalized,div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right
    ((div_le_iff₀ (by positivity : 0 < (t:ℝ))).mpr
      (by rw [mul_comm]; exact cap I A)) (by positivity)

theorem sound {G : IndexCodingInstance n} (hs : Stable G I) (D : ℕ)
    (hd : Derive G A B) : Recovers (normalized I D) A B := by
  induction hd with
  | subset h => exact by_inclusion h
  | @localEdge A B h =>
    have e : Recovers (rank I) A B := local_rule I (fun x y he i hi =>
      hs i _ x.property _ y.property (fun j hj => he j (h i hi j hj)))
    exact congrArg (fun z : ℝ => z / (t*D:ℝ)) e
  | trans _ _ ha hb => exact compose (norm_poly I D) ha hb
  | pair _ _ ha hb => exact join (norm_poly I D) ha hb

end Chain

open Lean in
run_cmd do
  for n in #[``Chain.Derive, ``Chain.normalized, ``Chain.norm_poly, ``Chain.norm_cap, ``Chain.sound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
