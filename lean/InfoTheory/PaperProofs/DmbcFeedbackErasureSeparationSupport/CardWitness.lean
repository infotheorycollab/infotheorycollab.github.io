import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardCommon

namespace InfoTheory.PaperProofs.Dmbc.Witness
noncomputable section
open Finset Bridge Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical

def proj (i : Bool) : Bool × Bool → Bool := if i then Prod.snd else Prod.fst

theorem recover : Pair.Recover (Y := fun _ => Bool) proj :=
  fun _ _ h => h

variable (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)

def dsbs (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : ProbDist (Bool × Bool) where
  pmf x := if x.1 = x.2 then (1-δ)/2 else δ/2
  nonneg x := by split <;> linarith
  sum_one := by simp [Fintype.sum_prod_type]; ring

theorem dsbs_marg : ∀ i : Bool, (dsbs δ h0 h1).map (proj i) = ProbDist.uniform := by
  intro i
  apply Known.Operational.probDist_eq_of_pmf
  intro b
  cases i <;> cases b <;> simp [ProbDist.map,dsbs,proj,Fintype.sum_prod_type,ProbDist.uniform] <;> ring

theorem dsbs_entropy : shannonEntropy (dsbs δ h0 h1) = 1 + binaryEntropy δ := by
  have h : negPLogP (1/2) = 1/2 := by
    have he := fair_entropy
    simp [fair,ProbDist.bernoulli,shannonEntropy] at he
    norm_num at he
    linarith
  have e (x : ℝ) (hx : 0 ≤ x) : negPLogP (x/2) = x / 2 + negPLogP x / 2 := by
    rw [show x / 2 = x * (1/2) by ring,negPLogP_mul hx (by norm_num),h]
    ring
  simp [shannonEntropy,dsbs,Fintype.sum_prod_type,binaryEntropy,e δ h0,e (1-δ) (sub_nonneg.mpr h1)]
  ring

open Lean in
run_cmd do
  for decl in [``recover, ``dsbs_marg, ``dsbs_entropy] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end
end InfoTheory.PaperProofs.Dmbc.Witness
