import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ContextBounds
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ReturnComparison

/-! Lemma 6, for genuine two-sided stationary legal laws of order
m+1. The estimate also holds for real w ≥ 1 and lag zero. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Finset
noncomputable section

variable {μ : ProbabilityMeasure Paths} {m : ℕ}
    (hs : ShiftStationary μ) (hl : LegalPaths μ) (hm : MarkovOrder μ (m+1))

lemma context_lag (k : ℕ) :
    (fromPaths μ hs).r k = (-1:ℝ)^k*(contextProcess hs hl hm).cor k := by
  let s := (contextChain hs hl m).sign
  change _ = (-1:ℝ)^k*av (contextPair μ m k) (fun p => s p.1*s p.2)
  rw [context_test,← (fromPaths μ hs).moments.pair (m+k+1) (m+k) k
    (by omega) (by omega),← av_sign,Nat.add_sub_cancel]
  congr 1
  apply congrArg (av (windowLaw μ (m+k+1)))
  funext x
  have he (i : ℕ) : s (sectionWord i (m+1) x) = spin (bitAt (i+m) x) := rfl
  simp only [he,zero_add,add_comm k m]
  cases bitAt m x <;> cases bitAt (m+k) x <;> norm_num [spin]

lemma context_flow :
    (contextChain hs hl m).q * av (contextProcess hs hl hm).π (contextChain hs hl m).iA ≤
      (fromPaths μ hs).bias := by
  have he : av (contextProcess hs hl hm).π (contextChain hs hl m).iA =
      (windowLaw μ (m+1)).pmf (altWord false m) := by
    unfold av
    rw [sum_eq_single (altWord false m)]
    · simp [ReturnChain.iA,contextProcess,contextChain]
    · intro x _ hx
      simp [ReturnChain.iA,contextChain,hx]
    · simp
  rw [he]
  exact context_defect_mass hs hl m

include hl hm in
theorem alternating_return (hsmall : m*(fromPaths μ hs).bias ≤ 1/8) :
    let S := fromPaths μ hs
    let β := 1-alternatingMass μ m
    let pA := (windowLaw μ (m+1)).pmf (altWord false m)
    let q := (historyRow hs (altWord false m)).pmf false
    0 ≤ β ∧ β ≤ m*S.bias ∧ 3/8 ≤ pA ∧ 0 ≤ q ∧ q ≤ (8/3)*S.bias ∧
      q*pA ≤ S.bias ∧
      ∃ u ∈ Set.Icc (0:ℝ) 1, ∀ k : ℕ, ∀ w : ℝ, 1 ≤ w →
        |S.r k-(1-2*q*u)^(k/2)| ≤
          2*β+(4+2*((k/2:ℕ)+1:ℝ)*(β+S.bias))/w+4*w*q := by
  intro S β pA q
  have hd := (stationary_lags S (fromPaths_legal μ hs hl)).1
  have hb : β ≤ m*S.bias := by
    exact sub_le_comm.mpr (alternating_bounds hs hl m).1
  have ha : 3/8 ≤ pA := by
    have h1 := context_one_mass hs m
    unfold β alternatingMass S at hb
    unfold S at hd
    unfold pA
    linarith only [hd,h1,hsmall,hb]
  have hq : 0 ≤ q := (historyRow hs _).nonneg _
  have hf : q*pA ≤ S.bias := context_defect_mass hs hl m
  have hu : q ≤ 8/3*S.bias := by nlinarith
  have hβ : (contextProcess hs hl hm).beta = β := context_beta hs hl hm
  refine ⟨hβ ▸ (contextProcess hs hl hm).beta_nonneg,hb,ha,hq,hu,hf,?_⟩
  obtain ⟨u,h0,h⟩ := (contextProcess hs hl hm).return_bound hd (context_flow hs hl hm)
  refine ⟨u,h0,?_⟩
  intro k w hw
  rw [← hβ,show S.r k = _ from context_lag hs hl hm k]
  exact h k w hw

end
run_cmd do
  for result in #[``context_lag, ``context_flow, ``alternating_return] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
