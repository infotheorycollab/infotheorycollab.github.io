import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.AgreementPolytope

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
noncomputable section

theorem disagree_cost {p q γ t : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    {k : Triple → ℝ} (hs : transposeLaw false k = k)
    (ha : k (true,true,true) = (1+2*t-γ^2)/8)
    (hb : k (true,true,false) = (1+2*γ+γ^2)/8)
    (hc : k (true,false,true) = (1-2*γ+γ^2)/8)
    (hd : k (true,false,false) = (1-2*t-γ^2)/8) :
    pairKL p q false k = disagreeObj p (1-2*q) γ t := by
  have he (a b : Bool) : k (false,a,b) = k (true,!b,!a) := (congrFun hs (false,a,b)).symm
  rw [symmetric_cost hs]
  refine (marginal_cost hp hq k (1/2) (γ+t) (γ-t) ?_ ?_ ?_ ?_).trans ?_
  · simp [left_atoms,ha,hb]; ring
  · simp [left_atoms,hc,hd]; ring
  · simp [left_atoms,he,hb,hd]; ring
  · simp [left_atoms,he,ha,hc]; ring
  · simp only [agreeObj,disagreeObj]
    ring

theorem disagree_recover {p q γ : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    {k : Triple → ℝ} (hk : feasible γ false k) (hs : transposeLaw false k = k) :
    ∃ t : ℝ, |t| ≤ (1-γ^2)/2 ∧ pairKL p q false k = disagreeObj p (1-2*q) γ t := by
  have he (a b : Bool) : k (false,a,b) = k (true,!b,!a) := (congrFun hs (false,a,b)).symm
  have h₁ := hk.2 (true,true)
  have h₂ := hk.2 (true,false)
  have h₃ := hk.2 (false,true)
  simp [echo_atoms,he,rad] at h₁ h₂ h₃
  let t := 2*(k (true,true,true) - k (true,false,false))
  refine ⟨t,?_,?_⟩
  · unfold t
    rw [abs_le]
    constructor <;> linarith only [h₁,hk.1 (true,true,true),hk.1 (true,false,false)]
  · unfold t
    exact disagree_cost hp hq hs (by linarith only [h₁]) (by linarith only [h₂])
      (by linarith only [h₃]) (by linarith only [h₁])

def unequalAtom (γ t : ℝ) (a b : Bool) : ℝ :=
  if a then (if b then (1+2*t-γ^2)/8 else (1+2*γ+γ^2)/8)
  else (if b then (1-2*γ+γ^2)/8 else (1-2*t-γ^2)/8)

theorem disagree_construct {p q γ t : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (ht : |t| ≤ (1-γ^2)/2) :
    ∃ k, feasible γ false k ∧ pairKL p q false k = disagreeObj p (1-2*q) γ t := by
  let k : Triple → ℝ := fun a => if a.1 then unequalAtom γ t a.2.1 a.2.2
    else unequalAtom γ t (!a.2.2) (!a.2.1)
  have hs : transposeLaw false k = k := by
    funext z
    rcases z with ⟨y,i,j⟩
    cases y <;> cases i <;> cases j <;> rfl
  refine ⟨k,⟨?_,?_⟩,disagree_cost hp hq hs rfl rfl rfl rfl⟩
  · have h (i j : Bool) : 0 ≤ unequalAtom γ t i j := by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := (disagree_correlation_iff γ t).mpr ht
      unfold unequalAtom
      split_ifs <;> linarith only [h₁,h₂,h₃,h₄]
    intro a
    unfold k
    split <;> exact h _ _
  · rintro ⟨a,b⟩
    rw [echo_atoms]
    cases a <;> cases b <;> simp [k,unequalAtom,rad] <;> ring

theorem disagree_optimal {p q γ t : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (ht : |t| ≤ (1-γ^2)/2)
    (hm : ∀ s, |s| ≤ (1-γ^2)/2 → disagreeObj p (1-2*q) γ t ≤ disagreeObj p (1-2*q) γ s) :
    IsLeast (pairKL p q false '' {k | feasible γ false k}) (disagreeObj p (1-2*q) γ t) := by
  refine ⟨disagree_construct hp hq ht,?_⟩
  rintro _ ⟨k,hk,rfl⟩
  obtain ⟨s,hs,he⟩ := disagree_recover hp hq (sym_feasible (show feasible γ false k from hk))
    (symmetric _ _)
  exact (hm s hs).trans (he.ge.trans (sym_cost_le hp hq hk))

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``disagree_optimal
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "disagree_optimal depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
