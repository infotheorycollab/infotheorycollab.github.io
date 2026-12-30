import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.GvEquivalence

/-! Same-branch straight-line converse with the admissible exponents bounded by the list converse. -/

noncomputable section

namespace InfoTheory.PaperProofs.DmcLowRateErrorExponent

open InfoTheory

private lemma spherePacking_nonnegative {β : Type*} [Fintype β] (W : DMC Bool β) (r : ℝ) :
    0 ≤ spherePackingExponent W r := by
  unfold spherePackingExponent
  by_cases hb : BddAbove {v : ℝ | ∃ ρ : ℝ, 0 ≤ ρ ∧ v = AW W ρ - ρ * r}
  · exact le_csSup hb ⟨0, le_rfl, by simp only [AW_zero, zero_mul, sub_zero]⟩
  · rw [Real.sSup_of_not_bddAbove hb]

/-- Lemma 3(2), the straight-line bound in both limit conventions. -/
theorem same_branch_straight_line_of_list {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hList : PrefixListConverseInput W)
    {s R r : ℝ} (hs : 0 < s) (hSR : s < R) (hRr : R < r) (hr : r < W.capacity) :
    let lam := (r - R) / (r - s)
    E_minus W R ≤ lam * E_minus W s + (1 - lam) * spherePackingExponent W r ∧
    E_plus W R ≤ lam * E_plus W s + (1 - lam) * spherePackingExponent W r := by
  have hsC := hSR.trans (hRr.trans hr)
  have hn := E_minus_nonnegative W hList hs hsC
  exact lem_same_branch_straight_line W hList hs hSR hRr hr
    (E_minus_admissible_bdd W hList hs hsC) (E_plus_admissible_bdd W hList hs hsC)
    hn (hn.trans (lem_E_minus_le_E_plus W hList hs hsC)) (spherePacking_nonnegative W r)

run_cmd do
  let result := ``same_branch_straight_line_of_list
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DmcLowRateErrorExponent
