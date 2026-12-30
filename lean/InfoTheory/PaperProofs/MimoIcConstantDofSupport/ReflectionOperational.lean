import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ThreeUserValue
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.FinalOperationalDoF

/-! Corollaries 3 and 4. The only external inputs are the same analytic
results as in the main DoF theorem. Neither the Wang–Gou–Jafar nor the
Liu–Yang outer bound is assumed. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Filter Reflection
open scoped Classical Topology
variable {K M N : ℕ}

/-- The given symmetric pre-log is achievable on the original antenna array,
and its K-fold multiple is the limit of the sum capacity divided by log P. -/
def OperationalValue (K M N : ℕ) (d : ℝ) : Prop :=
  ∀ᵐ H : ConstantMimoChannel K M N,
    (∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop, symmetricRate H P (d - ε)) ∧
    Tendsto (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop (𝓝 ((K : ℝ)*d))

variable (hAJN : Ajn2022FiniteRealLayer)
  (hoch : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], HochmanAnalytic ↥A)
  (fengS : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], FengHuScalar ↥A)
  (fengV : ∀ (α : Type) [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α], FengHuVector α)

include hAJN hoch fengS fengV

theorem operational_of_crossing (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    {d : ℝ} (he : envelopeDoF K M N = d) : OperationalValue K M N d := by
  subst d
  filter_upwards [mimo_main_dof hK hM hN hAJN hoch fengS fengV] with H hH
  exact ⟨hH.1,hH.2.2⟩

/-- Corollary 3, with the antenna caps removed. -/
theorem mimo_three_user_dof (hM : 0 < M) (hN : 0 < N) :
    OperationalValue 3 M N (threeValue M N) :=
  operational_of_crossing hAJN hoch fengS fengV (by decide) hM hN (three_value hM hN)

/-- Corollary 4, throughout Regime 1 for every K ≥ 3. -/
theorem mimo_quantity_dof (hK : 3 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (hr : (K:ℝ)-1 < (M:ℝ)/N+(N:ℝ)/M) : OperationalValue K M N (quantity K M N) :=
  operational_of_crossing hAJN hoch fengS fengV (by omega) hM hN (regime_one_value hK hM hN hr)

/-- Corollary 3 as printed. -/
theorem mimo_corollary_three (hM : 1 ≤ M ∧ M ≤ 10) (hN : 1 ≤ N ∧ N ≤ 10) :
    OperationalValue 3 M N (threeValue M N) :=
  mimo_three_user_dof hAJN hoch fengS fengV hM.1 hN.1

/-- Corollary 4 as printed, with both orientations of the antenna counts. -/
theorem mimo_corollary_four (hK : K = 4 ∨ K = 5) (hM : 0 < M) (hN : 0 < N)
    (hr : (K:ℝ)-1 < (M:ℝ)/N+(N:ℝ)/M)
    (_range : max M N ≤ 20 ∨ (max M N ≤ 60 ∧
      ((K:ℝ)-1)/(K*((K:ℝ)-2)) < ((min M N:ℕ):ℝ)/((max M N:ℕ):ℝ))) :
    OperationalValue K M N (quantity K M N) :=
  mimo_quantity_dof hAJN hoch fengS fengV (by omega) hM hN hr

open Lean in
run_cmd do
  for decl in #[``operational_of_crossing,``mimo_three_user_dof,``mimo_quantity_dof,
    ``mimo_corollary_three,``mimo_corollary_four] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext,``Classical.choice,``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
