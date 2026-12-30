import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TableGainError
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RationalMoments
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RayleighLaplace

/-! Rational evaluation of the canonical coherent channels. -/

open MeasureTheory ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

def tableScatter (r : Bool) (ε c : ℚ) : ℚ :=
  if r then (1+c)⁻¹ else scatterExp c ε

def rationalTableRate {I : Type} [Fintype I] (r : Bool)
    (p : I → ℚ) (b : I → Fin 2 → ℚ) (N : ℕ) (ε : ℚ) : ℚ :=
  finitePlanePolynomial p b (tableScatter r (ε / (momentAmplification N + 1))) N - 1

noncomputable def tableSymbol (b : Fin 2 → ℚ) : ℂ :=
  planeParts.symm (fun j => (b j:ℝ))

noncomputable def tableTransform (r : Bool) (c : ℝ) : ℝ :=
  if r then (1+c)⁻¹ else Real.exp (-c)

def CanonicalTableReceiver (r : Bool) (μ : Measure ℂ) : Prop :=
  μ.map (fun g => ‖g‖^2) = if r then gammaMeasure 1 1 else Measure.dirac 1

theorem CanonicalTableReceiver.integrable {r : Bool} {μ : Measure ℂ}
    (h : CanonicalTableReceiver r μ) :
    Integrable id (μ.map (fun g => ‖g‖^2)) := by
  unfold CanonicalTableReceiver at h
  rw [h]
  cases r
  · exact integrable_dirac (by simp)
  · exact (gammaGainMean zero_lt_one zero_lt_one).1

theorem CanonicalTableReceiver.transform {r : Bool} {μ : Measure ℂ}
    (h : CanonicalTableReceiver r μ) (c : ℝ) (hc : 0 ≤ c) :
    (∫ s, Real.exp (-s*c) ∂μ.map (fun g => ‖g‖^2)) = tableTransform r c := by
  unfold CanonicalTableReceiver at h
  rw [h]
  cases r
  · simp [tableTransform]
  · exact rayleigh_gain_exp hc

private theorem tableScatter_bound (r : Bool) {ε c : ℚ} (hc : 0 ≤ c) (hε : 0 < ε) :
    |(tableScatter r ε c : ℝ) - tableTransform r c| ≤ ε := by
  cases r
  · exact scatterExp_bound hc hε
  · simp [tableScatter,tableTransform,show 0 ≤ (ε:ℝ) by exact_mod_cast hε.le]

theorem rationalTableRate_error {I : Type} [Fintype I]
    (hImmse : GuoShamaiVerduVectorIMMSE2005) {r : Bool}
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hμ : CanonicalTableReceiver r μ)
    (p : I → ℚ) (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (b : I → Fin 2 → ℚ) {N : ℕ} (hN : 0 < N) {ε : ℚ} (hε : 0 < ε) :
    let ν := fadingTableLaw (fun i => (p i:ℝ)) (tableSymbol ∘ b)
    |(fadingAuxiliaryInformation μ (ν.map (fun y => (y,y)))).toReal -
      (rationalTableRate r p b N ε : ℝ)| ≤ 4*Fintype.card I/Real.sqrt N + ε := by
  let δ := ε/((momentAmplification N:ℚ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  have h₁ := table_coherent_error hImmse μ hμ.integrable hμ.transform
    (p := fun i => (p i:ℝ)) (fun i => by exact_mod_cast hp i)
    (by exact_mod_cast hp') (tableSymbol ∘ b) hN
  have h₂ := finitePlanePolynomial_rat_bound p hp hp' b
    (ψ := tableTransform r) (φ := tableScatter r δ) (δ := (δ:ℝ)) (by positivity)
    (fun _ hc => tableScatter_bound r hc hd) N
  have hδ : (momentAmplification N:ℝ)*δ ≤ ε := by
    unfold δ
    push_cast
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [show (0:ℝ) < ε by exact_mod_cast hε]
  have he : (planeParts ∘ tableSymbol ∘ b) = (fun i j => (b i j:ℝ)) := by
    funext i
    exact planeParts.apply_symm_apply _
  rw [he] at h₁
  dsimp only [rationalTableRate]
  rw [Rat.cast_sub,Rat.cast_one]
  refine (abs_sub_le _ _ _).trans (add_le_add h₁ ?_)
  rw [sub_sub_sub_cancel_right,abs_sub_comm]
  exact h₂.trans hδ

open Lean in
run_cmd do
  for decl in [``tableScatter,``rationalTableRate,``tableSymbol,``tableTransform,
      ``CanonicalTableReceiver,``CanonicalTableReceiver.integrable,
      ``CanonicalTableReceiver.transform,``rationalTableRate_error] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
