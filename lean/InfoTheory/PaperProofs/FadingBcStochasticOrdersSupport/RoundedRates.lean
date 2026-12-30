import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GridRounding

/-! Information changes due to the two simultaneous rounding operations. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {I J : Type} [Fintype I] [Fintype J]

theorem tableInfo_change (hImmse : GuoShamaiVerduVectorIMMSE2005) {r : Bool}
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hμ : CanonicalTableReceiver r μ)
    (b : I → Fin 2 → ℚ) {w a : J → ℝ} {p q : J → I → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hw' : ∑ j, w j = 1)
    (ha : ∀ j, 0 ≤ a j) (ha' : ∑ j, a j = 1)
    (hp : ∀ j i, 0 ≤ p j i) (hp' : ∀ j, ∑ i, p j i = 1)
    (hq : ∀ j i, 0 ≤ q j i) (hq' : ∀ j, ∑ i, q j i = 1)
    {B τ : ℚ} (hB : 0 ≤ B) (ht : 0 < τ) (hb : ∀ i, tableEnergy (b i) ≤ B)
    {D : ℕ} (hd : D = simplexPrecision (tableOrder (Fintype.card I) τ) (Fintype.card I)
      (Fintype.card J) B τ)
    (ha₁ : (∑ j, |w j - a j|) ≤ 2*Fintype.card J/(D:ℝ))
    (hq₁ : ∀ j, (∑ i, |p j i - q j i|) ≤ 2*Fintype.card I/(D:ℝ)) :
    |tableInfo μ (tableMix w p) b - tableInfo μ (tableMix a q) b| ≤ 3*τ ∧
    |(∑ j, w j * tableInfo μ (p j) b) - ∑ j, a j * tableInfo μ (q j) b| ≤ 3*τ := by
  let N := tableOrder (Fintype.card I) τ
  let δ := 2*Fintype.card I/(D:ℝ)
  let d := 2*Fintype.card J/(D:ℝ)
  have hN : 0 < N := Nat.succ_pos _
  have hn : 4*(Fintype.card I:ℝ)/Real.sqrt N ≤ τ := tableOrder_bound _ ht
  have hB' : 0 ≤ (B:ℝ) := by exact_mod_cast hB
  have hD : 2*N*(δ+d) ≤ τ ∧ 2*N*δ+d*(B:ℝ) ≤ τ := by
    unfold δ d
    rw [hd]
    exact simplexPrecision_bound N _ _ hB ht
  constructor
  · have h₁ : ∀ i, 0 ≤ tableMix w p i :=
      fun i => sum_nonneg fun j _ => mul_nonneg (hw j) (hp j i)
    have h₂ : ∀ i, 0 ≤ tableMix a q i :=
      fun i => sum_nonneg fun j _ => mul_nonneg (ha j) (hq j i)
    have h₃ := (tableMix_abs_change (b := a) hw hw' hq hq' hq₁).trans
      (add_le_add le_rfl ha₁)
    refine (tableInfo_continuity hImmse μ hμ h₁ (tableMix_total hw' hp') h₂
      (tableMix_total ha' hq') b hN).trans ?_
    have h₄ := (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2*(N:ℝ))).trans hD.1
    linarith only [hn,h₄]
  · have he (j) : |tableInfo μ (p j) b - tableInfo μ (q j) b| ≤ 2*τ+2*N*δ := by
      refine (tableInfo_continuity hImmse μ hμ (hp j) (hp' j) (hq j) (hq' j) b hN).trans ?_
      have h := mul_le_mul_of_nonneg_left (show (∑ i, |p j i - q j i|) ≤ δ from hq₁ j)
        (by positivity : 0 ≤ 2*(N:ℝ))
      linarith only [h,hn]
    have he' (j) : |tableInfo μ (q j) b| ≤ B :=
      tableInfo_le hImmse μ hμ (hq j) (hq' j) (fun i => by exact_mod_cast hb i)
    refine (average_abs_change (b := a) hw hw' he he').trans ?_
    have h := mul_le_mul_of_nonneg_right (show (∑ j, |w j - a j|) ≤ d from ha₁) hB'
    linarith only [h,hD.2]

open Lean in
run_cmd do
  for decl in [``tableInfo_change] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
