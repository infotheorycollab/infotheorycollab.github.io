import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TableEvaluations

/-! First round each input row, then round the auxiliary weights using
the rounded row energies as costs. The exact feasibility filter keeps
the resulting table. -/

open Finset
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem tableGrid_round {w : J → ℝ} {p : J → I → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hw' : ∑ j, w j = 1)
    (hp : ∀ j i, 0 ≤ p j i) (hp' : ∀ j, ∑ i, p j i = 1)
    (b : I → Fin 2 → ℚ) {P : ℚ}
    (hc : ∑ i, tableMix w p i * (tableEnergy (b i):ℝ) ≤ P)
    {D : ℕ} (hD : 0 < D) :
    ∃ (a : J → ℚ) (q : J → I → ℚ), (a,q) ∈ tableGrid I J D b P ∧
      (∑ j, |w j - (a j:ℝ)|) ≤ 2*Fintype.card J/(D:ℝ) ∧
      ∀ j, (∑ i, |p j i - (q j i:ℝ)|) ≤ 2*Fintype.card I/(D:ℝ) := by
  let c := fun i => (tableEnergy (b i):ℝ)
  choose q hq he hq' using fun j => simplexGrid_round hD (hp j) (hp' j) c
  let t := fun j => ∑ i, (q j i:ℝ)*c i
  obtain ⟨a,ha,ha',ha''⟩ := simplexGrid_round hD hw hw' t
  refine ⟨a,q,tableGrid_mem.mpr ⟨⟨ha,hq⟩,?_⟩,ha'',hq'⟩
  have h : (∑ i, ((tableMix a q i:ℚ):ℝ)*c i) ≤ P := by
    change ∑ i, (fun k => ((tableMix a q k:ℚ):ℝ)) i*c i ≤ P
    rw [tableMix_cast,tableMix_cost]
    rw [tableMix_cost] at hc
    exact ha'.trans ((sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (he j) (hw j)).trans hc)
  unfold c at h
  exact_mod_cast h

open Lean in
run_cmd do
  let decl := ``tableGrid_round
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
