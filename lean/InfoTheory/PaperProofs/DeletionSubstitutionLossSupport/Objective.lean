import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LagSignal
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.AlignmentLimit
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.BridgeGrid
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.MixtureTest
import Mathlib.MeasureTheory.Measure.Prokhorov
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
variable {b m : ℕ} {δ s T : ℝ} {u : Fin b → ℝ}

abbrev Prior (b m : ℕ) := ProbabilityMeasure (Space b m)

noncomputable def objective (T δ s : ℝ) (u : Fin b → ℝ) (ν : Prior b m) :=
  divergence (ν : Measure (Space b m)) (signal δ s) +
    ∫ P : Space b m, alignment (bridge T u) id δ s P ∂(ν : Measure (Space b m))

theorem objective_continuous (T : ℝ) (u : Fin b → ℝ) (hδ : 0 ≤ δ) (hs : 0 < s) :
    Continuous (objective (m := m) T δ s u) := by
  let g : C(Space b m,ℝ) := ⟨alignment (bridge T u) id δ s,
    alignment_continuous hδ hs measurable_id (bridge_int T u)⟩
  have h₁ := divergence_continuous (signal_continuous (b := b) (m := m) δ s)
    (signal_bound hδ hs.le)
  exact h₁.add (ProbabilityMeasure.continuous_integral_continuousMap g)

theorem objective_min (T : ℝ) (u : Fin b → ℝ) (hδ : 0 ≤ δ) (hs : 0 < s) :
    ∃ ν : Prior b m, ∀ η : Prior b m, objective T δ s u ν ≤ objective T δ s u η := by
  haveI : Nonempty (Prior b m) := ⟨⟨Measure.dirac default,inferInstance⟩⟩
  obtain ⟨ν,_,hv⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := Prior b m))
    (objective_continuous T u hδ hs).continuousOn
  exact ⟨ν,fun η => hv (Set.mem_univ η)⟩

def width (T : ℕ) := T^26-1
def cells (T : ℕ) := T^57
noncomputable def starts (T : ℕ) (i : Fin (cells T)) := (i.val:ℝ)*cell T

theorem width_eq {T : ℕ} (hT : 2 ≤ T) : width T + 1 = T^26 :=
  Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega)))

theorem grid_size {T : ℕ} (hT : 2 ≤ T) :
    (cells T:ℝ)*cell T = T ∧ ((width T:ℝ)+1)*lag T = (T:ℝ)^2 := by
  have hp : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  unfold cells lag cell
  rw [← Nat.cast_succ,Nat.succ_eq_add_one,width_eq hT]
  push_cast
  constructor <;> field_simp

theorem starts_range {T : ℕ} (hT : 2 ≤ T) (i : Fin (cells T)) :
    starts T i ∈ Set.Icc 0 (T:ℝ) := by
  have hs : 0 ≤ cell T := by unfold cell; positivity
  exact ⟨mul_nonneg (by positivity) hs,(mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr i.isLt.le) hs).trans_eq (grid_size hT).1⟩

noncomputable def cost (T : ℕ) : Prior (cells T) (width T) → ℝ :=
  objective T (cell T) (lag T) (starts T)

noncomputable def value (T : ℕ) := (⨅ ν, cost T ν)/(T:ℝ)

theorem value_attained {T : ℕ} (hT : 2 ≤ T) :
    ∃ ν, value T = cost T ν/(T:ℝ) ∧ ∀ η, cost T ν ≤ cost T η := by
  have hp : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  obtain ⟨ν,hν⟩ := objective_min (m := width T) T (starts T)
    (show 0 ≤ cell T by unfold cell; positivity) (show 0 < lag T by unfold lag; positivity)
  refine ⟨ν,?_,hν⟩
  have he : (⨅ η, cost T η) = cost T ν := ciInf_eq_of_forall_ge_of_forall_gt_exists_lt hν (fun y hy => ⟨ν,hy⟩)
  rw [value,he]

run_cmd do
  for result in #[``objective_continuous, ``objective_min, ``width_eq, ``grid_size, ``starts_range, ``value_attained] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
