module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent

/-- Abstract finite-block test family: nonzero tests with strictly positive worst-case success.
`level` and `cost` are minus the natural log of type-II size and type-I success, divided by `n`.
Scaling down by `exp(-n * d)` raises both exponents by `d`. -/
structure Tests (T : Type*) (c : ℝ) where
  level : T → ℝ
  cost : T → ℝ
  cap : 0 ≤ c
  nonneg : ∀ x, 0 ≤ cost x
  identity : ∃ x, 0 ≤ level x ∧ cost x = 0
  down : ∀ x d, 0 ≤ d → ∃ y, level y = level x + d ∧ cost y = cost x + d
  up : ∀ x d, 0 ≤ d → c + d ≤ level x →
    ∃ y, level y = level x - d ∧ cost y = cost x - d
  attained : ∀ r : ℝ, ∃ x, r ≤ level x ∧ ∀ y, r ≤ level y → cost x ≤ cost y

namespace Tests
variable {T : Type*} {c : ℝ} (A : Tests T c)

def best (r : ℝ) : T := Classical.choose (A.attained r)
def s (r : ℝ) : ℝ := A.cost (A.best r)

theorem feasible (r : ℝ) : r ≤ A.level (A.best r) :=
  (Classical.choose_spec (A.attained r)).1

theorem minimum {r : ℝ} (x : T) (hx : r ≤ A.level x) : A.s r ≤ A.cost x :=
  (Classical.choose_spec (A.attained r)).2 x hx

theorem left_flat {r : ℝ} (hr : r ≤ 0) : A.s r = 0 := by
  obtain ⟨x, hx, hc⟩ := A.identity
  exact le_antisymm ((A.minimum x (hr.trans hx)).trans_eq hc) (A.nonneg _)

theorem mono : Monotone A.s :=
  fun _ y h => A.minimum (A.best y) (h.trans (A.feasible y))

theorem increment {x y : ℝ} (h : x ≤ y) : A.s y - A.s x ≤ y - x := by
  obtain ⟨u, hu, hc⟩ := A.down (A.best x) (y - x) (sub_nonneg.mpr h)
  have hf : y ≤ A.level u := by linarith only [hu, A.feasible x]
  have he : A.s y ≤ A.s x + (y - x) := (A.minimum u hf).trans_eq hc
  linarith

theorem bounds (r : ℝ) : A.s r ∈ Set.Icc 0 (max r 0) := by
  refine ⟨A.nonneg _, ?_⟩
  rcases le_total r 0 with h | h
  · rw [A.left_flat h]; exact le_max_right _ _
  · rw [max_eq_left h]
    simpa only [A.left_flat (le_refl 0), sub_zero] using A.increment h

theorem lip : LipschitzWith 1 A.s := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (A.mono h)), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [A.increment h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (A.mono h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact A.increment h

theorem saturation {r : ℝ} (h : c ≤ r) : A.s r = A.s c + (r - c) := by
  obtain ⟨u, hu, hc⟩ := A.up (A.best r) (r - c) (sub_nonneg.mpr h)
    (by linarith only [A.feasible r])
  have hf : c ≤ A.level u := by linarith only [hu, A.feasible r]
  have he : A.s c ≤ A.s r - (r - c) := (A.minimum u hf).trans_eq hc
  linarith only [he, A.increment h]

def dual (t : ℝ) : ℝ := sSup (Set.range fun r => t * r - A.s r)

/-- Attainment over all real rates, localized to `[0, c]`, even at `t = 0, 1`. -/
theorem support {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x ∈ Set.Icc 0 c, A.dual t = t * x - A.s x ∧
      ∀ r, t * r - A.s r ≤ t * x - A.s x := by
  have hf : Continuous (fun r => t * r - A.s r) :=
    (continuous_const.mul continuous_id).sub A.lip.continuous
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr A.cap) hf.continuousOn
  have hall (r : ℝ) : t * r - A.s r ≤ t * x - A.s x := by
    rcases le_total r 0 with hr | hr
    · refine le_trans ?_ (hmax (show (0 : ℝ) ∈ Set.Icc 0 c from ⟨le_rfl, A.cap⟩))
      dsimp only
      rw [A.left_flat hr, A.left_flat (le_refl 0)]
      simpa using mul_nonpos_of_nonneg_of_nonpos ht.1 hr
    rcases le_total r c with h | h
    · exact hmax ⟨hr, h⟩
    refine le_trans ?_ (hmax (show c ∈ Set.Icc 0 c from ⟨A.cap, le_rfl⟩))
    dsimp only
    rw [A.saturation h]
    linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]
  refine ⟨x, hx, ?_, hall⟩
  apply IsGreatest.csSup_eq
  refine ⟨⟨x, rfl⟩, ?_⟩
  rintro _ ⟨r, rfl⟩
  exact hall r

theorem dual_increment {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (h : u ≤ v) :
    0 ≤ A.dual v - A.dual u ∧ A.dual v - A.dual u ≤ c * (v - u) := by
  obtain ⟨x, hx, h₁, h₂⟩ := A.support hu
  obtain ⟨y, hy, h₃, h₄⟩ := A.support hv
  constructor
  · linarith only [h₁, h₃, h₄ x, mul_nonneg (sub_nonneg.mpr h) hx.1]
  · linarith only [h₁, h₃, h₂ y, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy.2)]

end Tests
end InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent
end
