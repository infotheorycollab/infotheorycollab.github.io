import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileGridDelays
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileGridContinuity

/-! The exact finite lower approximations in Theorem 2(2). -/

open MeasureTheory Filter Topology

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

private lemma weightPos {w₁ w₂ : ℝ} (h₁ : 0 < w₁) (h₂ : 0 < w₂) (S : SubsetId) :
    0 < weightSum S w₁ w₂ := by
  cases S
  · exact h₁
  · exact h₂
  · exact add_pos h₁ h₂

private lemma minWeight_le {w₁ w₂ : ℝ} (h₂ : 0 < w₂) (S : SubsetId) :
    min w₁ w₂ ≤ weightSum S w₁ w₂ := by
  cases S
  · exact min_le_left _ _
  · exact min_le_right _ _
  · exact (min_le_left _ _).trans (by change w₁ ≤ w₁ + w₂; linarith)

/-- Number of equal phase cells in the lower grid for `α = a/b`. -/
def profileLowerCells (b t : ℕ) : ℕ := 2 * t * b

lemma profileLowerCells_pos {b t : ℕ} (hb : 0 < b) (ht : 0 < t) :
    0 < profileLowerCells b t := by
  unfold profileLowerCells
  positivity

/-- Integer delay radius for the lower grid, after clipping the delay band to half a circle. -/
def profileLowerRadius (a b t : ℕ) : ℕ := min (2 * t * a) (t * b)

lemma profileLowerRadius_div {a b t : ℕ} (hb : 0 < b) (ht : 0 < t) :
    (profileLowerRadius a b t : ℝ) / (profileLowerCells b t : ℝ) =
      min ((a : ℝ) / b) (1 / 2) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  unfold profileLowerRadius profileLowerCells
  push_cast
  rw [← min_div_div_right (by positivity : (0 : ℝ) ≤ 2 * (t : ℝ) * b)]
  congr 1 <;> field_simp

/-- The phase score before taking the supremum over all measurable profiles. -/
noncomputable def phaseProfileScore (W : MACChannel X₁ X₂ Y) (α w₁ w₂ : ℝ)
    (p : PhaseProfile X₁) (q : PhaseProfile X₂) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
    sInf { v : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧
      v = (1 / weightSum S w₁ w₂) * profileIntegral W S p q δ })

/-- Finite delay and subset minimum for one pair of lower grid profiles. -/
noncomputable def profileLowerGridScore (W : MACChannel X₁ X₂ Y) (w₁ w₂ : ℝ)
    {m t : ℕ} (hm : 0 < m) (ht : 0 < t) (d : ℕ)
    (p : Fin m → SimplexCounts X₁ t) (q : Fin m → SimplexCounts X₂ t) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun S : SubsetId =>
    (profileGridDelays d).inf' (profileGridDelays_nonempty d) fun s =>
      (1 / weightSum S w₁ w₂) *
        profileGridDelay hm W S (fun j => (p j).toProbDist ht) (fun j => (q j).toProbDist ht) s

/-- Each finite lower grid profile has exactly its continuum score. -/
theorem profileLowerGridScore_eq (W : MACChannel X₁ X₂ Y) (w₁ w₂ : ℝ)
    {a b t : ℕ} (hb : 0 < b) (ht : 0 < t)
    (p : Fin (profileLowerCells b t) → SimplexCounts X₁ t)
    (q : Fin (profileLowerCells b t) → SimplexCounts X₂ t) :
    profileLowerGridScore W w₁ w₂ (profileLowerCells_pos hb ht) ht (profileLowerRadius a b t) p q =
      phaseProfileScore W ((a : ℝ) / b) w₁ w₂
        (stepPhaseProfile (profileLowerCells_pos hb ht) (fun j => (p j).toProbDist ht))
        (stepPhaseProfile (profileLowerCells_pos hb ht) (fun j => (q j).toProbDist ht)) := by
  unfold profileLowerGridScore phaseProfileScore
  refine Finset.inf'_congr Finset.univ_nonempty rfl fun S _ => ?_
  rw [profileScore_clip_delays, ← profileLowerRadius_div (a := a) hb ht, profileIntegral_inf_eq_grid]

variable [DecidableEq X₁] [DecidableEq X₂] [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- The finite real maximum `L_t` over all profiles on `2*t*b` cells with mesh `1/t`. -/
noncomputable def profileLowerGrid (W : MACChannel X₁ X₂ Y) (w₁ w₂ : ℝ)
    (a b t : ℕ) (hb : 0 < b) (ht : 0 < t) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun pq : (Fin (profileLowerCells b t) → SimplexCounts X₁ t) ×
        (Fin (profileLowerCells b t) → SimplexCounts X₂ t) =>
      profileLowerGridScore W w₁ w₂ (profileLowerCells_pos hb ht) ht (profileLowerRadius a b t) pq.1 pq.2)

lemma profileLowerGrid_le (W : MACChannel X₁ X₂ Y) {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) {a b t : ℕ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    profileLowerGrid W w₁ w₂ a b t hb ht ≤ profileUpperBound W ((a : ℝ) / b) w₁ w₂ := by
  unfold profileLowerGrid
  refine Finset.sup'_le _ _ fun pq _ => ?_
  rw [profileLowerGridScore_eq W w₁ w₂ hb ht]
  exact le_csSup (profileUpperBound_bddAbove W (by positivity) hw₁ hw₂) ⟨_, _, rfl⟩

/-- Exact lower approximants tend to the continuum optimum as the mesh is refined. -/
theorem theorem2_lower_grid_sandwich (W : MACChannel X₁ X₂ Y) {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (∀ t (ht : 0 < t), profileLowerGrid W w₁ w₂ a b t hb ht ≤ profileUpperBound W ((a : ℝ) / b) w₁ w₂) ∧
    Tendsto (fun k : ℕ => profileLowerGrid W w₁ w₂ a b (k + 1) hb (Nat.succ_pos k)) atTop
      (𝓝 (profileUpperBound W ((a : ℝ) / b) w₁ w₂)) := by
  refine ⟨fun _ ht => profileLowerGrid_le W hw₁ hw₂ ha hb ht, ?_⟩
  let α : ℝ := (a : ℝ) / b
  let U := profileUpperBound W α w₁ w₂
  let w := min w₁ w₂
  have hα : 0 < α := by dsimp [α]; positivity
  have hw : 0 < w := lt_min hw₁ hw₂
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η := ε * w / 4
  have hη : 0 < η := by positivity
  have hne : { v : ℝ | ∃ (p : PhaseProfile X₁) (q : PhaseProfile X₂),
      v = phaseProfileScore W α w₁ w₂ p q }.Nonempty :=
    ⟨_, ⟨⟨fun _ => ProbDist.uniform, fun _ => rfl, fun _ => measurable_const⟩,
      ⟨fun _ => ProbDist.uniform, fun _ => rfl, fun _ => measurable_const⟩, rfl⟩⟩
  obtain ⟨v, ⟨p, q, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hne (show U - ε / 2 < U by linarith)
  have hcont := (continuous_profileGridModulus (X₁ := X₁) (X₂ := X₂) (Y := Y)).continuousAt
    (x := (0 : ℝ))
  obtain ⟨r₀, hr₀, hrmod⟩ := (Metric.continuousAt_iff.mp hcont) η hη
  let r := min (1 / 4) (r₀ / 2)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr₂ : 2 * r ≤ 1 / 2 := by linarith [min_le_left (1 / 4) (r₀ / 2)]
  have hmod : profileGridModulus X₁ X₂ Y r ≤ η := by
    have hdr : dist r (0 : ℝ) < r₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr]
      linarith [min_le_right (1 / 4) (r₀ / 2)]
    have he := hrmod hdr
    rw [Real.dist_eq, profileGridModulus_zero, sub_zero] at he
    exact (le_abs_self _).trans he.le
  choose N hN using fun S : SubsetId => profileIntegral_cellAvg_tendstoUniformly W S p q η hη
  obtain ⟨K, hK⟩ := exists_nat_ge (max (Fintype.card X₁ : ℝ) (Fintype.card X₂ : ℝ) / r)
  refine ⟨max K (Finset.univ.sup N), fun k hk => ?_⟩
  let t := k + 1
  have ht : 0 < t := Nat.succ_pos k
  let m := profileLowerCells b t
  have hm : 0 < m := profileLowerCells_pos hb ht
  have htm : t ≤ m := by
    calc
      t ≤ t * (2 * b) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = m := by dsimp [m, profileLowerCells]; ring
  have hNt (S : SubsetId) : N S ≤ m :=
    (Finset.le_sup (Finset.mem_univ S)).trans
      ((le_max_right K _).trans (hk.trans ((Nat.le_succ k).trans htm)))
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hcard : max (Fintype.card X₁ : ℝ) (Fintype.card X₂ : ℝ) ≤ r * t := by
    have hKt : (K : ℝ) ≤ t := by
      exact_mod_cast (le_max_left K (Finset.univ.sup N)).trans (hk.trans (Nat.le_succ k))
    have h := (div_le_iff₀ hr).mp (hK.trans hKt)
    linarith [h]
  have hpδ : (Fintype.card X₁ : ℝ) / t ≤ r :=
    (div_le_iff₀ ht').mpr (by linarith [(le_max_left (Fintype.card X₁ : ℝ) (Fintype.card X₂ : ℝ)).trans hcard])
  have hqδ : (Fintype.card X₂ : ℝ) / t ≤ r :=
    (div_le_iff₀ ht').mpr (by linarith [(le_max_right (Fintype.card X₁ : ℝ) (Fintype.card X₂ : ℝ)).trans hcard])
  let pAvg := cellAvgDist hm p
  let qAvg := cellAvgDist hm q
  let x₁ := Classical.arbitrary X₁
  let x₂ := Classical.arbitrary X₂
  let pᵣ := fun j => simplexRound x₁ (pAvg j) t
  let qᵣ := fun j => simplexRound x₂ (qAvg j) t
  let P := stepPhaseProfile hm (fun j => (pᵣ j).toProbDist ht)
  let Q := stepPhaseProfile hm (fun j => (qᵣ j).toProbDist ht)
  have happrox (S : SubsetId) (δ : ℝ) :
      |profileIntegral W S P Q δ - profileIntegral W S p q δ| ≤ 2 * η := by
    have hstep : |profileIntegral W S (cellAvgProfile hm p) (cellAvgProfile hm q) δ -
        profileIntegral W S P Q δ| ≤ η :=
      (profileIntegral_abs_sub_le_of_tvDistance W S _ _ _ _
        (fun x => (stepPhaseProfile_rounding_tvDistance hm ht x₁ pAvg x).trans hpδ)
        (fun x => (stepPhaseProfile_rounding_tvDistance hm ht x₂ qAvg x).trans hqδ)
        hr₂ δ).trans hmod
    have hcell := hN S m hm (hNt S) δ
    rw [abs_le] at hstep hcell ⊢
    constructor <;> linarith
  have hbound (S : SubsetId) (δ : ℝ) (hδ : |δ| ≤ α) :
      phaseProfileScore W α w₁ w₂ p q ≤ (1 / weightSum S w₁ w₂) * profileIntegral W S p q δ := by
    unfold phaseProfileScore
    refine (Finset.inf'_le _ (Finset.mem_univ S)).trans (csInf_le ?_ ⟨δ, hδ, rfl⟩)
    refine ⟨0, ?_⟩
    rintro _ ⟨δ', _, rfl⟩
    exact mul_nonneg (by positivity [weightPos hw₁ hw₂ S])
      (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => macF_S_nonneg W S _ _)
  have hlt : U - ε < profileLowerGrid W w₁ w₂ a b t hb ht := by
    unfold profileLowerGrid
    refine lt_of_lt_of_le ?_ (Finset.le_sup' _ (Finset.mem_univ (pᵣ, qᵣ)))
    unfold profileLowerGridScore
    rw [Finset.lt_inf'_iff]
    intro S _
    rw [Finset.lt_inf'_iff]
    intro s hs
    have hδ : |(s : ℝ) / m| ≤ α := by
      have hs' := Finset.mem_Icc.mp hs
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      calc
        _ ≤ (profileLowerRadius a b t : ℝ) / m := by
          rw [abs_div, abs_of_pos hm', div_le_div_iff_of_pos_right hm', abs_le]
          exact ⟨by exact_mod_cast hs'.1, by exact_mod_cast hs'.2⟩
        _ = min α (1 / 2) := profileLowerRadius_div hb ht
        _ ≤ α := min_le_left _ _
    have hS := weightPos hw₁ hw₂ S
    have he := (abs_le.mp (happrox S ((s : ℝ) / m))).1
    have hv' := (le_div_iff₀ hS).mp (by
      simpa only [one_div_mul_eq_div] using hbound S ((s : ℝ) / m) hδ)
    have hpos : ε / 2 * w ≤ ε / 2 * weightSum S w₁ w₂ :=
      mul_le_mul_of_nonneg_left (minWeight_le hw₂ S) (by positivity)
    have hv'' := mul_lt_mul_of_pos_right hv hS
    rw [← profileIntegral_eq_gridDelay, one_div_mul_eq_div, lt_div_iff₀ hS]
    dsimp [η] at he
    linarith
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (profileLowerGrid_le W hw₁ hw₂ ha hb ht))]
  linarith

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``InfoTheory.PaperProofs.PartiallyAsynchronousMac.profileLowerGridScore_eq,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem2_lower_grid_sandwich] do
    for ax in ← Lean.collectAxioms name do
      if ax ∉ allowed then
        throwError "Non-standard axiom {ax} in {name}"
