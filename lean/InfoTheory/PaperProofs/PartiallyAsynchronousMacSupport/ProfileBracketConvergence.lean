import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileRationalObjectives

/-! Two-sided rational profile brackets and convergence at a common integer stage. -/

open InfoTheory Filter
open scoped Topology

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-- Start the bin grid at a width valid for every positive numerator with denominator `b`. -/
def rationalProfileStageIndex (b k : ℕ) : ℕ := k + (2 * b + 3) + 1

theorem rationalProfileStageIndex_pos (b k : ℕ) : 0 < rationalProfileStageIndex b k :=
  Nat.succ_pos _

theorem rationalProfileStageIndex_large {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    2 / min ((a : ℝ) / b) (1 / 2) ≤ (rationalProfileStageIndex b k : ℝ) := by
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  let t : ℝ := rationalProfileStageIndex b k
  have ht0 : 0 ≤ t := by positivity
  have ht2b : 2 * (b : ℝ) ≤ t := by
    dsimp [t, rationalProfileStageIndex]
    push_cast
    linarith
  have ht4 : 4 ≤ t := by
    dsimp [t, rationalProfileStageIndex]
    push_cast
    linarith
  change 2 / min ((a : ℝ) / b) (1 / 2) ≤ t
  by_cases h : (a : ℝ) / b ≤ 1 / 2
  · rw [min_eq_left h, div_le_iff₀ (by positivity : 0 < (a : ℝ) / b),
      ← mul_div_assoc, le_div_iff₀ hbR]
    exact ht2b.trans (le_mul_of_one_le_right ht0 haR)
  · rw [min_eq_right (le_of_not_ge h)]
    norm_num
    exact ht4

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
variable [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
variable [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- The exact finite lower profile objective at the common stage. -/
noncomputable def profileStageLowerValue (W : MACChannel X₁ X₂ Y) (w₁ w₂ : ℝ)
    (a b : ℕ) (hb : 0 < b) (k : ℕ) : ℝ :=
  profileLowerGrid W w₁ w₂ a b (rationalProfileStageIndex b k) hb
    (rationalProfileStageIndex_pos b k)

/-- The continuous upper profile objective at the common stage. -/
noncomputable def profileStageUpperValue (W : MACChannel X₁ X₂ Y) (w₁ w₂ : ℝ)
    (a b k : ℕ) : ℝ :=
  profileUpperApprox W ((a : ℝ) / b) w₁ w₂ (rationalProfileStageIndex b k)
    (rationalProfileStageIndex_pos b k)

/-- Evaluate the certified lower and upper profile approximations at the same stage. -/
def rationalProfileStageBrackets (w : (X₁ × X₂) → Y → ℚ) (w₁ w₂ : ℚ)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (k : ℕ) : ℚ × ℚ :=
  let t := rationalProfileStageIndex b k
  let ht := rationalProfileStageIndex_pos b k
  let hne := profileUpperBins_nonempty ha hb ht (rationalProfileStageIndex_large ha hb k)
  (rationalProfileLowerBracket w w₁ w₂ a b t hb ht,
    rationalProfileUpperBracket w w₁ w₂ ht hne)

omit [DecidableEq Y] in
/-- Any correctly rounded stage evaluations enclose the optimum with vanishing width. -/
theorem profileStageBrackets_of_bounds (W : MACChannel X₁ X₂ Y) {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (lower upper : ℕ → ℝ)
    (hLower : ∀ k,
      profileStageLowerValue W w₁ w₂ a b (ha.trans hab) k - 1 / (rationalProfileStageIndex b k : ℝ) ≤
        lower k ∧ lower k ≤ profileStageLowerValue W w₁ w₂ a b (ha.trans hab) k)
    (hUpper : ∀ k, profileStageUpperValue W w₁ w₂ a b k ≤ upper k ∧
      upper k ≤ profileStageUpperValue W w₁ w₂ a b k + 1 / (rationalProfileStageIndex b k : ℝ)) :
    let U := profileUpperBound W ((a : ℝ) / b) w₁ w₂
    (∀ k, lower k ≤ U ∧ U ≤ upper k) ∧
      Tendsto (fun k => upper k - lower k) atTop (𝓝 0) := by
  let hb := ha.trans hab
  let α : ℝ := (a : ℝ) / b
  let U := profileUpperBound W α w₁ w₂
  let t := rationalProfileStageIndex b
  let L := profileStageLowerValue W w₁ w₂ a b hb
  let H := profileStageUpperValue W w₁ w₂ a b
  let e : ℕ → ℝ := fun k => 1 / (t k : ℝ)
  have hα0 : 0 < α := by dsimp [α]; positivity
  have hα1 : α < 1 := by
    dsimp [α]
    exact (div_lt_one (by positivity)).2 (by exact_mod_cast hab)
  have hL := theorem2_lower_grid_sandwich W hw₁ hw₂ ha hb
  have hH := theorem2_upper_approx_sandwich W hα0 hα1 hw₁ hw₂
  have hshift := tendsto_add_atTop_nat (2 * b + 3)
  have hLlim : Tendsto L atTop (𝓝 U) := hL.2.comp hshift
  have hHlim : Tendsto H atTop (𝓝 U) := hH.2.comp hshift
  have helim : Tendsto e atTop (𝓝 0) := by
    simpa [e, t, rationalProfileStageIndex, Function.comp_def, Nat.cast_succ] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hshift
  have hlo : Tendsto lower atTop (𝓝 U) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using hLlim.sub helim) hLlim
      (fun k => (hLower k).1) (fun k => (hLower k).2)
  have hhi : Tendsto upper atTop (𝓝 U) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hHlim
      (by simpa only [add_zero] using hHlim.add helim)
      (fun k => (hUpper k).1) (fun k => (hUpper k).2)
  refine ⟨fun k => ⟨(hLower k).2.trans (hL.1 (t k) (rationalProfileStageIndex_pos b k)),
    (hH.1 (t k) (rationalProfileStageIndex_pos b k) (rationalProfileStageIndex_large ha hb k)).trans
      (hUpper k).1⟩, ?_⟩
  simpa only [sub_self] using hhi.sub hlo

/-- The executable rational evaluations supply convergent stage certificates. -/
theorem rationalProfileStageBrackets_spec (W : MACChannel X₁ X₂ Y) {w : (X₁ × X₂) → Y → ℚ}
    (hw : ∀ xy y, (w xy y : ℝ) = W.trans xy y) {w₁ w₂ : ℚ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    let hb := ha.trans hab
    let U := profileUpperBound W ((a : ℝ) / b) (w₁ : ℝ) (w₂ : ℝ)
    let lower : ℕ → ℝ := fun k => (rationalProfileStageBrackets w w₁ w₂ a b ha hb k).1
    let upper : ℕ → ℝ := fun k => (rationalProfileStageBrackets w w₁ w₂ a b ha hb k).2
    (∀ k, lower k ≤ U ∧ U ≤ upper k) ∧
      Tendsto (fun k => upper k - lower k) atTop (𝓝 0) := by
  have hw₁' : 0 < (w₁ : ℝ) := by exact_mod_cast hw₁
  have hw₂' : 0 < (w₂ : ℝ) := by exact_mod_cast hw₂
  refine profileStageBrackets_of_bounds W hw₁' hw₂' ha hab _ _ (fun k => ?_) (fun k => ?_)
  · exact rationalProfileLowerBracket_bounds W hw hw₁ hw₂ (ha.trans hab)
      (rationalProfileStageIndex_pos b k)
  · exact rationalProfileUpperBracket_bounds W hw hw₁ hw₂ (rationalProfileStageIndex_pos b k)
      (profileUpperBins_nonempty ha (ha.trans hab) (rationalProfileStageIndex_pos b k)
        (rationalProfileStageIndex_large ha (ha.trans hab) k))

run_cmd do
  for decl in #[``rationalProfileStageIndex_large, ``profileStageBrackets_of_bounds,
      ``rationalProfileStageBrackets_spec] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
