import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Conditional

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open MeasureTheory ProbabilityTheory Real Filter Topology
variable {n k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def indicatorOf (m : Word n) : Fin n → ℝ :=
  fun i => if m i then 1 else 0

noncomputable def rounded (m : Word n) (v w : ℝ) :=
  deviation (indicatorOf m) (count m) w (prefixSet n v)

theorem rounded_perm (hk : k ≤ n) (σ : Shuffle n) (v w : ℝ) :
    rounded (canonical n k ∘ σ) v w = deviation (slot n k ∘ σ) k w (prefixSet n v) := by
  unfold rounded
  rw [count_perm,canonical_count hk]
  have he : indicatorOf (canonical n k ∘ σ) = slot n k ∘ σ := by
    funext i
    simp [indicatorOf,slot,canonical,mark,initial]
  rw [he]

/-- The partial site can contribute zero or one point. This deterministic
inequality holds for every location of that point. -/
theorem boundary_error (m : Word n) (hn : 0 < n) {v w c : ℝ} (hw : 0 < w)
    (hv : v ∈ Set.Icc (0:ℝ) 1)
    (h0 : ∑ i ∈ prefixSet n v, indicatorOf m i ≤ c)
    (h1 : c ≤ (∑ i ∈ prefixSet n v, indicatorOf m i)+1) :
    |(c-count m*v)/w - rounded m v w| ≤ 1/w := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hcnt : count m ≤ n := by
    rw [←count_card]
    simpa using Fintype.card_subtype_le (fun i => m i = true)
  have hk : (count m:ℝ) ≤ n := by exact_mod_cast hcnt
  have hf : (prefixSet n v).card = ⌊v*n⌋₊ :=
    initial_card (Nat.floor_le_of_le (mul_le_of_le_one_left hp.le hv.2))
  have hh : (count m:ℝ)*v - (count m:ℝ)*(prefixSet n v).card/n ∈ Set.Icc (0:ℝ) 1 := by
    rw [hf]
    have h : (count m:ℝ)*v - (count m:ℝ)*⌊v*n⌋₊/n =
        (count m:ℝ)/n * (v*n-⌊v*n⌋₊) := by field_simp
    rw [h]
    have hl := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hv.1 hp.le))
    exact ⟨mul_nonneg (by positivity) hl,
      (mul_le_of_le_one_left hl ((div_le_one hp).mpr hk)).trans
        (by linarith [Nat.lt_floor_add_one (v*n)])⟩
  unfold rounded deviation
  rw [← sub_div,abs_div,abs_of_pos hw]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [hh.1,hh.2],
    by linarith [hh.1,hh.2]⟩) hw.le

noncomputable def roundedVector (m : Word n) (T w : ℝ) (u : ι → ℝ) :
    EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => rounded m (u i/T) w)

/-- Equality of conditional expectations for arbitrary tests on the rounded
vector. No null-event convention is needed because the slice is positive. -/
theorem rounded_conditional (p : Path) {T : ℝ} (hT : 0 < T) (u : ι → ℝ)
    {k : ℕ → ℕ} (hk : ∀ j, k j ≤ sites p T j) (j : ℕ) (hq : p.q j ∈ Interior)
    (f : EuclideanSpace ℝ ι → ℝ) :
    let A := experiment p hT u hk
    (∑ m, (if count m = k j then (masks hq (sites p T j)).pmf m else 0) *
      f (roundedVector m T (w p j) u)) / sliceMass hq (sites p T j) (k j) =
      ∫ z, f z ∂(countLaw A j : Measure (EuclideanSpace ℝ ι)) := by
  dsimp only
  rw [conditional_expectation hq (hk j),count_integral]
  congr 1
  funext σ
  apply congrArg f
  ext i
  exact rounded_perm (hk j) σ (u i/T) (w p j)

run_cmd do
  for result in #[``rounded_perm, ``boundary_error, ``rounded_conditional] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
