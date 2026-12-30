import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaBulkAssembly

/-!
# Weighted log-ratio mass on fractional root windows
-/

open scoped Classical
open Finset

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Summing the unit-cell log bound costs at most a constant times the root
width on any fixed fractional window strictly between the two boundaries. -/
theorem fractional_root_log_mass_le {lam₀ l r : ℝ}
    (hlam : 0 ≤ lam₀) (hl : 0 < l) (hlr : l ≤ r) (hr : r < 1) :
    ∃ R₀ K : ℝ, 1 ≤ R₀ ∧ 0 < K ∧
      ∀ {A : ℝ}, 0 < A → ∀ opt : ShamaiOptimizer lam₀ A,
        let R := 2 * Real.sqrt (A + lam₀)
        R₀ ≤ R → ∀ S : Finset ℕ,
          (∀ y ∈ S, l * R ≤ rootCoord (y : ℝ) ∧ rootCoord (y : ℝ) ≤ r * R) →
          ∑ y ∈ S, digammaWeight y * |opt.logRatio y| ≤ K * R := by
  obtain ⟨M, hM, hdom⟩ := exists_global_dom_const
  let R₀ := max 1 (max ((2 * Real.sqrt lam₀ + 2) / l) (1 / (1 - r)))
  let K := 4 * Real.exp 4 * Real.log M
  have hlog : 0 < Real.log M := Real.log_pos hM
  refine ⟨R₀, K, le_max_left _ _, by dsimp [K]; positivity, ?_⟩
  intro A hA opt R hR₀ S hS
  have hR₁ : 1 ≤ R := (le_max_left _ _).trans hR₀
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hlow : 2 * Real.sqrt lam₀ + 2 ≤ l * R := by
    rw [mul_comm l R, ← div_le_iff₀ hl]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hR₀
  have hhigh : r * R + 1 ≤ R := by
    have h := ((le_max_right _ _).trans (le_max_right _ _)).trans hR₀
    change 1 / (1 - r) ≤ R at h
    have h' := (div_le_iff₀ (show 0 < 1 - r by linarith)).mp h
    nlinarith only [h']
  let cell := fun y : ℕ => Nat.floor (rootCoord (y : ℝ))
  let J := Finset.Icc (Nat.floor (l * R)) (Nat.floor (r * R))
  have hcellJ (y : ℕ) (hy : y ∈ S) : cell y ∈ J :=
    Finset.mem_Icc.mpr ⟨Nat.floor_mono (hS y hy).1, Nat.floor_mono (hS y hy).2⟩
  have hJ (j : ℕ) (hj : j ∈ J) :
      2 ≤ j ∧ lam₀ ≤ ((j : ℝ) + 1 / 2) ^ 2 / 4 ∧ ((j : ℝ) + 1 / 2) ^ 2 / 4 ≤ A + lam₀ := by
    have hfl := Nat.lt_floor_add_one (l * R)
    have hleft : l * R < (j : ℝ) + 1 :=
      hfl.trans_le (add_le_add_left (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).1) 1)
    have hright : (j : ℝ) ≤ r * R :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2).trans (Nat.floor_le (by positivity [hl.le.trans hlr]))
    have hjlo : 2 * Real.sqrt lam₀ + 1 < (j : ℝ) := by linarith only [hlow, hleft]
    have hjhi : (j : ℝ) + 1 / 2 ≤ R := by linarith only [hright, hhigh]
    have hlo : (2 * Real.sqrt lam₀) ^ 2 ≤ ((j : ℝ) + 1 / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hjlo]) 2
    have hhi := pow_le_pow_left₀ (show 0 ≤ (j : ℝ) + 1 / 2 by positivity) hjhi 2
    rw [mul_pow, Real.sq_sqrt hlam] at hlo
    dsimp [R] at hhi
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ A + lam₀)] at hhi
    have hj₁ : 1 < j := by
      exact_mod_cast (show (1 : ℝ) < j by linarith [Real.sqrt_nonneg lam₀])
    exact ⟨by omega, by linarith, by linarith⟩
  have hfib (j : ℕ) (hj : j ∈ J) :
      ∑ y ∈ S.filter (fun y => cell y = j), digammaWeight y * |opt.logRatio y| ≤
        2 * Real.exp 4 * Real.log M := by
    have hsub : S.filter (fun y => cell y = j) ⊆
        (Finset.range (j ^ 2 + 2 * j + 2)).filter (fun y : ℕ => (y : ℝ) ∈ unitCell j) := by
      intro y hy
      have hcell := (Finset.mem_filter.mp hy).2
      have hfl := (Nat.floor_eq_iff (show 0 ≤ rootCoord (y : ℝ) by unfold rootCoord; positivity)).mp hcell
      have hyR := hfl.2
      unfold rootCoord at hyR
      have hsq := pow_lt_pow_left₀ hyR (show 0 ≤ 2 * Real.sqrt (y : ℝ) by positivity) (by norm_num : 2 ≠ 0)
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg y)] at hsq
      have hcast : (y : ℝ) < ((j ^ 2 + 2 * j + 2 : ℕ) : ℝ) := by
        push_cast
        nlinarith only [hsq, sq_nonneg (j : ℝ), Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) y]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.cast_lt.mp hcast),
        ⟨Nat.cast_nonneg y, hfl.1, hfl.2⟩⟩
    obtain ⟨hj₂, hjlo, hjhi⟩ := hJ j hj
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ =>
      mul_nonneg (digammaWeight_pos y).le (abs_nonneg _)).trans
      (unitCell_weighted_abs_logRatio_le hM hlam hA opt (hdom hlam hA opt) hj₂ hjlo hjhi)
  have hcardJ : (J.card : ℝ) ≤ 2 * R := by
    have hsub : J ⊆ Finset.range (Nat.floor (r * R) + 1) := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_Icc.mp hj).2)
    have hn := (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    have hnr : (J.card : ℝ) ≤ (Nat.floor (r * R) : ℝ) + 1 := by exact_mod_cast hn
    have hfl := Nat.floor_le (show 0 ≤ r * R by positivity [hl.le.trans hlr])
    linarith only [hnr, hfl, hhigh, hR₁]
  rw [← Finset.sum_fiberwise_of_maps_to hcellJ (f := fun y => digammaWeight y * |opt.logRatio y|)]
  calc
    _ ≤ ∑ _j ∈ J, 2 * Real.exp 4 * Real.log M := Finset.sum_le_sum hfib
    _ = (J.card : ℝ) * (2 * Real.exp 4 * Real.log M) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * R * (2 * Real.exp 4 * Real.log M) :=
      mul_le_mul_of_nonneg_right hcardJ (by positivity)
    _ = K * R := by dsimp [K]; ring

run_cmd do
  let declaration := ``fractional_root_log_mass_le
  let extra := (← Lean.collectAxioms declaration).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
