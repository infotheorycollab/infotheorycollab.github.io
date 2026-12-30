import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollisionMac
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ZeroErrorCollision
import InfoTheory.Known.Certificates.PartiallyAsynchronousMac

/-! Geometric and large-alphabet consequences of the collision-MAC ray bounds. -/

open Filter Set
open InfoTheory InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

private theorem tendsto_log2_nat_atTop :
    Tendsto (fun K : ℕ => log2 (K : ℝ)) atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
    (Real.log_pos one_lt_two)

private theorem collisionMac_diagonal_le_ray {K : ℕ} {α r : ℝ}
    (hα : 0 ≤ α) (hr : 0 ≤ r) (hmem : (r, r) ∈ partAsyncMacCapacityRegion (collisionMac K) α) :
    r ≤ partAsyncMacRayCapacity (collisionMac K) α 1 1 := by
  apply le_csSup
  · refine ⟨(1 + α) * log2 (Fintype.card (Fin (2 * K + 2)) : ℝ) / 2, ?_⟩
    rintro x ⟨_, hx⟩
    simp only [one_mul] at hx
    have hb := InfoTheory.Known.Certificates.PartiallyAsynchronousMac.sum_le_of_mem_partAsyncMacCapacityRegion
      (collisionMac K) hα hx
    dsimp only at hb
    change x ≤ _
    linarith
  · exact ⟨hr, by simpa only [one_mul] using hmem⟩

/-- A diagonal ray bound below the midpoint of the two zero-error axis rates precludes convexity. -/
theorem collisionMac_midpoint_excluded {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1)
    (hupper : partAsyncMacRayCapacity (collisionMac K) α 1 1 < log2 (K : ℝ) / 2) :
    (log2 (K : ℝ) / 2, log2 (K : ℝ) / 2) ∉ partAsyncMacCapacityRegion (collisionMac K) α ∧
      ¬ Convex ℝ (partAsyncMacCapacityRegion (collisionMac K) α) := by
  have hL : 0 ≤ log2 (K : ℝ) := by
    unfold log2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega)))
      (Real.log_pos one_lt_two).le
  have hmid : (log2 (K : ℝ) / 2, log2 (K : ℝ) / 2) ∉
      partAsyncMacCapacityRegion (collisionMac K) α := by
    intro hmem
    exact (not_le_of_gt hupper) (collisionMac_diagonal_le_ray hα.le (by positivity) hmem)
  refine ⟨hmid, fun hconv => hmid ?_⟩
  obtain ⟨hx, hy⟩ := collisionMac_axes_mem hK hα hα1
  have havg := hconv hx hy (a := (1 : ℝ) / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hcalc : ((1 : ℝ) / 2) • (log2 (K : ℝ), (0 : ℝ)) +
      ((1 : ℝ) / 2) • ((0 : ℝ), log2 (K : ℝ)) = (log2 (K : ℝ) / 2, log2 (K : ℝ) / 2) := by
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    constructor <;> ring
  rwa [hcalc] at havg

/-- The minimum of the two analytic upper bounds is strictly below one half. -/
theorem proposition1_part2_analytic_bounds {α : ℝ} (hα : 0 < α) (hhalf : α < 1 / 2) :
    cStar α ≤ min (mStar (E_alpha α)) ((1 + etaAlpha α) / 4) ∧
      min (mStar (E_alpha α)) ((1 + etaAlpha α) / 4) < 1 / 2 := by
  refine ⟨le_min (cStar_le_mStar_E_alpha hα hhalf) (cStar_le_fourier hα hhalf), ?_⟩
  exact (min_le_right _ _).trans_lt (by linarith [etaAlpha_lt_one hα])

/-- The diagonal midpoint is excluded for all sufficiently large payload alphabets. -/
theorem proposition1_part2_large_alphabet_bound {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hRay : ∀ K : ℕ, 2 ≤ K →
      partAsyncMacRayCapacity (collisionMac K) α 1 1 = profileUpperBound (collisionMac K) α 1 1) :
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K ≥ K₀,
      partAsyncMacRayCapacity (collisionMac K) α 1 1 < log2 (K : ℝ) / 2 := by
  let β := min α (1 / 4)
  have hβ : 0 < β := lt_min hα (by norm_num)
  have hβhalf : β < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hc : cStar α < 1 / 2 := by
    have hmono := cStar_antitone hβ.le (min_le_left α (1 / 4))
    obtain ⟨hbound, hstrict⟩ := proposition1_part2_analytic_bounds hβ hβhalf
    exact (hmono.trans hbound).trans_lt hstrict
  have hgap : 0 < 1 / 2 - cStar α := sub_pos.mpr hc
  have hlarge := tendsto_log2_nat_atTop.eventually_gt_atTop (1 / (1 / 2 - cStar α))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlarge
  refine ⟨max 2 N, le_max_left _ _, fun K hK => ?_⟩
  have hK₂ : 2 ≤ K := (le_max_left _ _).trans hK
  have hlog := hN K ((le_max_right _ _).trans hK)
  have hmul := (div_lt_iff₀ hgap).mp hlog
  have hsand := (collisionMac_profile_cStar_sandwich hK₂ hα hα1).2
  rw [hRay K hK₂]
  nlinarith only [hsand, hmul]

/-- The gain above two-slot TDMA diverges on the full union in Proposition 1(4). -/
theorem proposition1_part4_divergence {α : ℝ}
    (hinterval :
      (5 / 34 < α ∧ α ≤ 3 / 17) ∨
      (9500283 / 10 ^ 8 < α ∧ α ≤ 1 / 10) ∨
      (475021 / 5500000 < α ∧ α ≤ 1 / 11) ∨
      (8250103 / 10 ^ 8 < α ∧ α ≤ 17 / 200))
    (hRay : ∀ K : ℕ, 2 ≤ K →
      partAsyncMacRayCapacity (collisionMac K) α 1 1 = profileUpperBound (collisionMac K) α 1 1) :
    Tendsto (fun K : ℕ =>
      partAsyncMacRayCapacity (collisionMac K) α 1 1 - (1 / 2 - α) * log2 (K : ℝ)) atTop atTop := by
  have hbeat := proposition1_part4_tdma_beaten.2.2.2.2.1 α hinterval
  have hα : 0 < α := by rcases hinterval with h | h | h | h <;> linarith
  have hα1 : α < 1 := by rcases hinterval with h | h | h | h <;> linarith
  have hgap : 0 < cStar α - (1 / 2 - α) := sub_pos.mpr hbeat
  apply tendsto_atTop_mono' _ _ (tendsto_log2_nat_atTop.const_mul_atTop hgap)
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with K hK
  have hsand := (collisionMac_profile_cStar_sandwich hK hα hα1).1
  rw [hRay K hK]
  nlinarith only [hsand]

open Lean in
run_cmd do
  for decl in [``collisionMac_midpoint_excluded, ``proposition1_part2_analytic_bounds,
      ``proposition1_part2_large_alphabet_bound, ``proposition1_part4_divergence] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
